//! Shared structures and functionality for [crate::index] types.

// Explicit matches keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else, clippy::len_zero, clippy::collapsible_if)]

use crate::index::Cursor as CursorTrait;
use commonware_runtime::telemetry::metrics::{Counter, Gauge};
use std::{
    collections::HashMap,
    hash::{BuildHasher, Hash},
};

/// Maps a translated key to the values that conflict with the value stored inline in the index's
/// map, stored oldest first.
///
/// In the common case (no collisions), a translated key maps to exactly one value, which is stored
/// directly in the index's map. Storing conflicting values out-of-line keeps map entries as small
/// as possible: a per-entry chain pointer or [Vec] would add 8+ bytes to every entry to support
/// collisions that are rare for well-distributed translated keys.
///
/// The logical chain of values for a key is the inline map value followed by the overflow values
/// in reverse order (newest first).
pub type Overflow<K, V, S> = HashMap<K, Vec<V>, S>;

/// Adds a value displaced from a key's inline slot to that key's overflow chain.
///
/// Collisions are rare for well-distributed translated keys, so this is kept out of line to
/// keep the hot (vacant or collision-free) insert path small.
#[cold]
#[inline(never)]
pub(super) fn push_displaced<K: Hash + Eq, V, S: BuildHasher>(
    overflow: &mut Overflow<K, V, S>,
    key: K,
    old: V,
) {
    overflow.entry(key).or_default().push(old);
}

/// An occupied entry in an index's map, abstracting over the hash- and tree-map entry types so
/// the shared [Cursor] can operate on either.
pub trait IndexEntry<V: Send + Sync>: Send + Sync {
    /// The translated key type of the entry.
    type Key: Copy;

    /// Returns the entry's translated key.
    fn key(&self) -> Self::Key;

    /// Returns the entry's inline value.
    fn get(&self) -> &V;

    /// Returns a mutable reference to the entry's inline value.
    fn get_mut(&mut self) -> &mut V;

    /// Removes the entry from the map.
    fn remove(self);
}

/// The metrics a [ChainCursor] updates.
pub trait Tally {
    /// A value was added to the index.
    fn item_added(&self);

    /// A value was removed from the index.
    fn item_removed(&self);

    /// A translated key, whose last value was removed, left the index.
    fn key_removed(&self);
}

/// The index metrics a [Cursor] updates.
#[derive(Clone, Copy)]
pub struct Metrics<'a> {
    keys: &'a Gauge,
    items: &'a Gauge,
    pruned: &'a Counter,
}

impl Tally for Metrics<'_> {
    #[inline]
    fn item_added(&self) {
        self.items.inc();
    }

    #[inline]
    fn item_removed(&self) {
        self.pruned.inc();
        self.items.dec();
    }

    #[inline]
    fn key_removed(&self) {
        self.keys.dec();
    }
}

/// The overflow values of every translated key in an index.
pub trait OverflowMap<K, V> {
    /// Whether no key has overflow values.
    fn is_empty(&self) -> bool;

    /// Removes and returns the overflow values of `key`, oldest first (empty if it has none).
    fn take(&mut self, key: &K) -> Vec<V>;

    /// Stores `chain`, which is not empty, as the overflow values of `key`.
    fn put(&mut self, key: K, chain: Vec<V>);

    /// The overflow values of `key`, oldest first (empty if it has none).
    fn chain(&self, key: &K) -> &[V];
}

impl<K: Hash + Eq, V, S: BuildHasher> OverflowMap<K, V> for Overflow<K, V, S> {
    #[inline]
    fn is_empty(&self) -> bool {
        Self::is_empty(self)
    }

    #[inline]
    fn take(&mut self, key: &K) -> Vec<V> {
        self.remove(key).unwrap_or_default()
    }

    #[inline]
    fn put(&mut self, key: K, chain: Vec<V>) {
        self.insert(key, chain);
    }

    #[inline]
    fn chain(&self, key: &K) -> &[V] {
        self.get(key).map_or(&[][..], Vec::as_slice)
    }
}

/// Identifies one value in the chain of values associated with a translated key.
#[derive(Clone, Copy)]
enum Position {
    /// The value stored inline in the index's map.
    Head,
    /// The value at this index of the key's overflow vector. Iteration visits overflow values
    /// from the highest index down to 0.
    Overflow(usize),
}

/// Position of the [Cursor] within the chain of values owned by its entry.
#[derive(Clone, Copy)]
enum State {
    /// Before first `next()` call, or immediately after `insert()`/`delete()`.
    ///
    /// `from` is the position the next `next()` will step from; `None` means start at the head.
    NeedNext { from: Option<Position> },
    /// `next()` returned the value at `pos`; `update()`/`delete()`/`insert()` are valid.
    Active { pos: Position },
    /// `next()` returned `None`; only `insert()` (which appends) is valid.
    Done,
    /// The sole element was deleted; the entry will be removed on Drop.
    EntryRemoved,
}

/// A cursor that traverses and mutates the chain of values associated with a translated key: the
/// entry's inline value followed by the key's overflow values in reverse order.
///
/// The first cursor operation that needs the key's overflow values removes them from the overflow
/// map and operates on them directly, avoiding a map probe per operation. Any remaining values
/// are reinstalled when the cursor is dropped. Operations that never advance past the inline
/// value (e.g. find-then-update) never touch the overflow map.
pub struct ChainCursor<'a, V: Send + Sync, E: IndexEntry<V>, O: OverflowMap<E::Key, V>, M: Tally> {
    // The occupied index entry holding the inline value (and its key) while the cursor exists.
    entry: Option<E>,
    // The overflow values for all keys in the index, used to take and reinstall `chain`.
    overflow: &'a mut O,
    // The key's overflow values; `None` until first needed.
    taken: Option<Vec<V>>,
    // The current position/state of the cursor.
    state: State,

    // Metrics.
    tally: M,
}

/// A cursor over an index's [Overflow] map.
pub type Cursor<'a, K, V, E, S> = ChainCursor<'a, V, E, Overflow<K, V, S>, Metrics<'a>>;

/// Creates a [Cursor] from an occupied index entry.
#[inline]
pub(super) const fn cursor<'a, K: Hash + Eq + Copy, V: Send + Sync, E, S: BuildHasher>(
    entry: E,
    overflow: &'a mut Overflow<K, V, S>,
    keys: &'a Gauge,
    items: &'a Gauge,
    pruned: &'a Counter,
) -> Cursor<'a, K, V, E, S>
where
    E: IndexEntry<V, Key = K>,
{
    ChainCursor::new(
        entry,
        overflow,
        Metrics {
            keys,
            items,
            pruned,
        },
    )
}

impl<'a, V: Send + Sync, E: IndexEntry<V>, O: OverflowMap<E::Key, V>, M: Tally>
    ChainCursor<'a, V, E, O, M>
{
    /// Creates a new [ChainCursor] from an occupied index entry.
    #[inline]
    pub const fn new(entry: E, overflow: &'a mut O, tally: M) -> Self {
        Self {
            entry: Some(entry),
            overflow,
            taken: None,
            state: State::NeedNext { from: None },
            tally,
        }
    }

    /// The entry's translated key.
    #[inline]
    fn key(&mut self) -> E::Key {
        match &self.entry {
            Some(entry) => entry.key(),
            None => panic!("no active item in Cursor"),
        }
    }

    /// Sets the entry's inline value.
    #[inline]
    fn set_head(&mut self, v: V) {
        match &mut self.entry {
            Some(entry) => *entry.get_mut() = v,
            None => panic!("no active item in Cursor"),
        }
    }

    /// Takes the key's overflow chain from the overflow map on first use, and returns its length.
    fn take_chain(&mut self) -> usize {
        match &self.taken {
            Some(chain) => chain.len(),
            None => {
                let chain = if self.overflow.is_empty() {
                    Vec::new()
                } else {
                    let key = self.key();
                    self.overflow.take(&key)
                };
                let len = chain.len();
                self.taken = Some(chain);
                len
            }
        }
    }

    /// Advances to the next value in the chain and returns it, or `None` past the last one.
    #[inline]
    pub fn next(&mut self) -> Option<&V> {
        let from = match self.state {
            State::Done | State::EntryRemoved => return None,
            State::NeedNext { from } => from,
            State::Active { pos } => Some(pos),
        };

        // Derive the next position from `from`, or start at the head when `from` is `None`.
        let next = match from {
            None => Position::Head,
            Some(Position::Head) => match self.take_chain() {
                0 => {
                    self.state = State::Done;
                    return None;
                }
                len => Position::Overflow(len - 1),
            },
            Some(Position::Overflow(0)) => {
                self.state = State::Done;
                return None;
            }
            Some(Position::Overflow(i)) => Position::Overflow(i - 1),
        };

        self.state = State::Active { pos: next };
        match next {
            Position::Head => match &self.entry {
                Some(entry) => Some(entry.get()),
                None => None,
            },
            Position::Overflow(i) => match &self.taken {
                Some(chain) => Some(&chain[i]),
                None => None,
            },
        }
    }

    /// Replaces the value `next()` returned.
    #[inline]
    pub fn update(&mut self, v: V) {
        match self.state {
            State::NeedNext { .. } => panic!("must call Cursor::next()"),
            State::Done | State::EntryRemoved => panic!("no active item in Cursor"),
            State::Active {
                pos: Position::Head,
            } => self.set_head(v),
            State::Active {
                pos: Position::Overflow(i),
            } => match &mut self.taken {
                Some(chain) => chain[i] = v,
                None => panic!("no active item in Cursor"),
            },
        }
    }

    /// Inserts `v` after the value `next()` returned, or at the end once `next()` returned
    /// `None`.
    pub fn insert(&mut self, v: V) {
        match self.state {
            State::NeedNext { .. } => panic!("must call Cursor::next()"),
            State::Active { pos } => {
                self.tally.item_added();
                let len = self.take_chain();
                let at = match pos {
                    Position::Head => len,
                    Position::Overflow(i) => i,
                };
                if let Some(chain) = &mut self.taken {
                    insert_at(chain, at, v);
                }
                self.state = State::NeedNext {
                    from: Some(Position::Overflow(at)),
                };
            }
            State::EntryRemoved => {
                self.tally.item_added();
                self.set_head(v);
                self.state = State::Done;
            }
            State::Done => {
                self.tally.item_added();
                self.take_chain();
                if let Some(chain) = &mut self.taken {
                    insert_at(chain, 0, v);
                }
            }
        }
    }

    /// Removes the value `next()` returned.
    pub fn delete(&mut self) {
        let pos = match self.state {
            State::NeedNext { .. } => panic!("must call Cursor::next()"),
            State::Done | State::EntryRemoved => panic!("no active item in Cursor"),
            State::Active { pos } => pos,
        };
        self.tally.item_removed();

        match pos {
            Position::Head => {
                self.take_chain();
                let promoted = match &mut self.taken {
                    Some(chain) => chain.pop(),
                    None => None,
                };
                match promoted {
                    Some(promoted) => {
                        self.set_head(promoted);
                        self.state = State::NeedNext { from: None };
                    }
                    None => self.state = State::EntryRemoved,
                }
            }
            Position::Overflow(i) => {
                if let Some(chain) = &mut self.taken {
                    chain.remove(i);
                }
                self.state = State::NeedNext {
                    from: Some(Position::Overflow(i)),
                };
            }
        }
    }

    /// Takes the entry out of a cursor that [`Self::finish`] has written back, or `None` if its
    /// last value was deleted. The proofs about the cursor read the inline value through it.
    #[allow(dead_code)]
    pub const fn take_entry(&mut self) -> Option<E> {
        self.entry.take()
    }

    /// Writes the cursor's changes back to the index: removes the entry if its last value was
    /// deleted, and otherwise reinstalls the key's remaining overflow values. Calling it again does
    /// nothing.
    pub fn finish(&mut self) {
        if matches!(self.state, State::EntryRemoved) {
            self.tally.key_removed();
            self.state = State::Done;
            if let Some(entry) = self.entry.take() {
                entry.remove();
            }
        } else if let Some(chain) = self.taken.take() {
            if chain.len() != 0 {
                let key = self.key();
                self.overflow.put(key, chain);
            }
        }
    }
}

/// Inserts `v` at index `at` of `chain`, which must be at most its length.
///
/// Aeneas's model of `Vec::insert` rejects `at == len`, which Rust accepts, so the end is reached
/// with `push`.
#[inline]
fn insert_at<V>(chain: &mut Vec<V>, at: usize, v: V) {
    if at == chain.len() {
        chain.push(v);
    } else {
        chain.insert(at, v);
    }
}

impl<
    V: Send + Sync,
    E: IndexEntry<V>,
    O: OverflowMap<E::Key, V> + Send + Sync,
    M: Tally + Send + Sync,
> CursorTrait for ChainCursor<'_, V, E, O, M>
{
    type Value = V;

    #[inline]
    fn next(&mut self) -> Option<&V> {
        Self::next(self)
    }

    #[inline]
    fn update(&mut self, v: V) {
        Self::update(self, v);
    }

    #[inline]
    fn insert(&mut self, v: V) {
        Self::insert(self, v);
    }

    #[inline]
    fn delete(&mut self) {
        Self::delete(self);
    }
}

impl<V: Send + Sync, E: IndexEntry<V>, O: OverflowMap<E::Key, V>, M: Tally> Drop
    for ChainCursor<'_, V, E, O, M>
{
    #[inline]
    fn drop(&mut self) {
        self.finish();
    }
}

/// Iterates over all values associated with a translated key, newest first: the inline head
/// value, then any overflow values in reverse insertion order.
pub struct ChainValues<'a, K, V, O: OverflowMap<K, V>> {
    head: Option<&'a V>,
    overflow: &'a O,
    key: K,
    // The key's overflow values once probed, and how many of them remain to visit.
    rest: Option<&'a [V]>,
    left: usize,
}

/// Iterates over all values associated with a translated key in an index's [Overflow] map.
pub type Values<'a, K, V, S> = ChainValues<'a, K, V, Overflow<K, V, S>>;

impl<'a, K, V, O: OverflowMap<K, V>> ChainValues<'a, K, V, O> {
    /// Creates a [ChainValues] iterator from a key's optional inline value and the index's
    /// overflow map.
    pub const fn new(head: Option<&'a V>, overflow: &'a O, key: K) -> Self {
        let chain: Option<&'a [V]> = match head {
            Some(_) => None,
            None => Some(&[]),
        };
        Self {
            head,
            overflow,
            key,
            rest: chain,
            left: 0,
        }
    }

    /// The next value, or `None` past the last one.
    pub fn next_value(&mut self) -> Option<&'a V> {
        if let Some(head) = self.head.take() {
            return Some(head);
        }
        if self.rest.is_none() {
            self.probe();
        }
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        match self.rest {
            Some(chain) => Some(&chain[self.left]),
            None => None,
        }
    }

    /// Probes the overflow map for the key's overflow values.
    fn probe(&mut self) {
        let chain = self.overflow.chain(&self.key);
        self.left = chain.len();
        self.rest = Some(chain);
    }
}

impl<'a, K, V, O: OverflowMap<K, V>> Iterator for ChainValues<'a, K, V, O> {
    type Item = &'a V;

    #[inline]
    fn next(&mut self) -> Option<&'a V> {
        self.next_value()
    }
}
