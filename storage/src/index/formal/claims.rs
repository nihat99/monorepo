//! The claims about the chain of a translated key. Every function here returns `true` on every
//! input; Lean proves it for each function of this module, and fails if one is missing.
//!
//! Each claim holds for every chain, so for every way an adversary makes keys collide, and the
//! update and insert claims for every number of steps a caller takes before it writes. Each takes
//! the metrics the cursor updates as its environment, so it holds for production's `Metrics` and
//! every other `Tally` that is `Send` and `Sync` and whose methods return. The claims call the cursor and the iterator through
//! the public traits `index::Cursor` and `Iterator`, as callers of the index do.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::{
    super::storage::Tally,
    environment::harness::{Chains, appended, updated, values, visit},
};
use terms::{same_values, too_long};

/// **A cursor visits every value of a chain, in order.** (Safety.) On a chain whose inline value is
/// `head` and whose overflow values are `chain`, a `Cursor` visits exactly the values `Values`,
/// which `get` iterates, yields, in the same order, starting with the inline value, and writes the
/// inline value back unchanged. Lookups read a chain through `Values` while updates and deletes
/// walk it with `Cursor`, so a cursor that skipped, repeated or reordered a value, for example
/// where it moves from the inline value into the overflow values, would make a writer miss a
/// location that `get` returns. It pins the exact sequence of values on every chain, including the
/// collisions an adversary forces.
/// The claim drives the cursor through `index::Cursor::{next, update, insert}` and reads the chain
/// through `Iterator::next` of `Values` (which `Unordered::get` returns). `Unordered::get_mut` is
/// not called directly because its `OccupiedEntry` holds a mutable borrow of the map, which Aeneas
/// rejects as a type argument, so the claim runs the cursor on the harness's maps.
/// Public entrypoint: `<storage::ChainCursor as index::Cursor>::next`.
/// Depends 37% on trusted code (statement 9%, assumptions 0%, plumbing 28%) of 195 lines.
pub(crate) fn chain_visits<M: Tally + Copy + Send + Sync>(env: &M, input: &inputs::Chain) -> bool {
    let head = input.head;
    if too_long(&input.chain) {
        return true;
    }
    let expected = values(Some(&head), &Chains(input.chain.clone()));
    let walked = visit(*env, head, input.chain.clone());
    let mut back = expected.clone();
    back.push(head);
    expected.len() > 0 && expected[0] == head && same_values(&walked, &back)
}

/// **An update replaces one value.** (Safety.) A `Cursor` that steps to the `steps`-th value of a
/// chain and updates it to `new` leaves a chain whose values, as `Values` yields them, are the old
/// ones in the same order with that value replaced by `new`. A cursor that wrote the wrong slot,
/// dropped the values after it or lost the inline value would silently remove the location of
/// another key that shares the translated key. It pins every value of the resulting chain for
/// every position a caller updates, the inline value and the last overflow value included.
/// The claim drives the cursor through `index::Cursor::{next, update, insert}` and reads the chain
/// through `Iterator::next` of `Values` (which `Unordered::get` returns). `Unordered::get_mut` is
/// not called directly because its `OccupiedEntry` holds a mutable borrow of the map, which Aeneas
/// rejects as a type argument, so the claim runs the cursor on the harness's maps.
/// Public entrypoint: `<storage::ChainCursor as index::Cursor>::next`, `<storage::ChainCursor as index::Cursor>::update`.
/// Depends 38% on trusted code (statement 10%, assumptions 0%, plumbing 28%) of 238 lines.
pub(crate) fn update_replaces<M: Tally + Copy + Send + Sync>(
    env: &M,
    input: &inputs::UpdateReplaces,
) -> bool {
    let head = input.chain.head;
    let steps = input.steps;
    let new = input.new;
    if too_long(&input.chain.chain) || steps == 0 || steps > input.chain.chain.len() + 1 {
        return true;
    }
    let mut expected = values(Some(&head), &Chains(input.chain.chain.clone()));
    expected[steps - 1] = new;
    match updated(*env, head, input.chain.chain.clone(), steps, new) {
        (Some(head), overflow) => same_values(&values(Some(&head), &overflow), &expected),
        (None, _) => false,
    }
}

/// **An insert appends.** (Safety.) A `Cursor` that steps past the last value of a chain and
/// inserts `new` leaves a chain whose values, as `Values` yields them, are the old ones in the same
/// order followed by `new`. The index adds the location of a key that collides with others this
/// way, so a cursor that overwrote the last value instead, or lost the chain while creating its
/// overflow values, would drop an existing key from the index. It pins the whole resulting chain,
/// including on a chain with no overflow values yet.
/// The claim drives the cursor through `index::Cursor::{next, update, insert}` and reads the chain
/// through `Iterator::next` of `Values` (which `Unordered::get` returns). `Unordered::get_mut` is
/// not called directly because its `OccupiedEntry` holds a mutable borrow of the map, which Aeneas
/// rejects as a type argument, so the claim runs the cursor on the harness's maps.
/// Public entrypoint: `<storage::ChainCursor as index::Cursor>::insert`, `<storage::ChainCursor as index::Cursor>::next`.
/// Depends 33% on trusted code (statement 9%, assumptions 0%, plumbing 24%) of 253 lines.
pub(crate) fn insert_appends<M: Tally + Copy + Send + Sync>(
    env: &M,
    input: &inputs::InsertAppends,
) -> bool {
    let head = input.chain.head;
    let new = input.new;
    if too_long(&input.chain.chain) {
        return true;
    }
    let mut expected = values(Some(&head), &Chains(input.chain.chain.clone()));
    expected.push(new);
    match appended(*env, head, input.chain.chain.clone(), new) {
        (Some(head), overflow) => same_values(&values(Some(&head), &overflow), &expected),
        (None, _) => false,
    }
}
