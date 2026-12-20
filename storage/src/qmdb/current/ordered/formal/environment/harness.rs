//! Production's `excludes` run on a database's active updates, for the claims in
//! [`super::super::claims`].

use commonware_utils::range::contains_cyclic;

/// How many of the active updates (`keys[i]` with next key `nexts[i]`) exclude `query` by
/// production's [`contains_cyclic`].
pub(crate) fn excluding(keys: &[u64], nexts: &[u64], query: u64) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < keys.len() {
        if keys[i] != query && contains_cyclic(keys[i]..nexts[i], &query) {
            count += 1;
        }
        i += 1;
    }
    count
}
