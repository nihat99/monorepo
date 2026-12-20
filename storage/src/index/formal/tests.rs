//! Runs the claims on production's `Cursor` and `Values`.

use super::{
    super::storage::Tally,
    claims::{
        self,
        inputs::{Chain, InsertAppends, UpdateReplaces},
    },
};
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};

/// Metrics that count the values added, to check that an insert adds one.
#[derive(Clone, Copy)]
struct Added<'a>(&'a AtomicU64);

impl Tally for Added<'_> {
    fn item_added(&self) {
        self.0.fetch_add(1, Ordering::Relaxed);
    }

    fn item_removed(&self) {}

    fn key_removed(&self) {}
}

/// The claims that Lean proves hold on every chain of up to five locations, every number of steps
/// and every new value.
#[test]
fn claims_hold_on_small_chains() {
    for len in 0..5usize {
        for start in 0..6u64 {
            let chain = || Chain {
                head: start,
                chain: (0..len as u64)
                    .map(|i| (start + i + 1) % 6)
                    .collect::<Vec<u64>>(),
            };
            let added = AtomicU64::new(0);
            let tally = Added(&added);
            assert!(claims::chain_visits(&tally, &chain()));
            for new in 0..7 {
                let before = added.load(Ordering::Relaxed);
                assert!(claims::insert_appends(
                    &tally,
                    &InsertAppends {
                        chain: chain(),
                        new
                    }
                ));
                assert_eq!(added.load(Ordering::Relaxed), before + 1);
                for steps in 0..len + 3 {
                    assert!(claims::update_replaces(
                        &tally,
                        &UpdateReplaces {
                            chain: chain(),
                            steps,
                            new
                        }
                    ));
                }
            }
        }
    }
}
