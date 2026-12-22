//! Runs the claims on production's `Cursor` and `Values`.

use super::{
    claims::{
        self,
        inputs::{Chain, InsertAppends, UpdateReplaces},
    },
    environment::harness::Metrics,
};
use alloc::vec::Vec;
use commonware_runtime::telemetry::metrics::{Counter, Gauge, raw};
use std::hash::RandomState;

/// The claims that Lean proves hold on every chain of up to five locations, every number of steps
/// and every new value.
#[test]
fn claims_hold_on_small_chains() {
    for len in 0..5usize {
        for start in 0..6u64 {
            let chain = || Chain {
                key: start,
                head: start,
                chain: (0..len as u64)
                    .map(|i| (start + i + 1) % 6)
                    .collect::<Vec<u64>>(),
            };
            let metrics = Metrics {
                keys: Gauge::detached(raw::Gauge::default()),
                items: Gauge::detached(raw::Gauge::default()),
                pruned: Counter::detached(raw::Counter::default()),
            };
            assert!(claims::chain_visits::<RandomState>(&metrics, &chain()));
            for new in 0..7 {
                let before = metrics.items.get();
                assert!(claims::insert_appends::<RandomState>(
                    &metrics,
                    &InsertAppends {
                        chain: chain(),
                        new
                    }
                ));
                assert_eq!(metrics.items.get(), before + 1);
                for steps in 0..len + 3 {
                    assert!(claims::update_replaces::<RandomState>(
                        &metrics,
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
