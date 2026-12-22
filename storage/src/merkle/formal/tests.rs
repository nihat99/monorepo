//! Tests that run the claims of [`super`] on production's MMR and MMB, through [`super::fuzz`].

use super::fuzz::{
    check, check_multi_verifier, check_range_verifier, multi_binding_claims,
    multi_completeness_applies, multi_completeness_claim, range_claims, range_completeness_applies,
    range_completeness_claim,
};
use crate::merkle::{
    Bagging::{BackwardFold, ForwardFold},
    Family, Location, Position,
    hasher::Standard,
    mem::Mem,
    mmb, mmr, multi_proof_positions,
};
use commonware_cryptography::{Sha256, sha256::Digest};

fn multi_completeness_holds<F: Family>() {
    for bagging in [ForwardFold, BackwardFold] {
        let hasher = Standard::<Sha256>::new(bagging);
        for leaves in 1..70u8 {
            let elements: Vec<Vec<u8>> = (0..leaves).map(|i| vec![i, i ^ 0x5a]).collect();
            let n = u64::from(leaves);
            let peaks = F::peaks(Position::try_from(Location::<F>::new(n)).unwrap()).count();
            for inactive in 0..=peaks {
                assert!(multi_completeness_applies::<F, _>(
                    &hasher, &elements, inactive
                ));
                for mut locations in [
                    vec![0],
                    vec![n - 1],
                    vec![0, n - 1],
                    (0..n).step_by(3).collect(),
                    (0..n).collect(),
                ] {
                    locations.dedup();
                    let claim = multi_completeness_claim::<F, _>(&elements, inactive, &locations);
                    assert!(check::<F, _>(&hasher, &claim));
                }
            }
        }
    }
}

#[test]
fn multi_completeness_holds_on_mmr() {
    multi_completeness_holds::<mmr::Family>();
}

#[test]
fn multi_completeness_holds_on_mmb() {
    multi_completeness_holds::<mmb::Family>();
}

/// `range_completeness` holds, and says something, for every range of small structures under
/// both baggings and every inactive-peak count.
fn range_completeness_holds<F: Family>() {
    for bagging in [ForwardFold, BackwardFold] {
        let hasher = Standard::<Sha256>::new(bagging);
        for leaves in 1..16u8 {
            let elements: Vec<Vec<u8>> = (0..leaves).map(|i| vec![i, i ^ 0x5a]).collect();
            let n = u64::from(leaves);
            let peaks = F::peaks(Position::try_from(Location::<F>::new(n)).unwrap()).count();
            for inactive in 0..=peaks {
                for start in 0..n {
                    for count in 1..=n - start {
                        assert!(range_completeness_applies::<F, _>(
                            &hasher, &elements, inactive, start, count
                        ));
                        let claim = range_completeness_claim::<F, Digest>(
                            &elements, inactive, start, count,
                        );
                        assert!(check::<F, _>(&hasher, &claim));
                    }
                }
            }
        }
    }
}

#[test]
fn range_completeness_holds_on_mmr() {
    range_completeness_holds::<mmr::Family>();
}

#[test]
fn range_completeness_holds_on_mmb() {
    range_completeness_holds::<mmb::Family>();
}

/// Production's verifiers give the verdicts of the reconstructions the claims are about on honest
/// and altered single-element, range and multi-proofs, and the claims about the verifiers hold on
/// them, under both baggings.
fn verifiers_agree<F: Family>() {
    for bagging in [ForwardFold, BackwardFold] {
        let hasher = Standard::<Sha256>::new(bagging);
        for leaves in 1..24u8 {
            let elements: Vec<Vec<u8>> = (0..leaves).map(|i| vec![i, i ^ 0x5a]).collect();
            let mut mem = Mem::<F, Digest>::new();
            let batch = {
                let mut batch = mem.new_batch();
                for element in &elements {
                    batch = batch.add(&hasher, element);
                }
                batch.merkleize(&mem, &hasher)
            };
            mem.apply_batch(&batch).unwrap();
            let root = mem.root(&hasher, 0).unwrap();
            let n = u64::from(leaves);
            for (start, count) in [(0, 1), (n - 1, 1), (0, n), (n / 2, n - n / 2)] {
                let range = Location::new(start)..Location::new(start + count);
                let proof = mem.range_proof(&hasher, range, 0).unwrap();
                let honest = &elements[start as usize..(start + count) as usize];
                let mut changed = honest.to_vec();
                changed[0][0] ^= 1;
                assert_eq!(
                    check_range_verifier::<F, _>(&hasher, &root, &proof, start, honest),
                    Some(true)
                );
                assert_eq!(
                    check_range_verifier::<F, _>(&hasher, &root, &proof, start, &changed),
                    Some(false)
                );
                for claim in range_claims::<F, _>(
                    &elements, &root, start, count, &proof, start, &changed, &proof,
                ) {
                    assert!(check::<F, _>(&hasher, &claim));
                }
            }
            for mut selected in [
                vec![0],
                vec![n - 1],
                vec![0, n - 1],
                (0..n).collect::<Vec<_>>(),
            ] {
                selected.dedup();
                let locations: Vec<Location<F>> =
                    selected.iter().map(|l| Location::new(*l)).collect();
                let proof = crate::merkle::Proof::<F, Digest> {
                    leaves: mem.leaves(),
                    inactive_peaks: 0,
                    digests: multi_proof_positions(mem.leaves(), &locations)
                        .unwrap()
                        .into_iter()
                        .map(|pos| mem.get_node(pos).unwrap())
                        .collect(),
                };
                let chosen: Vec<Vec<u8>> = selected
                    .iter()
                    .map(|l| elements[*l as usize].clone())
                    .collect();
                let mut changed = chosen.clone();
                changed[0][0] ^= 1;
                assert!(check_multi_verifier::<F, _>(
                    &hasher, &selected, &chosen, &proof, &root
                ));
                assert!(check_multi_verifier::<F, _>(
                    &hasher, &selected, &changed, &proof, &root
                ));
                for claim in multi_binding_claims(
                    &root,
                    selected[0],
                    &selected,
                    &chosen,
                    &proof,
                    &selected,
                    &changed,
                    &proof,
                )
                .unwrap()
                {
                    assert!(check::<F, _>(&hasher, &claim));
                }
            }
        }
    }
}

#[test]
fn verifiers_agree_on_mmr() {
    verifiers_agree::<mmr::Family>();
}

#[test]
fn verifiers_agree_on_mmb() {
    verifiers_agree::<mmb::Family>();
}
