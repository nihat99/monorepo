//! Plumbing for the claims of [`super::super::claims`] about production's public verifiers:
//! [`multi_inputs`] rebuilds, from the elements `Proof::verify_multi_inclusion` is given, the
//! locations, elements and digest positions it passes to `multi_root`, so that a claim can search
//! the same reconstruction for a collision. It assumes nothing: a claim that used other inputs than
//! the verifier would not be proved.

// Explicit matches keep the code in the subset Aeneas translates.
#![allow(clippy::option_if_let_else)]

use super::super::surface::{Family, Location, Position, multi_proof_positions};
use alloc::vec::Vec;

/// `list` followed by the locations of `elements[i..]`.
fn locations<F: Family, E>(
    elements: &[(Location<F>, E)],
    i: usize,
    mut list: Vec<Location<F>>,
) -> Vec<Location<F>> {
    if i >= elements.len() {
        return list;
    }
    list.push(elements[i].0);
    locations(elements, i + 1, list)
}

/// `list` followed by the values of `locations[i..]`.
fn location_values<F: Family>(locations: &[Location<F>], i: usize, mut list: Vec<u64>) -> Vec<u64> {
    if i >= locations.len() {
        return list;
    }
    list.push(locations[i].as_u64());
    location_values(locations, i + 1, list)
}

/// `list` followed by the values of `positions[i..]`.
fn position_values<F: Family>(positions: &[Position<F>], i: usize, mut list: Vec<u64>) -> Vec<u64> {
    if i >= positions.len() {
        return list;
    }
    list.push(positions[i].as_u64());
    position_values(positions, i + 1, list)
}

/// `list` followed by copies of the elements of `elements[i..]`.
fn copies<F: Family, E: Clone>(
    elements: &[(Location<F>, E)],
    i: usize,
    mut list: Vec<E>,
) -> Vec<E> {
    if i >= elements.len() {
        return list;
    }
    list.push(elements[i].1.clone());
    copies(elements, i + 1, list)
}

/// What `Proof::verify_multi_inclusion` passes to `multi_root` for `elements` in a proof of
/// `leaves` leaves: the selected locations, copies of their elements and the positions of the
/// proof's digests, which `multi_proof_positions` gives. `None` if that rejects the locations.
#[allow(clippy::type_complexity)]
pub(crate) fn multi_inputs<F: Family, E: Clone>(
    leaves: Location<F>,
    elements: &[(Location<F>, E)],
) -> Option<(Vec<u64>, Vec<E>, Vec<u64>)> {
    let selected = locations(elements, 0, Vec::new());
    match multi_proof_positions(leaves, &selected) {
        Ok(positions) => Some((
            location_values(&selected, 0, Vec::new()),
            copies(elements, 0, Vec::new()),
            position_values(&positions, 0, Vec::new()),
        )),
        Err(_) => None,
    }
}
