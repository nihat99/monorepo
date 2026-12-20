//! Renders keyless operations through production's `write_append` and `write_commit` in
//! `keyless::operation::{variable, fixed}`, for the claims in [`super::super::claims`]. Nothing
//! is assumed about the value codec, so this needs little review.

use super::super::claims::inputs::Operation as InputOp;
use crate::{
    merkle::{Family, Location},
    qmdb::keyless::operation::{fixed as fixed_op, variable as var_op},
};
use alloc::vec::Vec;
use bytes::{Bytes, BytesMut};
use commonware_codec::{FixedSize, Write};
use commonware_runtime::BufMut;
use core::marker::PhantomData;

/// A variable-size value given directly by its encoded bytes.
#[derive(Clone)]
pub(crate) struct Raw(pub(crate) Vec<u8>);

impl Write for Raw {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
    }
}

/// A fixed value size `SIZE`, passed as a type parameter so the fixed-encoding claim quantifies
/// over every fixed value width.
pub(crate) trait FixedLen {
    /// Width of the fixed value in bytes.
    const SIZE: usize;
}

/// A fixed-size value of `S::SIZE` bytes given directly by its encoded bytes.
#[derive(Clone)]
pub(crate) struct FixedRaw<S: FixedLen>(pub(crate) Vec<u8>, PhantomData<S>);

impl<S: FixedLen> FixedSize for FixedRaw<S> {
    const SIZE: usize = S::SIZE;
}

impl<S: FixedLen> Write for FixedRaw<S> {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.0);
    }
}

/// The variable encoding of `op`, as production's `keyless::operation::variable` writes it.
pub(crate) fn variable<F: Family>(op: &InputOp) -> Bytes {
    let mut buf = BytesMut::new();
    match op {
        InputOp::Append(v) => var_op::write_append(&Raw(v.clone()), &mut buf),
        InputOp::Commit(None, floor) => {
            var_op::write_commit::<F, Raw>(&None, Location::new(*floor), &mut buf)
        }
        InputOp::Commit(Some(m), floor) => {
            var_op::write_commit::<F, Raw>(&Some(Raw(m.clone())), Location::new(*floor), &mut buf)
        }
    }
    buf.freeze()
}

/// The fixed encoding of `op`, as production's `keyless::operation::fixed` writes it for values
/// of `S::SIZE` bytes.
pub(crate) fn fixed<F: Family, S: FixedLen>(op: &InputOp) -> Bytes {
    let mut buf = BytesMut::new();
    match op {
        InputOp::Append(v) => fixed_op::write_append(&FixedRaw::<S>(v.clone(), PhantomData), &mut buf),
        InputOp::Commit(None, floor) => {
            fixed_op::write_commit::<F, FixedRaw<S>>(&None, Location::new(*floor), &mut buf)
        }
        InputOp::Commit(Some(m), floor) => fixed_op::write_commit::<F, FixedRaw<S>>(
            &Some(FixedRaw::<S>(m.clone(), PhantomData)),
            Location::new(*floor),
            &mut buf,
        ),
    }
    buf.freeze()
}
