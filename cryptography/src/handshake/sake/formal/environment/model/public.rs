//! The instances of production's public traits that the claims about production's public steps
//! run them with: the signer and identity key of a participant, its signatures, and random number
//! generators.
//!
//! A participant is a byte. Its signature is the participant, and verifies under exactly the key of
//! that participant, whatever the message: the claims about single steps say only whose key a step
//! checks a signature against. Which transcript a signature covers is the subject of the claims
//! about runs, over the terms of [`super::symbolic`].

use crate::{PublicKey, Signature, Signer, Verifier};
use commonware_codec::{Buf, FixedSize, Read, ReadExt, Write};
use commonware_math::algebra::Random;
use commonware_utils::{Array, Span};
use core::{
    convert::Infallible,
    fmt::{Debug, Display, Formatter},
    ops::Deref,
};
use rand_core::{CryptoRng, TryCryptoRng, TryRng};

/// The identity key of a participant.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct Key(pub(crate) [u8; 1]);

/// A signature: the participant that made it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub(crate) struct Sig(pub(crate) [u8; 1]);

/// The signer of a participant.
#[derive(Clone, Copy)]
pub(crate) struct Participant(pub(crate) u8);

impl Signer for Participant {
    type Signature = Sig;
    type PublicKey = Key;

    fn public_key(&self) -> Key {
        Key([self.0])
    }

    fn sign(&self, _namespace: &[u8], _msg: &[u8]) -> Sig {
        Sig([self.0])
    }
}

impl Random for Participant {
    fn random(mut rng: impl CryptoRng) -> Self {
        Self((rng.next_u32() & 0xff) as u8)
    }
}

impl Verifier for Key {
    type Signature = Sig;

    fn verify(&self, _namespace: &[u8], _msg: &[u8], sig: &Sig) -> bool {
        participant(&sig.0) == participant(&self.0)
    }
}

/// The participant that a key or a signature names.
pub(crate) fn participant(bytes: &[u8; 1]) -> u8 {
    let bytes: &[u8] = bytes;
    bytes[0]
}

impl PublicKey for Key {}
impl Signature for Sig {}

macro_rules! byte {
    ($name:ident) => {
        impl FixedSize for $name {
            const SIZE: usize = 1;
        }

        impl Write for $name {
            fn write(&self, buf: &mut impl bytes::BufMut) {
                buf.put_slice(&self.0);
            }
        }

        impl Read for $name {
            type Cfg = ();

            fn read_cfg(
                buf: &mut impl Buf,
                _cfg: &Self::Cfg,
            ) -> Result<Self, commonware_codec::Error> {
                Ok(Self(ReadExt::read(buf)?))
            }
        }

        impl AsRef<[u8]> for $name {
            fn as_ref(&self) -> &[u8] {
                &self.0
            }
        }

        impl Deref for $name {
            type Target = [u8];

            fn deref(&self) -> &[u8] {
                &self.0
            }
        }

        impl Debug for $name {
            fn fmt(&self, f: &mut Formatter<'_>) -> core::fmt::Result {
                write!(f, "{:?}", self.0)
            }
        }

        impl Display for $name {
            fn fmt(&self, f: &mut Formatter<'_>) -> core::fmt::Result {
                write!(f, "{:?}", self.0)
            }
        }

        impl Span for $name {}
        impl Array for $name {}
    };
}

byte!(Key);
byte!(Sig);

/// A random number generator whose every output is zero.
pub(crate) struct Zeros;

impl TryRng for Zeros {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(0)
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(0)
    }

    fn try_fill_bytes(&mut self, _dst: &mut [u8]) -> Result<(), Infallible> {
        Ok(())
    }
}

impl TryCryptoRng for Zeros {}

/// A random number generator that panics when it is used: a step given it must not draw.
pub(crate) struct Refuses;

impl TryRng for Refuses {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        panic!("drew a secret")
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        panic!("drew a secret")
    }

    fn try_fill_bytes(&mut self, _dst: &mut [u8]) -> Result<(), Infallible> {
        panic!("drew a secret")
    }
}

impl TryCryptoRng for Refuses {}
