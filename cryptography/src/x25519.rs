//! Ephemeral X25519 Diffie-Hellman [Kem].

use crate::{Kem, KemRng, Secret};
use bytes::BufMut;
use commonware_codec::{Buf, Error as CodecError, FixedSize, Read, ReadExt, Write};
use core::convert::Infallible;
use rand_core::{TryCryptoRng, TryRng};

struct RngAdapter<R>(R);

impl<R: KemRng> TryRng for RngAdapter<R> {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.0.next_u32())
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(self.0.next_u64())
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.fill_bytes(dst);
        Ok(())
    }
}

impl<R: KemRng> TryCryptoRng for RngAdapter<R> {}

/// An ephemeral X25519 public key.
#[derive(Debug, Eq, PartialEq)]
pub struct EphemeralPublicKey {
    inner: x25519_dalek::PublicKey,
}

impl EphemeralPublicKey {
    fn clone_key(&self) -> Self {
        Self { inner: self.inner }
    }
}

impl Clone for EphemeralPublicKey {
    fn clone(&self) -> Self {
        self.clone_key()
    }
}

impl Write for EphemeralPublicKey {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(self.inner.as_bytes());
    }
}

impl FixedSize for EphemeralPublicKey {
    // There's not a good constant anywhere in the x25519_dalek crate for this.
    const SIZE: usize = 32;
}

impl Read for EphemeralPublicKey {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _cfg: &Self::Cfg) -> Result<Self, CodecError> {
        let bytes: [u8; 32] = ReadExt::read(buf)?;
        Ok(Self {
            inner: bytes.into(),
        })
    }
}

#[cfg(feature = "arbitrary")]
impl<'a> arbitrary::Arbitrary<'a> for EphemeralPublicKey {
    fn arbitrary(u: &mut arbitrary::Unstructured<'a>) -> arbitrary::Result<Self> {
        let bytes: [u8; 32] = u.arbitrary()?;
        Ok(Self {
            inner: bytes.into(),
        })
    }
}

/// An ephemeral X25519 secret key.
pub struct SecretKey {
    inner: Secret<x25519_dalek::EphemeralSecret>,
}

impl SecretKey {
    /// Returns the public key corresponding to this secret key.
    pub(crate) fn public(&self) -> EphemeralPublicKey {
        self.inner.expose(|secret| EphemeralPublicKey {
            inner: x25519_dalek::PublicKey::from(secret),
        })
    }

    fn decapsulate_secret(self, ct: &EphemeralPublicKey) -> Option<Secret<[u8; 32]>> {
        let out = self.inner.expose_unwrap().diffie_hellman(&ct.inner);
        if !out.was_contributory() {
            return None;
        }
        Some(Secret::new(*out.as_bytes()))
    }
}

/// Ephemeral X25519 Diffie-Hellman as a key encapsulation mechanism.
///
/// The ciphertext is the responder's ephemeral public key. Encapsulation and decapsulation reject
/// a peer key that yields a non-contributory shared secret. The shared secret is a Diffie-Hellman
/// value whose bytes are not uniformly random.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct X25519;

impl Kem for X25519 {
    type DecapsulationKey = SecretKey;
    type EncapsulationKey = EphemeralPublicKey;
    type Ciphertext = EphemeralPublicKey;
    type SharedSecret = [u8; 32];

    fn generate(rng: impl KemRng) -> (SecretKey, EphemeralPublicKey) {
        let secret = SecretKey {
            inner: Secret::new(x25519_dalek::EphemeralSecret::random_from_rng(
                &mut RngAdapter(rng),
            )),
        };
        let public = secret.public();
        (secret, public)
    }

    fn encapsulate(
        rng: impl KemRng,
        ek: &EphemeralPublicKey,
    ) -> Option<(EphemeralPublicKey, Secret<Self::SharedSecret>)> {
        // The responder's fresh public key is the ciphertext, and both sides derive the secret
        // with the same exchange.
        let (secret, public) = Self::generate(rng);
        let shared = Self::decapsulate(secret, ek)?;
        Some((public, shared))
    }

    fn decapsulate(dk: SecretKey, ct: &EphemeralPublicKey) -> Option<Secret<Self::SharedSecret>> {
        dk.decapsulate_secret(ct)
    }
}

#[cfg(all(test, feature = "arbitrary"))]
mod conformance {
    use super::*;
    use commonware_codec::conformance::CodecConformance;

    commonware_conformance::conformance_tests! {
        CodecConformance<EphemeralPublicKey>,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use commonware_codec::{Copying, DecodeExt};
    use commonware_utils::test_rng;

    /// Checks that [X25519] rejects a peer key that yields a non-contributory secret.
    #[test]
    fn non_contributory_exchange() {
        let mut rng = test_rng();
        for bytes in [[0; 32], {
            let mut one = [0; 32];
            one[0] = 1;
            one
        }] {
            let invalid = EphemeralPublicKey::decode(Copying(bytes.as_slice())).unwrap();
            assert!(X25519::encapsulate(&mut rng, &invalid).is_none());
            let (dk, _) = X25519::generate(&mut rng);
            assert!(X25519::decapsulate(dk, &invalid).is_none());
        }
    }

    /// Checks that decapsulation recovers the encapsulated secret.
    #[test]
    fn roundtrip() {
        let mut rng = test_rng();
        let (dk, ek) = X25519::generate(&mut rng);
        let (ct, shared) = X25519::encapsulate(&mut rng, &ek).unwrap();
        let received = X25519::decapsulate(dk, &ct).unwrap();
        shared.expose(|sent| {
            received.expose(|received| assert_eq!(sent, received));
        });
    }
}
