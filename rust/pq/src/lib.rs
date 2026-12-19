//! C ABI over SLH-DSA-SHA2-128s verification (Arc PQ precompile, 0x1800…0004) and
//! Ed25519 verification with its key admission (Arc Ed25519 precompile, 0x1800…0006).
//!
//! PQ: one entry point. Lengths are NOT inferred: the caller passes exactly what the
//! precompile's ABI decode produced, and the length checks that precede parsing
//! live in the Lean spec (Evm.Arc.Spec.Pq) and its CL image, not here — so this
//! file has no policy in it at all, only the verification.

use slh_dsa::signature::Verifier;
use slh_dsa::{Sha2_128s, Signature, VerifyingKey};

/// Verify `sig` over `msg` under verifying key `vk`.
///
/// `vk` is `VK_LEN` = 32 bytes, `sig` is `SIG_LEN` = 7856 bytes; the caller has
/// already checked both lengths (they are separate, typed reverts in the
/// precompile, so they must not collapse into one code here).
///
/// Returns 1 valid, 0 invalid, -1 verifying key would not parse, -2 signature
/// would not parse, -3 a null pointer. The two parse codes are distinct because
/// the precompile reverts with different messages for them.
///
/// # Safety
/// `vk` must point to `vk_len` readable bytes, `sig` to `sig_len`, and `msg` to
/// `msg_len` (which may be 0, in which case `msg` is not read).
#[no_mangle]
pub unsafe extern "C" fn eita_slhdsa_sha2_128s_verify(
    vk: *const u8,
    vk_len: u64,
    msg: *const u8,
    msg_len: u64,
    sig: *const u8,
    sig_len: u64,
) -> i32 {
    if vk.is_null() || sig.is_null() || (msg.is_null() && msg_len != 0) {
        return -3;
    }
    let vk_bytes = std::slice::from_raw_parts(vk, vk_len as usize);
    let sig_bytes = std::slice::from_raw_parts(sig, sig_len as usize);
    let msg_bytes = if msg_len == 0 {
        &[][..]
    } else {
        std::slice::from_raw_parts(msg, msg_len as usize)
    };

    let key = match VerifyingKey::<Sha2_128s>::try_from(vk_bytes) {
        Ok(k) => k,
        Err(_) => return -1,
    };
    let signature = match Signature::<Sha2_128s>::try_from(sig_bytes) {
        Ok(s) => s,
        Err(_) => return -2,
    };
    if key.verify(msg_bytes, &signature).is_ok() {
        1
    } else {
        0
    }
}

/// Build guard: does the compiled parameter set really have Arc's 32-byte key and
/// 7856-byte signature? A SPHINCS+/SLH-DSA crate built for another parameter set
/// would otherwise surface 20 million blocks in as a "Failed to parse signature"
/// revert rather than as a load-time failure. Parse-only, so it costs nothing.
///
/// Returns 1 when both parse at Arc's lengths, 0 otherwise.
#[no_mangle]
pub extern "C" fn eita_slhdsa_sha2_128s_selftest() -> i32 {
    let vk = [0u8; 32];
    let sig = [0u8; 7856];
    let key_ok = VerifyingKey::<Sha2_128s>::try_from(&vk[..]).is_ok();
    let sig_ok = Signature::<Sha2_128s>::try_from(&sig[..]).is_ok();
    // And that a WRONG length is rejected, so the check cannot pass vacuously.
    let short_rejected = Signature::<Sha2_128s>::try_from(&sig[..7855]).is_err()
        && VerifyingKey::<Sha2_128s>::try_from(&vk[..31]).is_err();
    if key_ok && sig_ok && short_rejected { 1 } else { 0 }
}

/// Verify an Ed25519 signature as Arc's precompile does (arc-node v0.9.0
/// crates/precompiles/src/ed25519.rs:145-150): the key admission first, then ZIP-215
/// verification with `ed25519-consensus`. The lengths (32 and 64) and the gas are the
/// caller's (Evm.Arc.Spec.Ed25519); this function is only the two verdicts.
///
/// Returns 1 valid, 0 invalid, a rejected key as -1 not on the curve, -2 non-canonical,
/// -3 small order, -4 mixed order (each a distinct revert message), -5 a null pointer.
///
/// # Safety
/// `vk` must point to 32 readable bytes, `sig` to 64, `msg` to `msg_len` (not read when 0).
#[no_mangle]
pub unsafe extern "C" fn eita_ed25519_verify(
    vk: *const u8,
    msg: *const u8,
    msg_len: u64,
    sig: *const u8,
) -> i32 {
    if vk.is_null() || sig.is_null() || (msg.is_null() && msg_len != 0) {
        return -5;
    }
    let vk: [u8; 32] = *(vk as *const [u8; 32]);
    let sig: [u8; 64] = *(sig as *const [u8; 64]);
    let msg = if msg_len == 0 { &[][..] } else { std::slice::from_raw_parts(msg, msg_len as usize) };
    if let Err(code) = check_consensus_key(&vk) {
        return code;
    }
    match ed25519_consensus::VerificationKey::try_from(vk) {
        Ok(key) => i32::from(key.verify(&ed25519_consensus::Signature::from(sig), msg).is_ok()),
        Err(_) => -1, // unreachable once admitted (ed25519.rs:146-147)
    }
}

/// `arc_shared::consensus_key::check_consensus_key` (arc-node v0.9.0
/// crates/shared/src/consensus_key.rs:68-82, Apache-2.0), its checks in its order:
/// decompress, canonical re-encoding, small order, torsion-free. The order decides which
/// revert message a key with several defects gets.
fn check_consensus_key(key: &[u8; 32]) -> Result<(), i32> {
    use curve25519_dalek_ng::edwards::CompressedEdwardsY;
    let point = CompressedEdwardsY(*key).decompress().ok_or(-1)?;
    if point.compress().to_bytes() != *key {
        return Err(-2);
    }
    if point.is_small_order() {
        return Err(-3);
    }
    if !point.is_torsion_free() {
        return Err(-4);
    }
    Ok(())
}
