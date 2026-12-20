use std::env;
use std::fs;
use std::path::PathBuf;

const TEST_SENTINEL_PID: [u8; 32] = [0x9e; 32];

fn decode_hex32(s: &str) -> Result<[u8; 32], String> {
    let b = s.as_bytes();
    if b.len() != 64 {
        return Err(format!("hex program id must be 64 chars, got {}", b.len()));
    }
    let hex_val = |c: u8| -> Result<u8, String> {
        match c {
            b'0'..=b'9' => Ok(c - b'0'),
            b'a'..=b'f' => Ok(c - b'a' + 10),
            b'A'..=b'F' => Ok(c - b'A' + 10),
            _ => Err(format!("invalid hex byte 0x{c:02x}")),
        }
    };
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = (hex_val(b[2 * i])? << 4) | hex_val(b[2 * i + 1])?;
    }
    Ok(out)
}

fn decode_base58_32(s: &str) -> Result<[u8; 32], String> {
    const ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut bytes: Vec<u8> = vec![0];
    for ch in s.bytes() {
        let digit = ALPHABET
            .iter()
            .position(|&a| a == ch)
            .ok_or_else(|| format!("invalid base58 char {:?}", ch as char))? as u32;
        let mut carry = digit;
        for b in bytes.iter_mut().rev() {
            let v = (*b as u32) * 58 + carry;
            *b = (v & 0xff) as u8;
            carry = v >> 8;
        }
        while carry > 0 {
            bytes.insert(0, (carry & 0xff) as u8);
            carry >>= 8;
        }
    }
    let leading_zeros = s.bytes().take_while(|&c| c == b'1').count();
    let first_nonzero = bytes.iter().position(|&b| b != 0).unwrap_or(bytes.len());
    let mut full = vec![0u8; leading_zeros];
    full.extend_from_slice(&bytes[first_nonzero..]);
    if full.len() != 32 {
        return Err(format!("base58 program id decoded to {} bytes (expected 32)", full.len()));
    }
    Ok(full.try_into().unwrap())
}

fn parse_program_id(raw: &str) -> Result<[u8; 32], String> {
    let s = raw.trim();
    if s.is_empty() {
        return Err("POOL_PROGRAM_ID is empty".into());
    }
    if s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()) {
        decode_hex32(s)
    } else {
        decode_base58_32(s)
    }
}

fn main() {
    println!("cargo:rerun-if-env-changed=POOL_PROGRAM_ID");
    println!("cargo:rerun-if-env-changed=POOL_CLUSTER");

    let mut active: Vec<&str> = Vec::new();
    if env::var_os("CARGO_FEATURE_CLUSTER_LOCALNET").is_some() {
        active.push("localnet");
    }
    if env::var_os("CARGO_FEATURE_CLUSTER_DEVNET").is_some() {
        active.push("devnet");
    }
    if env::var_os("CARGO_FEATURE_CLUSTER_MAINNET_BETA").is_some() {
        active.push("mainnet-beta");
    }
    if active.len() != 1 {
        panic!(
            "prover build requires exactly one cluster-* feature (cluster-localnet, cluster-devnet, or cluster-mainnet-beta); active: {:?}",
            active
        );
    }
    let feature_cluster = active[0];

    let env_cluster = env::var("POOL_CLUSTER").unwrap_or_else(|_| {
        panic!(
            "POOL_CLUSTER env var is required (expected {:?} to match feature cluster-{})",
            feature_cluster, feature_cluster
        )
    });
    if env_cluster.trim() != feature_cluster {
        panic!(
            "POOL_CLUSTER={:?} does not match active Cargo feature cluster-{}",
            env_cluster, feature_cluster
        );
    }

    let raw_pid = env::var("POOL_PROGRAM_ID").unwrap_or_else(|_| {
        panic!("POOL_PROGRAM_ID env var is required (base58 or 64-char hex Solana program ID)")
    });
    let pid = parse_program_id(&raw_pid).unwrap_or_else(|e| {
        panic!("invalid POOL_PROGRAM_ID={raw_pid:?}: {e}")
    });
    if pid == [0u8; 32] {
        panic!("POOL_PROGRAM_ID must not be all zeros");
    }
    if feature_cluster != "localnet" && pid == TEST_SENTINEL_PID {
        panic!(
            "POOL_PROGRAM_ID must not be the localnet test sentinel [0x9e; 32] on {feature_cluster}"
        );
    }

    let genesis = match feature_cluster {
        "localnet" => "11111111111111111111111111111111",
        "devnet" => "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
        "mainnet-beta" => "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d",
        _ => unreachable!(),
    };

    let pid_hex: String = pid.iter().map(|b| format!("{b:02x}")).collect();
    let pid_array: String = pid.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
    let code = format!(
        "pub const BUILD_PROGRAM_ID: [u8; 32] = [{pid_array}];\n\
         pub const BUILD_PROGRAM_ID_HEX: &str = \"{pid_hex}\";\n\
         pub const BUILD_CLUSTER: &str = \"{feature_cluster}\";\n\
         pub const BUILD_GENESIS: &[u8] = b\"{genesis}\";\n"
    );
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    fs::write(out_dir.join("build_domain.rs"), code).expect("write build_domain.rs");
}
