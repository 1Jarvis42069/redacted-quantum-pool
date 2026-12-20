#!/bin/bash
# V7 7.6: fail-closed check before any deploy or validator load of a pool ELF. The program compiles its own program id
# per cluster (pool/program/src/lifecycle.rs LOCALNET_PDAS / DEVNET_PDAS / MAINNET_PDAS) and refuses every other id
# at run time (Custom 202), so an ELF deployed at the wrong address is dead on arrival. This refuses that pair first.
# Usage: check-deploy-target.sh <localnet|devnet|devnet-rehearsal|mainnet-beta> <elf> <program-id base58 | program keypair .json>
# Exit 0 only when the id is that cluster's id and the ELF carries that id and no other cluster's id. Dry: no network.
# Deploy scripts call it right before `solana program deploy` / a validator load and stop on a non-zero exit.
set -euo pipefail
[ $# -eq 3 ] || { sed -n 5p "$0" >&2; exit 2; }
CLUSTER=$1; ELF=$2; TARGET=$3
LOCALNET=BgBhcaacS7vo3JXBvCYAyJwXa6EoR3UZHUJgD45f3dxh    # [0x9e; 32]
DEVNET=9wbM1GeY7ZB1ixBPLKJ2EjBRgBcX2NHQxxQkY4Eh2Xy6      # 84d9b169... (V7 devnet, decision 4c; 6qWSt retired)
MAINNET=2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg     # 1c743420...
# r29 I-3: the devnet rollover rehearsal build (cluster-devnet + rehearsal, small tree capacity) has its own
# devnet-only id, so a rehearsal ELF can never land at the devnet id and a production devnet ELF never at this id.
REHEARSAL=GQzAgMafmtCNGhvEUsyazF13ZmKXK4aqtmyCBKWtGzjP   # e5044d21...
case "$CLUSTER" in
  localnet) WANT=$LOCALNET ;;
  devnet) WANT=$DEVNET ;;
  devnet-rehearsal) WANT=$REHEARSAL ;;
  mainnet-beta) WANT=$MAINNET ;;
  *) echo "REFUSE: unknown cluster '$CLUSTER' (localnet|devnet|devnet-rehearsal|mainnet-beta)" >&2; exit 1 ;;
esac
[ -f "$ELF" ] || { echo "REFUSE: no ELF at $ELF" >&2; exit 1; }
if [ -f "$TARGET" ]; then GOT=$(solana-keygen pubkey "$TARGET"); else GOT=$TARGET; fi
if [ "$GOT" != "$WANT" ]; then
  echo "REFUSE: cluster $CLUSTER pool ELF runs only at $WANT; target is $GOT (the program would fail every op with Custom 202)" >&2
  exit 1
fi
# The ELF must carry the compiled id of this cluster and none of the other two (checked on ac4a6e6 build-prod.sh ELFs:
# each carries exactly its own cluster's 32 bytes).
python3 -I - "$ELF" "$CLUSTER" <<'PY'
import sys
A = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
def unb58(s):
    n = 0
    for c in s: n = n * 58 + A.index(c)
    return n.to_bytes(32, 'big')
ids = {'localnet': unb58('BgBhcaacS7vo3JXBvCYAyJwXa6EoR3UZHUJgD45f3dxh'), 'devnet': unb58('9wbM1GeY7ZB1ixBPLKJ2EjBRgBcX2NHQxxQkY4Eh2Xy6'),
       'mainnet-beta': unb58('2v5Bpm3wuVuFfUSvxPykxEY2mWLbVmMwryaVy6JkRLYg'),
       'devnet-rehearsal': unb58('GQzAgMafmtCNGhvEUsyazF13ZmKXK4aqtmyCBKWtGzjP')}
elf = open(sys.argv[1], 'rb').read(); c = sys.argv[2]
if elf[:4] != b'\x7fELF': sys.exit('REFUSE: not an ELF')
if ids[c] not in elf: sys.exit(f'REFUSE: the ELF does not carry the {c} program id; it was not built with cluster-{c}')
other = [k for k in ids if k != c and ids[k] in elf]
if other: sys.exit(f'REFUSE: the ELF carries the {", ".join(other)} program id; it was not built with cluster-{c} alone')
PY
echo "OK: cluster $CLUSTER, program id $GOT, ELF $(shasum -a 256 "$ELF" | cut -d' ' -f1) carries that id"
