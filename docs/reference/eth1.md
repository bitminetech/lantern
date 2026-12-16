# Eth1 follower

Deposits from the execution chain.

## Contents

### Functions

- [`lantern_eth_get_block_by_number`](#function-lantern_eth_get_block_by_number): the JSON-RPC request of eth_getBlockByNumber.
- [`lantern_eth_get_deposit_logs`](#function-lantern_eth_get_deposit_logs): the JSON-RPC request of eth_getLogs for the deposit contract's `DepositEvent` logs.
- [`lantern_eth1_block`](#function-lantern_eth1_block): the number, hash and timestamp of an eth_getBlockByNumber result.
- [`lantern_eth1_deposit_logs`](#function-lantern_eth1_deposit_logs): the deposits of an eth_getLogs result.
- [`lantern_deposit_leaf`](#function-lantern_deposit_leaf): the leaf of a deposit: hash_tree_root of its `DepositData`.
- [`lantern_deposit_tree_push`](#function-lantern_deposit_tree_push): adds one deposit's leaf to a `DepositTree`.
- [`lantern_deposit_tree_root`](#function-lantern_deposit_tree_root): the deposit root of a `DepositTree`.
- [`lantern_deposit_proof`](#function-lantern_deposit_proof): the proof of one deposit against the root of the first leaves.
- [`lantern_e1_abi_check`](#function-lantern_e1_abi_check): whether 576 bytes of a DepositEvent's data have the ABI layout of its five byte strings.
- [`lantern_e1_close`](#function-lantern_e1_close): closes a ByteList written from its byte 24 to a cursor.
- [`lantern_e1_hash2`](#function-lantern_e1_hash2): sHA-256 of two 32-byte nodes.
- [`lantern_e1_hex`](#function-lantern_e1_hex): writes two lowercase hex digits per input byte.
- [`lantern_e1_qty`](#function-lantern_e1_qty): encodes a u64 as a JSON-RPC quantity.
- [`lantern_e1_qty_in`](#function-lantern_e1_qty_in): reads a QUANTITY string at a cursor.

### Types

- [`Eth1Block`](#type-eth1block): an eth1 block as get_eth1_vote reads it.
- [`Eth1Deposit`](#type-eth1deposit): one deposit of a `DepositEvent` log.
- [`DepositTree`](#type-deposittree): the deposit contract's incremental Merkle tree.

## Spec

- Document: [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs).
- Section: phase0 `deposit-contract.md`, `validator.md` (Eth1 Data, Deposits) and `beacon-chain.md` (`DepositData`, `DEPOSIT_CONTRACT_TREE_DEPTH`, process_deposit's is_valid_merkle_branch); electra `validator.md`.
- Document: [execution-apis 981aa66](https://github.com/ethereum/execution-apis/tree/981aa66d79364be8322a9c358aaf0a571cca0873/src/engine) `common.md`.
- Section: the Engine API connection also serves `eth_getBlockByNumber` and `eth_getLogs`, with the same JWT.
- Document: the deposit contract's source, [solidity-deposit-contract](https://github.com/ethereum/solidity-deposit-contract/blob/master/deposit_contract.sol), which `deposit-contract.md` names.
- Section: the `DepositEvent` log, its little endian `amount` and `index`, and get_deposit_root.
- Document: the Solidity ABI encoding of a log's `data`: five dynamic `bytes` values.
## Function `lantern_eth_get_block_by_number`

The JSON-RPC request `{"jsonrpc":"2.0","id":id,"method":"eth_getBlockByNumber","params":["<number>",false]}`: the number as a `QUANTITY`, or `latest` for 2^64 - 1.

### Signature

```
lantern_eth_get_block_by_number(number, id, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `number` | input | u64 |
| `id` | input | u64 |
| `out` | output | `ByteList`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the request.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer than 128 bytes.

### Function does

- Writes JSON compact, with no spaces, in the field order of the spec's lists: a `QUANTITY` is lowercase hex with no leading zeros, `0x0` for zero; `DATA` is lowercase hex, two digits a byte.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_eth_get_block_by_number`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `number`, `id`, `out`.

## Function `lantern_eth_get_deposit_logs`

The JSON-RPC request `{"jsonrpc":"2.0","id":id,"method":"eth_getLogs","params":[{"address":"0x<address>","topics":["0x<DepositEvent topic>"],"fromBlock":"<from>","toBlock":"<to>"}]}`, `from` and `to` as a `QUANTITY`.

### Signature

```
lantern_eth_get_deposit_logs(address, from, to, id, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `address` | input | 20 bytes: the deposit contract's address |
| `from` | input | u64: the first block |
| `to` | input | u64: the last block |
| `id` | input | u64 |
| `out` | output | `ByteList`, its `size` set by the caller |

### Returns

- `LANTERN_OK`: `out` holds the request.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has room for fewer than 384 bytes.

### Function does

- Formats the address with `lantern_e1_hex` in aligned scratch storage and copies its 40 digits into the request.
- Writes JSON compact, with no spaces, in the field order of the spec's lists: a `QUANTITY` is lowercase hex with no leading zeros, `0x0` for zero; `DATA` is lowercase hex, two digits a byte.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_eth_get_deposit_logs`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `address`, `from`, `to`, `id`, `out`.

## Function `lantern_eth1_block`

The `number`, `hash` and `timestamp` of the `result` of eth_getBlockByNumber.

### Signature

```
lantern_eth1_block(json, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `json` | input | `ByteList`: the `result` value's text |
| `out` | output | `Eth1Block`: `number`, `hash` and `timestamp` |

### Returns

- `LANTERN_OK`: `out` holds them; its other fields are 0.
- `LANTERN_INVALID_JSON`: the text is not one object with a `QUANTITY` `number` and `timestamp` below 2^64 and a 32 byte `DATA` `hash`; `null` too.

### Function does

- Takes JSON as RFC 8259 writes it, with whitespace between tokens and around the value. Skips each member it does not read, whatever its value; takes a later member of the same name over an earlier one.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_eth1_block`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `json`, `out`.

## Function `lantern_eth1_deposit_logs`

The deposits of the `result` of eth_getLogs: an array of log objects.

### Signature

```
lantern_eth1_deposit_logs(json, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `json` | input | `ByteList`: the `result` value's text |
| `out` | output | `ByteList`, its `size` set by the caller: the `Eth1Deposit` entries, one after another, in the array's order |

### Returns

- `LANTERN_OK`: `out` holds an entry for each log whose `removed` is false or absent.
- `LANTERN_INVALID_JSON`: the text is not one array of objects; a log without a `QUANTITY` `blockNumber`, without a `topics` array whose first item is the `DepositEvent` topic, or without a `DATA` `data`.
- `LANTERN_INVALID_DEPOSIT_LOG`: a log's `data` is not the encoding the deposit contract writes: 576 bytes, the five offsets 160, 256, 320, 384 and 512, then the lengths 48, 32, 8, 96 and 8 each before its bytes, the rest zero.
- `LANTERN_BUFFER_TOO_SMALL`: `out` has no room for an entry.

### Function does

- The entry: the log's `blockNumber`; `index` the little endian u64 of the fifth value; the `DepositData` of the first four values, `amount` their little endian u64.
- Takes the logs of the `DepositEvent` topic: keccak256 of `DepositEvent(bytes,bytes,bytes,bytes,bytes)`, `0x649bbc62d0e31342afea4e5cd82d4049e7e1ee912fc0889aa790803be39038c5`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 704 bytes on x86-64 (return address included), 704 bytes on ARM64, 720 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_eth1_deposit_logs`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `json`, `out`.

## Function `lantern_deposit_leaf`

hash_tree_root of a `DepositData`: the root of its four fields' roots (`pubkey` as 48 bytes, `withdrawal_credentials`, `amount`, `signature` as 96 bytes).

### Signature

```
lantern_deposit_leaf(data, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | `DepositData`: 184 bytes, as in `Eth1Deposit` |
| `out` | output | Root |

### Returns

- `LANTERN_OK`: `out` holds the root.

### Function does

- A leaf of the deposit tree is hash_tree_root of the deposit's `DepositData`.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 256 bytes on x86-64 (return address included), 256 bytes on ARM64, 448 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_deposit_leaf`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `data`, `out`.

## Function `lantern_deposit_tree_push`

Adds the leaf of the next deposit to the tree, as the deposit contract's deposit function does.

### Signature

```
lantern_deposit_tree_push(tree, leaf) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tree` | state | `DepositTree` |
| `leaf` | input | Root |

### Returns

- `LANTERN_OK`: the tree holds one leaf more.
- `LANTERN_INVALID_OVERFLOW`: it holds 2^`DEPOSIT_CONTRACT_TREE_DEPTH` - 1 leaves already.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 128 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_deposit_tree_push`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `tree`, `leaf`.

## Function `lantern_deposit_tree_root`

Computes the deposit contract's `get_deposit_root` from its compact `DepositTree`.

### Signature

```
lantern_deposit_tree_root(tree, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tree` | input | `DepositTree` |
| `out` | output | `Root` |

### Caller must

- Provide an 8-byte aligned input region of 1032 readable bytes and an 8-byte aligned output region of 32 writable bytes. Establish the extents independently of the buffer contents. Both regions must be non-wrapping. Keep the output disjoint from the input, code and stack.
- Establish the [core ABI entry requirements](../../lean/verification-scope.json) for the target, including readable and executable code and sufficient committed stack disjoint from the argument buffers. Protect the argument regions for the duration of the call. Inputs may be shared with readers. Concurrent calls require disjoint writable regions.
- Treat the tree count, branch roots, argument addresses and sizes as public. Calls that share these inputs must preserve the application's disclosure policy when preparing data, choosing when to call and using the result.

### Returns

- `LANTERN_OK` (`0`). The output holds the complete 32-byte deposit root.

### Function does

- Uses the low 32 count bits to select stored branch roots in the 32-level Merkle calculation. Mixes in all 64 count bits as eight little-endian bytes followed by 24 zero bytes. Every u64 count and every 32-byte branch root are accepted.
- Calls `lantern_e1_hash2` 65 times, including the final count mix-in. The helper calls `crypto_sha256` with a 64-byte input. The count determines the branch choices and which branch bytes are read.
- Initializes its temporary roots and writes all 32 output bytes. The result depends only on the input tree. The function preserves the core ABI's nonvolatile registers and memory outside its output and stack.

### Function never

- Changes the input tree, retains an argument pointer, or makes an OS call.
- Acquires resources, emits actions or leaves pending work.

### Limits

- Own stack use is at most 192 bytes on each ISA, including the return address on x86-64. The cumulative bound is 816 bytes on x86-64, 720 on ARM64 and 784 on RISC-V.
- Accessible output capacity is fixed at 32 bytes. The function always returns `0` under its entry contract.

### ABI

- Role: L0.
- Symbol: `lantern_deposit_tree_root`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). The status is returned by value.
- Argument order: `tree`, `out`.

### Reference

- [`Lantern.Reference.DepositTreeRoot.spec`](../../lean/Reference/LanternReference/DepositTreeRoot.lean) decodes the compact branch tree into EthLib's sparse tree and calls [pinned `EthLib.Consensus.DepositTree.getRoot`](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Consensus/DepositTree.lean#L386). The Lean adapter proves success for every u64 count. For counts below 2³² it also proves agreement with EthLib's `DepositTreeSnapshot.calculateRootOf`.

### Proofs

- [x86-64 `equal`, `publicTrace` and `nonVacuity` statements](../../tests/runner/lean/Registered/X86_64/lantern_deposit_tree_root/Statement.lean) for Linux, Windows and macOS.
- [ARM64 `equal`, `publicTrace` and `nonVacuity` statements](../../tests/runner/lean/Registered/ARM64/lantern_deposit_tree_root/Statement.lean) for Linux, Windows and macOS.
- [RV64 `equal`, `publicTrace` and `nonVacuity` statements](../../tests/runner/lean/Registered/RISCV64/lantern_deposit_tree_root/Statement.lean) for Linux.

The statements cover both presets using the pinned scalar SHA-256 implementation. Hardware-accelerated SHA-256 builds require separate proofs.

The RV64 Sail statement assumes that the code, input, output and stack fit the modeled RAM interval `[0x80000000, 0x100000000)` and that the initial machine state agrees with the ABI entry state. A production Linux process can place its user stack outside this interval. Applying the theorem to that process relies on correspondence between its virtual mappings and entry state and the Sail model. The linked checker establishes the exact code bytes and relative placements.

### Vector checks

The Phase 0 Eth1 vectors derive expected roots from `hash_tree_root(DepositDataList)` in consensus-specs v1.7.0-beta.5. [Pinned consensus-specs](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6)

Generate the vectors in an external directory. Use the tree vectors with the target's Phase 0 C runner and the state converter for the Lean reference.

```sh
vector_dir=/tmp/lantern-deposit-tree-vectors
tests/generator/run.sh "$vector_dir" phase0 eth1
lake build LanternReference.DepositTreeRoot
for preset in mainnet minimal; do
    python3 -I tests/generator/deposit_tree_root_vectors.py \
        "$vector_dir/$preset-phase0-eth1-tree.bin" \
        "$vector_dir/$preset-deposit-tree-root-state.bin"
done
lake env lean --run tests/runner/lean/DepositTreeRootVectors.lean \
    "$vector_dir/mainnet-deposit-tree-root-state.bin" \
    "$vector_dir/minimal-deposit-tree-root-state.bin"
```

For each target and preset, the C runner takes the vector directory and the corresponding `<preset>-phase0-eth1-tree.bin` filename. Check the unstripped linked runner with [the linked artifact checker](../../tests/runner/check_deposit_tree_root_linked.py), passing its target and preset. The checker reads the executable's code bytes, resolves the three direct hash-pair calls and the hash-pair call to pinned SHA-256, and reports both callee offsets.

## Function `lantern_deposit_proof`

The proof of the leaf at index against the root of the first count leaves: `DEPOSIT_CONTRACT_TREE_DEPTH` sibling hashes from the leaf up, then the count as a 32 byte little endian value, as process_deposit checks it with is_valid_merkle_branch of depth `DEPOSIT_CONTRACT_TREE_DEPTH` + 1.

### Signature

```
lantern_deposit_proof(leaves, count, index, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `leaves` | input | `ByteList`: the leaves from index 0, 32 bytes each |
| `count` | input | u64: the leaves of the tree, at most those of `leaves` |
| `index` | input | u64: below `count` |
| `scratch` | scratch | A buffer whose first u64 is its bytes: at least 8 + 16 * `count` + 32 |
| `out` | output | (`DEPOSIT_CONTRACT_TREE_DEPTH` + 1) * 32 bytes |

### Returns

- `LANTERN_OK`: `out` holds the proof.
- `LANTERN_INVALID_INDEX`: `index` is not below `count`, or `count` is above the leaves of `leaves`.
- `LANTERN_BUFFER_TOO_SMALL`: `scratch` is too small.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 160 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_deposit_proof`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6); every u64 argument is passed by its address.
- Argument order: `leaves`, `count`, `index`, `scratch`, `out`.

## Function `lantern_e1_abi_check`

Whether 576 bytes of a DepositEvent's data have the ABI layout of its five byte strings.

### Signature

```
lantern_e1_abi_check(data, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `data` | input | 576 bytes of public event data |
| `out` | output | u64 passed by address |

### Returns

- `LANTERN_OK` after writing the result, including when the event is malformed.

### Function does

- Checks the five big-endian ABI offsets and field lengths defined by ETHLIB's `DEPOSIT_EVENT_FIELDS`. Requires zero padding after the public key, amount and index.
- Writes 1 when these checks pass and 0 otherwise. The five values begin at offsets 192, 288, 352, 416 and 544 respectively.

### Caller must

- Provide 576 readable bytes at `data` and 8 writable bytes at `out`. Both regions must be 8-byte aligned, non-wrapping and disjoint.

### Function never

- Inspects the five field values or writes outside `out`.
- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1_abi_check`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `data`, `out`.

## Function `lantern_e1_close`

Finish the PartRef of an Eth1 request ByteList.

### Signature

```
lantern_e1_close(view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `view` | input | pointer to a little-endian u64 end offset |
| `out` | output | pointer to the 16-byte PartRef at byte 8 of the ByteList |

### Returns

- Returns `LANTERN_OK` (0).

### Caller must

- Subtract the ByteList base from the cursor just past the written payload.
  Store that public end offset in the input word. It must be at least 24.
- Provide readable input and writable output for the call, with exclusive
  access to the output. Keep both alive and the output apart from code and stack return data.

### Function does

- Writes the offset 24 and the payload length (end offset minus 24) in two
  consecutive little-endian words. An end offset of 24 denotes an empty payload.

### Function never

- Reads the payload or changes the ByteList capacity or payload.
- Calls another function or makes an OS call.

### Effects

- Retains no pointers and transfers no ownership.

### Limits

- Both pointers are 8-byte aligned. Their nonoverlapping 8-byte and 16-byte
  spans fit in the address space.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1_close`, local to the common object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Returns status in rax, x0 or a0. Changes rax on x86-64, x0, x9 and x10 on ARM64, and a0, t0 and t1 on RISC-V.
- Argument order: `view`, `out`.

### Reference

- [`E1Close.spec`](../../lean/Reference/LanternReference/E1Close.lean)
  uses [ETHLIB little-endian decoding](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean)
  and the Lantern ByteList header layout.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_e1_close/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_e1_close/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_e1_close/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends only on public addresses. The caller supplies the valid
  end offset and memory permissions. The loader preserves the code and ISA profile.
- [Linked checks](../../tests/runner/check_e1_close_linked.py) bind the two
  request builders and the instructions that compute their arguments.
  [Vectors](../../tests/runner/e1_close.c) exercise empty and nonempty payloads,
  page edges and end offsets up to the maximum unsigned 64-bit value.

## Function `lantern_e1_hash2`

SHA-256 of two 32-byte nodes.

### Signature

```
lantern_e1_hash2(left, right, out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `left` | input | 32 bytes |
| `right` | input | 32 bytes |
| `out` | output | 32 bytes |

### Caller must

- Pass 8-byte aligned, readable, non-wrapping 32-byte input buffer pointers `left` and `right` (`left % 8 = 0`, `Fits left 32`, `right % 8 = 0`, `Fits right 32`), and an 8-byte aligned, writable, non-wrapping 32-byte output buffer pointer `out` (`out % 8 = 0`, `Fits out 32`), byte-disjoint from `left` and `right` (`Apart left 32 out 32`, `Apart right 32 out 32`).
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with a stack pointer aligned per ABI and non-overlapping code, stack (`624` bytes on x86-64 including `512` for `crypto_sha256`, `528` bytes on ARM64 including `416` for `crypto_sha256`, `592` bytes on RISC-V including `480` for `crypto_sha256`), readable `left`/`right`, and writable `out` regions.

### Function does

- Allocates a 96-byte stack `ByteList` header + payload (`size = 88`, `offset = 24`, `count = 64`), copies the 32 bytes of `left` then the 32 bytes of `right` into the stack payload, invokes `crypto_sha256` (`asm-crypto` external callee bridge), writes the 32-byte SHA-256 digest (`EthLib.Consensus.DepositMerkleTree.hashPair` / `EthLib.Cryptography.Hash.Sha256.hash32`) to `out`, leaves all non-stack and non-`out` memory unchanged, restores callee-saved registers, and returns `LANTERN_OK` (`0`).

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1_hash2`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `left`, `right`, `out`.

### Reference

- `lean/Reference/LanternReference/E1Hash2.lean`: `Lantern.Reference.E1Hash2.spec` backed by `EthLib` (`EthLib.Consensus.DepositMerkleTree.hashPair` and `EthLib.Cryptography.Hash.Sha256.hash32` via `Lantern.Reference.ExternalBridge`), with `Lantern.Reference.E1Hash2.capacity` (`CapacityRulesOutTooSmall`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_e1_hash2.Equal`): `Lantern.X86_64.lantern_e1_hash2.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = fun _ _ => 20 + Crypto.X86_64.callSteps 64`, `stackBound = 624`, composed with `Lantern.Proofs.X86_64.CryptoCall.sha256_call`).
- **ARM64** (`LanternProofs.ARM64.lantern_e1_hash2.Equal`): `Lantern.ARM64.lantern_e1_hash2.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = fun _ _ => 9000`, `stackBound = 528`, composed with `Lantern.Proofs.ARM64.CryptoCall.sha256_call`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_e1_hash2.Equal`): `Lantern.RISCV64.lantern_e1_hash2.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = fun _ _ => 34 + 2 * (Crypto.RISCV64.callCode 64).length`, `stackBound = 592`, composed with `Lantern.Proofs.RISCV64.CryptoCall.sha256_call`).

## Function `lantern_e1_hex`

Writes two lowercase hex digits per input byte.

### Signature

```
lantern_e1_hex(size, view, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `size` | input | u64 byte count, passed by address |
| `view` | input | `size` bytes |
| `out` | output | room for twice `size` bytes |

### Returns

- `LANTERN_OK` after writing the digits in input order.

### Function does

- Encodes the high nibble before the low nibble, matching ETHLIB's `EthLib.Base.byteHexDigits`.
- Treats the input bytes as public.

### Caller must

- Pass three 8-byte aligned addresses with non-wrapping spans.
- Provide 8 readable bytes at `size`, the specified count of readable bytes at `view`, and twice the count in writable bytes at `out`.
- Keep the output span disjoint from both input spans.

### Function never

- Adds a prefix or terminator.
- Reads the input bytes or writes output when the count is zero.
- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1_hex`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `size`, `view`, `out`.

## Function `lantern_e1_qty`

Encodes a u64 as a JSON-RPC quantity.

### Signature

```
lantern_e1_qty(value, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `value` | input | u64 passed by address |
| `out` | output | 32 bytes |

### Returns

- `LANTERN_OK` after writing the quantity and its length.

### Function does

- Encodes the public value as `0x` followed by lowercase hexadecimal digits without leading zeros, matching ETHLIB's `EthLib.Base.hexNat 0`. Zero encodes as `0x0`.
- Stores the length in the first eight bytes of `out` and writes the text at the end of the record. A length of `n` places the first character at byte `32 - n`.

### Caller must

- Pass a readable 8-byte input and a writable 32-byte output. Both regions must be 8-byte aligned, non-wrapping and disjoint.

### Function never

- Adds a terminator or writes outside the output record.
- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1_qty`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `value`, `out`.

## Function `lantern_e1_qty_in`

Reads a QUANTITY string at a cursor.

### Signature

```
lantern_e1_qty_in(cursor) -> (cursor, value)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `cursor` | input | the JSON text |

### Function does

- Returns the cursor after the string and its value, or a cursor of 0 when the bytes are not "0x" and 1 to 16 hex digits with no leading zero.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_e1_qty_in`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- The value comes back in x1 on ARM64, rsi on x86-64 and a1 on RISC-V; the cursor in x0, rdi, a0.
- Registers it changes, on ARM64, x86-64, RISC-V: x0 to x3, x9 to x11; rax, rcx, rdx, rsi, rdi, r8, r9; a0 to a3, t0 to t4.
- Argument order: `cursor`.

## Type `Eth1Block`

What lantern_eth1_block reads of an execution block.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `number` | u64 | The block's number |
| 8 | `timestamp` | u64 | |
| 16 | `deposit_count` | u64 | The deposits of the contract after the block |
| 24 | `hash` | Hash32 | |
| 56 | `deposit_root` | Root | get_deposit_root after the block |
| 88 | | | Size |

## Type `Eth1Deposit`

One deposit that lantern_eth1_deposit_logs reads from a DepositEvent log.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `block_number` | u64 | The block of the log |
| 8 | `index` | u64 | The deposit's index in the contract |
| 16 | `data` | `DepositData` | 184 bytes: `pubkey` 48, `withdrawal_credentials` 32, `amount` 8, `signature` 96 |
| 200 | | | Size |

## Type `DepositTree`

The deposit tree of the deposit contract, as the eth1 follower keeps it.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `count` | u64 | The leaves pushed |
| 8 | `branch` | `DEPOSIT_CONTRACT_TREE_DEPTH` Roots | The deposit contract's `branch`: at level i the root of the last whole subtree of 2^i leaves |
| 8 + 32 * `DEPOSIT_CONTRACT_TREE_DEPTH` | | | Size |

## Test vectors

- Lantern's cases `<preset>-phase0-eth1-<kind>.bin` (`requests`, `block`, `logs`, `tree`), made by tests/generator/eth1.py:
  - Requests: block numbers, `latest`, address and block ranges, and the JSON the rules above give.
  - Blocks: eth_getBlockByNumber results that Python's `json` module writes with several spacings and member orders and with members the parser skips; texts with a bad `QUANTITY` or `DATA`.
  - Logs: arrays of logs whose `data` is the ABI encoding of random `DepositData` and indices, with `removed` absent and false; logs with `removed` true, another topic, a non canonical encoding, and bad JSON.
  - The tree: random `DepositData` lists; lantern_deposit_leaf of each must be the spec's hash_tree_root; after each push the root must be the spec's (hash_tree_root of the list, as process_deposit checks it), and each proof of a leaf below a count must pass is_valid_merkle_branch against the root of the first `count` leaves.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_eth_get_block_by_number`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_eth_get_deposit_logs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_eth1_block`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_eth1_deposit_logs`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_deposit_leaf`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_deposit_tree_push`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_deposit_tree_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ | ✅ |
| ARM64 | ✅ | ✅ | ✅ | ✅ |
| RISC-V | ✅ |  |  | ✅ |

### `lantern_deposit_proof`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_e1_abi_check`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `lantern_e1_close`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `lantern_e1_hash2`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `lantern_e1_hex`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `lantern_e1_qty`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  | ✅ |
| ARM64 |  |  |  | ✅ |
| RISC-V |  |  |  | ✅ |

### `lantern_e1_qty_in`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
