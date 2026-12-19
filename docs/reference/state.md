# Beacon state buffers

Copies of states, and their hash caches.

## Contents

### Functions

- [`lantern_beacon_state_copy_size`](#function-lantern_beacon_state_copy_size): the buffer size of a copy of a state with room.
- [`lantern_beacon_state_copy`](#function-lantern_beacon_state_copy): copies a state into a new buffer with room in its lists.
- [`lantern_copy`](#function-lantern_copy): copies bytes.
- [`lantern_state_cache_size`](#function-lantern_state_cache_size): the bytes of a hash cache for a number of validators.
- [`lantern_state_cache_init`](#function-lantern_state_cache_init): lays out an empty hash cache.
- [`lantern_state_root`](#function-lantern_state_root): the hash tree root of a state, from a hash cache it brings up to date.
- [`lantern_state_root_pool`](#function-lantern_state_root_pool): lantern_state_root, with the large trees hashed by jobs on a pool of threads.
- [`lantern_sr_root`](#function-lantern_sr_root): lantern_state_root with a pool or none.
- [`lantern_sr_hash`](#function-lantern_sr_hash): SHA-256 of two 32-byte nodes.
- [`lantern_sr_layout`](#function-lantern_sr_layout): lays out the trees of a StateCache for a number of validators.
- [`lantern_sr_tree`](#function-lantern_sr_tree): the root of one field of a state, from its CacheTree.
- [`lantern_sr_spine`](#function-lantern_sr_spine): the root of a progressive list from its spine of CacheTrees, one for each level.
- [`lantern_sr_top`](#function-lantern_sr_top): the root of a BeaconState, a progressive container, from the roots of its fields in the work area.
- [`lantern_sr_level`](#function-lantern_sr_level): one level of the spine of a BeaconState, hashed in place to its root, with the siblings on one leaf's path.
- [`lantern_sr_levels_used`](#function-lantern_sr_levels_used): the levels of the spine of a BeaconState that hold fields.
- [`lantern_sr_job`](#function-lantern_sr_job): a job of lantern_sr_tree: the leaves and lower levels of a range.
- [`lantern_sr_leaves`](#function-lantern_sr_leaves): the leaves of a range of a CacheTree.
- [`lantern_sr_levels`](#function-lantern_sr_levels): the parents of dirty nodes, level by level, of a range of a CacheTree.
- [`lantern_sr_post`](#function-lantern_sr_post): the root of a CacheTree from its top.
- [`lantern_sr_clean`](#function-lantern_sr_clean): empties a CacheTree after a failure.
- [`lantern_sr_zeros`](#function-lantern_sr_zeros): the zero hash of each depth from 0 to 40.
- [`lantern_zero`](#function-lantern_zero): writes zero bytes.

### Types

- [`StateRoom`](#type-stateroom): the free entries a copy gives each list of the state.
- [`StateCache`](#type-statecache): the Merkle trees of the large fields of the last state hashed.
- [`CacheTree`](#type-cachetree): the tree of one field.
- [`SrCtx`](#type-srctx): the work of lantern_sr_tree on one tree, or of one job on a range of it.

## Spec

- Document: ARCHITECTURE.md section 6, "Memory preparation": the resize function of a type.
- Section: lantern's own functions. The state transition appends to the lists of a `BeaconState` within the room of their parts.
- lantern_state_root: `hash_tree_root` of ssz-specs v0.1.0, as [asm-ssz](https://github.com/bitminetech/asm-ssz/blob/3c8c9b405efe432bc0153aa3d0a9a5d31e6d3328/docs/reference/merkleization.md) gives it: `merkleize` with the zero hashes of each depth, and `mix_in_length` for a list.

## Function `lantern_beacon_state_copy_size`

Computes the bytes needed to copy a state with the requested free space.

### Signature

```
lantern_beacon_state_copy_size(state, room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | Pointer to a `BeaconState` |
| `room` | input | Pointer to an 80-byte `StateRoom` |
| `size` | output | Pointer to a u64 |

### Returns

- `LANTERN_OK` with the required byte count in `size`.
- `LANTERN_INVALID_OVERFLOW` if the required byte count exceeds the largest u64. The output word stays unchanged.

### Caller must

- Provide a valid state of the selected preset and fork with its full buffer extent in the first word. The fixed prefix must fit. Part offsets are multiples of eight and follow the fixed prefix in field order without overlap. Each part's used bytes fit before the end of the buffer.
- Each nested entry begins with its size in bytes, at least eight and divisible by eight. The execution payload header or bid has at most one entry.
- Keep both inputs stable and readable. Provide exclusive write access to the output word, separate from the inputs and the linked descriptor table. Use 8-byte aligned pointers with nonwrapping extents.
- Treat counts, offsets, nested lengths and room requests as public. The caller controls preparation, call timing and use of the result.

### Function does

- Starts with the fixed prefix. For each part, adds the bytes already in use and the requested number of extra entries times the entry capacity. Applies the part's minimum capacity and rounds up to eight bytes before adding to the total.
- Walks nested entries by their size words. Reserves full capacity for an execution payload header or bid and for the expected withdrawals in Gloas.
- Checks multiplication, addition, rounding and the running total before publishing the result.

### Function never

- Writes outside the output word, modifies an input, calls another function or makes an OS call.

### Limits

- The x86-64 implementation uses 8 bytes of stack for the return address. ARM64 and RISC-V use no stack. The step bound is 32 plus 64 per part and 10 per nested entry.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_beacon_state_copy_size` in the object of every fork, with `_` before it on macOS; `lantern_beacon_state_copy_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `room`, `size`.

### Reference

- The [sizing reference](../../lean/Reference/LanternReference/StateCopySize.lean) uses Lantern's portable layout and ETHLIB preset bounds. The [reference vectors](../../tests/runner/lean/StateCopySizeVectors.lean) check both presets and all eight forks.
- The [linked checks](../../tests/runner/check_beacon_state_copy_size_linked.py) bind the relocated instructions, read-only descriptor table, call destinations and status checks. The proof covers the sizing function under the caller requirements above.

### Proofs

- The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_beacon_state_copy_size/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_beacon_state_copy_size/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_beacon_state_copy_size/Statement.lean).

## Function `lantern_beacon_state_copy`

Copies state into out, with the parts laid out in field order and room after the entries of each.

### Signature

```
lantern_beacon_state_copy(state, room, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `room` | input | `StateRoom` |
| `out` | output | `BeaconState` |

### Returns

- `LANTERN_OK` means the copy is complete.
- `LANTERN_INVALID_OVERFLOW` means the requested layout exceeds the largest u64. This takes precedence over a short destination.
- `LANTERN_BUFFER_TOO_SMALL` means the destination cannot hold the required layout.

### Caller must

- Pass a valid, aligned `BeaconState` for the selected preset and fork, with the parts in field order. The accessible source extent must match the size word and cover all live entries and nested headers.
- Supply an aligned 80-byte `StateRoom`. Set the first word of the aligned destination to its accessible size, at least eight bytes.
- Keep the entire destination separate from the state, room and linked descriptor table.

### Function does

- On success, copies the fixed fields and live entries, replacing the part offsets with those from `lantern_beacon_state_copy_size`. The last part has the remaining capacity.
- Keeps the destination size word on every return. On failure the rest of the output can be partially written and must be discarded.
- Reads the linked layout once. Flat lists use the count and stride. Nested lists use the sum of their live entry sizes.

### Function never

- Changes either input or writes outside the output payload.
- Makes an OS call.

### Limits

- The stack bound is eight bytes on x86-64 for the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_beacon_state_copy` in the object of every fork, with `_` before it on macOS; `lantern_beacon_state_copy` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `room`, `out`.

### Reference

- The [copy reference](../../lean/Reference/LanternReference/BeaconStateCopy.lean) uses the [portable layout and ETHLIB bounds](../../lean/Reference/LanternReference/StateCopySize.lean). The [reference vectors](../../tests/runner/lean/BeaconStateCopyVectors.lean) check both presets and all eight forks.
- The [linked checks](../../tests/runner/check_beacon_state_copy_linked.py) bind the relocated instructions, descriptor table, caller destinations and status checks. Callers and the loading environment establish the input, ownership, layout, mapping and ABI preconditions above.

### Proofs

- The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_beacon_state_copy/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_beacon_state_copy/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_beacon_state_copy/Statement.lean).

## Function `lantern_copy`

Copies n bytes from src to dst.

### Signature

```
lantern_copy(dst, src, n) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `dst` | output | n bytes |
| `src` | input | n bytes |
| `n` | input | u64 in a register |

### Caller must

- Pass non-wrapping `n`-byte spans for `dst` (`Fits dst n`) and `src` (`Fits src n`), with `dst` and `src` either byte-disjoint (`Apart dst n src n`) or ordered (`dst ≤ src`) so ascending copy preserves unread source bytes.
- Satisfy the core ABI entry contract (`Lantern.Proofs.{X86_64,ARM64,RISCV64}.Contract.Admissible`) with an ABI-aligned stack pointer and non-overlapping code, stack, and writable `dst` regions.

### Function does

- Reads bytes `src[0 .. n - 1]`, copies them to `dst[0 .. n - 1]` (`HoldsBytes m' dst (bytesAt m src n)`), and leaves all memory outside `Within dst n` unchanged. Returns no status (`void`).

### Function never

- Reads or writes outside `src[0 .. n - 1]` and `dst[0 .. n - 1]`.
- Makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_copy`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6). It returns no status.
- Argument order: `dst`, `src`, `n`.

### Reference

- `lean/Reference/LanternReference/Copy.lean`: `Lantern.Reference.Copy.spec` (`Spec.noStatus`, `Fits a.dst a.n ∧ Fits a.src a.n ∧ (Apart a.dst a.n a.src a.n ∨ a.dst ≤ a.src)`).

### Proofs

- **x86-64** (`LanternProofs.X86_64.lantern_copy.Equal`): `Lantern.X86_64.lantern_copy.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = a.n + 4`, `stackBound = 8`).
- **ARM64** (`LanternProofs.ARM64.lantern_copy.Equal`): `Lantern.ARM64.lantern_copy.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = 9 * (a.n / 64) + 4 * (a.n % 64) + 4`, `stackBound = 0`).
- **RISC-V** (`LanternProofs.RISCV64.lantern_copy.Equal`): `Lantern.RISCV64.lantern_copy.{equal, publicTrace, nonVacuity, stepBound, machine}` (`stepBound = if a.dst % 8 = 0 ∧ a.src % 8 = 0 then 13 * (a.n / 32) + 7 * ((a.n % 32) / 8) + 7 * (a.n % 8) + 9 else 7 * a.n + 5`, `stackBound = 0`).

## Function `lantern_state_cache_size`

The bytes of a `StateCache` for a number of validators.

### Signature

```
lantern_state_cache_size(validators, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | u64 |
| `size` | output | u64 |

### Caller must

- Supply a validator count at most ETHLIB's `VALIDATOR_REGISTRY_LIMIT` and disjoint 8-byte-aligned buffers.

### Returns

- `LANTERN_OK`, always.

### Function does

- The header, then for each tree of the [`StateCache`](#type-statecache) table in order: its nodes, 32 bytes for each of ceil(capacity / 2^k) nodes at each level k from 0 up to the level of one node; its dirty bits, ceil(nodes of the level / 64) u64 at each level; and its copies, `copy` bytes for each of `capacity` leaves.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 32 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_state_cache_size` in the object of every fork, with `_` before it on macOS; `lantern_state_cache_size` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `validators`, `size`.

### Reference

The [sizing reference](../../lean/Reference/LanternReference/StateCacheSize.lean) uses ETHLIB's validator bound and the selected fork and preset. It counts bytes using Lantern's [cache layout](../../lean/Reference/LanternReference/SrLayout.lean). The table address comes from linked code. The caller supplies only the two pointers in the signature.

### Proofs

- The [shared proof](../../lean/Proofs/LanternProofs/StateCacheSize.lean) establishes the input and output obligations of [`lantern_sr_layout`](#function-lantern_sr_layout) with a null tree pointer. The wrapper returns the helper's status and writes only the size outside its stack.
- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_state_cache_size/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_state_cache_size/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_state_cache_size/Statement.lean) include the nested execution, register preservation, access and control traces and total stack bounds. Including the helper, the limits are 128 bytes on x86-64 and 32 on ARM64 and RISC-V.
- The caller provides valid public arguments, execution authority and a separate stack. The loader provides the checked code and read-only descriptor table. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively. Scalar RISC-V Sail requires a readable 32-byte fetch window for the 30-byte function.
- The [linked checker](../../tests/runner/check_state_cache_size_linked.py) resolves the table reference and call in each binary. The [guarded vectors](../../tests/runner/state_cache_size.c) exercise the wrapper and helper together using the [layout cases](../../tests/generator/sr_layout.py).

## Function `lantern_state_cache_init`

Lays out an empty `StateCache` for a number of validators.

### Signature

```
lantern_state_cache_init(validators, cache) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | u64 |
| `cache` | output | `StateCache`, its `size` set by the caller |

### Caller must

- Supply a validator count at most ETHLIB's `VALIDATOR_REGISTRY_LIMIT` and disjoint 8-byte-aligned buffers. The cache must contain at least the 8-byte capacity word. Set that word to the number of bytes available, including the word itself.

### Returns

- `LANTERN_OK`: `cache` is empty.
- `LANTERN_BUFFER_TOO_SMALL`: the `size` of `cache` is below what lantern_state_cache_size gives.

### Function does

- Leaves the entire cache unchanged when the capacity is too small.
- On success, preserves `size`, clears `pool` and leaves node storage, data storage and surplus capacity untouched.
- Writes `validators` and each `CacheTree` with the capacity of the table, `count` 0, the offsets of lantern_state_cache_size's order, and every dirty bit 0.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 48 bytes on x86-64 (return address included), 48 bytes on ARM64, 48 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_state_cache_init` in the object of every fork, with `_` before it on macOS; `lantern_state_cache_init` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `validators`, `cache`.

### Reference

The [initializer reference](../../lean/Reference/LanternReference/StateCacheInit.lean) uses the same ETHLIB validator bound and fork-specific [size calculation](../../lean/Reference/LanternReference/StateCacheSize.lean) as `lantern_state_cache_size`. The linked image supplies the preset and descriptor table.

### Proofs

- The [shared proof](../../lean/Proofs/LanternProofs/StateCacheInit.lean) covers both calls to [`lantern_sr_layout`](#function-lantern_sr_layout). The first computes the required size on the stack. The second fills the tree descriptors and clears the dirty words only if the cache fits.
- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_state_cache_init/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_state_cache_init/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_state_cache_init/Statement.lean) cover both return paths, register preservation, memory accesses and control flow. Including the helper, the stack bounds are 144 bytes on x86-64 and 48 bytes on ARM64 and RISC-V.
- The caller supplies valid public inputs, execution authority and a separate stack. The loader supplies checked code and a read-only table. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively. Scalar RISC-V Sail requires a readable 92-byte fetch window for the 90-byte function.
- The [linked checker](../../tests/runner/check_state_cache_init_linked.py) resolves both calls and the table in each binary. The [guarded vectors](../../tests/runner/state_cache_init.c) exercise the capacity boundary using the [layout cases](../../tests/generator/sr_layout.py).

## Function `lantern_state_root`

hash_tree_root(state), from the trees of a `StateCache`, which it brings up to that state.

### Signature

```
lantern_state_root(state, cache, scratch, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `cache` | state | `StateCache`, or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |

### Returns

- `LANTERN_OK`: `out` holds the root.
- `LANTERN_BUFFER_TOO_SMALL`: with a cache, `scratch` has fewer than `LANTERN_SCRATCH_FIXED` bytes; else as ssz_hash_tree_root.

### Caller must

- Pass a valid `BeaconState` value in `state`.
- Pass a `cache` that lantern_state_cache_init laid out, with the same preset.
- Keep `cache` apart from `state`, `scratch` and `out`.

### Function does

- lantern_sr_root with the cache's `pool`, or with none when `cache` is 0: with a pool, the jobs of lantern_state_root_pool, and the same root.
- With `cache` 0, in phase0, when a field of a tree has more leaves than the tree's capacity, or in gloas when a progressive list needs more than `SR_SPINE_LEVELS` levels: ssz_hash_tree_root of the state, with the cache left as it is.
- Else, before gloas, merkleize of the roots of the state's fields:
  - A field of a tree: its leaves are its chunks for a list or vector of basic values, the last padded with zeros, or the hash tree root of each element for a list of containers. With n leaves, a leaf at an index of at least `count`, or whose chunk or element bytes (`copy` bytes) differ from the tree's, takes the new chunk or root, its copy takes the element's bytes, and it is dirty; with n below `count`, leaf n - 1 is dirty too. Level by level, each node with a dirty child takes the hash of its two children, a child past the ceil(n / 2^k) nodes of level k being the zero hash of depth k, and is dirty; the child's bit clears. The node at level ceil(log2(n)), hashed with the zero hash of each depth up to the depth of the field's limit, is the root of a vector; a list's is mixed with its length. With n 0, the zero hash of the limit's depth. `count` takes n.
  - Another field: ssz_hash_tree_root of its type: an inline value (Uint64, Bytes32, JustificationBits, Fork, BeaconBlockHeader, Eth1Data, Checkpoint, SyncCommittee), or the nested value of the part of latest_execution_payload_header.
- Else, in gloas, where the state is a progressive container: lantern_sr_top of the roots of the state's fields:
  - A vector or list of a tree: its root as above.
  - A progressive list (validators, balances, both epoch participations, inactivity_scores, pending_deposits, pending_partial_withdrawals, pending_consolidations, builders, builder_pending_withdrawals, payload_expected_withdrawals): lantern_sr_spine of its spine of trees.
  - Another field: ssz_hash_tree_root of its type: an inline value (as above, and ExecutionPayloadAvailability), or the nested value of the part of latest_execution_payload_bid.
- The root is that of ssz_hash_tree_root of the state for any contents an earlier call left in the cache: the cache changes only the time.

### Function never

- Writes outside `cache`, `scratch`, `out` and its own stack.
- Makes an OS call other than through lantern_shell_pool_run, with the cache's pool.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V: it goes on to lantern_sr_root with no pool.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_state_root` in the object of every fork, with `_` before it on macOS; `lantern_state_root` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `cache`, `scratch`, `out`.

## Function `lantern_state_root_pool`

hash_tree_root(state) as lantern_state_root gives it, with the large trees hashed by jobs on a pool of threads.

### Signature

```
lantern_state_root_pool(state, cache, scratch, out, pool) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `cache` | state | `StateCache`, or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |
| `pool` | state | [`ShellPool`](shell.md#type-shellpool) of lantern_shell_pool_start, or 0 |

### Returns

- As lantern_state_root.

### Caller must

- As lantern_state_root.
- Keep `pool` free of other runs while it runs; the pool's threads read `state` and write `cache` and the end of `scratch`.

### Function does

- Gives the root, the status and the cache that lantern_state_root gives, for every pool: each tree of at least 2 x `SR_JOB_MIN` (4096) leaves is split by lantern_sr_tree into jobs on the pool.
- With `pool` 0: lantern_state_root.

### Function never

- Makes an OS call other than through lantern_shell_pool_run.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_<fork>_state_root_pool` in the object of every fork, with `_` before it on macOS; `lantern_state_root_pool` inside the object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `cache`, `scratch`, `out`, `pool`.

## Function `lantern_sr_root`

lantern_state_root with a pool or none.

### Signature

```
lantern_sr_root(state, cache, scratch, out, pool) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `state` | input | `BeaconState` |
| `cache` | state | `StateCache`, or 0 |
| `scratch` | scratch | `Scratch` |
| `out` | output | Bytes32 |
| `pool` | state | `ShellPool`, or 0 |

### Returns

- As lantern_state_root.

### Function does

- The steps of lantern_state_root (Function does there); each field of a tree goes to lantern_sr_tree with `pool`, and in gloas each progressive list to lantern_sr_spine with `pool`.

### Function never

- Makes an OS call other than through lantern_shell_pool_run.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_root`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `state`, `cache`, `scratch`, `out`, `pool`.

## Function `lantern_sr_hash`

Hash the ordered pair of 32-byte state-tree roots.

### Signature

```
lantern_sr_hash(pair, length, header, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `pair` | input | 64 bytes, left root followed by right root |
| `length` | input | u64 equal to 64 |
| `header` | output | 24-byte ByteList header |
| `out` | output | 32-byte root |

### Returns

- `LANTERN_OK`. The digest and header are complete.

### Caller must

- Provide 8-byte aligned pointers. The pair immediately follows the header in one 88-byte allocation. The length and digest are separate from the allocation and each other.
- Stage both roots in the pair before the call. This allows an in-place tree reduction to write the digest to a former child slot. Each job uses its own area.

### Function does

- Writes size 88, offset 24 and count 64 into the header, then writes ETHLIB's hash of the ordered pair into `out`.
- Calls the serial `crypto_sha256` from pinned asm-crypto under the link name `crypto_sr_sha256` in both profiles. The binding check compares the loaded callee with the serial model.

### Function never

- Writes the pair or the length.
- Makes an OS call or retains any pointer.
- Branches on the roots or uses their contents to select addresses.

### Limits

- Stack including SHA-256 and return addresses is at most 528 bytes on x86-64, 432 on ARM64 and 496 on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_hash`, local to each fork object from Phase 0 through Gloas.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `pair`, `length`, `header`, `out`.

## Function `lantern_sr_layout`

Computes the [StateCache](#type-statecache) footprint and optionally initializes its tree storage.

### Signature

```
lantern_sr_layout(validators, table, size, trees) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `validators` | input | u64 validator count |
| `table` | input | the constant tree descriptors for the fork and preset |
| `size` | output | u64 footprint including the 24-byte StateCache prefix |
| `trees` | output | raw tree storage beginning at StateCache offset 24, or null for sizing |

### Returns

- `LANTERN_OK` after writing the footprint.

### Caller must

- Supply aligned pointers and a validator count at most ETHLIB's `VALIDATOR_REGISTRY_LIMIT`.
- Supply the linked table for the requested fork and preset. It begins with the fixed header size in bytes and two reserved zero words. Each six-word row holds the rounding bias, right shift, fixed capacity (zero for a validator-dependent capacity), copy width, preceding spine leaves and maximum capacity at this level. The table has one row per [tree](#type-statecache).
- For initialization, first check the allocation against the sizing result. Pass the disjoint raw region of the computed length minus 24. The helper receives no size header for this region.

### Function does

- Compute the capacities and offsets in the order of [state cache sizing](#function-lantern_state_cache_size). A zero-capacity tree has no nodes or dirty words.
- When supplied, write the tree headers with zero counts and clear each dirty word. Leave nodes and copies untouched.

### Function never

- Reads existing tree storage, retains an argument pointer or makes calls.

### Limits

- Stack including the return address uses 96 bytes on x86-64 and zero bytes on ARM64 and RISC-V.

### ABI

- Role L0. Local symbol `lantern_sr_layout`. The core ABI takes four pointers in signature order and returns status in the integer return register.

### Reference

The [cache layout reference](../../lean/Reference/LanternReference/SrLayout.lean) uses ETHLIB preset parameters and the validator registry limit. Lantern defines the descriptor format, offsets and dirty bit storage.

### Proofs

- The [shared traversal proof](../../lean/Proofs/LanternProofs/SrLayout/Run.lean) accounts for every row, the ceiling divisions at each level, the optional copies and every cleared word. The null pointer case writes only the footprint.
- The expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sr_layout/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sr_layout/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sr_layout/Statement.lean) cover the return status, memory changes, ABI, access and control traces and resource bounds. They assume valid mappings and public inputs. The x86-64 and ARM64 models omit the x87 control word and FPCR respectively. RISC-V uses scalar Sail RAM.
- The [linked checker](../../tests/runner/check_sr_layout_linked.py) checks the descriptor table, the helper and calls from both size and initialization routines. [Vectors](../../tests/runner/sr_layout.c) exercise sizing and initialization with guarded buffers.

## Function `lantern_sr_tree`

The root of one field of a state, from its CacheTree, with jobs on a pool for a large tree.

### Signature

```
lantern_sr_tree(tree, data, count, bytes, descriptor, depth, list, root, pool) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `tree` | state | [`CacheTree`](#type-cachetree) |
| `data` | input | the elements |
| `count` | input | u64 in a register: the elements |
| `bytes` | input | u64 in a register: the bytes of an element of a basic type, or 0 for containers |
| `descriptor` | input | the asm-ssz type descriptor of the containers |
| `depth` | input | u64 in a register: the depth of the limit |
| `list` | input | u64 in a register: 1 for a list, whose root mixes in the count |
| `root` | output | 32 bytes |
| `pool` | state | `ShellPool`, or 0 |

### Returns

- 0: `root` holds the root.
- 1: the leaves pass the tree's capacity.
- A status of ssz_hash_tree_root of asm-ssz.

### Function does

- Hashes again only the leaves that changed and the nodes above them, and records the new leaves: lantern_sr_leaves of every leaf, lantern_sr_levels from level 0, then lantern_sr_post.
- With fewer leaves n than the tree's `count`: leaf n - 1 is dirty first.
- With a pool and n of at least 2 x `SR_JOB_MIN`: jobs of R leaves, R the larger of `SR_JOB_MIN` and the power of two at or above ceil(n / `SR_JOBS_MAX`), so at most `SR_JOBS_MAX` (64) jobs. Job j takes leaves j R to the lower of (j + 1) R and n, and levels 0 to log2(R) - 7, in a region of `SR_JOB_BYTES` (12288) bytes at the end of the scratch's front: its SrCtx, its area of zero hashes and hash input, and 7936 bytes of scratch. The ranges of the jobs at each of those levels are whole words of dirty bits apart, so no two jobs write one byte. lantern_shell_pool_run runs them; then lantern_sr_levels from level log2(R) - 6 over all leaves, then lantern_sr_post.
- No pool, fewer leaves, or a front too short for the regions: the work of one thread.
- A job that fails: lantern_sr_clean, then the work of one thread from no leaves. A failure there: lantern_sr_clean and its status.
- The root is the same for every pool and every order of the jobs.

### Function never

- Makes an OS call other than through lantern_shell_pool_run.

### Limits

- Stack of its own: 288 bytes on x86-64 (return address included), 288 bytes on ARM64, 288 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_tree`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the cache in x20, rbp, s2; the scratch, its front's size set, in x21, r12, s3; the work area in x23, r14, s5.
- On x86-64, `bytes` and `descriptor` share rcx (a descriptor is an address above 4095), and r8 holds `depth` + 256 for a list; `root` is in r9.
- `pool` is in x8, rax, t6.
- Argument order: `tree`, `data`, `count`, `bytes`, `descriptor`, `depth`, `list`, `root`, `pool`.

## Function `lantern_sr_spine`

The root of a progressive list from its spine of CacheTrees, one for each level.

### Signature

```
lantern_sr_spine(spine, data, count, bytes, descriptor, root, pool) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `spine` | state | [`CacheTree`](#type-cachetree)s: tree k for level k, of 4^k leaves |
| `data` | input | the elements |
| `count` | input | u64 in a register: the elements |
| `bytes` | input | u64 in a register: the bytes of an element of a basic type, or 0 for containers |
| `descriptor` | input | the asm-ssz type descriptor of the containers |
| `root` | output | 32 bytes |
| `pool` | state | `ShellPool`, or 0 |

### Returns

- 0: `root` holds the root.
- 1: the leaves pass a tree's capacity, or need more than `SR_SPINE_LEVELS` levels.
- A status of ssz_hash_tree_root of asm-ssz.

### Function does

- From the last level that holds leaves down to level 0: the level's root from lantern_sr_tree at depth 2k, hashed on the left of the spine's root after it, which starts as 32 zero bytes.
- Then mixes in the count: the root of a ProgressiveList.

### Function never

- Makes an OS call other than through lantern_shell_pool_run.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_spine`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the cache in x20, rbp, s2; the scratch, its front's size set, in x21, r12, s3; the work area in x23, r14, s5.
- On x86-64, `bytes` and `descriptor` share rcx (a descriptor is an address above 4095), and `root` is in r9.
- `root` is in x7, r9, a7; `pool` is in x8, rax, t6.
- Argument order: `spine`, `data`, `count`, `bytes`, `descriptor`, `root`, `pool`.

## Function `lantern_sr_top`

The root of a BeaconState, a progressive container, from the roots of its fields in the work area.

### Signature

```
lantern_sr_top(out)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `out` | output | 32 bytes |

### Function does

- From the last level of the spine that holds fields (lantern_sr_levels_used) down to level 0: the level is hashed in place to its root (lantern_sr_level); the level's root is hashed on the left of the spine's root after it, which starts as 32 zero bytes.
- Then mixes in the active fields word, bit i for field i of the `SR_COUNT` fields.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_top`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the work area, with the field roots in its leaves, in x23, r14, s5.
- Argument order: `out`.

## Function `lantern_sr_level`

One level of the spine of a BeaconState, hashed in place to its root, with the siblings on one leaf's path.

### Signature

```
lantern_sr_level(k, leaf, out) -> (cursor, root)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `k` | input | u64 in a register: the level, at most the last that holds fields |
| `leaf` | input | u64 in a register: the index in the level of one of its leaves, or all ones for none |
| `out` | output | the siblings on that leaf's path, 32 bytes each; 0 with `leaf` all ones |

### Function does

- The level's 4^k leaves are the work area's leaves from leaf (4^k - 1) / 3; those past the `SR_COUNT` fields are the zero hash. Hashes them in place up to depth 2k, a node past the nodes of a depth being the zero hash of that depth, so the level's root ends at its first leaf.
- With `leaf` not all ones: before each depth is hashed, the sibling of the node on the leaf's path (a node, or the zero hash of the depth) goes to `out` on; 2k roots, from the leaf up.
- Returns `cursor`, `out` after the roots written, and `root`, the address of the level's root in the work area.

### Function never

- Writes outside the work area's leaves of the level, `out` and its own stack.
- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_level`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it reads, on ARM64, x86-64, RISC-V: the work area, with the field roots in its leaves and the zero hashes, in x23, r14, s5.
- The values come back on ARM64 in x0 and x1; on x86-64 in rax and rdx; on RISC-V in a0 and a1.
- Argument order: `k`, `leaf`, `out`.

## Function `lantern_sr_levels_used`

Count the progressive windows occupied by Gloas BeaconState fields.

### Signature

```
lantern_sr_levels_used(count) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `count` | output | Pointer to one writable little-endian u64 |

### Returns

- `LANTERN_OK` (0) on every admitted call.

### Caller must

- Supply a public eight-byte-aligned address for eight writable bytes that fit in the address space and are disjoint from code, constants and the callee stack. The previous contents may be arbitrary.

### Function does

- Write 4. Window sizes 1, 4, 16 and 64 cover all 46 fields. An assembly guard rejects a change to `SR_COUNT` until the specialization is reviewed.

### Function never

- Reads the previous value, calls another function or makes an OS call.

### Effects

- Only the output word changes in caller memory. The instruction path is fixed.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_levels_used`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Registers it uses besides the status register and the output argument register: x9 on ARM64, a2 on RISC-V, none on x86-64.

### Reference

[SrLevelsUsed](../../lean/Reference/LanternReference/SrLevelsUsed.lean) proves the count agrees with [ETHLIB progressiveWindows](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Serialization/Ssz/Merkle/Merkleize.lean#L135) for every list of 46 field roots.

### Proofs

- `equal` proves the status, output word, frame, return ABI, stack use and step bound. `publicTrace` and `controlTrace` compare observations and instruction paths for equal public inputs. `nonVacuity` gives an admissible entry.
- Expected statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sr_levels_used/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sr_levels_used/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sr_levels_used/Statement.lean).
- The [linked check](../../tests/runner/check_sr_levels_used_linked.py) verifies both presets, the output argument, call destination and reload in `lantern_sr_top` and both paths in `lantern_state_branch`. The former reuses the output before clearing the root. The latter reuses a local slot after reading the selector. The leaf has no callees.

### Test vectors

[The generator](../../tests/generator/sr_levels_used.py) covers 568 initial words including all single bits and the maximum u64. [ETHLIB replay](../../tests/runner/sr_levels_used_reference.sh) checks the count. [The harness](../../tests/runner/sr_levels_used.c) checks status, output, ABI and canaries at both page edges and an interior address.

### Performance

Specializing the count eliminates the window loop at the cost of coupling the constant to the Gloas field count. On Linux x86-64 mainnet on logical CPU 12 of an AMD EPYC 4345P, the median time to obtain the count fell from 2.21 to 1.31 ns including the new output reload. Ten alternating pairs of five million calls followed one warm-up pair. Samples ranged from 2.08 to 2.25 ns before and 1.31 to 1.32 ns after specialization. These measurements apply to this workload and processor.

## Function `lantern_sr_job`

A job of lantern_sr_tree: the leaves and the lower levels of one range.

### Signature

```
lantern_sr_job(regions, index)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `regions` | state | the regions of the jobs, `SR_JOB_BYTES` apart, each starting with an [`SrCtx`](#type-srctx) |
| `index` | input | u64 in a register: the job |

### Function does

- lantern_sr_leaves of its SrCtx; its status into the SrCtx's `status`; with status 0, lantern_sr_levels from level 0 to its `levels`.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_job`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- A ShellJob function (shell.md): its status is not read.
- Argument order: `regions`, `index`.

## Function `lantern_sr_leaves`

The leaves lo to hi of a CacheTree: those that changed take their new chunk or root and are dirty.

### Signature

```
lantern_sr_leaves(context) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | state | [`SrCtx`](#type-srctx) |

### Returns

- 0, or a status of ssz_hash_tree_root.

### Function does

- For each leaf of the range: a chunk, the last of the field padded with zeros, or the hash tree root of an element (with the SrCtx's scratch) when its copy differs; a leaf at or past `old` always takes it. Its dirty bit sets.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_leaves`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `context`.

## Function `lantern_sr_levels`

From one level up to the SrCtx's `levels`, the parents of the dirty nodes of its range.

### Signature

```
lantern_sr_levels(context, first) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | state | [`SrCtx`](#type-srctx) |
| `first` | input | u64 in a register: the level to start at |

### Function does

- At each level k from `first` while the level holds more than one node and k is below `levels`: each dirty node of the words of dirty bits of lo / 2^k to hi / 2^k (rounded up) gives its parent the hash of it and its sibling, a sibling past the level being the zero hash of depth k; the parent is dirty and the word clears.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 160 bytes on x86-64 (return address included), 160 bytes on ARM64, 160 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_levels`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `context`, `first`.

## Function `lantern_sr_post`

The root of a CacheTree from its top.

### Signature

```
lantern_sr_post(context) -> nothing
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `context` | state | [`SrCtx`](#type-srctx) |

### Function does

- Clears the top's dirty bit; `out` takes the top node, or with no leaves the zero hash of the limit's depth; then hashes it with the zero hash of each depth up to the limit's; mixes in `count` for a list; the tree's `count` takes the leaves.

### Function never

- Makes an OS call.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_post`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `context`.

## Function `lantern_sr_clean`

Empty a CacheTree after a failure.

### Signature

```
lantern_sr_clean(capacity, count, old, dirty) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `capacity` | input | u64, the leaf capacity of the CacheTree |
| `count` | state | u64, the tree's previous leaf count |
| `old` | state | u64, the SrCtx's saved count |
| `dirty` | state | Borrowed dirty words of the tree, contiguous in level order |

### Returns

- `LANTERN_OK` (0), always.

### Caller must

- Establish the extent of the dirty words from a valid StateCache allocation. Start with the leaf capacity, take one u64 for each group of up to 64 nodes, and round up to halve the node count at each level. Include the single node at the top. Zero capacity uses no words.
- Supply a capacity no larger than the ETHLIB validator registry limit and four aligned, disjoint ranges outside the code and stack. All data is public and every prior value in the three writable ranges is allowed.

### Function does

- Set both counts to zero and clear every dirty word, including the unused bits of each level's last word.

### Function never

- Calls another function or makes an OS call.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_sr_clean`, local to its object from Altair through Gloas.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `capacity`, `count`, `old`, `dirty`.

### Reference

- `Lantern.Reference.SrClean` uses ETHLIB's validator bound and the StateCache layout above.

## Function `lantern_sr_zeros`

Copies the zero hashes for depths 0 through 40 into the state root work area.

### Signature

```
lantern_sr_zeros(table, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `table` | input | Pointer to the 41 consecutive 32-byte zero roots |
| `out` | output | Pointer to 1,312 bytes in the work area |

### Returns

- `LANTERN_OK` after copying all 41 roots.

### Caller must

- Pass disjoint 8-byte aligned regions with nonwrapping extents. Keep the input readable and stable and grant exclusive write access to the output.
- Supply the SSZ zero roots in order. Depth 0 is 32 zero bytes. Each subsequent root is SHA-256 of two copies of the preceding root.

### Function does

- Copies 164 consecutive 64-bit words. Both the state root and branch paths use the read-only table from [zero_hashes.inc](../../include/zero_hashes.inc).

### Function never

- Modifies the table, writes outside the output, calls another function or makes an OS call.

### Limits

- The x86-64 implementation uses 8 bytes of stack for the return address and at most 171 modeled steps. ARM64 and RISC-V use no stack and at most 987 modeled steps.

### ABI

- Role: L0.
- Symbol: `lantern_sr_zeros`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `table`, `out`.

### Reference

- The [reference](../../lean/Reference/LanternReference/SrZeros.lean) uses ETHLIB's [zeroNode](../../lean/Imports/ethlib/EthLib/Consensus/DepositTree.lean) for each depth. The [reference vectors](../../tests/runner/lean/SrZerosVectors.lean) compare every byte against an independent SHA-256 calculation.
- The [linked checks](../../tests/runner/check_sr_zeros_linked.py) bind both call sites, their table and output pointer setup, and the complete copy loop in each fork from Altair through Gloas. Each caller must provide the stated work area.

### Proofs

- The registered `equal` statements cover [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_sr_zeros/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_sr_zeros/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_sr_zeros/Statement.lean).

## Function `lantern_zero`

Fills an exact byte range with zero.

### Signature

```
lantern_zero(length, dst) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `length` | read-only input | pointer to one little-endian u64 |
| `dst` | output | pointer to the byte extent supplied by `*length` |

### Caller must

- Pass two eight-byte-aligned pointers. The full eight bytes at `length` must be readable, and the exact `n = *length` bytes at `dst` must be writable. Both ranges fit in the 64-bit address space.
- Keep any nonempty output disjoint from the input length word, the function image, and the ABI stack range. An empty destination requires no accessible bytes and may equal `length`.
- Satisfy the aligned entry stack and other platform obligations of the core ABI (ARCHITECTURE.md section 6).
- Keep the length word stable through the call. Concurrent calls may share a read-only length word and use distinct writable ranges.

### Function does

- Reads the length once and writes zero to each byte of the output extent. Returns unsigned `LANTERN_OK` (0), including for length zero.
- Uses control flow and data addresses determined by the public length and pointers. The prior output bytes are secret and do not contribute to the observable trace.

### Function never

- Reads a destination byte or writes outside the output extent, including the input length word.
- Invokes a subsidiary function or the OS, allocates a resource, or produces asynchronous effects.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.
- The modeled instruction counts for length `n` are `n + 5` on x86-64, `4 * (n / 16) + 3 * (n % 16) + 5` on ARM64, and `5 * (n / 8) + 5 * (n % 8) + 5` on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_zero`, local to each object.
- x86-64 passes `length` in rdi and `dst` in rsi and returns status in rax under the core SysV ABI. It uses rax, rcx, rdi, and rsi, with DF clear at entry and return.
- ARM64 passes the arguments in x0 and x1 and returns status in x0. It uses x0, x1, and condition flags under AAPCS64.
- RISC-V passes the arguments in a0 and a1 and returns status in a0. It uses a0 through a2 under LP64D.

### Reference

The Lean result tests the exact output extent with the pinned EthLib predicate `tailAllZero`, starting at byte zero. For a packed 32-byte value, it characterizes `ZERO_HASH`. [Lean contract](../../lean/Reference/LanternReference/Zero.lean), [EthLib predicate](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Cryptography/Bls/Compress.lean#L50), [EthLib zero hash](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Hash32.lean#L36).

### Proofs

For all admitted entries, `equal` checks the unsigned return status, zero fill, unchanged memory outside the output, the read and write permissions, the ABI return, and termination within the modeled bounds. The registered two-run statements compare the architectural access and instruction-address traces for equal public inputs. Each ISA has a nonempty admissible witness.

- x86-64 [checked statements](../../tests/runner/lean/Registered/X86_64/lantern_zero/Statement.lean).
- ARM64 [checked statements](../../tests/runner/lean/Registered/ARM64/lantern_zero/Statement.lean).
- RISC-V [checked statements](../../tests/runner/lean/Registered/RISCV64/lantern_zero/Statement.lean).

The checks bind the proved scalar instructions in each archived and linked copy. RISC-V uses the Sail scalar RAM mapping. The x86-64 model omits x87 control state, and the ARM64 model omits FPCR. Guarded machine-code vectors check those controls on execution. The trace claim covers architectural addresses and control flow.

### Tests

The vector generator covers the empty range, exact and mixed word and byte extents, two output fills, and lengths crossing a byte in the little-endian length word. The runner checks a read-only length byte-for-byte, the complete output and its red zones, return status, stack, and the ABI register state. [Generator](../../tests/generator/zero_vectors.py), [runner](../../tests/runner/zero_leaf.c), [linked artifact checker](../../tests/runner/check_zero_linked.py).

The Lean replay checks the same 169 cases for a 4 KiB page, including both placements of each generated length and fill and the aliased empty call. It checks the decoded count, status, exact zero output and preservation outside the destination using the pinned reference result. [Reference replay](../../tests/runner/zero_reference.sh).

## Type `StateRoom`

The free entries that a copy gives each list of a `BeaconState`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `validators` | u64 | Entries of room in validators, balances, both epoch participations and inactivity_scores |
| 8 | `eth1_data_votes` | u64 | Entries of room in eth1_data_votes |
| 16 | `historical_summaries` | u64 | Entries of room in historical_summaries |
| 24 | `pending_deposits` | u64 | Entries of room in pending_deposits |
| 32 | `pending_partial_withdrawals` | u64 | Entries of room in pending_partial_withdrawals |
| 40 | `pending_consolidations` | u64 | Entries of room in pending_consolidations |
| 48 | `historical_roots` | u64 | Entries of room in historical_roots |
| 56 | `pending_attestations` | u64 | Entries of room in each of previous_epoch_attestations and current_epoch_attestations, each the size of a PendingAttestation with the longest aggregation_bits |
| 64 | `builders` | u64 | Entries of room in builders |
| 72 | `builder_pending_withdrawals` | u64 | Entries of room in builder_pending_withdrawals |

### Rules

- 80 bytes.
- A copy uses the fields of the lists that its fork's state holds.

## Type `StateCache`

The Merkle trees of the large fields of the last state that lantern_state_root hashed with it.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer, this field included |
| 8 | `validators` | u64 | The validators it was laid out for |
| 16 | `pool` | u64 | A [`ShellPool`](shell.md#type-shellpool) whose jobs hash its large trees (lantern_state_root), or 0 |
| 24 | `trees` | `CacheTree` × `STATE_CACHE_TREES` | The trees, in the order of the Rules |

### Rules

- Before gloas, 16 trees:
  - Tree 0, validators: Validator roots, copies of 128 bytes; capacity `validators`.
  - Tree 1, balances: Chunks; capacity ceil(`validators` / 4).
  - Tree 2, inactivity_scores: Chunks; capacity ceil(`validators` / 4).
  - Tree 3, previous_epoch_participation: Chunks; capacity ceil(`validators` / 32).
  - Tree 4, current_epoch_participation: Chunks; capacity ceil(`validators` / 32).
  - Tree 5, block_roots: Chunks; capacity SLOTS_PER_HISTORICAL_ROOT.
  - Tree 6, state_roots: Chunks; capacity SLOTS_PER_HISTORICAL_ROOT.
  - Tree 7, randao_mixes: Chunks; capacity EPOCHS_PER_HISTORICAL_VECTOR.
  - Tree 8, slashings: Chunks; capacity EPOCHS_PER_SLASHINGS_VECTOR / 4.
  - Tree 9, historical_roots: Chunks; capacity `STATE_CACHE_HISTORICAL_ROOTS`.
  - Tree 10, eth1_data_votes: Eth1Data roots, copies of `Eth1Data__mem` bytes; capacity EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH.
  - Tree 11, historical_summaries: HistoricalSummary roots, copies of `HistoricalSummary__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Tree 12, pending_deposits: PendingDeposit roots, copies of `PendingDeposit__mem` bytes; capacity `STATE_CACHE_PENDING_DEPOSITS`.
  - Tree 13, pending_partial_withdrawals: PendingPartialWithdrawal roots, copies of `PendingPartialWithdrawal__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Tree 14, pending_consolidations: PendingConsolidation roots, copies of `PendingConsolidation__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Tree 15, proposer_lookahead: Chunks; capacity (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH / 4.
- Gloas, 10 + 11 * `SR_SPINE_LEVELS` (14) trees:
  - Tree 0, block_roots: Chunks; capacity SLOTS_PER_HISTORICAL_ROOT.
  - Tree 1, state_roots: Chunks; capacity SLOTS_PER_HISTORICAL_ROOT.
  - Tree 2, randao_mixes: Chunks; capacity EPOCHS_PER_HISTORICAL_VECTOR.
  - Tree 3, slashings: Chunks; capacity EPOCHS_PER_SLASHINGS_VECTOR / 4.
  - Tree 4, historical_roots: Chunks; capacity `STATE_CACHE_HISTORICAL_ROOTS`.
  - Tree 5, eth1_data_votes: Eth1Data roots, copies of `Eth1Data__mem` bytes; capacity EPOCHS_PER_ETH1_VOTING_PERIOD * SLOTS_PER_EPOCH.
  - Tree 6, historical_summaries: HistoricalSummary roots, copies of `HistoricalSummary__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Tree 7, proposer_lookahead: Chunks; capacity (MIN_SEED_LOOKAHEAD + 1) * SLOTS_PER_EPOCH / 4.
  - Tree 8, builder_pending_payments: BuilderPendingPayment roots, copies of `BuilderPendingPayment__mem` bytes; capacity 2 * SLOTS_PER_EPOCH.
  - Tree 9, ptc_window: PayloadTimelinessCommittee roots, copies of `PayloadTimelinessCommittee__mem` bytes; capacity (MIN_SEED_LOOKAHEAD + 2) * SLOTS_PER_EPOCH.
  - Trees 10 + 14 i to 23 + 14 i: spine i, the trees of a progressive list, tree k of the spine for its level k.
  - Level k of a spine holds the list's leaves (4^k - 1) / 3 up to (4^(k + 1) - 1) / 3; its capacity is the spine's capacity less (4^k - 1) / 3, at least 0 and at most 4^k.
  - Spine 0, validators: Validator roots, copies of 128 bytes; capacity `validators`.
  - Spine 1, balances: Chunks; capacity ceil(`validators` / 4).
  - Spine 2, inactivity_scores: Chunks; capacity ceil(`validators` / 4).
  - Spine 3, previous_epoch_participation: Chunks; capacity ceil(`validators` / 32).
  - Spine 4, current_epoch_participation: Chunks; capacity ceil(`validators` / 32).
  - Spine 5, pending_deposits: PendingDeposit roots, copies of `PendingDeposit__mem` bytes; capacity `STATE_CACHE_PENDING_DEPOSITS`.
  - Spine 6, pending_partial_withdrawals: PendingPartialWithdrawal roots, copies of `PendingPartialWithdrawal__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Spine 7, pending_consolidations: PendingConsolidation roots, copies of `PendingConsolidation__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Spine 8, builders: Builder roots, copies of `Builder__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Spine 9, builder_pending_withdrawals: BuilderPendingWithdrawal roots, copies of `BuilderPendingWithdrawal__mem` bytes; capacity `STATE_CACHE_LIST`.
  - Spine 10, payload_expected_withdrawals: Withdrawal roots, copies of `Withdrawal__mem` bytes; capacity MAX_WITHDRAWALS_PER_PAYLOAD.
- 24 + 48 * `STATE_CACHE_TREES` bytes of header, then the bytes of each tree.
- lantern_state_cache_init sets `pool` to 0; its owner may set it to a pool it started.
- A tree of a field that the state's fork does not hold keeps its `count`.

## Type `CacheTree`

The Merkle tree of one field of the last state hashed.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `capacity` | u64 | The leaves it holds |
| 8 | `count` | u64 | The leaves of the last root; 0 for none |
| 16 | `nodes` | u64 | The offset in the cache of its level 0; each level follows the one below |
| 24 | `dirty` | u64 | The offset in the cache of the dirty bits of its level 0, a u64 for each 64 nodes; each level follows the one below |
| 32 | `copies` | u64 | The offset in the cache of the copies of its elements, or 0 |
| 40 | `copy` | u64 | The bytes of the copy of an element, or 0 |

### Rules

- 48 bytes.
- Level 0 holds the leaves: a chunk, or an element's root.
- Its nodes below `count` at each level are those of the last root; its dirty bits are 0 between calls.

## Type `SrCtx`

The work of lantern_sr_tree on one tree, or of one job on a range of it.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `tree` | u64 | The CacheTree |
| 8 | `data` | u64 | The elements |
| 16 | `count` | u64 | The elements |
| 24 | `elem` | u64 | The bytes of a basic element, or 0 |
| 32 | `desc` | u64 | The type descriptor of a container element |
| 40 | `depth` | u64 | The depth of the limit |
| 48 | `list` | u64 | 1 for a list |
| 56 | `out` | u64 | The root's 32 bytes |
| 64 | `front` | u64 | The scratch size its ssz calls get |
| 72 | `bytes` | u64 | count x elem |
| 80 | `leaves` | u64 | The leaves of the tree |
| 88 | `cache` | u64 | The StateCache |
| 96 | `scratch` | u64 | Its scratch |
| 104 | `area` | u64 | Its area: the zero hashes, a hash input, a chunk |
| 112 | `status` | u64 | A job's status |
| 120 | `lo` | u64 | The first leaf of its range |
| 128 | `hi` | u64 | The leaf after its range |
| 136 | `levels` | u64 | The levels it hashes |
| 144 | `pool` | u64 | A ShellPool, or 0 |
| 152 | `old` | u64 | The tree's count before |

### Rules

- `SrCtx__mem` (160) bytes.

## Test vectors

- Each runner process keeps one `StateCache` of lantern_state_cache_size(4096) from lantern_state_cache_init, and the config of every call names it at `CONFIG_STATE_CACHE`, so each state transition of the vectors hashes through it.
- The state of each case that the runner compares with a `post` state: lantern_state_root with that cache, and with 0, must give ssz_hash_tree_root of the state. The runner counts them in a NOTE.
- Once a process, the first such state grown to 3 x 4096 + 100 validators: lantern_state_root_pool with a pool of 4 threads and a cache of its own must give ssz_hash_tree_root with the cache empty, unchanged, after changes in each grown list, and with 50 validators fewer; then lantern_state_root with that pool as the cache's `pool`, with 10 balances fewer.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_beacon_state_copy_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_beacon_state_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_state_cache_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_state_cache_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_state_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_state_root_pool`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_sr_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_hash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_layout`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_tree`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_job`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_leaves`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_levels`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_post`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_clean`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_sr_zeros`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_zero`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
