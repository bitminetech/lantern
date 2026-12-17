# Database

The stored history and its index.

## Contents

### Functions

- [`lantern_db_size`](#function-lantern_db_size): the bytes of a `Db` with given capacities.
- [`lantern_db_init`](#function-lantern_db_init): an empty `Db` from a first slot.
- [`lantern_db_copy`](#function-lantern_db_copy): copies a `Db` into a buffer with more capacity.
- [`lantern_db_add`](#function-lantern_db_add): adds one record to the index.
- [`lantern_db_scan`](#function-lantern_db_scan): adds each whole record of a segment's bytes to the index.
- [`lantern_db_find_root`](#function-lantern_db_find_root): the slot of a block root.
- [`lantern_db_prune`](#function-lantern_db_prune): drops the slots below a new first slot.
- [`lantern_db_drop_sidecars`](#function-lantern_db_drop_sidecars): drops the sidecars of the slots below a slot.
- [`lantern_db_state_diff`](#function-lantern_db_state_diff): the diff of a state's SSZ bytes against a full state's.
- [`lantern_db_state_patch`](#function-lantern_db_state_patch): a state's SSZ bytes from a full state's and a diff.
- [`lantern_db_differ`](#function-lantern_db_differ): whether a word of a state differs from the start of the patch.
- [`lantern_db_find`](#function-lantern_db_find): the entry of a block root in a Db.
- [`lantern_db_insert`](#function-lantern_db_insert): puts a block root in the root table of a Db.
- [`lantern_db_layout`](#function-lantern_db_layout): lays out the parts of a Db for a room.
- [`lantern_db_rehash`](#function-lantern_db_rehash): builds the root table of a Db again from its entries.
- [`lantern_db_word`](#function-lantern_db_word): the u64 of up to 8 bytes, zero above them.

### Types

- [`Db`](#type-db): the index of the stored history.
- [`DbRoom`](#type-dbroom): the capacities of a `Db`.
- [`DbPartLayout`](#type-dbpartlayout): the two part references in a `Db`.
- [`DbSlot`](#type-dbslot): what the history holds for one slot.
- [`DbRecord`](#type-dbrecord): the header of a record in a segment.
- [`DbSegment`](#type-dbsegment): a file of the history: the records of `DB_SEGMENT_SLOTS` slots of one kind.
- [`DbStateDiff`](#type-dbstatediff): a diff that turns the SSZ bytes of the full state of a segment, `base`, into those of another state; lantern's own format of little endian u64s.

## Spec

- Document: lantern's own record format and index of the history, in this file.
- Section: the history that `p2p-interface.md` of phase0 and fulu of [consensus-specs v1.7.0-beta.5](https://github.com/ethereum/consensus-specs/tree/36888ee87b0faa6ad7804b017a0184e8e6e6a1c6/specs) asks the node to serve: blocks of `MIN_EPOCHS_FOR_BLOCK_REQUESTS` epochs and column sidecars of `MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS` epochs.
- ARCHITECTURE.md section 2: the index and the record format are core; the files are the shell's.

## Function `lantern_db_size`

The bytes of a `Db` whose parts have the capacities of a `DbRoom`.

### Signature

```
lantern_db_size(room, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | `DbRoom` |
| `size` | output | u64 |

### Caller must

- Provide the full 16 readable bytes of `room` and a readable, writable, eight-byte `size` word. Align both addresses to eight bytes and keep each byte span within the address space.
- Keep the two spans disjoint and satisfy the core ABI, including a valid return address and stack where applicable. Both capacity words are public and may be any u64. The initial contents of `size` may be arbitrary.

### Returns

- `LANTERN_OK` when `room.roots` is a positive power of two and the size fits a u64. `size` holds the exact little-endian u64 result.
- `LANTERN_INVALID_OVERFLOW` when the root capacity is zero, fails the power-of-two check, or the exact size exceeds the u64 range. All eight bytes of `size` retain their original values.

### Function does

- Computes `64 + room.slots * 104 + room.roots * 8` using the byte sizes of the fixed header, a `DbSlot`, and a root table word.
- Checks both products, their sum, and the addition of the fixed header before its single write. The root count is read first and invalid root counts can return before reading the slot count.

### Function never

- Writes outside `size` or changes `room`.
- Calls another function or the OS, reads files, retains pointers, or emits any external effect.

### Limits

- Stack of its own is eight bytes on x86-64 including the incoming return address. ARM64 and RISC-V use zero bytes.
- At most 21 modeled instructions on x86-64 and 20 on ARM64 and RISC-V, including return.

### ABI

- Role: L0.
- Symbol: `lantern_db_size` and, in LX builds, `lx_lantern_db_size`, with a leading underscore on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `room`, `size`.

### Effects

- The only persistent change is the eight-byte size store on success. Overflow preserves the output, caller memory and resources.

### Reference

- [Lantern.Reference.DbSize.spec](../../lean/Reference/LanternReference/DbSize.lean) describes the pointer and status contract. It uses this document's [DbRoom](#type-dbroom) and [DbSlot](#type-dbslot) layouts and pinned EthLib's [checked multiplication](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L30) and [checked addition](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L38).

### Proofs

- The baseline `equal` statements cover the result, byte accesses and preservation, ABI, effects and execution bounds. The `publicTrace` statements compare the data access trace and step count of two executions with the same public room bytes and layout. The `controlTrace` statements compare every retired instruction address up to and including the return. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_db_size/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_db_size/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_db_size/Statement.lean).
- The return conditions cover modeled floating-point state, including XMM, MXCSR and MMX on x86-64, vector registers and FPSR on ARM64, and the Sail floating-point registers under LP64D. The pinned x86-64 and ARM64 models omit the x87 control word and FPCR respectively.
- The [linked-image check](../../tests/runner/check_db_size_linked.py) compares the complete function bodies in the target executables with the modeled bodies and checks the remaining direct call from `lantern_db_copy`. The [initializer proof](#function-lantern_db_init) checks the inlined sizing code. It checks scalar and LX symbols where available, for both presets, and checks the same leaf and caller transfers in the runners for each fork. The proof requires these code bytes at their runtime placement with the ISA's modeled entry permissions and alignment.
- The RISC-V Sail proof places the linked instructions and both complete buffer extents in readable scalar-board RAM at addresses in `[0x80000000, 0x100000000)`, with write permission for `size`. Its minimal Linux nonvacuity witness maps the linked entry `0x16a260` at `0x8016a260` with load bias `0x80000000`.

### Test vectors

- The [independent vector generator](../../tests/generator/direct/db_size.py) covers root validation and all four arithmetic overflow checks, with neighboring successful and failing cases. The [direct runner](../../tests/runner/db_size.py) checks output bytes, guard words, retained registers, stack use and the copy and initialization paths. Mapped runs execute the exact audited leaf bodies under the corresponding Linux ISA. Native runs link the target ABI assembly and check both the copy and initialization paths with success, invalid rooms and short output buffers.

## Function `lantern_db_init`

A `Db` of no records whose `first_slot` and `end_slot` are a slot.

### Signature

```
lantern_db_init(room, slot, db) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | `DbRoom` |
| `slot` | input | u64 |
| `db` | output | `Db`, its `size` set |

### Caller must

- Supply 16 readable bytes for `room` and eight readable bytes for `slot`. Both capacities and the starting slot may take any u64 value.
- Give `db` an independently established readable and writable extent of at least eight bytes. Store that exact byte count in the first little-endian u64. The remaining bytes may be arbitrary.
- Align the three pointers to eight bytes and keep all extents inside the address space. Keep the output disjoint from both inputs. Maintain exclusive access to the output and stable input bytes for the duration of the call.
- Establish the core ABI and the recorded image, stack and return conditions for the target. These conditions also apply to the call from `lantern_node_init`.

### Returns

- `LANTERN_INVALID_OVERFLOW` if the root capacity is zero or is not a power of two, or if the required size exceeds the u64 range.
- `LANTERN_BUFFER_TOO_SMALL` if the room is valid and the required size exceeds the output extent.
- `LANTERN_OK` otherwise. Both failure statuses preserve every output byte.

### Function does

- Computes the required byte count `N = 64 + 104 * room.slots + 8 * room.roots` using the same checks as [database sizing](#function-lantern_db_size). Checks the output extent before writing.
- Preserves the size word, sets both slot endpoints to the starting slot and writes both counts and offsets. The slots begin at 64 and the roots at `64 + 104 * room.slots`.
- Clears bytes 56 through `N - 1` on success, including the block count and both tables. Preserves unused capacity beyond the tables.

### Function never

- Reads any previous output byte beyond the size word or changes the inputs.
- Calls another function or the OS, retains a pointer or publishes an external effect.

### Limits

- Stack use is eight bytes on x86-64 including the return address and zero on ARM64 and RISC-V.
- The instruction bounds are `40 + (N - 56)` on x86-64 and `40 + 4 * ((N - 56) / 8)` on ARM64 and RISC-V, using mathematical integers. The x86-64 model counts each byte iteration and the final zero-count step.

### ABI

- Role L0, with core arguments `room`, `slot`, `db` in that order and a status return.
- The entry is `lantern_db_init` or `lx_lantern_db_init` for the accelerated copy, with the platform symbol prefix on macOS.

### Reference

The [initializer contract](../../lean/Reference/LanternReference/DbInit.lean) uses the [checked sizing reference](../../lean/Reference/LanternReference/DbSize.lean) backed by pinned EthLib arithmetic and the [part layout](../../lean/Reference/LanternReference/DbLayout.lean). The output is a Lantern storage format. The slot, capacities, extent and addresses are public.

### Proofs

- The `equal` claims cover status, capacity, the empty index, preservation on failure, byte accesses, the ABI, execution bounds and effects. The expected statements also check non-vacuity, public data traces and instruction addresses for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_db_init/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_db_init/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_db_init/Statement.lean).
- The [linked checker](../../tests/runner/check_db_init_linked.py) compares the complete leaf including the inlined size, layout and clearing operations, resolves local RISC-V branches and checks the call destination, argument setup and continuation in node initialization. The caller remains responsible for valid buffers. The loader must preserve the checked bytes and transfers.
- The RISC-V Sail proof requires the code and three extents in scalar-board RAM. The ABI harness supplements the modeled register checks with the x87 control word and ARM64 FPCR. The traces make no hardware timing claim.

### Test vectors

The [generator](../../tests/generator/db_init.py) covers 1,604 cases including invalid roots, arithmetic overflow, exact and short buffers, excess capacity and extreme slots. The [reference runner](../../tests/runner/lean/DbInitVectors.lean) checks the expected status and size. The [binary harness](../../tests/runner/db_init.c) checks the ABI and compares guarded pages for both inputs and the entire output.

### Performance

On the dedicated Linux x86-64 server, core 12, the inlined leaf removed three calls and its local stack frame. The table reports median nanoseconds per call and the observed range over 12 warmed pairs in alternating order. Each sample used 500,000 calls except the largest case, which used 25,000. The comparison uses the prior scalar mainnet implementation at `2cfc7707` and the new linked scalar body. The other ISAs share the stack reduction. Their speed has not been measured.

| Slots | Roots | Output bytes | Prior median (range) | Inline median (range) |
|---:|---:|---:|---:|---:|
| 0 | 1 | 72 | 3.594 (3.580–3.617) | 2.255 (2.243–2.258) |
| 1 | 2 | 184 | 11.681 (11.664–11.697) | 9.852 (9.805–9.927) |
| 16 | 32 | 1,984 | 14.121 (14.104–14.138) | 12.816 (12.798–12.845) |
| 256 | 512 | 30,784 | 100.014 (99.918–100.262) | 94.677 (94.554–94.996) |
| 16 | 32 | 16 | 2.080 (1.934–2.086) | 1.324 (1.320–1.329) |
| 0 | 3 | 64 | 2.273 (1.896–2.275) | 1.136 (1.133–1.138) |

## Function `lantern_db_copy`

The `Db` in a new buffer with the capacities of a `DbRoom`.

### Signature

```
lantern_db_copy(db, room, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | input | `Db` |
| `room` | input | `DbRoom` |
| `out` | output | `Db`, its `size` set |

### Returns

- `LANTERN_OK`: `out` holds the same index.
- `LANTERN_BUFFER_TOO_SMALL`: `out` is smaller than lantern_db_size of `room`, `room.slots` is below `end_slot` - `first_slot`, or `room.roots` is below twice the blocks indexed.
- `LANTERN_INVALID_OVERFLOW`: as lantern_db_size.

### Function does

- Places each root again in the table of the new capacity.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 128 bytes on x86-64 (return address included), 128 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_copy`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`, `room`, `out`.

## Function `lantern_db_add`

Adds one record, at an offset of its segment, to the index.

### Signature

```
lantern_db_add(db, record, offset) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | state | `Db` |
| `record` | input | `DbRecord` |
| `offset` | input | u64: the byte offset of the record in its segment |

### Returns

- `LANTERN_OK`: the record is in the index.
- `LANTERN_BUFFER_TOO_SMALL`: its slot is at `first_slot` + `room.slots` or later, or a block would fill the root table past half. Nothing is changed.
- `LANTERN_INVALID_RECORD`: the record breaks a rule below. Nothing is changed.

### Function does

- The rules: `kind` is `DB_BLOCK`, `DB_BLOB_SIDECAR`, `DB_COLUMN_SIDECAR`, `DB_STATE`, `DB_STATE_DIFF` or `DB_ENVELOPE`; the slot is at least `first_slot`; `offset` is a multiple of 8 and below `DB_OFFSET_MAX` (2^44). A block: its slot has no block yet, and its root is in no other slot. A sidecar: its slot has a block, its index is below `DB_SIDECAR_INDICES` (128) and above the slot's `sidecar_last` when the slot has sidecars, and its offset is the end of the slot's sidecars before it, with the size of the slot's first sidecar record, or the slot has none. A state: its index is 0, its slot has a block of the record's root and no state yet; a `DB_STATE` at offset 0, a `DB_STATE_DIFF` above it.
- An envelope: its index is 0, its slot has a block of the record's root at a lower offset and no envelope yet.
- A block: the slot's `block` takes `offset` + 1 and its `root` the record's root; the root goes in the root table; `end_slot` takes the slot + 1 when that is more.
- A state: the slot's `state` takes `offset` + 1.
- An envelope: the slot's `envelope` takes `offset` + 1.
- A sidecar: the slot's `sidecars` takes `offset` + 1 when it has none, `sidecar_count` takes 1 more, `sidecar_end` takes `offset` + the record's size, `sidecar_last` its index, and `indices` its bit.
- So the sidecar records of a slot are of one size, and the record of index i lies at `sidecars` - 1 + that size times the count of the slot's indices below i: a node finds any sidecar without reading the segment.
- `length` is at most `DB_RECORD_MAX` for each kind.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_add`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`, `record`, `offset`.

## Function `lantern_db_scan`

Adds each whole record of a segment's bytes to the index, from the start, until one does not fit or breaks a rule.

### Signature

```
lantern_db_scan(db, segment, segment_kind, bytes, valid) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | state | `Db` |
| `segment` | input | u64: the segment's number |
| `segment_kind` | input | u64: 0 for a block segment, 1 for a sidecar segment, 2 for a state segment |
| `bytes` | input | ByteList: the segment's bytes from its start |
| `valid` | output | u64: the bytes of the whole records added |

### Returns

- `LANTERN_OK`: `valid` holds the end of the last record added, 0 with none.
- `LANTERN_BUFFER_TOO_SMALL`: as lantern_db_add, for the record at `valid`; the records before it are added.

### Caller must

- The caller reads the segments and passes their bytes: each block segment before the sidecar segments, since a sidecar needs its slot's block.

### Function does

- A record fits when its header and its size are inside `bytes`, `length` is at most `DB_RECORD_MAX`, its slot is in the segment's slots, and its kind is `DB_BLOCK` or `DB_ENVELOPE` in a block segment, a sidecar kind in a sidecar segment, and a state kind in a state segment. A record that does not fit, or that lantern_db_add rejects, ends the scan.
- Calls lantern_db_add for each record that fits.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 112 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_scan`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`, `segment`, `segment_kind`, `bytes`, `valid`.

## Function `lantern_db_find_root`

The slot of the block of a root in the index.

### Signature

```
lantern_db_find_root(db, root, slot) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | input | `Db` |
| `root` | input | Root |
| `slot` | output | u64: the slot, or 2^64 - 1 for none |

### Caller must

- Supply eight-byte-aligned pointers to the database, a readable 32-byte root and a writable slot word.
- Keep the output word disjoint from both input ranges. The initial output value is unrestricted.
- Supply a valid root index as required by `lantern_db_find`. For each occupied bucket, adding its zero-based row index to the first slot must give a slot below the exclusive end slot.

### Function does

- Calls `lantern_db_find` to look up the root, using the output word for the relative row index.
- Adds the first slot to a matching row index. For a missing root, leaves the all-ones sentinel unchanged.

### Returns

- `LANTERN_OK`: `slot` is written.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 32 bytes on x86-64 (return address included), 16 bytes on ARM64, 32 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_find_root`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`, `root`, `slot`.

## Function `lantern_db_prune`

Drops the slots below a new first slot from the index.

### Signature

```
lantern_db_prune(db, slot) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | state | `Db` |
| `slot` | input | u64: the new `first_slot` |

### Returns

- `LANTERN_OK`: `first_slot` is the slot, at most `end_slot`; the entries from it move to the front, and the root table holds their roots only.

### Caller must

- Drop whole segments only: a slot that is a multiple of `DB_SEGMENT_SLOTS`, so no kept slot has records in a dropped file.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 112 bytes on x86-64 (return address included), 112 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_prune`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`, `slot`.

## Function `lantern_db_drop_sidecars`

Drops the sidecars of the slots below a slot from the index, as a node does once they leave their serve range (deneb and fulu `p2p-interface.md`: the node serves sidecars of `MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS` and `MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS` epochs).

### Signature

```
lantern_db_drop_sidecars(db, slot) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | state | `Db` |
| `slot` | input | u64 |

### Returns

- `LANTERN_OK`: each `DbSlot` from `first_slot` below the slot and `end_slot` has `sidecars`, `sidecar_count`, `sidecar_end`, `sidecar_last` and `indices` 0; its root, block, state and envelope stay.

### Caller must

- Drop whole sidecar segments only: a slot that is a multiple of `DB_SEGMENT_SLOTS`.
- Pass the slot in a separate, readable 8-byte word. Both pointers must be 8-byte aligned and both ranges must fit in the address space without wrapping.
- Supply a writable `Db` with its byte capacity in its first word and `first_slot <= end_slot`. The slot array offset must be at least 64 and a multiple of 8. All `end_slot - first_slot` records of 104 bytes each must fit from that offset within the capacity.

### Function does

- Read the public slot bounds and array offset from the header. Starting with `first_slot`, clear bytes 40 through 87 of each record strictly below both `slot` and `end_slot`. A cutoff at or below `first_slot` clears nothing.
- Preserve all other bytes, including the header. The loop count depends only on the public slot bounds and cutoff.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_drop_sidecars`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`, `slot`.

## Function `lantern_db_state_diff`

The diff of a state's SSZ bytes against those of the full state of its segment (the state diffs, above).

### Signature

```
lantern_db_state_diff(base, state, out, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | ByteList: the full state's SSZ bytes |
| `state` | input | ByteList: the state's SSZ bytes |
| `out` | output | ByteList, its `size` set by the caller |
| `size` | output | u64: 24 + the diff's bytes |

### Returns

- `LANTERN_OK`: `out` holds the diff at offset 24.
- `LANTERN_BUFFER_TOO_SMALL`: `out` is below `size`; `size` is written all the same.

### Function does

- The runs of the state diffs' rules, in offset order.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 176 bytes on x86-64 (return address included), 176 bytes on ARM64, 176 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_state_diff`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `base`, `state`, `out`, `size`.

## Function `lantern_db_state_patch`

A state's SSZ bytes from the full state's and a diff (the state diffs, above).

### Signature

```
lantern_db_state_patch(base, diff, out, size) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | ByteList: the full state's SSZ bytes |
| `diff` | input | ByteList: a diff |
| `out` | output | ByteList, its `size` set by the caller |
| `size` | output | u64: 24 + the diff's `length` |

### Returns

- `LANTERN_OK`: `out` holds the state's bytes at offset 24.
- `LANTERN_BUFFER_TOO_SMALL`: `out` is below `size`; `size` is written all the same.
- `LANTERN_INVALID_ENCODING`: the diff has fewer than 8 bytes, or breaks a rule of a valid diff; `out` may hold part of the patch.

### Function does

- The patch of the state diffs' rules.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 96 bytes on x86-64 (return address included), 96 bytes on ARM64, 96 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_state_patch`, with `_` before it on macOS.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `base`, `diff`, `out`, `size`.

## Function `lantern_db_differ`

Compare a word of a state with the corresponding word at the start of its patch.

### Signature

```
lantern_db_differ(base, state, range, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `base` | input | Bytes from the base up to the shorter length |
| `state` | input | The state's SSZ bytes |
| `range` | input | Three little-endian u64s at offsets 0, 8 and 16 giving the shorter length, the state length and the word index |
| `out` | output | u64 difference flag |

### Caller must

- Supply eight-byte aligned pointers and independently establish readable extents for both byte sequences and the 24-byte range. Both lengths count bytes. The shorter length is the minimum of the base and state lengths. The state length is at most 2^64 − 8 and the word starts strictly before the end of the state.
- Keep inputs stable and disjoint from the stack. Give the call exclusive access to the eight-byte output, separate from inputs, code and stack. No byte range wraps. Contents need no SSZ validation.
- Treat addresses, lengths and word index as public. The comparison discloses only the difference flag. The caller controls preparation, invocation timing and use of the flag.

### Returns

- `LANTERN_OK` with 1 in `out` if the words differ and 0 otherwise.

### Function does

- Compare the little-endian words at eight times the index, independently zero-extending each to eight bytes. The patch starts with the base truncated to the length of the state or extended with zero bytes as specified by [DbStateDiff](#type-dbstatediff).

### Function never

- Reads either byte sequence beyond the given length or changes an input.
- Branches on byte contents, calls the OS or retains a pointer.

### Limits

- The complete stack bound is 8 bytes on x86-64 including the return address and zero on ARM64 and RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_differ`, local to the common object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `base`, `state`, `range`, `out`. Each is a pointer. The status is returned in rax, x0 or a0.

### Reference

- The [Lean reference](../../lean/Reference/LanternReference/DbDiffer.lean) uses ETHLIB’s little-endian decoder for the range and each truncated word. The run format is local to Lantern.

### Proof

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_db_differ/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_db_differ/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_db_differ/Statement.lean) cover both the aligned word comparison and the loop over partial words. The invariant relates the accumulated difference and the two unread suffixes to the reference flag.
- The public and control trace proofs use only public pointers, offsets and lengths. The [linked checks](../../tests/runner/check_db_differ_linked.py) cover all three call sites in `lantern_db_state_diff`, including the range fields and flag reloads. The [vectors](../../tests/runner/db_differ.c) check differences at each byte, both page edges and zero padding.

## Function `lantern_db_find`

Find the first matching block root in the Db probe sequence.

### Signature

```
lantern_db_find(db, root, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | input | pointer to a [Db](#type-db) |
| `root` | input | pointer to 32 bytes |
| `out` | output | pointer to one little-endian u64 |

### Returns

- Returns `LANTERN_OK` (0) for both hits and misses.

### Caller must

- Supply a readable Db and root and a writable output word. Align each pointer to eight bytes. Keep the output separate from both inputs, code and return information. Keep all three regions stable through return.
- Supply valid aligned offsets for the 104-byte slot records and the root table. The Db header, records and table must fit in order within the accessible extent. The root table has a positive power-of-two length `n`. Every nonzero bucket holds a one-based slot index within the record capacity.

### Function does

- Reduce the first little-endian word of the root modulo `n`. Probe consecutive buckets from there, wrapping at the end.
- Write the zero-based slot index of the first record whose four root words match. Write 2^64 - 1 on reaching a zero bucket or exhausting all `n` probes.

### Function never

- Calls another function, makes an OS call or reads a file.
- Writes outside the output word.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- The step bounds are `23*n+12` on x86-64, `26*n+12` on ARM64 and `25*n+12` on RISC-V.
- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_find`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Returns status in x0, rax or a0. The leaf can change x0 and x9 through x17 on ARM64, rax, rcx, rdi and r8 through r11 on x86-64, and a0, a3, a4 and t0 through t6 on RISC-V.
- Argument order is `db`, `root`, `out`.

### Reference

- [DbFind.spec](../../lean/Reference/LanternReference/DbFind.lean) uses pinned ETHLIB byte order to decode the Db layout. The `order_eq` and `ref_eq` theorems relate modular list lookup to the bounded probe loop.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_db_find/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_db_find/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_db_find/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on the public Db and root. The loader supplies the linked instructions and ISA profile.
- [Linked checks](../../tests/runner/check_db_find_linked.py) bind both result adapters in `lantern_db_add` and `lantern_db_find_root`. [Vectors](../../tests/runner/db_find.c) exercise 1,536 cases at page boundaries and an interior offset.

## Function `lantern_db_insert`

Puts a block root in the root table of a Db.

### Signature

```
lantern_db_insert(db, root, value) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | state | [`Db`](#type-db) |
| `root` | input | Bytes32 |
| `value` | input | pointer to the u64 holding the slot - `first_slot` + 1 of the block |

### Returns

- `LANTERN_OK` for every admitted call.

### Caller must

- Supply an exclusively writable Db with an independently established extent. The aligned table offset at byte 40 is at least 64. The capacity at byte 48 is a positive power of two. The table fits in the extent and contains at least one zero word.
- Supply a readable 32-byte root and a readable nonzero one-based slot value. All three pointers are eight-byte aligned and their ranges fit the address space. Neither input overlaps the Db. Keep the inputs stable for the call.

### Function does

- Writes `value` at the first free entry from the u64 of the root's first 8 bytes, modulo the table's capacity, in order and around.

### Function never

- Writes outside the selected eight-byte word.
- Calls another function.
- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Effects

- Updates one word of the public index. No external effects or ownership transfers occur.

### Limits

- At most `count` probes. Instruction bounds are `5 * count + 12` on ARM64 and x86-64 and `7 * count + 16` on RISC-V.

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_insert`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- ARM64 changes x0 and x9 through x12. x86-64 changes rax, r8, r9 and flags. RISC-V changes a0 and t0 through t3. The status registers are x0, rax and a0 respectively.
- Argument order: `db`, `root`, `value`.

### Reference

- [`DbInsert.spec`](../../lean/Reference/LanternReference/DbInsert.lean) uses the pinned [ETHLIB little-endian codec](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean) for the root prefix, probe words and slot value. The circular first-free search is local to the Db layout.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_db_insert/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_db_insert/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_db_insert/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The caller supplies the extents, alignment, separation and free slot. The loader preserves the ISA profile and bound code. The public root and table determine the probe addresses and control path.
- [Linked checks](../../tests/runner/check_db_insert_linked.py) cover both calls, including the separate root copy during rehash, the slot pointer and both RISC-V branch relocations. [Vectors](../../tests/runner/db_insert.c) compare the entire writable page for direct hits, collisions and wraparound.

## Function `lantern_db_layout`

Writes the slot and root references in a prepared Db allocation.

### Signature

```
lantern_db_layout(room, layout) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `room` | input | [`DbRoom`](#type-dbroom) |
| `layout` | output | [`DbPartLayout`](#type-dbpartlayout) |

### Caller must

- Supply 16 readable bytes for `room`. Supply the first byte of the 32-byte `DbPartLayout` at offset 24 of a readable, writable Db allocation whose full accessible extent is independently established.
- Align both buffers and the Db base to eight bytes. Keep both full spans within the address space, disjoint from one another, code, constants and the callee's stack. Protect both spans for the duration of the call.
- Set the enclosing `Db.size` header to the actual accessible extent. The 32 layout bytes and all other enclosing bytes besides that header may be arbitrary at entry.
- Establish that [`lantern_db_size`](#function-lantern_db_size) accepts the same room, including a positive power of two for `room.roots` and no overflow. Supply at least its exact result in accessible bytes. The enclosing caller handles invalid rooms and insufficient capacity before entering this prepared write.
- Establish the core ABI at entry, including a valid return address and stack where applicable. The room, extent, addresses, return location and layout words are public. Keep unrelated Db and stack bytes private where required and expose only the bytes permitted by the enclosing operation.

### Returns

- `LANTERN_OK` (0) after writing the four layout words.

### Function does

- Writes `slots.offset = 64`, `slots.count = room.slots`, `roots.offset = 64 + 104 * room.slots` and `roots.count = room.roots`.
- Places the two aligned parts in order within the enclosing extent. The slots part ends at the roots offset. The counted root entries occupy the next `8 * room.roots` bytes. Any extra bytes at the end of the allocation are unused root-part room, outside the probe table.
- Leaves every byte outside the output view unchanged, including the enclosing size, first slot, end slot, block count, entries and unused room.

### Function never

- Reads previous layout bytes or other enclosing Db contents.
- Calls another function or the OS, retains pointers, or publishes an external effect.

### Effects

- `lantern_db_init` and `lantern_db_copy` check the enclosing extent and room before they clear and populate the Db. Initialization computes the same layout inline and prepares an empty index. Copy prepares the slot range before calling this helper and copies the live entries and rebuilds the root table afterward.

### Limits

- Stack use is eight bytes on x86-64 including the incoming return address, and zero bytes on ARM64 and RISC-V.
- The leaf executes 10 instructions on x86-64, 9 on ARM64 and 12 on RISC-V, including the return.

### ABI

- Role: L0.
- Symbol: `lantern_db_layout`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `room`, `layout`.

### Reference

- [Lantern.Reference.DbLayout](../../lean/Reference/LanternReference/DbLayout.lean) defines the local part layout and uses the verified [DbSize preparation reference](../../lean/Reference/LanternReference/DbSize.lean), backed by pinned EthLib's [checked arithmetic](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Uint64.lean#L30).

### Proofs

- `equal` covers a well-formed `DbPartLayout`, exact byte accesses and frame, return ABI, effects and instruction and stack bounds. The additional trace statements compare the real retired instruction addresses and the observed data trace of two executions. [x86-64 statement](../../tests/runner/lean/Registered/X86_64/lantern_db_layout/Statement.lean), [ARM64 statement](../../tests/runner/lean/Registered/ARM64/lantern_db_layout/Statement.lean), [RISC-V statement](../../tests/runner/lean/Registered/RISCV64/lantern_db_layout/Statement.lean).

The traces cover modeled instruction addresses, architectural data accesses and the modeled ABI state. The x86-64 model tracks XMM, MXCSR and MMX state. The ARM64 model tracks vector registers and FPSR. The ABI harness checks the x87 control word and ARM64 FPCR, which their execution models omit. The RISC-V proof uses Sail's scalar LP64D RAM environment. Loader behavior and hardware timing are outside these statements.

### Test vectors

- [`db_layout.py`](../../tests/generator/direct/db_layout.py) derives expected offsets and preparation results from the independent integer layout, including zero slots, capacity boundaries, spare bytes, invalid roots, and overflow. The vector corpus also covers mathematical capacities too large for a concrete runtime allocation.

## Function `lantern_db_rehash`

Builds the root table of a Db again from its entries.

### Signature

```
lantern_db_rehash(db)
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `db` | state | [`Db`](#type-db) |

### Function does

- Zeros the root table, then puts in the root of each block of `slots` (lantern_db_insert), and sets `blocks` to their count.

### Function never

- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Limits

- Stack of its own: 144 bytes on x86-64 (return address included), 144 bytes on ARM64, 144 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_rehash`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- Argument order: `db`.

## Function `lantern_db_word`

The u64 of up to 8 bytes, zero above them.

### Signature

```
lantern_db_word(bytes, count, out) -> status
```

### Arguments

| Name | Role | Type |
|---|---|---|
| `bytes` | input | the bytes |
| `count` | input | signed little-endian 64-bit byte count |
| `out` | output | little-endian u64 |

### Returns

- `LANTERN_OK` for every admitted input.

### Caller must

- Provide an aligned eight-byte count and an aligned, writable eight-byte output
  disjoint from the inputs. Provide the readable prefix of `bytes` described below.
  Its address can be unaligned. Each range must fit in the address space.

### Function does

- Read the first eight bytes when the count is at least eight. For a count from one
  through seven read exactly that many bytes. For zero or a negative count read none.
- Write the little-endian value of the prefix to `out`, filling unused high bytes with zero.

### Function never

- Calls another function.
- Writes outside the output word.
- Makes an OS call.
- Keeps a pointer after it returns.
- Reads a file.

### Effects

- Retains no pointer and transfers no ownership.

### Limits

- For `n` bytes after clamping, the instruction bound is `7*n + 12` on x86-64
  and `7*n + 11` on ARM64 and RISC-V.

- Stack of its own: 8 bytes on x86-64 (return address included), 0 bytes on ARM64, 0 bytes on RISC-V.

### ABI

- Role: L0.
- Symbol: `lantern_db_word`, local to its object.
- Convention: the core ABI for each ISA (ARCHITECTURE.md section 6).
- The status register is x0, rax or a0.
- Registers it changes on ARM64 are x0 and x9 to x11, on x86-64 rax, rcx and r8, and on RISC-V a0 and t0 to t2.
- Argument order: `bytes`, `count`, `out`.

### Reference

- [`DbWord.spec`](../../lean/Reference/LanternReference/DbWord.lean) decodes the signed count and the selected prefix using pinned [ETHLIB byte order](https://github.com/ethereum/EthLib/blob/1db5572e8a2fe0b0404741f619511cb9f2a496ef/EthLib/Base/Proofs/ByteOrder.lean). Lantern clamps the signed count to the range from zero to eight before decoding the prefix.

### Proofs

- The registered `equal` statements for [x86-64](../../tests/runner/lean/Registered/X86_64/lantern_db_word/Statement.lean), [ARM64](../../tests/runner/lean/Registered/ARM64/lantern_db_word/Statement.lean) and [RISC-V](../../tests/runner/lean/Registered/RISCV64/lantern_db_word/Statement.lean) cover the result, return convention, frame, accesses, stack, effects, termination and non-vacuity.
- The trace depends on addresses and the public count, independently of the data bytes. The caller establishes the memory and lifetime conditions. The loader preserves the linked instructions and ISA profile.
- The [linked checks](../../tests/runner/check_db_word_linked.py) cover the direct call from `lantern_db_state_diff`, its three-pointer setup and the word reload. [Vectors](../../tests/runner/db_word.c) exercise all partial lengths, full words, both signed extremes and unaligned reads.

## Type `Db`

The index of the history: a value with parts.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `size` | u64 | Bytes of the buffer |
| 8 | `first_slot` | u64 | The first slot of the index |
| 16 | `end_slot` | u64 | The slot after the highest block indexed, or `first_slot` |
| 24 | `slots` | PartRef | `DbSlot` entries: entry `i` for slot `first_slot` + `i`; its capacity in `count` |
| 40 | `roots` | PartRef | u64 entries: 0, or the slot - `first_slot` + 1 of a block; a power of two of them in `count` |
| 56 | `blocks` | u64 | The blocks indexed |

### Rules

- `DB_FIXED` (64) bytes of fixed fields; the parts follow in the order slots, roots.
- It indexes the history of the slots from `first_slot` below `end_slot`: for each slot the offsets of its records in their segments ([`DbSegment`](#type-dbsegment)), and for each block its root.
- A record's segment follows from its slot, so the index keeps offsets only.
- A block's root sits at the first free entry from the u64 of its first 8 bytes modulo the table's capacity, in order and around.

## Type `DbRoom`

The capacities of the parts of a `Db`.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `slots` | u64 | Capacity of `slots` |
| 8 | `roots` | u64 | Capacity of `roots`, a power of two |

## Type `DbPartLayout`

The two part references beginning at offset 24 of a Db.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `slots.offset` | u64 | Offset of the slots part, relative to the Db base |
| 8 | `slots.count` | u64 | Number of reserved `DbSlot` entries |
| 16 | `roots.offset` | u64 | Offset of the roots part, relative to the Db base |
| 24 | `roots.count` | u64 | Number of entries in the root probe table |

### Rules

- The first byte has eight-byte alignment and the view occupies 32 bytes.
- Both offsets are aligned. The slots offset is the end of the fixed Db header. The roots offset is the end of the counted slots span.
- The roots count is a positive power of two. The counted roots span fits in the enclosing Db extent.

## Type `DbSlot`

The records of one slot of the history.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `root` | Root | Its block's root, or zero |
| 32 | `block` | u64 | 0, or the offset + 1 of its block record in its block segment |
| 40 | `sidecars` | u64 | 0, or the offset + 1 of its first sidecar record in its sidecar segment |
| 48 | `sidecar_count` | u64 | The sidecars of the slot |
| 56 | `sidecar_end` | u64 | The offset after its last sidecar record |
| 64 | `sidecar_last` | u64 | The index of its last sidecar |
| 72 | `indices` | 16 bytes | The indices of its sidecars: bit i % 8 of byte i / 8 for index i |
| 88 | `state` | u64 | 0, or the offset + 1 of its block's post-state record in its state segment |
| 96 | `envelope` | u64 | Gloas: 0, or the offset + 1 of its block's envelope record in its block segment |

### Rules

- `DbSlot__mem` (104) bytes.

## Type `DbRecord`

The header of a record.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `kind` | u64 | `DB_BLOCK` (1), `DB_BLOB_SIDECAR` (2), `DB_COLUMN_SIDECAR` (3), `DB_STATE` (4), `DB_STATE_DIFF` (5) or `DB_ENVELOPE` (6) |
| 8 | `slot` | u64 | The slot of the block |
| 16 | `index` | u64 | The sidecar's index or column, 0 for a block, a state or an envelope |
| 24 | `root` | Root | The block's root |
| 56 | `bytes` | 24 bytes | A ByteList header of the SSZ bytes after the record's header: `size` 24 + `length`, `offset` 24 |
| 72 | `length` | u64 | The count of `bytes`: the SSZ bytes after the header |

### Rules

- A record is this header, then its SSZ bytes, then zero bytes up to a multiple of 8: 80 + `length` bytes, rounded up.
- A record starts at a multiple of 8 of its segment.
- The ByteList at 56 is valid in place, so the record's bytes in a mapped segment need no copy: lantern_db_add refuses another `size` or `offset`.
- `DB_RECORD_MAX`: 2^32 bytes of `length`.

## Type `DbSegment`

A file of the history: the records of `DB_SEGMENT_SLOTS` slots of one kind.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `records` | [`DbRecord`](#type-dbrecord) records | Each record at a multiple of 8, back to back |

### Rules

- The history holds the finalized blocks of the canonical chain, their blob or column sidecars, and with an archive some of their post-states.
- Segment `n` holds the records of the slots from `n` * `DB_SEGMENT_SLOTS`.
- Blocks, sidecars and states are in separate segments, so each can be dropped on its own.
- In a block segment the records are blocks, at most one for each slot, in any slot order: a backfill writes older blocks after newer ones.
- Gloas: a block segment holds the `SignedExecutionPayloadEnvelope` of a canonical block too, a `DB_ENVELOPE` record after the block's record, when the chain builds on its payload; at most one for each slot.
- In a sidecar segment they are blob or column sidecars; those of one slot are together, in ascending index order.
- In a state segment they are post-states of the slots' blocks, at most one for each slot: the first, at offset 0, a `DB_STATE` of the SSZ bytes of a `BeaconState`; each later one a `DB_STATE_DIFF` of a [`DbStateDiff`](#type-dbstatediff) against the first. So a state needs the segment's first record and its own.

## Type `DbStateDiff`

A diff that turns the SSZ bytes of the full state of a segment, `base`, into those of another state; lantern's own format of little endian u64s.

### Layout

| Offset | Field | Type | Meaning |
|---|---|---|---|
| 0 | `length` | u64 | The bytes of the state |
| 8 | `runs` | runs | Each an `offset` (u64), a `count` (u64), `count` bytes, and zero bytes to a multiple of 8 |

### Rules

- The patch: the first min(`base`'s bytes, `length`) bytes of `base`, zero bytes after them to `length`, then the bytes of each run at its `offset`.
- A valid diff: each run's `count` is above 0, its `offset` is a multiple of 8 and at least the end (`offset` + `count`) of the run before it, it ends at `length` or below, and its padding bytes are zero; the last run ends the diff's bytes.
- The runs lantern_db_state_diff writes: the words are the 8 byte pieces of the state's bytes from 0, the last one cut at `length`; a word differs when its bytes are not those of the patch's start (the first part of `base`, then zero bytes) at the same place. A run covers a group of differing words in which neighbours have at most 2 equal words between them; 3 or more equal words end a group, as another run's 16 bytes of header then cost less than those words. Its `offset` is its first word's, its end its last word's.
- So a diff holds at most 24 + `length` rounded up to a multiple of 8 bytes: a run's header costs 16 bytes, and a second run leaves out 24 bytes or more.

## Test vectors

- Lantern's cases `<preset>-phase0-db-index.bin`, made by tests/generator/db.py, a model of the rules of this file: block and sidecar segments of made up records over several segments, each with its index.
  - lantern_db_scan of each segment's bytes must give the case's valid length, and the `Db` after all segments must hold the case's `DbSlot` entries.
  - lantern_db_find_root of each block root of the case must give its slot, and of made up roots no slot.
  - Segments that end inside a record, or whose next record breaks a rule, must give the valid length up to that record.
  - lantern_db_prune to a later first slot must leave the entries from it, and lantern_db_find_root of a dropped root no slot.
  - lantern_db_drop_sidecars to the first slot of the second segment must leave no sidecar below it, and every block and every later sidecar as they were.
  - A `Db` of small room must give `LANTERN_BUFFER_TOO_SMALL`, and lantern_db_copy to twice the room must hold the same index.
  - State segments: a full state and diffs at slots with blocks, scanned after the block segments; a diff at offset 0, a full state above it, a state at a slot with no block, of another root, or a second at its slot must end the scan.
- Lantern's cases `<preset>-phase0-db-state_diff.bin`, made by tests/generator/db.py from the state diffs' rules: pairs of made up bytes as a full state and a later state, with equal bytes, changed words near and apart, longer and shorter states, and lengths that are no multiple of 8.
  - lantern_db_state_diff of the pair must give the case's diff; with an `out` of fewer bytes `LANTERN_BUFFER_TOO_SMALL` and the same `size`.
  - lantern_db_state_patch of the full state and the diff must give the state's bytes; with an `out` of fewer bytes `LANTERN_BUFFER_TOO_SMALL` and the same `size`.
  - Diffs that break a rule (a run past `length`, out of order, of `count` 0, at an `offset` no multiple of 8, with padding not zero, cut short, or with bytes after its last run) must give `LANTERN_INVALID_ENCODING` from lantern_db_state_patch.

## Results

<!-- CI generates the tick table for each function here. -->

### `lantern_db_size`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_init`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_copy`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_add`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_scan`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_find_root`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_prune`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_drop_sidecars`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_state_diff`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_state_patch`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 | ✅ | ✅ | ✅ |  |
| ARM64 | ✅ | ✅ | ✅ |  |
| RISC-V | ✅ |  |  |  |

### `lantern_db_differ`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_db_find`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_db_insert`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_db_layout`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_db_rehash`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |

### `lantern_db_word`

| ISA | Linux | Windows | macOS | `equal` |
|---|---|---|---|---|
| x86-64 |  |  |  |  |
| ARM64 |  |  |  |  |
| RISC-V |  |  |  |  |
