# Benchmarks

| Item | Value |
|---|---|
| Program | [state.c](state.c), with the test runner's helpers of [tests/runner/runner.c](../tests/runner/runner.c) |
| Run | `bench/run.sh ISA VALIDATORS`: builds lantern for Linux in the lantern-build image and runs the program, under QEMU for an ISA other than the host's; then, on x86-64 and ARM64, the program built with asm-crypto's sha variant (shell.md, The sha variant); `VECTORS` sets the vector folder |
| CI | [.github/workflows/bench.yml](../.github/workflows/bench.yml): on an ARM64 and an x86-64 runner, on a push to a `bench/` branch, at 20000, 80000 and 1000000 validators |
| State | The first mainnet fulu `epoch_processing-rewards_and_penalties` pre-state of the vectors, its validators, balances, participations and inactivity scores repeated up to `VALIDATORS` |
| Timed | A copy of the state; ssz_hash_tree_root; lantern_state_root with a `StateCache` of the validators, empty and then unchanged; process_slots of one slot with the cache; get_beacon_committee with no cache and with a `CommitteeCache`, empty and filled; is_valid_indexed_attestation of 488 and of 31232 keys, with no cache and with a `PubkeyCache`, empty and filled; each epoch step and process_epoch; process_slots of a copy to the next epoch's first slot, with the cache; then, at the 10th slot of that epoch, a full signed block (8 attestations of every committee of a slot, a sync aggregate of the whole committee, the expected withdrawals): verify_block_signature, process_block with the committee and public key caches empty and then filled, lantern_state_root after it with the cache, get_total_active_balance, get_attesting_indices of one attestation, process_attestation and process_sync_aggregate alone, and process_sync_aggregate with each member's key found only among the last validators |

## Consolidation churn

- The machine is the Lane 1 AMD EPYC 4345P server. Use the Linux build image `sha256:b20aa81bc91e79d98404c22402711e34368ed15d9ec38af29afdb600703a16fc`. Run x86-64 natively on logical CPU 0, ARM64 under QEMU on CPU 1 and RISC-V under QEMU on CPU 2.
- Use `tests/runner/get_consolidation_churn_limit.sh bind linux-ISA` on both revisions. Keep each resulting `get-consolidation-churn-limit-mainnet-scalar.bin` with its revision. Only use trusted images from the binding check.
- In that image run `taskset -c CPU sh bench/consolidation.sh ISA BASELINE.bin CANDIDATE.bin`. [The benchmark](consolidation.c) times the Fulu entry with 20,000 and 80,000 active validators of 32 ETH each, quotient 65,536, minimum 128 ETH, cap 64 ETH and exactly sufficient scratch. It checks status and output after each call.
- Discard one warmup pair. Alternate call order over 15 measured pairs, each processing two million validators per version. Report process CPU nanoseconds per call. Require the slowest candidate sample to beat the fastest baseline sample at both sizes. QEMU measurements describe only those emulated workloads.

### One validator scan on Electra and Fulu

The baseline at `4130b7996fc5a839daa5a3dd885838f3ebb28811` calls both churn helpers. Each scans the validators. The candidate calls the balance helper once and applies the same cap to its rounded output. The caller now computes the minimum and subtracts it, with an additional conditional branch on RISC-V. The result, error handling, scratch requirement and public inputs stay the same. The local frame drops from 64 to 48 bytes, and the deepest path uses 64 fewer bytes including callees. Gloas code is unchanged.

The table reports minimum / median / maximum nanoseconds per call across 15 pairs with Clang 23.1.5 and QEMU 10.0.13 where indicated.

| Linux target | Validators | Baseline | Single scan |
|---|---:|---:|---:|
| x86-64 native | 20,000 | 23177.6 / 24128.5 / 24309.4 | 11624.0 / 12120.6 / 12309.1 |
| x86-64 native | 80,000 | 100058.5 / 101512.9 / 102380.5 | 49601.3 / 50643.6 / 51203.1 |
| ARM64 QEMU | 20,000 | 199763.0 / 203520.4 / 208084.9 | 100253.0 / 101719.8 / 103812.9 |
| ARM64 QEMU | 80,000 | 789389.2 / 793474.1 / 799783.9 | 393875.1 / 396690.8 / 399097.7 |
| RISC-V QEMU | 20,000 | 70746.6 / 71516.7 / 72444.0 | 35267.0 / 35570.5 / 36200.7 |
| RISC-V QEMU | 80,000 | 284307.1 / 284568.0 / 285046.1 | 142025.1 / 142252.4 / 142593.8 |

The slowest candidate beat the fastest baseline in all six comparisons. Native x86-64 median time fell by about half at both sizes.

## Fork-choice clock

On the dedicated AMD EPYC 4345P Linux host, the Phase 0 mainnet scalar benchmark compared the slot loop at `822cd86d` with the direct clock update. The Linux x86-64 run used CPU 10. QEMU user mode ran ARM64 on CPU 11 and RISC-V on CPU 12. Emulated times describe this host and workload only.

Each sample measures 16,384 calls with `CLOCK_MONOTONIC_RAW`. Reset the clock to genesis at 100 ms, the realized epochs to zero and the boost to a nonzero value before each call. Set the two unrealized epochs to 7 and 9. Cycle through gaps of 0, 1, 8 and 64 slots of 12,000 ms each, plus 101 ms. Check status, result, time, boost and both checkpoint epochs after each call. Discard one warmup pair, then alternate order over nine measured pairs.

| Linux execution | Loop, ns/call (min / median / max) | Direct, ns/call (min / median / max) | Loop / direct text bytes |
|---|---:|---:|---:|
| x86-64 native | 99.72 / 100.65 / 103.71 | 3.79 / 4.06 / 4.31 | 160 / 267 |
| ARM64 QEMU | 576.74 / 592.50 / 610.52 | 57.23 / 58.04 / 59.04 | 208 / 224 |
| RISC-V QEMU | 607.13 / 648.40 / 694.73 | 34.04 / 34.94 / 40.08 | 192 / 200 |

The maximum direct time was below the minimum loop time in each comparison. The loop sizes include alignment to the next symbol and exclude callees. The direct sizes count the linked leaf bytes. The function's own stack fell from 96 bytes on all three ISAs to eight on x86-64 and zero on ARM64 and RISC-V.

Build `bench/on_tick.c` with Clang at `-O2 -static -fuse-ld=lld` for each Linux target. Pass the baseline code file, its decimal entry offset and the candidate `on-tick-mainnet-scalar.bin` from the binding check. Extract the baseline from the nearest preceding `lantern_update_checkpoints` through the byte before `lantern_phase0_store_justified_checkpoint_state`, retaining the relative calls. The offset of `lantern_phase0_on_tick` was 256 on x86-64, 288 on ARM64 and 352 on RISC-V.

## Gloas self-build bid

The baseline at `83c41706d` hashes empty execution requests on each call. The leaf stores the root proved against ETHLIB for both presets. The Linux mainnet scalar comparison used an AMD EPYC 4345P with x86-64 on CPU 10, QEMU ARM64 on CPU 11 and QEMU RISC-V on CPU 12. Emulated times describe this host and workload only.

Compile `bench/upgrade_bid.c` for each Linux target with Clang at `-O2 -static -fuse-ld=lld`. Pass the baseline executable, its first hexadecimal `lantern_upgrade_bid` address from `llvm-nm -n`, the candidate executable and its corresponding address. The harness checks the bid against the original implementation, varies the slot, and checks status, slot and a root word during timing. Each sample uses 1,024 calls with a 1 MiB scratch allocation and `CLOCK_MONOTONIC_RAW`. Discard the warmup pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 3503.24 / 3509.45 / 3551.59 | 3.38 / 3.38 / 3.41 | 384 / 356 |
| ARM64 QEMU | 9302.37 / 9428.51 / 9456.75 | 28.57 / 28.64 / 29.17 | 336 / 304 |
| RISC-V QEMU | 10542.12 / 10846.78 / 11883.54 | 22.05 / 22.84 / 24.13 | 288 / 400 |

Baseline text includes padding through the next symbol and excludes callees. Leaf sizes use linked body lengths. The RISC-V version uses aligned 32-bit loads for the unaligned randomness field. Own stack usage fell from 192, 208 and 192 bytes respectively to eight, zero and zero. The leaf requires no hashing scratch.

## Gloas builder registry insertion

The Linux mainnet scalar comparison used an AMD EPYC 4345P with x86-64 on CPU 10, QEMU ARM64 on CPU 11 and QEMU RISC-V on CPU 12. The baseline at `3ad8b01f0` constructs a temporary builder, calls the index lookup and copies the record. The leaf scans directly and writes the record in place. Its larger body removes the temporary record and internal calls. Own stack use falls from 208, 224 and 208 bytes to eight, zero and zero respectively.

Compile `bench/add_builder_to_registry.c` for each Linux target with Clang at `-O2 -static -fuse-ld=lld`. Supply each executable followed by the first hexadecimal address of `lantern_add_builder_to_registry` from `llvm-nm -n`, baseline first. Each sample times 98,304 calls with `CLOCK_MONOTONIC_RAW`. Cycle equally through append to an empty list, reuse of the first entry and refusal of a short append. Vary the key, deposit slot and amount. Check the status, count and selected record words in the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 12.14 / 12.23 / 12.75 | 3.73 / 3.74 / 3.79 | 240 / 370 |
| ARM64 QEMU | 128.86 / 130.73 / 131.06 | 34.50 / 34.99 / 35.05 | 224 / 376 |
| RISC-V QEMU | 146.71 / 149.63 / 187.31 | 24.43 / 25.92 / 28.63 | 176 / 372 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. The measurements cover only this workload on this host. Long scans and native ARM64 or RISC-V hardware may give different results.

## Pending builder withdrawals

The mainnet scalar benchmark uses an AMD EPYC 4345P with x86-64 pinned to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. The baseline at `a253bdc41` calls the address append helper once per record. The leaf calculates the count and checks overflow once before copying the prefix. Own stack use falls from 144 bytes to eight on x86-64 and zero on ARM64 and RISC-V.

Compile `bench/get_builder_withdrawals.c` for each Linux target with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by the first hexadecimal address of `lantern_get_builder_withdrawals` from `llvm-nm -n`, baseline first. Each sample times 32,768 calls with `CLOCK_MONOTONIC_RAW`. Cycle through queue lengths 0, 1, 6 and 16 and prior counts 0 through 2. Vary the starting index and check status, both counts, next index and last emitted index in the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 9.04 / 9.17 / 9.21 | 4.67 / 4.89 / 4.93 | 240 / 197 |
| ARM64 QEMU | 94.26 / 94.35 / 94.57 | 41.83 / 41.98 / 42.54 | 288 / 204 |
| RISC-V QEMU | 138.04 / 141.38 / 182.86 | 31.79 / 33.06 / 36.64 | 240 / 200 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. Timing applies to this workload and host. Native ARM64 and RISC-V timing may differ.

## Builder sweep withdrawals

The mainnet scalar benchmark uses an AMD EPYC 4345P with x86-64 pinned to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. The baseline at `1682893c3` builds a combined withdrawal list in scratch. The leaf scans both lists in place. Own stack use falls from 176 bytes to eight on x86-64 and zero on ARM64 and RISC-V.

Compile `bench/get_builders_sweep_withdrawals.c` for each Linux target with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by the first hexadecimal address of `lantern_get_builders_sweep_withdrawals` from `llvm-nm -n`, baseline first. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through builder counts 0, 1, 6 and 16 and prior counts 0 through 2. Start at the final builder with all builders eligible. Vary the first withdrawal index and check status, both counts, next index and last emitted index in the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 49.94 / 50.73 / 92.50 | 22.53 / 25.67 / 45.75 | 448 / 437 |
| ARM64 QEMU | 402.27 / 409.04 / 413.02 | 197.50 / 200.38 / 202.32 | 496 / 600 |
| RISC-V QEMU | 523.01 / 531.52 / 616.55 | 124.97 / 126.79 / 193.67 | 560 / 564 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. Timing applies to this workload and host. Native ARM64 and RISC-V timing may differ.

## Validator sweep withdrawals

The Gloas mainnet scalar benchmark uses an AMD EPYC 4345P with native x86-64 on CPU 10, QEMU ARM64 on CPU 11 and QEMU RISC-V on CPU 12. The baseline at `fea877d76` concatenates the prior and new withdrawal lists. The leaf scans both in place and reduces own stack use from 176 bytes to eight on x86-64 and zero on ARM64 and RISC-V.

Compile `bench/get_validators_sweep_withdrawals.c` for each Linux target with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by the hexadecimal address of `lantern_gloas_get_validators_sweep_withdrawals` from `llvm-nm -n`, baseline first. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through validator counts 0, 1, 6 and 16 and prior counts 0 through 2. Start at the final validator with all validators eligible for full withdrawal. Vary the first withdrawal index. Check status, both counts, next index and last emitted index in the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 66.22 / 66.74 / 67.76 | 28.91 / 30.02 / 30.48 | 560 / 509 |
| ARM64 QEMU | 698.66 / 703.55 / 705.29 | 264.46 / 265.95 / 268.99 | 640 / 700 |
| RISC-V QEMU | 853.66 / 906.11 / 914.79 | 133.29 / 135.45 / 136.19 | 576 / 652 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. Timing applies to this workload and host. Native ARM64 and RISC-V timing may differ.

## Pending partial withdrawals

The Gloas mainnet scalar benchmark uses an AMD EPYC 4345P with native x86-64 on CPU 10, QEMU ARM64 on CPU 11 and QEMU RISC-V on CPU 12. The baseline at the previous validator sweep commit concatenates the prior and new withdrawal lists. The leaf scans both in place and reduces own stack use from 160 bytes to eight on x86-64 and zero on ARM64 and RISC-V.

Compile `bench/get_pending_partial_withdrawals.c` for each Linux target with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by the hexadecimal address of `lantern_gloas_get_pending_partial_withdrawals` from `llvm-nm -n`, baseline first. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through queue lengths 0, 1, 6 and 16 and prior counts 0 through 2. Use one eligible validator per entry and exercise both requested and balance-limited amounts. Vary the first withdrawal index. Check status, both counts, next index and last emitted index in the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 30.54 / 30.88 / 31.72 | 14.09 / 14.31 / 14.87 | 528 / 483 |
| ARM64 QEMU | 299.20 / 300.35 / 303.27 | 152.09 / 152.84 / 154.84 | 592 / 680 |
| RISC-V QEMU | 390.33 / 393.78 / 396.33 | 85.70 / 86.91 / 87.36 | 512 / 628 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. Timing applies to this workload and host. Native ARM64 and RISC-V timing may differ.

## Unslashed participation indices

On an AMD EPYC 4345P, compare the Gloas mainnet scalar baseline at `c52aa2dfe` with a single scan that reads each validator and its participation byte directly. The leaf uses eight bytes of stack on x86-64 and zero on ARM64 and RISC-V. The baseline used 128 bytes on each ISA plus callee frames.

Compile `bench/get_unslashed_participating_indices.c` for each Linux ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass the baseline executable and hexadecimal address of `lantern_gloas_get_unslashed_participating_indices` from `llvm-nm -n`, then the candidate executable and address. Pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through 0, 1, 16 and 64 active validators, slash odd indices, set all flags and vary the requested bit and epoch. Check the status, offset, count and last index inside the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 80.86 / 81.62 / 83.31 | 18.37 / 18.84 / 19.53 | 384 / 225 |
| ARM64 QEMU | 549.62 / 554.22 / 576.33 | 134.02 / 135.10 / 136.12 | 480 / 260 |
| RISC-V QEMU | 809.36 / 833.00 / 1028.76 | 77.13 / 78.82 / 96.43 | 432 / 236 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. QEMU timings describe this host and workload only.

## Inactivity score updates

On an AMD EPYC 4345P, compare the Gloas mainnet scalar version at `c52aa2dfe` with the leaf that uses a single pass and checks arithmetic. The baseline uses the same inactivity update code as the intervening participation-index change.

Compile `bench/process_inactivity_updates.c` for each Linux ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by its hexadecimal `lantern_gloas_process_inactivity_updates` address from `llvm-nm -n`, baseline first. Pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through 0, 1, 16 and 64 active validators with odd indices slashed, all participation bits set, and alternating leak and recovery conditions. Check status, result and the first score inside the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 46.40 / 47.15 / 48.67 | 41.84 / 43.24 / 44.08 | 368 / 285 |
| ARM64 QEMU | 277.07 / 277.31 / 278.78 | 153.65 / 154.46 / 155.07 | 432 / 336 |
| RISC-V QEMU | 279.09 / 293.72 / 361.75 | 94.80 / 108.48 / 127.17 | 400 / 308 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. QEMU timings describe this host and workload only.

## Pending consolidations

On an AMD EPYC 4345P, compare the Gloas mainnet scalar version at `b3248941d` with the leaf that checks target balance overflow before transferring funds.

Compile `bench/process_pending_consolidations.c` for each Linux ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by its hexadecimal `lantern_gloas_process_pending_consolidations` address from `llvm-nm -n`, baseline first. Pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through queues of 0, 1, 16 and 64 entries with odd sources slashed. Check status, result, queue length and the first two balances inside the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 30.72 / 31.15 / 31.39 | 13.10 / 13.20 / 13.37 | 288 / 236 |
| ARM64 QEMU | 421.41 / 423.71 / 425.51 | 126.90 / 127.17 / 129.39 | 352 / 280 |
| RISC-V QEMU | 522.20 / 539.43 / 542.88 | 81.07 / 81.43 / 83.99 | 336 / 260 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. QEMU timings describe this host and workload only.

## Builder payment rotation

On an AMD EPYC 4345P, compare Gloas mainnet scalar code at `db931334d` with the leaf that accumulates active balance and releases payments directly.

Compile `bench/process_builder_pending_payments.c` for each Linux ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by its hexadecimal `lantern_gloas_process_builder_pending_payments` address from `llvm-nm -n`, baseline first. Pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. Cycle through 0, 1, 16 and 64 active validators. Reset the queue, alternate zero and maximum weights for the first 32 payments and seed the next 32 weights. Check status, result, withdrawal count, first amount and both halves of the payment window inside the timed loop. Discard the first pair and alternate order over nine pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 185.94 / 187.36 / 189.29 | 176.64 / 178.24 / 180.55 | 336 / 358 |
| ARM64 QEMU | 1071.83 / 1219.26 / 1521.27 | 477.97 / 506.31 / 532.50 | 400 / 384 |
| RISC-V QEMU | 1569.00 / 1603.52 / 1633.71 | 560.09 / 570.72 / 579.28 | 368 / 364 |

Baseline sizes include padding through the next symbol and exclude callees. Leaf sizes use linked body lengths. QEMU timings describe this host and workload only.

## Justification and finalization

Compare the Gloas mainnet scalar body at `db931334d` with the leaf that checks balance products, root availability and checkpoint arithmetic before updating the state. The intervening builder payment change leaves the baseline body unchanged.

On an AMD EPYC 4345P, compile `bench/weigh_justification_and_finalization.c` for each Linux ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass the two executables in baseline then leaf order, each followed by its hexadecimal `lantern_gloas_weigh_justification_and_finalization` address from `llvm-nm -n`. Pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. Discard a warmup pair and alternate order over nine timed pairs. Each sample uses `CLOCK_MONOTONIC_RAW` around 8,192 calls at slot 321. With total balance three, cycle through all four pairs of target balances one and two. Reset the bits and checkpoint epochs and check status, result, bits and all three epochs inside the loop.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 13.31 / 13.47 / 13.94 | 6.51 / 6.72 / 6.96 | 607 / 576 |
| ARM64 QEMU | 136.73 / 137.51 / 139.08 | 48.60 / 48.91 / 49.10 | 640 / 596 |
| RISC-V QEMU | 179.72 / 185.38 / 187.77 | 31.27 / 31.61 / 31.90 | 646 / 616 |

Sizes exclude callees. QEMU timings describe this host and workload only.

## Slashing penalties

Compare the mainnet Gloas scalar body at `d154037a4` with the leaf that checks both sums and penalty products. The x86-64 loop checks four slashing entries per iteration.

On an AMD EPYC 4345P, compile `bench/process_slashings.c` for each Linux ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass the baseline executable and hexadecimal `lantern_gloas_process_slashings` address from `llvm-nm -n`, followed by the new executable and address. Pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12. Discard a warmup pair and alternate order over nine timed pairs.

Each sample uses `CLOCK_MONOTONIC_RAW` around 512 calls with 4,096 active validators at 32 ETH each. One validator in eight is due for a penalty at slot 256. The first slashings entry holds 4,096 ETH. Each call resets the first balance to 32 ETH and checks status, result, the first debit to 29 ETH and the unchanged second balance.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) | Baseline / leaf bytes |
|---|---:|---:|---:|
| x86-64 native | 5688.13 / 5785.52 / 5829.19 | 5412.71 / 5552.41 / 5755.52 | 330 / 449 |
| ARM64 QEMU | 41988.65 / 42156.29 / 44762.06 | 32884.38 / 33002.64 / 34161.81 | 408 / 412 |
| RISC-V QEMU | 35751.84 / 36610.92 / 37812.65 | 23742.26 / 24502.34 / 25605.55 | 338 / 400 |

Sizes exclude callees. QEMU timings describe this host and workload only.

## Indexed payload attestations

Compare the Linux mainnet Gloas scalar body at `694a27528` with the direct PTC scan and tail sort. Compile `bench/get_indexed_payload_attestation.c` for each ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass the baseline executable and hexadecimal `lantern_gloas_get_indexed_payload_attestation` address from `llvm-nm -n`, then the new executable and address. On an AMD EPYC 4345P, pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12.

Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. The slot is 256 and every eighth seat signs, yielding 64 entries with 32 distinct indices. Each call checks the status, array offset and count, the two endpoint indices and the final signature word. Discard the warmup pair and alternate order over nine timed pairs.

| Linux execution | Baseline ns/call (min / median / max) | Direct scan ns/call (min / median / max) | Baseline / new bytes |
|---|---:|---:|---:|
| x86-64 native | 633.96 / 638.86 / 641.22 | 432.39 / 436.35 / 451.93 | 283 / 265 |
| ARM64 QEMU | 2889.90 / 2902.12 / 2909.30 | 2411.16 / 2414.20 / 2431.26 | 328 / 256 |
| RISC-V QEMU | 1574.05 / 1593.47 / 1671.31 | 1362.57 / 1388.55 / 1482.99 | 300 / 252 |

Sizes exclude callees. The emulated timings apply only to this host and workload.

## Store resizing

Compare the Linux mainnet scalar body at `694a27528` with the checked inline copy. Compile `bench/store_copy.c` for each ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass the baseline executable and hexadecimal `lantern_store_copy` address from `llvm-nm -n`, followed by the new executable and address. On an AMD EPYC 4345P, pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12.

Each sample times 8,192 calls with `CLOCK_MONOTONIC_RAW`. A store with 16 blocks and 128 validators grows to hold 32 blocks and 160 validators. Each call checks the status, part offsets, new validator count, final word of both live regions and the sentinel in the last new entry. Discard one warmup pair and alternate order for nine timed pairs.

| Linux execution | Baseline ns/call (min / median / max) | Inline copy ns/call (min / median / max) |
|---|---:|---:|
| x86-64 native | 108.33 / 111.13 / 131.42 | 105.78 / 106.81 / 123.12 |
| ARM64 QEMU | 1086.70 / 1089.94 / 1091.80 | 992.31 / 996.08 / 1003.67 |
| RISC-V QEMU | 818.50 / 833.91 / 842.14 | 695.09 / 701.95 / 705.29 |

The emulated timings apply only to this host and workload.

## Beacon state relocation

Compare the Linux minimal scalar Gloas body at `370a36fea` with the single-pass copy. Compile `bench/beacon_state_copy.c` for each ISA with Clang at `-O2 -static -fuse-ld=lld`. Pass each executable followed by the hexadecimal address of `lantern_gloas_beacon_state_copy` from `llvm-nm -n`, baseline first. On an AMD EPYC 4345P, pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12.

The 15-part state has 64 validators, eight extra validator slots requested and a 248-byte bid. Each of 8,192 calls per sample checks status, offsets, the last validator and inactivity words and the bid header. Discard a warmup pair, then alternate order for nine timed pairs using `CLOCK_MONOTONIC_RAW`.

| Linux execution | Baseline ns/call (min / median / max) | Single pass ns/call (min / median / max) |
|---|---:|---:|
| x86-64 native | 174.35 / 175.04 / 176.69 | 164.87 / 165.75 / 167.43 |
| ARM64 QEMU | 1927.68 / 1937.22 / 1967.77 | 1671.88 / 1676.82 / 1687.00 |
| RISC-V QEMU | 1474.75 / 1497.90 / 1513.53 | 1176.08 / 1201.75 / 1209.31 |

The leaf removes the 112-byte frame and separate sizing pass. On failure it can write part of the output before detecting the size error. The emulated timings apply only to this host and workload.

## Builder exit requests

Compare Linux mainnet scalar Gloas at `2300220a0` with the leaf. Compile [the benchmark](process_builder_exit_request.c) for each ISA using Clang with `-O2 -static -fuse-ld=lld`. Pass the two executables, baseline first, each followed by its hexadecimal address of `lantern_gloas_process_builder_exit_request` from `llvm-nm -n`. On the AMD EPYC 4345P host, pin native x86-64 to CPU 10, QEMU ARM64 to CPU 11 and QEMU RISC-V to CPU 12.

Each sample covers 65,536 calls with 1, 16, 64 or 256 builders, 16 queued withdrawals and 64 payments. The four cases are an unknown key, a builder already exiting, a pending balance and an accepted exit. Each hit uses the last builder. Timing with `CLOCK_MONOTONIC_RAW` includes resetting and checking the result and epoch. Discard one warmup pair and alternate order over nine measured pairs.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) |
|---|---:|---:|
| Native x86-64 | 86.27 / 87.89 / 89.38 | 58.90 / 60.36 / 68.16 |
| ARM64 under QEMU | 634.16 / 635.74 / 650.72 | 315.96 / 320.63 / 328.44 |
| RISC-V under QEMU | 400.33 / 405.54 / 433.88 | 219.03 / 222.01 / 229.77 |

The leaf eliminates the 192-byte frame and uses four-byte key reads and single-byte address reads. These measurements apply to this host and workload. The emulated results do not estimate native ARM64 or RISC-V performance.

## Validator registry appends

Compare the scalar Linux Gloas mainnet build at `860e107bf` with the leaf. Compile [the benchmark](add_validator_to_registry.c) for each ISA with Clang and `-O2 -static -fuse-ld=lld`. Pass the two binaries, baseline first, each followed by the hexadecimal address of `lantern_gloas_add_validator_to_registry` from `llvm-nm -n`.

Each sample runs 131,072 calls with room for 64 validators. One call in four encounters a full registry. The others append a validator with 32 or 81 ETH. The timer includes resetting and checking the five counts and checking the new key and balance on success. Discard one warmup pair and alternate order over nine measured pairs on the AMD EPYC 4345P.

| Linux execution | Baseline ns/call (min / median / max) | Leaf ns/call (min / median / max) |
|---|---:|---:|
| Native x86-64 on CPU 10 | 26.12 / 26.35 / 28.31 | 5.23 / 5.32 / 5.41 |
| ARM64 under QEMU on CPU 11 | 133.28 / 133.98 / 140.14 | 42.55 / 43.90 / 44.50 |
| RISC-V under QEMU on CPU 12 | 154.12 / 155.16 / 163.34 | 29.15 / 29.86 / 30.19 |

Inlining the constructor and list writes removes the temporary validator and replaces the 240-byte stack budget with the return address alone on x86-64 and zero bytes on the other ISAs. The measurements apply to this host and workload. The QEMU results measure emulated execution.

## Committee counts per slot

Compare the scalar Linux mainnet Gloas binary at `205448fb0` with the fused count scan. Compile [the benchmark](get_committee_count_per_slot.c) for each ISA with Clang and `-O2 -static -fuse-ld=lld`. Pass the baseline binary and the hexadecimal address of `lantern_gloas_get_committee_count_per_slot` from `llvm-nm -n`, followed by the new binary and its address.

Each sample checks status and result for floor(2,000,000 / (n + 512)) calls with all n validators active at epoch 23. The benchmark discards one warmup pair and alternates order for nine pairs. Each cell gives the median baseline time divided by the new time, with the minimum and maximum ratios in parentheses. Values above one indicate a speedup.

| Execution on AMD EPYC 4345P | Validators | No cache | Miss | First entry hit |
|---|---:|---:|---:|---:|
| Native x86-64 | 64 | 38.82 (34.46–50.27) | 1.39 (1.30–1.40) | 1.00 (0.95–1.01) |
| Native x86-64 | 8,192 | 1.39 (1.33–1.45) | 1.39 (1.37–1.40) | 1.01 (1.00–1.05) |
| Native x86-64 | 16,384 | 1.12 (1.11–1.12) | 1.11 (1.11–1.11) | 1.00 (1.00–1.01) |
| Native x86-64 | 262,200 | 1.31 (1.27–1.36) | 1.30 (1.08–1.36) | 1.01 (1.00–1.02) |
| ARM64 under QEMU | 64 | 39.14 (38.49–39.31) | 2.98 (2.96–3.00) | 1.74 (1.58–1.75) |
| ARM64 under QEMU | 8,192 | 3.94 (3.93–3.96) | 3.87 (3.87–3.90) | 1.73 (1.72–1.76) |
| ARM64 under QEMU | 16,384 | 3.95 (3.95–3.96) | 3.92 (3.91–3.94) | 1.74 (1.69–1.74) |
| ARM64 under QEMU | 262,200 | 3.70 (3.69–3.73) | 3.69 (3.68–3.83) | 1.70 (1.65–1.87) |
| RISC-V under QEMU | 64 | 52.89 (51.06–55.61) | 2.61 (2.56–2.92) | 1.00 (0.99–1.01) |
| RISC-V under QEMU | 8,192 | 10.81 (9.81–11.03) | 10.22 (10.19–10.26) | 0.99 (0.99–1.01) |
| RISC-V under QEMU | 16,384 | 10.79 (10.76–10.90) | 10.44 (10.42–10.47) | 1.00 (1.00–1.02) |
| RISC-V under QEMU | 262,200 | 4.02 (3.00–4.15) | 3.07 (3.01–3.10) | 1.00 (0.87–1.01) |

The scan avoids materializing an index list and stops at the committee cap. The scratch requirement and the 336-byte frame stay fixed. Native x86-64 cache hits were close to parity. The QEMU ratios describe emulation on this host.

## Block capacity

[block_room.c](block_room.c) compares the original calls and stack-built queries at
`7502eb025` with the read-only descriptor and inlined capacity checks. The workload
uses the scalar Linux x86-64 mainnet binaries on one pinned AMD EPYC 4345P core.
For each fork, it alternates the two implementations for 12 pairs of 500,000
calls, drops the warm-up pair and reports the median paired speed ratio.

On [fixture](../tests/generator/block_room.py) 22, every reservation fits. The
candidate ran 1.24–1.67 times as fast across all forks. On fixture 1, the first
vote lacks room. The ratios ranged from 0.88 to 4.77. Bellatrix and Gloas each
took about 0.2 ns longer on that early exit. The leaf uses 868 bytes of x86-64
code and 136 read-only bytes per fork and preset, with no stack frame. The
measurements describe this CPU and workload only.

### Gloas proposer boost

[boost_applies.c](boost_applies.c) compares scalar Linux x86-64 mainnet code
from `fdff0d2f0` with the pointer ABI on one pinned AMD EPYC 4345P core.
Pass the old image and helper address, then the new image, helper address
and committee fraction address in hexadecimal. Both timings include the
checked committee fraction. Each pair alternates the order of the two
implementations and uses 100,000 calls each. The table gives medians over
15 pairs after one warm-up pair, with 16 block rows.

| Case | Validators | Previous ns | Pointer ABI ns | Median paired speed ratio |
|---|---:|---:|---:|---:|
| At threshold | 0 | 2.18 | 1.92 | 1.14 |
| Strong parent | 128 | 62.11 | 56.14 | 1.11 |
| Weak, no early equivocation | 128 | 72.06 | 64.35 | 1.12 |
| Weak, last row equivocates early | 128 | 70.99 | 63.87 | 1.11 |

The caller reuses its frame for two inputs and the decision. The leaf needs
only the return address on x86-64 and no stack on ARM64 or RISC-V. The
timings apply to this machine and workload.

## Attestation score ABI revision

[attestation_score.c](attestation_score.c) compares the earlier two-register
return and the three-pointer interface on one pinned AMD EPYC 4345P core.
Use the scalar Linux x86-64 mainnet image and hexadecimal leaf address for
each version, followed by 0 for Fulu or 1 for Gloas. The baseline is the
linked image immediately before the score ABI change. Each measurement uses
20,000 calls with alternating order. Values are median nanoseconds per call
over 15 pairs following one warm-up pair.

| Workload on 16 blocks | Fulu previous | Fulu revised | Gloas previous | Gloas revised |
|---|---:|---:|---:|---:|
| Empty registry | 1.12 | 0.93 | 1.49 | 0.94 |
| 128 inactive validators | 47.23 | 61.35 | 47.36 | 62.54 |
| 128 direct votes | 103.52 | 108.46 | 112.31 | 154.24 |
| 128 votes crossing 15 edges | 1335.70 | 1293.81 | 1329.97 | 1473.23 |

This contract revision moves the score into caller-owned memory and
eliminates the Gloas leaf's register-save frame. Short scans cost more on
this CPU, particularly direct Gloas votes. The numbers exclude caller query
construction and describe only the two measured images.

## Store pruning scratch alignment

[store_prune.c](store_prune.c) measures pruning a mainnet chain with no
validators and its first node finalized. Pass the scalar Linux x86-64 Gloas
image and hexadecimal entry address before the alignment fix, followed by
the same pair after the fix. The store stays live for repeated calls. Each
pair alternates measurement order on one pinned AMD EPYC 4345P core.
The table gives median nanoseconds per call over 15 pairs after warm-up.

| Retained nodes | Previous | Aligned scratch map |
|---:|---:|---:|
| 1 | 2.62 | 2.60 |
| 16 | 21.89 | 24.74 |
| 256 | 521.26 | 430.73 |

The additional mask keeps word accesses aligned for nonmultiple-of-eight
capacities. These timings use exact-fit buffers. The 16-node case was
slower on this CPU and the 256-node case was faster.
