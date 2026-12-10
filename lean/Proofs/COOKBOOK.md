# Lantern ISA Proof Cookbook (Wave 2+)

Import the shared ISA `Helpers` module alongside `Contract` in every per-function `Equal.lean`.
All shared helpers are prebuilt in `~/lantern-base/` (zero rebuild cost per worker).

> **Note:** Always run Lean/Lake/Python proof checks on `40.160.28.6` via `~/lantern-bin/slot-run.sh`, never on the local Mac.

---

## Common Workflow (Per Function `<fn>`)

1. Extract built-code images:
   ```sh
   python3 -I tests/runner/extract_fn_image.py --isa x86_64 --fn <fn> --write
   python3 -I tests/runner/extract_fn_image.py --isa arm64 --fn <fn> --write
   python3 -I tests/runner/extract_fn_image.py --isa riscv64 --fn <fn> --write
   ```
2. Write `lean/Reference/LanternReference/<Mod>.lean` (EthLib-backed `Args`, `spec`, `CapacityRulesOutTooSmall` if applicable).
3. Write `lean/Proofs/LanternProofs/{X86_64,ARM64,RISCV64}/<fn>/Equal.lean` exposing `Lantern.<ISA>.<fn>.{machine, stepBound, equal, publicTrace, nonVacuity}`.
4. Register in `lean/verification-scope.json` and add `### Caller must` + `### Proofs` in `docs/reference/<section>.md`.
5. Regenerate & verify:
   ```sh
   python3 -I tests/runner/generate_proof_files.py
   LANTERN_SLOT=w<N> ~/lantern-bin/slot-run.sh python3 -I tests/runner/check_proofs.py check --function <fn> x86_64 arm64 riscv64
   ```
   (Confirm `"proved": true` in `build/verification/proofs-{x86_64,arm64,riscv64}-<fn>.json`.)

---

## 1. x86-64 (`LanternProofs.X86_64.Helpers`)

### Standard Imports & Opens
```lean
import LanternReference.<Mod>
import LanternModels.X86_64.<fn>Image
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.<fn>
open Lantern.Reference
open Lantern.Reference.<Mod>
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
```

### One-Line Helpers
- **Code loading & fetch** (parameterized by `bytes0` and your `instrAt : Nat → Option Instr`):
  - `bytesLoaded bytes0 base mem` — canonicality + exact bytes in `mem`.
  - `fetchAt bytes0 instrAt base s` — instruction fetch from `s.rip` / `s.mem`.
  - `fetchAt_of_loaded bytes0 instrAt base s off i hload hrip hinstr hfit` — discharges `e.fetch s = some i`.
  - `bytesLoaded_canonical_at hload k hk` — discharges `canonical (base + BitVec.ofNat 64 k) = true` for `jcc`/`jmp` targets.
- **64-bit registers & values**:
  - `trunc_q x` — `Value.trunc .q x = x`
  - `uval_q x` — `Value.uval .q x = x.toNat`
  - `getReg_q s r` — `s.getReg .q r = s.regs.get r`
  - `setReg_q_same s r v` — `(s.setReg .q r v).regs.get r = v`
  - `setReg_q_ne s r r' v hne` — `(s.setReg .q r v).regs.get r' = s.regs.get r'`
- **Trace closing & determinism** (works for BOTH leaf and calling functions):
  - `closes_unique r1 c1 r2 c2` — `t1 = t2 ∧ f1 = f2` for any `Run`s with `closes 0 t = true`.
  - `closes_unique_d r1 c1 r2 c2` — depth-parameterized version for `closes d t = true`.
  - `closes_append_ret hpre hret` — proves `closes 0 (t ++ [(pc, i_ret)]) = true`.
- **Trace projection (`Contract.project`)**:
  - `observe_append s t1 t2` / `run_foldl_eq hr` / `observe_mem_snd hy`
  - `dataBytes_append e b l1 l2` — splits `Contract.dataBytes e b (l1 ++ l2)`.
  - `dataBytes_eq_nil_of_no_access e b l h` — `[]` when every `DataAccess` has `addresses = []`.
  - `ret_accesses_filtered e s i hi hbound hbound_lt hrsp` — filters `ret`'s `[rsp, rsp+8)` read away into `stack e` whenever `8 ≤ e.bound < 2^64`.
  - `calls_append e l1 l2` / `calls_eq_nil_of_no_call e l h` / `callName_none_of_not_call e s ins h`
  - `stackUse_eq_of_const e l k hl hne` — exact constant stack usage (e.g. `8` for leaf).
  - `stackUse_le_of_all e l bound hl` — stack usage `≤ bound`.

---

## 2. ARM64 (`LanternProofs.ARM64.Helpers`)

### Standard Imports & Opens
```lean
import LanternReference.<Mod>
import LanternModels.ARM64.<fn>Image
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.<fn>
open Lantern.Reference
open Lantern.Reference.<Mod>
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
```

### One-Line Helpers
- **Code fetch from `Arm64.Program.ofWords`** (works for ANY `words0 : Array (BitVec 32)`, no per-word boilerplate needed):
  - `fetch_word_at base words0 m hload ⟨k, by decide⟩` — discharges `prog.fetchMem m (base + 4*k) = Arm64.decode words0[k]`.
  - `ofWords_code_length base words` / `ofWords_code_bytes base words k hk` / `canExec_rx_4`
- **Arithmetic & register file**:
  - `addWithCarry64_false_res x y` — `(AddWithCarry64 x y false).1 = x + y`
  - `addWithCarry64_false_c x y` — `(AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat)`
  - `writeReg64_readReg64_same s i hi v` — `(s.writeReg64 (.gpr i) v).readReg64 (.gpr i) = v`
  - `writeReg64_readReg64_diff s i j v hne` — `(s.writeReg64 (.gpr i) v).readReg64 (.gpr j) = s.readReg64 (.gpr j)`
- **`DWalk` & `Contract.project`**:
  - `dwalk_flat_step hrun hfetch hret hcall hrest` — one-liner for non-call/non-ret `DWalk` step at depth 0.
  - `DWalk.unique` (from `ARM64.Contract`) — trace/final-state determinism.
  - `stackUse_eq_zero_of_sp e evs hsp` / `stackUse_le_of_all e evs bound hsp`
  - `dataBytes_eq_nil_of_all e write evs h` / `calls_eq_nil_of_all e evs h`
- **Non-vacuity memory**:
  - `mkCodeMem base prog` — concrete `Arm64.Memory` holding `prog.code` with `Perm.rx`.
  - `mkCodeMem_codeLoaded base words0 (by decide) (by decide)` — discharges `prog.CodeLoaded (mkCodeMem base prog)` in 1 line.

---

## 3. RISC-V (`LanternProofs.RISCV64.Helpers`)

### Standard Imports & Opens
```lean
import LanternModels.RISCV64
import LanternModels.RISCV64.<fn>Image
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternReference.<Mod>

noncomputable section
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.<fn>
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.<Mod>
open Lantern.Contract
```

### One-Line Helpers
- **Image abbreviations** (define in your file):
  ```lean
  abbrev linkedByte (i : Nat) : BitVec 8 := ... -- apply relocations0 if any, else bytes0[i]
  abbrev Board (base : Addr) (m : SailMachine) : Prop := SailBoard base bytes0.size m
  abbrev Loaded (base : Addr) (m : SailMachine) : Prop := CodeLoaded base bytes0.size linkedByte m
  abbrev FnRun := SailRun (fun _ _ => []) (fun _ _ => none) -- or custom accesses/target
  ```
- **CPU / Sail correspondence & preservation**:
  - `RegistersAgree m s`, `writeGpr`, `setNextPC`, `setPC`, `writeRegCpu`, `reg_writeRegCpu_self`, `reg_writeRegCpu_other`
  - `RegistersAgree.writeGpr`, `RegistersAgree.next`, `RegistersAgree.setPC`
  - `SystemRegistersAgree.setNextPC`, `SystemRegistersAgree.writeGpr`, `SystemRegistersAgree.setPC`, `board_of_sys`, `bare_of_sys`
- **Fetch, decode & retire** (eliminates ~900 lines of Sail boilerplate):
  - `stepScalar_of_base` / `stepScalar_of_rvc`
  - `retire_alu_reg` / `retire_expanded_reg`
  - `pc_add_eq base bytes0.size off k hboard.inRange (by decide)`
  - `exec_SHIFTIOP` (`SLLI`, `SRLI`, `SRAI`)
  - `exec_ITYPE` (`ADDI`, `ANDI`, `ORI`, `XORI`, `SLTI`, `SLTIU`)
  - `exec_RTYPE` (`ADD`, `SUB`, `AND`, `OR`, `XOR`, `SLT`, `SLTU`, `SLL`, `SRL`, `SRA`)
  - `exec_BLTU` / `run_jump_to`
  - `step_ret_ra` — complete Sail `c.jr ra` (`0x8082`) step lemma at any offset!
  - Monad lemmas (`run_bind`, `run_pure`, `run_map`, `run_andM`, `run_orM`, `run_readRegister`, `run_readGpr`, `run_writeGpr`, `run_zca_ok`, `run_zicfilp_off`, `run_encdec_reg_ok`, `bne_regidx`).
- **Inversion & projection**:
  - `sailRun_step_inv` / `sailRun_ret_inv` / `registersAgree_unique`
  - `project_no_data` / `stackUse_eq_zero_of_sp` / `stackUse_le_of_all`
- **Compressed instruction expansion (`C_LD`, `C_SD`, etc.) — avoid `ZkrControl.get_16_random_bits`**:
  - Unfold `executeSupported` and `executeScalar` directly (`dsimp only [executeSupported, executeScalar]`) rather than rewriting `LeanRV64D.Functions.execute_Make_instruction_C`. `execute_Make_instruction_C`'s equation lemmas pull in Sail's `ZkrControl.get_16_random_bits` axiom, which fails `Axioms.lean`.
- **Non-vacuity concrete Sail witness** (eliminates ~270 lines of PMA/PMP/MMIO proofs!):
  - `let sail := mkTestSail (mkCodeMem bytes0.size linkedByte) cpu`
  - `board := mkTestSail_board _ cpu bytes0.size (by decide)` (for `bytes0.size ≤ 0x0FF00000`)
  - `view := mkTestSail_agree _ cpu`
  - `placed := mkTestSail_codeLoaded bytes0.size linkedByte cpu (by decide)`
- **`SailBoard` + `R_RISCV_BRANCH` + `HasExtM` (`divu` / `M` extension) + 4-byte `Ext_Ziccif` tail padding** (see `lantern_compressed_len/Equal.lean`):
  - **Branch relocations**: apply `relocations0` in `linkedByte` (e.g., patching the `R_RISCV_BRANCH` immediate bytes at the relocation offset so `bltu` targets the resolved local offset).
  - **4-byte fetch granule when `bytes0.size % 4 = 2`**: when a compressed 2-byte instruction (like `c.jr ra`) sits at `4*k` at the end of a `4*k + 2`-byte function, `Ext_Ziccif` fetches 4 bytes `[4*k, 4*k+4)`. Pad `SailBoard base (bytes0.size + 2) m` with two arbitrary trailing `.text` bytes (`paddedByte b26 b27`) quantified in `Loaded`.
  - **M-extension (`divu`, etc.)**: define `HasExtM m := ∃ mv, m.regs.get? .misa = some mv ∧ _get_Misa_M mv = 1#1` (carried in `Env.imageRead`, preserved across steps via `SystemRegistersAgree`), discharge `(currentlyEnabled .Ext_M).run m = .ok true m`, and in `nonVacuity` set `misa := (1#64 <<< 12) ||| (1#64 <<< 2)` (bits `M` and `C`).

### Data-RAM & Compressed Execution Helpers (`LanternProofs.RISCV64.SailDataHelpers`)

For functions that load/store data RAM (`lb`/`lbu`/`ld`/`sb`/`sd`, compressed `c.ld`/`c.sd`/etc.) or need `ScalarBoard` + `RAMWindow` + `RAMAgrees`, import the prebuilt `SailDataHelpers` module alongside `Helpers`:
```lean
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
```
- **`ScalarBoard` & non-vacuity**: `ScalarBoard m` (`0x80000000..0x100000000` `MainMemory` PMA, disabled PMP, Machine mode), `ScalarBoard.bare` (`→ BareMachine`), `ScalarBoard.toSailBoard` (`→ SailBoard`), `scalarStateInit` / `scalarStateInit_board` / `scalarStateInit_regsAgree`.
- **Data-RAM & fetch/retire**: `RAMWindow`, `ramWindowPred`, `canReadSpan`, `RAMAgrees`, `StateAgrees`, `readValue`/`read64Mem`, `writeMem1`, `storeBytes`, `write64Mem_agrees`, `fetch_RAM_rvc`, `fetch_RAM_base`, `execute_LOAD1_RAM`, `execute_LOAD8_RAM`, `execute_STORE1_RAM`, `execute_STORE8_RAM`, `retire_gpr`, `retire_gpr_expanded`, `retire_branch`, `retire_branch_expanded`, `retire_jump_expanded`, `retire_store_byte`, `retire_store_8`, `stepScalar_rvc`, `stepScalar_base`, `run_UTYPE_AUIPC`, `run_BTYPE_BEQ`, `run_BTYPE_BNE`, `run_BTYPE_BGEU`, `run_JAL`, `run_JALR_zero`.
- **Performance tip — opaque per-instruction `private theorem step_i` lemmas**: Keep each RISC-V per-instruction step in its own opaque `private theorem step_i` (exposing only `∃ m' s', stepScalar.run m = .ok (some ins) m' ∧ ...`) rather than stacking nested `let m1..mK` `SailMachine` terms (`setPC (writeGpr (setNextPC ...))`) inside a single theorem. Stacking transparent `let`-bound `SailMachine` terms causes exponential `whnf` blowup during elaboration and `leanchecker` replay.
- **Performance tip — opaque intermediate `CPU` states + `cpuStep_i` `rfl` lemmas (zero `whnf` timeouts, ~1.7s build)**: Similarly, in `eval_fn` do NOT let-bind `let s1 := cpuStep e.cpu i0; let s2 := cpuStep s1 i1; ...` or transport `▸` casts across nested `cpuStep` lets. Instead:
  1. Define one-line `private theorem cpuStep_iK (s : CPU) : cpuStep s iK = ... := rfl` lemmas (and `cpuStep_iK_reg` when only `mem`/store changes) for each instruction.
  2. In `eval_fn`, bind each intermediate `CPU` state via an opaque existential:
     ```lean
     obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i0 := ⟨_, rfl⟩
     rw [← hs1_eq] at hag1
     ```
     and project `s1.pc`, `s1.mem`, `s1.reg ...`, and `lp64dPreservedRegs` incrementally using `rw [hs1_eq, cpuStep_i0, cpuPut_reg, ...]` (or `cpuPut_reg_ne` / `cpuPut_reg_eq`). Because `s1..sN` stay opaque variables during `whnf`, `eval_fn` and `Equal.lean` compile in ~1.7s with zero `whnf` timeouts.

---

## 4. Loops & Axiom Hygiene (General)

- **Loops — use `Nat.strongRecOn` instead of `termination_by`**: For loop induction/simulation proofs, prefer `Nat.strongRecOn` over `termination_by` to avoid `PreDefinition.wfRecursion` elaboration timeouts.
- **Bitvector lemmas — use `by decide` (not `bv_decide`)**: Use `by decide` on small bitvector lemmas rather than `bv_decide`, which introduces `Lean.ofReduceBool` / `_native.bv_decide` axioms that fail `Axioms.lean`.
