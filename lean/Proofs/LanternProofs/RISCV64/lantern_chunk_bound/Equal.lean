import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_chunk_boundImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternReference.ChunkBound

/-!
Equivalence, capacity, public-trace, and non-vacuity proofs for `lantern_chunk_bound` on RISC-V (`RV64GC`, LP64D).
Executes against the pinned Sail `Lantern.Models.RISCV64.stepScalar` semantics and the
extracted `Lantern.Models.RISCV64.lantern_chunk_bound` code image (with `R_RISCV_BRANCH` relocation resolved).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_chunk_bound

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_chunk_bound
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.ChunkBound
open Lantern.Contract

/-! ### Linked Code Image (Applying `R_RISCV_BRANCH` from `relocations0`) -/

/-- Apply the recorded branch relocation `⟨0x16, ".local+0x22", "R_RISCV_BRANCH"⟩`
    to `bytes0`: resolves `bltu t1, a0, 0` (`0x00a36063`) at offset `0x16` to `bltu t1, a0, +12`
    (`0x00a36663`), patching byte `0x17` from `0x60` to `0x66`. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 = [⟨0x16, ".local+0x22", "R_RISCV_BRANCH"⟩] ∧ i = 0x17 then
      0x66
    else
      raw
  BitVec.ofNat 8 patched.toNat

abbrev linkedHalf (off : Nat) : BitVec 16 := halfAt linkedByte off

abbrev linkedWord (off : Nat) : BitVec 32 := wordAt linkedByte off

abbrev Board (base : Addr) (m : SailMachine) : Prop := SailBoard base bytes0.size m

abbrev Loaded (base : Addr) (m : SailMachine) : Prop := CodeLoaded base bytes0.size linkedByte m

abbrev FnRun := SailRun (fun _ _ => []) (fun _ _ => none)

private theorem bytes0_size : bytes0.size = 36 := by decide

/-! ### Exact Decodes of All 11 Instructions in `lantern_chunk_bound` -/

private theorem lw_00 : linkedWord 0 = 0x01055293#32 := by decide
private theorem lw_04 : linkedWord 4 = 0x03051313#32 := by decide
private theorem lw_08 : linkedWord 8 = 0x00603333#32 := by decide
private theorem lh_0c : linkedHalf 12 = 0x929a#16 := by decide
private theorem lh_0e : linkedHalf 14 = 0x028e#16 := by decide
private theorem lw_10 : linkedWord 16 = 0x01950313#32 := by decide
private theorem lh_14 : linkedHalf 20 = 0x4585#16 := by decide
private theorem lw_16 : linkedWord 22 = 0x00a36663#32 := by decide
private theorem lw_1a : linkedWord 26 = 0x00530533#32 := by decide
private theorem lw_1e : linkedWord 30 = 0x006535b3#32 := by decide
private theorem lh_22 : linkedHalf 34 = 0x8082#16 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x01055293#32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP (16#6, .Regidx 10#5, .Regidx 5#5, .SRLI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_04 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x03051313#32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP (48#6, .Regidx 10#5, .Regidx 6#5, .SLLI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_08 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00603333#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 0#5, .Regidx 6#5, .SLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_0c (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x929a#16).run m =
      .ok (.Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 6#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_0e (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x028e#16).run m =
      .ok (.Make_instruction_C (.C_SLLI (3#6, .Regidx 5#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_10 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x01950313#32).run m =
      .ok (.Make_instruction_I (.ITYPE (25#12, .Regidx 10#5, .Regidx 6#5, .ADDI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_14 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4585#16).run m =
      .ok (.Make_instruction_C (.C_LI (1#6, .Regidx 11#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_16 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00a36663#32).run m =
      .ok (.Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1a (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00530533#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_1e (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x006535b3#32).run m =
      .ok (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

/-! ### Per-Instruction Step Proofs (`step_00` .. `step_22`) -/

private theorem step_00 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_S (.SHIFTIOP (16#6, .Regidx 10#5, .Regidx 5#5, .SRLI)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 4 ∧
      s'.reg 5 = s.reg 10 >>> 16 ∧
      (∀ r, r ≠ 5#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_S (.SHIFTIOP (16#6, .Regidx 10#5, .Regidx 5#5, .SRLI))
  let v := s.reg 10 >>> 16
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 5 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 5 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 5 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' :=
    ((hagree.next _).writeGpr 5 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 5 v (exec_SHIFTIOP m1 s (hagree.next _) 16#6 10 5 .SRLI)
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 0 0x01055293#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_00 (by decide) (dec_00 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · change s.pc + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 4
    rw [hpc, pc_add_eq base bytes0.size 0 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_04 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_S (.SHIFTIOP (48#6, .Regidx 10#5, .Regidx 6#5, .SLLI)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 8 ∧
      s'.reg 6 = s.reg 10 <<< 48 ∧
      (∀ r, r ≠ 6#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_S (.SHIFTIOP (48#6, .Regidx 10#5, .Regidx 6#5, .SLLI))
  let v := s.reg 10 <<< 48
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 6 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 6 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 6 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 6 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 6 v (exec_SHIFTIOP m1 s (hagree.next _) 48#6 10 6 .SLLI)
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 4 0x03051313#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_04 (by decide) (dec_04 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 4 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_08 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 0#5, .Regidx 6#5, .SLTU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 12 ∧
      s'.reg 6 = (if 0 < (s.reg 6).toNat then 1#64 else 0#64) ∧
      (∀ r, r ≠ 6#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 0#5, .Regidx 6#5, .SLTU))
  let v : Addr := if (s.reg 0).toNat < (s.reg 6).toNat then 1 else 0
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 6 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 6 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 6 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 6 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 6 v (exec_RTYPE m1 s (hagree.next _) 6 0 6 .SLTU)
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 8 0x00603333#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_08 (by decide) (dec_08 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 8 4 hboard.inRange (by decide)]
  · have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    change (writeRegCpu s 6 v).reg 6 = _
    rw [reg_writeRegCpu_self s (by decide) v]
    simp [v, h0]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_0c (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 12) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 6#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 14 ∧
      s'.reg 5 = s.reg 5 + s.reg 6 ∧
      (∀ r, r ≠ 5#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 6#5))
  let exp := instruction.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .ADD))
  let v := s.reg 5 + s.reg 6
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 5 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 5 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 5 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 5 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := rfl
  have hret := retire_expanded_reg m s hagree 2 ins exp 5 v hexpand
    (exec_RTYPE m1 s (hagree.next _) 6 5 5 .ADD)
  have hstep := stepScalar_of_rvc m m' s base bytes0.size linkedByte 12 0x929a#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) lh_0c (by decide) (dec_0c m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 12 2 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_0e (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 14) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_SLLI (3#6, .Regidx 5#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 16 ∧
      s'.reg 5 = s.reg 5 <<< 3 ∧
      (∀ r, r ≠ 5#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_SLLI (3#6, .Regidx 5#5))
  let exp := instruction.Make_instruction_S (.SHIFTIOP (3#6, .Regidx 5#5, .Regidx 5#5, .SLLI))
  let v := s.reg 5 <<< 3
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 5 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 5 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 5 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 5 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := rfl
  have hret := retire_expanded_reg m s hagree 2 ins exp 5 v hexpand
    (exec_SHIFTIOP m1 s (hagree.next _) 3#6 5 5 .SLLI)
  have hstep := stepScalar_of_rvc m m' s base bytes0.size linkedByte 14 0x028e#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) lh_0e (by decide) (dec_0e m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 14 2 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_10 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 16) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_I (.ITYPE (25#12, .Regidx 10#5, .Regidx 6#5, .ADDI)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 20 ∧
      s'.reg 6 = s.reg 10 + 25#64 ∧
      (∀ r, r ≠ 6#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_I (.ITYPE (25#12, .Regidx 10#5, .Regidx 6#5, .ADDI))
  let v := s.reg 10 + (25#12 : BitVec 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 6 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 6 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 6 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 6 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 6 v (exec_ITYPE m1 s (hagree.next _) 25#12 10 6 .ADDI)
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 16 0x01950313#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_10 (by decide) (dec_10 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 16 4 hboard.inRange (by decide)]
  · change (writeRegCpu s 6 v).reg 6 = _
    rw [reg_writeRegCpu_self s (by decide) v]; rfl
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_14 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 20) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (1#6, .Regidx 11#5)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 22 ∧
      s'.reg 11 = 1#64 ∧
      (∀ r, r ≠ 11#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_LI (1#6, .Regidx 11#5))
  let exp := instruction.Make_instruction_I (.ITYPE ((1#6 : BitVec 6).signExtend 12, zreg, .Regidx 11#5, .ADDI))
  let v := s.reg 0 + ((1#6 : BitVec 6).signExtend 12).signExtend 64
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := writeGpr m1 11 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 2)
  let s' := { writeRegCpu s 11 v with pc := s.pc + BitVec.ofNat 64 2 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 11 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 11 v).setPC _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    simp [executeSupported, executeScalar, ins, exp, sign_extend, Sail.BitVec.signExtend]
  have hzreg : zreg = .Regidx 0#5 := rfl
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 11 v) := by
    simp only [exp, hzreg]
    exact exec_ITYPE m1 s (hagree.next _) ((1#6 : BitVec 6).signExtend 12) 0 11 .ADDI
  have hret := retire_expanded_reg m s hagree 2 ins exp 11 v hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base bytes0.size linkedByte 20 0x4585#16 ins hagree hboard hload hpc
    (by decide) (by decide) (fun _ => by decide) lh_14 (by decide) (dec_14 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 20 2 hboard.inRange (by decide)]
  · change (writeRegCpu s 11 v).reg 11 = _
    rw [reg_writeRegCpu_self s (by decide) v]
    have h0 : s.reg 0#5 = 0#64 := by simp [CPU.reg]
    simp [v, h0]
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_16 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 22) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = (if (s.reg 6).toNat < (s.reg 10).toNat then base + BitVec.ofNat 64 34 else base + BitVec.ofNat 64 26) ∧
      (∀ r, s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_B (.BTYPE (12#13, .Regidx 10#5, .Regidx 6#5, .BLTU))
  let target : Addr := s.pc + (12#13 : BitVec 13).signExtend 64
  let nextPc : Addr := if (s.reg 6).toNat < (s.reg 10).toNat then target else s.pc + BitVec.ofNat 64 4
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := setNextPC m1 nextPc
  let m' := setPC m2 nextPc
  let s' := { s with pc := nextPc }
  have htarget_eq : target = base + BitVec.ofNat 64 34 := by
    simp only [target, hpc]
    have : (12#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 12 := by decide
    rw [this]; exact pc_add_eq base bytes0.size 22 12 hboard.inRange (by decide)
  have haligned : Sail.BitVec.access target 0 = 0#1 := by
    rw [htarget_eq]; exact pc_access_even base bytes0.size 34 hboard.baseAligned hboard.inRange (by decide) (by decide)
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.setNextPC m1 _).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := by
    have h1 := (hagree.next (s.pc + BitVec.ofNat 64 4)).next nextPc
    exact h1.setPC nextPc
  have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 := by
    have hb1 : BareMachine m1 := bare_of_sys hboard.bare (SystemRegistersAgree.setNextPC m _)
    have he := exec_BLTU m1 s (hagree.next _) hb1 12#13 10#5 6#5 haligned
    have htgt : target = s.pc + (12#13 : BitVec 13).signExtend 64 := rfl
    have hse : (12#13 : BitVec 13).signExtend 64 = 12#64 := rfl
    dsimp only [m2, nextPc]
    by_cases hlt : (s.reg 6#5).toNat < (s.reg 10#5).toNat
    · have hlt' : (s.reg 6).toNat < (s.reg 10).toNat := hlt
      simp only [hlt, hlt', ↓reduceIte] at he ⊢
      simpa [htgt, hse] using he
    · have hlt' : ¬ (s.reg 6).toNat < (s.reg 10).toNat := hlt
      simp only [hlt, hlt', ↓reduceIte] at he ⊢
      have hset : setNextPC m1 (s.pc + BitVec.ofNat 64 4) = m1 := by
        simp only [setNextPC, m1]
        congr 1
        apply Std.ExtDHashMap.ext_get?
        intro k
        rw [Std.ExtDHashMap.get?_insert]
        by_cases hk : k = .nextPC
        · subst hk; simp
        · have hne : (.nextPC == k) = false := decide_eq_false (Ne.symm hk)
          simp [hne]
      rw [hset]; exact he
  have hnpc : m2.regs.get? .nextPC = some nextPc := lookup_setNextPC m1 nextPc
  have hret : (retireScalar 4 ins).run m = .ok true m' := by
    dsimp only [m']
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
      show (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) m2 from hexec,
      run_pure, run_tick_pc _ _ hnpc]
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 22 0x00a36663#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_16 (by decide) (dec_16 m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, fun _ => rfl⟩
  change nextPc = _
  dsimp only [nextPc]
  rw [htarget_eq, hpc, pc_add_eq base bytes0.size 22 4 hboard.inRange (by decide)]

private theorem step_1a (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 26) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 30 ∧
      s'.reg 10 = s.reg 6 + s.reg 5 ∧
      (∀ r, r ≠ 10#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_R (.RTYPE (.Regidx 5#5, .Regidx 6#5, .Regidx 10#5, .ADD))
  let v := s.reg 6 + s.reg 5
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 10 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 10 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 10 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 10 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 10 v (exec_RTYPE m1 s (hagree.next _) 5 6 10 .ADD)
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 26 0x00530533#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_1a (by decide) (dec_1a m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 26 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) v
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_1e (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 30) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU)))) m' ∧
      RegistersAgree m' s' ∧ Board base m' ∧ Loaded base m' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = base + BitVec.ofNat 64 34 ∧
      s'.reg 11 = (if (s.reg 10).toNat < (s.reg 6).toNat then 1#64 else 0#64) ∧
      (∀ r, r ≠ 11#5 → s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 10#5, .Regidx 11#5, .SLTU))
  let v : Addr := if (s.reg 10).toNat < (s.reg 6).toNat then 1 else 0
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 4)
  let m2 := writeGpr m1 11 v
  let m' := setPC m2 (s.pc + BitVec.ofNat 64 4)
  let s' := { writeRegCpu s 11 v with pc := s.pc + BitVec.ofNat 64 4 }
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 11 v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 11 v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins 11 v (exec_RTYPE m1 s (hagree.next _) 6 10 11 .SLTU)
  have hstep := stepScalar_of_base m m' s base bytes0.size linkedByte 30 0x006535b3#32 ins hagree hboard hload hpc
    (by decide) (by decide) lw_1e (by decide) (dec_1e m hboard.bare) hret
  refine ⟨m', s', hstep, hag', board_of_sys hboard hsys rfl, hload, rfl, rfl, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base bytes0.size 30 4 hboard.inRange (by decide)]
  · change (writeRegCpu s 11 v).reg 11 = _; rw [reg_writeRegCpu_self s (by decide) v]; rfl
  · intro r hr; exact reg_writeRegCpu_other s hr v

private theorem step_22 (m : SailMachine) (s : CPU) (base : Addr)
    (hagree : RegistersAgree m s) (hboard : Board base m) (hload : Loaded base m)
    (hpc : s.pc = base + BitVec.ofNat 64 34) (hra : (s.reg 1).toNat % 2 = 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_JR (.Regidx 1#5)))) m' ∧
      RegistersAgree m' s' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = s.reg 1 ∧
      (∀ r, s'.reg r = s.reg r) := by
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → 34 + 4 ≤ bytes0.size := by
    intro hal
    rw [hpc, is_aligned_offset_eq base bytes0.size 34 hboard.baseAligned hboard.inRange (by decide)] at hal
    cases hal
  exact step_ret_ra m s base bytes0.size linkedByte 34 hagree hboard hload hpc
    (by decide) (by decide) hnot4 lh_22 hra

/-! ### Bit-Vector Arithmetic Helpers -/

private theorem ceil_riscv_eq (a : BitVec 64) :
    ((a >>> 16) + if 0 < (a <<< 48).toNat then 1#64 else 0#64).toNat =
      (a.toNat + 65535) / 65536 := by
  have hdiv : (a >>> 16).toNat = a.toNat / 65536 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hshl : (a <<< 48).toNat = (a.toNat % 65536) * 2 ^ 48 := by
    rw [BitVec.toNat_shiftLeft]
    have hmul : (a.toNat * 2 ^ 48) % 2 ^ 64 = (a.toNat % 65536) * 2 ^ 48 := by
      have hd := Nat.div_add_mod a.toNat 65536
      calc (a.toNat * 2 ^ 48) % 2 ^ 64
          = ((65536 * (a.toNat / 65536) + a.toNat % 65536) * 2 ^ 48) % 2 ^ 64 := by rw [hd]
        _ = (2 ^ 64 * (a.toNat / 65536) + (a.toNat % 65536) * 2 ^ 48) % 2 ^ 64 := by
          congr 1; omega
        _ = ((a.toNat % 65536) * 2 ^ 48) % 2 ^ 64 := by rw [Nat.mul_add_mod]
        _ = (a.toNat % 65536) * 2 ^ 48 := Nat.mod_eq_of_lt (by have := Nat.mod_lt a.toNat (by decide : 0 < 65536); omega)
    simpa [Nat.shiftLeft_eq] using hmul
  have hceil := ceil65536_eq a.toNat
  by_cases hz : a.toNat % 65536 = 0
  · have hlt : ¬ (0 < (a <<< 48).toNat) := by rw [hshl, hz]; omega
    simp only [hlt, ↓reduceIte, BitVec.add_zero, hdiv, hceil, hz, Nat.add_zero]
  · have hpos : 0 < (a <<< 48).toNat := by rw [hshl]; omega
    simp only [hpos, ↓reduceIte]
    have ha : a.toNat / 65536 < 2 ^ 48 := by have := a.isLt; omega
    have hsum : (a >>> 16).toNat + (1#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [hdiv]; change a.toNat / 65536 + 1 < 2 ^ 64; omega
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum, hdiv, hceil]
    simp [hz]

private theorem shl3_ceil_eq (v : BitVec 64) (hv : v.toNat = (n + 65535) / 65536) (hn : n < 2 ^ 64) :
    (v <<< 3).toNat = 8 * ((n + 65535) / 65536) := by
  have hle : v.toNat ≤ 2 ^ 48 := by omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hv]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### Machine Contract & Equivalence Proof -/

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = RegistersAgree e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.sail ∧
  e.imageRead = True ∧
  e.execRun = FnRun

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a :=
    fixEnv e ∧ Admissible [a.toNat] (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := Contract.stack
  exec := Contract.Exec
  returned e f :=
    Contract.Returned e f ∧
    f.cpu.reg 11 = (if 2 ^ 64 ≤ boundNat (e.cpu.reg 10).toNat then 1#64 else 0#64)
  samePublic := Contract.SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 11

private theorem lp64dPreserved_ne : ∀ r ∈ lp64dPreservedRegs,
    BitVec.ofNat 5 r ≠ 5#5 ∧ BitVec.ofNat 5 r ≠ 6#5 ∧
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 := by
  decide

private theorem eval_chunk_bound (e : Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible [a.toNat] (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      Contract.project e f.cpu evs =
        { status := (f.cpu.reg 10).toNat
          after := f.cpu.mem
          reads := []
          writes := []
          calls := []
          effects := []
          stack := 0
          steps := evs.length } ∧
      evs.length = (if 2 ^ 64 ≤ a.toNat + 25 then 9 else 11) ∧
      (∀ p, f.cpu.mem p = m p) ∧
      (boundNat a.toNat < 2 ^ 64 → (f.cpu.reg 10).toNat = boundNat a.toNat) ∧
      (2 ^ 64 ≤ boundNat a.toNat → (f.cpu.reg 10).toNat < 2 ^ 64) ∧
      Contract.Returned e f ∧
      f.cpu.reg 11 = (if 2 ^ 64 ≤ boundNat (e.cpu.reg 10).toNat then 1#64 else 0#64) := by
  rcases hfix with ⟨_, hentry, hview, hboardP, hplacedP, _, hexec⟩
  have hagree0 : RegistersAgree e.sail e.cpu := by rw [← hview]; exact hadm.view
  have hboard0 : Board e.base e.sail := by rw [← hboardP]; exact hadm.board
  have hload0 : Loaded e.base e.sail := by rw [← hplacedP]; exact hadm.placed
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have ha0 : e.cpu.reg 10 = a.toBitVec := by
    have hr := hadm.argRegs 0 (by simp)
    simpa using hr
  have hra_even : (e.cpu.reg 1).toNat % 2 = 0 := hadm.raEven
  obtain ⟨m1, s1, hst0, hag1, hbd1, hld1, hmm1, hcm1, hpc1, hs1_t0, hs1_keep⟩ :=
    step_00 e.sail e.cpu e.base hagree0 hboard0 hload0 hpc0
  obtain ⟨m2, s2, hst4, hag2, hbd2, hld2, hmm2, hcm2, hpc2, hs2_t1, hs2_keep⟩ :=
    step_04 m1 s1 e.base hag1 hbd1 hld1 hpc1
  obtain ⟨m3, s3, hst8, hag3, hbd3, hld3, hmm3, hcm3, hpc3, hs3_t1, hs3_keep⟩ :=
    step_08 m2 s2 e.base hag2 hbd2 hld2 hpc2
  obtain ⟨m4, s4, hstC, hag4, hbd4, hld4, hmm4, hcm4, hpc4, hs4_t0, hs4_keep⟩ :=
    step_0c m3 s3 e.base hag3 hbd3 hld3 hpc3
  obtain ⟨m5, s5, hstE, hag5, hbd5, hld5, hmm5, hcm5, hpc5, hs5_t0, hs5_keep⟩ :=
    step_0e m4 s4 e.base hag4 hbd4 hld4 hpc4
  obtain ⟨m6, s6, hst10, hag6, hbd6, hld6, hmm6, hcm6, hpc6, hs6_t1, hs6_keep⟩ :=
    step_10 m5 s5 e.base hag5 hbd5 hld5 hpc5
  obtain ⟨m7, s7, hst14, hag7, hbd7, hld7, hmm7, hcm7, hpc7, hs7_a1, hs7_keep⟩ :=
    step_14 m6 s6 e.base hag6 hbd6 hld6 hpc6
  obtain ⟨m8, s8, hst16, hag8, hbd8, hld8, hmm8, hcm8, hpc8, hs8_keep⟩ :=
    step_16 m7 s7 e.base hag7 hbd7 hld7 hpc7
  have hs7_a0 : s7.reg 10 = a.toBitVec := by
    rw [hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_keep _ (by decide),
        hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide),
        hs1_keep _ (by decide), ha0]
  have hs7_t1 : s7.reg 6 = a.toBitVec + 25#64 := by
    rw [hs7_keep _ (by decide), hs6_t1, hs5_keep _ (by decide), hs4_keep _ (by decide),
        hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide), ha0]
  have hs7_t0 : s7.reg 5 = ((a.toBitVec >>> 16) + if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64) <<< 3 := by
    have h2t1 : s2.reg 6 = a.toBitVec <<< 48 := by
      rw [hs2_t1, hs1_keep _ (by decide), ha0]
    have h3t1 : s3.reg 6 = if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64 := by
      rw [hs3_t1, h2t1]
    have h4t0 : s4.reg 5 = (a.toBitVec >>> 16) + if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64 := by
      rw [hs4_t0, hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_t0, ha0, h3t1]
    rw [hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_t0, h4t0]
  have hceil : ((a.toBitVec >>> 16) + if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64).toNat =
      (a.toNat + 65535) / 65536 := by
    simpa using ceil_riscv_eq a.toBitVec
  have hshl3 : (s7.reg 5).toNat = 8 * ((a.toNat + 65535) / 65536) := by
    rw [hs7_t0]; exact shl3_ceil_eq _ hceil a.toBitVec.isLt
  have hpres7 : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hne5 : BitVec.ofNat 5 r ≠ 5#5 := by
      intro hc
      have : r = 5 := by
        have := congrArg BitVec.toNat hc
        simp only [BitVec.toNat_ofNat] at this
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          omega
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        omega
    have hne6 : BitVec.ofNat 5 r ≠ 6#5 := by
      intro hc; have := congrArg BitVec.toNat hc
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [BitVec.toNat_ofNat]
    have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
      intro hc; have := congrArg BitVec.toNat hc
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [BitVec.toNat_ofNat]
    have hne11 : BitVec.ofNat 5 r ≠ 11#5 := by
      intro hc; have := congrArg BitVec.toNat hc
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [BitVec.toNat_ofNat]
    rw [hs7_keep _ hne11, hs6_keep _ hne6, hs5_keep _ hne5, hs4_keep _ hne5,
        hs3_keep _ hne6, hs2_keep _ hne6, hs1_keep _ hne5]
  have hs7_ra : s7.reg 1 = e.cpu.reg 1 := by
    rw [hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_keep _ (by decide),
        hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hsp_eq : ∀ s_i : CPU, (∀ r, r ∈ lp64dPreservedRegs → s_i.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) →
      s_i.reg 2 = e.cpu.reg 2 :=
    fun _ h => h 2 (by decide)
  have hs1_sp : s1.reg 2 = e.cpu.reg 2 := by rw [hs1_keep _ (by decide)]
  have hs2_sp : s2.reg 2 = e.cpu.reg 2 := by rw [hs2_keep _ (by decide), hs1_sp]
  have hs3_sp : s3.reg 2 = e.cpu.reg 2 := by rw [hs3_keep _ (by decide), hs2_sp]
  have hs4_sp : s4.reg 2 = e.cpu.reg 2 := by rw [hs4_keep _ (by decide), hs3_sp]
  have hs5_sp : s5.reg 2 = e.cpu.reg 2 := by rw [hs5_keep _ (by decide), hs4_sp]
  have hs6_sp : s6.reg 2 = e.cpu.reg 2 := by rw [hs6_keep _ (by decide), hs5_sp]
  have hs7_sp : s7.reg 2 = e.cpu.reg 2 := by rw [hs7_keep _ (by decide), hs6_sp]
  have hsp0 : (e.cpu.reg 2 - e.cpu.reg 2).toNat = 0 := by simp
  have hmem7 : s7.mem = e.cpu.mem := by
    rw [hcm7, hcm6, hcm5, hcm4, hcm3, hcm2, hcm1]
  have hlt_iff : (s7.reg 6).toNat < (s7.reg 10).toNat ↔ 2 ^ 64 ≤ a.toNat + 25 := by
    rw [hs7_t1, hs7_a0, BitVec.toNat_add]
    have ha_nat : a.toBitVec.toNat = a.toNat := by simp
    have h25 : (25#64 : BitVec 64).toNat = 25 := rfl
    rw [ha_nat, h25]
    by_cases h : 2 ^ 64 ≤ a.toNat + 25
    · have : (a.toNat + 25) % 2 ^ 64 = a.toNat + 25 - 2 ^ 64 := by omega
      rw [this]; constructor <;> intro <;> omega
    · have : (a.toNat + 25) % 2 ^ 64 = a.toNat + 25 := Nat.mod_eq_of_lt (by omega)
      rw [this]; constructor <;> intro <;> omega
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 25
  · have hbr : (s7.reg 6).toNat < (s7.reg 10).toNat := hlt_iff.mpr hov1
    change (s7.reg 6#5).toNat < (s7.reg 10#5).toNat at hbr
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 34 := by simpa [hbr] using hpc8
    have hra8 : (s8.reg 1).toNat % 2 = 0 := by rw [hs8_keep, hs7_ra]; exact hra_even
    obtain ⟨m9, s9, hst22, hag9, hmm9, hcm9, hpc9, hs9_keep⟩ :=
      step_22 m8 s8 e.base hag8 hbd8 hld8 hpc8 hra8
    have hrun : FnRun e.sail e.cpu m9 s9
        ([e.cpu, s1, s2, s3, s4, s5, s6, s7, s8].map fun st =>
          { pc := st.pc, sp := st.reg 2, accesses := [], target := none }) := by
      refine .step (Or.inr rfl) hst0 hag1 (fun _ => hcm1) (.step (Or.inr rfl) hst4 hag2 (fun _ => hcm2)
        (.step (Or.inr rfl) hst8 hag3 (fun _ => hcm3) (.step (Or.inr rfl) hstC hag4 (fun _ => hcm4)
        (.step (Or.inr rfl) hstE hag5 (fun _ => hcm5) (.step (Or.inr rfl) hst10 hag6 (fun _ => hcm6)
        (.step (Or.inr rfl) hst14 hag7 (fun _ => hcm7) (.step (Or.inr rfl) hst16 hag8 (fun _ => hcm8)
        (.ret rfl hst22 hag9 (fun _ => hcm9)))))))))
    have hbn : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    have hproj : Contract.project e s9 ([e.cpu, s1, s2, s3, s4, s5, s6, s7, s8].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none }) =
        { status := (s9.reg 10).toNat, after := s9.mem, reads := [], writes := [],
          calls := [], effects := [], stack := 0, steps := 9 } := by
      refine (project_no_data e s9 _ ?_).trans (by rfl)
      intro st hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_sp | exact hs2_sp | exact hs3_sp | exact hs4_sp |
          exact hs5_sp | exact hs6_sp | exact hs7_sp | rw [hs8_keep, hs7_sp]
    refine ⟨⟨m9, s9⟩, _, ?_, hproj, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; exact hrun
    · simp [hov1]
    · intro p; rw [hcm9, hcm8, hmem7, hmem0 p]
    · intro hlt; omega
    · intro _; rw [hs9_keep, hs8_keep, hs7_a0]; exact a.toBitVec.isLt
    · refine ⟨?_, ?_⟩
      · rw [hpc9, hs8_keep, hs7_ra]
      · intro r hr; rw [hs9_keep, hs8_keep]; exact hpres7 r hr
    · rw [hs9_keep, hs8_keep, hs7_a1, ha0]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      rw [ha_nat]; simp [hbn]
  · have hbr : ¬ ((s7.reg 6).toNat < (s7.reg 10).toNat) := fun h => hov1 (hlt_iff.mp h)
    change ¬ ((s7.reg 6#5).toNat < (s7.reg 10#5).toNat) at hbr
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 26 := by simpa [hbr] using hpc8
    obtain ⟨m9, s9, hst1A, hag9, hbd9, hld9, hmm9, hcm9, hpc9, hs9_a0, hs9_keep⟩ :=
      step_1a m8 s8 e.base hag8 hbd8 hld8 hpc8
    obtain ⟨m10, s10, hst1E, hag10, hbd10, hld10, hmm10, hcm10, hpc10, hs10_a1, hs10_keep⟩ :=
      step_1e m9 s9 e.base hag9 hbd9 hld9 hpc9
    have hra10 : (s10.reg 1).toNat % 2 = 0 := by
      rw [hs10_keep _ (by decide), hs9_keep _ (by decide), hs8_keep, hs7_ra]; exact hra_even
    obtain ⟨m11, s11, hst22, hag11, hmm11, hcm11, hpc11, hs11_keep⟩ :=
      step_22 m10 s10 e.base hag10 hbd10 hld10 hpc10 hra10
    have hs8_sp : s8.reg 2 = e.cpu.reg 2 := by rw [hs8_keep, hs7_sp]
    have hs9_sp : s9.reg 2 = e.cpu.reg 2 := by rw [hs9_keep _ (by decide), hs8_sp]
    have hs10_sp : s10.reg 2 = e.cpu.reg 2 := by rw [hs10_keep _ (by decide), hs9_sp]
    have hrun : FnRun e.sail e.cpu m11 s11
        ([e.cpu, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map fun st =>
          { pc := st.pc, sp := st.reg 2, accesses := [], target := none }) := by
      refine .step (Or.inr rfl) hst0 hag1 (fun _ => hcm1) (.step (Or.inr rfl) hst4 hag2 (fun _ => hcm2)
        (.step (Or.inr rfl) hst8 hag3 (fun _ => hcm3) (.step (Or.inr rfl) hstC hag4 (fun _ => hcm4)
        (.step (Or.inr rfl) hstE hag5 (fun _ => hcm5) (.step (Or.inr rfl) hst10 hag6 (fun _ => hcm6)
        (.step (Or.inr rfl) hst14 hag7 (fun _ => hcm7) (.step (Or.inr rfl) hst16 hag8 (fun _ => hcm8)
        (.step (Or.inr rfl) hst1A hag9 (fun _ => hcm9) (.step (Or.inr rfl) hst1E hag10 (fun _ => hcm10)
        (.ret rfl hst22 hag11 (fun _ => hcm11)))))))))))
    have hs9_a0_val : s9.reg 10 = (a.toBitVec + 25#64) + s7.reg 5 := by
      rw [hs9_a0, hs8_keep, hs8_keep, hs7_t1, hs7_keep _ (by decide)]
    have hs9_a0_nat : (s9.reg 10).toNat = boundNat a.toNat % 2 ^ 64 := by
      rw [hs9_a0_val, BitVec.toNat_add, BitVec.toNat_add]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      have h25 : (25#64 : BitVec 64).toNat = 25 := rfl
      rw [ha_nat, h25, Nat.mod_eq_of_lt (by omega : a.toNat + 25 < 2 ^ 64), hshl3]
      unfold boundNat; omega
    have hs9_t1_nat : (s9.reg 6).toNat = a.toNat + 25 := by
      rw [hs9_keep _ (by decide), hs8_keep, hs7_t1, BitVec.toNat_add]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      have h25 : (25#64 : BitVec 64).toNat = 25 := rfl
      rw [ha_nat, h25]; exact Nat.mod_eq_of_lt (by omega)
    have hceil_lt : 8 * ((a.toNat + 65535) / 65536) < 2 ^ 64 := by
      have := a.toBitVec.isLt; omega
    have hbn_lt2 : boundNat a.toNat < 2 * 2 ^ 64 := by
      unfold boundNat; omega
    have hs10_a1_val : s10.reg 11 = if 2 ^ 64 ≤ boundNat a.toNat then 1#64 else 0#64 := by
      rw [hs10_a1, hs9_a0_nat, hs9_t1_nat]
      by_cases hbn : 2 ^ 64 ≤ boundNat a.toNat
      · have hmod : boundNat a.toNat % 2 ^ 64 = boundNat a.toNat - 2 ^ 64 := by omega
        have hlt : boundNat a.toNat - 2 ^ 64 < a.toNat + 25 := by unfold boundNat at *; omega
        simp [hmod, hlt, hbn]
      · have hmod : boundNat a.toNat % 2 ^ 64 = boundNat a.toNat := Nat.mod_eq_of_lt (by omega)
        have hge : ¬ (boundNat a.toNat < a.toNat + 25) := by unfold boundNat; omega
        simp [hmod, hge, hbn]
    have hproj : Contract.project e s11 ([e.cpu, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none }) =
        { status := (s11.reg 10).toNat, after := s11.mem, reads := [], writes := [],
          calls := [], effects := [], stack := 0, steps := 11 } := by
      refine (project_no_data e s11 _ ?_).trans (by rfl)
      intro st hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1_sp | exact hs2_sp | exact hs3_sp | exact hs4_sp |
          exact hs5_sp | exact hs6_sp | exact hs7_sp | exact hs8_sp | exact hs9_sp | exact hs10_sp
    refine ⟨⟨m11, s11⟩, _, ?_, hproj, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; exact hrun
    · simp [hov1]
    · intro p; rw [hcm11, hcm10, hcm9, hcm8, hcm7, hcm6, hcm5, hcm4, hcm3, hcm2, hcm1, hmem0 p]
    · intro hlt
      rw [hs11_keep, hs10_keep _ (by decide), hs9_a0_nat]
      exact Nat.mod_eq_of_lt hlt
    · intro _
      rw [hs11_keep, hs10_keep _ (by decide)]
      exact s9.reg 10 |>.isLt
    · refine ⟨?_, ?_⟩
      · rw [hpc11, hs10_keep _ (by decide), hs9_keep _ (by decide), hs8_keep, hs7_ra]
      · intro r hr
        obtain ⟨_, _, hne10, hne11⟩ := lp64dPreserved_ne r hr
        rw [hs11_keep, hs10_keep _ hne11, hs9_keep _ hne10, hs8_keep]
        exact hpres7 r hr
    · rw [hs11_keep, hs10_a1_val, ha0]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      rw [ha_nat]

private theorem eval_chunk_bound_det (e : Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible [a.toNat] (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    {f : Final} {evs : List Event} (hrun : e.execRun e.sail e.cpu f.sail f.cpu evs) :
    Contract.project e f.cpu evs =
      { status := (f.cpu.reg 10).toNat
        after := f.cpu.mem
        reads := []
        writes := []
        calls := []
        effects := []
        stack := 0
        steps := evs.length } ∧
    evs.length = (if 2 ^ 64 ≤ a.toNat + 25 then 9 else 11) ∧
    (∀ p, f.cpu.mem p = m p) ∧
    (boundNat a.toNat < 2 ^ 64 → (f.cpu.reg 10).toNat = boundNat a.toNat) ∧
    (2 ^ 64 ≤ boundNat a.toNat → (f.cpu.reg 10).toNat < 2 ^ 64) ∧
    Contract.Returned e f ∧
    f.cpu.reg 11 = (if 2 ^ 64 ≤ boundNat (e.cpu.reg 10).toNat then 1#64 else 0#64) := by
  have hexec := hfix.2.2.2.2.2.2
  rw [hexec] at hrun
  have hagree0 : RegistersAgree e.sail e.cpu := by rw [← hfix.2.2.1]; exact hadm.view
  have hboard0 : Board e.base e.sail := by rw [← hfix.2.2.2.1]; exact hadm.board
  have hload0 : Loaded e.base e.sail := by rw [← hfix.2.2.2.2.1]; exact hadm.placed
  have hmem0 := hadm.memory
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by simpa [hfix.2.1] using hadm.pc
  have ha0 : e.cpu.reg 10 = a.toBitVec := by
    have hr := hadm.argRegs 0 (by simp)
    simpa using hr
  have hra_even : (e.cpu.reg 1).toNat % 2 = 0 := hadm.raEven
  obtain ⟨m1, s1, hst0, hag1, hbd1, hld1, hmm1, _, hpc1, hs1_t0, hs1_keep⟩ :=
    step_00 e.sail e.cpu e.base hagree0 hboard0 hload0 hpc0
  obtain ⟨s1', evs1, hevs1, hag1', hcm1', htail1⟩ := sailRun_step_inv (Or.inr rfl) hst0 hrun
  have hs1'_eq := registersAgree_unique hag1' hag1
  obtain ⟨m2, s2, hst4, hag2, hbd2, hld2, hmm2, _, hpc2, hs2_t1, hs2_keep⟩ :=
    step_04 m1 s1 e.base hag1 hbd1 hld1 hpc1
  obtain ⟨s2', evs2, hevs2, hag2', hcm2', htail2⟩ := sailRun_step_inv (Or.inr rfl) hst4 htail1
  have hs2'_eq := registersAgree_unique hag2' hag2
  obtain ⟨m3, s3, hst8, hag3, hbd3, hld3, hmm3, _, hpc3, hs3_t1, hs3_keep⟩ :=
    step_08 m2 s2 e.base hag2 hbd2 hld2 hpc2
  obtain ⟨s3', evs3, hevs3, hag3', hcm3', htail3⟩ := sailRun_step_inv (Or.inr rfl) hst8 htail2
  have hs3'_eq := registersAgree_unique hag3' hag3
  obtain ⟨m4, s4, hstC, hag4, hbd4, hld4, hmm4, _, hpc4, hs4_t0, hs4_keep⟩ :=
    step_0c m3 s3 e.base hag3 hbd3 hld3 hpc3
  obtain ⟨s4', evs4, hevs4, hag4', hcm4', htail4⟩ := sailRun_step_inv (Or.inr rfl) hstC htail3
  have hs4'_eq := registersAgree_unique hag4' hag4
  obtain ⟨m5, s5, hstE, hag5, hbd5, hld5, hmm5, _, hpc5, hs5_t0, hs5_keep⟩ :=
    step_0e m4 s4 e.base hag4 hbd4 hld4 hpc4
  obtain ⟨s5', evs5, hevs5, hag5', hcm5', htail5⟩ := sailRun_step_inv (Or.inr rfl) hstE htail4
  have hs5'_eq := registersAgree_unique hag5' hag5
  obtain ⟨m6, s6, hst10, hag6, hbd6, hld6, hmm6, _, hpc6, hs6_t1, hs6_keep⟩ :=
    step_10 m5 s5 e.base hag5 hbd5 hld5 hpc5
  obtain ⟨s6', evs6, hevs6, hag6', hcm6', htail6⟩ := sailRun_step_inv (Or.inr rfl) hst10 htail5
  have hs6'_eq := registersAgree_unique hag6' hag6
  obtain ⟨m7, s7, hst14, hag7, hbd7, hld7, hmm7, _, hpc7, hs7_a1, hs7_keep⟩ :=
    step_14 m6 s6 e.base hag6 hbd6 hld6 hpc6
  obtain ⟨s7', evs7, hevs7, hag7', hcm7', htail7⟩ := sailRun_step_inv (Or.inr rfl) hst14 htail6
  have hs7'_eq := registersAgree_unique hag7' hag7
  obtain ⟨m8, s8, hst16, hag8, hbd8, hld8, hmm8, _, hpc8, hs8_keep⟩ :=
    step_16 m7 s7 e.base hag7 hbd7 hld7 hpc7
  obtain ⟨s8', evs8, hevs8, hag8', hcm8', htail8⟩ := sailRun_step_inv (Or.inr rfl) hst16 htail7
  have hs8'_eq := registersAgree_unique hag8' hag8
  have hmem1' := hcm1' hmm1
  have hmem2' := (hcm2' hmm2).trans hmem1'
  have hmem3' := (hcm3' hmm3).trans hmem2'
  have hmem4' := (hcm4' hmm4).trans hmem3'
  have hmem5' := (hcm5' hmm5).trans hmem4'
  have hmem6' := (hcm6' hmm6).trans hmem5'
  have hmem7' := (hcm7' hmm7).trans hmem6'
  have hmem8' := (hcm8' hmm8).trans hmem7'
  have hs1'_sp : s1'.reg 2 = e.cpu.reg 2 := by rw [hs1'_eq.2 2, hs1_keep _ (by decide)]
  have hs2'_sp : s2'.reg 2 = e.cpu.reg 2 := by rw [hs2'_eq.2 2, hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs3'_sp : s3'.reg 2 = e.cpu.reg 2 := by rw [hs3'_eq.2 2, hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs4'_sp : s4'.reg 2 = e.cpu.reg 2 := by rw [hs4'_eq.2 2, hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs5'_sp : s5'.reg 2 = e.cpu.reg 2 := by rw [hs5'_eq.2 2, hs5_keep _ (by decide), hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs6'_sp : s6'.reg 2 = e.cpu.reg 2 := by rw [hs6'_eq.2 2, hs6_keep _ (by decide), hs5_keep _ (by decide), hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs7'_sp : s7'.reg 2 = e.cpu.reg 2 := by rw [hs7'_eq.2 2, hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_keep _ (by decide), hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs8'_sp : s8'.reg 2 = e.cpu.reg 2 := by rw [hs8'_eq.2 2, hs8_keep, hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_keep _ (by decide), hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  have hs7_a0 : s7.reg 10 = a.toBitVec := by
    rw [hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_keep _ (by decide),
        hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide),
        hs1_keep _ (by decide), ha0]
  have hs7_t1 : s7.reg 6 = a.toBitVec + 25#64 := by
    rw [hs7_keep _ (by decide), hs6_t1, hs5_keep _ (by decide), hs4_keep _ (by decide),
        hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide), ha0]
  have hs7_t0 : s7.reg 5 = ((a.toBitVec >>> 16) + if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64) <<< 3 := by
    have h2t1 : s2.reg 6 = a.toBitVec <<< 48 := by rw [hs2_t1, hs1_keep _ (by decide), ha0]
    have h3t1 : s3.reg 6 = if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64 := by rw [hs3_t1, h2t1]
    have h4t0 : s4.reg 5 = (a.toBitVec >>> 16) + if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64 := by
      rw [hs4_t0, hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_t0, ha0, h3t1]
    rw [hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_t0, h4t0]
  have hceil : ((a.toBitVec >>> 16) + if 0 < (a.toBitVec <<< 48).toNat then 1#64 else 0#64).toNat =
      (a.toNat + 65535) / 65536 := by
    simpa using ceil_riscv_eq a.toBitVec
  have hshl3 : (s7.reg 5).toNat = 8 * ((a.toNat + 65535) / 65536) := by
    rw [hs7_t0]; exact shl3_ceil_eq _ hceil a.toBitVec.isLt
  have hlt_iff : (s7.reg 6).toNat < (s7.reg 10).toNat ↔ 2 ^ 64 ≤ a.toNat + 25 := by
    rw [hs7_t1, hs7_a0, BitVec.toNat_add]
    have ha_nat : a.toBitVec.toNat = a.toNat := by simp
    have h25 : (25#64 : BitVec 64).toNat = 25 := rfl
    rw [ha_nat, h25]
    by_cases hov : 2 ^ 64 ≤ a.toNat + 25
    · have hmod : (a.toNat + 25) % 2 ^ 64 = a.toNat + 25 - 2 ^ 64 := by
        have := a.toBitVec.isLt; omega
      rw [hmod]; constructor <;> intro _ <;> omega
    · have hmod : (a.toNat + 25) % 2 ^ 64 = a.toNat + 25 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; constructor <;> intro h <;> omega
  have hpres7 : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hne5, hne6, _, hne11⟩ := lp64dPreserved_ne r hr
    rw [hs7_keep _ hne11, hs6_keep _ hne6, hs5_keep _ hne5, hs4_keep _ hne5,
        hs3_keep _ hne6, hs2_keep _ hne6, hs1_keep _ hne5]
  have hs7_ra : s7.reg 1 = e.cpu.reg 1 := by
    rw [hs7_keep _ (by decide), hs6_keep _ (by decide), hs5_keep _ (by decide),
        hs4_keep _ (by decide), hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
  by_cases hov1 : 2 ^ 64 ≤ a.toNat + 25
  · have hbr : (s7.reg 6).toNat < (s7.reg 10).toNat := hlt_iff.mpr hov1
    change (s7.reg 6#5).toNat < (s7.reg 10#5).toNat at hbr
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 34 := by simpa [hbr] using hpc8
    have hra8 : (s8.reg 1).toNat % 2 = 0 := by rw [hs8_keep, hs7_ra]; exact hra_even
    obtain ⟨m9, s9, hst22, hag9, hmm9, _, hpc9, hs9_keep⟩ :=
      step_22 m8 s8 e.base hag8 hbd8 hld8 hpc8 hra8
    obtain ⟨hmf, hevs9, hagf, hcm9'⟩ := sailRun_ret_inv rfl hst22 htail8
    have hsf_eq := registersAgree_unique hagf hag9
    have hmemf : f.cpu.mem = m := by
      funext p; rw [(hcm9' hmm9).trans hmem8', hmem0 p]
    have hevs_eq : evs = [e.cpu, s1', s2', s3', s4', s5', s6', s7', s8'].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none } := by
      rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs7, hevs8, hevs9]; rfl
    have hproj : Contract.project e f.cpu evs =
        { status := (f.cpu.reg 10).toNat, after := f.cpu.mem, reads := [], writes := [],
          calls := [], effects := [], stack := 0, steps := evs.length } := by
      rw [hevs_eq]
      refine (project_no_data e f.cpu _ ?_).trans (by simp)
      intro st hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1'_sp | exact hs2'_sp | exact hs3'_sp | exact hs4'_sp |
          exact hs5'_sp | exact hs6'_sp | exact hs7'_sp | exact hs8'_sp
    have hbn : 2 ^ 64 ≤ boundNat a.toNat := by unfold boundNat; omega
    refine ⟨hproj, ?_, fun p => by rw [hmemf], ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hevs_eq]; simp [hov1]
    · intro hlt; omega
    · intro _; rw [hsf_eq.2 10, hs9_keep, hs8_keep, hs7_a0]; exact a.toBitVec.isLt
    · rw [hsf_eq.1, hpc9, hs8_keep, hs7_ra]
    · intro r hr; rw [hsf_eq.2 _, hs9_keep, hs8_keep]; exact hpres7 r hr
    · rw [hsf_eq.2 11, hs9_keep, hs8_keep, hs7_a1, ha0]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      rw [ha_nat]; simp [hbn]
  · have hbr : ¬ ((s7.reg 6).toNat < (s7.reg 10).toNat) := fun h => hov1 (hlt_iff.mp h)
    change ¬ ((s7.reg 6#5).toNat < (s7.reg 10#5).toNat) at hbr
    have hpc8 : s8.pc = e.base + BitVec.ofNat 64 26 := by simpa [hbr] using hpc8
    obtain ⟨m9, s9, hst1A, hag9, hbd9, hld9, hmm9, _, hpc9, hs9_a0, hs9_keep⟩ :=
      step_1a m8 s8 e.base hag8 hbd8 hld8 hpc8
    obtain ⟨s9', evs9, hevs9, hag9', hcm9', htail9⟩ := sailRun_step_inv (Or.inr rfl) hst1A htail8
    have hs9'_eq := registersAgree_unique hag9' hag9
    obtain ⟨m10, s10, hst1E, hag10, hbd10, hld10, hmm10, _, hpc10, hs10_a1, hs10_keep⟩ :=
      step_1e m9 s9 e.base hag9 hbd9 hld9 hpc9
    obtain ⟨s10', evs10, hevs10, hag10', hcm10', htail10⟩ := sailRun_step_inv (Or.inr rfl) hst1E htail9
    have hs10'_eq := registersAgree_unique hag10' hag10
    have hra10 : (s10.reg 1).toNat % 2 = 0 := by
      rw [hs10_keep _ (by decide), hs9_keep _ (by decide), hs8_keep, hs7_ra]; exact hra_even
    obtain ⟨m11, s11, hst22, hag11, hmm11, _, hpc11, hs11_keep⟩ :=
      step_22 m10 s10 e.base hag10 hbd10 hld10 hpc10 hra10
    obtain ⟨hmf, hevs11, hagf, hcm11'⟩ := sailRun_ret_inv rfl hst22 htail10
    have hsf_eq := registersAgree_unique hagf hag11
    have hmem9' := (hcm9' hmm9).trans hmem8'
    have hmem10' := (hcm10' hmm10).trans hmem9'
    have hmemf : f.cpu.mem = m := by
      funext p; rw [(hcm11' hmm11).trans hmem10', hmem0 p]
    have hs9'_sp : s9'.reg 2 = e.cpu.reg 2 := by
      rw [hs9'_eq.2 2, hs9_keep _ (by decide), hs8_keep, hs7_keep _ (by decide),
          hs6_keep _ (by decide), hs5_keep _ (by decide), hs4_keep _ (by decide),
          hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
    have hs10'_sp : s10'.reg 2 = e.cpu.reg 2 := by
      rw [hs10'_eq.2 2, hs10_keep _ (by decide), hs9_keep _ (by decide), hs8_keep, hs7_keep _ (by decide),
          hs6_keep _ (by decide), hs5_keep _ (by decide), hs4_keep _ (by decide),
          hs3_keep _ (by decide), hs2_keep _ (by decide), hs1_keep _ (by decide)]
    have hevs_eq : evs = [e.cpu, s1', s2', s3', s4', s5', s6', s7', s8', s9', s10'].map fun st =>
        { pc := st.pc, sp := st.reg 2, accesses := [], target := none } := by
      rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs7, hevs8, hevs9, hevs10, hevs11]; rfl
    have hproj : Contract.project e f.cpu evs =
        { status := (f.cpu.reg 10).toNat, after := f.cpu.mem, reads := [], writes := [],
          calls := [], effects := [], stack := 0, steps := evs.length } := by
      rw [hevs_eq]
      refine (project_no_data e f.cpu _ ?_).trans (by simp)
      intro st hst; simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact hs1'_sp | exact hs2'_sp | exact hs3'_sp | exact hs4'_sp |
          exact hs5'_sp | exact hs6'_sp | exact hs7'_sp | exact hs8'_sp | exact hs9'_sp | exact hs10'_sp
    have hs9_a0_val : s9.reg 10 = (a.toBitVec + 25#64) + s7.reg 5 := by
      rw [hs9_a0, hs8_keep, hs8_keep, hs7_t1, hs7_keep _ (by decide)]
    have hs9_a0_nat : (s9.reg 10).toNat = boundNat a.toNat % 2 ^ 64 := by
      rw [hs9_a0_val, BitVec.toNat_add, BitVec.toNat_add]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      have h25 : (25#64 : BitVec 64).toNat = 25 := rfl
      rw [ha_nat, h25, Nat.mod_eq_of_lt (by omega : a.toNat + 25 < 2 ^ 64), hshl3]
      unfold boundNat; omega
    have hs9_t1_nat : (s9.reg 6).toNat = a.toNat + 25 := by
      rw [hs9_keep _ (by decide), hs8_keep, hs7_t1, BitVec.toNat_add]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      have h25 : (25#64 : BitVec 64).toNat = 25 := rfl
      rw [ha_nat, h25]; exact Nat.mod_eq_of_lt (by omega)
    have hceil_lt : 8 * ((a.toNat + 65535) / 65536) < 2 ^ 64 := by
      have := a.toBitVec.isLt; omega
    have hbn_lt2 : boundNat a.toNat < 2 * 2 ^ 64 := by
      unfold boundNat; omega
    have hs10_a1_val : s10.reg 11 = if 2 ^ 64 ≤ boundNat a.toNat then 1#64 else 0#64 := by
      rw [hs10_a1, hs9_a0_nat, hs9_t1_nat]
      by_cases hbn : 2 ^ 64 ≤ boundNat a.toNat
      · have hmod : boundNat a.toNat % 2 ^ 64 = boundNat a.toNat - 2 ^ 64 := by omega
        have hlt : boundNat a.toNat - 2 ^ 64 < a.toNat + 25 := by unfold boundNat at *; omega
        simp [hmod, hlt, hbn]
      · have hmod : boundNat a.toNat % 2 ^ 64 = boundNat a.toNat := Nat.mod_eq_of_lt (by omega)
        have hge : ¬ (boundNat a.toNat < a.toNat + 25) := by unfold boundNat; omega
        simp [hmod, hge, hbn]
    refine ⟨hproj, ?_, fun p => by rw [hmemf], ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hevs_eq]; simp [hov1]
    · intro hlt
      rw [hsf_eq.2 10, hs11_keep, hs10_keep _ (by decide), hs9_a0_nat]
      exact Nat.mod_eq_of_lt hlt
    · intro _
      rw [hsf_eq.2 10, hs11_keep, hs10_keep _ (by decide)]
      exact s9.reg 10 |>.isLt
    · rw [hsf_eq.1, hpc11, hs10_keep _ (by decide), hs9_keep _ (by decide), hs8_keep, hs7_ra]
    · intro r hr
      obtain ⟨_, _, hne10, hne11⟩ := lp64dPreserved_ne r hr
      rw [hsf_eq.2 _, hs11_keep, hs10_keep _ hne11, hs9_keep _ hne10, hs8_keep]
      exact hpres7 r hr
    · rw [hsf_eq.2 11, hs11_keep, hs10_a1_val, ha0]
      have ha_nat : a.toBitVec.toNat = a.toNat := by simp
      rw [ha_nat]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a _ ⟨hfix, hadm⟩
  obtain ⟨f, evs, hrun, hproj, hlen, _, _, _, _, _⟩ := eval_chunk_bound e m a hfix hadm
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hrun, rfl⟩⟩, ?_⟩
  intro f' r hex'
  rcases hex' with ⟨evs', hr', rfl⟩
  obtain ⟨hproj'', hlen'', hmem'', hok'', hov'', hret'', ha1''⟩ :=
    eval_chunk_bound_det e m a hfix hadm hr'
  have hsteps : evs'.length ≤ stepBound m a := by
    rw [hlen'']; unfold stepBound; split <;> omega
  rw [hproj'']
  refine ⟨?_, ⟨hret'', ha1''⟩⟩
  refine
    { result := ⟨hmem'', hok'', hov''⟩
      writes := fun p hp => by simp at hp
      reads := fun p hp => by simp at hp
      unchanged := fun p _ _ _ => hmem'' p
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp at hc
      stack := Nat.zero_le _
      steps := hsteps
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 _ _ ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ _ _ hex1 hex2
  rcases hex1 with ⟨evs1, hr1, rfl⟩
  rcases hex2 with ⟨evs2, hr2, rfl⟩
  obtain ⟨hproj1, hlen1, _⟩ := eval_chunk_bound_det e1 m1 a hfix1 hadm1 hr1
  obtain ⟨hproj2, hlen2, _⟩ := eval_chunk_bound_det e2 m2 a hfix2 hadm2 hr2
  rw [hproj1, hproj2]
  exact ⟨rfl, rfl, rfl, rfl, hlen1.trans hlen2.symm⟩

/-! ### Non-Vacuity Concrete Witness -/

private def testCPU : CPU where
  pc := 0x80100000#64
  regs := fun r =>
    if r = 1#5 then 0x80200000#64
    else if r = 2#5 then 0x80010000#64
    else 0#64
  mem := fun _ => 0#8

private def testSail : SailMachine :=
  mkTestSail (mkCodeMem bytes0.size linkedByte) testCPU

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := (0 : UInt64)
  let e : Env :=
    { sail := testSail
      cpu := testCPU
      base := 0x80100000#64
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree testSail testCPU
      board := Board 0x80100000#64 testSail
      placed := Loaded 0x80100000#64 testSail
      imageRead := True
      canRead := fun _ _ => true
      canWrite := fun _ _ => true
      execRun := FnRun }
  refine ⟨e, fun _ => 0#8, a, trivial, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { board := mkTestSail_board _ testCPU bytes0.size (by rw [bytes0_size]; decide)
      view := mkTestSail_agree _ testCPU
      placed := mkTestSail_codeLoaded bytes0.size linkedByte testCPU (by rw [bytes0_size]; decide)
      imageRead := trivial
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [List.length_singleton] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        rfl
      argFit := fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := ⟨by decide, by decide⟩
      raEven := by decide
      stackApart := fun p hp => by
        simp [Contract.stack, e, testCPU, CPU.reg] at hp
        omega
      dataApart := fun _ h => False.elim h
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ h => False.elim h
      writePerm := fun _ h => False.elim h }

end Lantern.Proofs.RISCV64.lantern_chunk_bound

namespace Lantern.RISCV64.lantern_chunk_bound

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ChunkBound.Args :=
  Lantern.Proofs.RISCV64.lantern_chunk_bound.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ChunkBound.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_chunk_bound.stepBound

theorem equal : Lantern.Reference.ChunkBound.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_chunk_bound.equal

theorem publicTrace : Lantern.Reference.ChunkBound.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_chunk_bound.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ChunkBound.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_chunk_bound.nonVacuity

end Lantern.RISCV64.lantern_chunk_bound
end
