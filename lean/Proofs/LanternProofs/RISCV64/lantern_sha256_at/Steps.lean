import LanternProofs.RISCV64.lantern_sha256_at.Decode
import LanternReference.Sha256At

/-! Retire the scalar SHA-at wrapper's linked instructions against the Sail model. -/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_sha256_at.Steps

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_sha256_at.Decode

abbrev codeSize := Linked.codeSize
abbrev shaImageSize : Nat := 1344
abbrev shaOffset := Linked.shaDelta

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

set_option linter.unusedSimpArgs false

variable {textSize : Nat}

abbrev patchedCallerBytes := Linked.relocatedList

theorem patchedCallerBytes_length (t : Nat) : (patchedCallerBytes t).length = codeSize :=
  Linked.relocatedList_length t

structure CodeLoaded (base : Addr) (textSize : Nat) (mem : Lantern.Reference.Memory) : Prop where
  room : 64 + shaImageSize ≤ textSize
  caller : ∀ j, j < codeSize →
    mem (base + BitVec.ofNat 64 j) = (patchedCallerBytes textSize)[j]!
  sha : ∀ j, j < shaImageSize →
    mem (base + BitVec.ofNat 64 (shaOffset textSize + j)) = Crypto.RISCV64.image[j]!.toBitVec

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv_ofNat_add_one (off : Nat) :
    BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) := by
  simpa using bv_ofNat_add off 1

def expectedHalfAt (textSize off : Nat) : BitVec 16 :=
  (patchedCallerBytes textSize)[off + 1]! ++ (patchedCallerBytes textSize)[off]!

def expectedWordAt (textSize off : Nat) : BitVec 32 :=
  (patchedCallerBytes textSize)[off + 3]! ++ (patchedCallerBytes textSize)[off + 2]! ++
    (patchedCallerBytes textSize)[off + 1]! ++ (patchedCallerBytes textSize)[off]!

private theorem append4_eq (b3 b2 b1 b0 : BitVec 8) :
    ((b3.append b2).append b1).append b0 = b3 ++ b2 ++ b1 ++ b0 := by
  apply BitVec.eq_of_toNat_eq; rfl

private theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base textSize mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt textSize off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  rw [readValue, readValue, h1,
    hload.caller off (by omega), hload.caller (off + 1) (by omega)]
  rfl

private theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base textSize mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt textSize off := by
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  rw [readValue, readValue, readValue, readValue, h1, h2, h3,
    hload.caller off (by omega), hload.caller (off + 1) (by omega),
    hload.caller (off + 2) (by omega), hload.caller (off + 3) (by omega), append4_eq]
  rfl

private theorem readValue2_of_word {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base textSize mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt textSize off :=
  readValue2_at hload (by omega)


private theorem retire_gpr_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (val : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) ∧ SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (SailData.RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_gpr_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) ∧ SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (SailData.RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_branch_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, ite_true, run_bind, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
    · exact ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target)
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, Bool.false_eq_true, ite_false, run_bind, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl
    · exact (SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setPC next fall)

private theorem retire_branch_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (cond : Bool) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, ite_true, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
    · exact ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target)
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, Bool.false_eq_true, ite_false, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl
    · exact (SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setPC next fall)

private theorem retire_jump_expanded_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := target } ∧ SystemRegistersAgree m m' := by
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  let after := writeGpr (setNextPC next target) 0#5 fall
  have hafter : after = setNextPC next target := by simp [after, writeGpr]
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    rw [show writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc = after from hafter.symm]
    rw [run_tick_pc after target (by rw [hafter]; exact lookup_setNextPC next target)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target))
  · exact hafter ▸ ((agree.regs.next fall).next target).setPC target
  · exact agree.ram.of_mem_eq (by rw [hafter]; rfl)
  · exact ((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans
        (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target)

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)
  · exact ((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s bytes).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl
  · intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans
      ((congrArg (fun regs => regs.get? r) hregs).trans
        (SystemRegistersAgree.setNextPC m pc r hr))

private theorem exec_RTYPE_ADD_zreg (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (src dst : Reg) :
    (executeSupported (.Make_instruction_R (.RTYPE (.Regidx src, .Regidx 0#5, .Regidx dst, .ADD)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (s.reg src)) := by
  change (execute_RTYPE (.Regidx src) (.Regidx 0#5) (.Regidx dst) .ADD).run m = _
  unfold execute_RTYPE
  have hz : (rX_bits (.Regidx 0#5)).run m = .ok 0#64 m := by
    simpa [CPU.reg] using run_readGpr m s hagree 0#5
  have hs : (rX_bits (.Regidx src)).run m = .ok (s.reg src) m := run_readGpr m s hagree src
  have hw : (wX_bits (.Regidx dst) (s.reg src)).run m = .ok () (writeGpr m dst (s.reg src)) :=
    run_writeGpr m dst (s.reg src)
  simp [run_map, hz, hs, BitVec.zero_add, hw, RETIRE_SUCCESS]

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem run_BTYPE_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m = _
  unfold execute_BTYPE
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [hlt, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zI_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [hlt, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

abbrev cregReg := Lantern.RISCV64.lantern_sha256_short.cregReg

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> sh.toNat)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat then s.pc + imm.signExtend 64
          else (cpuAdvance s 4).pc }
  | .Make_instruction_C (.C_SD (imm, rs1, rs2)) =>
      { s with
        pc := (cpuAdvance s 2).pc
        mem := store64Mem s.mem (s.reg (cregReg rs1) + (imm +++ 0#3).zeroExtend 64) (s.reg (cregReg rs2)) }
  | .Make_instruction_C (.C_J imm) => { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
  | i => Lantern.RISCV64.lantern_sha256_short.cpuStep s i

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_SD (imm, rs1, _)) =>
      [⟨true, s.reg (cregReg rs1) + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | i => Lantern.RISCV64.lantern_sha256_short.instrAccesses s i

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt textSize off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hct : off + 4 ≤ textSize := by
    have := hload.room
    unfold codeSize Linked.codeSize shaImageSize at *
    omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win2_at hplaced hct,
    fun _ => win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    ?_, hrvc⟩
  simpa only [hhw] using readValue2_at hload hfit

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt textSize off = w) (hrvc : isRVC (expectedHalfAt textSize off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred (s.pc + 2#64) 2 = true) ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : off + 4 ≤ textSize := by
    have := hload.room
    unfold codeSize Linked.codeSize shaImageSize at *
    omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase8 (by omega) hoff2,
    win4_at hplaced hct,
    fun _ => canReadSpan_of_ramWindow _ 4 (win4_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (win2_at hplaced hct),
    fun _ => canReadSpan_of_ramWindow _ 2 (by
      rw [BitVec.add_assoc, bv_ofNat_add]
      exact hplaced.offset (k := off + 2) (size := 2) (by omega)),
    ?_, ?_⟩
  · simpa only [hw] using readValue4_at hload hfit
  · rw [readValue2_of_word hload hfit]; exact hrvc

private theorem step_rvc_gpr {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : RAMWindow base textSize) (hbase8 : base.toNat % 8 = 0)
    (hload : CodeLoaded base textSize s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : expectedHalfAt textSize off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val)) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s 2) dst val) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag', hsys⟩ := retire_gpr_expanded_system m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag', hsys⟩

private theorem bytes_00 (t : Nat) :
    expectedHalfAt t 0 = 0x1141#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_02 (t : Nat) :
    expectedHalfAt t 2 = 0xe006#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_04 (t : Nat) :
    expectedHalfAt t 4 = 0x872a#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_06 (t : Nat) :
    expectedHalfAt t 6 = 0x8532#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_08 (t : Nat) :
    expectedHalfAt t 8 = 0x6190#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_0a (t : Nat) :
    expectedHalfAt t 10 = 0x85ba#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem low_0c (t : Nat) : isRVC (expectedHalfAt t 12) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem bytes_0c (t : Nat) :
    expectedWordAt t 12 = 0x03d65713#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_10 (t : Nat) :
    expectedHalfAt t 16 = 0xe305#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem low_12 (t : Nat) : isRVC (expectedHalfAt t 18) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem bytes_12 (t : Nat) :
    expectedWordAt t 18 = 0x40a58733#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem low_16 (t : Nat) : isRVC (expectedHalfAt t 22) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem bytes_16 (t : Nat) :
    expectedWordAt t 22 = 0x00c707b3#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem low_1a (t : Nat) : isRVC (expectedHalfAt t 26) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
private theorem bytes_1a (t : Nat) :
    expectedWordAt t 26 = 0x00e7eb63#32 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_1e (t : Nat) :
    expectedHalfAt t 30 = 0xe11c#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_20 (t : Nat) :
    expectedHalfAt t 32 = 0xe518#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_22 (t : Nat) :
    expectedHalfAt t 34 = 0xe910#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_24 (t : Nat) :
    expectedHalfAt t 36 = 0x85b6#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_2e (t : Nat) :
    expectedHalfAt t 46 = 0xa011#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_30 (t : Nat) :
    expectedHalfAt t 48 = 0x4511#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_32 (t : Nat) :
    expectedHalfAt t 50 = 0x6082#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_34 (t : Nat) :
    expectedHalfAt t 52 = 0x0141#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]

private theorem bytes_36 (t : Nat) :
    expectedHalfAt t 54 = 0x8082#16 := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]


private theorem low_26 (t : Nat) : isRVC (expectedHalfAt t 38) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  change Bool.not (((Linked.upper t).extractLsb' 8 8 ++
    (Linked.upper t).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
    BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  unfold Linked.upper
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem low_2a (t : Nat) : isRVC (expectedHalfAt t 42) = false := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  change Bool.not (((Linked.lower t).extractLsb' 8 8 ++
    (Linked.lower t).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
    BitVec.extractLsb'_extractLsb'_of_le (by decide)]
  unfold Linked.lower
  rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
  decide

private theorem callWord26 (t : Nat) : expectedWordAt t 38 = Linked.upper t := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

private theorem callWord2a (t : Nat) : expectedWordAt t 42 = Linked.lower t := by
  simp (config := {decide := true}) only [expectedHalfAt, expectedWordAt, Linked.relocatedList,
    Linked.patch32, Linked.patch16, List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    Linked.rawCodeList_length, codeSize, Linked.codeSize, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem step_00 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 0#64) :
    ∃ m', stepScalar.run m = .ok (some i00) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i00) ∧ SystemRegistersAgree m m' := by
  exact step_rvc_gpr board agree placed base8 loaded 0 pc (by decide) (by decide)
    _ (bytes_00 textSize) (by decide) i00 (decode_00 m board)
    (.Make_instruction_I (.ITYPE (0xff0#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0xff0#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0xff0#12 2#5 2#5 .ADDI)

theorem step_34 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 52#64) :
    ∃ m', stepScalar.run m = .ok (some i34) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i34) ∧ SystemRegistersAgree m m' := by
  exact step_rvc_gpr board agree placed base8 loaded 52 pc (by decide) (by decide)
    _ (bytes_34 textSize) (by decide) i34 (decode_34 m board)
    (.Make_instruction_I (.ITYPE (0x010#12, .Regidx 2#5, .Regidx 2#5, .ADDI))) 2#5
    (s.reg 2#5 + (0x010#12 : BitVec 12).signExtend 64) rfl
    (exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 0x010#12 2#5 2#5 .ADDI)

theorem step_04 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 4#64) :
    ∃ m', stepScalar.run m = .ok (some i04) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i04) ∧ SystemRegistersAgree m m' := by
  exact step_rvc_gpr board agree placed base8 loaded 4 pc (by decide) (by decide)
    _ (bytes_04 textSize) (by decide) i04 (decode_04 m board)
    (.Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 0#5, .Regidx 14#5, .ADD))) 14#5
    (s.reg 10#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 10#5 14#5)

theorem step_06 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 6#64) :
    ∃ m', stepScalar.run m = .ok (some i06) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i06) ∧ SystemRegistersAgree m m' := by
  exact step_rvc_gpr board agree placed base8 loaded 6 pc (by decide) (by decide)
    _ (bytes_06 textSize) (by decide) i06 (decode_06 m board)
    (.Make_instruction_R (.RTYPE (.Regidx 12#5, .Regidx 0#5, .Regidx 10#5, .ADD))) 10#5
    (s.reg 12#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 12#5 10#5)

theorem step_0a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 10#64) :
    ∃ m', stepScalar.run m = .ok (some i0a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0a) ∧ SystemRegistersAgree m m' := by
  exact step_rvc_gpr board agree placed base8 loaded 10 pc (by decide) (by decide)
    _ (bytes_0a textSize) (by decide) i0a (decode_0a m board)
    (.Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 0#5, .Regidx 11#5, .ADD))) 11#5
    (s.reg 14#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 14#5 11#5)

theorem step_24 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 36#64) :
    ∃ m', stepScalar.run m = .ok (some i24) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i24) ∧ SystemRegistersAgree m m' := by
  exact step_rvc_gpr board agree placed base8 loaded 36 pc (by decide) (by decide)
    _ (bytes_24 textSize) (by decide) i24 (decode_24 m board)
    (.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 0#5, .Regidx 11#5, .ADD))) 11#5
    (s.reg 13#5) rfl
    (exec_RTYPE_ADD_zreg (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 13#5 11#5)

theorem step_30 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 48#64) :
    ∃ m', stepScalar.run m = .ok (some i30) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i30) ∧ SystemRegistersAgree m m' := by
  have hr : (s.reg 0#5 + (4#12 : BitVec 12).signExtend 64) = 4#64 := rfl
  exact step_rvc_gpr board agree placed base8 loaded 48 pc (by decide) (by decide)
    _ (bytes_30 textSize) (by decide) i30 (decode_30 m board)
    (.Make_instruction_I (.ITYPE (4#12, .Regidx 0#5, .Regidx 10#5, .ADDI))) 10#5
    4#64 rfl (hr ▸ exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) 4#12 0#5 10#5 .ADDI)

theorem step_02 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 2#64)
    (win : RAMWindow (s.reg 2#5 + 0#64) 8)
    (aligned : (s.reg 2#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i02) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i02) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_02 textSize) (by decide)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_store_8_expanded m s agree board 2 i02
    1#5 2#5 0#12 win aligned rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i02
    (decode_02 m board) ret, board', ?_, hsys⟩
  change StateAgrees ramWindowPred m' {s with
    pc := (cpuAdvance s 2).pc
    mem := store64Mem s.mem (s.reg 2#5 + 0#64) (s.reg 1#5)}
  exact agree'

theorem step_1e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 30#64)
    (win : RAMWindow (s.reg 10#5 + 0#64) 8)
    (aligned : (s.reg 10#5 + 0#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i1e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1e) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_1e textSize) (by decide)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_store_8_expanded m s agree board 2 i1e
    15#5 10#5 0#12 win aligned rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i1e
    (decode_1e m board) ret, board', ?_, hsys⟩
  change StateAgrees ramWindowPred m' {s with
    pc := (cpuAdvance s 2).pc
    mem := store64Mem s.mem (s.reg 10#5 + 0#64) (s.reg 15#5)}
  exact agree'

theorem step_20 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 32#64)
    (win : RAMWindow (s.reg 10#5 + 8#64) 8)
    (aligned : (s.reg 10#5 + 8#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i20) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i20) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_20 textSize) (by decide)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_store_8_expanded m s agree board 2 i20
    14#5 10#5 8#12 win aligned rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i20
    (decode_20 m board) ret, board', ?_, hsys⟩
  change StateAgrees ramWindowPred m' {s with
    pc := (cpuAdvance s 2).pc
    mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 14#5)}
  exact agree'

theorem step_22 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 34#64)
    (win : RAMWindow (s.reg 10#5 + 16#64) 8)
    (aligned : (s.reg 10#5 + 16#64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i22) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i22) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_22 textSize) (by decide)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_store_8_expanded m s agree board 2 i22
    12#5 10#5 16#12 win aligned rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i22
    (decode_22 m board) ret, board', ?_, hsys⟩
  change StateAgrees ramWindowPred m' {s with
    pc := (cpuAdvance s 2).pc
    mem := store64Mem s.mem (s.reg 10#5 + 16#64) (s.reg 12#5)}
  exact agree'

theorem step_08 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 8#64)
    (win : RAMWindow (s.reg 11#5) 8)
    (aligned : (s.reg 11#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i08) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i08) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_08 textSize) (by decide)
  have w : RAMWindow (s.reg 11#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using win
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_load_8_expanded m s agree board 2 i08
    11#5 12#5 0#12 w (by simpa using aligned) (canReadSpan_of_ramWindow _ 8 w) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i08
    (decode_08 m board) ret, board', agree', hsys⟩
theorem step_32 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 50#64)
    (win : RAMWindow (s.reg 2#5) 8)
    (aligned : (s.reg 2#5).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some i32) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i32) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_32 textSize) (by decide)
  have w : RAMWindow (s.reg 2#5 + (0#12 : BitVec 12).signExtend 64) 8 := by simpa using win
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_load_8_expanded m s agree board 2 i32
    2#5 1#5 0#12 w (by simpa using aligned) (canReadSpan_of_ramWindow _ 8 w) rfl
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i32
    (decode_32 m board) ret, board', agree', hsys⟩
theorem step_10 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 16#64) :
    ∃ m', stepScalar.run m = .ok (some i10) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i10) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_10 textSize) (by decide)
  have hexec := run_BTYPE_BNE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 14#5 0#5 32#13 (by decide) hmod2
  have hzero : s.reg 0#5 = 0#64 := rfl
  simp only [hzero] at hexec
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_branch_expanded_system m s agree board 2 i10
    (.Make_instruction_B (.BTYPE (32#13, .Regidx 0#5, .Regidx 14#5, .BNE)))
    (decide (s.reg 14#5 ≠ 0#64)) (s.pc + (32#13 : BitVec 13).signExtend 64) rfl
    (by by_cases hc : s.reg 14#5 ≠ 0#64 <;> simp [hc] at hexec ⊢ <;> exact hexec)
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i10
    (decode_10 m board) ret, board', ?_, hsys⟩
  simpa only [cpuStep, Lantern.RISCV64.lantern_sha256_short.cpuStep,
    show cregReg (.Cregidx 6#3) = 14#5 from rfl,
    show ((16#8 : BitVec 8) +++ 0#1).signExtend 64 = (32#13 : BitVec 13).signExtend 64 from rfl,
    decide_eq_true_eq] using agree'

theorem step_0c {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 12#64) :
    ∃ m', stepScalar.run m = .ok (some i0c) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i0c) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w4, p4, p2a, p2b, hread, hr⟩ :=
    base_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_0c textSize) (low_0c textSize)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_gpr_system m s agree board 4 i0c 14#5 _
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 61#6 12#5 14#5 .SRLI)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 w4 p4 p2a p2b _ hread hr i0c
    (decode_0c m board) ret, board', agree', hsys⟩
theorem step_12 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 18#64) :
    ∃ m', stepScalar.run m = .ok (some i12) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i12) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w4, p4, p2a, p2b, hread, hr⟩ :=
    base_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_12 textSize) (low_12 textSize)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_gpr_system m s agree board 4 i12 14#5 _
    (exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 10#5 11#5 14#5 .SUB)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 w4 p4 p2a p2b _ hread hr i12
    (decode_12 m board) ret, board', agree', hsys⟩
theorem step_16 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 22#64) :
    ∃ m', stepScalar.run m = .ok (some i16) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i16) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w4, p4, p2a, p2b, hread, hr⟩ :=
    base_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_16 textSize) (low_16 textSize)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_gpr_system m s agree board 4 i16 15#5 _
    (exec_RTYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 12#5 14#5 15#5 .ADD)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 w4 p4 p2a p2b _ hread hr i16
    (decode_16 m board) ret, board', agree', hsys⟩
theorem step_1a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 26#64) :
    ∃ m', stepScalar.run m = .ok (some i1a) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i1a) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w4, p4, p2a, p2b, hread, hr⟩ :=
    base_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_1a textSize) (low_1a textSize)
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_branch_system m s agree board 4 i1a
    (decide ((s.reg 15#5).toNat < (s.reg 14#5).toNat))
    (s.pc + (22#13 : BitVec 13).signExtend 64) (by
      have hb := board.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
      have hr := agree.regs.next (cpuAdvance s 4).pc
      simpa only [decide_eq_true_eq] using run_BTYPE_BLTU _ s hr hb 15#5 14#5 22#13 (by decide) hmod2)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 w4 p4 p2a p2b _ hread hr i1a
    (decode_1a m board) ret, board', ?_, hsys⟩
  simpa only [cpuStep, decide_eq_true_eq] using agree'

theorem step_2e {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 46#64) :
    ∃ m', stepScalar.run m = .ok (some i2e) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i2e) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_2e textSize) (by decide)
  have exec := run_JAL (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 0#5 4#21 _ (lookup_setNextPC m _)
    (by decide) hmod2
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_jump_expanded_system m s agree board 2 i2e
    (.Make_instruction_J (.JAL (4#21, .Regidx 0#5))) (s.pc + 4#64) rfl exec
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i2e
    (decode_2e m board) ret, board', agree', hsys⟩
theorem step_36 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 54#64)
    (retAligned : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i36) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i36) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w2, w4, p2, p4, hread, hr⟩ :=
    rvc_fetch_pre placed base8 loaded pc (by decide) (by decide) (bytes_36 textSize) (by decide)
  have exec := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 _ (lookup_setNextPC m _) retAligned
  obtain ⟨m', ret, board', agree', hsys⟩ := retire_jump_expanded_system m s agree board 2 i36
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) rfl exec
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 w2 w4 p2 p4 _ hread hr i36
    (decode_36 m board) ret, board', agree', hsys⟩

theorem step_26 {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 38#64) :
    ∃ m', stepScalar.run m = .ok (some (i26 textSize)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (i26 textSize)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w4, p4, p2a, p2b, hread, hr⟩ :=
    base_fetch_pre placed base8 loaded pc (by decide) (by decide)
      (callWord26 textSize) (low_26 textSize)
  have hExec := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) 1#5 (Linked.callHi textSize)
  obtain ⟨m', hret, board', agree', hsys⟩ := retire_gpr_system m s agree board 4 _ 1#5 _ hExec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 w4 p4 p2a p2b _ hread hr _
    (Lantern.RISCV64.lantern_sha256_short.decode_AUIPC m board (Linked.callHi textSize)) hret, board', agree', hsys⟩

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

private theorem mask_lsb_zero (v : Addr) (hv : v.toNat % 2 = 0) :
    Sail.BitVec.update v 0 0#1 = v := by
  have h0 : v[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
  · have hmaskBit : (18446744073709551614#64)[i] = true := by revert hi hne; revert i; decide
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]

private theorem run_JALR_imm (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x + imm.signExtend 64)) d link) := by
  have hMask := mask_lsb_zero (s.reg x + imm.signExtend 64) ht2
  have hJump := run_jump_to m (s.reg x + imm.signExtend 64) board.bare (access0_of_mod2 ht2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by simp [update_elp_state, hcf]
  change (execute_JALR imm (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr]

private theorem retire_jalr_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (imm : BitVec 12) (x d : Reg)
    (ht2 : (s.reg x + imm.signExtend 64).toNat % 2 = 0) :
    let target := s.reg x + imm.signExtend 64
    let link := (cpuAdvance s 4).pc
    ∃ m', (retireScalar 4 (.Make_instruction_J (.JALR (imm, .Regidx x, .Regidx d)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut { s with pc := target } d link) ∧ SystemRegistersAgree m m' := by
  intro target link
  let next := setNextPC m link
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m link)
  have regsNext := agree.regs.next link
  have hexec := run_JALR_imm next s regsNext boardNext imm x d link (lookup_setNextPC m link) ht2
  let after := writeGpr (setNextPC next target) d link
  have hmem : (cpuPut { s with pc := target } d link).mem = s.mem := by
    unfold cpuPut writeRegCpu; split <;> rfl
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, link, target] at hexec ⊢
    simp only [hexec, run_bind, run_pure]
    dsimp only [after]
    rw [run_tick_pc (writeGpr (setNextPC (setNextPC m (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64)) d (cpuAdvance s 4).pc) (s.reg x + imm.signExtend 64) (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target)))
  · have hregsAfter := (RegistersAgree.put ((agree.regs.next link).next target) d link).setPC target
    by_cases hd : d = 0#5 <;> simpa [cpuPut, writeRegCpu, hd, after] using hregsAfter
  · rw [hmem]; exact agree.ram.of_mem_eq (by dsimp only [after, next]; simp [setPC, writeGpr]; split <;> rfl)

  · exact ((SystemRegistersAgree.setNextPC m link).trans
      (SystemRegistersAgree.setNextPC next target)).trans
      ((SystemRegistersAgree.writeGpr (setNextPC next target) d link).trans
        (SystemRegistersAgree.setPC after target))

theorem step_2a {base : Addr} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : RAMWindow base textSize) (base8 : base.toNat % 8 = 0)
    (loaded : CodeLoaded base textSize s.mem) (pc : s.pc = base + 42#64)
    (target2 : (s.reg 1#5 + (Linked.callLo textSize).signExtend 64).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some (i2a textSize)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s (i2a textSize)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, w4, p4, p2a, p2b, hread, hr⟩ :=
    base_fetch_pre placed base8 loaded pc (by decide) (by decide) (callWord2a textSize) (low_2a textSize)
  obtain ⟨m', hret, board', agree', hsys⟩ :=
    retire_jalr_system m s agree board (Linked.callLo textSize) 1#5 1#5 target2
  refine ⟨m', stepScalar_base m m' s agree board hmod2 w4 p4 p2a p2b _ hread hr _
    (Lantern.RISCV64.lantern_sha256_short.decode_JALR m board (Linked.callLo textSize)) hret, board', ?_, hsys⟩
  have hmask := and_not_one_eq_self _ target2
  simpa only [cpuStep, Lantern.RISCV64.lantern_sha256_short.cpuStep, hmask] using agree'

end Lantern.Proofs.RISCV64.lantern_sha256_at.Steps
