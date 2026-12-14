
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Frame
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Call

/-! Scalar Sail retirements needed by the cover-bid caller. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 16384

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

namespace Ins

abbrev mv (dst src : Reg) : instruction := .Make_instruction_C (.C_MV (.Regidx dst, .Regidx src))
abbrev cadd (dst src : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx dst, .Regidx src))
abbrev li (imm : BitVec 6) (dst : Reg) : instruction := .Make_instruction_C (.C_LI (imm, .Regidx dst))
abbrev clui : instruction := .Make_instruction_C (.C_LUI (3#6, .Regidx 17#5))

abbrev load (imm : BitVec 12) (base dst : Reg) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))
abbrev store (imm : BitVec 12) (base src : Reg) : instruction :=
  .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))
abbrev lui (imm : BitVec 20) (dst : Reg) : instruction :=
  .Make_instruction_U (.UTYPE (imm, .Regidx dst, .LUI))
abbrev aluI (op : iop) (imm : BitVec 12) (src dst : Reg) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx src, .Regidx dst, op))
abbrev aluR (op : rop) (x y dst : Reg) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx dst, op))
abbrev mulOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev mul (x y dst : Reg) : instruction := .Make_instruction_M (.MUL (.Regidx y, .Regidx x, .Regidx dst, mulOp))
abbrev branch (op : bop) (imm : BitVec 13) (x y : Reg) : instruction :=
  .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, op))
abbrev cbnez (imm : BitVec 8) : instruction := .Make_instruction_C (.C_BNEZ (imm, .Cregidx 2#3))

end Ins

private theorem branchKeepsSystem {m m' : SailMachine} {s : CPU} {n : Nat} {i : instruction}
    (h : StateAgrees ramWindowPred m s) (taken : Bool) (target : Addr)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' := by
  cases taken
  · exact retireKeepsSystem h he (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC _ _)
  · exact retireKeepsSystem h he (lookup_setNextPC _ _) hr
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setNextPC _ _))

private theorem expandedBranchKeepsSystem {m m' : SailMachine} {s : CPU} {n : Nat} {i expanded : instruction}
    (h : StateAgrees ramWindowPred m s) (taken : Bool) (target : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' := by
  cases taken
  · exact retireExpandedKeepsSystem h hx he (lookup_setNextPC _ _) hr (SystemRegistersAgree.setNextPC _ _)
  · exact retireExpandedKeepsSystem h hx he (lookup_setNextPC _ _) hr
      ((SystemRegistersAgree.setNextPC _ _).trans (SystemRegistersAgree.setNextPC _ _))

private theorem retireBranch (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i : instruction) (taken : Bool) (target : Addr)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' { s with pc := if taken then target else (cpuAdvance s n).pc } ∧
      SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_branch m s agree board n i taken target he
  exact ⟨m', hr, hb, ha, branchKeepsSystem agree taken target he hr⟩

private theorem retireExpandedBranch (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i expanded : instruction) (taken : Bool) (target : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (if taken then setNextPC (setNextPC m (cpuAdvance s n).pc) target
        else setNextPC m (cpuAdvance s n).pc)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' { s with pc := if taken then target else (cpuAdvance s n).pc } ∧
      SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_branch_expanded m s agree board n i expanded taken target hx he
  exact ⟨m', hr, hb, ha, expandedBranchKeepsSystem agree taken target hx he hr⟩

def Retires (n : Nat) (i : instruction) (m : SailMachine) (s : CPU) : Prop :=
  ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s i) ∧ SystemRegistersAgree m m'

theorem retireMove (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (dst src : Reg) :
    Retires 2 (Ins.mv dst src) m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.aluR .ADD 0#5 src dst
  have hexpand : (executeSupported (Ins.mv dst src)).run next = .ok (.ExecuteAs i) next := rfl
  have hexec : (executeSupported i).run next = .ok (.Retire_Success ()) (writeGpr next dst (s.reg src)) := by
    have h := exec_RTYPE next s (agree.regs.next _) src 0#5 dst .ADD
    simpa only [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add] using h
  exact retireExpandedGpr m s agree board 2 (Ins.mv dst src) i dst _ hexpand hexec

theorem retireCadd (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (dst src : Reg) :
    Retires 2 (Ins.cadd dst src) m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.aluR .ADD dst src dst
  have hexpand : (executeSupported (Ins.cadd dst src)).run next = .ok (.ExecuteAs i) next := rfl
  exact retireExpandedGpr m s agree board 2 (Ins.cadd dst src) i dst _ hexpand
    (exec_RTYPE next s (agree.regs.next _) src dst dst .ADD)

private theorem extendsLi (imm : BitVec 6) : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 := by
  revert imm
  decide +kernel

theorem retireLi (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 6) (dst : Reg) :
    Retires 2 (Ins.li imm dst) m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.aluI .ADDI (imm.signExtend 12) 0#5 dst
  have hexpand : (executeSupported (Ins.li imm dst)).run next = .ok (.ExecuteAs i) next := rfl
  have hexec : (executeSupported i).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (imm.signExtend 64)) := by
    have h := exec_ITYPE next s (agree.regs.next _) (imm.signExtend 12) 0#5 dst .ADDI
    simpa only [extendsLi, show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add] using h
  exact retireExpandedGpr m s agree board 2 (Ins.li imm dst) i dst _ hexpand hexec

private theorem execLui (m : SailMachine) (imm : BitVec 20) (dst : Reg) :
    (executeSupported (Ins.lui imm dst)).run m =
      .ok (.Retire_Success ()) (writeGpr m dst ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem retireLui (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 20) (dst : Reg) :
    Retires 4 (Ins.lui imm dst) m s :=
  retireGpr m s agree board 4 (Ins.lui imm dst) dst _ (execLui _ imm dst)

theorem retireClui (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) :
    Retires 2 Ins.clui m s := by
  let next := setNextPC m (cpuAdvance s 2).pc
  let i := Ins.lui 3#20 17#5
  have hexpand : (executeSupported Ins.clui).run next = .ok (.ExecuteAs i) next := rfl
  exact retireExpandedGpr m s agree board 2 Ins.clui i 17#5 0x3000#64 hexpand (execLui next 3#20 17#5)

theorem retireAddi (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (src dst : Reg) :
    Retires 4 (Ins.aluI .ADDI imm src dst) m s :=
  retireGpr m s agree board 4 (Ins.aluI .ADDI imm src dst) dst _
    (exec_ITYPE _ s (agree.regs.next _) imm src dst .ADDI)

theorem retireXori (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (src dst : Reg) :
    Retires 4 (Ins.aluI .XORI imm src dst) m s :=
  retireGpr m s agree board 4 (Ins.aluI .XORI imm src dst) dst _
    (exec_ITYPE _ s (agree.regs.next _) imm src dst .XORI)

theorem retireSub (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (x y dst : Reg) :
    Retires 4 (Ins.aluR .SUB x y dst) m s :=
  retireGpr m s agree board 4 (Ins.aluR .SUB x y dst) dst _
    (exec_RTYPE _ s (agree.regs.next _) y x dst .SUB)

theorem retireSltu (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (x y dst : Reg) :
    Retires 4 (Ins.aluR .SLTU x y dst) m s :=
  retireGpr m s agree board 4 (Ins.aluR .SLTU x y dst) dst _
    (exec_RTYPE _ s (agree.regs.next _) y x dst .SLTU)

private theorem toInt_emod_64 (x : BitVec 64) : x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

private theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) :=
    Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))

theorem retireMul (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (x y dst : Reg) :
    Retires 4 (Ins.mul x y dst) m s := by
  let next := setNextPC m (cpuAdvance s 4).pc
  let value := BitVec.ofNat 64 (((s.reg x).toNat * (s.reg y).toNat) % 2 ^ 64)
  have hexec : (executeSupported (Ins.mul x y dst)).run next =
      .ok (.Retire_Success ()) (writeGpr next dst value) := by
    change (execute_MUL (.Regidx y) (.Regidx x) (.Regidx dst) Ins.mulOp).run next = _
    unfold execute_MUL
    simp [run_map, run_readGpr next s (agree.regs.next _), run_writeGpr, Functions.xlen,
      RETIRE_SUCCESS, mult_signed_low, value]
  exact retireGpr m s agree board 4 (Ins.mul x y dst) dst value hexec

theorem retireLoad (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (base dst : Reg)
    (hwin : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    Retires 4 (Ins.load imm base dst) m s := by
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  exact retireGpr m s agree board 4 (Ins.load imm base dst) dst _
    (execute_LOAD8_RAM next s base dst imm (board.of_system (SystemRegistersAgree.setNextPC m pc))
      (agree.regs.next pc) (agree.ram.of_mem_eq rfl) hwin hal (canReadSpan_of_ramWindow _ _ hwin))

theorem retireStore (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 12) (base src : Reg)
    (hwin : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    Retires 4 (Ins.store imm base src) m s :=
  by
    let pc := (cpuAdvance s 4).pc
    let next := setNextPC m pc
    have hb := board.of_system (SystemRegistersAgree.setNextPC m pc)
    obtain ⟨written, hexec, hregs, _⟩ := execute_STORE8_RAM next s src base imm hb
      (agree.regs.next pc) (agree.ram.of_mem_eq rfl) hwin hal
    obtain ⟨mf, hr, hbf, haf⟩ := retire_store_8 m s agree board src base imm hwin hal
    exact ⟨mf, hr, hbf, haf, retireKeepsSystem agree hexec (by rw [hregs, lookup_setNextPC]) hr
      ((SystemRegistersAgree.setNextPC m pc).trans (fun r _ => congrArg (fun regs => regs.get? r) hregs))⟩

theorem retireBgeu (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 13) (x y : Reg)
    (himm : (imm.signExtend 64).toNat % 2 = 0) (hpc : s.pc.toNat % 2 = 0) :
    Retires 4 (Ins.branch .BGEU imm x y) m s := by
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireBranch m s agree board 4 (Ins.branch .BGEU imm x y)
    (decide ((s.reg y).toNat ≤ (s.reg x).toNat)) (s.pc + imm.signExtend 64)
    (by simpa only [decide_eq_true_eq] using
      run_BTYPE_BGEU next s (agree.regs.next pc) (board.of_system (SystemRegistersAgree.setNextPC m pc)) x y imm himm hpc)
  exact ⟨m', hr, hb, by simpa only [decide_eq_true_eq, Ins.branch, CalleeTrace.cpuStep] using ha, hsys⟩

private theorem branchTargetEven {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    Sail.BitVec.access (a + b) 0 = 0#1 := by
  have he : (a + b).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    omega
  have hz : (a + b)[0] = false := by
    simpa only [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp he
  exact congrArg BitVec.ofBool hz

theorem retireBltu (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 13) (x y : Reg)
    (himm : (imm.signExtend 64).toNat % 2 = 0) (hpc : s.pc.toNat % 2 = 0) :
    Retires 4 (Ins.branch .BLTU imm x y) m s := by
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireBranch m s agree board 4 (Ins.branch .BLTU imm x y)
    (decide ((s.reg x).toNat < (s.reg y).toNat)) (s.pc + imm.signExtend 64) (by
      have h := board.of_system (SystemRegistersAgree.setNextPC m pc)
      simpa only [decide_eq_true_eq] using
        exec_BLTU next s (agree.regs.next pc) h.bare imm y x (branchTargetEven hpc himm))
  exact ⟨m', hr, hb, by simpa only [decide_eq_true_eq, Ins.branch, CalleeTrace.cpuStep] using ha, hsys⟩

private theorem extendCb (imm : BitVec 8) :
    ((imm +++ 0#1).signExtend 13).signExtend 64 = (imm +++ 0#1).signExtend 64 := by
  revert imm
  decide +kernel

theorem retireCbnez (m : SailMachine) (s : CPU)
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (imm : BitVec 8)
    (himm : ((imm +++ 0#1).signExtend 64).toNat % 2 = 0) (hpc : s.pc.toNat % 2 = 0) :
    Retires 2 (Ins.cbnez imm) m s := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  let wide := (imm +++ 0#1).signExtend 13
  let i := Ins.branch .BNE wide 10#5 0#5
  have hexpand : (executeSupported (Ins.cbnez imm)).run next = .ok (.ExecuteAs i) next := by
    have hc : creg2reg_idx (.Cregidx 2#3) = .Regidx 10#5 := rfl
    simp [executeSupported, executeScalar, hc, zreg, sign_extend, Sail.BitVec.signExtend, i, wide,
      show (zero_extend 0#2 : BitVec 5) = 0#5 from rfl]
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireExpandedBranch m s agree board 2 (Ins.cbnez imm) i
    (decide (s.reg 10#5 ≠ 0#64)) (s.pc + (imm +++ 0#1).signExtend 64) hexpand (by
      have h := board.of_system (SystemRegistersAgree.setNextPC m pc)
      have hi : (wide.signExtend 64).toNat % 2 = 0 := by simpa only [wide, extendCb] using himm
      simpa only [decide_eq_true_eq, wide, extendCb, show s.reg 0#5 = 0#64 from rfl] using
        run_BTYPE_BNE next s (agree.regs.next pc) h 10#5 0#5 wide hi hpc)
  exact ⟨m', hr, hb, by simpa only [decide_eq_true_eq, Ins.cbnez, CalleeTrace.cpuStep,
    show 8#5 + (2#3).zeroExtend 5 = 10#5 from rfl] using ha, hsys⟩

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
