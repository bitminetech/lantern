import LanternProofs.ARM64.GloasConsolidation.Program

namespace Lantern.Proofs.ARM64.GloasConsolidation

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GloasConsolidation Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = imm16.zeroExtend 64 <<< sh ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd) (imm16.zeroExtend 64 <<< sh)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_movk (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm16 : BitVec 16) (sh : Nat) (v : BitVec 64)
    (hcur : s.readReg64 (.gpr rd) = v) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 sh) s
    let mask := ~~~((BitVec.ofNat 64 0xFFFF) <<< sh)
    let nv := (v &&& mask) ||| (imm16.zeroExtend 64 <<< sh)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = nv ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm16 sh) s =
      (s.writeReg64 (.gpr rd)
        ((v &&& ~~~((BitVec.ofNat 64 0xFFFF) <<< sh)) ||| (imm16.zeroExtend 64 <<< sh))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.readReg, Arm64.State.writeReg, hcur]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
      hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

theorem step_ldr_sp (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (hrt : rt ≠ 31#5) (off ea : BitVec 64)
    (hspA : checkAddrSPAligned s (.Offset .sp off) = true)
    (hea : s.sp + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset .sp off) = (ea, none) := by
    dsimp only [evalAddrMode, State.readReg64]; rw [hea]
  have heq : prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 ea)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hspA, hmode,
      MemWidth.bytes, Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true,
      ite_false, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

theorem subs64_c_eq (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  simp only [BitVec.msb_eq_toNat, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_not, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
  have hlt1 : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65 := by omega
  have hlt2 : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65 := by omega
  simp only [Nat.mod_eq_of_lt hlt1]
  change decide ((1 + (2 ^ 64 - 1 - y.toNat + x.toNat)) % 2 ^ 65 ≥ 2 ^ 64) = _
  simp only [Nat.mod_eq_of_lt hlt2]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

theorem subs64_z_eq (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).1 == 0#64) = decide (x.toNat = y.toNat) := by
  dsimp only [AddWithCarry64, ↓reduceIte]
  have hval : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - y := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_not, BitVec.toNat_sub,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65)]
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    rw [h1]
    omega
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  rw [hval]
  by_cases heq : x = y
  · subst heq; simp
  · have hne : x - y ≠ 0#64 := fun h => heq (by
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at ht
      omega)
    have hnat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
    simp [hne, hnat]

theorem cmp_hi_flag (x y : BitVec 64) :
    ((AddWithCarry64 x (~~~y) true).2.c && !((AddWithCarry64 x (~~~y) true).1 == 0#64)) =
      decide (y.toNat < x.toNat) := by
  rw [subs64_c_eq, subs64_z_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem step_cmp (prog : Arm64.Program) (s : Arm64.State) (rn rm : BitVec 5) :
    let s' := prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (s'.pstate.c && !s'.pstate.z) = decide ((s.readReg64 (.gpr rm)).toNat < (s.readReg64 (.gpr rn)).toNat) ∧
    ConditionHolds .CC s'.pstate = decide ((s.readReg64 (.gpr rn)).toNat < (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.setPState (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
      shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, ite_true,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · change ((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.c &&
      !((AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2.z)) = _
    exact cmp_hi_flag (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm))
  · simp only [ConditionHolds, Arm64.State.advancePC, Arm64.State.setPState]
    rw [subs64_c_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

theorem step_csel_hi (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s
    let res := if ConditionHolds .HI s.pstate then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧ s'.readReg64 (.gpr rd) = res ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .HI) s =
      (s.writeReg64 (.gpr rd)
        (if ConditionHolds .HI s.pstate then s.readReg64 (.gpr rn) else s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execCondSelect,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_udiv (prog : Arm64.Program) (rd rn rm : BitVec 5)
    (s : Arm64.State) (hrd : rd ≠ 31#5) (hne : s.readReg64 (.gpr rm) ≠ 0#64) :
    let s' := prog.evalInst (.dataProc2 .W64 .UDIV (.gpr rd) (.gpr rn) (.gpr rm)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hb : (s.readReg64 (.gpr rm) == 0#64) = false := by simp [hne]
  have hdiv : s.readReg64 (.gpr rn) / s.readReg64 (.gpr rm) =
      BitVec.ofNat 64 ((s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hlt := (s.readReg64 (.gpr rn)).isLt
    have hle : (s.readReg64 (.gpr rn)).toNat / (s.readReg64 (.gpr rm)).toNat ≤ (s.readReg64 (.gpr rn)).toNat :=
      Nat.div_le_self _ _
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, hb, Bool.false_eq_true, ↓reduceIte, hdiv,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_madd (prog : Arm64.Program) (s : Arm64.State)
    (rd rn rm : BitVec 5) (hrd : rd ≠ 31#5) :
    let s' := prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate = s.pstate ∧
    s'.readReg64 (.gpr rd) = s.readReg64 .xzr + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm) ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.dataProc3 .W64 .MADD (.gpr rd) (.gpr rn) (.gpr rm) .xzr) s =
      (s.writeReg64 (.gpr rd)
        (s.readReg64 .xzr + s.readReg64 (.gpr rn) * s.readReg64 (.gpr rm))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3, Arm64.State.writeReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

theorem step_cbnz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 true (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + 4#64 else s.pc + off) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 true (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i18 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

theorem codeLoaded_write64_outside {prog : Arm64.Program} {mem : Arm64.Memory}
    {base : BitVec 64} {len : Nat}
    (hcl : prog.CodeLoaded mem) (hbase : prog.base = base) (hlen : prog.code.length = len)
    (a : Nat) (v : BitVec 64) (hfit : Fits a 8)
    (hapart : ∀ p, Within a 8 p → ¬Within base.toNat len p) :
    prog.CodeLoaded (mem.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hcl ⊢
  rcases hcl with ⟨hb, hn, hbytes⟩
  refine ⟨hb, hn, fun i hi => ?_⟩
  have hnot : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw; apply hapart _ hw; unfold Within
    have hlen_lt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [← hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hlen_lt]
    rw [hlen] at hi; exact ⟨Nat.le_add_right _ _, by omega⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨by rw [read8_write64_outside mem a hfit v _ hnot, hr],
    by rw [perm_write64, hp], isLazyFree_write64_false _ _ _ _ hl⟩

end Lantern.Proofs.ARM64.GloasConsolidation
