import LanternReference.Xor
import LanternModels.ARM64.lantern_xorImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence, public-trace non-interference,
and non-vacuity proofs for `lantern_xor` (`phase0`..`gloas` × `mainnet`/`minimal`,
12 words / 48 bytes).
-/
namespace Lantern.Proofs.ARM64.lantern_xor

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_xor
open Lantern.Reference
open Lantern.Reference.Xor
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.Xor.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private abbrev i0  : Arm64.Instr := .ldp .W64 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 0#5) 0#64)
private abbrev i1  : Arm64.Instr := .ldp .W64 false (.gpr 5#5) (.gpr 6#5) (.Offset (.gpr 1#5) 0#64)
private abbrev i2  : Arm64.Instr := .logicalShift .W64 .EOR (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
private abbrev i3  : Arm64.Instr := .logicalShift .W64 .EOR (.gpr 4#5) (.gpr 4#5) (.gpr 6#5) .LSL 0
private abbrev i4  : Arm64.Instr := .stp .W64 (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 2#5) 0#64)
private abbrev i5  : Arm64.Instr := .ldp .W64 false (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 0#5) 16#64)
private abbrev i6  : Arm64.Instr := .ldp .W64 false (.gpr 5#5) (.gpr 6#5) (.Offset (.gpr 1#5) 16#64)
private abbrev i7  : Arm64.Instr := .logicalShift .W64 .EOR (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
private abbrev i8  : Arm64.Instr := .logicalShift .W64 .EOR (.gpr 4#5) (.gpr 4#5) (.gpr 6#5) .LSL 0
private abbrev i9  : Arm64.Instr := .stp .W64 (.gpr 3#5) (.gpr 4#5) (.Offset (.gpr 2#5) 16#64)
private abbrev i10 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private abbrev i11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : Arm64.decode words0[0]  = some i0  := by decide
private theorem dec1  : Arm64.decode words0[1]  = some i1  := by decide
private theorem dec2  : Arm64.decode words0[2]  = some i2  := by decide
private theorem dec3  : Arm64.decode words0[3]  = some i3  := by decide
private theorem dec4  : Arm64.decode words0[4]  = some i4  := by decide
private theorem dec5  : Arm64.decode words0[5]  = some i5  := by decide
private theorem dec6  : Arm64.decode words0[6]  = some i6  := by decide
private theorem dec7  : Arm64.decode words0[7]  = some i7  := by decide
private theorem dec8  : Arm64.decode words0[8]  = some i8  := by decide
private theorem dec9  : Arm64.decode words0[9]  = some i9  := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private theorem words0_size : words0.size = 12 := by decide

/-! ## 64-bit Byte Extraction & Permission Helpers -/

private theorem read64_byte (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    (m.read64 (addr a)).extractLsb' (8 * j) 8 = m.read8 (addr (a + j)) := by
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  simp only [Arm64.Memory.read64]
  have h01234567 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h01234567 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)
  · rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | rfl | (rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]) | (rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]))
    try (congr 1; omega)

private theorem xor64_extractLsb' (x y : BitVec 64) (j : Nat) :
    (x ^^^ y).extractLsb' (8 * j) 8 = x.extractLsb' (8 * j) 8 ^^^ y.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  simp

private theorem read64_eq_of_mem (m1 m2 : Arm64.Memory) (a : Nat) (hfit : Fits a 8)
    (heq : ∀ j < 8, m1.read8 (addr (a + j)) = m2.read8 (addr (a + j))) :
    m1.read64 (addr a) = m2.read64 (addr a) := by
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  simp only [Arm64.Memory.read64,
    ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
    heq 0 (by omega), heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
    heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega)]

private theorem canRead8_within {m : Arm64.Memory} {base len off : Nat}
    (hfit : Fits base len) (hoff : off + 8 ≤ len)
    (hperm : ∀ p, Within base len p → m.canRead p 1 = true) :
    m.canRead (addr (base + off)) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact hperm _ (addr_within_sub hfit hoff hj)

private theorem canWrite8_within {m : Arm64.Memory} {base len off : Nat}
    (hfit : Fits base len) (hoff : off + 8 ≤ len)
    (hperm : ∀ p, Within base len p → m.canRead p 1 = true ∧ m.canWrite p 1 = true) :
    m.canWrite (addr (base + off)) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact (hperm _ (addr_within_sub hfit hoff hj)).2

/-! ## Step Lemmas -/

private theorem step_ldp_offset (prog : Arm64.Program) (s : Arm64.State) (rt1 rt2 rn : BitVec 5) (off : BitVec 64)
    (hrt1 : rt1 ≠ 31#5) (hrt2 : rt2 ≠ 31#5) (hne12 : rt1 ≠ rt2)
    (_hrn : rn ≠ 31#5)
    (hrun : s.status = .Running)
    (hcr1 : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcr2 : s.mem.canRead ((s.readReg64 (.gpr rn) + off) + 8#64) 8 = true) :
    let ea := s.readReg64 (.gpr rn) + off
    let s' := prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s
    s'.status = .Running ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr rt1) = s.mem.read64 ea ∧
    s'.readReg64 (.gpr rt2) = s.mem.read64 (ea + 8#64) ∧
    (∀ r, r ≠ rt1 → r ≠ rt2 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hread1 : s.mem.readSized .X64 false (s.readReg64 (.gpr rn) + off) =
      s.mem.read64 (s.readReg64 (.gpr rn) + off) := rfl
  have hread2 : s.mem.readSized .X64 false ((s.readReg64 (.gpr rn) + off) + 8#64) =
      s.mem.read64 ((s.readReg64 (.gpr rn) + off) + 8#64) := rfl
  have heq : prog.evalInst (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      ((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.readReg64 (.gpr rn) + off))).writeReg64 (.gpr rt2)
        (s.mem.read64 ((s.readReg64 (.gpr rn) + off) + 8#64))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdp, evalAddrMode, MemWidth.bytes]
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcr1, hcr2, Bool.and_self,
      hread1, hread2, State.writeReg]
  rw [heq]
  refine ⟨by simp [State.advancePC, State.writeReg64, hrun], rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change ((s.writeReg64 (.gpr rt1) _).writeReg64 (.gpr rt2) _).readReg64 (.gpr rt1) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hne12, writeReg64_readReg64_same _ _ hrt1]
  · change ((s.writeReg64 (.gpr rt1) _).writeReg64 (.gpr rt2) _).readReg64 (.gpr rt2) = _
    exact writeReg64_readReg64_same _ _ hrt2 _
  · intro r hr1 hr2
    change ((s.writeReg64 (.gpr rt1) _).writeReg64 (.gpr rt2) _).readReg64 (.gpr r) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hr2, writeReg64_readReg64_diff _ _ _ _ hr1]

private theorem step_eor (prog : Arm64.Program) (s : Arm64.State) (rd rn rm : BitVec 5)
    (hrd : rd ≠ 31#5) (hrun : s.status = .Running) :
    let s' := prog.evalInst (.logicalShift .W64 .EOR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s
    s'.status = .Running ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr rd) = s.readReg64 (.gpr rn) ^^^ s.readReg64 (.gpr rm) ∧
    (∀ r, r ≠ rd → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have heq : prog.evalInst (.logicalShift .W64 .EOR (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) ^^^ s.readReg64 (.gpr rm))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical,
      State.writeReg]
    simp [shiftVal, State.readReg, shift64]
  rw [heq]
  refine ⟨by simp [State.advancePC, State.writeReg64, hrun], rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr rd) = _
    exact writeReg64_readReg64_same _ _ hrd _
  · intro r hr
    change (s.writeReg64 (.gpr rd) _).readReg64 (.gpr r) = _
    exact writeReg64_readReg64_diff _ _ _ _ hr

private theorem step_stp_offset (prog : Arm64.Program) (s : Arm64.State) (rt1 rt2 rn : BitVec 5) (off : BitVec 64)
    (_hrn : rn ≠ 31#5) (hrun : s.status = .Running)
    (hcw1 : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true)
    (hcw2 : s.mem.canWrite ((s.readReg64 (.gpr rn) + off) + 8#64) 8 = true) :
    let ea := s.readReg64 (.gpr rn) + off
    let s' := prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s
    s'.status = .Running ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4#64 ∧
    s'.mem = (s.mem.write64 ea (s.readReg64 (.gpr rt1))).write64 (ea + 8#64) (s.readReg64 (.gpr rt2)) ∧
    (∀ r, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hwrite1 : ∀ (mem : Arm64.Memory) (v : BitVec 64), mem.writeSized .X64 (s.readReg64 (.gpr rn) + off) v =
      mem.write64 (s.readReg64 (.gpr rn) + off) v := fun _ _ => rfl
  have hwrite2 : ∀ (mem : Arm64.Memory) (v : BitVec 64), mem.writeSized .X64 ((s.readReg64 (.gpr rn) + off) + 8#64) v =
      mem.write64 ((s.readReg64 (.gpr rn) + off) + 8#64) v := fun _ _ => rfl
  have heq : prog.evalInst (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) off)) s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt1))).write64
        ((s.readReg64 (.gpr rn) + off) + 8#64) (s.readReg64 (.gpr rt2)))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, execStp, evalAddrMode, MemWidth.bytes]
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw1, hcw2, Bool.and_self,
      hwrite1, hwrite2]
  rw [heq]
  exact ⟨by simp [State.advancePC, State.setMem, hrun], rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_movz_0 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running) :
    let s' := prog.evalInst i10 s
    s'.status = .Running ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ r, r ≠ 0#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have himm : BitVec.zeroExtend 64 0#16 <<< 0 = 0#64 := by decide
  have heq : prog.evalInst i10 s = (s.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i10, execMoveWide, State.writeReg]
    rw [himm]
  rw [heq]
  refine ⟨by simp [State.advancePC, State.writeReg64, hrun], rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
    exact writeReg64_readReg64_same _ 0#5 (by decide) _
  · intro r hr
    change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr r) = _
    exact writeReg64_readReg64_diff _ 0#5 r _ hr

private theorem step_ret30 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running) :
    let s' := prog.evalInst i11 s
    s'.status = .Running ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.pc = s.readReg64 (.gpr 30#5) ∧
    (∀ r, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have heq : prog.evalInst i11 s = s.setPC (s.readReg64 (.gpr 30#5)) := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i11]
  rw [heq]
  exact ⟨by simp [State.setPC, hrun], rfl, rfl, rfl, fun _ => rfl⟩

/-! ## Main Simulation Theorem -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      ((project e f evs).reads =
        ((List.range 8).map (fun j => addr a.bytes_1 + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_1 + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr a.bytes_2 + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_2 + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_1 + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_1 + 24) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_2 + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_2 + 24) + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
       (project e f evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter
          (fun p => !decide (stack e p) && !decide (image e p)) ∧
       (project e f evs).calls = [] ∧
       (project e f evs).effects = [] ∧
       (project e f evs).steps = 12) := by
  rcases hfix with ⟨hprog, htext, hmkev, hentry⟩
  have hload0 : e.prog.CodeLoaded e.state.mem := hadm.loaded
  have hpc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by rw [hadm.pc, hentry]
  have hpc_add : ∀ k n : Nat,
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    intro k n; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.bytes_1 := by
    simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.bytes_2 := by
    simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, argReg] using hadm.argRegs 2 (by simp [argsList])
  rcases hent with ⟨_hb1a, hb1fit, _hb2a, hb2fit, _houta, houtfit, houtap1, houtap2⟩
  have hfit_b1_0  : Fits a.bytes_1 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b1_8  : Fits (a.bytes_1 + 8) 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b1_16 : Fits (a.bytes_1 + 16) 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b1_24 : Fits (a.bytes_1 + 24) 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b2_0  : Fits a.bytes_2 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_b2_8  : Fits (a.bytes_2 + 8) 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_b2_16 : Fits (a.bytes_2 + 16) 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_b2_24 : Fits (a.bytes_2 + 24) 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_out_0  : Fits a.out 8 := by unfold Fits at houtfit ⊢; omega
  have hfit_out_8  : Fits (a.out + 8) 8 := by unfold Fits at houtfit ⊢; omega
  have hfit_out_16 : Fits (a.out + 16) 8 := by unfold Fits at houtfit ⊢; omega
  have hfit_out_24 : Fits (a.out + 24) 8 := by unfold Fits at houtfit ⊢; omega
  have had_b1_8  : addr a.bytes_1 + 8#64 = addr (a.bytes_1 + 8) := addr_add_nat a.bytes_1 8 (by unfold Fits at hb1fit; omega)
  have had_b1_16 : addr a.bytes_1 + 16#64 = addr (a.bytes_1 + 16) := addr_add_nat a.bytes_1 16 (by unfold Fits at hb1fit; omega)
  have had_b1_24 : addr (a.bytes_1 + 16) + 8#64 = addr (a.bytes_1 + 24) := addr_add_nat (a.bytes_1 + 16) 8 (by unfold Fits at hb1fit; omega)
  have had_b2_8  : addr a.bytes_2 + 8#64 = addr (a.bytes_2 + 8) := addr_add_nat a.bytes_2 8 (by unfold Fits at hb2fit; omega)
  have had_b2_16 : addr a.bytes_2 + 16#64 = addr (a.bytes_2 + 16) := addr_add_nat a.bytes_2 16 (by unfold Fits at hb2fit; omega)
  have had_b2_24 : addr (a.bytes_2 + 16) + 8#64 = addr (a.bytes_2 + 24) := addr_add_nat (a.bytes_2 + 16) 8 (by unfold Fits at hb2fit; omega)
  have had_out_8  : addr a.out + 8#64 = addr (a.out + 8) := addr_add_nat a.out 8 (by unfold Fits at houtfit; omega)
  have had_out_16 : addr a.out + 16#64 = addr (a.out + 16) := addr_add_nat a.out 16 (by unfold Fits at houtfit; omega)
  have had_out_24 : addr (a.out + 16) + 8#64 = addr (a.out + 24) := addr_add_nat (a.out + 16) 8 (by unfold Fits at houtfit; omega)
  have hrb1 : ∀ p, Within a.bytes_1 32 p → e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inl hp)
  have hrb2 : ∀ p, Within a.bytes_2 32 p → e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (Or.inr hp)
  -- Step 0: i0 (ldp x3, x4, [x0])
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hprog, hpc0, ← dec0]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload0) ⟨0, by decide⟩
  have hcr0a : e.state.mem.canRead (e.state.readReg64 (.gpr 0#5) + 0#64) 8 = true := by
    rw [hx0, BitVec.add_zero]; exact canRead8_within hb1fit (off := 0) (by omega) hrb1
  have hcr0b : e.state.mem.canRead ((e.state.readReg64 (.gpr 0#5) + 0#64) + 8#64) 8 = true := by
    rw [hx0, BitVec.add_zero, had_b1_8]; exact canRead8_within hb1fit (off := 8) (by omega) hrb1
  obtain ⟨hst1, hmem1, hsp1, hpc1, hx3_1, hx4_1, hreg1⟩ :=
    step_ldp_offset e.prog e.state 3#5 4#5 0#5 0#64 (by decide) (by decide) (by decide) (by decide)
      hadm.running hcr0a hcr0b
  let s1 := e.prog.evalInst i0 e.state
  have hpc1' : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    change (e.prog.evalInst i0 e.state).pc = _; rw [hpc1, hpc0, hpc_add]
  have hx3_1' : s1.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr a.bytes_1) := by
    change (e.prog.evalInst i0 e.state).readReg64 (.gpr 3#5) = _; rw [hx3_1, hx0, BitVec.add_zero]
  have hx4_1' : s1.readReg64 (.gpr 4#5) = e.state.mem.read64 (addr (a.bytes_1 + 8)) := by
    change (e.prog.evalInst i0 e.state).readReg64 (.gpr 4#5) = _; rw [hx4_1, hx0, BitVec.add_zero, had_b1_8]
  -- Step 1: i1 (ldp x5, x6, [x1])
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hprog, hpc1', ← dec1]
    exact fetch_word_at e.base words0 s1.mem (by rw [hmem1]; exact hprog ▸ hload0) ⟨1, by decide⟩
  have hcr1a : s1.mem.canRead (s1.readReg64 (.gpr 1#5) + 0#64) 8 = true := by
    rw [hmem1, hreg1 1#5 (by decide) (by decide), hx1, BitVec.add_zero]
    exact canRead8_within hb2fit (off := 0) (by omega) hrb2
  have hcr1b : s1.mem.canRead ((s1.readReg64 (.gpr 1#5) + 0#64) + 8#64) 8 = true := by
    rw [hmem1, hreg1 1#5 (by decide) (by decide), hx1, BitVec.add_zero, had_b2_8]
    exact canRead8_within hb2fit (off := 8) (by omega) hrb2
  obtain ⟨hst2, hmem2, hsp2, hpc2, hx5_2, hx6_2, hreg2⟩ :=
    step_ldp_offset e.prog s1 5#5 6#5 1#5 0#64 (by decide) (by decide) (by decide) (by decide)
      hst1 hcr1a hcr1b
  let s2 := e.prog.evalInst i1 s1
  have hpc2' : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    change (e.prog.evalInst i1 s1).pc = _; rw [hpc2, hpc1', hpc_add]
  have hx5_2' : s2.readReg64 (.gpr 5#5) = e.state.mem.read64 (addr a.bytes_2) := by
    change (e.prog.evalInst i1 s1).readReg64 (.gpr 5#5) = _
    rw [hx5_2, hmem1, hreg1 1#5 (by decide) (by decide), hx1, BitVec.add_zero]
  have hx6_2' : s2.readReg64 (.gpr 6#5) = e.state.mem.read64 (addr (a.bytes_2 + 8)) := by
    change (e.prog.evalInst i1 s1).readReg64 (.gpr 6#5) = _
    rw [hx6_2, hmem1, hreg1 1#5 (by decide) (by decide), hx1, BitVec.add_zero, had_b2_8]
  -- Step 2: i2 (eor x3, x3, x5)
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hprog, hpc2', ← dec2]
    exact fetch_word_at e.base words0 s2.mem (by rw [hmem2, hmem1]; exact hprog ▸ hload0) ⟨2, by decide⟩
  obtain ⟨hst3, hmem3, hsp3, hpc3, hx3_3, hreg3⟩ := step_eor e.prog s2 3#5 3#5 5#5 (by decide) hst2
  let s3 := e.prog.evalInst i2 s2
  have hpc3' : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    change (e.prog.evalInst i2 s2).pc = _; rw [hpc3, hpc2', hpc_add]
  have hx3_3' : s3.readReg64 (.gpr 3#5) =
      e.state.mem.read64 (addr a.bytes_1) ^^^ e.state.mem.read64 (addr a.bytes_2) := by
    change (e.prog.evalInst i2 s2).readReg64 (.gpr 3#5) = _
    rw [hx3_3, hreg2 3#5 (by decide) (by decide), hx3_1', hx5_2']
  -- Step 3: i3 (eor x4, x4, x6)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hprog, hpc3', ← dec3]
    exact fetch_word_at e.base words0 s3.mem (by rw [hmem3, hmem2, hmem1]; exact hprog ▸ hload0) ⟨3, by decide⟩
  obtain ⟨hst4, hmem4, hsp4, hpc4, hx4_4, hreg4⟩ := step_eor e.prog s3 4#5 4#5 6#5 (by decide) hst3
  let s4 := e.prog.evalInst i3 s3
  have hpc4' : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
    change (e.prog.evalInst i3 s3).pc = _; rw [hpc4, hpc3', hpc_add]
  have hmem4_eq : s4.mem = e.state.mem := hmem4.trans (hmem3.trans (hmem2.trans hmem1))
  have hx4_4' : s4.readReg64 (.gpr 4#5) =
      e.state.mem.read64 (addr (a.bytes_1 + 8)) ^^^ e.state.mem.read64 (addr (a.bytes_2 + 8)) := by
    change (e.prog.evalInst i3 s3).readReg64 (.gpr 4#5) = _
    rw [hx4_4, hreg3 4#5 (by decide), hreg2 4#5 (by decide) (by decide), hx4_1',
      hreg3 6#5 (by decide), hx6_2']
  have hx3_4' : s4.readReg64 (.gpr 3#5) =
      e.state.mem.read64 (addr a.bytes_1) ^^^ e.state.mem.read64 (addr a.bytes_2) := by
    rw [hreg4 3#5 (by decide), hx3_3']
  -- Step 4: i4 (stp x3, x4, [x2])
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hprog, hpc4', ← dec4]
    exact fetch_word_at e.base words0 s4.mem (by rw [hmem4_eq]; exact hprog ▸ hload0) ⟨4, by decide⟩
  have hx2_4 : s4.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hreg4 2#5 (by decide), hreg3 2#5 (by decide), hreg2 2#5 (by decide) (by decide),
      hreg1 2#5 (by decide) (by decide), hx2]
  have hcw4a : s4.mem.canWrite (s4.readReg64 (.gpr 2#5) + 0#64) 8 = true := by
    rw [hmem4_eq, hx2_4, BitVec.add_zero]; exact canWrite8_within houtfit (off := 0) (by omega) hadm.writePerm
  have hcw4b : s4.mem.canWrite ((s4.readReg64 (.gpr 2#5) + 0#64) + 8#64) 8 = true := by
    rw [hmem4_eq, hx2_4, BitVec.add_zero, had_out_8]; exact canWrite8_within houtfit (off := 8) (by omega) hadm.writePerm
  obtain ⟨hst5, hsp5, hpc5, hmem5, hreg5⟩ := step_stp_offset e.prog s4 3#5 4#5 2#5 0#64 (by decide) hst4 hcw4a hcw4b
  let s5 := e.prog.evalInst i4 s4
  have hpc5' : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
    change (e.prog.evalInst i4 s4).pc = _; rw [hpc5, hpc4', hpc_add]
  have hmem5_eq : s5.mem =
      (e.state.mem.write64 (addr a.out) (s4.readReg64 (.gpr 3#5))).write64
        (addr (a.out + 8)) (s4.readReg64 (.gpr 4#5)) := by
    change (e.prog.evalInst i4 s4).mem = _
    rw [hmem5, hmem4_eq, hx2_4, BitVec.add_zero, had_out_8]
  have hmem5_out : ∀ p, ¬Within a.out 16 p → s5.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    have hp0 : ¬Within a.out 8 p := fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩
    have hp8 : ¬Within (a.out + 8) 8 p := fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩
    rw [hmem5_eq, read8_write64_outside _ (a.out + 8) hfit_out_8 _ p hp8,
      read8_write64_outside _ a.out hfit_out_0 _ p hp0]
  have hmem5_perm : ∀ p, s5.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hmem5_eq, perm_write64, perm_write64]
  have hmem5_lazy : ∀ p, e.state.mem.isLazyFree p = false → s5.mem.isLazyFree p = false := by
    intro p hp; rw [hmem5_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hmem5_canRead : ∀ p, e.state.mem.canRead p 1 = true → s5.mem.canRead p 1 = true := by
    intro p hp
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true, Bool.and_true] at hp ⊢
    exact ⟨by rw [hmem5_perm]; exact hp.1, by simp [hmem5_lazy p (by simpa using hp.2)]⟩
  have hmem5_canWrite : ∀ p, e.state.mem.canWrite p 1 = true → s5.mem.canWrite p 1 = true := by
    intro p hp
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hp ⊢
    rw [hmem5_perm]; exact hp
  have hload5 : e.prog.CodeLoaded s5.mem := by
    rw [hprog, Arm64.Program.CodeLoaded] at hload0 ⊢
    rcases hload0 with ⟨hal, hlen, hbytes⟩
    refine ⟨hal, hlen, fun i hi => ?_⟩
    have hnotw : ¬Within a.out 16 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hw32 : Within a.out 32 (e.base + BitVec.ofNat 64 i) := ⟨hw.1, Nat.lt_trans hw.2 (by omega)⟩
      have himg : Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i) := by
        have hlen' : (Arm64.Program.ofWords e.base words0.toList).code.length = 4 * words0.size := by
          simpa [Array.length_toList] using ofWords_code_length e.base words0.toList
        rw [htext, ← hlen']
        unfold Within
        have hi64 : i < 2 ^ 64 := by omega
        have hfit : e.base.toNat + (Arm64.Program.ofWords e.base words0.toList).code.length ≤ 2 ^ 64 := hlen
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
        omega
      exact hadm.dataApart _ hw32 himg
    have hnotw' : ¬Within a.out 16 ((Arm64.Program.ofWords e.base words0.toList).base + BitVec.ofNat 64 i) := hnotw
    obtain ⟨hb, hp, hl⟩ := hbytes i hi
    exact ⟨by rw [hmem5_out _ hnotw']; exact hb, by rw [hmem5_perm]; exact hp, hmem5_lazy _ hl⟩
  have hmem5_in0 : ∀ j, j < 8 →
      s5.mem.read8 (addr (a.out + j)) = m (addr (a.bytes_1 + j)) ^^^ m (addr (a.bytes_2 + j)) := by
    intro j hj
    have hnw8 : ¬Within (a.out + 8) 8 (addr (a.out + j)) := by
      intro ⟨h1, _⟩
      simp only [addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)] at h1
      omega
    rw [hmem5_eq, read8_write64_outside _ (a.out + 8) hfit_out_8 _ _ hnw8,
      read8_write64_byte _ a.out hfit_out_0 _ j hj, hx3_4', xor64_extractLsb',
      read64_byte _ _ hfit_b1_0 j hj, read64_byte _ _ hfit_b2_0 j hj,
      hadm.memory, hadm.memory]
  have hmem5_in8 : ∀ j, j < 8 →
      s5.mem.read8 (addr (a.out + 8 + j)) = m (addr (a.bytes_1 + 8 + j)) ^^^ m (addr (a.bytes_2 + 8 + j)) := by
    intro j hj
    rw [hmem5_eq, read8_write64_byte _ (a.out + 8) hfit_out_8 _ j hj, hx4_4', xor64_extractLsb',
      read64_byte _ _ hfit_b1_8 j hj, read64_byte _ _ hfit_b2_8 j hj,
      hadm.memory, hadm.memory]
  -- Step 5: i5 (ldp x3, x4, [x0, #16])
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hprog, hpc5', ← dec5]
    exact fetch_word_at e.base words0 s5.mem (hprog ▸ hload5) ⟨5, by decide⟩
  have hx0_5 : s5.readReg64 (.gpr 0#5) = addr a.bytes_1 := by
    rw [hreg5, hreg4 0#5 (by decide), hreg3 0#5 (by decide), hreg2 0#5 (by decide) (by decide),
      hreg1 0#5 (by decide) (by decide), hx0]
  have hcr5a : s5.mem.canRead (s5.readReg64 (.gpr 0#5) + 16#64) 8 = true := by
    rw [hx0_5, had_b1_16]
    exact canRead8_within hb1fit (off := 16) (by omega) fun p hp => hmem5_canRead p (hrb1 p hp)
  have hcr5b : s5.mem.canRead ((s5.readReg64 (.gpr 0#5) + 16#64) + 8#64) 8 = true := by
    rw [hx0_5, had_b1_16, had_b1_24]
    exact canRead8_within hb1fit (off := 24) (by omega) fun p hp => hmem5_canRead p (hrb1 p hp)
  obtain ⟨hst6, hmem6, hsp6, hpc6, hx3_6, hx4_6, hreg6⟩ :=
    step_ldp_offset e.prog s5 3#5 4#5 0#5 16#64 (by decide) (by decide) (by decide) (by decide)
      hst5 hcr5a hcr5b
  let s6 := e.prog.evalInst i5 s5
  have hpc6' : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
    change (e.prog.evalInst i5 s5).pc = _; rw [hpc6, hpc5', hpc_add]
  have hmem5_b1 : ∀ k, 16 ≤ k → k < 32 → s5.mem.read8 (addr (a.bytes_1 + k)) = e.state.mem.read8 (addr (a.bytes_1 + k)) := by
    intro k hk16 hk32
    have hnw : ¬Within a.out 16 (addr (a.bytes_1 + k)) := by
      intro ⟨h1, h2⟩
      have ha : (addr (a.bytes_1 + k)).toNat = a.bytes_1 + k := by
        have hlt : a.bytes_1 + k < 2 ^ 64 := by unfold Fits at hb1fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [ha] at h1 h2; rcases houtap1 with h | h <;> omega
    exact hmem5_out _ hnw
  have hx3_6' : s6.readReg64 (.gpr 3#5) = e.state.mem.read64 (addr (a.bytes_1 + 16)) := by
    change (e.prog.evalInst i5 s5).readReg64 (.gpr 3#5) = _
    rw [hx3_6, hx0_5, had_b1_16]
    exact read64_eq_of_mem s5.mem e.state.mem (a.bytes_1 + 16) hfit_b1_16 fun j hj =>
      by rw [Nat.add_assoc]; exact hmem5_b1 (16 + j) (by omega) (by omega)
  have hx4_6' : s6.readReg64 (.gpr 4#5) = e.state.mem.read64 (addr (a.bytes_1 + 24)) := by
    change (e.prog.evalInst i5 s5).readReg64 (.gpr 4#5) = _
    rw [hx4_6, hx0_5, had_b1_16, had_b1_24]
    exact read64_eq_of_mem s5.mem e.state.mem (a.bytes_1 + 24) hfit_b1_24 fun j hj =>
      by rw [Nat.add_assoc]; exact hmem5_b1 (24 + j) (by omega) (by omega)
  -- Step 6: i6 (ldp x5, x6, [x1, #16])
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hprog, hpc6', ← dec6]
    exact fetch_word_at e.base words0 s6.mem (by rw [hmem6]; exact hprog ▸ hload5) ⟨6, by decide⟩
  have hx1_6 : s6.readReg64 (.gpr 1#5) = addr a.bytes_2 := by
    rw [hreg6 1#5 (by decide) (by decide), hreg5, hreg4 1#5 (by decide), hreg3 1#5 (by decide),
      hreg2 1#5 (by decide) (by decide), hreg1 1#5 (by decide) (by decide), hx1]
  have hcr6a : s6.mem.canRead (s6.readReg64 (.gpr 1#5) + 16#64) 8 = true := by
    rw [hmem6, hx1_6, had_b2_16]
    exact canRead8_within hb2fit (off := 16) (by omega) fun p hp => hmem5_canRead p (hrb2 p hp)
  have hcr6b : s6.mem.canRead ((s6.readReg64 (.gpr 1#5) + 16#64) + 8#64) 8 = true := by
    rw [hmem6, hx1_6, had_b2_16, had_b2_24]
    exact canRead8_within hb2fit (off := 24) (by omega) fun p hp => hmem5_canRead p (hrb2 p hp)
  obtain ⟨hst7, hmem7, hsp7, hpc7, hx5_7, hx6_7, hreg7⟩ :=
    step_ldp_offset e.prog s6 5#5 6#5 1#5 16#64 (by decide) (by decide) (by decide) (by decide)
      hst6 hcr6a hcr6b
  let s7 := e.prog.evalInst i6 s6
  have hpc7' : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
    change (e.prog.evalInst i6 s6).pc = _; rw [hpc7, hpc6', hpc_add]
  have hmem5_b2 : ∀ k, 16 ≤ k → k < 32 → s5.mem.read8 (addr (a.bytes_2 + k)) = e.state.mem.read8 (addr (a.bytes_2 + k)) := by
    intro k hk16 hk32
    have hnw : ¬Within a.out 16 (addr (a.bytes_2 + k)) := by
      intro ⟨h1, h2⟩
      have ha : (addr (a.bytes_2 + k)).toNat = a.bytes_2 + k := by
        have hlt : a.bytes_2 + k < 2 ^ 64 := by unfold Fits at hb2fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [ha] at h1 h2; rcases houtap2 with h | h <;> omega
    exact hmem5_out _ hnw
  have hx5_7' : s7.readReg64 (.gpr 5#5) = e.state.mem.read64 (addr (a.bytes_2 + 16)) := by
    change (e.prog.evalInst i6 s6).readReg64 (.gpr 5#5) = _
    rw [hx5_7, hmem6, hx1_6, had_b2_16]
    exact read64_eq_of_mem s5.mem e.state.mem (a.bytes_2 + 16) hfit_b2_16 fun j hj =>
      by rw [Nat.add_assoc]; exact hmem5_b2 (16 + j) (by omega) (by omega)
  have hx6_7' : s7.readReg64 (.gpr 6#5) = e.state.mem.read64 (addr (a.bytes_2 + 24)) := by
    change (e.prog.evalInst i6 s6).readReg64 (.gpr 6#5) = _
    rw [hx6_7, hmem6, hx1_6, had_b2_16, had_b2_24]
    exact read64_eq_of_mem s5.mem e.state.mem (a.bytes_2 + 24) hfit_b2_24 fun j hj =>
      by rw [Nat.add_assoc]; exact hmem5_b2 (24 + j) (by omega) (by omega)
  -- Step 7: i7 (eor x3, x3, x5)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hprog, hpc7', ← dec7]
    exact fetch_word_at e.base words0 s7.mem (by rw [hmem7, hmem6]; exact hprog ▸ hload5) ⟨7, by decide⟩
  obtain ⟨hst8, hmem8, hsp8, hpc8, hx3_8, hreg8⟩ := step_eor e.prog s7 3#5 3#5 5#5 (by decide) hst7
  let s8 := e.prog.evalInst i7 s7
  have hpc8' : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
    change (e.prog.evalInst i7 s7).pc = _; rw [hpc8, hpc7', hpc_add]
  have hx3_8' : s8.readReg64 (.gpr 3#5) =
      e.state.mem.read64 (addr (a.bytes_1 + 16)) ^^^ e.state.mem.read64 (addr (a.bytes_2 + 16)) := by
    change (e.prog.evalInst i7 s7).readReg64 (.gpr 3#5) = _
    rw [hx3_8, hreg7 3#5 (by decide) (by decide), hx3_6', hx5_7']
  -- Step 8: i8 (eor x4, x4, x6)
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hprog, hpc8', ← dec8]
    exact fetch_word_at e.base words0 s8.mem (by rw [hmem8, hmem7, hmem6]; exact hprog ▸ hload5) ⟨8, by decide⟩
  obtain ⟨hst9, hmem9, hsp9, hpc9, hx4_9, hreg9⟩ := step_eor e.prog s8 4#5 4#5 6#5 (by decide) hst8
  let s9 := e.prog.evalInst i8 s8
  have hpc9' : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
    change (e.prog.evalInst i8 s8).pc = _; rw [hpc9, hpc8', hpc_add]
  have hmem9_eq : s9.mem = s5.mem := hmem9.trans (hmem8.trans (hmem7.trans hmem6))
  have hx4_9' : s9.readReg64 (.gpr 4#5) =
      e.state.mem.read64 (addr (a.bytes_1 + 24)) ^^^ e.state.mem.read64 (addr (a.bytes_2 + 24)) := by
    change (e.prog.evalInst i8 s8).readReg64 (.gpr 4#5) = _
    rw [hx4_9, hreg8 4#5 (by decide), hreg7 4#5 (by decide) (by decide), hx4_6',
      hreg8 6#5 (by decide), hx6_7']
  have hx3_9' : s9.readReg64 (.gpr 3#5) =
      e.state.mem.read64 (addr (a.bytes_1 + 16)) ^^^ e.state.mem.read64 (addr (a.bytes_2 + 16)) := by
    rw [hreg9 3#5 (by decide), hx3_8']
  -- Step 9: i9 (stp x3, x4, [x2, #16])
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hprog, hpc9', ← dec9]
    exact fetch_word_at e.base words0 s9.mem (by rw [hmem9_eq]; exact hprog ▸ hload5) ⟨9, by decide⟩
  have hx2_9 : s9.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hreg9 2#5 (by decide), hreg8 2#5 (by decide), hreg7 2#5 (by decide) (by decide),
      hreg6 2#5 (by decide) (by decide), hreg5, hx2_4]
  have hcw9a : s9.mem.canWrite (s9.readReg64 (.gpr 2#5) + 16#64) 8 = true := by
    rw [hmem9_eq, hx2_9, had_out_16]
    exact canWrite8_within houtfit (off := 16) (by omega) fun p hp =>
      ⟨hmem5_canRead p (hadm.writePerm p hp).1, hmem5_canWrite p (hadm.writePerm p hp).2⟩
  have hcw9b : s9.mem.canWrite ((s9.readReg64 (.gpr 2#5) + 16#64) + 8#64) 8 = true := by
    rw [hmem9_eq, hx2_9, had_out_16, had_out_24]
    exact canWrite8_within houtfit (off := 24) (by omega) fun p hp =>
      ⟨hmem5_canRead p (hadm.writePerm p hp).1, hmem5_canWrite p (hadm.writePerm p hp).2⟩
  obtain ⟨hst10, hsp10, hpc10, hmem10, hreg10⟩ := step_stp_offset e.prog s9 3#5 4#5 2#5 16#64 (by decide) hst9 hcw9a hcw9b
  let s10 := e.prog.evalInst i9 s9
  have hpc10' : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    change (e.prog.evalInst i9 s9).pc = _; rw [hpc10, hpc9', hpc_add]
  have hmem10_eq : s10.mem =
      (s5.mem.write64 (addr (a.out + 16)) (s9.readReg64 (.gpr 3#5))).write64
        (addr (a.out + 24)) (s9.readReg64 (.gpr 4#5)) := by
    change (e.prog.evalInst i9 s9).mem = _
    rw [hmem10, hmem9_eq, hx2_9, had_out_16, had_out_24]
  have hmem10_out16 : ∀ p, ¬Within (a.out + 16) 16 p → s10.mem.read8 p = s5.mem.read8 p := by
    intro p hp
    have hp16 : ¬Within (a.out + 16) 8 p := fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩
    have hp24 : ¬Within (a.out + 24) 8 p := fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩
    rw [hmem10_eq, read8_write64_outside _ (a.out + 24) hfit_out_24 _ p hp24,
      read8_write64_outside _ (a.out + 16) hfit_out_16 _ p hp16]
  have hmem10_out32 : ∀ p, ¬Within a.out 32 p → s10.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    have hp0 : ¬Within a.out 16 p := fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩
    have hp16 : ¬Within (a.out + 16) 16 p := fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩
    rw [hmem10_out16 p hp16, hmem5_out p hp0]
  have hmem10_perm : ∀ p, s10.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hmem10_eq, perm_write64, perm_write64, hmem5_perm]
  have hmem10_lazy : ∀ p, e.state.mem.isLazyFree p = false → s10.mem.isLazyFree p = false := by
    intro p hp; rw [hmem10_eq]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hmem5_lazy p hp))
  have hload10 : e.prog.CodeLoaded s10.mem := by
    rw [hprog, Arm64.Program.CodeLoaded] at hload0 ⊢
    rcases hload0 with ⟨hal, hlen, hbytes⟩
    refine ⟨hal, hlen, fun i hi => ?_⟩
    have hnotw : ¬Within a.out 32 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have himg : Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i) := by
        have hlen' : (Arm64.Program.ofWords e.base words0.toList).code.length = 4 * words0.size := by
          simpa [Array.length_toList] using ofWords_code_length e.base words0.toList
        rw [htext, ← hlen']
        unfold Within
        have hi64 : i < 2 ^ 64 := by omega
        have hfit : e.base.toNat + (Arm64.Program.ofWords e.base words0.toList).code.length ≤ 2 ^ 64 := hlen
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
        omega
      exact hadm.dataApart _ hw himg
    have hnotw' : ¬Within a.out 32 ((Arm64.Program.ofWords e.base words0.toList).base + BitVec.ofNat 64 i) := hnotw
    obtain ⟨hb, hp, hl⟩ := hbytes i hi
    exact ⟨by rw [hmem10_out32 _ hnotw']; exact hb, by rw [hmem10_perm]; exact hp, hmem10_lazy _ hl⟩
  have hmem10_in16 : ∀ j, j < 8 →
      s10.mem.read8 (addr (a.out + 16 + j)) = m (addr (a.bytes_1 + 16 + j)) ^^^ m (addr (a.bytes_2 + 16 + j)) := by
    intro j hj
    have hnw24 : ¬Within (a.out + 24) 8 (addr (a.out + 16 + j)) := by
      intro ⟨h1, _⟩
      simp only [addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)] at h1
      omega
    rw [hmem10_eq, read8_write64_outside _ (a.out + 24) hfit_out_24 _ _ hnw24,
      read8_write64_byte _ (a.out + 16) hfit_out_16 _ j hj, hx3_9', xor64_extractLsb',
      read64_byte _ _ hfit_b1_16 j hj, read64_byte _ _ hfit_b2_16 j hj,
      hadm.memory, hadm.memory]
  have hmem10_in24 : ∀ j, j < 8 →
      s10.mem.read8 (addr (a.out + 24 + j)) = m (addr (a.bytes_1 + 24 + j)) ^^^ m (addr (a.bytes_2 + 24 + j)) := by
    intro j hj
    rw [hmem10_eq, read8_write64_byte _ (a.out + 24) hfit_out_24 _ j hj, hx4_9', xor64_extractLsb',
      read64_byte _ _ hfit_b1_24 j hj, read64_byte _ _ hfit_b2_24 j hj,
      hadm.memory, hadm.memory]
  -- Step 10: i10 (mov x0, #0)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [hprog, hpc10', ← dec10]
    exact fetch_word_at e.base words0 s10.mem (hprog ▸ hload10) ⟨10, by decide⟩
  obtain ⟨hst11, hmem11, hsp11, hpc11, hx0_11, hreg11⟩ := step_movz_0 e.prog s10 hst10
  let s11 := e.prog.evalInst i10 s10
  have hpc11' : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    change (e.prog.evalInst i10 s10).pc = _; rw [hpc11, hpc10', hpc_add]
  have hload11 : e.prog.CodeLoaded s11.mem := hmem11 ▸ hload10
  -- Step 11: i11 (ret)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [hprog, hpc11', ← dec11]
    exact fetch_word_at e.base words0 s11.mem (by rw [hmem11]; exact hprog ▸ hload10) ⟨11, by decide⟩
  obtain ⟨hst12, hmem12, hsp12, hpc12, hreg12⟩ := step_ret30 e.prog s11 hst11
  let f := e.prog.evalInst i11 s11
  -- Build DWalk
  have hwalk11 : DWalk e.prog e.mkEvent 0 s11 f [mkEv i11 s11] := by
    rw [hmkev]; exact .last hst11 hf11 rfl hst12
  have hwalk10 : DWalk e.prog e.mkEvent 0 s10 f (mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst10 hf10 rfl rfl (by simpa [hmkev] using hwalk11)
  have hwalk9 : DWalk e.prog e.mkEvent 0 s9 f (mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst9 hf9 rfl rfl (by simpa [hmkev] using hwalk10)
  have hwalk8 : DWalk e.prog e.mkEvent 0 s8 f (mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst8 hf8 rfl rfl (by simpa [hmkev] using hwalk9)
  have hwalk7 : DWalk e.prog e.mkEvent 0 s7 f
      (mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst7 hf7 rfl rfl (by simpa [hmkev] using hwalk8)
  have hwalk6 : DWalk e.prog e.mkEvent 0 s6 f
      (mkEv i6 s6 :: mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst6 hf6 rfl rfl (by simpa [hmkev] using hwalk7)
  have hwalk5 : DWalk e.prog e.mkEvent 0 s5 f
      (mkEv i5 s5 :: mkEv i6 s6 :: mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst5 hf5 rfl rfl (by simpa [hmkev] using hwalk6)
  have hwalk4 : DWalk e.prog e.mkEvent 0 s4 f
      (mkEv i4 s4 :: mkEv i5 s5 :: mkEv i6 s6 :: mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst4 hf4 rfl rfl (by simpa [hmkev] using hwalk5)
  have hwalk3 : DWalk e.prog e.mkEvent 0 s3 f
      (mkEv i3 s3 :: mkEv i4 s4 :: mkEv i5 s5 :: mkEv i6 s6 :: mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst3 hf3 rfl rfl (by simpa [hmkev] using hwalk4)
  have hwalk2 : DWalk e.prog e.mkEvent 0 s2 f
      (mkEv i2 s2 :: mkEv i3 s3 :: mkEv i4 s4 :: mkEv i5 s5 :: mkEv i6 s6 :: mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst2 hf2 rfl rfl (by simpa [hmkev] using hwalk3)
  have hwalk1 : DWalk e.prog e.mkEvent 0 s1 f
      (mkEv i1 s1 :: mkEv i2 s2 :: mkEv i3 s3 :: mkEv i4 s4 :: mkEv i5 s5 :: mkEv i6 s6 :: mkEv i7 s7 :: mkEv i8 s8 :: mkEv i9 s9 :: mkEv i10 s10 :: [mkEv i11 s11]) := by
    rw [hmkev]; exact dwalk_flat_step hst1 hf1 rfl rfl (by simpa [hmkev] using hwalk2)
  let evs : List Event :=
    [mkEv i0 e.state, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4, mkEv i5 s5,
     mkEv i6 s6, mkEv i7 s7, mkEv i8 s8, mkEv i9 s9, mkEv i10 s10, mkEv i11 s11]
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
    rw [hmkev]; exact dwalk_flat_step hadm.running hf0 rfl rfl (by simpa [hmkev] using hwalk1)
  -- Trace projections
  have hx1_1 : s1.readReg64 (.gpr 1#5) = addr a.bytes_2 := by
    rw [hreg1 1#5 (by decide) (by decide), hx1]
  have hacc0 : (mkEv i0 e.state).accesses =
      [⟨false, addr a.bytes_1, 8⟩, ⟨false, addr (a.bytes_1 + 8), 8⟩] := by
    simp [mkEv, dataAccesses, i0, evalAddrMode, hx0, had_b1_8]
  have hacc1 : (mkEv i1 s1).accesses =
      [⟨false, addr a.bytes_2, 8⟩, ⟨false, addr (a.bytes_2 + 8), 8⟩] := by
    simp [mkEv, dataAccesses, i1, evalAddrMode, hx1_1, had_b2_8]
  have hacc2 : (mkEv i2 s2).accesses = [] := by simp [mkEv, dataAccesses, i2]
  have hacc3 : (mkEv i3 s3).accesses = [] := by simp [mkEv, dataAccesses, i3]
  have hacc4 : (mkEv i4 s4).accesses =
      [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩] := by
    simp [mkEv, dataAccesses, i4, evalAddrMode, hx2_4, had_out_8]
  have hacc5 : (mkEv i5 s5).accesses =
      [⟨false, addr (a.bytes_1 + 16), 8⟩, ⟨false, addr (a.bytes_1 + 24), 8⟩] := by
    simp [mkEv, dataAccesses, i5, evalAddrMode, hx0_5, had_b1_16, had_b1_24]
  have hacc6 : (mkEv i6 s6).accesses =
      [⟨false, addr (a.bytes_2 + 16), 8⟩, ⟨false, addr (a.bytes_2 + 24), 8⟩] := by
    simp [mkEv, dataAccesses, i6, evalAddrMode, hx1_6, had_b2_16, had_b2_24]
  have hacc7 : (mkEv i7 s7).accesses = [] := by simp [mkEv, dataAccesses, i7]
  have hacc8 : (mkEv i8 s8).accesses = [] := by simp [mkEv, dataAccesses, i8]
  have hacc9 : (mkEv i9 s9).accesses =
      [⟨true, addr (a.out + 16), 8⟩, ⟨true, addr (a.out + 24), 8⟩] := by
    simp [mkEv, dataAccesses, i9, evalAddrMode, hx2_9, had_out_16, had_out_24]
  have hacc10 : (mkEv i10 s10).accesses = [] := by simp [mkEv, dataAccesses, i10]
  have hacc11 : (mkEv i11 s11).accesses = [] := by simp [mkEv, dataAccesses, i11]
  have hreads_eq : (project e f evs).reads =
      ((List.range 8).map (fun j => addr a.bytes_1 + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_1 + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr a.bytes_2 + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_2 + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_1 + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_1 + 24) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_2 + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_2 + 24) + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    simp [project, Contract.dataBytes, evs, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6,
      hacc7, hacc8, hacc9, hacc10, hacc11, DataAccess.addresses, List.append_assoc]
  have hwrites_eq : (project e f evs).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter
        (fun p => !decide (stack e p) && !decide (image e p)) := by
    simp [project, Contract.dataBytes, evs, hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6,
      hacc7, hacc8, hacc9, hacc10, hacc11, DataAccess.addresses, List.append_assoc]
  have hcalls_nil : (project e f evs).calls = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hstack_zero : (project e f evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hsp1
    · exact hsp2.trans hsp1
    · exact hsp3.trans (hsp2.trans hsp1)
    · exact hsp4.trans (hsp3.trans (hsp2.trans hsp1))
    · exact hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))
    · exact hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))
    · exact hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))))
    · exact hsp8.trans (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))))
    · exact hsp9.trans (hsp8.trans (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))))))
    · exact hsp10.trans (hsp9.trans (hsp8.trans (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))))))
    · exact hsp11.trans (hsp10.trans (hsp9.trans (hsp8.trans (hsp7.trans (hsp6.trans (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1)))))))))
  have hstatus : (project e f evs).status = Status.OK := by
    change (f.readReg64 (argReg 0)).toNat = 0
    have h0 : argReg 0 = .gpr 0#5 := rfl
    rw [h0, hreg12 0#5, hx0_11]; rfl
  have hres : spec.result m a (project e f evs).status (project e f evs).after := by
    refine ⟨hstatus, ?_⟩
    rw [holdsBytes_xorBytesArray_iff]
    intro i
    change f.mem.read8 (addr (a.out + i.val)) = _
    rw [hmem12, hmem11]
    by_cases hi8 : i.val < 8
    · have hnw16 : ¬Within (a.out + 16) 16 (addr (a.out + i.val)) := by
        intro ⟨h1, _⟩; simp only [addr, BitVec.toNat_ofNat] at h1
        rw [Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)] at h1; omega
      rw [hmem10_out16 _ hnw16, hmem5_in0 i.val hi8]
    · by_cases hi16 : i.val < 16
      · have hj : i.val - 8 < 8 := by omega
        have hnw16 : ¬Within (a.out + 16) 16 (addr (a.out + i.val)) := by
          intro ⟨h1, _⟩; simp only [addr, BitVec.toNat_ofNat] at h1
          rw [Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)] at h1; omega
        have ha1 : a.out + i.val = a.out + 8 + (i.val - 8) := by omega
        have ha2 : a.bytes_1 + i.val = a.bytes_1 + 8 + (i.val - 8) := by omega
        have ha3 : a.bytes_2 + i.val = a.bytes_2 + 8 + (i.val - 8) := by omega
        rw [hmem10_out16 _ hnw16, ha1, ha2, ha3, hmem5_in8 (i.val - 8) hj]
      · by_cases hi24 : i.val < 24
        · have hj : i.val - 16 < 8 := by omega
          have ha1 : a.out + i.val = a.out + 16 + (i.val - 16) := by omega
          have ha2 : a.bytes_1 + i.val = a.bytes_1 + 16 + (i.val - 16) := by omega
          have ha3 : a.bytes_2 + i.val = a.bytes_2 + 16 + (i.val - 16) := by omega
          rw [ha1, ha2, ha3, hmem10_in16 (i.val - 16) hj]
        · have hj : i.val - 24 < 8 := by omega
          have ha1 : a.out + i.val = a.out + 24 + (i.val - 24) := by omega
          have ha2 : a.bytes_1 + i.val = a.bytes_1 + 24 + (i.val - 24) := by omega
          have ha3 : a.bytes_2 + i.val = a.bytes_2 + 24 + (i.val - 24) := by omega
          rw [ha1, ha2, ha3, hmem10_in24 (i.val - 24) hj]
  have hunchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → (project e f evs).after p = m p := by
    intro p hnw _ _
    change f.mem.read8 p = m p
    rw [hmem12, hmem11, hmem10_out32 p hnw, hadm.memory]
  have hreads_ok : ∀ p ∈ (project e f evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hreads_eq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
      ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 0) (by omega) hj))
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 8) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 0) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 8) (by omega) hj))
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 16) (by omega) hj))
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 24) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 16) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 24) (by omega) hj))
  have hwrites_ok : ∀ p ∈ (project e f evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hwrites_eq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩), _⟩
    · exact Or.inl (addr_within_sub houtfit (off := 0) (by omega) hj)
    · exact Or.inl (addr_within_sub houtfit (off := 8) (by omega) hj)
    · exact Or.inl (addr_within_sub houtfit (off := 16) (by omega) hj)
    · exact Or.inl (addr_within_sub houtfit (off := 24) (by omega) hj)
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := hres
      writes := hwrites_ok
      reads := hreads_ok
      unchanged := hunchanged
      rollback := fun hne => absurd hstatus hne
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcalls_nil] at hc; cases hc
      stack := by rw [hstack_zero]; exact Nat.le_refl _
      steps := by simp [project, evs, stepBound]
      effects := rfl }
  have hret : Returned e f := by
    have hsp_all : f.sp = e.state.sp :=
      hsp12.trans (hsp11.trans (hsp10.trans (hsp9.trans (hsp8.trans (hsp7.trans (hsp6.trans
        (hsp5.trans (hsp4.trans (hsp3.trans (hsp2.trans hsp1))))))))))
    have hreg_cs : ∀ r, 7 ≤ r.toNat → r.toNat ≤ 30 → f.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      intro r hr7 hr30
      have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr7
      have hne3 : r ≠ 3#5 := by intro h; subst h; simp at hr7
      have hne4 : r ≠ 4#5 := by intro h; subst h; simp at hr7
      have hne5 : r ≠ 5#5 := by intro h; subst h; simp at hr7
      have hne6 : r ≠ 6#5 := by intro h; subst h; simp at hr7
      rw [hreg12 r, hreg11 r hne0, hreg10 r, hreg9 r hne4, hreg8 r hne3,
        hreg7 r hne5 hne6, hreg6 r hne3 hne4, hreg5 r, hreg4 r hne4, hreg3 r hne3,
        hreg2 r hne5 hne6, hreg1 r hne3 hne4]
    refine ⟨?_, hsp_all, ?_, ?_⟩
    · change f.pc = e.state.readReg64 (argReg 30)
      have h30 : argReg 30 = .gpr 30#5 := rfl
      rw [h30, hpc12, hreg11 30#5 (by decide), hreg10 30#5, hreg9 30#5 (by decide), hreg8 30#5 (by decide),
        hreg7 30#5 (by decide) (by decide), hreg6 30#5 (by decide) (by decide), hreg5 30#5,
        hreg4 30#5 (by decide), hreg3 30#5 (by decide), hreg2 30#5 (by decide) (by decide),
        hreg1 30#5 (by decide) (by decide)]
    · intro k hk19 hk29
      have hk32 : k < 32 := by omega
      have htonat : (BitVec.ofNat 5 k).toNat = k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
      exact hreg_cs (BitVec.ofNat 5 k) (by rw [htonat]; omega) (by rw [htonat]; omega)
    · exact hreg_cs 18#5 (by decide) (by decide)
  exact ⟨evs, f, hwalk, hguar, hret, hreads_eq, hwrites_eq, hcalls_nil, rfl, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨evs, f, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

private def nonStackImageFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq (e₁ e₂ : Env) (hpub : Contract.SamePublic e₁ e₂) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p
  rcases hpub with ⟨hbase, htext, _hent, hstack, _hpc, hsp, _hregs⟩
  simp only [nonStackImageFilter, Contract.stack, Contract.image, Within, hbase, htext, hstack, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _hnonsec hex1 hex2
  obtain ⟨evs₁, f₁', hw₁, _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨evs₂, f₂', hw₂, _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs₁', hw₁', hp₁⟩
  rcases hex2 with ⟨evs₂', hw₂', hp₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hw₂'
  rw [hp₁, hp₂]
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ := nonStackImageFilter_eq e₁ e₂ hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, hstp₁.trans hstp₂.symm⟩
  · change (project e₁ f₁' evs₁).reads = (project e₂ f₂' evs₂).reads
    rw [hrds₁, hrds₂]; exact congrArg (List.filter · _) hfilt
  · change (project e₁ f₁' evs₁).writes = (project e₂ f₂' evs₂).writes
    rw [hwrs₁, hwrs₂]; exact congrArg (List.filter · _) hfilt

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if Within a.bytes_1 32 p then some (some Perm.ro, 0x55#8)
        else if Within a.bytes_2 32 p then some (some Perm.ro, 0xaa#8)
        else if Within a.out 32 p then some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let m : Lantern.Reference.Memory := fun p => mem.read8 p
  let rf : RegFile :=
    (((RegFile.empty.write 0#5 (addr a.bytes_1)).write 1#5 (addr a.bytes_2)).write
      2#5 (addr a.out)).write 30#5 0x8000#64
  let st : Arm64.State :=
    { regs := rf
      sp := 0x10000#64
      pc := base
      pstate := default
      mem := mem
      status := .Running }
  let e : Env :=
    { base := base
      textBytes := 4 * words0.size
      prog := prog
      calleeName := fun _ => ""
      state := st
      stackBytes := 0
      entryOffset := 0
      mkEvent := mkEv }
  have hload0 : prog.CodeLoaded codeMem := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hload : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded] at hload0 ⊢
    rcases hload0 with ⟨hal, hlen, hbytes⟩
    refine ⟨hal, hlen, fun i hi => ?_⟩
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      change (base + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hlen' : prog.code.length = 4 * words0.size := by
        simpa [prog, Array.length_toList] using ofWords_code_length base words0.toList
      have hi64 : i < 2 ^ 64 := by omega
      have h48 : 4 * words0.size = 48 := by rw [words0_size]
      have hi48 : i < 48 := by rw [← h48, ← hlen']; exact hi
      simp [base, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hnw1 : ¬Within a.bytes_1 32 (prog.base + BitVec.ofNat 64 i) := by
      unfold Within; rw [haddr]; dsimp only [a]; have : i < 48 := by
        simpa [prog, Array.length_toList, ofWords_code_length, words0_size] using hi
      omega
    have hnw2 : ¬Within a.bytes_2 32 (prog.base + BitVec.ofNat 64 i) := by
      unfold Within; rw [haddr]; dsimp only [a]; have : i < 48 := by
        simpa [prog, Array.length_toList, ofWords_code_length, words0_size] using hi
      omega
    have hnw3 : ¬Within a.out 32 (prog.base + BitVec.ofNat 64 i) := by
      unfold Within; rw [haddr]; dsimp only [a]; have : i < 48 := by
        simpa [prog, Array.length_toList, ofWords_code_length, words0_size] using hi
      omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]; simp [hnw1, hnw2, hnw3]
    obtain ⟨hb, hp, hl⟩ := hbytes i hi
    refine ⟨?_, ?_, ?_⟩
    · change Arm64.Memory.read8 mem _ = _
      simp only [Arm64.Memory.read8, hcell]; exact hb
    · change Arm64.Memory.perm mem _ = _
      simp only [Arm64.Memory.perm, hcell]; exact hp
    · change Arm64.Memory.isLazyFree mem _ = _
      simp only [Arm64.Memory.isLazyFree, hcell]; exact hl
  have hent : spec.entry m a := by
    refine ⟨by decide, by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      by decide, by unfold Fits a; decide, by unfold Apart a; decide, by unfold Apart a; decide⟩
  refine ⟨e, m, a, hent, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hload
      placed := by rw [show e.textBytes = 48 from by simp [e, words0_size]]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, e, st] at hp
        change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hp
        omega
      dataApart := fun p hp => by
        have hp' : Within a.out 32 p := hp
        unfold Within at hp'; dsimp only [a] at hp'
        change ¬Within base.toNat (4 * words0.size) p
        unfold Within
        rw [show base.toNat = 0x1000 from rfl, words0_size]
        omega
      stackPerm := fun p hp => by
        simp only [Contract.stack, e, st] at hp
        change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hp
        omega
      readPerm := fun p hp => by
        rcases hp with h | h
        · have h' : Within a.bytes_1 32 p := h
          have hcell : mem.cells p = some (some Perm.ro, 0x55#8) := by
            dsimp only [mem]; simp [h']
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, e, st]
          rw [hcell]; rfl
        · have h' : Within a.bytes_2 32 p := h
          have hnw : ¬Within a.bytes_1 32 p := by
            unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
          have hcell : mem.cells p = some (some Perm.ro, 0xaa#8) := by
            dsimp only [mem]; simp [hnw, h']
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, e, st]
          rw [hcell]; rfl
      writePerm := fun p hp => by
        have h' : Within a.out 32 p := hp
        have hnw1 : ¬Within a.bytes_1 32 p := by
          unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
        have hnw2 : ¬Within a.bytes_2 32 p := by
          unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hnw1, hnw2, h']
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
          Arm64.Memory.rawPerm, e, st]
        rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_xor

namespace Lantern.ARM64.lantern_xor

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Xor.Args :=
  Lantern.Proofs.ARM64.lantern_xor.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Xor.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_xor.stepBound

theorem equal : Lantern.Reference.Xor.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_xor.equal

theorem publicTrace : Lantern.Reference.Xor.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_xor.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Xor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_xor.nonVacuity

end Lantern.ARM64.lantern_xor
