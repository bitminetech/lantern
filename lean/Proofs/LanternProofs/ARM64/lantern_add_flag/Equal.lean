import LanternReference.AddFlag
import LanternModels.ARM64.lantern_add_flagImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal equivalence, public-trace non-interference,
and non-vacuity proofs for `lantern_add_flag` (`altair`..`gloas` × `mainnet`/`minimal`,
8 words / 32 bytes).
-/
namespace Lantern.Proofs.ARM64.lantern_add_flag

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_add_flag
open Lantern.Reference
open Lantern.Reference.AddFlag
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.AddFlag.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 : Arm64.Instr :=
  .ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr :=
  .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
private def i2 : Arm64.Instr :=
  .moveWide .W32 .MOVZ (.gpr 5#5) 1#16 0
private def i3 : Arm64.Instr :=
  .dataProc2 .W32 .LSLV (.gpr 5#5) (.gpr 5#5) (.gpr 4#5)
private def i4 : Arm64.Instr :=
  .logicalShift .W32 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
private def i5 : Arm64.Instr :=
  .str .B8 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64)
private def i6 : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i7 : Arm64.Instr :=
  .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

private theorem words0_size : words0.size = 8 := by decide

private theorem within_singleton {a : Nat} (hfit : Fits a 1) : Within a 1 (addr a) := by
  unfold Within
  change a ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < a + 1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem setWidth_64_32_8 (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = BitVec.zeroExtend 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.isLt
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]

private theorem setWidth_64_32_32 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) = BitVec.zeroExtend 64 x := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := x.isLt
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

private theorem writeReg_w32_readReg64_same (s : Arm64.State) (r : BitVec 5) (hr : r ≠ 31#5)
    (v : BitVec 64) :
    (s.writeReg .W32 (.gpr r) v).readReg64 (.gpr r) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 v) := by
  simp only [Arm64.State.writeReg]
  exact writeReg64_readReg64_same s r hr _

private theorem writeReg_w32_readReg64_diff (s : Arm64.State) (i j : BitVec 5) (v : BitVec 64)
    (hne : j ≠ i) :
    (s.writeReg .W32 (.gpr i) v).readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  simp only [Arm64.State.writeReg]
  exact writeReg64_readReg64_diff s i j _ hne

private theorem shift32_1_eq (k : Nat) (hk : k < 8) :
    (1#32 <<< k).toNat = (1#8 <<< k).toNat ∧ (1#8 <<< k).toNat < 256 := by
  refine ⟨?_, (1#8 <<< k).isLt⟩
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running)
    (hcan : s.mem.canRead (s.readReg64 (.gpr 0#5)) 1 = true) :
    let s' := prog.evalInst i0 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 (s.mem.read8 (s.readReg64 (.gpr 0#5))) ∧
    (∀ r, r ≠ 3#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have hread : s.mem.readSized .B8 false (s.readReg64 (.gpr 0#5)) =
      BitVec.zeroExtend 64 (s.mem.read8 (s.readReg64 (.gpr 0#5))) := rfl
  have heq : prog.evalInst i0 s =
      (s.writeReg .W32 (.gpr 3#5) (BitVec.zeroExtend 64 (s.mem.read8 (s.readReg64 (.gpr 0#5))))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes]
    simp only [BitVec.add_zero, hcan, hread, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  refine ⟨by simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hrun],
    rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg .W32 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg_w32_readReg64_same _ 3#5 (by decide), setWidth_64_32_8]
  · intro r hr
    change (s.writeReg .W32 (.gpr 3#5) _).readReg64 (.gpr r) = _
    exact writeReg_w32_readReg64_diff _ 3#5 r _ hr

private theorem step_i1 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running)
    (hcan : s.mem.canRead (s.readReg64 (.gpr 1#5)) 8 = true) :
    let s' := prog.evalInst i1 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.mem.read64 (s.readReg64 (.gpr 1#5)) ∧
    (∀ r, r ≠ 4#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have hread : s.mem.readSized .X64 false (s.readReg64 (.gpr 1#5)) =
      s.mem.read64 (s.readReg64 (.gpr 1#5)) := rfl
  have heq : prog.evalInst i1 s =
      (s.writeReg .W64 (.gpr 4#5) (s.mem.read64 (s.readReg64 (.gpr 1#5)))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes]
    simp only [BitVec.add_zero, hcan, hread, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  refine ⟨by simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hrun],
    rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 4#5) = _
    exact writeReg64_readReg64_same _ 4#5 (by decide) _
  · intro r hr
    change (s.writeReg64 (.gpr 4#5) _).readReg64 (.gpr r) = _
    exact writeReg64_readReg64_diff _ 4#5 r _ hr

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running) :
    let s' := prog.evalInst i2 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = 1#64 ∧
    (∀ r, r ≠ 5#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have himm : BitVec.zeroExtend 64 1#16 <<< 0 = 1#64 := by decide
  have heq : prog.evalInst i2 s = (s.writeReg .W32 (.gpr 5#5) 1#64).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i2, execMoveWide]
    rw [himm]
  rw [heq]
  refine ⟨by simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hrun],
    rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg .W32 (.gpr 5#5) 1#64).readReg64 (.gpr 5#5) = 1#64
    rw [writeReg_w32_readReg64_same _ 5#5 (by decide)]; decide
  · intro r hr
    change (s.writeReg .W32 (.gpr 5#5) 1#64).readReg64 (.gpr r) = _
    exact writeReg_w32_readReg64_diff _ 5#5 r _ hr

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running)
    (hx5 : s.readReg64 (.gpr 5#5) = 1#64)
    (k : Nat) (hk : k < 8) (hx4 : (s.readReg64 (.gpr 4#5)).toNat = k) :
    let s' := prog.evalInst i3 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 (1#32 <<< k) ∧
    (∀ r, r ≠ 5#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have hr5 : s.readReg .W32 (.gpr 5#5) = 1#64 := by
    simp [Arm64.State.readReg, Arm64.State.readReg32, hx5]
  have hr4_trunc : (BitVec.truncate 32 (s.readReg .W32 (.gpr 4#5))).toNat = k := by
    simp only [Arm64.State.readReg, Arm64.State.readReg32, BitVec.truncate, BitVec.zeroExtend,
      BitVec.toNat_setWidth]
    rw [hx4, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have hsh : BitVec.zeroExtend 64 (shift32 (BitVec.truncate 32 1#64) .LSL k) =
      BitVec.zeroExtend 64 (1#32 <<< k) := by
    simp only [shift32, show k % 32 = k from Nat.mod_eq_of_lt (by omega)]
    rfl
  have heq : prog.evalInst i3 s =
      (s.writeReg .W32 (.gpr 5#5) (BitVec.zeroExtend 64 (1#32 <<< k))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i3, execDataProc2]
    rw [hr5, hr4_trunc, hsh]
  rw [heq]
  refine ⟨by simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hrun],
    rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg .W32 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
    rw [writeReg_w32_readReg64_same _ 5#5 (by decide), setWidth_64_32_32]
  · intro r hr
    change (s.writeReg .W32 (.gpr 5#5) _).readReg64 (.gpr r) = _
    exact writeReg_w32_readReg64_diff _ 5#5 r _ hr

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running)
    (b : BitVec 8) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 b)
    (k : Nat) (hk : k < 8) (hx5 : s.readReg64 (.gpr 5#5) = BitVec.zeroExtend 64 (1#32 <<< k)) :
    let s' := prog.evalInst i4 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 (b ||| (1#8 <<< k)) ∧
    (∀ r, r ≠ 3#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have hr3 : s.readReg .W32 (.gpr 3#5) = BitVec.zeroExtend 64 b := by
    simp only [Arm64.State.readReg, Arm64.State.readReg32, hx3]
    apply BitVec.eq_of_toNat_eq
    have hb : b.toNat < 256 := b.isLt
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  have hr5 : s.readReg .W32 (.gpr 5#5) = BitVec.zeroExtend 64 (1#32 <<< k) := by
    simp only [Arm64.State.readReg, Arm64.State.readReg32, hx5]
    exact setWidth_64_32_32 _
  have hshift : shiftVal .W32 (BitVec.zeroExtend 64 (1#32 <<< k)) .LSL 0 =
      BitVec.zeroExtend 64 (1#32 <<< k) := by
    simp only [shiftVal, shift32, Nat.zero_mod, BitVec.shiftLeft_zero]
    exact setWidth_64_32_32 _
  have hres : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b ||| BitVec.zeroExtend 64 (1#32 <<< k))) =
      BitVec.zeroExtend 64 (b ||| (1#8 <<< k)) := by
    apply BitVec.eq_of_toNat_eq
    have hb : b.toNat < 2 ^ 8 := b.isLt
    obtain ⟨hlt1, hlt2⟩ := shift32_1_eq k hk
    have hlt_or : (b.toNat ||| (1#8 <<< k).toNat) < 2 ^ 32 :=
      Nat.lt_of_lt_of_le (Nat.or_lt_two_pow hb hlt2) (by decide)
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_or]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (1#32 <<< k).toNat < 2 ^ 64),
      hlt1,
      Nat.mod_eq_of_lt hlt_or, Nat.mod_eq_of_lt (Nat.lt_trans hlt_or (by decide))]
  have heval : evalLogical .W32 .ORR (BitVec.zeroExtend 64 b) (BitVec.zeroExtend 64 (1#32 <<< k)) s.pstate =
      (BitVec.zeroExtend 64 (b ||| (1#8 <<< k)), none) := by
    simp only [evalLogical, hres]; rfl
  have heq : prog.evalInst i4 s =
      (s.writeReg .W32 (.gpr 3#5) (BitVec.zeroExtend 64 (b ||| (1#8 <<< k)))).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i4, execLogicalShift]
    rw [hr3, hr5, hshift, heval]
  rw [heq]
  refine ⟨by simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hrun],
    rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg .W32 (.gpr 3#5) _).readReg64 (.gpr 3#5) = _
    rw [writeReg_w32_readReg64_same _ 3#5 (by decide), setWidth_64_32_8]
  · intro r hr
    change (s.writeReg .W32 (.gpr 3#5) _).readReg64 (.gpr r) = _
    exact writeReg_w32_readReg64_diff _ 3#5 r _ hr

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running)
    (v : BitVec 8) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 v)
    (hcan : s.mem.canWrite (s.readReg64 (.gpr 2#5)) 1 = true) :
    let s' := prog.evalInst i5 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem.write8 (s.readReg64 (.gpr 2#5)) v ∧ s'.sp = s.sp ∧
    (∀ r, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have htrunc : BitVec.truncate 8 (s.readReg64 (.gpr 3#5)) = v := by
    rw [hx3]
    apply BitVec.eq_of_toNat_eq
    have hv : v.toNat < 256 := v.isLt
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), Nat.mod_eq_of_lt hv]
  have hwr : s.mem.writeSized .B8 (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 3#5)) =
      s.mem.write8 (s.readReg64 (.gpr 2#5)) v := by
    simp only [Arm64.Memory.writeSized, htrunc]
  have heq : prog.evalInst i5 s =
      (s.setMem (s.mem.write8 (s.readReg64 (.gpr 2#5)) v)).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i5, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes]
    simp only [BitVec.add_zero, hcan, hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  exact ⟨by simp [Arm64.State.advancePC, Arm64.State.setMem, hrun], rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running) :
    let s' := prog.evalInst i6 s
    s'.status = .Running ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ r, r ≠ 0#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have himm : BitVec.zeroExtend 64 0#16 <<< 0 = 0#64 := by decide
  have heq : prog.evalInst i6 s = (s.writeReg .W64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i6, execMoveWide]
    rw [himm]
  rw [heq]
  refine ⟨by simp [Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64, hrun],
    rfl, rfl, rfl, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5) = 0#64
    exact writeReg64_readReg64_same _ 0#5 (by decide) _
  · intro r hr
    change (s.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr r) = _
    exact writeReg64_readReg64_diff _ 0#5 r _ hr

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running) :
    let s' := prog.evalInst i7 s
    s'.status = .Running ∧ s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    (∀ r, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  have heq : prog.evalInst i7 s = s.setPC (s.readReg64 (.gpr 30#5)) := rfl
  rw [heq]
  exact ⟨by simp [Arm64.State.setPC, hrun], rfl, rfl, rfl, fun _ => rfl⟩

private def nonStackImageFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq {e₁ e₂ : Contract.Env} (hpub : Contract.SamePublic e₁ e₂) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p
  rcases hpub with ⟨hbase, htext, _hent, hstk, _hpc, hsp, _hreg⟩
  simp only [nonStackImageFilter, Contract.stack, Contract.image, Within, hbase, htext, hstk, hsp]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      ((project e f evs).reads =
        ([addr a.flags] ++ (List.range 8).map fun j => addr a.flag_index + BitVec.ofNat 64 j).filter
          (nonStackImageFilter e) ∧
       (project e f evs).writes = [addr a.out] ∧
       (project e f evs).calls = [] ∧
       (project e f evs).effects = [] ∧
       (project e f evs).steps = 8) := by
  rcases hfix with ⟨hProg, hText, hMkEv, hEntOff⟩
  have hLoad0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  have hPC0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hEntOff]
  have hPC_add : ∀ k : Nat, (e.base + BitVec.ofNat 64 (4 * k)) + 4#64 = e.base + BitVec.ofNat 64 (4 * (k + 1)) := by
    intro k; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * k + 4 = 4 * (k + 1) by omega]
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.flags := by
    simpa [argsList, argReg] using hadm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.flag_index := by
    simpa [argsList, argReg] using hadm.argRegs 1 (by simp [argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, argReg] using hadm.argRegs 2 (by simp [argsList])
  rcases hent with ⟨hFlagsFit, _hIdxAlign, hIdxFit, hIdxLt, hOutFit, _hOutApartFlags, _hOutApartIdx⟩
  have hFlagsRead1 : e.state.mem.canRead (addr a.flags) 1 = true :=
    hadm.readPerm _ (Or.inl (within_singleton hFlagsFit))
  have hIdxRead8 : e.state.mem.canRead (addr a.flag_index) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact hadm.readPerm _ (Or.inr (by
      change Within a.flag_index 8 (addr a.flag_index + BitVec.ofNat 64 j)
      simpa using addr_within_sub hIdxFit (off := 0) (by omega) hj))
  have hOutWr : spec.writable m a (addr a.out) := within_singleton hOutFit
  have hOutWrite1 : e.state.mem.canWrite (addr a.out) 1 = true :=
    (hadm.writePerm _ hOutWr).2
  -- Step 0: ldrb w3, [x0]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hProg, hPC0, ← dec0]
    exact fetch_word_at e.base words0 e.state.mem hLoad0 ⟨0, by decide⟩
  obtain ⟨hs1_run, hs1_pc, hs1_mem, hs1_sp, hs1_x3, hs1_other⟩ :=
    step_i0 e.prog e.state hadm.running (by rw [hX0]; exact hFlagsRead1)
  let s1 := e.prog.evalInst i0 e.state
  have hs1_sp' : s1.sp = e.state.sp := hs1_sp
  have hs1_pc' : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hPC0, BitVec.add_zero]
  have hs1_x3' : s1.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 (m (addr a.flags)) := by
    rw [hs1_x3, hX0, hadm.memory]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.flag_index := by rw [hs1_other 1#5 (by decide), hX1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_other 2#5 (by decide), hX2]
  -- Step 1: ldr x4, [x1]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hProg, hs1_pc', hs1_mem, ← dec1]
    exact fetch_word_at e.base words0 e.state.mem hLoad0 ⟨1, by decide⟩
  obtain ⟨hs2_run, hs2_pc, hs2_mem, hs2_sp, hs2_x4, hs2_other⟩ :=
    step_i1 e.prog s1 hs1_run (by rw [hs1_mem, hs1_x1]; exact hIdxRead8)
  let s2 := e.prog.evalInst i1 s1
  have hs2_pc' : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1_pc', hPC_add]
  have hs2_mem' : s2.mem = e.state.mem := hs2_mem.trans hs1_mem
  have hs2_sp' : s2.sp = e.state.sp := hs2_sp.trans hs1_sp
  have hs2_x4_toNat : (s2.readReg64 (.gpr 4#5)).toNat = u64At m a.flag_index := by
    rw [hs2_x4, hs1_mem, hs1_x1]
    exact read64_toNat_eq_u64At e.state.mem m hadm.memory a.flag_index
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 (m (addr a.flags)) := by
    rw [hs2_other 3#5 (by decide), hs1_x3']
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_other 2#5 (by decide), hs1_x2]
  -- Step 2: mov w5, #1
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hProg, hs2_pc', hs2_mem', ← dec2]
    exact fetch_word_at e.base words0 e.state.mem hLoad0 ⟨2, by decide⟩
  obtain ⟨hs3_run, hs3_pc, hs3_mem, hs3_sp, hs3_x5, hs3_other⟩ := step_i2 e.prog s2 hs2_run
  let s3 := e.prog.evalInst i2 s2
  have hs3_pc' : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc, hs2_pc', hPC_add]
  have hs3_mem' : s3.mem = e.state.mem := hs3_mem.trans hs2_mem'
  have hs3_sp' : s3.sp = e.state.sp := hs3_sp.trans hs2_sp'
  have hs3_x4_toNat : (s3.readReg64 (.gpr 4#5)).toNat = u64At m a.flag_index := by
    rw [hs3_other 4#5 (by decide), hs2_x4_toNat]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 (m (addr a.flags)) := by
    rw [hs3_other 3#5 (by decide), hs2_x3]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by rw [hs3_other 2#5 (by decide), hs2_x2]
  -- Step 3: lsl w5, w5, w4
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hProg, hs3_pc', hs3_mem', ← dec3]
    exact fetch_word_at e.base words0 e.state.mem hLoad0 ⟨3, by decide⟩
  obtain ⟨hs4_run, hs4_pc, hs4_mem, hs4_sp, hs4_x5, hs4_other⟩ :=
    step_i3 e.prog s3 hs3_run hs3_x5 (u64At m a.flag_index) hIdxLt hs3_x4_toNat
  let s4 := e.prog.evalInst i3 s3
  have hs4_pc' : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc, hs3_pc', hPC_add]
  have hs4_mem' : s4.mem = e.state.mem := hs4_mem.trans hs3_mem'
  have hs4_sp' : s4.sp = e.state.sp := hs4_sp.trans hs3_sp'
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.zeroExtend 64 (m (addr a.flags)) := by
    rw [hs4_other 3#5 (by decide), hs3_x3]
  have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by rw [hs4_other 2#5 (by decide), hs3_x2]
  -- Step 4: orr w3, w3, w5
  have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hProg, hs4_pc', hs4_mem', ← dec4]
    exact fetch_word_at e.base words0 e.state.mem hLoad0 ⟨4, by decide⟩
  obtain ⟨hs5_run, hs5_pc, hs5_mem, hs5_sp, hs5_x3, hs5_other⟩ :=
    step_i4 e.prog s4 hs4_run (m (addr a.flags)) hs4_x3 (u64At m a.flag_index) hIdxLt hs4_x5
  let s5 := e.prog.evalInst i4 s4
  have hs5_pc' : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc, hs4_pc', hPC_add]
  have hs5_mem' : s5.mem = e.state.mem := hs5_mem.trans hs4_mem'
  have hs5_sp' : s5.sp = e.state.sp := hs5_sp.trans hs4_sp'
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by rw [hs5_other 2#5 (by decide), hs4_x2]
  -- Step 5: strb w3, [x2]
  have f5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hProg, hs5_pc', hs5_mem', ← dec5]
    exact fetch_word_at e.base words0 e.state.mem hLoad0 ⟨5, by decide⟩
  let expByte : BitVec 8 := m (addr a.flags) ||| (1#8 <<< u64At m a.flag_index)
  obtain ⟨hs6_run, hs6_pc, hs6_mem, hs6_sp, hs6_regs⟩ :=
    step_i5 e.prog s5 hs5_run expByte hs5_x3 (by rw [hs5_mem', hs5_x2]; exact hOutWrite1)
  let s6 := e.prog.evalInst i5 s5
  have hs6_pc' : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc, hs5_pc', hPC_add]
  have hs6_mem' : s6.mem = e.state.mem.write8 (addr a.out) expByte := by rw [hs6_mem, hs5_x2, hs5_mem']
  have hs6_sp' : s6.sp = e.state.sp := hs6_sp.trans hs5_sp'
  have hLoad6 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s6.mem := by
    have hL0 := hLoad0
    rw [Arm64.Program.CodeLoaded] at hL0
    obtain ⟨halign, hfit, hbytes⟩ := hL0
    have hbase_eq : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    have hlen_le : e.base.toNat + 4 * words0.size ≤ 2 ^ 64 := by
      simpa [hbase_eq, ofWords_code_length, Array.length_toList] using hfit
    rw [Arm64.Program.CodeLoaded]
    refine ⟨halign, hfit, fun j hj => ?_⟩
    have hne : e.base + BitVec.ofNat 64 j ≠ addr a.out := by
      intro heq
      have himg : Contract.image e (addr a.out) := by
        rw [← heq]
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 j)
        have hj_len : j < 4 * words0.size := by
          simpa [ofWords_code_length, Array.length_toList] using hj
        have hj_lt : j < 2 ^ 64 := by omega
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt,
          Nat.mod_eq_of_lt (by omega : e.base.toNat + j < 2 ^ 64), hText]
        omega
      exact hadm.dataApart (addr a.out) hOutWr himg
    rw [hs6_mem', hbase_eq]
    have hbj := hbytes j hj
    rw [hbase_eq] at hbj
    exact ⟨by rw [read8_write8_ne _ _ hne]; exact hbj.1,
      by rw [perm_write8]; exact hbj.2.1,
      isLazyFree_write8_false _ _ _ _ hbj.2.2⟩
  -- Step 6: mov x0, #0
  have f6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hProg, hs6_pc', ← dec6]
    exact fetch_word_at e.base words0 s6.mem hLoad6 ⟨6, by decide⟩
  obtain ⟨hs7_run, hs7_pc, hs7_mem, hs7_sp, hs7_x0, hs7_other⟩ := step_i6 e.prog s6 hs6_run
  let s7 := e.prog.evalInst i6 s6
  have hs7_pc' : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc, hs6_pc', hPC_add]
  have hs7_mem' : s7.mem = s6.mem := hs7_mem
  have hs7_sp' : s7.sp = e.state.sp := hs7_sp.trans hs6_sp'
  -- Step 7: ret (x30)
  have f7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hProg, hs7_pc', hs7_mem', ← dec7]
    exact fetch_word_at e.base words0 s6.mem hLoad6 ⟨7, by decide⟩
  obtain ⟨hs8_run, hs8_pc, hs8_mem, hs8_sp, hs8_regs⟩ := step_i7 e.prog s7 hs7_run
  let s8 := e.prog.evalInst i7 s7
  have hs8_pc' : s8.pc = e.state.readReg64 (.gpr 30#5) := by
    rw [hs8_pc, hs7_other 30#5 (by decide), hs6_regs 30#5, hs5_other 30#5 (by decide),
      hs4_other 30#5 (by decide), hs3_other 30#5 (by decide), hs2_other 30#5 (by decide),
      hs1_other 30#5 (by decide)]
  have hs8_mem' : s8.mem = e.state.mem.write8 (addr a.out) expByte := by rw [hs8_mem, hs7_mem', hs6_mem']
  have hs8_sp' : s8.sp = e.state.sp := hs8_sp.trans hs7_sp'
  -- Assemble DWalk
  let evs : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
     e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7]
  have hwalk : DWalk e.prog e.mkEvent 0 e.state s8 evs :=
    dwalk_flat_step hadm.running f0 rfl rfl
      (dwalk_flat_step hs1_run f1 rfl rfl
        (dwalk_flat_step hs2_run f2 rfl rfl
          (dwalk_flat_step hs3_run f3 rfl rfl
            (dwalk_flat_step hs4_run f4 rfl rfl
              (dwalk_flat_step hs5_run f5 rfl rfl
                (dwalk_flat_step hs6_run f6 rfl rfl
                  (DWalk.last hs7_run f7 rfl hs8_run)))))))
  have hstatus : (s8.readReg64 (argReg 0)).toNat = Status.OK := by
    change (s8.readReg64 (.gpr 0#5)).toNat = 0
    rw [hs8_regs 0#5, hs7_x0]; rfl
  have hres_byte : byteAt (fun p => s8.mem.read8 p) a.out = expectedFlags m a := by
    apply UInt8.eq_of_toBitVec_eq
    change s8.mem.read8 (addr a.out) = (expectedFlags m a).toBitVec
    rw [hs8_mem', read8_write8_eq, expectedFlags_eq m a hIdxLt]
  have hpres : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → s8.mem.read8 p = m p := by
    intro p hnw _
    have hne : p ≠ addr a.out := fun heq => hnw (heq ▸ hOutWr)
    rw [hs8_mem', read8_write8_ne _ _ hne, hadm.memory]
  have hret : Returned e s8 := by
    refine ⟨?_, hs8_sp', ?_, ?_⟩
    · rw [hs8_pc']; rfl
    · intro k hk1 hk2
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      change s8.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs8_regs, hs7_other _ hne0, hs6_regs, hs5_other _ hne3, hs4_other _ hne5,
        hs3_other _ hne5, hs2_other _ hne4, hs1_other _ hne3]
    · change s8.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
      rw [hs8_regs 18#5, hs7_other 18#5 (by decide), hs6_regs 18#5, hs5_other 18#5 (by decide),
        hs4_other 18#5 (by decide), hs3_other 18#5 (by decide), hs2_other 18#5 (by decide),
        hs1_other 18#5 (by decide)]
  -- Trace projection
  have hda0 : (e.mkEvent i0 e.state).accesses = [⟨false, addr a.flags, 1⟩] := by
    rw [hMkEv]; simp [mkEv, dataAccesses, i0, evalAddrMode, hX0]
  have hda1 : (e.mkEvent i1 s1).accesses = [⟨false, addr a.flag_index, 8⟩] := by
    rw [hMkEv]; simp [mkEv, dataAccesses, i1, evalAddrMode, hs1_x1]
  have hda2 : (e.mkEvent i2 s2).accesses = [] := by rw [hMkEv]; rfl
  have hda3 : (e.mkEvent i3 s3).accesses = [] := by rw [hMkEv]; rfl
  have hda4 : (e.mkEvent i4 s4).accesses = [] := by rw [hMkEv]; rfl
  have hda5 : (e.mkEvent i5 s5).accesses = [⟨true, addr a.out, 1⟩] := by
    rw [hMkEv]; simp [mkEv, dataAccesses, i5, evalAddrMode, hs5_x2]
  have hda6 : (e.mkEvent i6 s6).accesses = [] := by rw [hMkEv]; rfl
  have hda7 : (e.mkEvent i7 s7).accesses = [] := by rw [hMkEv]; rfl
  have hreads_eq : (project e s8 evs).reads =
      ([addr a.flags] ++ (List.range 8).map fun j => addr a.flag_index + BitVec.ofNat 64 j).filter
        (nonStackImageFilter e) := by
    dsimp only [project, Contract.dataBytes]
    have hfl : evs.flatMap Event.accesses =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] := by
      simp [evs, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
    rw [hfl]
    have hflt : ([⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] :
        List DataAccess).filter (fun a => a.write == false) =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩] := rfl
    have hr1 : DataAccess.addresses ⟨false, addr a.flags, 1⟩ = [addr a.flags] := by
      simp [DataAccess.addresses, List.range_succ]
    have hr8 : DataAccess.addresses ⟨false, addr a.flag_index, 8⟩ =
        (List.range 8).map (fun j => addr a.flag_index + BitVec.ofNat 64 j) := rfl
    rw [hflt, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hr1, hr8]
    rfl
  have hout_nsi : nonStackImageFilter e (addr a.out) = true := by
    have hns : ¬Contract.stack e (addr a.out) := fun h => (hadm.stackApart _ h).2.2 hOutWr
    have hni : ¬Contract.image e (addr a.out) := fun h => hadm.dataApart _ hOutWr h
    simp [nonStackImageFilter, hns, hni]
  have hwrites_eq : (project e s8 evs).writes = [addr a.out] := by
    dsimp only [project, Contract.dataBytes]
    have hfl : evs.flatMap Event.accesses =
        [⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] := by
      simp [evs, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7]
    rw [hfl]
    have hflt : ([⟨false, addr a.flags, 1⟩, ⟨false, addr a.flag_index, 8⟩, ⟨true, addr a.out, 1⟩] :
        List DataAccess).filter (fun a => a.write == true) = [⟨true, addr a.out, 1⟩] := rfl
    have hw1 : DataAccess.addresses ⟨true, addr a.out, 1⟩ = [addr a.out] := by
      simp [DataAccess.addresses, List.range_succ]
    rw [hflt, List.flatMap_cons, List.flatMap_nil, List.append_nil, hw1]
    change ([addr a.out].filter (nonStackImageFilter e)) = [addr a.out]
    simp [hout_nsi]
  have hcalls_eq : (project e s8 evs).calls = [] := by
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hMkEv, mkEv, callTarget]
  have hstk0 : (project e s8 evs).stack = 0 := by
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hMkEv, mkEv, hs1_sp', hs2_sp', hs3_sp', hs4_sp', hs5_sp', hs6_sp', hs7_sp']
  have hreads_ok : ∀ p ∈ (project e s8 evs).reads, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    rw [hreads_eq, List.mem_filter] at hp
    rcases List.mem_append.mp hp.1 with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      subst h1
      exact Or.inl (Or.inl (within_singleton hFlagsFit))
    · rw [List.mem_map] at h2
      rcases h2 with ⟨j, hj, rfl⟩
      exact Or.inl (Or.inr (by
        change Within a.flag_index 8 (addr a.flag_index + BitVec.ofNat 64 j)
        simpa using addr_within_sub hIdxFit (off := 0) (by omega) (List.mem_range.mp hj)))
  have hwrites_ok : ∀ p ∈ (project e s8 evs).writes, spec.writable m a p := by
    intro p hp
    rw [hwrites_eq] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hOutWr
  refine ⟨s8, evs, hwalk, ?_, hret, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
  exact
    { result := ⟨hstatus, hres_byte⟩
      writes := fun p hp => Or.inl (hwrites_ok p hp)
      reads := fun p hp => (hreads_ok p hp).elim Or.inl (fun hw => Or.inr (Or.inl hw))
      unchanged := fun p hnw _ hns => hpres p hnw hns
      rollback := fun h => absurd hstatus h
      noFailedEffects := fun h => absurd hstatus h
      calls := by rw [hcalls_eq]; simp
      stack := by rw [hstk0]; change 0 ≤ 0; omega
      steps := by simp [project, evs, stepBound]
      effects := rfl }

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _ hex1 hex2
  obtain ⟨f1', evs1, hwalk1, _, _, hrd1, hwr1, hcl1, heff1, hst1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f2', evs2, hwalk2, _, _, hrd2, hwr2, hcl2, heff2, hst2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ := nonStackImageFilter_eq hpub
  refine ⟨?_, ?_, hcl1.trans hcl2.symm, heff1.trans heff2.symm, hst1.trans hst2.symm⟩
  · rw [hrd1, hrd2, hfilt]
  · rw [hwr1, hwr2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let mem0 := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if Within a.flags 1 p then some (some Perm.ro, 0x05#8)
        else if Within a.flag_index 8 p then
          some (some Perm.ro, if p = addr a.flag_index then 3#8 else 0#8)
        else if Within a.out 1 p then some (some Perm.rw, 0#8)
        else mem0.cells p }
  let regs : RegFile :=
    (((RegFile.empty.write 0#5 (addr a.flags)).write 1#5 (addr a.flag_index)).write 2#5 (addr a.out)).write 30#5 0x4000#64
  let st : Arm64.State :=
    { regs := regs, sp := 0x10000#64, pc := base, pstate := default, mem := mem, status := .Running }
  let e : Env :=
    { base := base
      textBytes := 4 * words0.size
      entryOffset := 0
      stackBytes := 0
      prog := prog
      mkEvent := mkEv
      calleeName := fun _ => ""
      state := st }
  have hload0 : prog.CodeLoaded mem0 := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
  have hload : prog.CodeLoaded mem := by
    have hL0 := hload0
    rw [Arm64.Program.CodeLoaded] at hL0
    obtain ⟨halign, hfit, hbytes⟩ := hL0
    rw [Arm64.Program.CodeLoaded]
    refine ⟨halign, hfit, fun j hj => ?_⟩
    have hj_len : j < 32 := by
      simpa [prog, ofWords_code_length, Array.length_toList, words0_size] using hj
    have hadd_lt : (base + BitVec.ofNat 64 j).toNat = 0x1000 + j := by
      have hj64 : j < 2 ^ 64 := by omega
      simp [base, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64,
        Nat.mod_eq_of_lt (by omega : 0x1000 + j < 2 ^ 64)]
    have hcell : mem.cells (base + BitVec.ofNat 64 j) = mem0.cells (base + BitVec.ofNat 64 j) := by
      have h1 : ¬Within a.flags 1 (base + BitVec.ofNat 64 j) := by
        unfold Within; rw [hadd_lt]; dsimp only [a]; omega
      have h2 : ¬Within a.flag_index 8 (base + BitVec.ofNat 64 j) := by
        unfold Within; rw [hadd_lt]; dsimp only [a]; omega
      have h3 : ¬Within a.out 1 (base + BitVec.ofNat 64 j) := by
        unfold Within; rw [hadd_lt]; dsimp only [a]; omega
      simp only [mem, h1, h2, h3, ↓reduceIte]
    have hbase_eq : prog.base = base := rfl
    have hb := hbytes j hj
    rw [hbase_eq] at hb
    rw [hbase_eq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Arm64.Memory.read8, hcell]; exact hb.1
    · simp only [Arm64.Memory.perm, hcell]; exact hb.2.1
    · simp only [Arm64.Memory.isLazyFree, hcell]; exact hb.2.2
  let m : Lantern.Reference.Memory := fun p => mem.read8 p
  have hent : spec.entry m a := by
    refine ⟨by unfold Fits a; decide, by decide, by unfold Fits a; decide, ?_,
      by unfold Fits a; decide, by unfold Apart a; decide, by unfold Apart a; decide⟩
    have h0 : m (addr a.flag_index) = 3#8 := by
      change mem.read8 (addr a.flag_index) = 3#8
      have hnw : ¬Within a.flags 1 (addr a.flag_index) := by unfold Within a; decide
      have hw : Within a.flag_index 8 (addr a.flag_index) := by unfold Within a; decide
      simp [Arm64.Memory.read8, mem, hnw, hw]
    have hnz : ∀ j, 1 ≤ j → j < 8 → m (addr (a.flag_index + j)) = 0#8 := by
      intro j hj1 hj8
      change mem.read8 (addr (a.flag_index + j)) = 0#8
      have hnw : ¬Within a.flags 1 (addr (a.flag_index + j)) := by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [a]; omega)]
        dsimp only [a]; omega
      have hw : Within a.flag_index 8 (addr (a.flag_index + j)) := by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [a]; omega)]
        dsimp only [a]; omega
      have hne : addr (a.flag_index + j) ≠ addr a.flag_index := by
        intro h
        have ht := congrArg BitVec.toNat h
        simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by dsimp only [a]; omega), Nat.mod_eq_of_lt (by dsimp only [a]; omega)] at ht
        omega
      simp [Arm64.Memory.read8, mem, hnw, hw, hne]
    have hb0 : (byteAt m a.flag_index).toNat = 3 := by simp only [byteAt, h0]; rfl
    have hb : ∀ j, 1 ≤ j → j < 8 → (byteAt m (a.flag_index + j)).toNat = 0 := by
      intro j hj1 hj8; simp only [byteAt, hnz j hj1 hj8]; rfl
    have h3 : u64At m a.flag_index = 3 := by
      simp only [u64At, readLE, Nat.add_assoc, hb0, hb 1 (by omega) (by omega),
        hb 2 (by omega) (by omega), hb 3 (by omega) (by omega), hb 4 (by omega) (by omega),
        hb 5 (by omega) (by omega), hb 6 (by omega) (by omega), hb 7 (by omega) (by omega)]
    rw [h3]; decide
  refine ⟨e, m, a, hent, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  refine
    { loaded := hload
      placed := by rw [show e.textBytes = 32 from by simp [e, words0_size]]; decide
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
        have hp' : Within a.out 1 p := hp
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
        · have h' : Within a.flags 1 p := h
          have hcell : mem.cells p = some (some Perm.ro, 0x05#8) := by
            dsimp only [mem]; simp [h']
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, e, st]
          rw [hcell]; rfl
        · have h' : Within a.flag_index 8 p := h
          have hnw : ¬Within a.flags 1 p := by
            unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
          have hcell : mem.cells p = some (some Perm.ro, if p = addr a.flag_index then 3#8 else 0#8) := by
            dsimp only [mem]; simp [hnw, h']
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Memory.rawPerm, e, st]
          rw [hcell]; rfl
      writePerm := fun p hp => by
        have h' : Within a.out 1 p := hp
        have hnw1 : ¬Within a.flags 1 p := by
          unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
        have hnw2 : ¬Within a.flag_index 8 p := by
          unfold Within at h' ⊢; dsimp only [a] at h' ⊢; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hnw1, hnw2, h']
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
          Arm64.Memory.rawPerm, e, st]
        rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_add_flag

namespace Lantern.ARM64.lantern_add_flag

abbrev machine : Lantern.Contract.Machine Lantern.Reference.AddFlag.Args :=
  Lantern.Proofs.ARM64.lantern_add_flag.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.AddFlag.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_add_flag.stepBound

theorem equal : Lantern.Reference.AddFlag.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_add_flag.equal

theorem publicTrace : Lantern.Reference.AddFlag.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_add_flag.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.AddFlag.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_add_flag.nonVacuity

end Lantern.ARM64.lantern_add_flag
