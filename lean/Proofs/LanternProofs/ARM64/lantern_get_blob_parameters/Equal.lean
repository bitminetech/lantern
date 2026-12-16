import LanternReference.GetBlobParameters
import LanternModels.ARM64.lantern_get_blob_parametersImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_get_blob_parameters` on ARM64
(`Armv8.0-A`, AAPCS64), across `fulu..gloas` forks, both `mainnet` and `minimal`
presets, and all 3 OSes (`linux`, `windows`, `macos`), covering all 7 guarantee
groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.ARM64.lantern_get_blob_parameters

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_get_blob_parameters
open Lantern.Reference
open Lantern.Reference.GetBlobParameters
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev Args := Lantern.Reference.GetBlobParameters.Args
abbrev spec := Lantern.Reference.GetBlobParameters.spec
abbrev argsList := Lantern.Reference.GetBlobParameters.argsList

/-- Worst-case instruction count: 3 entry + 32 * 6 loop + 1 final cbz + 5 fallback = 201. -/
def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 201

def callTarget (i : Arm64.Instr) (s : Arm64.State) : Option (BitVec 64) :=
  match i with
  | .bl offset => some (s.pc + offset)
  | .blr rn => some (s.readReg64 rn)
  | _ => none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

/-! ### Decoded AArch64 Instructions -/

private def i0  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
private def i1  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0x190#64)
private def i2  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 1#5) 0x198#12 false
private def i3  : Arm64.Instr := .cbz .W64 false (.gpr 4#5) 0x28#64
private def i4  : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 4#5) (.gpr 4#5) 1#12 false
private def i5  : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 5#5) (.gpr 4#5) .LSL 4
private def i6  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.Offset (.gpr 6#5) 0#64)
private def i7  : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 7#5) .LSL 0
private def i8  : Arm64.Instr := .bCond .CC 0xffffffffffffffec#64
private def i9  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 6#5) 8#64)
private def i10 : Arm64.Instr := .stp .W64 (.gpr 7#5) (.gpr 8#5) (.Offset (.gpr 2#5) 0#64)
private def i11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i12 : Arm64.Instr := .ret (.gpr 30#5)
private def i13 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 7#5) (.Offset (.gpr 1#5) 0x50#64)
private def i14 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 1#5) 0xd0#64)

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
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide
private theorem dec13 : Arm64.decode words0[13] = some i13 := by decide
private theorem dec14 : Arm64.decode words0[14] = some i14 := by decide
private theorem dec15 : Arm64.decode words0[15] = some i10 := by decide
private theorem dec16 : Arm64.decode words0[16] = some i11 := by decide
private theorem dec17 : Arm64.decode words0[17] = some i12 := by decide

private theorem words0_size : words0.size = 18 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ### Memory & Arithmetic Helpers -/

private theorem canRead8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hperm
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem canWrite8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true) :
    m.canWrite (addr a) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  refine (hperm _ ?_).2
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  have hnoty : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnoty]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, husum]
  by_cases h : y.toNat ≤ x.toNat
  · have hge : 2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat := by omega
    simp [h, hge]
  · have hlt : ¬(2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) := by omega
    simp [h, hlt]

private theorem sub_imm_eq_addWithCarry (x : BitVec 64) (imm : Nat) (himm : imm < 2 ^ 64) :
    (AddWithCarry64 x (~~~(BitVec.ofNat 64 imm)) true).1 = x - BitVec.ofNat 64 imm := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~(BitVec.ofNat 64 imm)).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]
  change (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 =
    (x - BitVec.ofNat 64 imm).toNat
  have hn65 : ((~~~(BitVec.ofNat 64 imm)).setWidth 65).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65).toNat =
      2 ^ 64 - 1 - imm + x.toNat := by
    rw [BitVec.toNat_add, hn65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 - imm + x.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [husum, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]

private theorem codeLoaded_write64 {prog : Arm64.Program} {m : Arm64.Memory}
    {a : Nat} (hfit : Fits a 8) (v : BitVec 64)
    (hl : prog.CodeLoaded m)
    (hapart : ∀ q, Within a 8 q → ¬Within prog.base.toNat prog.code.length q) :
    prog.CodeLoaded (m.write64 (addr a) v) := by
  unfold Arm64.Program.CodeLoaded at hl ⊢
  rcases hl with ⟨halign, hplaced, hbytes⟩
  refine ⟨halign, hplaced, fun i hi => ?_⟩
  have hq : ¬Within a 8 (prog.base + BitVec.ofNat 64 i) := by
    intro hw
    apply hapart _ hw
    unfold Within
    have hbl : prog.base.toNat + prog.code.length ≤ 2 ^ 64 := hplaced
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hbytes i hi with ⟨hr, hp, hf⟩
  exact ⟨by rw [read8_write64_outside m a hfit v _ hq]; exact hr,
         by rw [perm_write64]; exact hp,
         isLazyFree_write64_false m (addr a) _ v hf⟩

private theorem holdsU64_write64 (mem : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    HoldsU64 (fun p => (mem.write64 (addr a) v).read8 p) a v.toNat := by
  exact ⟨v.isLt, readLE_write64 mem a v hfit⟩

private theorem holdsU64_write64_disjoint (mem : Arm64.Memory) (a0 a1 : Nat) (v0 v1 : BitVec 64)
    (hdisj : a0 + 8 ≤ a1) (hf0 : Fits a0 8) (hf1 : Fits a1 8) :
    HoldsU64 (fun p => ((mem.write64 (addr a0) v0).write64 (addr a1) v1).read8 p) a0 v0.toNat := by
  have h0 := holdsU64_write64 mem a0 v0 hf0
  have hout : ∀ j < 8, ((mem.write64 (addr a0) v0).write64 (addr a1) v1).read8 (addr (a0 + j)) =
      (mem.write64 (addr a0) v0).read8 (addr (a0 + j)) := by
    intro j hj
    exact read8_write64_outside _ a1 hf1 v1 (addr (a0 + j)) (by
      unfold Within; simp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]
      omega)
  have hrec : ∀ w off, off + w ≤ 8 →
      readLE (fun p => ((mem.write64 (addr a0) v0).write64 (addr a1) v1).read8 p) (a0 + off) w =
      readLE (fun p => (mem.write64 (addr a0) v0).read8 p) (a0 + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ihw =>
      intro off hoffw
      simp only [readLE, byteAt]
      have h1 := hout off (by omega)
      have h2 := ihw (off + 1) (by omega)
      rw [Nat.add_assoc, h1, h2]
  exact ⟨h0.1, (hrec 8 0 (by omega)).trans h0.2⟩

private theorem fetch_at_word (e : Env) (m : Arm64.Memory) (k : Nat) (hk : k < words0.size)
    (ins : Arm64.Instr) (hdec : Arm64.decode words0[k] = some ins)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hload : e.prog.CodeLoaded m) (hpc : e.state.pc = e.base + BitVec.ofNat 64 (4 * k)) :
    e.prog.fetchMem m e.state.pc = some ins := by
  rw [← hdec, hpc, hprog]
  exact fetch_word_at e.base words0 m (hprog ▸ hload) ⟨k, hk⟩

/-! ### Per-Instruction Step Lemmas -/

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State) (rt rn : BitVec 5)
    (off : BitVec 64) (hrt : rt ≠ 31#5) (hcan : s.mem.canRead (s.readReg64 (.gpr rn) + off) 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 (s.readReg64 (.gpr rn) + off) ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsp : checkAddrSPAligned s (.Offset (.gpr rn) off) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, hsp, evalAddrMode,
    Arm64.State.writeReg, Arm64.MemWidth.bytes, Arm64.Memory.readSized, hcan,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s rt hrt _

private theorem step_add_imm (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 1#5) + 0x198#64 ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (0x198#12 : BitVec 12).zeroExtend 64 = 0x198#64 := rfl
  unfold Arm64.Program.evalInst i2 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte, addWithCarry64_false_res]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 5#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i3 s
    s'.pc = (if s.readReg64 (.gpr 4#5) == 0#64 then s.pc + 0x28#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases h0 : (s.readReg64 (.gpr 4#5) == 0#64) = true
  · have heq : prog.evalInst i3 s = s.setPC (s.pc + 0x28#64) := by
      simp [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg, h0]
    rw [heq, h0]; simp only [↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have h0f : (s.readReg64 (.gpr 4#5) == 0#64) = false := Bool.eq_false_iff.mpr h0
    have heq : prog.evalInst i3 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, Arm64.State.readReg, h0f]
    rw [heq, h0f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) - 1#64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (1#12 : BitVec 12).zeroExtend 64 = 1#64 := rfl
  have hsub := sub_imm_eq_addWithCarry (s.readReg64 (.gpr 4#5)) 1 (by decide)
  unfold Arm64.Program.evalInst i4 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 5#5) + (s.readReg64 (.gpr 4#5) <<< 4) ∧
    (∀ k : BitVec 5, k ≠ 6#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr 4#5)) .LSL 4 = s.readReg64 (.gpr 4#5) <<< 4 := by
    simp [shiftVal, shift64]
  unfold Arm64.Program.evalInst i5 Arm64.execInstWithSvc execAddSubShift evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [hsh, Bool.false_eq_true, ↓reduceIte, addWithCarry64_false_res]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 6#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 7#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr 7#5)) .LSL 0 = s.readReg64 (.gpr 7#5) := by
    simp [shiftVal, shift64]
  simp only [Arm64.Program.evalInst, i7, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.advancePC, hsh]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact addWithCarry64_sub_c (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 7#5))

private theorem step_bcond_cc (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CC off) s
    s'.pc = (if !s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have hcond : ConditionHolds .CC s.pstate = false := by simp [ConditionHolds, hc]
    have heq : prog.evalInst (.bCond .CC off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hcond]
    rw [heq]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have hcond : ConditionHolds .CC s.pstate = true := by simp [ConditionHolds, hcf]
    have heq : prog.evalInst (.bCond .CC off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, hcond]
    rw [heq]; simp only [hcf, Bool.not_false, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i8 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i8 s
    s'.pc = (if !s.pstate.c then s.pc + 0xffffffffffffffec#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) :=
  step_bcond_cc prog s 0xffffffffffffffec#64

private theorem step_stp (prog : Arm64.Program) (s : Arm64.State)
    (hrun : s.status = .Running)
    (hcw1 : s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true)
    (hcw2 : s.mem.canWrite (s.readReg64 (.gpr 2#5) + 8#64) 8 = true) :
    let ea := s.readReg64 (.gpr 2#5)
    let s' := prog.evalInst i10 s
    s'.status = .Running ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4#64 ∧
    s'.mem = (s.mem.write64 ea (s.readReg64 (.gpr 7#5))).write64 (ea + 8#64) (s.readReg64 (.gpr 8#5)) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsp : checkAddrSPAligned s (.Offset (.gpr 2#5) 0#64) = true := by
    simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
  have hw1 : ∀ (mem : Arm64.Memory) (v : BitVec 64), mem.writeSized .X64 (s.readReg64 (.gpr 2#5) + 0#64) v =
      mem.write64 (s.readReg64 (.gpr 2#5)) v := fun _ _ => by simp; rfl
  have hw2 : ∀ (mem : Arm64.Memory) (v : BitVec 64), mem.writeSized .X64 (s.readReg64 (.gpr 2#5) + 0#64 + 8#64) v =
      mem.write64 (s.readReg64 (.gpr 2#5) + 8#64) v := fun _ _ => by simp; rfl
  have hcw1' : s.mem.canWrite (s.readReg64 (.gpr 2#5) + 0#64) 8 = true := by simpa using hcw1
  have hcw2' : s.mem.canWrite (s.readReg64 (.gpr 2#5) + 0#64 + 8#64) 8 = true := by simpa using hcw2
  have heq : prog.evalInst i10 s =
      (s.setMem ((s.mem.write64 (s.readReg64 (.gpr 2#5)) (s.readReg64 (.gpr 7#5))).write64
        (s.readReg64 (.gpr 2#5) + 8#64) (s.readReg64 (.gpr 8#5)))).advancePC := by
    dsimp only [Arm64.Program.evalInst, i10, execInstWithSvc, execStp, evalAddrMode, MemWidth.bytes]
    simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw1', hcw2', Bool.and_self, hw1, hw2]
  rw [heq]
  exact ⟨by simp [State.advancePC, State.setMem, hrun], rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_mov0 (prog : Arm64.Program) (s : Arm64.State) (hrun : s.status = .Running) :
    let s' := prog.evalInst i11 s
    s'.status = .Running ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧ s'.pc = s.pc + 4#64 ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have himm : BitVec.zeroExtend 64 0#16 <<< 0 = 0#64 := by decide
  have heq : prog.evalInst i11 s = (s.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [Arm64.Program.evalInst, execInstWithSvc, i11, execMoveWide, State.writeReg]
    rw [himm]
  rw [heq]
  refine ⟨by simp [State.advancePC, State.writeReg64, hrun], rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · exact writeReg64_readReg64_same _ 0#5 (by decide) _
  · exact writeReg64_readReg64_diff _ 0#5 k _ hk

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i12 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp [Arm64.Program.evalInst, i12, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact fun _ => rfl

/-! ### Trace Accesses, Step Counts & Evaluation -/

def loopAccesses (m : Lantern.Reference.Memory) (a : Args) : Nat → List DataAccess
  | 0 =>
    [⟨false, addr (a.config + electraForkEpochOffset), 8⟩,
     ⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩,
     ⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩]
  | k + 1 =>
    if blobEntryEpoch m a.config k ≤ u64At m a.epoch then
      [⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩,
       ⟨false, addr (a.config + blobScheduleOffset + 16 * k + 8), 8⟩,
       ⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩]
    else
      [⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩] ++ loopAccesses m a k

def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat
  | 0 => 6
  | k + 1 =>
    if blobEntryEpoch m a.config k ≤ u64At m a.epoch then 10
    else 6 + loopSteps m a k

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ k, loopSteps m a k ≤ 6 * k + 6
  | 0 => by simp [loopSteps]
  | k + 1 => by
    unfold loopSteps
    split
    · omega
    · have := loopSteps_le m a k; omega

def atWord (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (4*i)

def loopPCs (b : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) : Nat → List (BitVec 64)
  | 0 => [3,13,14,15,16,17].map (atWord b)
  | k + 1 =>
    [3,4,5,6,7,8].map (atWord b) ++
      if blobEntryEpoch m a.config k ≤ u64At m a.epoch then [9,10,11,12].map (atWord b)
      else loopPCs b m a k

def pcs (b : BitVec 64) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,1,2].map (atWord b) ++ loopPCs b m a (blobScheduleCount m a.config)

def Writes (e : Env) (a : Args) (f : Arm64.State) : Prop :=
  ∃ x y, f.mem = (e.state.mem.write64 (addr a.out) x).write64 (addr (a.out + 8)) y

def floatingState (s : Arm64.State) := (s.vregs, s.fpsr)

private def scalarInstruction : Arm64.Instr → Bool
  | .ldr .. | .str .. | .moveWide .. | .addSubImm .. | .addSubShift ..
  | .stp .. | .b .. | .bCond .. | .cbz .. | .ret .. => true
  | _ => false

private theorem floatingState_writeReg64 (s : Arm64.State) (reg : Arm64.Reg) (v : BitVec 64) :
    floatingState (s.writeReg64 reg v) = floatingState s := rfl

private theorem floatingState_writeReg (s : Arm64.State) (width : Width) (reg : Arm64.Reg)
    (v : BitVec 64) : floatingState (s.writeReg width reg v) = floatingState s := rfl

private theorem floatingState_advancePC (s : Arm64.State) :
    floatingState s.advancePC = floatingState s := rfl

private theorem floatingState_setPState (s : Arm64.State) (ps : PState) :
    floatingState (s.setPState ps) = floatingState s := rfl

private theorem floatingState_setMem (s : Arm64.State) (mem : Arm64.Memory) :
    floatingState (s.setMem mem) = floatingState s := rfl

private theorem exec_preserves_floating (prog : Arm64.Program) (i : Arm64.Instr)
    (s : Arm64.State) (h : scalarInstruction i = true) :
    floatingState (prog.evalInst i s) = floatingState s := by
  cases i <;> simp only [scalarInstruction] at h <;> try contradiction
  all_goals simp only [Arm64.Program.evalInst, execInstWithSvc, execLdr, execStr, execStp,
    execAddSubImm, execAddSubShift, execMoveWide, floatingState_advancePC,
    floatingState_writeReg]
  all_goals repeat' first | rfl | split
private def PreservingWalk (prog : Arm64.Program) (mkEvent : Arm64.Instr → Arm64.State → Event)
    (depth : Nat) (s f : Arm64.State) (evs : List Event) : Prop :=
  DWalk prog mkEvent depth s f evs ∧ floatingState f = floatingState s

private theorem PreservingWalk.last {prog : Arm64.Program} {mkEvent : Arm64.Instr → Arm64.State → Event}
    {s : Arm64.State} {i : Arm64.Instr}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (ret : isReturn i = true) (alive : (prog.evalInst i s).status = .Running)
    (scalar : scalarInstruction i = true) :
    PreservingWalk prog mkEvent 0 s (prog.evalInst i s) [mkEvent i s] :=
  ⟨DWalk.last running fetched ret alive, exec_preserves_floating prog i s scalar⟩

private theorem dwalk_step_nc {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s f : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (hrun : s.status = .Running) (hf : prog.fetchMem s.mem s.pc = some i)
    (hnc : isCall i = false) (hnr : isReturn i = false)
    (rest : PreservingWalk prog mkEv 0 (prog.evalInst i s) f evs)
    (scalar : scalarInstruction i = true) :
    PreservingWalk prog mkEv 0 s f (mkEv i s :: evs) := by
  have hd : depthAfter i 0 = 0 := by simp [depthAfter, hnc, hnr]
  refine ⟨.step hrun hf (fun h => by simp [hnr] at h) (by rw [hd]; exact rest.1), ?_⟩
  exact rest.2.trans (exec_preserves_floating prog i s scalar)

private theorem eval_epilogue (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s : Arm64.State) (widx : Nat) (hwidx : widx = 10 ∨ widx = 15)
    (v0 v1 : Nat) (hv0 : v0 < 2 ^ 64) (hv1 : v1 < 2 ^ 64)
    (hload : e.prog.CodeLoaded s.mem)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (htb : e.textBytes = 4 * words0.size)
    (hmkEv : e.mkEvent = mkEv)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * widx))
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx7 : s.readReg64 (.gpr 7#5) = BitVec.ofNat 64 v0)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 v1)
    (hsp : s.sp = e.state.sp)
    (hk_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s.readReg64 (.gpr k) = e.state.readReg64 (.gpr k))
    (hmem_eq : ∀ p, s.mem.read8 p = m p)
    (hm_eq : s.mem = e.state.mem)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, PreservingWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 3 ∧ Writes e a f ∧
      evs.map Event.pc = [widx,widx+1,widx+2].map (atWord e.base) ∧
      f.status = .Running ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e f ∧
      HoldsU64 (fun p => f.mem.read8 p) a.out v0 ∧
      HoldsU64 (fun p => f.mem.read8 p) (a.out + 8) v1 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      evs.flatMap Event.accesses = [⟨true, addr a.out, 8⟩, ⟨true, addr (a.out + 8), 8⟩] ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) := by
  have hfit_o : Fits a.out 16 := hent.2.2.2.2.2.1
  have hfit_o0 : Fits a.out 8 := by unfold Fits at *; omega
  have hfit_o8 : Fits (a.out + 8) 8 := by unfold Fits at *; omega
  have hadd8 : addr a.out + 8#64 = addr (a.out + 8) :=
    addr_add_nat a.out 8 (by unfold Fits at *; omega)
  have hcw1 : s.mem.canWrite (addr a.out) 8 = true := by
    rw [hm_eq]
    apply canWrite8_of_perm hfit_o0
    intro p hp
    exact hadm.writePerm p (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)
  have hcw2 : s.mem.canWrite (addr a.out + 8#64) 8 = true := by
    rw [hm_eq, hadd8]
    apply canWrite8_of_perm hfit_o8
    intro p hp
    exact hadm.writePerm p (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)

  have hlt_w0 : widx < words0.size := by rw [words0_size]; rcases hwidx with rfl | rfl <;> decide
  have hlt_w1 : widx + 1 < words0.size := by rw [words0_size]; rcases hwidx with rfl | rfl <;> decide
  have hlt_w2 : widx + 2 < words0.size := by rw [words0_size]; rcases hwidx with rfl | rfl <;> decide
  have hdec_stp : Arm64.decode (words0[widx]'hlt_w0) = some i10 := by
    rcases hwidx with rfl | rfl <;> first | exact dec10 | exact dec15
  have hdec_mov : Arm64.decode (words0[widx + 1]'hlt_w1) = some i11 := by
    rcases hwidx with rfl | rfl <;> first | exact dec11 | exact dec16
  have hdec_ret : Arm64.decode (words0[widx + 2]'hlt_w2) = some i12 := by
    rcases hwidx with rfl | rfl <;> first | exact dec12 | exact dec17

  have hfetch_stp : e.prog.fetchMem s.mem s.pc = some i10 := by
    rw [← hdec_stp, hpc, hprog]
    exact fetch_word_at e.base words0 s.mem (hprog ▸ hload) ⟨widx, by rw [words0_size]; rcases hwidx with rfl | rfl <;> decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i10 s := ⟨_, rfl⟩
  have hst1 := step_stp e.prog s hrun (by rw [hx2]; exact hcw1) (by rw [hx2]; exact hcw2)
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_run, hs1_sp0, hs1_pc0, hs1_mem0, hs1_regs⟩ := hst1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (widx + 1)) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]
    congr 1; rcases hwidx with rfl | rfl <;> decide
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_mem : s1.mem = (s.mem.write64 (addr a.out) (BitVec.ofNat 64 v0)).write64
      (addr (a.out + 8)) (BitVec.ofNat 64 v1) := by
    rw [hs1_mem0, hx2, hadd8, hx7, hx8]
  have hlen : e.prog.code.length = 4 * words0.size := by rw [hprog, ofWords_code_length, Array.length_toList]
  have hbase : e.prog.base = e.base := by rw [hprog]; rfl
  have hap0 : ∀ q, Within a.out 8 q → ¬Within e.prog.base.toNat e.prog.code.length q := by
    intro q hq hc
    apply hadm.dataApart q (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)
    unfold Contract.image
    rw [htb, ← hlen, ← hbase]
    exact hc
  have hap8 : ∀ q, Within (a.out + 8) 8 q → ¬Within e.prog.base.toNat e.prog.code.length q := by
    intro q hq hc
    apply hadm.dataApart q (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)
    unfold Contract.image
    rw [htb, ← hlen, ← hbase]
    exact hc
  have hs1_load : e.prog.CodeLoaded s1.mem := by
    rw [hs1_mem]
    exact codeLoaded_write64 hfit_o8 _ (codeLoaded_write64 hfit_o0 _ hload hap0) hap8
  have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs1_regs k, hk_kept k hk1 hk2]

  have hfetch_mov : e.prog.fetchMem s1.mem s1.pc = some i11 := by
    rw [← hdec_mov, hs1_pc, hprog]
    exact fetch_word_at e.base words0 s1.mem (hprog ▸ hs1_load) ⟨widx + 1, by rw [words0_size]; rcases hwidx with rfl | rfl <;> decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i11 s1 := ⟨_, rfl⟩
  have hst2 := step_mov0 e.prog s1 hs1_run
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_run, hs2_mem, hs2_sp0, hs2_pc0, hs2_x0, hs2_regs⟩ := hst2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * (widx + 2)) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]
    congr 1; rcases hwidx with rfl | rfl <;> decide
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s2.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs2_regs k (by intro h; subst h; simp at hk1), hs1_kept k hk1 hk2]

  have hfetch_ret : e.prog.fetchMem s2.mem s2.pc = some i12 := by
    rw [← hdec_ret, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 s1.mem (hprog ▸ hs1_load) ⟨widx + 2, by rw [words0_size]; rcases hwidx with rfl | rfl <;> decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i12 s2 := ⟨_, rfl⟩
  have hst3 := step_ret e.prog s2
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_pc, hs3_mem, hs3_run0, hs3_sp0, hs3_regs⟩ := hst3
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_ret : Returned e s3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs3_pc]; exact hs2_kept 30#5 (by decide) (by decide)
    · rw [hs3_sp0, hs2_sp]
    · intro k hk1 hk2
      dsimp only [argReg]
      rw [hs3_regs (BitVec.ofNat 5 k)]
      exact hs2_kept (BitVec.ofNat 5 k)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    · dsimp only [argReg]
      rw [hs3_regs 18#5]; exact hs2_kept 18#5 (by decide) (by decide)

  have hwalk : PreservingWalk e.prog e.mkEvent 0 s s3
      [e.mkEvent i10 s, e.mkEvent i11 s1, e.mkEvent i12 s2] := by
    refine dwalk_step_nc hrun hfetch_stp rfl rfl ?_ rfl
    rw [← hs1_eq]
    refine dwalk_step_nc hs1_run hfetch_mov rfl rfl ?_ rfl
    rw [← hs2_eq]
    rw [hs3_eq]
    exact PreservingWalk.last hs2_run hfetch_ret rfl (by rw [← hs3_eq]; exact hs3_run) rfl

  have hmem_s3 : s3.mem = (s.mem.write64 (addr a.out) (BitVec.ofNat 64 v0)).write64
      (addr (a.out + 8)) (BitVec.ofNat 64 v1) := by
    rw [hs3_mem, hs2_mem, hs1_mem]
  refine ⟨s3, _, hwalk, rfl, ⟨_,_,by rw [hmem_s3,hm_eq]⟩, by simp only [List.map_cons,List.map_nil,hmkEv,mkEv,hpc,hs1_pc,hs2_pc,atWord], hs3_run, ?_, hs3_ret, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [argReg]; rw [hs3_regs 0#5, hs2_x0]; rfl
  · rw [hmem_s3]
    have h0 := holdsU64_write64_disjoint s.mem a.out (a.out + 8)
      (BitVec.ofNat 64 v0) (BitVec.ofNat 64 v1) (by omega) hfit_o0 hfit_o8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv0] at h0
    exact h0
  · rw [hmem_s3]
    have h8 := holdsU64_write64 (s.mem.write64 (addr a.out) (BitVec.ofNat 64 v0))
      (a.out + 8) (BitVec.ofNat 64 v1) hfit_o8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv1] at h8
    exact h8
  · intro p hp
    rw [hmem_s3, read8_write64_outside _ (a.out + 8) hfit_o8 _ p (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega),
      read8_write64_outside _ a.out hfit_o0 _ p (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)]
    exact hmem_eq p
  · rw [hmkEv]
    simp [mkEv, i10, i11, i12, dataAccesses, Arm64.evalAddrMode, hx2, hadd8]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hmkEv] <;> rfl
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl <;> rw [hmkEv]
    · exact hsp
    · exact hs1_sp
    · exact hs2_sp

private theorem eval_loop (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hprog : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (htb : e.textBytes = 4 * words0.size)
    (hmkEv : e.mkEvent = mkEv)
    (hmem_eq : ∀ p, e.state.mem.read8 p = m p)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ k, k ≤ blobScheduleMax → ∀ s : Arm64.State,
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * 3) →
      s.mem = e.state.mem →
      s.readReg64 (.gpr 1#5) = addr a.config →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k →
      s.readReg64 (.gpr 5#5) = addr (a.config + blobScheduleOffset) →
      s.sp = e.state.sp →
      (∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s.readReg64 (.gpr g) = e.state.readReg64 (.gpr g)) →
      ∃ f evs, PreservingWalk e.prog e.mkEvent 0 s f evs ∧
        evs.length = loopSteps m a k ∧ Writes e a f ∧
        evs.map Event.pc = loopPCs e.base m a k ∧
        f.status = .Running ∧
        (f.readReg64 (argReg 0)).toNat = Status.OK ∧
        Returned e f ∧
        HoldsU64 (fun p => f.mem.read8 p) a.out (scanSchedule m a.config (u64At m a.epoch) k).1 ∧
        HoldsU64 (fun p => f.mem.read8 p) (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) k).2 ∧
        (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
        evs.flatMap Event.accesses = loopAccesses m a k ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp)
  | 0, _, s, hrun, hpc, hmem, hx1, hx2, hx3, hx4, hx5, hsp, hk_kept => by
    have hfit_c : Fits a.config configSize := hent.2.2.2.1
    have hfit80 : Fits (a.config + electraForkEpochOffset) 8 := by
      unfold Fits configSize electraForkEpochOffset at *; omega
    have hfit208 : Fits (a.config + maxBlobsPerBlockElectraOffset) 8 := by
      unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega
    have haddr80 : addr a.config + 0x50#64 = addr (a.config + electraForkEpochOffset) :=
      addr_add_nat a.config electraForkEpochOffset (by unfold Fits configSize electraForkEpochOffset at *; omega)
    have haddr208 : addr a.config + 0xd0#64 = addr (a.config + maxBlobsPerBlockElectraOffset) :=
      addr_add_nat a.config maxBlobsPerBlockElectraOffset (by unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega)
    have hcan80 : s.mem.canRead (addr (a.config + electraForkEpochOffset)) 8 = true := by
      rw [hmem]
      apply canRead8_of_perm hfit80
      intro p hp
      exact hadm.readPerm p (Or.inr (by unfold Within configSize electraForkEpochOffset at *; omega))
    have hcan208 : s.mem.canRead (addr (a.config + maxBlobsPerBlockElectraOffset)) 8 = true := by
      rw [hmem]
      apply canRead8_of_perm hfit208
      intro p hp
      exact hadm.readPerm p (Or.inr (by unfold Within configSize maxBlobsPerBlockElectraOffset at *; omega))

    have hfetch3 : e.prog.fetchMem s.mem s.pc = some i3 := by
      rw [← dec3, hpc, hmem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨3, by rw [words0_size]; decide⟩
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i3 s := ⟨_, rfl⟩
    have hst3 := step_i3 e.prog s
    rw [← hs1_eq] at hst3
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst3
    have hcond : (s.readReg64 (.gpr 4#5) == 0#64) = true := by rw [hx4]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 13) := by
      rw [hs1_pc0, hcond]; simp only [↓reduceIte]; rw [hpc, BitVec.add_assoc]; congr 1
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs, hx2]
    have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs1_regs, hk_kept g hg1 hg2]

    have hfetch13 : e.prog.fetchMem s1.mem s1.pc = some i13 := by
      rw [← dec13, hs1_pc, hs1_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨13, by rw [words0_size]; decide⟩
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i13 s1 := ⟨_, rfl⟩
    have hs2_eq' := hs2_eq; dsimp only [i13] at hs2_eq'
    have hst13 := step_ldr_off e.prog s1 7#5 1#5 0x50#64 (by decide)
      (by rw [hs1_x1, haddr80, hs1_mem]; rw [hmem] at hcan80; exact hcan80)
    rw [← hs2_eq'] at hst13
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x7_0, hs2_regs⟩ := hst13
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 14) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; congr 1
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.config := by rw [hs2_regs 1#5 (by decide), hs1_x1]
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs 2#5 (by decide), hs1_x2]
    have hs2_x7 : s2.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (u64At m (a.config + electraForkEpochOffset)) := by
      rw [hs2_x7_0, hs1_x1, haddr80, hs1_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_eq _,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m _)]
    have hs2_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s2.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs2_regs g (by intro h; subst h; simp at hg1), hs1_kept g hg1 hg2]

    have hfetch14 : e.prog.fetchMem s2.mem s2.pc = some i14 := by
      rw [← dec14, hs2_pc, hs2_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨14, by rw [words0_size]; decide⟩
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i14 s2 := ⟨_, rfl⟩
    have hs3_eq' := hs3_eq; dsimp only [i14] at hs3_eq'
    have hst14 := step_ldr_off e.prog s2 8#5 1#5 0xd0#64 (by decide)
      (by rw [hs2_x1, haddr208, hs2_mem]; rw [hmem] at hcan208; exact hcan208)
    rw [← hs3_eq'] at hst14
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x8_0, hs3_regs⟩ := hst14
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; congr 1
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by rw [hs3_regs 2#5 (by decide), hs2_x2]
    have hs3_x7 : s3.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (u64At m (a.config + electraForkEpochOffset)) := by
      rw [hs3_regs 7#5 (by decide), hs2_x7]
    have hs3_x8 : s3.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
      rw [hs3_x8_0, hs2_x1, haddr208, hs2_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_eq _,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m _)]
    have hs3_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s3.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs3_regs g (by intro h; subst h; simp at hg1), hs2_kept g hg1 hg2]

    obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, wr, pc_ep, hf_run, hf_ok, hf_ret, hf_hold0, hf_hold8, hf_nw,
        hacc_ep, hcalls_ep, hlow_ep⟩ :=
      eval_epilogue e m a s3 15 (Or.inr rfl) _ _ (GetBlobParameters.u64At_lt m _) (GetBlobParameters.u64At_lt m _)
        (hs3_mem ▸ hload) hprog htb hmkEv hs3_run hs3_pc hs3_x2 hs3_x7 hs3_x8 hs3_sp hs3_kept
        (by rw [hs3_mem]; exact hmem_eq) hs3_mem hent hadm

    have hwalk : PreservingWalk e.prog e.mkEvent 0 s f
        (e.mkEvent i3 s :: e.mkEvent i13 s1 :: e.mkEvent i14 s2 :: evs_ep) := by
      refine dwalk_step_nc hrun hfetch3 rfl rfl ?_ rfl
      rw [← hs1_eq]
      refine dwalk_step_nc hs1_run hfetch13 rfl rfl ?_ rfl
      rw [← hs2_eq]
      refine dwalk_step_nc hs2_run hfetch14 rfl rfl ?_ rfl
      rw [← hs3_eq]; exact hwalk_ep

    refine ⟨f, _, hwalk, by simp [hlen_ep, loopSteps], wr,
        by simp only [loopPCs,List.map_cons,List.map_nil,hmkEv,mkEv,hpc,hs1_pc,hs2_pc,pc_ep,atWord], hf_run, hf_ok, hf_ret, hf_hold0, hf_hold8,
      hf_nw, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, hacc_ep, hmkEv]
      simp [mkEv, i3, i13, i14, dataAccesses, Arm64.evalAddrMode, hs1_x1, hs2_x1, haddr80, haddr208,
        loopAccesses]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev
      · rw [hmkEv]; rfl
      · rw [hmkEv]; rfl
      · rw [hmkEv]; rfl
      · exact hcalls_ep ev hev
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | hev
      · rw [hmkEv]; exact hsp
      · rw [hmkEv]; exact hs1_sp
      · rw [hmkEv]; exact hs2_sp
      · exact hlow_ep ev hev

  | k + 1, hk, s, hrun, hpc, hmem, hx1, hx2, hx3, hx4, hx5, hsp, hk_kept => by
    have hfit_c : Fits a.config configSize := hent.2.2.2.1
    have hfit_ep : Fits (a.config + blobScheduleOffset + 16 * k) 8 := by
      unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega
    have hfit_lim : Fits (a.config + blobScheduleOffset + 16 * k + 8) 8 := by
      unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega
    have haddr_ep : addr (a.config + blobScheduleOffset) + (BitVec.ofNat 64 k <<< 4) =
        addr (a.config + blobScheduleOffset + 16 * k) := by
      unfold blobScheduleOffset blobScheduleMax Fits configSize at *
      apply BitVec.eq_of_toNat_eq
      simp [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        Nat.mod_eq_of_lt (by omega : a.config + 408 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * k < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have haddr_lim : addr (a.config + blobScheduleOffset + 16 * k) + 8#64 =
        addr (a.config + blobScheduleOffset + 16 * k + 8) :=
      addr_add_nat _ 8 (by unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega)
    have hcan_ep : s.mem.canRead (addr (a.config + blobScheduleOffset + 16 * k)) 8 = true := by
      rw [hmem]
      apply canRead8_of_perm hfit_ep
      intro p hp
      exact hadm.readPerm p (Or.inr (by unfold Within configSize blobScheduleOffset blobScheduleMax at *; omega))
    have hcan_lim : s.mem.canRead (addr (a.config + blobScheduleOffset + 16 * k + 8)) 8 = true := by
      rw [hmem]
      apply canRead8_of_perm hfit_lim
      intro p hp
      exact hadm.readPerm p (Or.inr (by unfold Within configSize blobScheduleOffset blobScheduleMax at *; omega))

    have hfetch3 : e.prog.fetchMem s.mem s.pc = some i3 := by
      rw [← dec3, hpc, hmem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨3, by rw [words0_size]; decide⟩
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i3 s := ⟨_, rfl⟩
    have hst3 := step_i3 e.prog s
    rw [← hs1_eq] at hst3
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst3
    have hcond_f : (s.readReg64 (.gpr 4#5) == 0#64) = false := by
      rw [hx4]
      unfold blobScheduleMax at hk
      have hlt : k + 1 < 2 ^ 64 := by omega
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs1_pc0, hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpc, BitVec.add_assoc]; congr 1
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs, hx2]
    have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs1_regs, hx3]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (k + 1) := by rw [hs1_regs, hx4]
    have hs1_x5 : s1.readReg64 (.gpr 5#5) = addr (a.config + blobScheduleOffset) := by rw [hs1_regs, hx5]
    have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs1_regs, hk_kept g hg1 hg2]

    have hfetch4 : e.prog.fetchMem s1.mem s1.pc = some i4 := by
      rw [← dec4, hs1_pc, hs1_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨4, by rw [words0_size]; decide⟩
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i4 s1 := ⟨_, rfl⟩
    have hst4 := step_i4 e.prog s1
    rw [← hs2_eq] at hst4
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_regs⟩ := hst4
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; congr 1
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := by
      rw [hs2_x4_0, hs1_x4, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (BitVec.ofNat 64 k) 1#64
    have hs2_x5 : s2.readReg64 (.gpr 5#5) = addr (a.config + blobScheduleOffset) := by
      rw [hs2_regs 5#5 (by decide), hs1_x5]

    have hfetch5 : e.prog.fetchMem s2.mem s2.pc = some i5 := by
      rw [← dec5, hs2_pc, hs2_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨5, by rw [words0_size]; decide⟩
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i5 s2 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s2
    rw [← hs3_eq] at hst5
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x6_0, hs3_regs⟩ := hst5
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; congr 1
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_x6 : s3.readReg64 (.gpr 6#5) = addr (a.config + blobScheduleOffset + 16 * k) := by
      rw [hs3_x6_0, hs2_x5, hs2_x4, haddr_ep]

    have hfetch6 : e.prog.fetchMem s3.mem s3.pc = some i6 := by
      rw [← dec6, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨6, by rw [words0_size]; decide⟩
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i6 s3 := ⟨_, rfl⟩
    have hs4_eq' := hs4_eq; dsimp only [i6] at hs4_eq'
    have hst6 := step_ldr_off e.prog s3 7#5 6#5 0#64 (by decide)
      (by simp only [BitVec.add_zero]; rw [hs3_x6, hs3_mem]; rw [hmem] at hcan_ep; exact hcan_ep)
    rw [← hs4_eq'] at hst6
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x7_0, hs4_regs⟩ := hst6
    have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
      rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; congr 1
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs4_regs 3#5 (by decide), hs3_regs 3#5 (by decide), hs2_regs 3#5 (by decide), hs1_x3]
    have hs4_x7 : s4.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
      have hlt_ep : u64At m (a.config + blobScheduleOffset + 16 * k) < 2 ^ 64 := GetBlobParameters.u64At_lt m _
      unfold blobEntryEpoch
      rw [hs4_x7_0]; simp only [BitVec.add_zero]
      rw [hs3_x6, hs3_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_eq _,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_ep]

    have hfetch7 : e.prog.fetchMem s4.mem s4.pc = some i7 := by
      rw [← dec7, hs4_pc, hs4_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨7, by rw [words0_size]; decide⟩
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i7 s4 := ⟨_, rfl⟩
    have hst7 := step_i7 e.prog s4
    rw [← hs5_eq] at hst7
    obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_c, hs5_regs⟩ := hst7
    have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; congr 1
    have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
    have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
    have hs5_c_val : s5.pstate.c = decide (blobEntryEpoch m a.config k ≤ u64At m a.epoch) := by
      have hlt_ep : blobEntryEpoch m a.config k < 2 ^ 64 := GetBlobParameters.u64At_lt m _
      rw [hs5_c, hs4_x7, hs4_x3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_ep, Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m _)]

    have hfetch8 : e.prog.fetchMem s5.mem s5.pc = some i8 := by
      rw [← dec8, hs5_pc, hs5_mem, hprog]
      exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨8, by rw [words0_size]; decide⟩
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i8 s5 := ⟨_, rfl⟩
    have hst8 := step_i8 e.prog s5
    rw [← hs6_eq] at hst8
    obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst8
    have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
    have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
    have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.config := by
      rw [hs6_regs, hs5_regs, hs4_regs 1#5 (by decide), hs3_regs 1#5 (by decide), hs2_regs 1#5 (by decide), hs1_x1]
    have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out := by
      rw [hs6_regs, hs5_regs, hs4_regs 2#5 (by decide), hs3_regs 2#5 (by decide), hs2_regs 2#5 (by decide), hs1_x2]
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs6_regs, hs5_regs, hs4_x3]
    have hs6_x4 : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 k := by
      rw [hs6_regs, hs5_regs, hs4_regs 4#5 (by decide), hs3_regs 4#5 (by decide), hs2_x4]
    have hs6_x5 : s6.readReg64 (.gpr 5#5) = addr (a.config + blobScheduleOffset) := by
      rw [hs6_regs, hs5_regs, hs4_regs 5#5 (by decide), hs3_regs 5#5 (by decide), hs2_x5]
    have hs6_x6 : s6.readReg64 (.gpr 6#5) = addr (a.config + blobScheduleOffset + 16 * k) := by
      rw [hs6_regs, hs5_regs, hs4_regs 6#5 (by decide), hs3_x6]
    have hs6_x7 : s6.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
      rw [hs6_regs, hs5_regs, hs4_x7]
    have hs6_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s6.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs6_regs, hs5_regs, hs4_regs g (by intro h; subst h; simp at hg1),
        hs3_regs g (by intro h; subst h; simp at hg1),
        hs2_regs g (by intro h; subst h; simp at hg1), hs1_kept g hg1 hg2]

    by_cases hcond : blobEntryEpoch m a.config k ≤ u64At m a.epoch
    · have hct : s5.pstate.c = true := by rw [hs5_c_val]; simp [hcond]
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs6_pc0, hct]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hs5_pc, BitVec.add_assoc]; congr 1
      have hfetch9 : e.prog.fetchMem s6.mem s6.pc = some i9 := by
        rw [← dec9, hs6_pc, hs6_mem, hprog]
        exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨9, by rw [words0_size]; decide⟩
      obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = e.prog.evalInst i9 s6 := ⟨_, rfl⟩
      have hs7_eq' := hs7_eq; dsimp only [i9] at hs7_eq'
      have hst9 := step_ldr_off e.prog s6 8#5 6#5 8#64 (by decide)
        (by rw [hs6_x6, haddr_lim, hs6_mem]; rw [hmem] at hcan_lim; exact hcan_lim)
      rw [← hs7_eq'] at hst9
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x8_0, hs7_regs⟩ := hst9
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
        rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; congr 1
      have hs7_mem : s7.mem = e.state.mem := by rw [hs7_mem0, hs6_mem]
      have hs7_run : s7.status = .Running := by rw [hs7_run0, hs6_run]
      have hs7_sp : s7.sp = e.state.sp := by rw [hs7_sp0, hs6_sp]
      have hs7_x2 : s7.readReg64 (.gpr 2#5) = addr a.out := by rw [hs7_regs 2#5 (by decide), hs6_x2]
      have hs7_x7 : s7.readReg64 (.gpr 7#5) = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
        rw [hs7_regs 7#5 (by decide), hs6_x7]
      have hs7_x8 : s7.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (blobEntryLimit m a.config k) := by
        have hlt_lim : u64At m (a.config + blobScheduleOffset + 16 * k + 8) < 2 ^ 64 := GetBlobParameters.u64At_lt m _
        unfold blobEntryLimit
        rw [hs7_x8_0, hs6_x6, haddr_lim, hs6_mem]
        apply BitVec.eq_of_toNat_eq
        rw [read64_toNat_eq_u64At e.state.mem m hmem_eq _,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_lim]
      have hs7_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
          s7.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
        rw [hs7_regs g (by intro h; subst h; simp at hg1), hs6_kept g hg1 hg2]

      obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, wr, pc_ep, hf_run, hf_ok, hf_ret, hf_hold0, hf_hold8, hf_nw,
          hacc_ep, hcalls_ep, hlow_ep⟩ :=
        eval_epilogue e m a s7 10 (Or.inl rfl) _ _ (GetBlobParameters.u64At_lt m _) (GetBlobParameters.u64At_lt m _)
          (hs7_mem ▸ hload) hprog htb hmkEv hs7_run hs7_pc hs7_x2 hs7_x7 hs7_x8 hs7_sp hs7_kept
          (by rw [hs7_mem]; exact hmem_eq) hs7_mem hent hadm

      have hwalk : PreservingWalk e.prog e.mkEvent 0 s f
          (e.mkEvent i3 s :: e.mkEvent i4 s1 :: e.mkEvent i5 s2 :: e.mkEvent i6 s3 ::
           e.mkEvent i7 s4 :: e.mkEvent i8 s5 :: e.mkEvent i9 s6 :: evs_ep) := by
        refine dwalk_step_nc hrun hfetch3 rfl rfl ?_ rfl; rw [← hs1_eq]
        refine dwalk_step_nc hs1_run hfetch4 rfl rfl ?_ rfl; rw [← hs2_eq]
        refine dwalk_step_nc hs2_run hfetch5 rfl rfl ?_ rfl; rw [← hs3_eq]
        refine dwalk_step_nc hs3_run hfetch6 rfl rfl ?_ rfl; rw [← hs4_eq]
        refine dwalk_step_nc hs4_run hfetch7 rfl rfl ?_ rfl; rw [← hs5_eq]
        refine dwalk_step_nc hs5_run hfetch8 rfl rfl ?_ rfl; rw [← hs6_eq]
        refine dwalk_step_nc hs6_run hfetch9 rfl rfl ?_ rfl; rw [← hs7_eq]
        exact hwalk_ep

      have hscan : scanSchedule m a.config (u64At m a.epoch) (k + 1) =
          (blobEntryEpoch m a.config k, blobEntryLimit m a.config k) := by
        unfold scanSchedule; simp [hcond]
      rw [hscan]
      refine ⟨f, _, hwalk, by simp [hlen_ep, loopSteps, hcond], wr,
        by simp only [loopPCs,hcond,↓reduceIte,List.map_cons,List.map_nil,hmkEv,mkEv,hpc,hs1_pc,hs2_pc,hs3_pc,hs4_pc,hs5_pc,hs6_pc,pc_ep,atWord,List.cons_append,List.nil_append], hf_run, hf_ok, hf_ret,
        hf_hold0, hf_hold8, hf_nw, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, hacc_ep, hmkEv, loopAccesses, hcond, ↓reduceIte]
        simp [mkEv, i3, i4, i5, i6, i7, i8, i9, dataAccesses, Arm64.evalAddrMode,
          hs3_x6, hs6_x6, haddr_lim]
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · exact hcalls_ep ev hev
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev
        · rw [hmkEv]; exact hsp
        · rw [hmkEv]; exact hs1_sp
        · rw [hmkEv]; exact hs2_sp
        · rw [hmkEv]; exact hs3_sp
        · rw [hmkEv]; exact hs4_sp
        · rw [hmkEv]; exact hs5_sp
        · rw [hmkEv]; exact hs6_sp
        · exact hlow_ep ev hev

    · have hcf : s5.pstate.c = false := by rw [hs5_c_val]; simp [hcond]
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
        rw [hs6_pc0, hcf]; simp only [Bool.not_false, ↓reduceIte]
        rw [hs5_pc, BitVec.add_assoc]; congr 1
      obtain ⟨f, evs_rec, hwalk_rec, hlen_rec, wr, pc_rec, hf_run, hf_ok, hf_ret, hf_hold0, hf_hold8, hf_nw,
          hacc_rec, hcalls_rec, hlow_rec⟩ :=
        eval_loop e m a hload hprog htb hmkEv hmem_eq hent hadm k (by omega) s6 hs6_run hs6_pc hs6_mem
          hs6_x1 hs6_x2 hs6_x3 hs6_x4 hs6_x5 hs6_sp hs6_kept
      have hwalk : PreservingWalk e.prog e.mkEvent 0 s f
          (e.mkEvent i3 s :: e.mkEvent i4 s1 :: e.mkEvent i5 s2 :: e.mkEvent i6 s3 ::
           e.mkEvent i7 s4 :: e.mkEvent i8 s5 :: evs_rec) := by
        refine dwalk_step_nc hrun hfetch3 rfl rfl ?_ rfl; rw [← hs1_eq]
        refine dwalk_step_nc hs1_run hfetch4 rfl rfl ?_ rfl; rw [← hs2_eq]
        refine dwalk_step_nc hs2_run hfetch5 rfl rfl ?_ rfl; rw [← hs3_eq]
        refine dwalk_step_nc hs3_run hfetch6 rfl rfl ?_ rfl; rw [← hs4_eq]
        refine dwalk_step_nc hs4_run hfetch7 rfl rfl ?_ rfl; rw [← hs5_eq]
        refine dwalk_step_nc hs5_run hfetch8 rfl rfl ?_ rfl; rw [← hs6_eq]
        exact hwalk_rec
      have hscan : scanSchedule m a.config (u64At m a.epoch) (k + 1) =
          scanSchedule m a.config (u64At m a.epoch) k := by
        simp only [scanSchedule, hcond, ↓reduceIte]
      rw [hscan]
      refine ⟨f, _, hwalk, by simp [hlen_rec, loopSteps, hcond]; omega, wr,
        by simp only [loopPCs,hcond,↓reduceIte,List.map_cons,List.map_nil,hmkEv,mkEv,hpc,hs1_pc,hs2_pc,hs3_pc,hs4_pc,hs5_pc,pc_rec,atWord,List.cons_append,List.nil_append], hf_run, hf_ok, hf_ret,
        hf_hold0, hf_hold8, hf_nw, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, hacc_rec, hmkEv, loopAccesses, hcond, ↓reduceIte]
        simp [mkEv, i3, i4, i5, i6, i7, i8, dataAccesses, Arm64.evalAddrMode, hs3_x6]
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · rw [hmkEv]; rfl
        · exact hcalls_rec ev hev
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev
        · rw [hmkEv]; exact hsp
        · rw [hmkEv]; exact hs1_sp
        · rw [hmkEv]; exact hs2_sp
        · rw [hmkEv]; exact hs3_sp
        · rw [hmkEv]; exact hs4_sp
        · rw [hmkEv]; exact hs5_sp
        · exact hlow_rec ev hev

theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Contract.stack e) m a (Contract.project e f evs) ∧
      Returned e f ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.epoch, 8⟩, ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ++
        loopAccesses m a (blobScheduleCount m a.config) ∧
      evs.length = 3 + loopSteps m a (blobScheduleCount m a.config) ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      evs.map Event.pc = pcs e.base m a ∧ Writes e a f ∧ floatingState f = floatingState e.state ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) := by
  have ⟨_, hfit_e, _, hfit_c, _, hfit_o, _, _, hcnt, hasc⟩ := hent
  obtain ⟨hprog, htb, hmkEv, hoff⟩ := himg
  have hload := hadm.loaded
  have hmem_eq := hadm.memory
  have hpc0 : e.state.pc = e.base + 0#64 := by rw [hadm.pc, hoff]
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.epoch := by
    simpa [argsList, GetBlobParameters.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, GetBlobParameters.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.config := by
    simpa [argsList, GetBlobParameters.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, GetBlobParameters.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, GetBlobParameters.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, GetBlobParameters.argsList])
  have hcan_ep : e.state.mem.canRead (addr a.epoch) 8 = true :=
    canRead8_of_perm hfit_e fun p hp => hadm.readPerm p (Or.inl hp)
  have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by
    unfold Fits configSize blobScheduleCountOffset at *; omega
  have haddr_cnt : addr a.config + 0x190#64 = addr (a.config + blobScheduleCountOffset) :=
    addr_add_nat a.config blobScheduleCountOffset (by unfold Fits configSize blobScheduleCountOffset at *; omega)
  have hcan_cnt : e.state.mem.canRead (addr (a.config + blobScheduleCountOffset)) 8 = true :=
    canRead8_of_perm hfit_cnt fun p hp => hadm.readPerm p (Or.inr (by unfold Within configSize blobScheduleCountOffset at *; omega))
  have haddr_sched : addr a.config + 0x198#64 = addr (a.config + blobScheduleOffset) :=
    addr_add_nat a.config blobScheduleOffset (by unfold Fits configSize blobScheduleOffset at *; omega)

  have hfetch0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [← dec0, hpc0, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨0, by rw [words0_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_eq' := hs1_eq; dsimp only [i0] at hs1_eq'
  have hst0 := step_ldr_off e.prog e.state 3#5 0#5 0#64 (by decide)
    (by simp only [BitVec.add_zero]; rw [hx0]; exact hcan_ep)
  rw [← hs1_eq'] at hst0
  obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_x3_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1_pc0, hpc0, BitVec.add_assoc]; congr 1
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hadm.running]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_x3_0]; simp only [BitVec.add_zero]; rw [hx0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_eq a.epoch,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m _)]

  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [← dec1, hs1_pc, hs1_mem0, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨1, by rw [words0_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq' := hs2_eq; dsimp only [i1] at hs2_eq'
  have hst1 := step_ldr_off e.prog s1 4#5 1#5 0x190#64 (by decide)
    (by rw [hs1_x1, haddr_cnt, hs1_mem0]; exact hcan_cnt)
  rw [← hs2_eq'] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; congr 1
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem0]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp0]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.config := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    have hlt_cnt : u64At m (a.config + blobScheduleCountOffset) < 2 ^ 64 := GetBlobParameters.u64At_lt m _
    unfold blobScheduleCount
    rw [hs2_x4_0, hs1_x1, haddr_cnt, hs1_mem0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem_eq _,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_cnt]

  have hfetch2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [← dec2, hs2_pc, hs2_mem, hprog]
    exact fetch_word_at e.base words0 e.state.mem (hprog ▸ hload) ⟨2, by rw [words0_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hst2 := step_add_imm e.prog s2
  rw [← hs3_eq] at hst2
  obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x5_0, hs3_regs⟩ := hst2
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; congr 1
  have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.config := by rw [hs3_regs 1#5 (by decide), hs2_x1]
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by rw [hs3_regs 2#5 (by decide), hs2_x2]
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs3_regs 3#5 (by decide), hs2_x3]
  have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hs3_regs 4#5 (by decide), hs2_x4]
  have hs3_x5 : s3.readReg64 (.gpr 5#5) = addr (a.config + blobScheduleOffset) := by
    rw [hs3_x5_0, hs2_x1, haddr_sched]
  have hs3_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
      s3.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
    rw [hs3_regs g (by intro h; subst h; simp at hg1),
      hs2_regs g (by intro h; subst h; simp at hg1),
      hs1_regs g (by intro h; subst h; simp at hg1)]

  obtain ⟨f, evs_lp, hwalk_lp, hlen_lp, wr, pc_lp, hf_run, hf_ok, hf_ret, hf_hold0, hf_hold8, hf_nw,
      hacc_lp, hcalls_lp, hlow_lp⟩ :=
    eval_loop e m a hload hprog htb hmkEv hmem_eq hent hadm (blobScheduleCount m a.config) hcnt s3
      hs3_run hs3_pc hs3_mem hs3_x1 hs3_x2 hs3_x3 hs3_x4 hs3_x5 hs3_sp hs3_kept

  let evs := e.mkEvent i0 e.state :: e.mkEvent i1 s1 :: e.mkEvent i2 s2 :: evs_lp
  have hwalk : PreservingWalk e.prog e.mkEvent 0 e.state f evs := by
    refine dwalk_step_nc hadm.running hfetch0 rfl rfl ?_ rfl; rw [← hs1_eq]
    refine dwalk_step_nc hs1_run hfetch1 rfl rfl ?_ rfl; rw [← hs2_eq]
    refine dwalk_step_nc hs2_run hfetch2 rfl rfl ?_ rfl; rw [← hs3_eq]
    exact hwalk_lp

  have hacc_tot : evs.flatMap Event.accesses =
      [⟨false, addr a.epoch, 8⟩, ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩] ++
      loopAccesses m a (blobScheduleCount m a.config) := by
    simp only [evs, List.flatMap_cons, hacc_lp, hmkEv]
    simp [mkEv, i0, i1, i2, dataAccesses, Arm64.evalAddrMode, hx0, hs1_x1, haddr_cnt]

  have hcalls_nil : ∀ ev ∈ evs, ev.target = none := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hev
    · rw [hmkEv]; rfl
    · rw [hmkEv]; rfl
    · rw [hmkEv]; rfl
    · exact hcalls_lp ev hev

  have hlow_eq : ∀ ev ∈ evs, ev.low = e.state.sp := by
    intro ev hev
    simp only [evs, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | hev
    · rw [hmkEv]; rfl
    · rw [hmkEv]; exact hs1_sp0
    · rw [hmkEv]; exact hs2_sp
    · exact hlow_lp ev hev

  refine ⟨f, evs, hwalk.1, ?_, hf_ret, hacc_tot, by simp [evs, hlen_lp]; omega, hcalls_nil,
    by simp only [evs,pcs,List.map_cons,List.map_nil,List.cons_append,List.nil_append,hmkEv,mkEv,hpc0,
      hs1_pc,hs2_pc,atWord,pc_lp],wr,hwalk.2,hlow_eq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [spec, GetBlobParameters.spec, Contract.project]
    rw [result_iff_scan hasc]
    exact ⟨hf_ok, hf_hold0, hf_hold8⟩
  · intro p hp
    dsimp only [Contract.project, Contract.dataBytes] at hp
    simp only [List.mem_filter, List.mem_flatMap, hacc_tot, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    obtain ⟨⟨acc, ⟨hmem_acc, hwr⟩, hp_acc⟩, _⟩ := hp
    have hacc_w : acc ∈ loopAccesses m a (blobScheduleCount m a.config) ∧ acc.write = true := by
      rcases hmem_acc with (rfl | rfl) | hlp
      · simp at hwr
      · simp at hwr
      · exact ⟨hlp, by simpa using hwr⟩
    have hloop_w : ∀ k, k ≤ blobScheduleMax → ∀ acc ∈ loopAccesses m a k, acc.write = true →
        ∀ q ∈ DataAccess.addresses acc, spec.writable m a q := by
      intro k
      induction k with
      | zero =>
        intro _ acc hmem hwr q hq
        simp only [loopAccesses, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · simp at hwr
        · simp at hwr
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
          rcases hq with ⟨j, hj, rfl⟩
          rw [addr_add_nat a.out j (by unfold Fits at *; omega)]
          change Within a.out 16 (BitVec.ofNat 64 (a.out + j))
          dsimp only [Within]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]; omega
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
          rcases hq with ⟨j, hj, rfl⟩
          rw [addr_add_nat (a.out + 8) j (by unfold Fits at *; omega)]
          change Within a.out 16 (BitVec.ofNat 64 (a.out + 8 + j))
          dsimp only [Within]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]; omega
      | succ k ihk =>
        intro hk acc hmem hwr q hq
        unfold loopAccesses at hmem
        split at hmem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · simp at hwr
          · simp at hwr
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            rcases hq with ⟨j, hj, rfl⟩
            rw [addr_add_nat a.out j (by unfold Fits at *; omega)]
            change Within a.out 16 (BitVec.ofNat 64 (a.out + j))
            dsimp only [Within]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]; omega
          · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            rcases hq with ⟨j, hj, rfl⟩
            rw [addr_add_nat (a.out + 8) j (by unfold Fits at *; omega)]
            change Within a.out 16 (BitVec.ofNat 64 (a.out + 8 + j))
            dsimp only [Within]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]; omega
        · simp only [List.mem_cons, List.singleton_append] at hmem
          rcases hmem with rfl | hrest
          · simp at hwr
          · exact ihk (by omega) acc hrest hwr q hq
    exact Or.inl (hloop_w _ hcnt acc hacc_w.1 hacc_w.2 p hp_acc)
  · intro p hp
    dsimp only [Contract.project, Contract.dataBytes] at hp
    simp only [List.mem_filter, List.mem_flatMap, hacc_tot, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    obtain ⟨⟨acc, ⟨hmem_acc, hwr⟩, hp_acc⟩, _⟩ := hp
    have hacc_r : acc.write = false := by
      cases hw : acc.write <;> simp_all
    rcases hmem_acc with (rfl | rfl) | hlp
    · left; left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat a.epoch j (by unfold Fits at *; omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]; omega
    · left; right
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      rcases hp_acc with ⟨j, hj, rfl⟩
      rw [addr_add_nat (a.config + blobScheduleCountOffset) j (by unfold Fits configSize blobScheduleCountOffset at *; omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize blobScheduleCountOffset at *; omega)]
      unfold configSize blobScheduleCountOffset; omega
    · have hloop_r : ∀ k, k ≤ blobScheduleMax → ∀ acc ∈ loopAccesses m a k, acc.write = false →
          ∀ q ∈ DataAccess.addresses acc, spec.readable m a q := by
        intro k
        induction k with
        | zero =>
          intro _ acc hmem hwr q hq
          simp only [loopAccesses, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · right
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            rcases hq with ⟨j, hj, rfl⟩
            rw [addr_add_nat (a.config + electraForkEpochOffset) j (by unfold Fits configSize electraForkEpochOffset at *; omega)]
            dsimp only [Within, addr, Lantern.Reference.addr]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize electraForkEpochOffset at *; omega)]
            unfold configSize electraForkEpochOffset; omega
          · right
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            rcases hq with ⟨j, hj, rfl⟩
            rw [addr_add_nat (a.config + maxBlobsPerBlockElectraOffset) j (by unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega)]
            dsimp only [Within, addr, Lantern.Reference.addr]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega)]
            unfold configSize maxBlobsPerBlockElectraOffset; omega
          · simp at hwr
          · simp at hwr
        | succ k ihk =>
          intro hk acc hmem hwr q hq
          unfold blobScheduleMax at hk
          unfold loopAccesses at hmem
          split at hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · right
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
              rcases hq with ⟨j, hj, rfl⟩
              rw [addr_add_nat _ j (by unfold Fits configSize blobScheduleOffset at *; omega)]
              dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize blobScheduleOffset at *; omega)]
              unfold configSize blobScheduleOffset; omega
            · right
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
              rcases hq with ⟨j, hj, rfl⟩
              rw [addr_add_nat _ j (by unfold Fits configSize blobScheduleOffset at *; omega)]
              dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize blobScheduleOffset at *; omega)]
              unfold configSize blobScheduleOffset; omega
            · simp at hwr
            · simp at hwr
          · simp only [List.mem_cons, List.singleton_append] at hmem
            rcases hmem with rfl | hrest
            · right
              simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
              rcases hq with ⟨j, hj, rfl⟩
              rw [addr_add_nat _ j (by unfold Fits configSize blobScheduleOffset at *; omega)]
              dsimp only [Within, addr, Lantern.Reference.addr]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize blobScheduleOffset at *; omega)]
              unfold configSize blobScheduleOffset; omega
            · exact ihk (by unfold blobScheduleMax; omega) acc hrest hwr q hq
      exact Or.inl (hloop_r _ hcnt acc hlp hacc_r p hp_acc)
  · intro p hnw _ _
    exact hf_nw p hnw
  · intro hne; dsimp only [Contract.project] at hne; exact absurd hf_ok hne
  · intro _; rfl
  · intro c hc
    dsimp only [Contract.project] at hc
    rw [calls_eq_nil_of_all e evs hcalls_nil] at hc
    cases hc
  · dsimp only [Contract.project]
    change Contract.stackUse e evs ≤ 0
    exact Nat.le_of_eq (stackUse_eq_zero_of_sp e evs hlow_eq)
  · dsimp only [Contract.project]
    have hl := loopSteps_le m a (blobScheduleCount m a.config)
    unfold stepBound blobScheduleMax at *
    simp only [evs, List.length_cons, hlen_lp]
    omega
  · rfl

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hwalk', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hwalk'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem readLE_eq_of_eq {m₁ m₂ : Lantern.Reference.Memory} (a : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (a + j)) = m₂ (addr (a + j))) → readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    simp only [readLE, byteAt]
    have h0 : m₁ (addr a) = m₂ (addr a) := by simpa using h 0 (by omega)
    have hrec : readLE m₁ (a + 1) w = readLE m₂ (a + 1) w := by
      apply readLE_eq_of_eq (a + 1) w
      intro j hj
      have := h (j + 1) (by omega)
      rwa [Nat.add_right_comm a 1 j, Nat.add_assoc a j 1]
    rw [h0, hrec]

private theorem u64At_eq_of_within {m₁ m₂ : Lantern.Reference.Memory} {base n a : Nat}
    (hfit : Fits base n) (ha : base ≤ a ∧ a + 8 ≤ base + n)
    (heq : ∀ p, Within base n p → m₁ p = m₂ p) :
    u64At m₁ a = u64At m₂ a := by
  apply readLE_eq_of_eq a 8
  intro j hj
  apply heq (addr (a + j))
  unfold Within Fits at *
  change base ≤ (BitVec.ofNat 64 (a + j)).toNat ∧ (BitVec.ofNat 64 (a + j)).toNat < base + n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Env) (wr : Bool) (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    Contract.dataBytes e₁ wr evs₁ = Contract.dataBytes e₂ wr evs₂ := by
  unfold Contract.dataBytes
  rw [hacc]
  congr 1; funext p
  have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (by unfold Contract.stack; rw [hsp, hsb])
  have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (by unfold Contract.image; rw [hbase, htb])
  rw [hstk, himg]

def controlExecution (e : Env) (f : Arm64.State) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, DWalk e.prog e.mkEvent 0 e.state f tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub hnonsec ⟨evs₁, hwalk₁, hproj₁⟩ ⟨evs₂, hwalk₂, hproj₂⟩
  subst r₁ r₂
  obtain ⟨f₁', evs₁', hwalk₁', _, _, hacc₁, hlen₁, hnil₁, pc₁,_⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f₂', evs₂', hwalk₂', _, _, hacc₂, hlen₂, hnil₂, pc₂,_⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₁ hwalk₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₂ hwalk₂'
  have hm_eq : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun hc => hc)
  have hfit_e := hent1.2.1
  have hfit_c := hent1.2.2.2.1
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_within hfit_e ⟨Nat.le_refl _, Nat.le_refl _⟩ fun p hp => hm_eq p (Or.inl hp)
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleCountOffset; omega, by unfold blobScheduleCountOffset configSize; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryEpoch m₁ a.config i = blobEntryEpoch m₂ a.config i := fun i hi => by
    have hcnt1 := hent1.2.2.2.2.2.2.2.2.1
    exact u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleOffset; omega,
       by unfold blobScheduleOffset blobScheduleMax configSize at *; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have eq : ∀ k, k ≤ blobScheduleCount m₁ a.config →
      loopPCs e₂.base m₁ a k = loopPCs e₂.base m₂ a k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [loopPCs,loopPCs,hentry_eq k hk,hep_eq,ih (by omega)]
  rw [pc₁,pc₂,pcs,pcs,hpub.1,eq _ (Nat.le_refl _),hcnt_eq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub hnonsec ⟨evs₁, hwalk₁, hproj₁⟩ ⟨evs₂, hwalk₂, hproj₂⟩
  obtain ⟨f₁', evs₁', hwalk₁', _, _, hacc₁, hlen₁, hnil₁, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f₂', evs₂', hwalk₂', _, _, hacc₂, hlen₂, hnil₂, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₁ hwalk₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₂ hwalk₂'
  rw [hproj₁, hproj₂]
  have hm_eq : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun hc => hc)
  have hfit_e := hent1.2.1
  have hfit_c := hent1.2.2.2.1
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_within hfit_e ⟨Nat.le_refl _, Nat.le_refl _⟩ fun p hp => hm_eq p (Or.inl hp)
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleCountOffset; omega, by unfold blobScheduleCountOffset configSize; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryEpoch m₁ a.config i = blobEntryEpoch m₂ a.config i := fun i hi => by
    have hcnt1 := hent1.2.2.2.2.2.2.2.2.1
    exact u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleOffset; omega,
       by unfold blobScheduleOffset blobScheduleMax configSize at *; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hloop_eq : ∀ k, k ≤ blobScheduleCount m₁ a.config →
      loopAccesses m₁ a k = loopAccesses m₂ a k ∧ loopSteps m₁ a k = loopSteps m₂ a k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ k ihk =>
      intro hk
      have ih := ihk (by omega)
      have he_k := hentry_eq k hk
      simp only [loopAccesses, loopSteps, hep_eq, he_k]
      split
      · exact ⟨rfl, rfl⟩
      · rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
  have hlt := hloop_eq (blobScheduleCount m₁ a.config) (Nat.le_refl _)
  have hacc_eq : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses := by
    rw [hacc₁, hacc₂, ← hcnt_eq, hlt.1]
  have hlen_eq : evs₁.length = evs₂.length := by
    rw [hlen₁, hlen₂, ← hcnt_eq, hlt.2]
  dsimp only [Contract.project]
  refine ⟨?_, ?_, ?_, rfl, hlen_eq⟩
  · exact dataBytes_eq_of_accesses e₁ e₂ false evs₁ evs₂ hacc_eq hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  · exact dataBytes_eq_of_accesses e₁ e₂ true evs₁ evs₂ hacc_eq hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  · rw [calls_eq_nil_of_all e₁ evs₁ hnil₁, calls_eq_nil_of_all e₂ evs₂ hnil₂]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x30000, 0x40000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize then
          some (some Perm.ro, 0#8)
        else if 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 16 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    (((Arm64.RegFile.empty.write 0#5 (addr a.epoch)).write
      1#5 (addr a.config)).write 2#5 (addr a.out)).write 30#5 0x50000#64
  let s : Arm64.State :=
    { regs := regs0, sp := 0x60000#64, pc := base,
      mem := mem, status := .Running }
  let e : Env :=
    { base := base, textBytes := 4 * words0.size, entryOffset := 0, prog := prog,
      stackBytes := 0, mkEvent := mkEv, calleeName := fun _ => "",
      state := s }
  have hlen : prog.code.length = 4 * words0.size := by
    rw [ofWords_code_length, Array.length_toList]
  have hloaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hlt : i < 72 := by rw [hlen] at hi; exact hi
    have h1 : (base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      have hi64 : i < 2 ^ 64 := by omega
      simp [base, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]; omega
    have hp : base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [h1]; change 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + prog.code.length; omega
    have hidx : (base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [h1]; change 0x1000 + i - 0x1000 = i; omega
    have hcell : mem.cells (base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      rw [dite_eq_left_of_eq_true (eq_true hp)]
      simp only [hidx]
      rfl
    change mem.read8 (base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have hcnt0 : blobScheduleCount (fun p => mem.read8 p) a.config = 0 := by
    change readLE (fun p => mem.read8 p) (0x30000 + 400) 8 = 0
    have hzero : ∀ j < 8, mem.read8 (addr (0x30000 + 400 + j)) = 0#8 := fun j hj => by
      have hnot1 : ¬(base.toNat ≤ (addr (0x30000 + 400 + j)).toNat ∧
          (addr (0x30000 + 400 + j)).toNat < base.toNat + prog.code.length) := by
        rw [hlen]; change ¬(0x1000 ≤ _ ∧ _ < 0x1000 + 72)
        simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hnot2 : ¬(0x20000 ≤ (addr (0x30000 + 400 + j)).toNat ∧
          (addr (0x30000 + 400 + j)).toNat < 0x20000 + 8) := by
        simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hmem3 : 0x30000 ≤ (addr (0x30000 + 400 + j)).toNat ∧
          (addr (0x30000 + 400 + j)).toNat < 0x30000 + configSize := by
        unfold configSize; simp [addr, Lantern.Reference.addr, BitVec.toNat_ofNat]; omega
      have hc : mem.cells (addr (0x30000 + 400 + j)) = some (some Perm.ro, 0#8) := by
        dsimp only [mem]
        rw [dite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hmem3]
      simp [Arm64.Memory.read8, hc]
    have hrec : ∀ w off, off + w ≤ 8 →
        readLE (fun p => mem.read8 p) (0x30000 + 400 + off) w = 0 := by
      intro w; induction w with
      | zero => intro _ _; rfl
      | succ w ihw =>
        intro off hoffw
        simp only [readLE, byteAt]
        have h1 := hzero off (by omega)
        have h2 := ihw (off + 1) (by omega)
        rw [show (0x30000 : Nat) + 400 + off + 1 = 0x30000 + 400 + (off + 1) from by omega, h1, h2]; simp
    exact hrec 8 0 (by omega)
  refine ⟨e, fun p => mem.read8 p, a, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
      by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
      by unfold Apart configSize; dsimp [a]; omega, ?_, ?_⟩
    · rw [hcnt0]; decide
    · intro i j hij hj; rw [hcnt0] at hj; omega
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine
      { loaded := hloaded
        placed := by rw [show e.textBytes = 72 from by decide]; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := by simpa [argsList, GetBlobParameters.argsList] using hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs0, argReg, argsList, GetBlobParameters.argsList, a,
              Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
        argFit := fun x hx => by
          simp only [argsList, GetBlobParameters.argsList, a,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        dataApart := fun p hw hc => by
          change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 16 at hw
          unfold Contract.image Within at hc
          dsimp only [e, base] at hc
          change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 72 at hc
          omega
        stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
        readPerm := fun p hp => by
          rcases hp with he | hc
          · change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at he
            have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
              rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 72); omega
            have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
              dsimp only [mem]; simp [hnot_code, he]
            dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
            rw [hcell]; decide
          · change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize at hc
            have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
              rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 72); omega
            have hnot_e : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
            have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
              dsimp only [mem]; simp [hnot_code, hnot_e, hc]
            dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
              Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
            rw [hcell]; decide
        writePerm := fun p hp => by
          change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 16 at hp
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 72); omega
          have hnot_e : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
          have hnot_c : ¬(0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize) := by
            dsimp only [configSize]; omega
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp [hnot_code, hnot_e, hnot_c, hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_get_blob_parameters

namespace Lantern.ARM64.lantern_get_blob_parameters

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetBlobParameters.Args :=
  Lantern.Proofs.ARM64.lantern_get_blob_parameters.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetBlobParameters.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_get_blob_parameters.stepBound

theorem equal :
    Lantern.Reference.GetBlobParameters.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_blob_parameters.equal

theorem publicTrace :
    Lantern.Reference.GetBlobParameters.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_blob_parameters.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetBlobParameters.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_blob_parameters.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBlobParameters.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBlobParameters.spec.entry m a → Lantern.Reference.GetBlobParameters.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBlobParameters.spec.readable m a p → ¬Lantern.Reference.GetBlobParameters.spec.secret m a p → m p = n p) →
      Lantern.Proofs.ARM64.lantern_get_blob_parameters.controlExecution e f xs → Lantern.Proofs.ARM64.lantern_get_blob_parameters.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.ARM64.lantern_get_blob_parameters.controlTrace

end Lantern.ARM64.lantern_get_blob_parameters
