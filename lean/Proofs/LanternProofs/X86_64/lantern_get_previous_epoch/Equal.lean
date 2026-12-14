import X86.Theorems
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.SaturatingSub
import LanternReference.GetPreviousEpoch
import LanternModels.X86_64.lantern_compute_epoch_at_slotImage
import LanternModels.X86_64.lantern_get_current_epochImage
import LanternModels.X86_64.lantern_saturating_subImage
import LanternModels.X86_64.lantern_get_previous_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_get_current_epoch.Equal
import LanternProofs.X86_64.lantern_saturating_sub.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_previous_epoch` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.X86_64.lantern_get_current_epoch.equal` across the `call` at `+0xd`
and `Lantern.X86_64.lantern_saturating_sub.equal` across the `call` at `+0x29`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_previous_epoch

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_previous_epoch
open Lantern.Reference
open Lantern.Reference.GetPreviousEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

def stepBound : Memory → Args → Nat := fun _ _ => 25

private abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i4 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi false), 4⟩
private abbrev i8 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 8#64 }, 5⟩
private abbrev i13 (disp1 : Val) : Instr := ⟨.call (.rel disp1), 5⟩
private abbrev i18 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.imm 1#64), 9⟩
private abbrev i27 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 8#64 }, 5⟩
private abbrev i32 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev i37 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp }), 4⟩
private abbrev i41 (disp2 : Val) : Instr := ⟨.call (.rel disp2), 5⟩
private abbrev i46 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i50 : Instr := ⟨.ret, 1⟩

def instrAt (disp1 disp2 : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 13 => some (i13 disp1)
  | 18 => some i18
  | 27 => some i27
  | 32 => some i32
  | 37 => some i37
  | 41 => some (i41 disp2)
  | 46 => some i46
  | 50 => some i50
  | _  => none

def linkedBytes (disp1 disp2 : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xec, 0x28,
    0x48, 0x89, 0x34, 0x24,
    0x48, 0x8d, 0x74, 0x24, 0x08,
    0xe8, UInt8.ofNat disp1.toNat, UInt8.ofNat (disp1.toNat >>> 8),
      UInt8.ofNat (disp1.toNat >>> 16), UInt8.ofNat (disp1.toNat >>> 24),
    0x48, 0xc7, 0x44, 0x24, 0x10, 0x01, 0x00, 0x00, 0x00,
    0x48, 0x8d, 0x7c, 0x24, 0x08,
    0x48, 0x8d, 0x74, 0x24, 0x10,
    0x48, 0x8b, 0x14, 0x24,
    0xe8, UInt8.ofNat disp2.toNat, UInt8.ofNat (disp2.toNat >>> 8),
      UInt8.ofNat (disp2.toNat >>> 16), UInt8.ofNat (disp2.toNat >>> 24),
    0x48, 0x83, 0xc4, 0x28,
    0xc3
  ]

private theorem linkedBytes_size (disp1 disp2 : Val) : (linkedBytes disp1 disp2).size = 51 := rfl
private theorem bytes0_size : bytes0.size = 51 := rfl

abbrev c1Bytes := Lantern.Models.X86_64.lantern_get_current_epoch.bytes0
abbrev c1LinkedBytes := Lantern.Proofs.X86_64.lantern_get_current_epoch.linkedBytes
abbrev c1InstrAt := Lantern.Proofs.X86_64.lantern_get_current_epoch.instrAt
abbrev c1Fetch := Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch

abbrev c2Bytes := Lantern.Models.X86_64.lantern_saturating_sub.bytes0
abbrev c2Fetch := Lantern.X86_64.lantern_saturating_sub.fetchMem

abbrev c3Bytes (p : Preset) := Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p

def combinedFetch (disp1 disp2 disp3 base c1Base c2Base c3Base : Val) (p : Preset) (s : Cpu) :
    Option Instr :=
  match fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) base s with
  | some i => some i
  | none =>
    match c1Fetch disp3 c1Base c3Base p s with
    | some i => some i
    | none => c2Fetch c2Base s

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ c1Base c2Base c3Base : Val,
    let disp1 := c1Base - (e.base + 18#64)
    let disp2 := c2Base - (e.base + 46#64)
    let disp3 := c3Base - (c1Base + 9#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    disp3 = (disp3.setWidth 32).signExtend 64 ∧
    canonical c1Base = true ∧
    canonical c2Base = true ∧
    canonical (c2Base + 10) = true ∧
    canonical c3Base = true ∧
    c1Base.toNat + 9 ≤ 2 ^ 64 ∧
    c2Base.toNat + c2Bytes.size ≤ 2 ^ 64 ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base (c3Bytes p).size ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c2Base = "lantern_saturating_sub" ∧
    (∀ q, (q - c1Base).toNat < 9 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c2Base).toNat < c2Bytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c3Base).toNat < (c3Bytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - c1Base).toNat < 9)) ∧
    (∀ q, code e q → ¬((q - c2Base).toNat < c2Bytes.size)) ∧
    (∀ q, code e q → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    (∀ q, (q - c1Base).toNat < 9 → ¬((q - c2Base).toNat < c2Bytes.size)) ∧
    (∀ q, (q - c1Base).toNat < 9 → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    (∀ q, (q - c2Base).toNat < c2Bytes.size → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    e.fetch = combinedFetch disp1 disp2 disp3 e.base c1Base c2Base c3Base p ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes disp1 disp2) e.base mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base mem)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Fetch Lifting & Trace Closing Helpers -/

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {disp1 disp2 : Val} {n : Nat} {i : Instr}
    (h : instrAt disp1 disp2 n = some i) :
    n < (linkedBytes disp1 disp2).size := by
  by_cases hlt : n < 51
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem c1InstrAt_lt {disp : Val} {n : Nat} {i : Instr}
    (h : c1InstrAt disp n = some i) :
    n < 9 := by
  by_cases hlt : n < 9
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c1InstrAt, Lantern.Proofs.X86_64.lantern_get_current_epoch.instrAt] at h

private theorem decodeAt_lt {bs : ByteArray} {off : Nat} {ins : Instr}
    (hsz : bs.size = 13)
    (h : Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt bs off = some ins) :
    off < 13 := by
  unfold Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt at h
  rw [hsz] at h
  simp only [↓reduceIte] at h
  by_cases h0 : off = 0 ∧ bs[0]! = 0x48 ∧ bs[1]! = 0x8b ∧ bs[2]! = 0x07; · omega
  by_cases h3 : off = 3 ∧ bs[3]! = 0x48 ∧ bs[4]! = 0xc1 ∧ bs[5]! = 0xe8; · omega
  by_cases h7 : off = 7 ∧ bs[7]! = 0x48 ∧ bs[8]! = 0x89 ∧ bs[9]! = 0x06; · omega
  by_cases h10 : off = 10 ∧ bs[10]! = 0x31 ∧ bs[11]! = 0xc0; · omega
  by_cases h12 : off = 12 ∧ bs[12]! = 0xc3; · omega
  simp [h0, h3, h7, h10, h12] at h

private theorem c3Bytes_size (p : Preset) : (c3Bytes p).size = 13 := by
  cases p <;> decide

private theorem c2Bytes_size : c2Bytes.size = 16 := rfl

private theorem c1Fetch_off_lt {disp3 c1Base c3Base : Val} {p : Preset} {s : Cpu} {i : Instr}
    (hf : c1Fetch disp3 c1Base c3Base p s = some i) :
    (s.rip - c1Base).toNat < 9 ∨ (s.rip - c3Base).toNat < (c3Bytes p).size := by
  unfold c1Fetch Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch fetchAt at hf
  dsimp only at hf
  cases hi1 : Lantern.Proofs.X86_64.lantern_get_current_epoch.instrAt disp3 (s.rip - c1Base).toNat with
  | some ins => exact Or.inl (c1InstrAt_lt hi1)
  | none =>
    rw [hi1] at hf
    dsimp only at hf
    unfold Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage at hf
    dsimp only at hf
    cases hd : Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt (c3Bytes p) (s.rip - c3Base).toNat with
    | none => rw [hd] at hf; simp [Bind.bind, Option.bind] at hf
    | some ins => exact Or.inr (by simpa [c3Bytes_size p] using decodeAt_lt (c3Bytes_size p) hd)

private theorem c2Fetch_off_lt {c2Base : Val} {s : Cpu} {i : Instr}
    (hf : c2Fetch c2Base s = some i) :
    (s.rip - c2Base).toNat < c2Bytes.size := by
  unfold c2Fetch Lantern.X86_64.lantern_saturating_sub.fetchMem at hf
  by_cases hlt : (s.rip - c2Base).toNat < c2Bytes.size
  · exact hlt
  · change (if (s.rip - c2Base).toNat < c2Bytes.size then _ else none) = some i at hf
    rw [ite_eq_right (fun h => absurd h hlt)] at hf
    cases hf

private theorem fetchAt_callee1_lift
    (disp1 disp2 disp3 base c1Base c2Base c3Base : Val) (p : Preset)
    (hdisj01 : ∀ q, (q - base).toNat < bytes0.size → ¬((q - c1Base).toNat < 9))
    (hdisj03 : ∀ q, (q - base).toNat < bytes0.size → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (s : Cpu) (i : Instr)
    (hf : c1Fetch disp3 c1Base c3Base p s = some i) :
    combinedFetch disp1 disp2 disp3 base c1Base c2Base c3Base p s = some i := by
  have hloc := c1Fetch_off_lt hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp1 disp2).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    intro hc
    rcases hloc with h1 | h3
    · exact hdisj01 s.rip hc h1
    · exact hdisj03 s.rip hc h3
  have hcallerNone : fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp1 disp2 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem fetchAt_callee2_lift
    (disp1 disp2 disp3 base c1Base c2Base c3Base : Val) (p : Preset)
    (hdisj02 : ∀ q, (q - base).toNat < bytes0.size → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj12 : ∀ q, (q - c1Base).toNat < 9 → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj23 : ∀ q, (q - c2Base).toNat < c2Bytes.size → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (s : Cpu) (i : Instr)
    (hf : c2Fetch c2Base s = some i) :
    combinedFetch disp1 disp2 disp3 base c1Base c2Base c3Base p s = some i := by
  have h2 := c2Fetch_off_lt hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp1 disp2).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    exact fun hc => hdisj02 s.rip hc h2
  have hc1None : c1Fetch disp3 c1Base c3Base p s = none := by
    cases h : c1Fetch disp3 c1Base c3Base p s with
    | none => rfl
    | some ins =>
      rcases c1Fetch_off_lt h with h1 | h3
      · exact absurd h2 (hdisj12 s.rip h1)
      · exact absurd h3 (hdisj23 s.rip h2)
  have hcallerNone : fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp1 disp2 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hc1None, hf]

private theorem closes_prefix_noncall_nonret {d : Nat} {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes d (p :: tr) = closes d tr := by
  simp [closes, hnr, hnc]

private theorem closes_append_of_closed {tr1 tr2 : List (Val × Instr)} :
    ∀ {d1 d2 : Nat},
      closes d1 tr1 = true →
      closes d2 tr2 = true →
      closes (d1 + d2 + 1) (tr1 ++ tr2) = true := by
  induction tr1 with
  | nil =>
    intro d1 d2 h1 _
    simp [closes] at h1
  | cons p rest ih =>
    intro d1 d2 h1 h2
    rcases p with ⟨pc, ins⟩
    by_cases hret : isReturn ins = true
    · cases d1 with
      | zero =>
        simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1
        subst h1
        simpa [closes, hret] using h2
      | succ d1' =>
        simp only [closes, hret, ↓reduceIte] at h1
        simp only [List.cons_append, closes, hret, ↓reduceIte]
        simpa [Nat.succ_add, Nat.add_assoc] using ih h1 h2
    · have hretf : isReturn ins = false := Bool.eq_false_iff.mpr hret
      by_cases hcall : isCall ins = true
      · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall]
        have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
        rw [hsub]; exact ih h1 h2
      · have hcallf : isCall ins = false := Bool.eq_false_iff.mpr hcall
        simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at h1
        simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf]
        exact ih h1 h2

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using closes_append_of_closed (d1 := 0) (d2 := 0) h1 h2

/-! ### Instruction Step Lemmas -/

private theorem step_sub_reg_mem (sz : Size) (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .sub sz (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView sz (s.regs.get r)
          (Flags.subResult sz (s.getReg sz r) (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len))))),
        flags := Flags.sub sz (s.getReg sz r) (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, hl, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.readMem, wellFormed2, Operand.isMem]

private theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i0 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i46 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i46 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i4 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i4 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp) (s.regs.get .rsi) 8 ∧
    s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i4 s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get .rsi)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_lea_rsp (dst : GPR) (disp : Val) (s : Cpu) (hlive : s.ms = none) :
    let ins : Instr := ⟨.lea .q dst { base := some .rsp, disp := disp }, 5⟩
    let s' := X86.step ins s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get .rsp + disp ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.lea .q dst { base := some .rsp, disp := disp }, 5⟩ s =
      (s.setReg .q dst (s.regs.get .rsp + disp)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step ⟨.call (.rel disp), 5⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.call (.rel disp), 5⟩ s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i18 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i18 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + 16#64) 1#64 8 ∧
    s'.rip = s.rip + 9#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i18 s =
      (s.writeMem .q (s.regs.get .rsp + 16#64) 1#64).setRip (s.rip + 9#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i37 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i37 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i37 s =
      (s.setReg .q .rdx (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i50 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have heq := step_ret_taken (s := s) (len := 1) hlive hcanon
  change X86.step i50 s = _ at heq
  rw [heq]
  refine ⟨hlive, rfl, ?_, rfl, ?_, ?_⟩
  · rfl
  · simp [Cpu.setReg, Regs.get_set_same]
  · intro g hg; simp only [Cpu.setReg]; exact Regs.get_set_ne _ _ _ _ hg.symm

/-! ### Stack / Address Arithmetic Helpers -/

private theorem bv64_add_sub_cancel' (x y : Val) : x + (y - x) = y := by bv_omega

private theorem bv64_add_13_5_sub_18 (b c : Val) : b + BitVec.ofNat 64 13 + 5#64 + (c - (b + 18#64)) = c := by bv_omega
private theorem bv64_add_41_5_sub_46 (b c : Val) : b + BitVec.ofNat 64 41 + 5#64 + (c - (b + 46#64)) = c := by bv_omega
private theorem bv64_sub_40_sub_8 (x : Val) : x - 40#64 - 8#64 = x - 48#64 := by bv_omega
private theorem bv64_sub_48_add_8 (x : Val) : x - 48#64 + 8 = x - 40#64 := by bv_omega
private theorem bv64_sub_40_add_16 (x : Val) : x - 40#64 + 16#64 = x - 24#64 := by bv_omega
private theorem bv64_add_13_5 (b : Val) : b + BitVec.ofNat 64 13 + 5#64 = b + 18#64 := by bv_omega
private theorem bv64_add_41_5 (b : Val) : b + BitVec.ofNat 64 41 + 5#64 = b + 46#64 := by bv_omega

private theorem bv64_sub_40_add_40 (x : Val) : x - 40#64 + 40#64 = x := by bv_omega
private theorem bv64_add_eq_sub48_add (x : Val) (j : Nat) : x + BitVec.ofNat 64 j = x - 48#64 + BitVec.ofNat 64 (48 + j) := by bv_omega
private theorem bv64_add_sub_sub48 (x : Val) (j : Nat) : x + BitVec.ofNat 64 j - (x - 48#64) = BitVec.ofNat 64 (48 + j) := by bv_omega
private theorem bv64_sub40_add_j (x : Val) (j : Nat) : x - 40#64 + BitVec.ofNat 64 j = x - 48#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
private theorem bv64_sub24_add_j (x : Val) (j : Nat) : x - 40#64 + 16#64 + BitVec.ofNat 64 j = x - 48#64 + BitVec.ofNat 64 (24 + j) := by bv_omega
private theorem bv64_sub40_sub8_add_j (x : Val) (j : Nat) : x - 40#64 - 8#64 + BitVec.ofNat 64 j = x - 48#64 + BitVec.ofNat 64 j := by bv_omega

private theorem bv64_sub_48_add_8_sub_8 (x : Val) : x - 48#64 + 8 - 8#64 = x - 48#64 := by bv_omega

private theorem val_sub_40_add_off_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 48) :
    (rsp - 40#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 40 + off := by
  have hlt : rsp.toNat < 2 ^ 64 := rsp.isLt
  have hsub : (rsp - 40#64).toNat = rsp.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]
    rfl
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rsp.toNat - 40 + off < 2 ^ 64)]

private theorem val_sub_48_add_off_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 56) :
    (rsp - 48#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 48 + off := by
  have hlt : rsp.toNat < 2 ^ 64 := rsp.isLt
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]
    rfl
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rsp.toNat - 48 + off < 2 ^ 64)]

private theorem val_rsp_diff_8 (rsp : Val) :
    (rsp + 8 - rsp).toNat = 8 := by
  have h1 : rsp + 8 - rsp = 8#64 := by bv_omega
  rw [h1]; rfl

private theorem val_rsp_diff_48 (rsp : Val) :
    (rsp + 8 - (rsp - 40#64)).toNat = 48 := by
  have h1 : rsp + 8 - (rsp - 40#64) = 48#64 := by bv_omega
  rw [h1]; rfl

private theorem val_rsp_diff_56 (rsp : Val) :
    (rsp + 8 - (rsp - 48#64)).toNat = 56 := by
  have h1 : rsp + 8 - (rsp - 48#64) = 56#64 := by bv_omega
  rw [h1]; rfl

private theorem filter_stack_addresses_nil (e : Contract.Env) (l : List DataAccess)
    (h : ∀ d ∈ l, ∀ j < d.bytes, stack e (d.address + BitVec.ofNat 64 j)) :
    (l.flatMap DataAccess.addresses).filter (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨d, hd, j, hj, rfl⟩
  simp [h d hd j hj]

private theorem readLE_eq_of_bytes (m1 m2 : Memory) (a n : Nat)
    (h : ∀ j < n, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a n = readLE m2 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by simpa [byteAt] using h 0 (by omega)
    have htail : readLE m1 (a + 1) n = readLE m2 (a + 1) n :=
      ih (a + 1) fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)
    rw [hb, htail]

private theorem readSize_q_eq_of_bytes (m1 m2 : Mem) (base : Val)
    (h : ∀ j < 8, m1.read (base + BitVec.ofNat 64 j) = m2.read (base + BitVec.ofNat 64 j)) :
    m1.readSize .q base = m2.readSize .q base := by
  have hN : ∀ n (hn : n ≤ 8) (off : Nat) (hoff : off + n ≤ 8),
      m1.readN (base + BitVec.ofNat 64 off) n = m2.readN (base + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; simp [Mem.readN]
    | succ n ih =>
      intro hn off hoff
      simp only [Mem.readN]
      have hadd : base + BitVec.ofNat 64 off + 1 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [h off (by omega), hadd, ih (by omega) (off + 1) (by omega)]
  simp only [Mem.readSize]
  have h8 := hN 8 (Nat.le_refl _) 0 (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h8

private theorem readSize_q_writeN_self (mem : Mem) (a v : Val) (ha : Fits a.toNat 8) :
    (mem.writeN a v 8).readSize .q a = v := by
  have had : addr a.toNat = a := BitVec.eq_of_toNat_eq (by simp [addr])
  have h1 := readSize_q_u64At (mem.writeN a v 8) (mem.writeN a v 8).read a.toNat (fun _ => rfl) ha
  have h2 : u64At (mem.writeN a v 8).read a.toNat = v.toNat := by
    unfold u64At
    simpa [had] using readLE_write8 mem a.toNat v ha
  rw [had] at h1
  apply BitVec.eq_of_toNat_eq
  rw [h1, h2]

private theorem addr_toNat_of_lt {a : Nat} (ha : a < 2 ^ 64) : (addr a).toNat = a := by
  simp [addr, Nat.mod_eq_of_lt ha]

/-! ### Callee Trace Extraction -/

private theorem gce_trace_info {c1Base c3Base disp3 : Val} {p : Preset} {tmpAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hload1 : bytesLoaded (c1LinkedBytes disp3) c1Base s.mem)
    (hload3 : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) s.mem)
    (hvalid3 : Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base (c3Bytes p).size)
    (hdisp3_eq : c1Base + 9#64 + disp3 = c3Base)
    (hcanon3 : canonical c3Base = true)
    (hdisj13 : ∀ q, (q - c1Base).toNat < 9 → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (hlive : s.ms = none)
    (hpc : s.rip = c1Base)
    (hrsi : s.regs.get .rsi = addr tmpAddr)
    (hfitTmp : Fits tmpAddr 8)
    (hdisj3 : ∀ k < 13, ¬Within tmpAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within tmpAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (c1Fetch disp3 c1Base c3Base p) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = 7 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi + 48#64, 8⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rsi, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let g0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
  let g4 : Instr := ⟨.jmp (.rel disp3), 5⟩
  let ce0 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst0
  let ce1 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 p
  let ce2 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst2
  let ce3 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst3
  let ce4 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst4
  have hc1_sz : (c1LinkedBytes disp3).size = 9 := rfl
  have hpc0 : s.rip = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : c1Fetch disp3 c1Base c3Base p s = some g0 := by
    unfold c1Fetch Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch
    rw [fetchAt_of_loaded (c1LinkedBytes disp3) (c1InstrAt disp3) c1Base s 0 g0 hload1 hpc0 rfl
      (by rw [hc1_sz]; decide)]
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step g0 s
    have hstop0 : s.stopped = false := by simp [Cpu.stopped, hlive]
    have htr48 : Value.trunc .q 48#64 = 48#64 := by decide
    have hs1_eq : s1 = ((s.setFlags (Flags.add .q (s.getReg .q .rdi) 48#64 s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + 48#64))).setRip (s.rip + 4#64) := by
      simp [s1, g0, X86.step, hstop0, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr48]
    have hlive1 : s1.ms = none := by rw [hs1_eq]; exact hlive
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq]; rfl
    have hrip1 : s1.rip = c1Base + BitVec.ofNat 64 4 := by
      rw [hs1_eq]; simp [Cpu.setRip, hpc0]
    have hrdi1 : s1.regs.get .rdi = s.regs.get .rdi + 48#64 := by
      rw [hs1_eq, Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
    have hrsi1 : s1.regs.get .rsi = s.regs.get .rsi := by
      rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; rfl
    have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
      rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; rfl
    have hf1 : c1Fetch disp3 c1Base c3Base p s1 = some g4 := by
      unfold c1Fetch Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch
      rw [fetchAt_of_loaded (c1LinkedBytes disp3) (c1InstrAt disp3) c1Base s1 4 g4
        (hmem1 ▸ hload1) hrip1 rfl (by rw [hc1_sz]; change 4 + 5 ≤ 9; omega)]
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, g0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step g4 s1
      have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hlive1]
      have hcanon_jmp : canonical (s1.rip + 5#64 + disp3) = true := by
        rw [hrip1, show c1Base + BitVec.ofNat 64 4 + 5#64 + disp3 = c1Base + 9#64 + disp3 by bv_omega,
          hdisp3_eq]
        exact hcanon3
      have hs2_eq : s2 = { s1 with rip := s1.rip + 5#64 + disp3 } := by
        simp [s2, g4, X86.step, hstop1, Cpu.setRipChecked, hcanon_jmp]
      have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
      have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hmem1
      have hrip2 : s2.rip = c3Base := by
        rw [hs2_eq, hrip1, show c1Base + BitVec.ofNat 64 4 + 5#64 + disp3 = c1Base + 9#64 + disp3 by bv_omega,
          hdisp3_eq]
      have hrdi2 : s2.regs.get .rdi = s.regs.get .rdi + 48#64 := by rw [hs2_eq]; exact hrdi1
      have hrsi2 : s2.regs.get .rsi = s.regs.get .rsi := by rw [hs2_eq]; exact hrsi1
      have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by rw [hs2_eq]; exact hrsp1
      have hFetchC3 : ∀ (st : Cpu) (off : Nat) (ins : Instr),
          off + ins.len ≤ 13 →
          st.rip = c3Base + BitVec.ofNat 64 off →
          Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt (c3Bytes p) off = some ins →
          Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) st.mem →
          c1Fetch disp3 c1Base c3Base p st = some ins := by
        intro st off ins hof hrip hd hld3
        have hnc1 : ¬((st.rip - c1Base).toNat < 9) := by
          intro h1
          have h3 : (st.rip - c3Base).toNat < (c3Bytes p).size := by
            rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size]
            have hoff13 : off < 13 := decodeAt_lt (c3Bytes_size p) hd
            exact hoff13
          exact hdisj13 st.rip h1 h3
        have hc1None : fetchAt (c1LinkedBytes disp3) (c1InstrAt disp3) c1Base st = none := by
          unfold fetchAt; dsimp only
          cases hi : c1InstrAt disp3 (st.rip - c1Base).toNat with
          | none => simp
          | some i' => exact absurd (c1InstrAt_lt hi) hnc1
        have hvalid' : Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base 13 := by
          simpa [c3Bytes_size] using hvalid3
        have hfi := Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage_at hld3 hrip hvalid' hd hof
        unfold c1Fetch Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch
        rw [hc1None]; exact hfi
      have hload3_s2 : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) s2.mem :=
        hmem2 ▸ hload3
      have hf2 : c1Fetch disp3 c1Base c3Base p s2 = some ce0 :=
        hFetchC3 s2 0 ce0 (by decide) (by simpa using hrip2)
          (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_0 p) hload3_s2
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, g0, g4, isReturn, isCall] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step ce0 s2
        have hs3_eq : s3 = { s2 with
            regs := s2.regs.set .rax (s2.mem.readSize .q (s2.regs.get .rdi)),
            rip := s2.rip + 3#64 } := by
          dsimp only [s3, ce0, Lantern.X86_64.lantern_compute_epoch_at_slot.inst0]
          have h := step_mov_reg_mem (len := 3) .q .rax { base := some .rdi } hlive2 rfl
          simpa [Value.writeView_q, Ea.addr, Ea.offset, Cpu.segBase] using h
        have hlive3 : s3.ms = none := by rw [hs3_eq]; exact hlive2
        have hmem3 : s3.mem = s.mem := by rw [hs3_eq]; exact hmem2
        have hrip3 : s3.rip = c3Base + BitVec.ofNat 64 3 := by rw [hs3_eq, hrip2]
        have hrsi3 : s3.regs.get .rsi = s.regs.get .rsi := by
          rw [hs3_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi)] using hrsi2
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by
          rw [hs3_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hrsp2
        have hf3 : c1Fetch disp3 c1Base c3Base p s3 = some ce1 :=
          hFetchC3 s3 3 ce1 (by cases p <;> decide) hrip3
            (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_3 p) (hmem3 ▸ hload3)
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, g0, g4, ce0, Lantern.X86_64.lantern_compute_epoch_at_slot.inst0, isReturn, isCall] at hcl
        · rw [hf3] at hf3'; cases hf3'
          let s4 := X86.step ce1 s3
          have hs4_eq : s4 =
              { s3 with
                regs := s3.regs.set .rax (s3.regs.get .rax >>> Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8)),
                flags := Flags.shiftFlags .shr .q (s3.getReg .q .rax)
                  (s3.regs.get .rax >>> Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8))
                  (Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8))
                  (s3.oracle.bits s3.oracle.cursor)
                  (s3.oracle.bits (s3.oracle.cursor + 1))
                  (s3.oracle.bits (s3.oracle.cursor + 2)) s3.flags,
                oracle := { s3.oracle with cursor := s3.oracle.cursor + 3 },
                rip := s3.rip + 4#64 } := by
            dsimp only [s4, ce1, Lantern.X86_64.lantern_compute_epoch_at_slot.inst1]
            have h := step_shift_reg_nonzero (len := 4) .shr .q .rax
              (if p = .mainnet then 5#8 else 3#8) hlive3
              (Lantern.X86_64.lantern_compute_epoch_at_slot.shiftCount_nonzero p)
            simpa [Lantern.X86_64.lantern_compute_epoch_at_slot.writeView_q_eq,
              Lantern.X86_64.lantern_compute_epoch_at_slot.trunc_q, Cpu.getReg] using h
          have hlive4 : s4.ms = none := by rw [hs4_eq]; exact hlive3
          have hmem4 : s4.mem = s.mem := by rw [hs4_eq]; exact hmem3
          have hrip4 : s4.rip = c3Base + BitVec.ofNat 64 7 := by
            rw [hs4_eq, hrip3, BitVec.add_assoc]; rfl
          have hrsi4 : s4.regs.get .rsi = s.regs.get .rsi := by
            rw [hs4_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi)] using hrsi3
          have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
            rw [hs4_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hrsp3
          have hf4 : c1Fetch disp3 c1Base c3Base p s4 = some ce2 :=
            hFetchC3 s4 7 ce2 (by cases p <;> decide) hrip4
              (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_7 p) (hmem4 ▸ hload3)
          rcases hrun4 with _ | ⟨_, hf4', hrun5⟩
          · simp [closes, g0, g4, ce0, ce1,
              Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
              Lantern.X86_64.lantern_compute_epoch_at_slot.inst1, isReturn, isCall] at hcl
          · rw [hf4] at hf4'; cases hf4'
            let s5 := X86.step ce2 s4
            have hs5_eq : s5 = { s4 with
                mem := s4.mem.writeSize .q (s4.regs.get .rsi) (s4.regs.get .rax),
                rip := s4.rip + 3#64 } := by
              dsimp only [s5, ce2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst2]
              have h := step_mov_mem_reg (len := 3) .q { base := some .rsi } .rax hlive4 rfl
              simpa [getReg_q, Ea.addr, Ea.offset, Cpu.segBase] using h
            have hlive5 : s5.ms = none := by rw [hs5_eq]; exact hlive4
            have hmem5_eq : s5.mem = s.mem.writeN (addr tmpAddr) (s4.regs.get .rax) 8 := by
              rw [hs5_eq, hmem4, hrsi4, hrsi]; rfl
            have hrip5 : s5.rip = c3Base + BitVec.ofNat 64 10 := by
              rw [hs5_eq, hrip4, BitVec.add_assoc]; rfl
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5_eq]; exact hrsp4
            have hload3_s5 : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) s5.mem := by
              intro j hj
              rw [hmem5_eq, writeN_read_outside_within _ _ _ tmpAddr hfitTmp _ (hdisj3 j (by rw [c3Bytes_size] at hj; exact hj))]
              exact hload3 j hj
            have hf5 : c1Fetch disp3 c1Base c3Base p s5 = some ce3 :=
              hFetchC3 s5 10 ce3 (by cases p <;> decide) hrip5
                (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_10 p) hload3_s5
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, g0, g4, ce0, ce1, ce2,
                Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                Lantern.X86_64.lantern_compute_epoch_at_slot.inst2, isReturn, isCall] at hcl
            · rw [hf5] at hf5'; cases hf5'
              let s6 := X86.step ce3 s5
              have hs6_eq : s6 =
                  { s5 with
                    regs := s5.regs.set .rax 0,
                    flags := Flags.logic .d 0 (s5.oracle.bits s5.oracle.cursor) s5.flags,
                    oracle := { s5.oracle with cursor := s5.oracle.cursor + 1 },
                    rip := s5.rip + 2#64 } := by
                dsimp only [s6, ce3, Lantern.X86_64.lantern_compute_epoch_at_slot.inst3]
                have h := step_xor_reg_reg (len := 2) .d .rax .rax hlive5
                have htrunc : Value.trunc .d (s5.getReg .d .rax ^^^ s5.getReg .d .rax) = 0 := by
                  simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
                have hwv : Value.writeView .d (s5.regs.get .rax) 0 = 0 := by
                  simp [Value.writeView, Value.trunc, BitVec.zero_and]
                rw [htrunc, hwv] at h
                exact h
              have hlive6 : s6.ms = none := by rw [hs6_eq]; exact hlive5
              have hmem6 : s6.mem = s5.mem := by rw [hs6_eq]
              have hrip6 : s6.rip = c3Base + BitVec.ofNat 64 12 := by
                rw [hs6_eq, hrip5, BitVec.add_assoc]; rfl
              have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
                rw [hs6_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hrsp5
              have hf6 : c1Fetch disp3 c1Base c3Base p s6 = some ce4 :=
                hFetchC3 s6 12 ce4 (by cases p <;> decide) hrip6
                  (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_12 p) (hmem6 ▸ hload3_s5)
              rcases hrun6 with _ | ⟨_, hf6', hrun7⟩
              · simp [closes, g0, g4, ce0, ce1, ce2, ce3,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst3, isReturn, isCall] at hcl
              · rw [hf6] at hf6'; cases hf6'
                have htr_nil : ∀ (f' : Cpu) (tr' : List (Val × Instr)),
                    Run (c1Fetch disp3 c1Base c3Base p) (X86.step ce4 s6) tr' f' →
                    closes 0 ((s.rip, g0) :: (s1.rip, g4) :: (s2.rip, ce0) :: (s3.rip, ce1) ::
                      (s4.rip, ce2) :: (s5.rip, ce3) :: (s6.rip, ce4) :: tr') = true →
                    tr' = [] ∧ f' = X86.step ce4 s6 := by
                  intro f' tr' hr hc
                  simp only [closes, g0, g4, ce0, ce1, ce2, ce3, ce4,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst3,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst4,
                    isReturn, isCall, Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff] at hc
                  subst hc
                  cases hr with
                  | nil => exact ⟨rfl, rfl⟩
                obtain ⟨rfl, rfl⟩ := htr_nil f _ hrun7 hcl
                have hcanon_ret6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
                  rw [hmem6, hmem5_eq, hrsp6]
                  have hread : (s.mem.writeN (addr tmpAddr) (s4.regs.get .rax) 8).readSize .q (s.regs.get .rsp) =
                      s.mem.readSize .q (s.regs.get .rsp) :=
                    readSize_q_eq_of_bytes _ _ _ fun j hj =>
                      writeN_read_outside_within _ _ _ tmpAddr hfitTmp _ (hdisjStack j hj)
                  rw [hread]; exact hcanonRet
                have hf_eq : X86.step ce4 s6 =
                    { s6.setReg .q .rsp (s6.regs.get .rsp + 8) with
                      rip := s6.mem.readSize .q (s6.regs.get .rsp) } := by
                  dsimp only [ce4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4]
                  have h := step_ret_taken (s := s6) (len := 1) hlive6 hcanon_ret6
                  simpa [Cpu.readMem] using h
                refine ⟨by rw [hf_eq]; exact hlive6, rfl, ?_, ?_, ?_, ?_⟩
                · simp only [observe, List.map_cons, List.map_nil]
                  have hobs1 : X86.step g0 s = s1 := rfl
                  have hobs2 : X86.step g4 s1 = s2 := rfl
                  have hobs3 : X86.step ce0 s2 = s3 := rfl
                  have hobs4 : X86.step ce1 s3 = s4 := rfl
                  have hobs5 : X86.step ce2 s4 = s5 := rfl
                  have hobs6 : X86.step ce3 s5 = s6 := rfl
                  rw [hobs1, hobs2, hobs3, hobs4, hobs5, hobs6]
                  simp [accessList, accessOf, g0, g4, ce0, ce1, ce2, ce3, ce4,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst3,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst4,
                    dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi2, hrsp6]
                · simp only [observe, List.map_cons, List.map_nil]
                  have hobs1 : X86.step g0 s = s1 := rfl
                  have hobs2 : X86.step g4 s1 = s2 := rfl
                  have hobs3 : X86.step ce0 s2 = s3 := rfl
                  have hobs4 : X86.step ce1 s3 = s4 := rfl
                  have hobs5 : X86.step ce2 s4 = s5 := rfl
                  have hobs6 : X86.step ce3 s5 = s6 := rfl
                  rw [hobs1, hobs2, hobs3, hobs4, hobs5, hobs6]
                  simp [accessList, accessOf, g0, g4, ce0, ce1, ce2, ce3, ce4,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst3,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst4,
                    dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsi4]
                · intro x hx
                  simp only [observe, List.map_cons, List.map_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                · intro x hx
                  simp only [observe, List.map_cons, List.map_nil] at hx
                  have hobs1 : X86.step g0 s = s1 := rfl
                  have hobs2 : X86.step g4 s1 = s2 := rfl
                  have hobs3 : X86.step ce0 s2 = s3 := rfl
                  have hobs4 : X86.step ce1 s3 = s4 := rfl
                  have hobs5 : X86.step ce2 s4 = s5 := rfl
                  have hobs6 : X86.step ce3 s5 = s6 := rfl
                  rw [hobs1, hobs2, hobs3, hobs4, hobs5, hobs6] at hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · rfl
                  · exact hrsp1
                  · exact hrsp2
                  · exact hrsp3
                  · exact hrsp4
                  · exact hrsp5
                  · exact hrsp6

private theorem ssub_fetch_at {c2Base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (hrip : s.rip = c2Base + BitVec.ofNat 64 off)
    (hoff : off < 16)
    (hdec : Lantern.X86_64.lantern_saturating_sub.decodeBytes
      (s.mem.read s.rip) (s.mem.read (s.rip + 1)) (s.mem.read (s.rip + 2)) = some i) :
    c2Fetch c2Base s = some i := by
  have hsub : (s.rip - c2Base).toNat = off := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  unfold c2Fetch Lantern.X86_64.lantern_saturating_sub.fetchMem
  rw [hsub, c2Bytes_size]
  simpa [hoff] using hdec

private theorem decodeBytes_j2 (b2 : BitVec 8) :
    Lantern.X86_64.lantern_saturating_sub.decodeBytes 0x73#8 0x02#8 b2 = some ⟨.jcc .ae 2, 2⟩ :=
  rfl

private theorem decodeBytes_j3 (b2 : BitVec 8) :
    Lantern.X86_64.lantern_saturating_sub.decodeBytes 0x31#8 0xc0#8 b2 =
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ :=
  rfl

private theorem decodeBytes_j6 (b1 b2 : BitVec 8) :
    Lantern.X86_64.lantern_saturating_sub.decodeBytes 0xc3#8 b1 b2 = some ⟨.ret, 1⟩ :=
  rfl

private theorem ssub_trace_info {c2Base : Val} {outAddr : Nat}
    {s f : Cpu} {tr : List (Val × Instr)}
    (hload : Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base s.mem)
    (hfitOut : Fits outAddr 8)
    (hdisjOut : ∀ k < 16, ¬Within outAddr 8 (c2Base + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanon10 : canonical (c2Base + 10) = true)
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hlive : s.ms = none)
    (hpc : s.rip = c2Base)
    (hrdx : s.regs.get .rdx = addr outAddr)
    (hrun : Run (c2Fetch c2Base) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = (if (s.mem.readSize .q (s.regs.get .rdi) < s.mem.readSize .q (s.regs.get .rsi)) then 7 else 6) ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rdi, 8⟩, ⟨false, s.regs.get .rsi, 8⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == true) =
      [⟨true, s.regs.get .rdx, 8⟩] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  let j0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
  let j1 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
  let j2 : Instr := ⟨.jcc .ae 2, 2⟩
  let j3 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  let j4 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
  let j5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  let j6 : Instr := ⟨.ret, 1⟩
  have hbyte : ∀ (mem : Mem) (k : Fin c2Bytes.size),
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base mem →
      mem.read (c2Base + BitVec.ofNat 64 k.val) = c2Bytes[k.val].toBitVec :=
    fun _ k hl => hl k
  have hpc0 : s.rip = c2Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : c2Fetch c2Base s = some j0 := by
    apply ssub_fetch_at hpc0 (by decide)
    rw [hpc0]
    have h0 := hbyte s.mem ⟨0, by decide⟩ hload
    have h1 := hbyte s.mem ⟨1, by decide⟩ hload
    have h2 := hbyte s.mem ⟨2, by decide⟩ hload
    have ha1 : c2Base + BitVec.ofNat 64 0 + 1 = c2Base + BitVec.ofNat 64 1 := by bv_omega
    have ha2 : c2Base + BitVec.ofNat 64 0 + 2 = c2Base + BitVec.ofNat 64 2 := by bv_omega
    rw [ha1, ha2, h0, h1, h2]; decide
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step j0 s
    have hs1_eq : s1 = { s with
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi)),
        rip := s.rip + 3 } := by
      dsimp only [s1, j0]
      have h := step_mov_reg_mem (s := s) (len := 3) .q .rax { base := some .rdi } hlive rfl
      simpa [Value.writeView_q, Ea.addr, Ea.offset, Cpu.segBase] using h
    have hlive1 : s1.ms = none := by rw [hs1_eq]; exact hlive
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq]
    have hrip1 : s1.rip = c2Base + BitVec.ofNat 64 3 := by
      rw [hs1_eq, hpc0, BitVec.add_assoc]; rfl
    have hrax1 : s1.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) := by rw [hs1_eq]; simp
    have hrsi1 : s1.regs.get .rsi = s.regs.get .rsi := by
      rw [hs1_eq]; simp [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsi)]
    have hrdx1 : s1.regs.get .rdx = s.regs.get .rdx := by
      rw [hs1_eq]; simp [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx)]
    have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by
      rw [hs1_eq]; simp [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)]
    have hf1 : c2Fetch c2Base s1 = some j1 := by
      apply ssub_fetch_at hrip1 (by decide)
      rw [hrip1, hmem1]
      have h3 := hbyte s.mem ⟨3, by decide⟩ hload
      have h4 := hbyte s.mem ⟨4, by decide⟩ hload
      have h5 := hbyte s.mem ⟨5, by decide⟩ hload
      have ha1 : c2Base + BitVec.ofNat 64 3 + 1 = c2Base + BitVec.ofNat 64 4 := by bv_omega
      have ha2 : c2Base + BitVec.ofNat 64 3 + 2 = c2Base + BitVec.ofNat 64 5 := by bv_omega
      rw [ha1, ha2, h3, h4, h5]; decide
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, j0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step j1 s1
      have hs2_eq : s2 = { s1 with
          regs := s1.regs.set .rax (Flags.subResult .q (s1.regs.get .rax) (s1.mem.readSize .q (s1.regs.get .rsi))),
          flags := Flags.sub .q (s1.regs.get .rax) (s1.mem.readSize .q (s1.regs.get .rsi)) s1.flags,
          rip := s1.rip + 3 } := by
        dsimp only [s2, j1]
        have h := step_sub_reg_mem .q .rax { base := some .rsi } 3 s1 hlive1 rfl
        simpa [Value.writeView_q, getReg_q, Ea.addr, Ea.offset, Cpu.segBase] using h
      have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
      have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hmem1
      have hrip2 : s2.rip = c2Base + BitVec.ofNat 64 6 := by
        rw [hs2_eq, hrip1, BitVec.add_assoc]; rfl
      have hrdx2 : s2.regs.get .rdx = s.regs.get .rdx := by
        rw [hs2_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx)] using hrdx1
      have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
        rw [hs2_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hrsp1
      have hcf2 : s2.flags.cf = decide (s.mem.readSize .q (s.regs.get .rdi) < s.mem.readSize .q (s.regs.get .rsi)) := by
        rw [hs2_eq, hrax1, hrsi1, hmem1]
        simp [Flags.sub, Flags.subCF, Value.uval, BitVec.lt_def]
      have hf2 : c2Fetch c2Base s2 = some j2 := by
        apply ssub_fetch_at hrip2 (by decide)
        rw [hrip2, hmem2]
        have h6 : s.mem.read (c2Base + BitVec.ofNat 64 6) = 0x73#8 := hbyte s.mem ⟨6, by decide⟩ hload
        have h7 : s.mem.read (c2Base + BitVec.ofNat 64 7) = 0x02#8 := hbyte s.mem ⟨7, by decide⟩ hload
        have ha1 : c2Base + BitVec.ofNat 64 6 + 1 = c2Base + BitVec.ofNat 64 7 := by bv_omega
        rw [ha1, h6, h7]
        exact decodeBytes_j2 _
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, j0, j1, isReturn, isCall] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step j2 s2
        have hnr2 : s2.rip + BitVec.ofNat 64 2 + 2#64 = s2.rip + 4 := by ac_rfl
        have hcanon_jcc : Cc.ae.eval s2.flags = true → canonical (s2.rip + BitVec.ofNat 64 2 + 2#64) = true := by
          intro _
          rw [hnr2, hrip2]
          simpa [BitVec.add_assoc] using hcanon10
        have hs3_eq : s3 = { s2 with rip := if !s2.flags.cf then s2.rip + 4 else s2.rip + 2 } := by
          dsimp only [s3, j2]
          have h := step_jcc (s := s2) (len := 2) .ae 2#64 hlive2 hcanon_jcc
          simpa [Cc.eval, hnr2] using h
        have hlive3 : s3.ms = none := by rw [hs3_eq]; exact hlive2
        have hmem3 : s3.mem = s.mem := by rw [hs3_eq]; exact hmem2
        have hrdx3 : s3.regs.get .rdx = s.regs.get .rdx := by rw [hs3_eq]; exact hrdx2
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by rw [hs3_eq]; exact hrsp2
        have htail : ∀ (st : Cpu) (hst_live : st.ms = none) (hst_mem : st.mem = s.mem)
            (hst_rip : st.rip = c2Base + BitVec.ofNat 64 10)
            (hst_rdx : st.regs.get .rdx = addr outAddr) (hst_rsp : st.regs.get .rsp = s.regs.get .rsp)
            {f' : Cpu} {tr' : List (Val × Instr)},
            Run (c2Fetch c2Base) st tr' f' →
            closes 0 tr' = true →
            f'.ms = none ∧
            tr' = [(st.rip, j4), (st.rip + 3, j5), (st.rip + 5, j6)] ∧
            st.regs.get .rsp = s.regs.get .rsp ∧
            (X86.step j4 st).regs.get .rsp = s.regs.get .rsp ∧
            (X86.step j5 (X86.step j4 st)).regs.get .rsp = s.regs.get .rsp := by
          intro st hst_live hst_mem hst_rip hst_rdx hst_rsp f' tr' hrun_t hcl_t
          have hf_st : c2Fetch c2Base st = some j4 := by
            apply ssub_fetch_at hst_rip (by decide)
            rw [hst_rip, hst_mem]
            have h10 := hbyte s.mem ⟨10, by decide⟩ hload
            have h11 := hbyte s.mem ⟨11, by decide⟩ hload
            have h12 := hbyte s.mem ⟨12, by decide⟩ hload
            have ha1 : c2Base + BitVec.ofNat 64 10 + 1 = c2Base + BitVec.ofNat 64 11 := by bv_omega
            have ha2 : c2Base + BitVec.ofNat 64 10 + 2 = c2Base + BitVec.ofNat 64 12 := by bv_omega
            rw [ha1, ha2, h10, h11, h12]; decide
          rcases hrun_t with _ | ⟨_, hfa, hr1⟩
          · simp [closes] at hcl_t
          · rw [hf_st] at hfa; cases hfa
            let st1 := X86.step j4 st
            have hst1_eq : st1 = { st with
                mem := st.mem.writeSize .q (st.regs.get .rdx) (st.regs.get .rax),
                rip := st.rip + 3 } := by
              dsimp only [st1, j4]
              have h := step_mov_mem_reg (s := st) (len := 3) .q { base := some .rdx } .rax hst_live rfl
              simpa [getReg_q, Ea.addr, Ea.offset, Cpu.segBase] using h
            have hst1_live : st1.ms = none := by rw [hst1_eq]; exact hst_live
            have hst1_mem : st1.mem = s.mem.writeN (addr outAddr) (st.regs.get .rax) 8 := by
              rw [hst1_eq, hst_mem, hst_rdx]; rfl
            have hst1_rip : st1.rip = c2Base + BitVec.ofNat 64 13 := by
              rw [hst1_eq, hst_rip, BitVec.add_assoc]; rfl
            have hst1_rsp : st1.regs.get .rsp = s.regs.get .rsp := by rw [hst1_eq]; exact hst_rsp
            have hload_st1 : Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base st1.mem := by
              intro k
              rw [hst1_mem, writeN_read_outside_within _ _ _ outAddr hfitOut _ (hdisjOut k.val k.isLt)]
              exact hload k
            have hf_st1 : c2Fetch c2Base st1 = some j5 := by
              apply ssub_fetch_at hst1_rip (by decide)
              rw [hst1_rip]
              have h13 := hbyte st1.mem ⟨13, by decide⟩ hload_st1
              have h14 := hbyte st1.mem ⟨14, by decide⟩ hload_st1
              have h15 := hbyte st1.mem ⟨15, by decide⟩ hload_st1
              have ha1 : c2Base + BitVec.ofNat 64 13 + 1 = c2Base + BitVec.ofNat 64 14 := by bv_omega
              have ha2 : c2Base + BitVec.ofNat 64 13 + 2 = c2Base + BitVec.ofNat 64 15 := by bv_omega
              rw [ha1, ha2, h13, h14, h15]; decide
            rcases hr1 with _ | ⟨_, hfb, hr2⟩
            · simp [closes, j4, isReturn, isCall] at hcl_t
            · rw [hf_st1] at hfb; cases hfb
              let st2 := X86.step j5 st1
              have hst2_eq : st2 =
                  { st1 with
                    regs := st1.regs.set .rax 0,
                    flags := Flags.logic .d 0 (st1.oracle.bits st1.oracle.cursor) st1.flags,
                    oracle := { st1.oracle with cursor := st1.oracle.cursor + 1 },
                    rip := st1.rip + 2 } := by
                dsimp only [st2, j5]
                have h := step_xor_reg_reg (s := st1) (len := 2) .d .rax .rax hst1_live
                have htrunc : Value.trunc .d (st1.getReg .d .rax ^^^ st1.getReg .d .rax) = 0 := by
                  simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
                have hwv : Value.writeView .d (st1.regs.get .rax) 0 = 0 := by
                  simp [Value.writeView, Value.trunc, BitVec.zero_and]
                rw [htrunc, hwv] at h
                exact h
              have hst2_live : st2.ms = none := by rw [hst2_eq]; exact hst1_live
              have hst2_mem : st2.mem = st1.mem := by rw [hst2_eq]
              have hst2_rip : st2.rip = c2Base + BitVec.ofNat 64 15 := by
                rw [hst2_eq, hst1_rip, BitVec.add_assoc]; rfl
              have hst2_rsp : st2.regs.get .rsp = s.regs.get .rsp := by
                rw [hst2_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hst1_rsp
              have hf_st2 : c2Fetch c2Base st2 = some j6 := by
                apply ssub_fetch_at hst2_rip (by decide)
                rw [hst2_rip, hst2_mem]
                have h15 : st1.mem.read (c2Base + BitVec.ofNat 64 15) = 0xc3#8 :=
                  hbyte st1.mem ⟨15, by decide⟩ hload_st1
                rw [h15]
                exact decodeBytes_j6 _ _
              rcases hr2 with _ | ⟨_, hfc, hr3⟩
              · simp [closes, j4, j5, isReturn, isCall] at hcl_t
              · rw [hf_st2] at hfc; cases hfc
                have htr_nil : ∀ (f'' : Cpu) (tr'' : List (Val × Instr)),
                    Run (c2Fetch c2Base) (X86.step j6 st2) tr'' f'' →
                    closes 0 ((st.rip, j4) :: (st1.rip, j5) :: (st2.rip, j6) :: tr'') = true →
                    tr'' = [] ∧ f'' = X86.step j6 st2 := by
                  intro f'' tr'' hr hc
                  simp only [closes, j4, j5, j6, isReturn, isCall, Bool.false_eq_true, ↓reduceIte,
                    List.isEmpty_iff] at hc
                  subst hc
                  cases hr with
                  | nil => exact ⟨rfl, rfl⟩
                obtain ⟨rfl, rfl⟩ := htr_nil f' _ hr3 hcl_t
                have hcanon_st2 : canonical (st2.mem.readSize .q (st2.regs.get .rsp)) = true := by
                  rw [hst2_mem, hst1_mem, hst2_rsp]
                  have hread : (s.mem.writeN (addr outAddr) (st.regs.get .rax) 8).readSize .q (s.regs.get .rsp) =
                      s.mem.readSize .q (s.regs.get .rsp) :=
                    readSize_q_eq_of_bytes _ _ _ fun j hj =>
                      writeN_read_outside_within _ _ _ outAddr hfitOut _ (hdisjStack j hj)
                  rw [hread]; exact hcanonRet
                have hf_eq : X86.step j6 st2 =
                    { st2.setReg .q .rsp (st2.regs.get .rsp + 8) with
                      rip := st2.mem.readSize .q (st2.regs.get .rsp) } := by
                  dsimp only [j6]
                  have h := step_ret_taken (s := st2) (len := 1) hst2_live hcanon_st2
                  simpa [Cpu.readMem] using h
                have hr1' : st1.rip = st.rip + 3 := by rw [hst1_eq]
                have hr2' : st2.rip = st.rip + 5 := by rw [hst2_eq, hr1', BitVec.add_assoc]; rfl
                exact ⟨by rw [hf_eq]; exact hst2_live, by rw [hr1', hr2'], hst_rsp, hst1_rsp, hst2_rsp⟩
        by_cases hlt : s.mem.readSize .q (s.regs.get .rdi) < s.mem.readSize .q (s.regs.get .rsi)
        · have hcf_t : s2.flags.cf = true := by simp [hcf2, hlt]
          have hrip3 : s3.rip = c2Base + BitVec.ofNat 64 8 := by
            rw [hs3_eq, hcf_t]; simp [hrip2, BitVec.add_assoc]
          have hf3 : c2Fetch c2Base s3 = some j3 := by
            apply ssub_fetch_at hrip3 (by decide)
            rw [hrip3, hmem3]
            have h8 : s.mem.read (c2Base + BitVec.ofNat 64 8) = 0x31#8 := hbyte s.mem ⟨8, by decide⟩ hload
            have h9 : s.mem.read (c2Base + BitVec.ofNat 64 9) = 0xc0#8 := hbyte s.mem ⟨9, by decide⟩ hload
            have ha1 : c2Base + BitVec.ofNat 64 8 + 1 = c2Base + BitVec.ofNat 64 9 := by bv_omega
            rw [ha1, h8, h9]
            exact decodeBytes_j3 _
          rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
          · simp [closes, j0, j1, j2, isReturn, isCall] at hcl
          · rw [hf3] at hf3'; cases hf3'
            let s4 := X86.step j3 s3
            have hs4_eq : s4 =
                { s3 with
                  regs := s3.regs.set .rax 0,
                  flags := Flags.logic .d 0 (s3.oracle.bits s3.oracle.cursor) s3.flags,
                  oracle := { s3.oracle with cursor := s3.oracle.cursor + 1 },
                  rip := s3.rip + 2 } := by
              dsimp only [s4, j3]
              have h := step_xor_reg_reg (s := s3) (len := 2) .d .rax .rax hlive3
              have htrunc : Value.trunc .d (s3.getReg .d .rax ^^^ s3.getReg .d .rax) = 0 := by
                simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
              have hwv : Value.writeView .d (s3.regs.get .rax) 0 = 0 := by
                simp [Value.writeView, Value.trunc, BitVec.zero_and]
              rw [htrunc, hwv] at h
              exact h
            have hlive4 : s4.ms = none := by rw [hs4_eq]; exact hlive3
            have hmem4 : s4.mem = s.mem := by rw [hs4_eq]; exact hmem3
            have hrip4 : s4.rip = c2Base + BitVec.ofNat 64 10 := by
              rw [hs4_eq, hrip3, BitVec.add_assoc]; rfl
            have hrdx4 : s4.regs.get .rdx = addr outAddr := by
              rw [hs4_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx)] using hrdx3.trans hrdx
            have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
              rw [hs4_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hrsp3
            have hcl4 := hcl
            simp only [closes, j0, j1, j2, j3, isReturn, isCall, Bool.false_eq_true] at hcl4
            obtain ⟨hf_live, htr4, _, hst1_rsp, hst2_rsp⟩ :=
              htail s4 hlive4 hmem4 hrip4 hrdx4 hrsp4 hrun4 hcl4
            refine ⟨hf_live, ?_, ?_, ?_, ?_, ?_⟩
            · simp [hlt, htr4]
            · rw [htr4]
              dsimp only [List.map, observe]
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              have hobs4 : X86.step j3 s3 = s4 := rfl
              rw [hobs1, hobs2, hobs3, hobs4]
              simp [accessList, accessOf, j0, j1, j2, j3, j4, j5, j6, dataAccesses, operandAccess,
                Ea.addr, Ea.offset, hrsi1]
              exact hst2_rsp
            · rw [htr4]
              dsimp only [List.map, observe]
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              have hobs4 : X86.step j3 s3 = s4 := rfl
              rw [hobs1, hobs2, hobs3, hobs4]
              simp [accessList, accessOf, j0, j1, j2, j3, j4, j5, j6, dataAccesses, operandAccess,
                Ea.addr, Ea.offset, hrdx4]
              exact hrdx.symm
            · rw [htr4]
              intro x hx
              dsimp only [List.map, observe] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · rw [htr4]
              dsimp only [List.map, observe]
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              rw [hobs1, hobs2, hobs3]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
              · rfl
              · exact hrsp1
              · exact hrsp2
              · exact hrsp3
              · exact hrsp4
              · exact hst1_rsp
              · exact hst2_rsp
        · have hcf_f : s2.flags.cf = false := by simp [hcf2, hlt]
          have hrip3 : s3.rip = c2Base + BitVec.ofNat 64 10 := by
            rw [hs3_eq, hcf_f]; simp [hrip2, BitVec.add_assoc]
          have hcl3 := hcl
          simp only [closes, j0, j1, j2, isReturn, isCall, Bool.false_eq_true] at hcl3
          obtain ⟨hf_live, htr3, _, hst1_rsp, hst2_rsp⟩ :=
            htail s3 hlive3 hmem3 hrip3 (hrdx3.trans hrdx) hrsp3 hrun3 hcl3
          refine ⟨hf_live, ?_, ?_, ?_, ?_, ?_⟩
          · simp [hlt, htr3]
          · rw [htr3]
            dsimp only [List.map, observe]
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            have hobs3 : X86.step j2 s2 = s3 := rfl
            rw [hobs1, hobs2, hobs3]
            simp [accessList, accessOf, j0, j1, j2, j4, j5, j6, dataAccesses, operandAccess,
              Ea.addr, Ea.offset, hrsi1]
            exact hst2_rsp
          · rw [htr3]
            dsimp only [List.map, observe]
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            have hobs3 : X86.step j2 s2 = s3 := rfl
            rw [hobs1, hobs2, hobs3]
            simp [accessList, accessOf, j0, j1, j2, j4, j5, j6, dataAccesses, operandAccess,
              Ea.addr, Ea.offset, hrdx3, hrdx]
          · rw [htr3]
            intro x hx
            dsimp only [List.map, observe] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · rw [htr3]
            dsimp only [List.map, observe]
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            rw [hobs1, hobs2]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
            · rfl
            · exact hrsp1
            · exact hrsp2
            · exact hrsp3
            · exact hst1_rsp
            · exact hst2_rsp

/-! ### Main Evaluation Theorem (`eval_fn`) -/

private theorem run_append {fetch : Cpu → Option Instr} {s m f : Cpu} {t1 t2 : List (Val × Instr)}
    (h1 : Run fetch s t1 m) (h2 : Run fetch m t2 f) : Run fetch s (t1 ++ t2) f := by
  induction h1 with
  | nil _ => exact h2
  | step hms hf _ ih => exact .step hms hf (ih h2)

set_option maxHeartbeats 1200000 in
private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length ≤ stepBound m a ∧
      HoldsU64 f.mem.read a.out (ref a.preset m a.state) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) =
        ["lantern_get_current_epoch", "lantern_saturating_sub"] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 56 ∧
      trace.length =
        18 + (if GetCurrentEpoch.ref a.preset m a.state < 1 then 7 else 6) := by
  rcases hCalleePreset with ⟨htext, heo, hval, c1Base, c2Base, c3Base,
    hdisp1, hdisp2, hdisp3, hC1Canon, hC2Canon, hC2Canon10, hC3Canon,
    hC1Fit, hC2Fit, hC3Valid, hC1Name, hC2Name,
    hC1Auth, hC2Auth, hC3Auth,
    hDisj01, hDisj02, hDisj03, hDisj12, hDisj13, hDisj23,
    hfetch, hload⟩
  let disp1 := c1Base - (e.base + 18#64)
  let disp2 := c2Base - (e.base + 46#64)
  let disp3 := c3Base - (c1Base + 9#64)
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hBaseAdm.pc, heo]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList])
  have hloadAll : bytesLoaded (linkedBytes disp1 disp2) e.base e.cpu.mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base e.cpu.mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) e.cpu.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base e.cpu.mem := by
    simpa [hload] using hBaseAdm.loaded
  obtain ⟨hload0, hload1_0, hload3_0, hload2_0⟩ := hloadAll
  have hb56 : e.bound = 56 := by rw [hbound]; rfl
  have hsf := hBaseAdm.stackFits
  rw [hb56] at hsf
  have hrsp0_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by omega
  have hrsp0_sub48_fit : Fits (e.cpu.regs.get .rsp - 48#64).toNat 8 := by
    have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
    unfold Fits; omega
  have hrsp0_sub40_fit : Fits (e.cpu.regs.get .rsp - 40#64).toNat 8 := by
    have hsub : (e.cpu.regs.get .rsp - 40#64).toNat = (e.cpu.regs.get .rsp).toNat - 40 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]; rfl
    unfold Fits; omega
  have hstackIn : ∀ j < 56, stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow
    rw [hb56]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 48#64 := by bv_omega
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  have hCallerFetch : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 disp2) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 disp2 off = some ins →
      off + ins.len ≤ 51 →
      e.fetch st = some ins := by
    intro st off ins hl hrip hi hof
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base st off ins hl hrip hi
      (by rw [linkedBytes_size]; exact hof)]
  have hstack_no_code : ∀ p, stack e p → ¬code e p := fun p hst hc => (hBaseAdm.stackApart p hst).1 hc
  have hstack_no_c1 : ∀ p, stack e p → ¬((p - c1Base).toNat < 9) := fun p hst h1 =>
    (hC1Auth p h1).2.2 (hBaseAdm.stackPerm p hst).2
  have hstack_no_c2 : ∀ p, stack e p → ¬((p - c2Base).toNat < c2Bytes.size) := fun p hst h2 =>
    (hC2Auth p h2).2.2 (hBaseAdm.stackPerm p hst).2
  have hstack_no_c3 : ∀ p, stack e p → ¬((p - c3Base).toNat < (c3Bytes a.preset).size) := fun p hst h3 =>
    (hC3Auth p h3).2.2 (hBaseAdm.stackPerm p hst).2
  let tmp1Addr : Nat := (e.cpu.regs.get .rsp - 32#64).toNat
  let tmp2Addr : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  have htmp1_eq : addr tmp1Addr = e.cpu.regs.get .rsp - 32#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr, tmp1Addr])
  have htmp2_eq : addr tmp2Addr = e.cpu.regs.get .rsp - 24#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr, tmp2Addr])
  have htmp1_toNat : tmp1Addr = (e.cpu.regs.get .rsp).toNat - 32 := by
    dsimp only [tmp1Addr]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (32#64 : Val).toNat = 32 from rfl]; omega))]
    rfl
  have htmp2_toNat : tmp2Addr = (e.cpu.regs.get .rsp).toNat - 24 := by
    dsimp only [tmp2Addr]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (24#64 : Val).toNat = 24 from rfl]; omega))]
    rfl
  have htmp1_fit : Fits tmp1Addr 8 := by unfold Fits; omega
  have htmp2_fit : Fits tmp2Addr 8 := by unfold Fits; omega
  have htmp1_8 : tmp1Addr % 8 = 0 := by have := hBaseAdm.aligned; omega
  have htmp2_8 : tmp2Addr % 8 = 0 := by have := hBaseAdm.aligned; omega
  have htmp1_in : ∀ j < 8, stack e (addr tmp1Addr + BitVec.ofNat 64 j) := by
    intro j hj
    rw [htmp1_eq]
    have ha : e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (16 + j) := by bv_omega
    rw [ha]; exact hstackIn (16 + j) (by omega)
  have htmp2_in : ∀ j < 8, stack e (addr tmp2Addr + BitVec.ofNat 64 j) := by
    intro j hj
    rw [htmp2_eq]
    have ha : e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (24 + j) := by bv_omega
    rw [ha]; exact hstackIn (24 + j) (by omega)
  have htmp1_sub : ∀ p, Within tmp1Addr 8 p → stack e p := by
    intro p hp; unfold Within at hp
    have hdiff : p = addr tmp1Addr + BitVec.ofNat 64 (p.toNat - tmp1Addr) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, addr_toNat_of_lt (by omega : tmp1Addr < 2 ^ 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hdiff]; exact htmp1_in _ (by omega)
  have htmp2_sub : ∀ p, Within tmp2Addr 8 p → stack e p := by
    intro p hp; unfold Within at hp
    have hdiff : p = addr tmp2Addr + BitVec.ofNat 64 (p.toNat - tmp2Addr) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, addr_toNat_of_lt (by omega : tmp2Addr < 2 ^ 64), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hdiff]; exact htmp2_in _ (by omega)
  have hc1Stack_sub : ∀ p, (p - (e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 → stack e p := by
    intro p hp
    have hlow : e.cpu.regs.get .rsp - 48#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := by bv_omega
    rw [hlow] at hp
    have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (p - (e.cpu.regs.get .rsp - 48#64)).toNat := by
      bv_omega
    rw [hpeq]; exact hstackIn _ (by omega)
  -- Step 0: sub $40, %rsp
  have hf0 : e.fetch e.cpu = some i0 :=
    hCallerFetch e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp e.cpu hBaseAdm.live
  rw [← hs1_eq] at hlive1 hmem1 hrip1 hdf1 hrsp1 hother1
  have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by
    rw [hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrdi1 : s1.regs.get .rdi = addr a.state := (hother1 .rdi (by decide)).trans hrdi0
  have hrsi1 : s1.regs.get .rsi = addr a.out := (hother1 .rsi (by decide)).trans hrsi0
  have hdf1' : s1.flags.df = false := hdf1.trans hBaseAdm.direction
  have hload0_1 : bytesLoaded (linkedBytes disp1 disp2) e.base s1.mem := hmem1 ▸ hload0
  -- Step 1: mov %rsi, (%rsp)
  have hf1 : e.fetch s1 = some i4 :=
    hCallerFetch s1 4 i4 hload0_1 hpc1 rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_i4 s1 hlive1
  rw [← hs2_eq] at hlive2 hmem2 hrip2 hdf2 hregs2
  have hpc2 : s2.rip = e.base + BitVec.ofNat 64 8 := by
    rw [hrip2, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem2' : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 40#64) (addr a.out) 8 := by
    rw [hmem2, hrsp1, hrsi1, hmem1]
  have hrdi2 : s2.regs.get .rdi = addr a.state := by rw [hregs2]; exact hrdi1
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hregs2]; exact hrsp1
  have hdf2' : s2.flags.df = false := hdf2.trans hdf1'
  have hs2_mem_noStack : ∀ p, ¬stack e p → s2.mem.read p = m p := by
    intro p hp
    rw [hmem2']
    have hnw : ¬Within (e.cpu.regs.get .rsp - 40#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw
      have hsub : (e.cpu.regs.get .rsp - 40#64).toNat = (e.cpu.regs.get .rsp).toNat - 40 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]; rfl
      rw [hsub] at hw
      have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 + (p.toNat - ((e.cpu.regs.get .rsp).toNat - 40))) := by
        apply BitVec.eq_of_toNat_eq
        rw [val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega)]
        omega
      rw [hpeq]; exact hstackIn _ (by omega)
    have had : addr (e.cpu.regs.get .rsp - 40#64).toNat = e.cpu.regs.get .rsp - 40#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← had, writeN_read_outside_within _ _ _ _ hrsp0_sub40_fit p hnw, hBaseAdm.memory p]
  have hload_s2 : bytesLoaded (linkedBytes disp1 disp2) e.base s2.mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base s2.mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) s2.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base s2.mem := by
    have hwrite_outside : ∀ p, ¬stack e p → s2.mem.read p = e.cpu.mem.read p := fun p hp => by
      rw [hs2_mem_noStack p hp, hBaseAdm.memory p]
    refine ⟨⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩, ⟨hload1_0.1, fun k => ⟨(hload1_0.2 k).1, ?_⟩⟩,
      fun j hj => ?_, fun k => ?_⟩
    · rw [hwrite_outside _ (fun h => hstack_no_code _ h (by
        have hk : k.val < 51 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, bytes0_size]
        exact hk))]
      exact (hload0.2 k).2
    · rw [hwrite_outside _ (fun h => hstack_no_c1 _ h (by
        have hk : k.val < 9 := by
          have : (c1LinkedBytes disp3).size = 9 := rfl
          rw [← this]; exact k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact (hload1_0.2 k).2
    · rw [hwrite_outside _ (fun h => hstack_no_c3 _ h (by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have : (c3Bytes a.preset).size = 13 := c3Bytes_size a.preset; omega)]
        exact hj))]
      exact hload3_0 j hj
    · rw [hwrite_outside _ (fun h => hstack_no_c2 _ h (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact hload2_0 k
  -- Step 2: lea 8(%rsp), %rsi
  have hf2 : e.fetch s2 = some i8 :=
    hCallerFetch s2 8 i8 hload_s2.1 hpc2 rfl (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hrsi3, hother3⟩ := step_lea_rsp .rsi 8#64 s2 hlive2
  rw [← hs3_eq] at hlive3 hmem3 hrip3 hdf3 hrsi3 hother3
  have hpc3 : s3.rip = e.base + BitVec.ofNat 64 13 := by
    rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrdi3 : s3.regs.get .rdi = addr a.state := (hother3 .rdi (by decide)).trans hrdi2
  have hrsi3' : s3.regs.get .rsi = addr tmp1Addr := by
    rw [hrsi3, hrsp2, htmp1_eq]; bv_omega
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother3 .rsp (by decide)).trans hrsp2
  have hdf3' : s3.flags.df = false := hdf3.trans hdf2'
  -- Step 3: call disp1 (lantern_get_current_epoch)
  have hf3 : e.fetch s3 = some (i13 disp1) :=
    hCallerFetch s3 13 (i13 disp1) (hmem3 ▸ hload_s2.1) hpc3 rfl (by change 13 + 5 ≤ 51; omega)
  have hrip_c1 : s3.rip + 5#64 + disp1 = c1Base := by
    rw [hpc3]; exact bv64_add_13_5_sub_18 e.base c1Base
  have hcanon_c1 : canonical (s3.rip + 5#64 + disp1) = true := by rw [hrip_c1]; exact hC1Canon
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step (i13 disp1) s3 := ⟨_, rfl⟩
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsp4, hother4⟩ := step_call_rel s3 disp1 hlive3 hcanon_c1
  rw [← hs4_eq] at hlive4 hmem4 hrip4 hdf4 hrsp4 hother4
  have hpc4 : s4.rip = c1Base := hrip4.trans hrip_c1
  have hrdi4 : s4.regs.get .rdi = addr a.state := (hother4 .rdi (by decide)).trans hrdi3
  have hrsi4 : s4.regs.get .rsi = addr tmp1Addr := (hother4 .rsi (by decide)).trans hrsi3'
  have hrsp4' : s4.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hrsp4, hrsp3]; bv_omega
  have hdf4' : s4.flags.df = false := hdf4.trans hdf3'
  have hmem4' : s4.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 48#64) (e.base + 18#64) 8 := by
    rw [hmem4, hmem3, hrsp3, hpc3]
    have h1 := bv64_sub_40_sub_8 (e.cpu.regs.get .rsp)
    have h2 := bv64_add_13_5 e.base
    rw [h1, h2]
  have hs4_mem_noStack : ∀ p, ¬stack e p → s4.mem.read p = m p := by
    intro p hp
    rw [hmem4']
    have hnw : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw
      have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
      rw [hsub] at hw
      have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (p.toNat - ((e.cpu.regs.get .rsp).toNat - 48)) := by
        apply BitVec.eq_of_toNat_eq
        rw [val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega)]
        omega
      rw [hpeq]; exact hstackIn _ (by omega)
    have had : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← had, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit p hnw]
    exact hs2_mem_noStack p hp
  have hload_s4 : bytesLoaded (linkedBytes disp1 disp2) e.base s4.mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base s4.mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) s4.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base s4.mem := by
    have hwrite_outside : ∀ p, ¬stack e p → s4.mem.read p = s2.mem.read p := fun p hp => by
      rw [hs4_mem_noStack p hp, hs2_mem_noStack p hp]
    refine ⟨⟨hload_s2.1.1, fun k => ⟨(hload_s2.1.2 k).1, ?_⟩⟩,
      ⟨hload_s2.2.1.1, fun k => ⟨(hload_s2.2.1.2 k).1, ?_⟩⟩,
      fun j hj => ?_, fun k => ?_⟩
    · rw [hwrite_outside _ (fun h => hstack_no_code _ h (by
        have hk : k.val < 51 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, bytes0_size]
        exact hk))]
      exact (hload_s2.1.2 k).2
    · rw [hwrite_outside _ (fun h => hstack_no_c1 _ h (by
        have hk : k.val < 9 := by
          have : (c1LinkedBytes disp3).size = 9 := rfl
          rw [← this]; exact k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact (hload_s2.2.1.2 k).2
    · rw [hwrite_outside _ (fun h => hstack_no_c3 _ h (by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have : (c3Bytes a.preset).size = 13 := c3Bytes_size a.preset; omega)]
        exact hj))]
      exact hload_s2.2.2.1 j hj
    · rw [hwrite_outside _ (fun h => hstack_no_c2 _ h (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact hload_s2.2.2.2 k
  -- Invoke callee 1: lantern_get_current_epoch
  let c1Args : Lantern.Reference.GetCurrentEpoch.Args := ⟨a.preset, a.state, tmp1Addr⟩
  have hc1Ent : Lantern.Reference.GetCurrentEpoch.spec.entry s4.mem.read c1Args := by
    rcases hentry with ⟨hs8, hsFit, _, _, _⟩
    refine ⟨hs8, hsFit, htmp1_8, htmp1_fit, ?_⟩
    exact Classical.byContradiction fun hnot => by
      dsimp only [c1Args] at *
      unfold Apart at hnot
      unfold Fits at htmp1_fit hsFit
      have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      rcases not_or.mp hnot with ⟨h1, h2⟩
      have hm_lt : max tmp1Addr a.state < 2 ^ 64 := by omega
      have hstk : stack e (addr (max tmp1Addr a.state)) :=
        htmp1_sub _ ⟨by rw [addr_toNat_of_lt hm_lt]; omega, by rw [addr_toNat_of_lt hm_lt]; omega⟩
      exact (hBaseAdm.stackApart _ hstk).2.1
        ⟨by rw [addr_toNat_of_lt hm_lt]; omega, by rw [addr_toNat_of_lt hm_lt]; omega⟩
  let eC1 : Contract.Env :=
    { base := c1Base
      textSize := c1Bytes.size
      fetch := c1Fetch disp3 c1Base c3Base a.preset
      loaded := fun mem => bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
        Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) mem
      valid := True
      calleeName := e.calleeName
      cpu := s4
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hc1Sz : c1Bytes.size = 9 := rfl
  have hc1Disj3 : ∀ q, code eC1 q → ¬((q - c3Base).toNat < (c3Bytes a.preset).size) := by
    intro q hq; exact hDisj13 q (by simpa [code, eC1, hc1Sz] using hq)
  have hc1Preset : Lantern.Proofs.X86_64.lantern_get_current_epoch.HasCalleePreset eC1 a.preset :=
    ⟨rfl, rfl, rfl, c3Base, hdisp3, hC3Canon, hC3Valid, hC3Auth, hc1Disj3, rfl, rfl⟩
  have hc1RetCanon : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hrsp4', hmem4', readSize_q_writeN_self _ _ _ hrsp0_sub48_fit]
    have hk18 : (18 : Nat) < 51 := by decide
    have h18 : e.base + 18#64 = e.base + BitVec.ofNat 64 18 := rfl
    rw [h18]
    simpa [linkedBytes_size] using (hload0.2 ⟨18, hk18⟩).1
  have hc1Adm : Lantern.X86_64.lantern_get_current_epoch.machine.admissible eC1 s4.mem.read c1Args := by
    refine ⟨⟨⟨a.preset, hc1Preset⟩, ?_, rfl⟩, hc1Preset⟩
    refine
      { valid := trivial
        loaded := ⟨hload_s4.2.1, hload_s4.2.2.1⟩
        live := hlive4
        pc := by simpa [eC1] using hpc4
        memory := fun _ => rfl
        argCount := by simp [GetCurrentEpoch.argsList]
        argFit := by
          intro x hx
          simp only [GetCurrentEpoch.argsList, c1Args, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have := hentry.2.1; unfold Fits at this
            have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
            omega
          · unfold Fits at htmp1_fit; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC1, c1Args, GetCurrentEpoch.argsList, sysvArgRegs] using hrdi4
          | 1 => simpa [eC1, c1Args, GetCurrentEpoch.argsList, sysvArgRegs] using hrsi4
          | _ + 2 => change _ < 2 at hi; omega
        direction := hdf4'
        aligned := by
          rw [hrsp4']
          have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
          rw [hsub]; have := hBaseAdm.aligned; omega
        stackFits := by
          rw [hrsp4']
          have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
          change 8 ≤ (e.cpu.regs.get .rsp - 48#64).toNat + 8 ∧ (e.cpu.regs.get .rsp - 48#64).toNat + 8 ≤ 2 ^ 64
          rw [hsub]; omega
        returnCanonical := hc1RetCanon
        stackApart := fun p hst => by
          have hst' : (p - (e.cpu.regs.get .rsp - 48#64 + 8 - 8#64)).toNat < 8 := by
            change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hst
            have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp4'
            have hb : eC1.bound = 8 := rfl
            rw [hr, hb] at hst; exact hst
          have hstk := hc1Stack_sub p hst'
          refine ⟨?_, (hBaseAdm.stackApart p hstk).2.1, fun hw => ?_⟩
          · intro hc
            change (p - eC1.base).toNat < eC1.textSize at hc
            have hb : eC1.base = c1Base := rfl
            have ht : eC1.textSize = 9 := hc1Sz
            rw [hb, ht] at hc
            exact hstack_no_c1 p hstk hc
          · rw [bv64_sub_48_add_8_sub_8] at hst'
            dsimp only [Contract.Spec.writable, GetCurrentEpoch.spec, GetCurrentEpoch.writable, c1Args, Within] at hw
            rw [htmp1_toNat] at hw
            have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (p - (e.cpu.regs.get .rsp - 48#64)).toNat := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv64_add_sub_cancel' _ _).symm
            have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 40 := by
              have h1 := val_sub_48_add_off_toNat (e.cpu.regs.get .rsp) hrsp0_ge hrsp0_le (p - (e.cpu.regs.get .rsp - 48#64)).toNat (by omega)
              rw [← hpeq] at h1; omega
            omega
        dataApart := fun p hp hc => by
          change (p - eC1.base).toNat < eC1.textSize at hc
          have hb : eC1.base = c1Base := rfl
          have ht : eC1.textSize = 9 := hc1Sz
          rw [hb, ht] at hc
          exact hstack_no_c1 p (htmp1_sub p hp) hc
        codePerm := fun p hc => by
          change (p - eC1.base).toNat < eC1.textSize at hc
          have hb : eC1.base = c1Base := rfl
          have ht : eC1.textSize = 9 := hc1Sz
          rw [hb, ht] at hc
          exact ⟨(hC1Auth p hc).1, (hC1Auth p hc).2.1⟩
        stackPerm := fun p hst => by
          have hst' : (p - (e.cpu.regs.get .rsp - 48#64 + 8 - 8#64)).toNat < 8 := by
            change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hst
            have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp4'
            have hb : eC1.bound = 8 := rfl
            rw [hr, hb] at hst; exact hst
          exact hBaseAdm.stackPerm p (hc1Stack_sub p hst')
        readPerm := fun p hp => hBaseAdm.readPerm p hp
        writePerm := fun p hp => hBaseAdm.stackPerm p (htmp1_sub p hp) }
  obtain ⟨⟨fc1, runC1, trC1, hrunC1, hclC1, rfl⟩, hForallC1⟩ :=
    Lantern.X86_64.lantern_get_current_epoch.equal eC1 s4.mem.read c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 trC1) ⟨trC1, hrunC1, hclC1, rfl⟩
  have hdisj3_tmp1 : ∀ k < 13, ¬Within tmp1Addr 8 (c3Base + BitVec.ofNat 64 k) := by
    intro k hk hw
    exact hstack_no_c3 _ (htmp1_sub _ hw) (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), c3Bytes_size]
      exact hk)
  have hdisjStack_tmp1 : ∀ j < 8, ¬Within tmp1Addr 8 (s4.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hrsp4'] at hw
    unfold Within at hw
    rw [val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega), htmp1_toNat] at hw
    omega
  obtain ⟨hfc1_live, hlenC1, hreadsC1, hwritesC1, hnocallC1, hrspC1⟩ :=
    gce_trace_info hload_s4.2.1 hload_s4.2.2.1 hC3Valid
      (by dsimp only [disp3]; bv_omega) hC3Canon hDisj13 hlive4 hpc4 hrsi4 htmp1_fit hdisj3_tmp1 hdisjStack_tmp1 hc1RetCanon
      hrunC1 hclC1
  have hfc1_rip : fc1.rip = e.base + 18#64 := by
    have h1 := hRetC1.1
    have hret4 : s4.mem.readSize .q (s4.regs.get .rsp) = e.base + 18#64 := by
      rw [hrsp4', hmem4']; exact readSize_q_writeN_self _ _ _ hrsp0_sub48_fit
    change fc1.rip = eC1.cpu.mem.readSize .q (eC1.cpu.regs.get .rsp) at h1
    rw [h1, hret4]
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have h1 := hRetC1.2.1
    change fc1.regs.get .rsp = s4.regs.get .rsp + 8 at h1
    rw [h1, hrsp4']; exact bv64_sub_48_add_8 (e.cpu.regs.get .rsp)
  have hfc1_saved : ∀ g ∈ sysvCalleeSaved, fc1.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg_ne_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_ne_rsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := hRetC1.2.2.1 g hg
    change fc1.regs.get g = s4.regs.get g at h1
    rw [h1, hother4 g hg_ne_rsp, hother3 g hg_ne_rsi, hregs2, hother1 g hg_ne_rsp]
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_mem_outside : ∀ p, ¬Within tmp1Addr 8 p → ¬stack eC1 p → fc1.mem.read p = s4.mem.read p :=
    fun p hnw hnst => hGC1.unchanged p hnw (fun h => h) hnst
  have hfc1_mem_noStack : ∀ p, ¬stack e p → fc1.mem.read p = m p := fun p hnst => by
    have hns1 : ¬stack eC1 p := fun hs => by
      change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hs
      have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp4'
      have hb : eC1.bound = 8 := rfl
      rw [hr, hb] at hs
      exact hnst (hc1Stack_sub p hs)
    rw [hfc1_mem_outside p (fun hw => hnst (htmp1_sub p hw)) hns1, hs4_mem_noStack p hnst]
  have hfc1_slot0 : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out := by
    have hmem_eq : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) =
        s2.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) := by
      apply readSize_q_eq_of_bytes
      intro j hj
      have hnw1 : ¬Within tmp1Addr 8 (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
        intro hw; unfold Within at hw
        rw [val_sub_40_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega), htmp1_toNat] at hw
        omega
      have hnst1 : ¬stack eC1 (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
        intro hs
        change (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j - (s4.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hs
        have hlow : s4.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 48#64 := by
          rw [hrsp4']; bv_omega
        rw [hlow, BitVec.toNat_sub, val_sub_40_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega)] at hs
        have hsub48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
        rw [hsub48] at hs
        omega
      rw [hfc1_mem_outside _ hnw1 hnst1, hmem4']
      have hnw48 : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
        intro hw; unfold Within at hw
        have hsub48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
        rw [hsub48, val_sub_40_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega)] at hw
        omega
      have had48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
        BitVec.eq_of_toNat_eq (by simp [addr])
      rw [← had48, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ hnw48]
    rw [hmem_eq, hmem2']
    exact readSize_q_writeN_self _ _ _ hrsp0_sub40_fit
  have hfc1_tmp1_val : u64At fc1.mem.read tmp1Addr = GetCurrentEpoch.ref a.preset m a.state := by
    have h1 := hGC1.result.2
    have h2 : GetCurrentEpoch.ref a.preset s4.mem.read a.state = GetCurrentEpoch.ref a.preset m a.state := by
      unfold GetCurrentEpoch.ref GetCurrentEpoch.stateAt
      have hread : u64At s4.mem.read (a.state + GetCurrentEpoch.beaconStateSlotOffset) =
          u64At m (a.state + GetCurrentEpoch.beaconStateSlotOffset) := by
        unfold u64At
        apply readLE_eq_of_bytes
        intro j hj
        apply hs4_mem_noStack
        intro hst
        apply (hBaseAdm.stackApart _ hst).2.1
        change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) (addr (a.state + 48 + j))
        have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
        have hfitS := hentry.2.1; unfold Fits at hfitS
        unfold Within
        rw [addr_toNat_of_lt (by omega : a.state + 48 + j < 2 ^ 64)]
        omega
      simp only [GetCurrentEpoch.beaconStateSlotOffset] at hread ⊢
      rw [hread]
    rw [← h2]
    exact h1.2
  have hload_fc1 : bytesLoaded (linkedBytes disp1 disp2) e.base fc1.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base fc1.mem := by
    have hwrite_outside : ∀ p, ¬stack e p → fc1.mem.read p = s4.mem.read p := fun p hp =>
      hfc1_mem_outside p (fun hw => hp (htmp1_sub p hw)) (fun hs => by
        change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hs
        have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp4'
        have hb : eC1.bound = 8 := rfl
        rw [hr, hb] at hs
        exact hp (hc1Stack_sub p hs))
    refine ⟨⟨hload_s4.1.1, fun k => ⟨(hload_s4.1.2 k).1, ?_⟩⟩, fun k => ?_⟩
    · rw [hwrite_outside _ (fun h => hstack_no_code _ h (by
        have hk : k.val < 51 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, bytes0_size]
        exact hk))]
      exact (hload_s4.1.2 k).2
    · rw [hwrite_outside _ (fun h => hstack_no_c2 _ h (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact hload_s4.2.2.2 k
  -- Step 4: movq $1, 16(%rsp) at +18
  have hf4 : e.fetch fc1 = some i18 :=
    hCallerFetch fc1 18 i18 hload_fc1.1 hfc1_rip rfl (by decide)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i18 fc1 := ⟨_, rfl⟩
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hregs5⟩ := step_i18 fc1 hfc1_live
  rw [← hs5_eq] at hlive5 hmem5 hrip5 hdf5 hregs5
  have hpc5 : s5.rip = e.base + BitVec.ofNat 64 27 := by
    rw [hrip5, hfc1_rip, BitVec.add_assoc]; rfl
  have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hregs5]; exact hfc1_rsp
  have hdf5' : s5.flags.df = false := hdf5.trans hfc1_df
  have hmem5' : s5.mem = fc1.mem.writeN (addr tmp2Addr) 1#64 8 := by
    rw [hmem5, hfc1_rsp, htmp2_eq]
    have ha := bv64_sub_40_add_16 (e.cpu.regs.get .rsp)
    rw [ha]
  have hs5_mem_noStack : ∀ p, ¬stack e p → s5.mem.read p = m p := fun p hp => by
    rw [hmem5', writeN_read_outside_within _ _ _ tmp2Addr htmp2_fit p (fun hw => hp (htmp2_sub p hw)),
      hfc1_mem_noStack p hp]
  have hs5_tmp1_val : u64At s5.mem.read tmp1Addr = GetCurrentEpoch.ref a.preset m a.state := by
    rw [← hfc1_tmp1_val]
    unfold u64At
    apply readLE_eq_of_bytes
    intro j hj
    rw [hmem5']
    have hnw : ¬Within tmp2Addr 8 (addr (tmp1Addr + j)) := by
      intro hw; unfold Within at hw
      rw [addr_toNat_of_lt (by unfold Fits at htmp1_fit; omega), htmp1_toNat, htmp2_toNat] at hw
      omega
    exact writeN_read_outside_within _ _ _ tmp2Addr htmp2_fit _ hnw
  have hs5_tmp2_val : u64At s5.mem.read tmp2Addr = 1 := by
    rw [hmem5']
    unfold u64At
    simpa using readLE_write8 fc1.mem tmp2Addr 1#64 htmp2_fit
  have hs5_slot0 : s5.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.out := by
    rw [← hfc1_slot0]
    apply readSize_q_eq_of_bytes
    intro j hj
    rw [hmem5']
    have hnw : ¬Within tmp2Addr 8 (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      rw [val_sub_40_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega), htmp2_toNat] at hw
      omega
    exact writeN_read_outside_within _ _ _ tmp2Addr htmp2_fit _ hnw
  have hload_s5 : bytesLoaded (linkedBytes disp1 disp2) e.base s5.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base s5.mem := by
    refine ⟨⟨hload_fc1.1.1, fun k => ⟨(hload_fc1.1.2 k).1, ?_⟩⟩, fun k => ?_⟩
    · rw [hmem5', writeN_read_outside_within _ _ _ tmp2Addr htmp2_fit _ (fun hw => hstack_no_code _ (htmp2_sub _ hw) (by
        have hk : k.val < 51 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, bytes0_size]
        exact hk))]
      exact (hload_fc1.1.2 k).2
    · rw [hmem5', writeN_read_outside_within _ _ _ tmp2Addr htmp2_fit _ (fun hw => hstack_no_c2 _ (htmp2_sub _ hw) (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact hload_fc1.2 k
  -- Step 5: lea 8(%rsp), %rdi at +27
  have hf5 : e.fetch s5 = some i27 :=
    hCallerFetch s5 27 i27 hload_s5.1 hpc5 rfl (by decide)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i27 s5 := ⟨_, rfl⟩
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hrdi6, hother6⟩ := step_lea_rsp .rdi 8#64 s5 hlive5
  rw [← hs6_eq] at hlive6 hmem6 hrip6 hdf6 hrdi6 hother6
  have hpc6 : s6.rip = e.base + BitVec.ofNat 64 32 := by
    rw [hrip6, hpc5, BitVec.add_assoc]; rfl
  have hrdi6' : s6.regs.get .rdi = addr tmp1Addr := by
    rw [hrdi6, hrsp5, htmp1_eq]; bv_omega
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother6 .rsp (by decide)).trans hrsp5
  have hdf6' : s6.flags.df = false := hdf6.trans hdf5'
  -- Step 6: lea 16(%rsp), %rsi at +32
  have hf6 : e.fetch s6 = some i32 :=
    hCallerFetch s6 32 i32 (hmem6 ▸ hload_s5.1) hpc6 rfl (by decide)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i32 s6 := ⟨_, rfl⟩
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hrsi7, hother7⟩ := step_lea_rsp .rsi 16#64 s6 hlive6
  rw [← hs7_eq] at hlive7 hmem7 hrip7 hdf7 hrsi7 hother7
  have hpc7 : s7.rip = e.base + BitVec.ofNat 64 37 := by
    rw [hrip7, hpc6, BitVec.add_assoc]; rfl
  have hrdi7 : s7.regs.get .rdi = addr tmp1Addr := (hother7 .rdi (by decide)).trans hrdi6'
  have hrsi7' : s7.regs.get .rsi = addr tmp2Addr := by
    rw [hrsi7, hrsp6, htmp2_eq]; bv_omega
  have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother7 .rsp (by decide)).trans hrsp6
  have hdf7' : s7.flags.df = false := hdf7.trans hdf6'
  -- Step 7: mov (%rsp), %rdx at +37
  have hf7 : e.fetch s7 = some i37 :=
    hCallerFetch s7 37 i37 (hmem7 ▸ hmem6 ▸ hload_s5.1) hpc7 rfl (by decide)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i37 s7 := ⟨_, rfl⟩
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hrdx8, hother8⟩ := step_i37 s7 hlive7
  rw [← hs8_eq] at hlive8 hmem8 hrip8 hdf8 hrdx8 hother8
  have hpc8 : s8.rip = e.base + BitVec.ofNat 64 41 := by
    rw [hrip8, hpc7, BitVec.add_assoc]; rfl
  have hrdi8 : s8.regs.get .rdi = addr tmp1Addr := (hother8 .rdi (by decide)).trans hrdi7
  have hrsi8 : s8.regs.get .rsi = addr tmp2Addr := (hother8 .rsi (by decide)).trans hrsi7'
  have hrdx8' : s8.regs.get .rdx = addr a.out := by
    rw [hrdx8, hrsp7, hmem7, hmem6, hs5_slot0]
  have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother8 .rsp (by decide)).trans hrsp7
  have hdf8' : s8.flags.df = false := hdf8.trans hdf7'
  -- Step 8: call disp2 (lantern_saturating_sub) at +41
  have hmem8_eq : s8.mem = s5.mem := hmem8.trans (hmem7.trans hmem6)
  have hf8 : e.fetch s8 = some (i41 disp2) :=
    hCallerFetch s8 41 (i41 disp2) (hmem8_eq ▸ hload_s5.1) hpc8 rfl (by change 41 + 5 ≤ 51; omega)
  have hrip_c2 : s8.rip + 5#64 + disp2 = c2Base := by
    rw [hpc8]; exact bv64_add_41_5_sub_46 e.base c2Base
  have hcanon_c2 : canonical (s8.rip + 5#64 + disp2) = true := by rw [hrip_c2]; exact hC2Canon
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step (i41 disp2) s8 := ⟨_, rfl⟩
  obtain ⟨hlive9, hmem9, hrip9, hdf9, hrsp9, hother9⟩ := step_call_rel s8 disp2 hlive8 hcanon_c2
  rw [← hs9_eq] at hlive9 hmem9 hrip9 hdf9 hrsp9 hother9
  have hpc9 : s9.rip = c2Base := hrip9.trans hrip_c2
  have hrdi9 : s9.regs.get .rdi = addr tmp1Addr := (hother9 .rdi (by decide)).trans hrdi8
  have hrsi9 : s9.regs.get .rsi = addr tmp2Addr := (hother9 .rsi (by decide)).trans hrsi8
  have hrdx9 : s9.regs.get .rdx = addr a.out := (hother9 .rdx (by decide)).trans hrdx8'
  have hrsp9' : s9.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hrsp9, hrsp8]; bv_omega
  have hdf9' : s9.flags.df = false := hdf9.trans hdf8'
  have hmem9' : s9.mem = s5.mem.writeN (e.cpu.regs.get .rsp - 48#64) (e.base + 46#64) 8 := by
    rw [hmem9, hmem8_eq, hrsp8, hpc8]
    have h1 := bv64_sub_40_sub_8 (e.cpu.regs.get .rsp)
    have h2 := bv64_add_41_5 e.base
    rw [h1, h2]
  have hs9_mem_noStack : ∀ p, ¬stack e p → s9.mem.read p = m p := fun p hp => by
    rw [hmem9']
    have hnw : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw
      have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
      rw [hsub] at hw
      have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (p.toNat - ((e.cpu.regs.get .rsp).toNat - 48)) := by
        apply BitVec.eq_of_toNat_eq
        rw [val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega)]
        omega
      rw [hpeq]; exact hstackIn _ (by omega)
    have had48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← had48, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit p hnw]
    exact hs5_mem_noStack p hp
  have hs9_tmp1_val : u64At s9.mem.read tmp1Addr = GetCurrentEpoch.ref a.preset m a.state := by
    rw [← hs5_tmp1_val]; unfold u64At; apply readLE_eq_of_bytes
    intro j hj; rw [hmem9']
    have hnw : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (addr (tmp1Addr + j)) := by
      intro hw; unfold Within at hw
      have hsub48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
      rw [hsub48, addr_toNat_of_lt (by unfold Fits at htmp1_fit; omega), htmp1_toNat] at hw
      omega
    have had48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← had48, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ hnw]
  have hs9_tmp2_val : u64At s9.mem.read tmp2Addr = 1 := by
    rw [← hs5_tmp2_val]; unfold u64At; apply readLE_eq_of_bytes
    intro j hj; rw [hmem9']
    have hnw : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (addr (tmp2Addr + j)) := by
      intro hw; unfold Within at hw
      have hsub48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
      rw [hsub48, addr_toNat_of_lt (by unfold Fits at htmp2_fit; omega), htmp2_toNat] at hw
      omega
    have had48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← had48, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ hnw]
  have hload_s9 : bytesLoaded (linkedBytes disp1 disp2) e.base s9.mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base s9.mem := by
    have hstk48 : ∀ p, Within (e.cpu.regs.get .rsp - 48#64).toNat 8 p → stack e p := by
      intro p hw; unfold Within at hw
      have hsub48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
      rw [hsub48] at hw
      have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (p.toNat - ((e.cpu.regs.get .rsp).toNat - 48)) := by
        apply BitVec.eq_of_toNat_eq
        rw [val_sub_48_add_off_toNat _ hrsp0_ge hrsp0_le _ (by omega)]
        omega
      rw [hpeq]; exact hstackIn _ (by omega)
    have had48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    refine ⟨⟨hload_s5.1.1, fun k => ⟨(hload_s5.1.2 k).1, ?_⟩⟩, fun k => ?_⟩
    · rw [hmem9', ← had48, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ (fun hw => hstack_no_code _ (hstk48 _ hw) (by
        have hk : k.val < 51 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, bytes0_size]
        exact hk))]
      exact (hload_s5.1.2 k).2
    · rw [hmem9', ← had48, writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ (fun hw => hstack_no_c2 _ (hstk48 _ hw) (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
        exact hk))]
      exact hload_s5.2 k
  -- Invoke callee 2: lantern_saturating_sub
  let c2Args : Lantern.Reference.SaturatingSub.Args := ⟨tmp1Addr, tmp2Addr, a.out⟩
  have hc2Ent : Lantern.Reference.SaturatingSub.spec.entry s9.mem.read c2Args :=
    ⟨htmp1_8, htmp2_8, hentry.2.2.1, htmp1_fit, htmp2_fit, hentry.2.2.2.1⟩
  let eC2 : Contract.Env :=
    { base := c2Base
      textSize := c2Bytes.size
      fetch := c2Fetch c2Base
      loaded := Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base
      valid := True
      calleeName := e.calleeName
      cpu := s9
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hc2RetCanon : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
    rw [hrsp9', hmem9', readSize_q_writeN_self _ _ _ hrsp0_sub48_fit]
    have hk46 : (46 : Nat) < 51 := by decide
    have h46 : e.base + 46#64 = e.base + BitVec.ofNat 64 46 := rfl
    rw [h46]
    simpa [linkedBytes_size] using (hload0.2 ⟨46, hk46⟩).1
  have hc2Adm : Lantern.X86_64.lantern_saturating_sub.machine.admissible eC2 s9.mem.read c2Args := by
    refine ⟨⟨rfl, rfl, hC2Fit, hC2Canon10, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hload_s9.2
        live := hlive9
        pc := by simpa [eC2] using hpc9
        memory := fun _ => rfl
        argCount := by simp [SaturatingSub.argsList]
        argFit := by
          intro x hx
          simp only [SaturatingSub.argsList, c2Args, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · unfold Fits at htmp1_fit; omega
          · unfold Fits at htmp2_fit; omega
          · have := hentry.2.2.2.1; unfold Fits at this; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC2, c2Args, SaturatingSub.argsList, sysvArgRegs] using hrdi9
          | 1 => simpa [eC2, c2Args, SaturatingSub.argsList, sysvArgRegs] using hrsi9
          | 2 => simpa [eC2, c2Args, SaturatingSub.argsList, sysvArgRegs] using hrdx9
          | _ + 3 => change _ < 3 at hi; omega
        direction := hdf9'
        aligned := by
          rw [hrsp9']
          have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
          rw [hsub]; have := hBaseAdm.aligned; omega
        stackFits := by
          rw [hrsp9']
          have hsub : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
          change 8 ≤ (e.cpu.regs.get .rsp - 48#64).toNat + 8 ∧ (e.cpu.regs.get .rsp - 48#64).toNat + 8 ≤ 2 ^ 64
          rw [hsub]; omega
        returnCanonical := hc2RetCanon
        stackApart := fun p hst => by
          have hst' : (p - (e.cpu.regs.get .rsp - 48#64 + 8 - 8#64)).toNat < 8 := by
            change (p - (eC2.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC2.bound)).toNat < eC2.bound at hst
            have hr : eC2.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp9'
            have hb : eC2.bound = 8 := rfl
            rw [hr, hb] at hst; exact hst
          have hstk := hc1Stack_sub p hst'
          rw [bv64_sub_48_add_8_sub_8] at hst'
          have hpeq : p = e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (p - (e.cpu.regs.get .rsp - 48#64)).toNat := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv64_add_sub_cancel' _ _).symm
          have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 40 := by
            have h1 := val_sub_48_add_off_toNat (e.cpu.regs.get .rsp) hrsp0_ge hrsp0_le (p - (e.cpu.regs.get .rsp - 48#64)).toNat (by omega)
            rw [← hpeq] at h1; omega
          refine ⟨?_, ?_, ?_⟩
          · intro hc
            change (p - eC2.base).toNat < eC2.textSize at hc
            have hb : eC2.base = c2Base := rfl
            have ht : eC2.textSize = c2Bytes.size := rfl
            rw [hb, ht] at hc
            exact hstack_no_c2 p hstk hc
          · rintro (hr | hr)
            · change Within tmp1Addr 8 p at hr; unfold Within at hr; rw [htmp1_toNat] at hr; omega
            · change Within tmp2Addr 8 p at hr; unfold Within at hr; rw [htmp2_toNat] at hr; omega
          · intro hw; exact (hBaseAdm.stackApart p hstk).2.2 hw
        dataApart := fun p hp hc => by
          change (p - eC2.base).toNat < eC2.textSize at hc
          have hb : eC2.base = c2Base := rfl
          have ht : eC2.textSize = c2Bytes.size := rfl
          rw [hb, ht] at hc
          exact (hC2Auth p hc).2.2 (hBaseAdm.writePerm p hp).2
        codePerm := fun p hc => by
          change (p - eC2.base).toNat < eC2.textSize at hc
          have hb : eC2.base = c2Base := rfl
          have ht : eC2.textSize = c2Bytes.size := rfl
          rw [hb, ht] at hc
          exact ⟨(hC2Auth p hc).1, (hC2Auth p hc).2.1⟩
        stackPerm := fun p hst => by
          have hst' : (p - (e.cpu.regs.get .rsp - 48#64 + 8 - 8#64)).toNat < 8 := by
            change (p - (eC2.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC2.bound)).toNat < eC2.bound at hst
            have hr : eC2.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp9'
            have hb : eC2.bound = 8 := rfl
            rw [hr, hb] at hst; exact hst
          exact hBaseAdm.stackPerm p (hc1Stack_sub p hst')
        readPerm := fun p hr => by
          rcases hr with hr | hr
          · exact (hBaseAdm.stackPerm p (htmp1_sub p hr)).1
          · exact (hBaseAdm.stackPerm p (htmp2_sub p hr)).1
        writePerm := fun p hw => hBaseAdm.writePerm p hw }
  obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
    Lantern.X86_64.lantern_saturating_sub.equal eC2 s9.mem.read c2Args hc2Ent hc2Adm
  obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
  have hdisjOut2 : ∀ k < 16, ¬Within a.out 8 (c2Base + BitVec.ofNat 64 k) := fun k hk hw =>
    (hC2Auth _ (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), c2Bytes_size]
      exact hk)).2.2 (hBaseAdm.writePerm _ hw).2
  have hdisjStack2 : ∀ j < 8, ¬Within a.out 8 (s9.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hrsp9'] at hw
    have hstk : stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := hstackIn j (by omega)
    exact (hBaseAdm.stackApart _ hstk).2.2 hw
  obtain ⟨hfc2_live, hlenC2, hreadsC2, hwritesC2, hnocallC2, hrspC2⟩ :=
    ssub_trace_info hload_s9.2 hentry.2.2.2.1 hdisjOut2 hdisjStack2 hC2Canon10 hc2RetCanon
      hlive9 hpc9 hrdx9 hrunC2 hclC2
  have hfc2_rip : fc2.rip = e.base + 46#64 := by
    have h1 := hRetC2.1
    have hret9 : s9.mem.readSize .q (s9.regs.get .rsp) = e.base + 46#64 := by
      rw [hrsp9', hmem9']; exact readSize_q_writeN_self _ _ _ hrsp0_sub48_fit
    change fc2.rip = eC2.cpu.mem.readSize .q (eC2.cpu.regs.get .rsp) at h1
    rw [h1, hret9]
  have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have h1 := hRetC2.2.1
    change fc2.regs.get .rsp = s9.regs.get .rsp + 8 at h1
    rw [h1, hrsp9']; exact bv64_sub_48_add_8 (e.cpu.regs.get .rsp)
  have hfc2_rax : (fc2.regs.get .rax).toNat = Status.OK := by
    simpa [project] using hGC2.result.1
  have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg_ne_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_ne_rdx : g ≠ .rdx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_ne_rsi : g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_ne_rdi : g ≠ .rdi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := hRetC2.2.2.1 g hg
    change fc2.regs.get g = s9.regs.get g at h1
    rw [h1, hother9 g hg_ne_rsp, hother8 g hg_ne_rdx, hother7 g hg_ne_rsi, hother6 g hg_ne_rdi,
      hregs5, hfc1_saved g hg]
  have hfc2_df : fc2.flags.df = false := hRetC2.2.2.2
  have hfc2_mem_outside : ∀ p, ¬Within a.out 8 p → ¬stack eC2 p → fc2.mem.read p = s9.mem.read p :=
    fun p hnw hnst => hGC2.unchanged p hnw (fun h => h) hnst
  have hfc2_mem_noStack : ∀ p, ¬stack e p → ¬spec.writable m a p → fc2.mem.read p = m p := by
    intro p hnst hnw
    have hns2 : ¬stack eC2 p := fun hs => by
      change (p - (eC2.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC2.bound)).toNat < eC2.bound at hs
      have hr : eC2.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp9'
      have hb : eC2.bound = 8 := rfl
      rw [hr, hb] at hs
      exact hnst (hc1Stack_sub p hs)
    rw [hfc2_mem_outside p hnw hns2, hs9_mem_noStack p hnst]
  have hload_fc2 : bytesLoaded (linkedBytes disp1 disp2) e.base fc2.mem := by
    refine ⟨hload_s9.1.1, fun k => ⟨(hload_s9.1.2 k).1, ?_⟩⟩
    have hkc : code e (e.base + BitVec.ofNat 64 k.val) := by
      have hk : k.val < 51 := by rw [← linkedBytes_size disp1 disp2]; exact k.isLt
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, bytes0_size]
      exact hk
    have hns2 : ¬stack eC2 (e.base + BitVec.ofNat 64 k.val) := fun hs => by
      change (e.base + BitVec.ofNat 64 k.val - (eC2.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC2.bound)).toNat < eC2.bound at hs
      have hr : eC2.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp9'
      have hb : eC2.bound = 8 := rfl
      rw [hr, hb] at hs
      exact hstack_no_code _ (hc1Stack_sub _ hs) hkc
    rw [hfc2_mem_outside _ (fun hw => hBaseAdm.dataApart _ hw hkc) hns2]
    exact (hload_s9.1.2 k).2
  -- Step 9: add $40, %rsp at +46
  have hf9 : e.fetch fc2 = some i46 :=
    hCallerFetch fc2 46 i46 hload_fc2 hfc2_rip rfl (by decide)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : Cpu, s10 = X86.step i46 fc2 := ⟨_, rfl⟩
  obtain ⟨hlive10, hmem10, hrip10, hdf10, hrsp10, hother10⟩ := step_add_rsp fc2 hfc2_live
  rw [← hs10_eq] at hlive10 hmem10 hrip10 hdf10 hrsp10 hother10
  have hpc10 : s10.rip = e.base + BitVec.ofNat 64 50 := by
    rw [hrip10, hfc2_rip, BitVec.add_assoc]; rfl
  have hrsp10' : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hrsp10, hfc2_rsp]; exact bv64_sub_40_add_40 (e.cpu.regs.get .rsp)
  have hret_mem_eq : s10.mem.readSize .q (s10.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem10, hrsp10']
    apply readSize_q_eq_of_bytes
    intro j hj
    have hp_stk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      have ha := bv64_add_eq_sub48_add (e.cpu.regs.get .rsp) j
      rw [ha]; exact hstackIn (48 + j) (by omega)
    have hp_ge : (e.cpu.regs.get .rsp).toNat ≤ (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat + j < 2 ^ 64)]
      omega
    have hp_nw : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun hw =>
      (hBaseAdm.stackApart _ hp_stk).2.2 hw
    have hp_nst2 : ¬stack eC2 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hs
      change (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (s9.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hs
      rw [hrsp9', bv64_sub_48_add_8_sub_8] at hs
      rw [bv64_add_sub_sub48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)] at hs
      omega
    have hp_nst1 : ¬stack eC1 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hs
      change (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hs
      have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp4'
      have hb : eC1.bound = 8 := rfl
      rw [hr, hb, bv64_sub_48_add_8_sub_8] at hs
      rw [bv64_add_sub_sub48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)] at hs
      omega
    have hp_nw48 : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have hsub48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
      rw [hsub48] at hw; omega
    have hp_nw40 : ¬Within (e.cpu.regs.get .rsp - 40#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw
      have hsub40 : (e.cpu.regs.get .rsp - 40#64).toNat = (e.cpu.regs.get .rsp).toNat - 40 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]; rfl
      rw [hsub40] at hw; omega
    have hp_nw2 : ¬Within tmp2Addr 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw; rw [htmp2_toNat] at hw; omega
    have hp_nw1 : ¬Within tmp1Addr 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Within at hw; rw [htmp1_toNat] at hw; omega
    have had48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    have had40 : addr (e.cpu.regs.get .rsp - 40#64).toNat = e.cpu.regs.get .rsp - 40#64 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [hfc2_mem_outside _ hp_nw hp_nst2, hmem9', ← had48,
      writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ hp_nw48,
      hmem5', writeN_read_outside_within _ _ _ tmp2Addr htmp2_fit _ hp_nw2,
      hfc1_mem_outside _ hp_nw1 hp_nst1, hmem4', ← had48,
      writeN_read_outside_within _ _ _ _ hrsp0_sub48_fit _ hp_nw48,
      hmem2', ← had40, writeN_read_outside_within _ _ _ _ hrsp0_sub40_fit _ hp_nw40]
  have hcanon_ret10 : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
    rw [hret_mem_eq]; exact hBaseAdm.returnCanonical
  -- Step 10: ret at +50
  have hf10 : e.fetch s10 = some i50 :=
    hCallerFetch s10 50 i50 (hmem10 ▸ hload_fc2) hpc10 rfl (by decide)
  obtain ⟨fFinal, hfFinal_eq⟩ : ∃ fFinal : Cpu, fFinal = X86.step i50 s10 := ⟨_, rfl⟩
  obtain ⟨_, hmemF, hripF, hdfF, hrspF, hotherF⟩ := step_ret s10 hlive10 hcanon_ret10
  rw [← hfFinal_eq] at hmemF hripF hdfF hrspF hotherF
  -- Lift callee runs to e.fetch
  have hAgree1 : ∀ s i, c1Fetch disp3 c1Base c3Base a.preset s = some i → e.fetch s = some i := by
    intro s i hf
    rw [hfetch]
    exact fetchAt_callee1_lift disp1 disp2 disp3 e.base c1Base c2Base c3Base a.preset
      (fun q hq => hDisj01 q (by simpa [code, htext] using hq))
      (fun q hq => hDisj03 q (by simpa [code, htext] using hq)) s i hf
  have hAgree2 : ∀ s i, c2Fetch c2Base s = some i → e.fetch s = some i := by
    intro s i hf
    rw [hfetch]
    exact fetchAt_callee2_lift disp1 disp2 disp3 e.base c1Base c2Base c3Base a.preset
      (fun q hq => hDisj02 q (by simpa [code, htext] using hq))
      hDisj12 hDisj23 s i hf
  have hrunC1_lifted : Run e.fetch s4 trC1 fc1 := run_mono hAgree1 hrunC1
  have hrunC2_lifted : Run e.fetch s9 trC2 fc2 := run_mono hAgree2 hrunC2
  let trMid : List (Val × Instr) :=
    [(fc1.rip, i18), (s5.rip, i27), (s6.rip, i32), (s7.rip, i37), (s8.rip, i41 disp2)]
  let trPost : List (Val × Instr) := [(fc2.rip, i46), (s10.rip, i50)]
  let trace : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i13 disp1)] ++
    trC1 ++
    [(fc1.rip, i18), (s5.rip, i27), (s6.rip, i32), (s7.rip, i37), (s8.rip, i41 disp2)] ++
    trC2 ++
    trPost
  have hrun10 : Run e.fetch s10 [(s10.rip, i50)] fFinal := by
    refine .step hlive10 hf10 ?_
    rw [← hfFinal_eq]; exact .nil fFinal
  have hrunPost : Run e.fetch fc2 trPost fFinal := by
    refine .step hfc2_live hf9 ?_
    rw [← hs10_eq]; exact hrun10
  have hrunC2Post : Run e.fetch s9 (trC2 ++ trPost) fFinal :=
    run_append hrunC2_lifted hrunPost
  have hrunMid : Run e.fetch fc1 (trMid ++ (trC2 ++ trPost)) fFinal := by
    refine .step hfc1_live hf4 ?_; rw [← hs5_eq]
    refine .step hlive5 hf5 ?_; rw [← hs6_eq]
    refine .step hlive6 hf6 ?_; rw [← hs7_eq]
    refine .step hlive7 hf7 ?_; rw [← hs8_eq]
    refine .step hlive8 hf8 ?_; rw [← hs9_eq]
    exact hrunC2Post
  have hrunC1Mid : Run e.fetch s4 (trC1 ++ trMid ++ trC2 ++ trPost) fFinal := by
    simpa [List.append_assoc] using run_append hrunC1_lifted hrunMid
  have hrun : Run e.fetch e.cpu trace fFinal := by
    refine .step hBaseAdm.live hf0 ?_; rw [← hs1_eq]
    refine .step hlive1 hf1 ?_; rw [← hs2_eq]
    refine .step hlive2 hf2 ?_; rw [← hs3_eq]
    refine .step hlive3 hf3 ?_; rw [← hs4_eq]
    exact hrunC1Mid
  have hclPost : closes 0 trPost = true := by simp [trPost, closes, isReturn, isCall]
  have hclCall2 : closes 0 ((s8.rip, i41 disp2) :: (trC2 ++ trPost)) = true :=
    closes_call_append rfl rfl hclC2 hclPost
  have hclMid : closes 0 (trMid ++ trC2 ++ trPost) = true := by
    simp only [trMid, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact hclCall2
  have hclCall1 : closes 0 ((s3.rip, i13 disp1) :: (trC1 ++ (trMid ++ trC2 ++ trPost))) = true :=
    closes_call_append rfl rfl hclC1 hclMid
  have hcl : closes 0 trace = true := by
    simp only [trace, trMid, List.cons_append, List.nil_append, List.append_assoc] at hclCall1 ⊢
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl),
      closes_prefix_noncall_nonret (by rfl) (by rfl)]
    exact hclCall1
  -- Length
  have hs9_lt_eq : (s9.mem.readSize .q (s9.regs.get .rdi) < s9.mem.readSize .q (s9.regs.get .rsi)) ↔
      GetCurrentEpoch.ref a.preset m a.state < 1 := by
    have h1 : (s9.mem.readSize .q (s9.regs.get .rdi)).toNat = GetCurrentEpoch.ref a.preset m a.state := by
      rw [hrdi9, ← hs9_tmp1_val]
      exact readSize_q_u64At s9.mem s9.mem.read tmp1Addr (fun _ => rfl) htmp1_fit
    have h2 : (s9.mem.readSize .q (s9.regs.get .rsi)).toNat = 1 := by
      rw [hrsi9, ← hs9_tmp2_val]
      exact readSize_q_u64At s9.mem s9.mem.read tmp2Addr (fun _ => rfl) htmp2_fit
    rw [BitVec.lt_def, h1, h2]
  have hlen_eq : trace.length = 18 + (if GetCurrentEpoch.ref a.preset m a.state < 1 then 7 else 6) := by
    simp only [trace, trPost, List.length_append, List.length_cons, List.length_nil]
    rw [hlenC1, hlenC2]
    by_cases hlt : GetCurrentEpoch.ref a.preset m a.state < 1
    · simp [hs9_lt_eq.mpr hlt, hlt]
    · simp [mt hs9_lt_eq.mp hlt, hlt]
  have hlen_le : trace.length ≤ stepBound m a := by
    rw [hlen_eq]; unfold stepBound; split <;> omega
  -- Output value
  have hOut : HoldsU64 fFinal.mem.read a.out (ref a.preset m a.state) := by
    have h1 := hGC2.result.2
    have hsub_eq : (SaturatingSub.saturatingSub (UInt64.ofNat (u64At s9.mem.read tmp1Addr))
        (UInt64.ofNat (u64At s9.mem.read tmp2Addr))).toNat = ref a.preset m a.state := by
      rw [hs9_tmp1_val, hs9_tmp2_val, ref_eq_saturatingSub]
    refine ⟨ref_lt a.preset m a.state, ?_⟩
    rw [hmemF, hmem10]
    exact h1.trans hsub_eq
  -- Unchanged memory
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fFinal.mem.read p = m p := by
    intro p hnw hnst
    rw [hmemF, hmem10]
    exact hfc2_mem_noStack p hnst hnw
  -- Return rax and ABI Returned
  have hRax : (fFinal.regs.get .rax).toNat = Status.OK := by
    rw [hotherF .rax (by decide), hother10 .rax (by decide)]
    exact hfc2_rax
  have hRet : Returned e fFinal := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripF, hret_mem_eq]
    · rw [hrspF, hrsp10']; rfl
    · intro g hg
      have hg_ne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hotherF g hg_ne_rsp, hother10 g hg_ne_rsp, hfc2_saved g hg]
    · rw [hdfF, hdf10.trans hfc2_df]
  -- Trace observations (`reads`, `writes`, `calls`, `stackUse`)
  let obsPre : List (Cpu × Instr) := [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13 disp1)]
  let obsC1 : List (Cpu × Instr) := observe s4 (trC1.map Prod.snd)
  let obsMid : List (Cpu × Instr) := [(fc1, i18), (s5, i27), (s6, i32), (s7, i37), (s8, i41 disp2)]
  let obsC2 : List (Cpu × Instr) := observe s9 (trC2.map Prod.snd)
  let obsPost : List (Cpu × Instr) := [(fc2, i46), (s10, i50)]
  have hobs_eq : observe e.cpu (trace.map Prod.snd) =
      obsPre ++ obsC1 ++ obsMid ++ obsC2 ++ obsPost := by
    have hs4_fold : (trC1.map Prod.snd).foldl (fun st i => X86.step i st) s4 = fc1 :=
      run_foldl_eq hrunC1
    have hs9_fold : (trC2.map Prod.snd).foldl (fun st i => X86.step i st) s9 = fc2 :=
      run_foldl_eq hrunC2
    have h1 : X86.step i0 e.cpu = s1 := hs1_eq.symm
    have h2 : X86.step i4 s1 = s2 := hs2_eq.symm
    have h3 : X86.step i8 s2 = s3 := hs3_eq.symm
    have h4 : X86.step (i13 disp1) s3 = s4 := hs4_eq.symm
    have h5 : X86.step i18 fc1 = s5 := hs5_eq.symm
    have h6 : X86.step i27 s5 = s6 := hs6_eq.symm
    have h7 : X86.step i32 s6 = s7 := hs7_eq.symm
    have h8 : X86.step i37 s7 = s8 := hs8_eq.symm
    have h9 : X86.step (i41 disp2) s8 = s9 := hs9_eq.symm
    have h10 : X86.step i46 fc2 = s10 := hs10_eq.symm
    simp only [trace, trPost, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append, observe_append, observe_append, observe_append]
    simp only [observe, List.foldl_append, List.foldl, h1, h2, h3, h4, hs4_fold, h5, h6, h7, h8, h9, hs9_fold, h10]
    rfl
  have hpre_acc : accessList obsPre =
      [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s3.regs.get .rsp - 8#64, 8⟩] := by
    simp [obsPre, accessList, accessOf, i0, i4, i8, i13, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hmid_acc : accessList obsMid =
      [⟨true, fc1.regs.get .rsp + 16#64, 8⟩, ⟨false, s7.regs.get .rsp, 8⟩,
       ⟨true, s8.regs.get .rsp - 8#64, 8⟩] := by
    simp [obsMid, accessList, accessOf, i18, i27, i32, i37, i41, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hpre_dataR : dataBytes e false obsPre = [] := by
    unfold dataBytes; rw [hpre_acc]; rfl
  have hpre_dataW : dataBytes e true obsPre = [] := by
    have hflt : (accessList obsPre).filter (·.write == true) =
        [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s3.regs.get .rsp - 8#64, 8⟩] := by rw [hpre_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [hrsp1]; have ha := bv64_sub40_add_j (e.cpu.regs.get .rsp) j
      rw [ha]; exact hstackIn (8 + j) (by change j < 8 at hj; omega)
    · rw [hrsp3]; have ha := bv64_sub40_sub8_add_j (e.cpu.regs.get .rsp) j
      rw [ha]; exact hstackIn j (by change j < 8 at hj; omega)
  have hmid_dataR : dataBytes e false obsMid = [] := by
    have hflt : (accessList obsMid).filter (·.write == false) = [⟨false, s7.regs.get .rsp, 8⟩] := by
      rw [hmid_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_singleton] at hd; subst hd
    rw [hrsp7]; have ha := bv64_sub40_add_j (e.cpu.regs.get .rsp) j
    rw [ha]; exact hstackIn (8 + j) (by change j < 8 at hj; omega)
  have hmid_dataW : dataBytes e true obsMid = [] := by
    have hflt : (accessList obsMid).filter (·.write == true) =
        [⟨true, fc1.regs.get .rsp + 16#64, 8⟩, ⟨true, s8.regs.get .rsp - 8#64, 8⟩] := by
      rw [hmid_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [hfc1_rsp]; have ha := bv64_sub24_add_j (e.cpu.regs.get .rsp) j
      rw [ha]; exact hstackIn (24 + j) (by change j < 8 at hj; omega)
    · rw [hrsp8]; have ha := bv64_sub40_sub8_add_j (e.cpu.regs.get .rsp) j
      rw [ha]; exact hstackIn j (by change j < 8 at hj; omega)
  have hretFilt := ret_accesses_filtered e s10 i50 rfl
    (by rw [hb56]; omega) (by rw [hb56]; omega) hrsp10'
  have hobsPost_acc : accessList obsPost = accessOf i50 s10 := by
    simp [obsPost, accessList, accessOf, i46, dataAccesses, operandAccess]
  have hpost_dataR : dataBytes e false obsPost = [] := by
    simpa [dataBytes, hobsPost_acc] using hretFilt.1
  have hpost_dataW : dataBytes e true obsPost = [] := by
    simpa [dataBytes, hobsPost_acc] using hretFilt.2
  have hc1_dataR : dataBytes e false obsC1 =
      ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hreadsC1]
    have hrsp_nil : (([⟨false, s4.regs.get .rsp, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] :=
      filter_stack_addresses_nil e _ fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd
        rw [hrsp4']; exact hstackIn j (by change j < 8 at hj; omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    have hnil' : (DataAccess.addresses ⟨false, s4.regs.get .rsp, 8⟩).filter
        (fun p => !decide (stack e p) && !decide (code e p)) = [] := by
      simpa using hrsp_nil
    rw [hnil', List.append_nil, hrdi4, hrdi0]
    rfl
  have hc1_dataW : dataBytes e true obsC1 = [] := by
    unfold dataBytes; rw [hwritesC1]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_singleton] at hd; subst hd
    rw [hrsi4]; exact htmp1_in j hj
  have hc2_dataR : dataBytes e false obsC2 = [] := by
    unfold dataBytes; rw [hreadsC2]
    apply filter_stack_addresses_nil
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · rw [hrdi9]; exact htmp1_in j hj
    · rw [hrsi9]; exact htmp2_in j hj
    · rw [hrsp9']; exact hstackIn j (by change j < 8 at hj; omega)
  have hc2_dataW : dataBytes e true obsC2 =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    unfold dataBytes; rw [hwritesC2]
    simp [DataAccess.addresses, hrdx9, hrsi0]
  have hReads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hpre_dataR, hc1_dataR, hmid_dataR, hc2_dataR, hpost_dataR]
    simp
  have hWrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
      hpre_dataW, hc1_dataW, hmid_dataW, hc2_dataW, hpost_dataW]
    simp
  have hCalls : calls e (observe e.cpu (trace.map Prod.snd)) =
      ["lantern_get_current_epoch", "lantern_saturating_sub"] := by
    rw [hobs_eq, calls_append, calls_append, calls_append, calls_append]
    have hc1_nil : calls e obsC1 = [] := calls_eq_nil_of_no_call e _ hnocallC1
    have hc2_nil : calls e obsC2 = [] := calls_eq_nil_of_no_call e _ hnocallC2
    have hpost_nil : calls e obsPost = [] := by simp [obsPost, calls, callName]
    have hpre_c : calls e obsPre = ["lantern_get_current_epoch"] := by
      simp only [obsPre, calls, List.filterMap_cons, List.filterMap_nil, callName]
      change [e.calleeName (s3.rip + BitVec.ofNat 64 5 + disp1)] = _
      rw [hrip_c1, hC1Name]
    have hmid_c : calls e obsMid = ["lantern_saturating_sub"] := by
      simp only [obsMid, calls, List.filterMap_cons, List.filterMap_nil, callName]
      change [e.calleeName (s8.rip + BitVec.ofNat 64 5 + disp2)] = _
      rw [hrip_c2, hC2Name]
    rw [hpre_c, hc1_nil, hmid_c, hc2_nil, hpost_nil]
    rfl
  have hStack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 56 := by
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_eq] at hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · simp only [obsPre, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · dsimp only; rw [val_rsp_diff_8]; omega
      · dsimp only; rw [hrsp1, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp2, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp3, val_rsp_diff_48]; omega
    · rw [hrspC1 x hx, hrsp4', val_rsp_diff_56]; exact Nat.le_refl _
    · simp only [obsMid, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [hfc1_rsp, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp5, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp6, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp7, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp8, val_rsp_diff_48]; omega
    · rw [hrspC2 x hx, hrsp9', val_rsp_diff_56]; exact Nat.le_refl _
    · simp only [obsPost, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · dsimp only; rw [hfc2_rsp, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp10', val_rsp_diff_8]; omega
  exact ⟨fFinal, trace, hrun, hcl, hlen_le, hOut, hUnch, hRax, hRet, hReads, hWrites, hCalls, hStack, hlen_eq⟩

/-! ### Exported Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry ⟨⟨_, hBaseAdm, hbound⟩, hCalleePreset⟩
  obtain ⟨f, trace, hrun, hcl, hlen, hOut, hUnch, hRax, hRet, hReads, hWrites, hCalls, hStack, _⟩ :=
    eval_fn e m a hBaseAdm hbound hCalleePreset hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  refine ⟨⟨⟨hRax, hOut⟩, ?_, ?_, fun p hnw _ hnst => hUnch p hnw hnst, fun h => absurd hRax h,
    fun _ => rfl, ?_, hStack, hlen, rfl⟩, hRet⟩
  · intro p hp
    left
    change p ∈ dataBytes e true (observe e.cpu (trace.map Prod.snd)) at hp
    rw [hWrites] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    change Within a.out 8 (e.cpu.regs.get .rsi + BitVec.ofNat 64 k)
    have hrsi : e.cpu.regs.get .rsi = addr a.out := by
      simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList])
    rw [hrsi]
    exact within_of_add hentry.2.2.2.1 hk
  · intro p hp
    left
    change p ∈ dataBytes e false (observe e.cpu (trace.map Prod.snd)) at hp
    rw [hReads] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) (e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)
    have hrdi : e.cpu.regs.get .rdi = addr a.state := by
      simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList])
    have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hfitS := hentry.2.1; unfold Fits at hfitS
    rw [hrdi, show (48#64 : Val) = BitVec.ofNat 64 48 from rfl,
      addr_add_nat a.state 48 (by omega), addr_add_nat (a.state + 48) k (by omega)]
    unfold Within; rw [addr_toNat_of_lt (by omega)]; omega
  · intro c hc
    change c ∈ calls e (observe e.cpu (trace.map Prod.snd)) at hc
    rw [hCalls] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [spec]

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 ent1 ent2 adm1 adm2 hpub hnonsec hexec1 hexec2
  change Lantern.Proofs.X86_64.Contract.Env at e1 e2
  rcases adm1 with ⟨⟨_, hadm1, hbound1⟩, hCP1⟩
  rcases adm2 with ⟨⟨_, hadm2, hbound2⟩, hCP2⟩
  obtain ⟨f1', trace1, hrun1, hcl1, _, _, _, _, _, hreads1, hwrites1, hcalls1, _, hlen1⟩ :=
    eval_fn e1 m1 a hadm1 hbound1 hCP1 ent1
  obtain ⟨f2', trace2, hrun2, hcl2, _, _, _, _, _, hreads2, hwrites2, hcalls2, _, hlen2⟩ :=
    eval_fn e2 m2 a hadm2 hbound2 hCP2 ent2
  rcases hexec1 with ⟨tr1, htr1, htrc1, rfl⟩
  rcases hexec2 with ⟨tr2, htr2, htrc2, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htr1 htrc1 hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique htr2 htrc2 hrun2 hcl2
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _, hargs⟩
  have hsame_rdi : e1.cpu.regs.get .rdi = e2.cpu.regs.get .rdi :=
    hargs .rdi (by simp [sysvArgRegs])
  have hsame_rsi : e1.cpu.regs.get .rsi = e2.cpu.regs.get .rsi :=
    hargs .rsi (by simp [sysvArgRegs])
  have hread_slot : u64At m1 (a.state + GetCurrentEpoch.beaconStateSlotOffset) =
      u64At m2 (a.state + GetCurrentEpoch.beaconStateSlotOffset) := by
    unfold u64At
    apply readLE_eq_of_bytes
    intro j hj
    apply hnonsec _ _ (by simp [spec])
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset)
      (addr (a.state + GetCurrentEpoch.beaconStateSlotOffset + j))
    have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hfitS := ent1.2.1; unfold Fits at hfitS
    have hoff : GetCurrentEpoch.beaconStateSlotOffset = 48 := rfl
    rw [hoff]
    unfold Within
    rw [addr_toNat_of_lt (by omega : a.state + 48 + j < 2 ^ 64)]
    omega
  have href_eq : GetCurrentEpoch.ref a.preset m1 a.state = GetCurrentEpoch.ref a.preset m2 a.state := by
    unfold GetCurrentEpoch.ref GetCurrentEpoch.stateAt
    rw [hread_slot]
  have hfilt_eq : ∀ xs : List Lantern.Reference.Address,
      xs.filter (fun p => !decide (stack e1 p) && !decide (code e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (code e2 p)) := by
    intro xs
    congr 1; funext p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e1 p) = decide (code e2 p) := by
      rw [decide_eq_decide]; simp [code, hbase, hts]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2, hsame_rdi]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hsame_rsi]; exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2]
  · simp only [project, hlen1, hlen2, href_eq]

/-! ### Non-vacuity Witness -/

section Witness

private def wBase : Val := 0x10000#64
private def wC1Base : Val := 0x10100#64
private def wC2Base : Val := 0x10200#64
private def wC3Base : Val := 0x10300#64
private def wDisp1 : Val := wC1Base - (wBase + 18#64)
private def wDisp2 : Val := wC2Base - (wBase + 46#64)
private def wDisp3 : Val := wC3Base - (wC1Base + 9#64)
private def wCallerBytes : ByteArray := linkedBytes wDisp1 wDisp2
private def wC1Bytes : ByteArray := c1LinkedBytes wDisp3
private def wC2Bytes : ByteArray := c2Bytes
private def wC3Bytes : ByteArray := c3Bytes .minimal
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000⟩
private def wRsp : Val := 0x400008#64

private def wMem : Mem :=
  { bytes :=
      ((List.range wCallerBytes.size).map fun i => (wBase + BitVec.ofNat 64 i, wCallerBytes[i]!.toBitVec)) ++
      ((List.range wC1Bytes.size).map fun i => (wC1Base + BitVec.ofNat 64 i, wC1Bytes[i]!.toBitVec)) ++
      ((List.range wC2Bytes.size).map fun i => (wC2Base + BitVec.ofNat 64 i, wC2Bytes[i]!.toBitVec)) ++
      ((List.range wC3Bytes.size).map fun i => (wC3Base + BitVec.ofNat 64 i, wC3Bytes[i]!.toBitVec)) }

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.state, rsi := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch wDisp1 wDisp2 wDisp3 wBase wC1Base wC2Base wC3Base .minimal
    loaded := fun mem =>
      bytesLoaded wCallerBytes wBase mem ∧
      bytesLoaded wC1Bytes wC1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded wC2Base mem
    valid := True
    calleeName := fun a =>
      if a == wC1Base then "lantern_get_current_epoch"
      else if a == wC2Base then "lantern_saturating_sub"
      else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56
        executable := fun p =>
          (p - wBase).toNat < bytes0.size ∨
          (p - wC1Base).toNat < 9 ∨
          (p - wC2Base).toNat < c2Bytes.size ∨
          (p - wC3Base).toNat < wC3Bytes.size }
    bound := 56
    entryOffset := 0 }

private theorem wLoaded :
    bytesLoaded wCallerBytes wBase wMem ∧
    bytesLoaded wC1Bytes wC1Base wMem ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes wMem ∧
    Lantern.X86_64.lantern_saturating_sub.bytesLoaded wC2Base wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩, fun j hj => ?_, fun k => ?_⟩
  · have hDec : ∀ j : Fin wCallerBytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wCallerBytes.size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wCallerBytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC1Bytes.size, canonical (wC1Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC1Bytes.size,
        wMem.read (wC1Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wC1Bytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC3Bytes.size,
        wMem.read (wC3Base + BitVec.ofNat 64 j.val) = wC3Bytes[j.val]!.toBitVec := by decide
    exact hDec ⟨j, hj⟩
  · have hDec : ∀ j : Fin wC2Bytes.size,
        wMem.read (wC2Base + BitVec.ofNat 64 j.val) = wC2Bytes[j.val].toBitVec := by decide
    exact hDec k

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, wC2Base, wC3Base,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide,
    by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase wC3Base; decide,
    by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro q hq; refine ⟨trivial, Or.inr (Or.inl hq), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
    unfold Within wArgs wC1Base wRsp at *; dsimp only at *
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hq; refine ⟨trivial, Or.inr (Or.inr (Or.inl hq)), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
    unfold Within wArgs wC2Base wRsp at *; dsimp only at *; rw [c2Bytes_size] at hq
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hq; refine ⟨trivial, Or.inr (Or.inr (Or.inr hq)), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56)
    unfold Within wArgs wC3Base wRsp at *; dsimp only at *; rw [c3Bytes_size] at hq
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    unfold wC1Base at *; bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    rw [c2Bytes_size]; unfold wC2Base at *; bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    rw [c3Bytes_size]; unfold wC3Base at *; bv_omega
  · intro q h1; rw [c2Bytes_size]; unfold wC1Base wC2Base at *; bv_omega
  · intro q h1; rw [c3Bytes_size]; unfold wC1Base wC3Base at *; bv_omega
  · intro q h2; rw [c2Bytes_size] at h2; rw [c3Bytes_size]; unfold wC2Base wC3Base at *; bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset⟩⟩
  · show entry wM wArgs
    unfold entry Fits Apart GetCurrentEpoch.beaconStateMinBytes wArgs
    decide
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr (by change (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hs; exact hs)⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · change ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes wArgs.preset) p
        unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; bv_omega
      · change ¬Within wArgs.out 8 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_previous_epoch

namespace Lantern.X86_64.lantern_get_previous_epoch

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetPreviousEpoch.Args :=
  Lantern.Proofs.X86_64.lantern_get_previous_epoch.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetPreviousEpoch.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_previous_epoch.stepBound

abbrev equal :
    Lantern.Reference.GetPreviousEpoch.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_previous_epoch.equal

abbrev publicTrace :
    Lantern.Reference.GetPreviousEpoch.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_previous_epoch.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetPreviousEpoch.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_previous_epoch.nonVacuity

end Lantern.X86_64.lantern_get_previous_epoch
