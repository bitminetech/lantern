import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.SaturatingSub
import LanternReference.GetPreviousEpoch
import LanternReference.GetFinalityDelay
import LanternModels.X86_64.lantern_compute_epoch_at_slotImage
import LanternModels.X86_64.lantern_get_current_epochImage
import LanternModels.X86_64.lantern_saturating_subImage
import LanternModels.X86_64.lantern_get_previous_epochImage
import LanternModels.X86_64.lantern_get_finality_delayImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_get_previous_epoch.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_finality_delay` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.X86_64.lantern_get_previous_epoch.equal` across the `call` at `+0x12`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_finality_delay

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_finality_delay
open Lantern.Reference
open Lantern.Reference.GetFinalityDelay
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

def stepBound : Memory → Args → Nat := fun _ _ => 38

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def finDisp : Preset → Val
  | .mainnet => 0x2901c0#64
  | .minimal => 0x1bc0#64

private theorem finDisp_toNat (p : Preset) :
    (finDisp p).toNat = finalizedCheckpointEpochOffset p := by
  cases p <;> decide

private abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i4 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi false), 4⟩
private abbrev i8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi false), 5⟩
private abbrev i13 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev i18 (disp0 : Val) : Instr := ⟨.call (.rel disp0), 5⟩
private abbrev i23 : Instr := ⟨.mov .q (.reg .rdi false) (.mem { base := some .rsp }), 4⟩
private abbrev i27 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i32 (p : Preset) : Instr :=
  ⟨.bin .sub .q (.reg .rax false) (.mem { base := some .rdi, disp := finDisp p }), 7⟩
private abbrev i39 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i44 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private abbrev i47 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i49 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i53 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (disp0 : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 13 => some i13
  | 18 => some (i18 disp0)
  | 23 => some i23
  | 27 => some i27
  | 32 => some (i32 p)
  | 39 => some i39
  | 44 => some i44
  | 47 => some i47
  | 49 => some i49
  | 53 => some i53
  | _  => none

def linkedBytes (p : Preset) (disp0 : Val) : ByteArray :=
  let bs := presetBytes p
  ByteArray.mk #[
    bs[0]!, bs[1]!, bs[2]!, bs[3]!,
    bs[4]!, bs[5]!, bs[6]!, bs[7]!,
    bs[8]!, bs[9]!, bs[10]!, bs[11]!, bs[12]!,
    bs[13]!, bs[14]!, bs[15]!, bs[16]!, bs[17]!,
    0xe8, UInt8.ofNat disp0.toNat, UInt8.ofNat (disp0.toNat >>> 8),
      UInt8.ofNat (disp0.toNat >>> 16), UInt8.ofNat (disp0.toNat >>> 24),
    bs[23]!, bs[24]!, bs[25]!, bs[26]!,
    bs[27]!, bs[28]!, bs[29]!, bs[30]!, bs[31]!,
    bs[32]!, bs[33]!, bs[34]!, bs[35]!, bs[36]!, bs[37]!, bs[38]!,
    bs[39]!, bs[40]!, bs[41]!, bs[42]!, bs[43]!,
    bs[44]!, bs[45]!, bs[46]!,
    bs[47]!, bs[48]!,
    bs[49]!, bs[50]!, bs[51]!, bs[52]!,
    bs[53]!
  ]

private theorem linkedBytes_size (p : Preset) (disp0 : Val) : (linkedBytes p disp0).size = 54 := by
  cases p <;> rfl

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 54 := by
  cases p <;> rfl

abbrev c0Bytes := Lantern.Models.X86_64.lantern_get_previous_epoch.bytes0
abbrev c0LinkedBytes := Lantern.Proofs.X86_64.lantern_get_previous_epoch.linkedBytes
abbrev c0InstrAt := Lantern.Proofs.X86_64.lantern_get_previous_epoch.instrAt
abbrev c0Fetch := Lantern.Proofs.X86_64.lantern_get_previous_epoch.combinedFetch

abbrev c1Bytes := Lantern.Models.X86_64.lantern_get_current_epoch.bytes0
abbrev c1LinkedBytes := Lantern.Proofs.X86_64.lantern_get_current_epoch.linkedBytes
abbrev c1InstrAt := Lantern.Proofs.X86_64.lantern_get_current_epoch.instrAt
abbrev c1Fetch := Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch

abbrev c2Bytes := Lantern.Models.X86_64.lantern_saturating_sub.bytes0
abbrev c2Fetch := Lantern.X86_64.lantern_saturating_sub.fetchMem

abbrev c3Bytes (p : Preset) := Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p

def combinedFetch (p : Preset) (disp0 disp1 disp2 disp3 base c0Base c1Base c2Base c3Base : Val)
    (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp0) (instrAt p disp0) base s with
  | some i => some i
  | none => c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ c0Base c1Base c2Base c3Base : Val,
    let disp0 := c0Base - (e.base + 23#64)
    let disp1 := c1Base - (c0Base + 18#64)
    let disp2 := c2Base - (c0Base + 46#64)
    let disp3 := c3Base - (c1Base + 9#64)
    disp0 = (disp0.setWidth 32).signExtend 64 ∧
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    disp3 = (disp3.setWidth 32).signExtend 64 ∧
    canonical c0Base = true ∧
    canonical c1Base = true ∧
    canonical c2Base = true ∧
    canonical (c2Base + 10) = true ∧
    canonical c3Base = true ∧
    c0Base.toNat + 51 ≤ 2 ^ 64 ∧
    c1Base.toNat + 9 ≤ 2 ^ 64 ∧
    c2Base.toNat + c2Bytes.size ≤ 2 ^ 64 ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base (c3Bytes p).size ∧
    e.calleeName c0Base = "lantern_get_previous_epoch" ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    e.calleeName c2Base = "lantern_saturating_sub" ∧
    e.calleeName c3Base = "lantern_compute_epoch_at_slot" ∧
    (∀ q, (q - c0Base).toNat < 51 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c1Base).toNat < 9 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c2Base).toNat < c2Bytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c3Base).toNat < (c3Bytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - c0Base).toNat < 51)) ∧
    (∀ q, code e q → ¬((q - c1Base).toNat < 9)) ∧
    (∀ q, code e q → ¬((q - c2Base).toNat < c2Bytes.size)) ∧
    (∀ q, code e q → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    (∀ q, (q - c0Base).toNat < 51 → ¬((q - c1Base).toNat < 9)) ∧
    (∀ q, (q - c0Base).toNat < 51 → ¬((q - c2Base).toNat < c2Bytes.size)) ∧
    (∀ q, (q - c0Base).toNat < 51 → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    (∀ q, (q - c1Base).toNat < 9 → ¬((q - c2Base).toNat < c2Bytes.size)) ∧
    (∀ q, (q - c1Base).toNat < 9 → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    (∀ q, (q - c2Base).toNat < c2Bytes.size → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    e.fetch = combinedFetch p disp0 disp1 disp2 disp3 e.base c0Base c1Base c2Base c3Base ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes p disp0) e.base mem ∧
      bytesLoaded (c0LinkedBytes disp1 disp2) c0Base mem ∧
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

private theorem instrAt_lt {p : Preset} {disp0 : Val} {n : Nat} {i : Instr}
    (h : instrAt p disp0 n = some i) :
    n < (linkedBytes p disp0).size := by
  by_cases hlt : n < 54
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem c0InstrAt_lt {disp1 disp2 : Val} {n : Nat} {i : Instr}
    (h : c0InstrAt disp1 disp2 n = some i) :
    n < 51 := by
  by_cases hlt : n < 51
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [c0InstrAt, Lantern.Proofs.X86_64.lantern_get_previous_epoch.instrAt] at h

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
    change (do
      let ins ← Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt (c3Bytes p) (s.rip - c3Base).toNat
      guard ((s.rip - c3Base).toNat + ins.len ≤ (c3Bytes p).size)
      guard _
      pure ins) = some i at hf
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

private theorem c0Fetch_off_lt {disp1 disp2 disp3 c0Base c1Base c2Base c3Base : Val} {p : Preset}
    {s : Cpu} {i : Instr}
    (hf : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s = some i) :
    (s.rip - c0Base).toNat < 51 ∨ (s.rip - c1Base).toNat < 9 ∨
      (s.rip - c2Base).toNat < c2Bytes.size ∨ (s.rip - c3Base).toNat < (c3Bytes p).size := by
  unfold c0Fetch Lantern.Proofs.X86_64.lantern_get_previous_epoch.combinedFetch at hf
  cases h0 : fetchAt (c0LinkedBytes disp1 disp2) (c0InstrAt disp1 disp2) c0Base s with
  | some ins =>
    unfold fetchAt at h0
    dsimp only at h0
    cases hi0 : c0InstrAt disp1 disp2 (s.rip - c0Base).toNat with
    | none => rw [hi0] at h0; simp at h0
    | some ins' => exact Or.inl (c0InstrAt_lt hi0)
  | none =>
    rw [h0] at hf
    cases h1 : Lantern.Proofs.X86_64.lantern_get_previous_epoch.c1Fetch disp3 c1Base c3Base p s with
    | some ins =>
      rcases c1Fetch_off_lt h1 with h1a | h3a
      · exact Or.inr (Or.inl h1a)
      · exact Or.inr (Or.inr (Or.inr h3a))
    | none =>
      rw [h1] at hf
      exact Or.inr (Or.inr (Or.inl (c2Fetch_off_lt hf)))

private theorem fetch_caller_lift {p : Preset} {disp0 disp1 disp2 disp3 base c0Base c1Base c2Base c3Base : Val}
    (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes p disp0) base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hinstr : instrAt p disp0 off = some i)
    (hfit : off + i.len ≤ 54) :
    combinedFetch p disp0 disp1 disp2 disp3 base c0Base c1Base c2Base c3Base s = some i := by
  unfold combinedFetch
  rw [fetchAt_of_loaded (linkedBytes p disp0) (instrAt p disp0) base s off i hload hrip hinstr
    (by rw [linkedBytes_size]; exact hfit)]

private theorem fetch_c0_lift {p : Preset} {disp0 disp1 disp2 disp3 base c0Base c1Base c2Base c3Base : Val}
    (hdisj00 : ∀ q, (q - base).toNat < 54 → ¬((q - c0Base).toNat < 51))
    (hdisj01 : ∀ q, (q - base).toNat < 54 → ¬((q - c1Base).toNat < 9))
    (hdisj02 : ∀ q, (q - base).toNat < 54 → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj03 : ∀ q, (q - base).toNat < 54 → ¬((q - c3Base).toNat < (c3Bytes p).size)) :
    ∀ s i, c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s = some i →
      combinedFetch p disp0 disp1 disp2 disp3 base c0Base c1Base c2Base c3Base s = some i := by
  intro s i hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes p disp0).size) := by
    rw [linkedBytes_size]
    rcases c0Fetch_off_lt hf with h0 | h1 | h2 | h3
    · exact fun hc => hdisj00 s.rip hc h0
    · exact fun hc => hdisj01 s.rip hc h1
    · exact fun hc => hdisj02 s.rip hc h2
    · exact fun hc => hdisj03 s.rip hc h3
  have hcallerNone : fetchAt (linkedBytes p disp0) (instrAt p disp0) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt p disp0 (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem closes_call_append {pc : Val} {ins : Instr} {tr1 tr2 : List (Val × Instr)}
    (hcall : isCall ins = true) (hnr : isReturn ins = false)
    (h1 : closes 0 tr1 = true) (h2 : closes 0 tr2 = true) :
    closes 0 ((pc, ins) :: (tr1 ++ tr2)) = true := by
  have h_app : ∀ {t1 t2 : List (Val × Instr)} {d1 d2 : Nat},
      closes d1 t1 = true → closes d2 t2 = true → closes (d1 + d2 + 1) (t1 ++ t2) = true := by
    intro t1
    induction t1 with
    | nil => intro _ _ _ h _; simp [closes] at h
    | cons p rest ih =>
      intro t2 d1 d2 h1' h2'
      rcases p with ⟨pc', ins'⟩
      by_cases hret : isReturn ins' = true
      · cases d1 with
        | zero =>
          simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at h1'
          subst h1'
          simpa [closes, hret] using h2'
        | succ d1' =>
          simp only [closes, hret, ↓reduceIte] at h1'
          simp only [List.cons_append, closes, hret, ↓reduceIte]
          simpa [Nat.succ_add, Nat.add_assoc] using ih h1' h2'
      · have hretf : isReturn ins' = false := Bool.eq_false_iff.mpr hret
        by_cases hc : isCall ins' = true
        · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hc] at h1'
          simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hc]
          have hsub : (d1 + d2).succ + 1 = (d1 + 1) + d2 + 1 := by omega
          rw [hsub]; exact ih h1' h2'
        · have hcf : isCall ins' = false := Bool.eq_false_iff.mpr hc
          simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcf] at h1'
          simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcf]
          exact ih h1' h2'
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using h_app (d1 := 0) (d2 := 0) h1 h2

/-! ### Instruction Step Lemmas -/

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
    let s' := X86.step i49 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i49 s =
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
    s'.mem = s.mem.writeN (s.regs.get .rsp) (s.regs.get .rdi) 8 ∧
    s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i4 s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get .rdi)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + 8#64) (s.regs.get .rsi) 8 ∧
    s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.writeMem .q (s.regs.get .rsp + 8#64) (s.regs.get .rsi)).setRip (s.rip + 5#64) := by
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

private theorem step_i23 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i23 s =
      (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i27 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i27 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 16#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i27 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rsp + 16#64))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i32 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i32 p) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax - s.mem.readSize .q (s.regs.get .rdi + finDisp p) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i32 p) s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rdi + finDisp p)) s.flags)).setReg .q .rax
        (Value.trunc .q (s.getReg .q .rax - s.mem.readSize .q (s.regs.get .rdi + finDisp p)))).setRip
        (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Flags.subResult]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i39 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i39 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsp + 8#64) ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i39 s =
      (s.setReg .q .rsi (s.mem.readSize .q (s.regs.get .rsp + 8#64))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i44 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i44 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i44 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i47 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i47 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg (s := s) (len := 2) .d .rax .rax hlive
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  have hwv : Value.writeView .d (s.regs.get .rax) 0 = 0 := by
    simp [Value.writeView, Value.trunc, BitVec.zero_and]
  rw [htrunc, hwv] at h
  have heq : X86.step i47 s =
      { s with
        regs := s.regs.set .rax 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := s.rip + 2 } := h
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Regs.get_set_same]
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i53 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have heq := step_ret_taken (s := s) (len := 1) hlive hcanon
  change X86.step i53 s = _ at heq
  rw [heq]
  refine ⟨hlive, rfl, ?_, rfl, ?_, ?_⟩
  · rfl
  · simp [Cpu.setReg, Regs.get_set_same]
  · intro g hg; simp only [Cpu.setReg]; exact Regs.get_set_ne _ _ _ _ hg.symm

/-! ### Stack / Address Arithmetic Helpers -/

private theorem bv64_add_sub_cancel' (x y : Val) : x + (y - x) = y := by bv_omega
private theorem bv64_add_18_5_sub_23 (b c : Val) : b + BitVec.ofNat 64 18 + 5#64 + (c - (b + 23#64)) = c := by bv_omega
private theorem bv64_add_18_5 (b : Val) : b + BitVec.ofNat 64 18 + 5#64 = b + 23#64 := by bv_omega
private theorem bv64_sub_40_sub_8 (x : Val) : x - 40#64 - 8#64 = x - 48#64 := by bv_omega
private theorem bv64_sub_48_add_8 (x : Val) : x - 48#64 + 8 = x - 40#64 := by bv_omega
private theorem bv64_sub_40_add_8 (x : Val) : x - 40#64 + 8#64 = x - 32#64 := by bv_omega
private theorem bv64_sub_40_add_16 (x : Val) : x - 40#64 + 16#64 = x - 24#64 := by bv_omega
private theorem bv64_sub_40_add_40 (x : Val) : x - 40#64 + 40#64 = x := by bv_omega
private theorem bv64_sub_48_add_8_sub_56 (x : Val) : x - 48#64 + 8 - 56#64 = x - 96#64 := by bv_omega
private theorem bv64_sub_48_eq_add8_sub56 (x : Val) : x - 48#64 = x + 8 - 56#64 := by bv_omega
private theorem bv64_add_13_5_sub_18 (b c : Val) :
    b + BitVec.ofNat 64 13 + BitVec.ofNat 64 5 + (c - (b + 18#64)) = c := by bv_omega
private theorem bv64_add_41_5_sub_46 (b c : Val) :
    b + BitVec.ofNat 64 41 + BitVec.ofNat 64 5 + (c - (b + 46#64)) = c := by bv_omega
private theorem bv64_rsp_add_eq (x : Val) (j : Nat) :
    x + BitVec.ofNat 64 j = x + 8 - 56#64 + BitVec.ofNat 64 (48 + j) := by bv_omega

private theorem filter_stack_addresses_nil (e : Contract.Env) (l : List DataAccess)
    (h : ∀ d ∈ l, ∀ j < d.bytes, stack e (d.address + BitVec.ofNat 64 j)) :
    (l.flatMap DataAccess.addresses).filter (fun q => !decide (stack e q) && !decide (code e q)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨d, hd, j, hj, rfl⟩
  simp [h d hd j hj]
private theorem bv64_sub_48_sub_40 (x : Val) : x - 48#64 - 40#64 = x - 88#64 := by bv_omega
private theorem bv64_sub_48_sub_48 (x : Val) : x - 48#64 - 48#64 = x - 96#64 := by bv_omega
private theorem bv64_sub_48_sub_32 (x : Val) : x - 48#64 - 32#64 = x - 80#64 := by bv_omega
private theorem bv64_sub_48_sub_24 (x : Val) : x - 48#64 - 24#64 = x - 72#64 := by bv_omega

private theorem val_sub_96_add_off_toNat (rsp : Val) (hge : 96 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 104) :
    (rsp - 96#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 96 + off := by
  have hlt : rsp.toNat < 2 ^ 64 := rsp.isLt
  have hsub : (rsp - 96#64).toNat = rsp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (96#64 : Val).toNat = 96 from rfl]; omega))]
    rfl
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rsp.toNat - 96 + off < 2 ^ 64)]

private theorem val_sub_48_add_off_toNat (rsp : Val) (hge : 96 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 56) :
    (rsp - 48#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 48 + off := by
  have hlt : rsp.toNat < 2 ^ 64 := rsp.isLt
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]
    rfl
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rsp.toNat - 48 + off < 2 ^ 64)]

private theorem val_sub_40_add_off_toNat (rsp : Val) (hge : 96 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 48) :
    (rsp - 40#64 + BitVec.ofNat 64 off).toNat = rsp.toNat - 40 + off := by
  have hlt : rsp.toNat < 2 ^ 64 := rsp.isLt
  have hsub : (rsp - 40#64).toNat = rsp.toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]
    rfl
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : rsp.toNat - 40 + off < 2 ^ 64)]

private theorem val_rsp_diff_8 (rsp : Val) : (rsp + 8 - rsp).toNat = 8 := by
  have h1 : rsp + 8 - rsp = 8#64 := by bv_omega
  rw [h1]; rfl

private theorem val_rsp_diff_48 (rsp : Val) : (rsp + 8 - (rsp - 40#64)).toNat = 48 := by
  have h1 : rsp + 8 - (rsp - 40#64) = 48#64 := by bv_omega
  rw [h1]; rfl

private theorem val_rsp_diff_56 (rsp : Val) : (rsp + 8 - (rsp - 48#64)).toNat = 56 := by
  have h1 : rsp + 8 - (rsp - 48#64) = 56#64 := by bv_omega
  rw [h1]; rfl

private theorem val_rsp_diff_96 (rsp : Val) : (rsp + 8 - (rsp - 88#64)).toNat = 96 := by
  have h1 : rsp + 8 - (rsp - 88#64) = 96#64 := by bv_omega
  rw [h1]; rfl

private theorem val_rsp_diff_104 (rsp : Val) : (rsp + 8 - (rsp - 96#64)).toNat = 104 := by
  have h1 : rsp + 8 - (rsp - 96#64) = 104#64 := by bv_omega
  rw [h1]; rfl

private theorem readSize_q_eq_of_bytes (m1 m2 : Mem) (a : Val)
    (h : ∀ j : Nat, j < 8 → m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have hN : ∀ n, n ≤ 8 → ∀ off, off + n ≤ 8 →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hoff
      simp only [Mem.readN]
      have hadd : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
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

/-! ### Callee Trace Extraction (`gce`, `ssub`, `gpe`) -/

private theorem gce_trace_steps {c1Base c3Base disp3 : Val} {p : Preset} {tmpAddr : Nat}
    {fetch : Cpu → Option Instr}
    (hagree : ∀ st ins, c1Fetch disp3 c1Base c3Base p st = some ins → fetch st = some ins)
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
    (hrun : Run fetch s tr f)
    (hcl : closes 1 tr = true) :
    ∃ tr1 tr2 mid,
      tr = tr1 ++ tr2 ∧
      Run fetch mid tr2 f ∧
      closes 0 tr2 = true ∧
      mid.ms = none ∧
      mid.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      mid.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → mid.regs.get g = s.regs.get g) ∧
      (∀ q, ¬Within tmpAddr 8 q → mid.mem.read q = s.mem.read q) ∧
      tr1.length = 7 ∧
      (accessList (observe s (tr1.map Prod.snd))).filter (·.write == false) =
        [⟨false, s.regs.get .rdi + 48#64, 8⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
      (accessList (observe s (tr1.map Prod.snd))).filter (·.write == true) =
        [⟨true, s.regs.get .rsi, 8⟩] ∧
      (∀ x ∈ observe s (tr1.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe s (tr1.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
      (tr1.map Prod.snd).foldl (fun st i => X86.step i st) s = mid ∧
      mid.mem.readSize .q (addr tmpAddr) =
        s.mem.readSize .q (s.regs.get .rdi + 48#64) >>>
          Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) := by
  let g0 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 48#64), 4⟩
  let g4 : Instr := ⟨.jmp (.rel disp3), 5⟩
  let ce0 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst0
  let ce1 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst1 p
  let ce2 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst2
  let ce3 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst3
  let ce4 := Lantern.X86_64.lantern_compute_epoch_at_slot.inst4
  have hc1_sz : (c1LinkedBytes disp3).size = 9 := rfl
  have hpc0 : s.rip = c1Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetch s = some g0 := by
    apply hagree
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
    have hreg1 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s1.regs.get g = s.regs.get g := by
      intro g _ hdi _; rw [hs1_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ hdi]; rfl
    have hf1 : fetch s1 = some g4 := by
      apply hagree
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
      have hreg2 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s2.regs.get g = s.regs.get g := by
        intro g ha hdi hsp; rw [hs2_eq]; exact hreg1 g ha hdi hsp
      have hFetchC3 : ∀ (st : Cpu) (off : Nat) (ins : Instr),
          off + ins.len ≤ 13 →
          st.rip = c3Base + BitVec.ofNat 64 off →
          Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt (c3Bytes p) off = some ins →
          Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) st.mem →
          fetch st = some ins := by
        intro st off ins hof hrip hd hld3
        apply hagree
        have hoff_lt : off < 13 := decodeAt_lt (c3Bytes_size p) hd
        have hnc1 : ¬((st.rip - c1Base).toNat < 9) := by
          intro h1
          have h3 : (st.rip - c3Base).toNat < (c3Bytes p).size := by
            rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size p]
            exact hoff_lt
          exact hdisj13 st.rip h1 h3
        have hc1None : fetchAt (c1LinkedBytes disp3) (c1InstrAt disp3) c1Base st = none := by
          unfold fetchAt; dsimp only
          cases hi : c1InstrAt disp3 (st.rip - c1Base).toNat with
          | none => rfl
          | some _ => exact absurd (c1InstrAt_lt hi) hnc1
        have hvalid' : Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base 13 := by
          simpa [c3Bytes_size] using hvalid3
        have hfi := Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage_at hld3 hrip hvalid' hd hof
        unfold c1Fetch Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch
        rw [hc1None]; exact hfi
      have hf2 : fetch s2 = some ce0 :=
        hFetchC3 s2 0 ce0 (by decide) (by simpa using hrip2)
          (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_0 p) (hmem2 ▸ hload3)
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
        have hreg3 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s3.regs.get g = s.regs.get g := by
          intro g ha hdi hsp; rw [hs3_eq]; simp [Regs.get_set_ne _ _ _ _ ha.symm]; exact hreg2 g ha hdi hsp
        have hf3 : fetch s3 = some ce1 :=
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
          have hreg4 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s4.regs.get g = s.regs.get g := by
            intro g ha hdi hsp; rw [hs4_eq]; simp [Regs.get_set_ne _ _ _ _ ha.symm]; exact hreg3 g ha hdi hsp
          have hf4 : fetch s4 = some ce2 :=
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
            have hmem5 : s5.mem = s.mem.writeN (addr tmpAddr) (s4.regs.get .rax) 8 := by
              rw [hs5_eq, hmem4, hrsi4, hrsi]; rfl
            have hrip5 : s5.rip = c3Base + BitVec.ofNat 64 10 := by
              rw [hs5_eq, hrip4, BitVec.add_assoc]; rfl
            have hrsi5 : s5.regs.get .rsi = s.regs.get .rsi := by rw [hs5_eq]; exact hrsi4
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5_eq]; exact hrsp4
            have hreg5 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s5.regs.get g = s.regs.get g := by
              intro g ha hdi hsp; rw [hs5_eq]; exact hreg4 g ha hdi hsp
            have hload3_s5 : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) s5.mem := by
              intro j hj
              rw [hmem5, writeN_read_outside_within _ _ _ _ hfitTmp _ (hdisj3 j (by rw [c3Bytes_size p] at hj; exact hj))]
              exact hload3 j hj
            have hf5 : fetch s5 = some ce3 :=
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
                    rip := s5.rip + 2 } := by
                dsimp only [s6, ce3, Lantern.X86_64.lantern_compute_epoch_at_slot.inst3]
                have h := step_xor_reg_reg (s := s5) (len := 2) .d .rax .rax hlive5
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
              have hrsi6 : s6.regs.get .rsi = s.regs.get .rsi := by
                rw [hs6_eq]; simp [hrsi5]
              have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
                rw [hs6_eq]; simp [hrsp5]
              have hreg6 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s6.regs.get g = s.regs.get g := by
                intro g ha hdi hsp
                rw [hs6_eq]; simp [Regs.get_set_ne _ _ _ _ ha.symm]; exact hreg5 g ha hdi hsp
              have hf6 : fetch s6 = some ce4 :=
                hFetchC3 s6 12 ce4 (by cases p <;> decide) hrip6
                  (Lantern.X86_64.lantern_compute_epoch_at_slot.decodeAt_12 p) (hmem6 ▸ hload3_s5)
              rcases hrun6 with _ | ⟨_, hf6', hrun7⟩
              · simp [closes, g0, g4, ce0, ce1, ce2, ce3,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
                  Lantern.X86_64.lantern_compute_epoch_at_slot.inst3, isReturn, isCall] at hcl
              · rw [hf6] at hf6'; cases hf6'
                have hcanon_ret6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
                  rw [hmem6, hrsp6, hmem5]
                  have hread : (s.mem.writeN (addr tmpAddr) (s4.regs.get .rax) 8).readSize .q (s.regs.get .rsp) =
                      s.mem.readSize .q (s.regs.get .rsp) := by
                    apply readSize_q_eq_of_bytes
                    intro j hj
                    exact writeN_read_outside_within _ _ _ _ hfitTmp _ (hdisjStack j hj)
                  rw [hread]; exact hcanonRet
                let s7 := X86.step ce4 s6
                have hret_eq := step_ret_taken (s := s6) (len := 1) hlive6 hcanon_ret6
                change X86.step ce4 s6 = _ at hret_eq
                have hs7_live : s7.ms = none := by rw [show s7 = X86.step ce4 s6 from rfl, hret_eq]; exact hlive6
                have hs7_rip : s7.rip = s.mem.readSize .q (s.regs.get .rsp) := by
                  rw [show s7 = X86.step ce4 s6 from rfl, hret_eq]
                  simp only [Cpu.readMem]
                  rw [hmem6, hrsp6, hmem5]
                  apply readSize_q_eq_of_bytes; intro j hj
                  exact writeN_read_outside_within _ _ _ _ hfitTmp _ (hdisjStack j hj)
                have hs7_rsp : s7.regs.get .rsp = s.regs.get .rsp + 8#64 := by
                  rw [show s7 = X86.step ce4 s6 from rfl, hret_eq]
                  simp [Cpu.setReg, Regs.get_set_same, hrsp6]
                have hs7_reg : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsp → s7.regs.get g = s.regs.get g := by
                  intro g ha hdi hsp
                  rw [show s7 = X86.step ce4 s6 from rfl, hret_eq]
                  simp only [Cpu.setReg]
                  rw [Regs.get_set_ne _ _ _ _ hsp.symm]
                  exact hreg6 g ha hdi hsp
                have hs7_mem : ∀ q, ¬Within tmpAddr 8 q → s7.mem.read q = s.mem.read q := by
                  intro q hnq
                  rw [show s7 = X86.step ce4 s6 from rfl, hret_eq]
                  simp only [Cpu.setReg]
                  rw [hmem6, hmem5]
                  exact writeN_read_outside_within _ _ _ _ hfitTmp _ hnq
                refine ⟨[(s.rip, g0), (s1.rip, g4), (s2.rip, ce0), (s3.rip, ce1),
                        (s4.rip, ce2), (s5.rip, ce3), (s6.rip, ce4)],
                        _, s7, rfl, hrun7, ?_, hs7_live, hs7_rip, hs7_rsp, hs7_reg, hs7_mem,
                        rfl, ?_, ?_, ?_, ?_, rfl, ?_⟩
                · simpa [closes, g0, g4, ce0, ce1, ce2, ce3, ce4,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst0,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst1,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst2,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst3,
                    Lantern.X86_64.lantern_compute_epoch_at_slot.inst4,
                    isReturn, isCall] using hcl
                · dsimp only [List.map, observe]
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
                · dsimp only [List.map, observe]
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
                  dsimp only [List.map, observe] at hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                · dsimp only [List.map, observe]
                  have hobs1 : X86.step g0 s = s1 := rfl
                  have hobs2 : X86.step g4 s1 = s2 := rfl
                  have hobs3 : X86.step ce0 s2 = s3 := rfl
                  have hobs4 : X86.step ce1 s3 = s4 := rfl
                  have hobs5 : X86.step ce2 s4 = s5 := rfl
                  have hobs6 : X86.step ce3 s5 = s6 := rfl
                  rw [hobs1, hobs2, hobs3, hobs4, hobs5, hobs6]
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                  · rfl
                  · exact hrsp1
                  · exact hrsp2
                  · exact hrsp3
                  · exact hrsp4
                  · exact hrsp5
                  · exact hrsp6
                · have hs3_rax : s3.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 48#64) := by
                    rw [hs3_eq]; simp [Regs.get_set_same, hmem2, hrdi2]
                  have hs4_rax : s4.regs.get .rax =
                      s.mem.readSize .q (s.regs.get .rdi + 48#64) >>>
                        Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) := by
                    rw [hs4_eq]; simp [Regs.get_set_same, hs3_rax]
                  have hs7_mem5 : s7.mem = s5.mem := by
                    dsimp only [s7]; rw [hret_eq]; exact hmem6
                  have had_tmp_fit : Fits (addr tmpAddr).toNat 8 := by
                    unfold Fits; rw [addr_toNat_of_lt (by unfold Fits at hfitTmp; omega)]; exact hfitTmp
                  rw [hs7_mem5, hmem5, readSize_q_writeN_self _ _ _ had_tmp_fit, hs4_rax]

private theorem ssub_fetch_at {c2Base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (hrip : s.rip = c2Base + BitVec.ofNat 64 off)
    (hoff : off + 2 < 16)
    (hdec : Lantern.X86_64.lantern_saturating_sub.decodeBytes
        (s.mem.read s.rip) (s.mem.read (s.rip + 1)) (s.mem.read (s.rip + 2)) = some i)
    (_hlen : off + i.len ≤ 16) :
    c2Fetch c2Base s = some i := by
  have hsub : (s.rip - c2Base).toNat = off := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  unfold c2Fetch Lantern.X86_64.lantern_saturating_sub.fetchMem
  rw [hsub, c2Bytes_size]
  simpa [show off < 16 by omega] using hdec

private theorem ssub_fetch_ret {c2Base : Val} {s : Cpu}
    (hrip : s.rip = c2Base + BitVec.ofNat 64 15)
    (h15 : s.mem.read (c2Base + BitVec.ofNat 64 15) = 0xc3#8) :
    c2Fetch c2Base s = some ⟨.ret, 1⟩ := by
  have hsub : (s.rip - c2Base).toNat = 15 := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel]; rfl
  have hdec : Lantern.X86_64.lantern_saturating_sub.decodeBytes
      (s.mem.read s.rip) (s.mem.read (s.rip + 1)) (s.mem.read (s.rip + 2)) = some ⟨.ret, 1⟩ := by
    rw [hrip, h15]; rfl
  unfold c2Fetch Lantern.X86_64.lantern_saturating_sub.fetchMem
  rw [hsub, c2Bytes_size]
  simpa using hdec

private theorem ssub_trace_steps {c2Base : Val} {outAddr : Nat}
    {fetch : Cpu → Option Instr}
    (hagree : ∀ st ins, c2Fetch c2Base st = some ins → fetch st = some ins)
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
    (hrun : Run fetch s tr f)
    (hcl : closes 1 tr = true) :
    ∃ tr1 tr2 mid,
      tr = tr1 ++ tr2 ∧
      Run fetch mid tr2 f ∧
      closes 0 tr2 = true ∧
      mid.ms = none ∧
      mid.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      mid.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      (∀ q, ¬Within outAddr 8 q → mid.mem.read q = s.mem.read q) ∧
      tr1.length = (if (s.mem.readSize .q (s.regs.get .rdi) < s.mem.readSize .q (s.regs.get .rsi)) then 7 else 6) ∧
      (accessList (observe s (tr1.map Prod.snd))).filter (·.write == false) =
        [⟨false, s.regs.get .rdi, 8⟩, ⟨false, s.regs.get .rsi, 8⟩, ⟨false, s.regs.get .rsp, 8⟩] ∧
      (accessList (observe s (tr1.map Prod.snd))).filter (·.write == true) =
        [⟨true, s.regs.get .rdx, 8⟩] ∧
      (∀ x ∈ observe s (tr1.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe s (tr1.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
      (tr1.map Prod.snd).foldl (fun st i => X86.step i st) s = mid := by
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
  have hf0 : fetch s = some j0 := by
    apply hagree
    apply ssub_fetch_at hpc0 (by decide)
    · rw [hpc0]
      have h0 := hbyte s.mem ⟨0, by decide⟩ hload
      have h1 := hbyte s.mem ⟨1, by decide⟩ hload
      have h2 := hbyte s.mem ⟨2, by decide⟩ hload
      have ha1 : c2Base + BitVec.ofNat 64 0 + 1 = c2Base + BitVec.ofNat 64 1 := by bv_omega
      have ha2 : c2Base + BitVec.ofNat 64 0 + 2 = c2Base + BitVec.ofNat 64 2 := by bv_omega
      rw [ha1, ha2, h0, h1, h2]; decide
    · decide
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step j0 s
    have hstop0 : s.stopped = false := by simp [Cpu.stopped, hlive]
    have hs1_eq : s1 = { s with
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi)),
        rip := s.rip + 3 } := by
      simp [s1, j0, X86.step, hstop0, Op.lockIllegal, wellFormed2, Operand.isMem,
        Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
        Cpu.setReg, Cpu.setRip, Value.writeView_q]
    have hlive1 : s1.ms = none := by rw [hs1_eq]; exact hlive
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq]
    have hrip1 : s1.rip = c2Base + BitVec.ofNat 64 3 := by
      rw [hs1_eq, hpc0, BitVec.add_assoc]; rfl
    have hrax1 : s1.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) := by rw [hs1_eq]; simp
    have hrsi1 : s1.regs.get .rsi = s.regs.get .rsi := by rw [hs1_eq]; simp
    have hrdx1 : s1.regs.get .rdx = s.regs.get .rdx := by rw [hs1_eq]; simp
    have hrsp1 : s1.regs.get .rsp = s.regs.get .rsp := by rw [hs1_eq]; simp
    have hf1 : fetch s1 = some j1 := by
      apply hagree
      apply ssub_fetch_at hrip1 (by decide)
      · rw [hrip1, hmem1]
        have h3 := hbyte s.mem ⟨3, by decide⟩ hload
        have h4 := hbyte s.mem ⟨4, by decide⟩ hload
        have h5 := hbyte s.mem ⟨5, by decide⟩ hload
        have ha1 : c2Base + BitVec.ofNat 64 3 + 1 = c2Base + BitVec.ofNat 64 4 := by bv_omega
        have ha2 : c2Base + BitVec.ofNat 64 3 + 2 = c2Base + BitVec.ofNat 64 5 := by bv_omega
        rw [ha1, ha2, h3, h4, h5]; decide
      · decide
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, j0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step j1 s1
      have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hlive1]
      have hs2_eq : s2 =
          ((s1.setFlags (Flags.sub .q (s1.getReg .q .rax)
              (s1.mem.readSize .q (s1.regs.get .rsi)) s1.flags)).setReg .q .rax
            (Value.trunc .q (s1.getReg .q .rax - s1.mem.readSize .q (s1.regs.get .rsi)))).setRip
            (s1.rip + 3#64) := by
        simp [s2, j1, X86.step, hstop1, Op.lockIllegal, wellFormed2, Operand.isMem,
          Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Flags.subResult]
      have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
      have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; exact hmem1
      have hrip2 : s2.rip = c2Base + BitVec.ofNat 64 6 := by
        rw [hs2_eq, hrip1, BitVec.add_assoc]; rfl
      have htrunc_q : ∀ v : Val, Value.trunc .q v = v := fun v => by
        unfold Value.trunc
        rw [show Size.mask .q = BitVec.allOnes 64 from rfl]
        exact @BitVec.and_allOnes 64 v
      have hcf2 : s2.flags.cf = decide (s.mem.readSize .q (s.regs.get .rdi) < s.mem.readSize .q (s.regs.get .rsi)) := by
        rw [hs2_eq]
        simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Flags.sub, Flags.subCF, Value.uval, getReg_q, htrunc_q, hrax1, hmem1, hrsi1, BitVec.lt_def]
      have hrdx2 : s2.regs.get .rdx = s.regs.get .rdx := by
        rw [hs2_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hrdx1
      have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
        rw [hs2_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hrsp1
      have hf2 : fetch s2 = some j2 := by
        apply hagree
        apply ssub_fetch_at hrip2 (by decide)
        · rw [hrip2, hmem2]
          have h6 := hbyte s.mem ⟨6, by decide⟩ hload
          have h7 := hbyte s.mem ⟨7, by decide⟩ hload
          have h8 := hbyte s.mem ⟨8, by decide⟩ hload
          have ha1 : c2Base + BitVec.ofNat 64 6 + 1 = c2Base + BitVec.ofNat 64 7 := by bv_omega
          have ha2 : c2Base + BitVec.ofNat 64 6 + 2 = c2Base + BitVec.ofNat 64 8 := by bv_omega
          rw [ha1, ha2, h6, h7, h8]; decide
        · decide
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, j0, j1, isReturn, isCall] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step j2 s2
        have hstop2 : s2.stopped = false := by simp [Cpu.stopped, hlive2]
        have hs3_eq : s3 =
            { s2 with rip := if s2.flags.cf = false then s2.rip + 2 + 2 else s2.rip + 2 } := by
          have hcan' : canonical (s2.rip + 2 + 2) = true := by
            rw [show s2.rip + 2 + 2 = c2Base + 10 by rw [hrip2]; bv_omega]
            exact hcanon10
          have hnr : s2.rip + BitVec.ofNat 64 2 + 2#64 = s2.rip + 2 + 2 := by ac_rfl
          have hc' : Cc.ae.eval s2.flags = true → canonical (s2.rip + BitVec.ofNat 64 2 + 2#64) = true := by
            intro _; rw [hnr]; exact hcan'
          have h := step_jcc (s := s2) (len := 2) .ae 2#64 hlive2 hc'
          simpa [s3, j2, Cc.eval, hnr] using h
        have hlive3 : s3.ms = none := by rw [hs3_eq]; exact hlive2
        have hmem3 : s3.mem = s.mem := by rw [hs3_eq]; exact hmem2
        have hrdx3 : s3.regs.get .rdx = s.regs.get .rdx := by rw [hs3_eq]; exact hrdx2
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp := by rw [hs3_eq]; exact hrsp2
        have htail : ∀ (st : Cpu) {trT : List (Val × Instr)},
            st.ms = none → st.mem = s.mem → st.rip = c2Base + BitVec.ofNat 64 10 →
            st.regs.get .rdx = addr outAddr → st.regs.get .rsp = s.regs.get .rsp →
            Run fetch st trT f → closes 1 trT = true →
            ∃ trTail trRest mid,
              trT = trTail ++ trRest ∧
              Run fetch mid trRest f ∧
              closes 0 trRest = true ∧
              mid.ms = none ∧
              mid.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
              mid.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
              (∀ q, ¬Within outAddr 8 q → mid.mem.read q = s.mem.read q) ∧
              trTail = [(st.rip, j4), (st.rip + 3#64, j5), (st.rip + 5#64, j6)] ∧
              (X86.step j4 st).regs.get .rsp = s.regs.get .rsp ∧
              (X86.step j5 (X86.step j4 st)).regs.get .rsp = s.regs.get .rsp ∧
              (trTail.map Prod.snd).foldl (fun cpu i => X86.step i cpu) st = mid := by
          intro st trT hlt hmt hrt hrdxt hrspt hrunT hclT
          have hf4T : fetch st = some j4 := by
            apply hagree
            apply ssub_fetch_at hrt (by decide)
            · rw [hrt, hmt]
              have h10 := hbyte s.mem ⟨10, by decide⟩ hload
              have h11 := hbyte s.mem ⟨11, by decide⟩ hload
              have h12 := hbyte s.mem ⟨12, by decide⟩ hload
              have ha1 : c2Base + BitVec.ofNat 64 10 + 1 = c2Base + BitVec.ofNat 64 11 := by bv_omega
              have ha2 : c2Base + BitVec.ofNat 64 10 + 2 = c2Base + BitVec.ofNat 64 12 := by bv_omega
              rw [ha1, ha2, h10, h11, h12]; decide
            · decide
          rcases hrunT with _ | ⟨_, hf4T', hrunT1⟩
          · simp [closes] at hclT
          · rw [hf4T] at hf4T'; cases hf4T'
            let st1 := X86.step j4 st
            have hstopT : st.stopped = false := by simp [Cpu.stopped, hlt]
            have hst1_eq : st1 = (st.writeMem .q (st.regs.get .rdx) (st.regs.get .rax)).setRip (st.rip + 3#64) := by
              simp [st1, j4, X86.step, hstopT, Op.lockIllegal, wellFormed2, Operand.isMem,
                Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
            have hlt1 : st1.ms = none := by rw [hst1_eq]; exact hlt
            have hmt1 : st1.mem = s.mem.writeN (addr outAddr) (st.regs.get .rax) 8 := by
              rw [hst1_eq]; simp [Cpu.writeMem, Cpu.setRip, hmt, hrdxt]; rfl
            have hrt1 : st1.rip = c2Base + BitVec.ofNat 64 13 := by
              rw [hst1_eq, hrt, BitVec.add_assoc]; rfl
            have hrspt1 : st1.regs.get .rsp = s.regs.get .rsp := by rw [hst1_eq]; exact hrspt
            have hload_st1 : Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base st1.mem := by
              intro k
              rw [hmt1, writeN_read_outside_within _ _ _ _ hfitOut _ (hdisjOut k.val k.isLt)]
              exact hload k
            have hf5T : fetch st1 = some j5 := by
              apply hagree
              apply ssub_fetch_at hrt1 (by decide)
              · rw [hrt1]
                have h13 := hbyte st1.mem ⟨13, by decide⟩ hload_st1
                have h14 := hbyte st1.mem ⟨14, by decide⟩ hload_st1
                have h15 := hbyte st1.mem ⟨15, by decide⟩ hload_st1
                have ha1 : c2Base + BitVec.ofNat 64 13 + 1 = c2Base + BitVec.ofNat 64 14 := by bv_omega
                have ha2 : c2Base + BitVec.ofNat 64 13 + 2 = c2Base + BitVec.ofNat 64 15 := by bv_omega
                rw [ha1, ha2, h13, h14, h15]; decide
              · decide
            rcases hrunT1 with _ | ⟨_, hf5T', hrunT2⟩
            · simp [closes, j4, isReturn, isCall] at hclT
            · rw [hf5T] at hf5T'; cases hf5T'
              let st2 := X86.step j5 st1
              have hst2_eq : st2 =
                  { st1 with
                    regs := st1.regs.set .rax 0,
                    flags := Flags.logic .d 0 (st1.oracle.bits st1.oracle.cursor) st1.flags,
                    oracle := { st1.oracle with cursor := st1.oracle.cursor + 1 },
                    rip := st1.rip + 2 } := by
                dsimp only [st2, j5]
                have h := step_xor_reg_reg (s := st1) (len := 2) .d .rax .rax hlt1
                have htrunc : Value.trunc .d (st1.getReg .d .rax ^^^ st1.getReg .d .rax) = 0 := by
                  simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
                have hwv : Value.writeView .d (st1.regs.get .rax) 0 = 0 := by
                  simp [Value.writeView, Value.trunc, BitVec.zero_and]
                rw [htrunc, hwv] at h
                exact h
              have hlt2 : st2.ms = none := by rw [hst2_eq]; exact hlt1
              have hmt2 : st2.mem = st1.mem := by rw [hst2_eq]
              have hrt2 : st2.rip = c2Base + BitVec.ofNat 64 15 := by
                rw [hst2_eq, hrt1, BitVec.add_assoc]; rfl
              have hrspt2 : st2.regs.get .rsp = s.regs.get .rsp := by
                rw [hst2_eq]; simp [hrspt1]
              have hf6T : fetch st2 = some j6 := by
                apply hagree
                exact ssub_fetch_ret hrt2 (by rw [hmt2]; exact hbyte st1.mem ⟨15, by decide⟩ hload_st1)
              rcases hrunT2 with _ | ⟨_, hf6T', hrunT3⟩
              · simp [closes, j4, j5, isReturn, isCall] at hclT
              · rw [hf6T] at hf6T'; cases hf6T'
                have hcanon_retT : canonical (st2.mem.readSize .q (st2.regs.get .rsp)) = true := by
                  rw [hmt2, hrspt2, hmt1]
                  have hread : (s.mem.writeN (addr outAddr) (st.regs.get .rax) 8).readSize .q (s.regs.get .rsp) =
                      s.mem.readSize .q (s.regs.get .rsp) := by
                    apply readSize_q_eq_of_bytes
                    intro j hj
                    exact writeN_read_outside_within _ _ _ _ hfitOut _ (hdisjStack j hj)
                  rw [hread]; exact hcanonRet
                let st3 := X86.step j6 st2
                have hret_eq := step_ret_taken (s := st2) (len := 1) hlt2 hcanon_retT
                change X86.step j6 st2 = _ at hret_eq
                have hmid_live : st3.ms = none := by rw [show st3 = X86.step j6 st2 from rfl, hret_eq]; exact hlt2
                have hmid_rip : st3.rip = s.mem.readSize .q (s.regs.get .rsp) := by
                  rw [show st3 = X86.step j6 st2 from rfl, hret_eq]
                  simp only [Cpu.readMem]
                  rw [hmt2, hrspt2, hmt1]
                  apply readSize_q_eq_of_bytes; intro j hj
                  exact writeN_read_outside_within _ _ _ _ hfitOut _ (hdisjStack j hj)
                have hmid_rsp : st3.regs.get .rsp = s.regs.get .rsp + 8#64 := by
                  rw [show st3 = X86.step j6 st2 from rfl, hret_eq]
                  simp [Cpu.setReg, Regs.get_set_same, hrspt2]
                have hmid_mem : ∀ q, ¬Within outAddr 8 q → st3.mem.read q = s.mem.read q := by
                  intro q hnq
                  rw [show st3 = X86.step j6 st2 from rfl, hret_eq]
                  simp only [Cpu.setReg]
                  rw [hmt2, hmt1]
                  exact writeN_read_outside_within _ _ _ _ hfitOut _ hnq
                have hclT' := hclT
                simp only [closes, j4, j5, j6, isReturn, isCall, Bool.false_eq_true, ↓reduceIte] at hclT'
                refine ⟨[(st.rip, j4), (st1.rip, j5), (st2.rip, j6)], _, st3, rfl, hrunT3, hclT',
                  hmid_live, hmid_rip, hmid_rsp, hmid_mem, ?_, hrspt1, hrspt2, rfl⟩
                simp [hrt, show st1.rip = st.rip + 3#64 by rw [hrt1, hrt, BitVec.add_assoc]; rfl,
                  show st2.rip = st.rip + 5#64 by rw [hrt2, hrt, BitVec.add_assoc]; rfl]
        by_cases hlt : s.mem.readSize .q (s.regs.get .rdi) < s.mem.readSize .q (s.regs.get .rsi)
        · have hcf_t : s2.flags.cf = true := by simp [hcf2, hlt]
          have hrip3 : s3.rip = c2Base + BitVec.ofNat 64 8 := by
            rw [hs3_eq, hcf_t]; simp [hrip2, BitVec.add_assoc]
          have hf3 : fetch s3 = some j3 := by
            apply hagree
            apply ssub_fetch_at hrip3 (by decide)
            · rw [hrip3, hmem3]
              have h8 := hbyte s.mem ⟨8, by decide⟩ hload
              have h9 := hbyte s.mem ⟨9, by decide⟩ hload
              have h10 := hbyte s.mem ⟨10, by decide⟩ hload
              have ha1 : c2Base + BitVec.ofNat 64 8 + 1 = c2Base + BitVec.ofNat 64 9 := by bv_omega
              have ha2 : c2Base + BitVec.ofNat 64 8 + 2 = c2Base + BitVec.ofNat 64 10 := by bv_omega
              rw [ha1, ha2, h8, h9, h10]; decide
            · decide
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
              rw [hs4_eq]; simpa using hrdx3.trans hrdx
            have hrsp4 : s4.regs.get .rsp = s.regs.get .rsp := by
              rw [hs4_eq]; simpa using hrsp3
            have hcl4 := hcl
            simp only [closes, j0, j1, j2, j3, isReturn, isCall, Bool.false_eq_true, ↓reduceIte] at hcl4
            obtain ⟨trTail, trRest, mid, htr4, hrunRest, hclRest, hmid_live, hmid_rip, hmid_rsp, hmid_mem, htail_eq, hst1_rsp, hst2_rsp, htail_fold⟩ :=
              htail s4 hlive4 hmem4 hrip4 hrdx4 hrsp4 hrun4 hcl4
            refine ⟨[(s.rip, j0), (s1.rip, j1), (s2.rip, j2), (s3.rip, j3)] ++ trTail, trRest, mid,
              by rw [htr4]; rfl, hrunRest, hclRest, hmid_live, hmid_rip, hmid_rsp, hmid_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [hlt, htail_eq]
            · rw [htail_eq]
              simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              have hobs4 : X86.step j3 s3 = s4 := rfl
              rw [hobs1, hobs2, hobs3, hobs4]
              simp [accessList, accessOf, j0, j1, j2, j3, j4, j5, j6, dataAccesses, operandAccess,
                Ea.addr, Ea.offset, hrsi1]
              exact hst2_rsp
            · rw [htail_eq]
              simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              have hobs4 : X86.step j3 s3 = s4 := rfl
              rw [hobs1, hobs2, hobs3, hobs4]
              simp [accessList, accessOf, j0, j1, j2, j3, j4, j5, j6, dataAccesses, operandAccess,
                Ea.addr, Ea.offset, hrdx4]
              exact hrdx.symm
            · rw [htail_eq]
              intro x hx
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              have hobs4 : X86.step j3 s3 = s4 := rfl
              simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hx
              rw [hobs1, hobs2, hobs3, hobs4] at hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            · rw [htail_eq]
              simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
              have hobs1 : X86.step j0 s = s1 := rfl
              have hobs2 : X86.step j1 s1 = s2 := rfl
              have hobs3 : X86.step j2 s2 = s3 := rfl
              have hobs4 : X86.step j3 s3 = s4 := rfl
              rw [hobs1, hobs2, hobs3, hobs4]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
              · rfl
              · exact hrsp1
              · exact hrsp2
              · exact hrsp3
              · exact hrsp4
              · exact hst1_rsp
              · exact hst2_rsp
            · rw [htail_eq]; simp only [List.map_append, List.foldl_append]
              rw [← htail_eq]; exact htail_fold
        · have hcf_f : s2.flags.cf = false := by rw [hcf2]; exact decide_eq_false hlt
          have hrip3 : s3.rip = c2Base + BitVec.ofNat 64 10 := by
            rw [hs3_eq, hcf_f]; simp [hrip2, BitVec.add_assoc]
          have hcl3 := hcl
          simp only [closes, j0, j1, j2, isReturn, isCall, Bool.false_eq_true, ↓reduceIte] at hcl3
          obtain ⟨trTail, trRest, mid, htr3, hrunRest, hclRest, hmid_live, hmid_rip, hmid_rsp, hmid_mem, htail_eq, hst1_rsp, hst2_rsp, htail_fold⟩ :=
            htail s3 hlive3 hmem3 hrip3 (hrdx3.trans hrdx) hrsp3 hrun3 hcl3
          refine ⟨[(s.rip, j0), (s1.rip, j1), (s2.rip, j2)] ++ trTail, trRest, mid,
            by rw [htr3]; rfl, hrunRest, hclRest, hmid_live, hmid_rip, hmid_rsp, hmid_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [hlt, htail_eq]
          · rw [htail_eq]
            simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            have hobs3 : X86.step j2 s2 = s3 := rfl
            rw [hobs1, hobs2, hobs3]
            simp [accessList, accessOf, j0, j1, j2, j4, j5, j6, dataAccesses, operandAccess,
              Ea.addr, Ea.offset, hrsi1]
            exact hst2_rsp
          · rw [htail_eq]
            simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            have hobs3 : X86.step j2 s2 = s3 := rfl
            rw [hobs1, hobs2, hobs3]
            simp [accessList, accessOf, j0, j1, j2, j4, j5, j6, dataAccesses, operandAccess,
              Ea.addr, Ea.offset, hrdx3, hrdx]
          · rw [htail_eq]
            intro x hx
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            have hobs3 : X86.step j2 s2 = s3 := rfl
            simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hx
            rw [hobs1, hobs2, hobs3] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · rw [htail_eq]
            simp only [observe, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            have hobs1 : X86.step j0 s = s1 := rfl
            have hobs2 : X86.step j1 s1 = s2 := rfl
            have hobs3 : X86.step j2 s2 = s3 := rfl
            rw [hobs1, hobs2, hobs3]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
            · rfl
            · exact hrsp1
            · exact hrsp2
            · exact hrsp3
            · exact hst1_rsp
            · exact hst2_rsp
          · rw [htail_eq]; simp only [List.map_append, List.foldl_append]
            rw [← htail_eq]; exact htail_fold

private theorem c0Fetch_caller_lift {disp1 disp2 disp3 c0Base c1Base c2Base c3Base : Val} {p : Preset}
    (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (c0LinkedBytes disp1 disp2) c0Base s.mem)
    (hrip : s.rip = c0Base + BitVec.ofNat 64 off)
    (hinstr : c0InstrAt disp1 disp2 off = some i)
    (hfit : off + i.len ≤ 51) :
    c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s = some i := by
  unfold c0Fetch Lantern.Proofs.X86_64.lantern_get_previous_epoch.combinedFetch
  rw [fetchAt_of_loaded (c0LinkedBytes disp1 disp2) (c0InstrAt disp1 disp2) c0Base s off i hload hrip hinstr
    (by show off + i.len ≤ (c0LinkedBytes disp1 disp2).size; exact hfit)]

private theorem c0Fetch_c1_lift {disp1 disp2 disp3 c0Base c1Base c2Base c3Base : Val} {p : Preset}
    (hdisj01 : ∀ q, (q - c0Base).toNat < 51 → ¬((q - c1Base).toNat < 9))
    (hdisj03 : ∀ q, (q - c0Base).toNat < 51 → ¬((q - c3Base).toNat < (c3Bytes p).size)) :
    ∀ st ins, c1Fetch disp3 c1Base c3Base p st = some ins →
      c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p st = some ins := by
  intro st ins hf
  have hnc0 : ¬((st.rip - c0Base).toNat < 51) := by
    rcases c1Fetch_off_lt hf with h1 | h3
    · exact fun h0 => hdisj01 st.rip h0 h1
    · exact fun h0 => hdisj03 st.rip h0 h3
  have hc0None : fetchAt (c0LinkedBytes disp1 disp2) (c0InstrAt disp1 disp2) c0Base st = none := by
    unfold fetchAt; dsimp only
    cases hi : c0InstrAt disp1 disp2 (st.rip - c0Base).toNat with
    | none => rfl
    | some _ => exact absurd (c0InstrAt_lt hi) hnc0
  unfold c0Fetch Lantern.Proofs.X86_64.lantern_get_previous_epoch.combinedFetch
  change (match fetchAt (c0LinkedBytes disp1 disp2) (c0InstrAt disp1 disp2) c0Base st with
    | some i => some i
    | none => match c1Fetch disp3 c1Base c3Base p st with
      | some i => some i
      | none => c2Fetch c2Base st) = some ins
  rw [hc0None, hf]

private theorem c0Fetch_c2_lift {disp1 disp2 disp3 c0Base c1Base c2Base c3Base : Val} {p : Preset}
    (hdisj02 : ∀ q, (q - c0Base).toNat < 51 → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj12 : ∀ q, (q - c1Base).toNat < 9 → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj23 : ∀ q, (q - c2Base).toNat < c2Bytes.size → ¬((q - c3Base).toNat < (c3Bytes p).size)) :
    ∀ st ins, c2Fetch c2Base st = some ins →
      c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p st = some ins := by
  intro st ins hf
  have h2 := c2Fetch_off_lt hf
  have hc0None : fetchAt (c0LinkedBytes disp1 disp2) (c0InstrAt disp1 disp2) c0Base st = none := by
    unfold fetchAt; dsimp only
    cases hi : c0InstrAt disp1 disp2 (st.rip - c0Base).toNat with
    | none => rfl
    | some _ => exact absurd (c0InstrAt_lt hi) (fun h0 => hdisj02 st.rip h0 h2)
  have hc1None : c1Fetch disp3 c1Base c3Base p st = none := by
    cases h : c1Fetch disp3 c1Base c3Base p st with
    | none => rfl
    | some _ =>
      rcases c1Fetch_off_lt h with h1 | h3
      · exact absurd h2 (hdisj12 st.rip h1)
      · exact absurd h3 (hdisj23 st.rip h2)
  unfold c0Fetch Lantern.Proofs.X86_64.lantern_get_previous_epoch.combinedFetch
  change (match fetchAt (c0LinkedBytes disp1 disp2) (c0InstrAt disp1 disp2) c0Base st with
    | some i => some i
    | none => match c1Fetch disp3 c1Base c3Base p st with
      | some i => some i
      | none => c2Fetch c2Base st) = some ins
  rw [hc0None, hc1None, hf]

set_option maxHeartbeats 800000 in
private theorem gpe_trace_info {e : Env} {c0Base c1Base c2Base c3Base disp1 disp2 disp3 : Val} {p : Preset}
    {outAddr : Nat} {s f : Cpu} {tr : List (Val × Instr)}
    (hload0 : bytesLoaded (c0LinkedBytes disp1 disp2) c0Base s.mem)
    (hload1 : bytesLoaded (c1LinkedBytes disp3) c1Base s.mem)
    (hload2 : Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base s.mem)
    (hload3 : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) s.mem)
    (hvalid3 : Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base (c3Bytes p).size)
    (hdisp1_eq : c0Base + 18#64 + disp1 = c1Base)
    (hdisp2_eq : c0Base + 46#64 + disp2 = c2Base)
    (hdisp3_eq : c1Base + 9#64 + disp3 = c3Base)
    (hcanon1 : canonical c1Base = true)
    (hcanon2 : canonical c2Base = true)
    (hcanon2_10 : canonical (c2Base + 10) = true)
    (hcanon3 : canonical c3Base = true)
    (hname1 : e.calleeName c1Base = "lantern_get_current_epoch")
    (hname2 : e.calleeName c2Base = "lantern_saturating_sub")
    (hdisj01 : ∀ q, (q - c0Base).toNat < 51 → ¬((q - c1Base).toNat < 9))
    (hdisj02 : ∀ q, (q - c0Base).toNat < 51 → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj03 : ∀ q, (q - c0Base).toNat < 51 → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (hdisj12 : ∀ q, (q - c1Base).toNat < 9 → ¬((q - c2Base).toNat < c2Bytes.size))
    (hdisj13 : ∀ q, (q - c1Base).toNat < 9 → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (hdisj23 : ∀ q, (q - c2Base).toNat < c2Bytes.size → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (hlive : s.ms = none)
    (hpc : s.rip = c0Base)
    (hrsi : s.regs.get .rsi = addr outAddr)
    (hfitOut : Fits outAddr 8)
    (hrsp_ge : 48 ≤ (s.regs.get .rsp).toNat)
    (hrsp_le : (s.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstk_in : ∀ j < 56, stack e (s.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 j))
    (hstk_no_c0 : ∀ q, stack e q → ¬((q - c0Base).toNat < 51))
    (hstk_no_c1 : ∀ q, stack e q → ¬((q - c1Base).toNat < 9))
    (hstk_no_c2 : ∀ q, stack e q → ¬((q - c2Base).toNat < c2Bytes.size))
    (hstk_no_c3 : ∀ q, stack e q → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (hout_in : ∀ j < 8, stack e (addr outAddr + BitVec.ofNat 64 j))
    (hout_no_stk : ∀ j < 56, ¬Within outAddr 8 (s.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 j))
    (_hout_no_c0 : ∀ k < 51, ¬Within outAddr 8 (c0Base + BitVec.ofNat 64 k))
    (_hout_no_c1 : ∀ k < 9, ¬Within outAddr 8 (c1Base + BitVec.ofNat 64 k))
    (hout_no_c2 : ∀ k < 16, ¬Within outAddr 8 (c2Base + BitVec.ofNat 64 k))
    (_hout_no_c3 : ∀ k < 13, ¬Within outAddr 8 (c3Base + BitVec.ofNat 64 k))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrdi48_no_stk : ∀ j < 8, ¬stack e (s.regs.get .rdi + 48#64 + BitVec.ofNat 64 j))
    (hrun : Run (c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    tr.length = (if (s.mem.readSize .q (s.regs.get .rdi + 48#64) >>>
        Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) < 1#64) then 25 else 24) ∧
    dataBytes e false (observe s (tr.map Prod.snd)) =
      ((List.range 8).map (fun k => s.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
        (fun q => !decide (stack e q) && !decide (code e q)) ∧
    dataBytes e true (observe s (tr.map Prod.snd)) = [] ∧
    calls e (observe s (tr.map Prod.snd)) = ["lantern_get_current_epoch", "lantern_saturating_sub"] ∧
    (∀ x ∈ observe s (tr.map Prod.snd),
      x.1.regs.get .rsp = s.regs.get .rsp ∨
      x.1.regs.get .rsp = s.regs.get .rsp - 40#64 ∨
      x.1.regs.get .rsp = s.regs.get .rsp - 48#64) ∧
    (tr.map Prod.snd).foldl (fun cpu i => X86.step i cpu) s = f := by
  let k0 : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
  let k4 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi false), 4⟩
  let k8 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 8#64 }, 5⟩
  let k13 : Instr := ⟨.call (.rel disp1), 5⟩
  let k18 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.imm 1#64), 9⟩
  let k27 : Instr := ⟨.lea .q .rdi { base := some .rsp, disp := 8#64 }, 5⟩
  let k32 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 16#64 }, 5⟩
  let k37 : Instr := ⟨.mov .q (.reg .rdx false) (.mem { base := some .rsp }), 4⟩
  let k41 : Instr := ⟨.call (.rel disp2), 5⟩
  let k46 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
  let k50 : Instr := ⟨.ret, 1⟩
  have hlt_rsp := (s.regs.get .rsp).isLt
  have hsub40_toNat : (s.regs.get .rsp - 40#64).toNat = (s.regs.get .rsp).toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]; rfl
  have hsub48_toNat : (s.regs.get .rsp - 48#64).toNat = (s.regs.get .rsp).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
  have hsub32_toNat : (s.regs.get .rsp - 32#64).toNat = (s.regs.get .rsp).toNat - 32 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (32#64 : Val).toNat = 32 from rfl]; omega))]; rfl
  have hsub24_toNat : (s.regs.get .rsp - 24#64).toNat = (s.regs.get .rsp).toNat - 24 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (24#64 : Val).toNat = 24 from rfl]; omega))]; rfl
  have hsub40_fit : Fits (s.regs.get .rsp - 40#64).toNat 8 := by unfold Fits; rw [hsub40_toNat]; omega
  have hsub48_fit : Fits (s.regs.get .rsp - 48#64).toNat 8 := by unfold Fits; rw [hsub48_toNat]; omega
  have htmp1_fit : Fits (s.regs.get .rsp - 32#64).toNat 8 := by unfold Fits; rw [hsub32_toNat]; omega
  have htmp2_fit : Fits (s.regs.get .rsp - 24#64).toNat 8 := by unfold Fits; rw [hsub24_toNat]; omega
  have had_sub40 : addr (s.regs.get .rsp - 40#64).toNat = s.regs.get .rsp - 40#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have had_sub48 : addr (s.regs.get .rsp - 48#64).toNat = s.regs.get .rsp - 48#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have had_tmp1 : addr (s.regs.get .rsp - 32#64).toNat = s.regs.get .rsp - 32#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have had_tmp2 : addr (s.regs.get .rsp - 24#64).toNat = s.regs.get .rsp - 24#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have hstk48 : ∀ j < 48, stack e (s.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := fun j hj => by
    have heq : s.regs.get .rsp - 40#64 + BitVec.ofNat 64 j =
        s.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    rw [heq]; exact hstk_in _ (by omega)
  have hstk56 : ∀ j < 56, stack e (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := fun j hj => by
    have heq : s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j =
        s.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 j := by bv_omega
    rw [heq]; exact hstk_in _ hj
  have hstk_at_sub40 : ∀ q, Within (s.regs.get .rsp - 40#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw; rw [hsub40_toNat] at hw
    have hq : q = s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (q.toNat - ((s.regs.get .rsp).toNat - 40)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsub40_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq]; exact hstk48 _ (by omega)
  have hstk_at_sub48 : ∀ q, Within (s.regs.get .rsp - 48#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw; rw [hsub48_toNat] at hw
    have hq : q = s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (q.toNat - ((s.regs.get .rsp).toNat - 48)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsub48_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq]; exact hstk56 _ (by omega)
  have htmp1_sub : ∀ q, Within (s.regs.get .rsp - 32#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw; rw [hsub32_toNat] at hw
    have hq : q = s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 + (q.toNat - ((s.regs.get .rsp).toNat - 32))) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsub40_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq]; exact hstk48 _ (by omega)
  have htmp2_sub : ∀ q, Within (s.regs.get .rsp - 24#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw; rw [hsub24_toNat] at hw
    have hq : q = s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (16 + (q.toNat - ((s.regs.get .rsp).toNat - 24))) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsub40_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq]; exact hstk48 _ (by omega)
  have hstk_at_rsp_in : ∀ j < 8, stack e (s.regs.get .rsp + BitVec.ofNat 64 j) := fun j hj => by
    have heq : s.regs.get .rsp + BitVec.ofNat 64 j =
        s.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 (48 + j) := by bv_omega
    rw [heq]; exact hstk_in _ (by omega)
  have hstk_at_sub40_in : ∀ j < 8, stack e (s.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := fun j hj =>
    hstk48 j (by omega)
  have hstk_at_sub48_in : ∀ j < 8, stack e (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := fun j hj =>
    hstk56 j (by omega)
  have htmp1_in : ∀ j < 8, stack e (s.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := fun j hj => by
    have heq : s.regs.get .rsp - 32#64 + BitVec.ofNat 64 j =
        s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    rw [heq]; exact hstk48 _ (by omega)
  have htmp2_in : ∀ j < 8, stack e (s.regs.get .rsp - 24#64 + BitVec.ofNat 64 j) := fun j hj => by
    have heq : s.regs.get .rsp - 24#64 + BitVec.ofNat 64 j =
        s.regs.get .rsp - 40#64 + BitVec.ofNat 64 (16 + j) := by bv_omega
    rw [heq]; exact hstk48 _ (by omega)
  have hmem_pres_loads : ∀ mem : Mem,
      (∀ q, ¬stack e q → mem.read q = s.mem.read q) →
      bytesLoaded (c0LinkedBytes disp1 disp2) c0Base mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) mem := fun mem hm => by
    refine ⟨⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩, ⟨hload1.1, fun k => ⟨(hload1.2 k).1, ?_⟩⟩,
      fun k => ?_, fun j hj => ?_⟩
    · rw [hm _ (fun hs => hstk_no_c0 _ hs (by
        have hk : k.val < 51 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk))]
      exact (hload0.2 k).2
    · rw [hm _ (fun hs => hstk_no_c1 _ hs (by
        have hk : k.val < 9 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk))]
      exact (hload1.2 k).2
    · rw [hm _ (fun hs => hstk_no_c2 _ hs (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk))]
      exact hload2 k
    · rw [hm _ (fun hs => hstk_no_c3 _ hs (by
        have hj' : j < (c3Bytes p).size := hj
        have hsz : (c3Bytes p).size = 13 := c3Bytes_size p
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hj'))]
      exact hload3 j hj
  have hpc0 : s.rip = c0Base + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s = some k0 :=
    c0Fetch_caller_lift s 0 k0 hload0 hpc0 rfl (by decide)
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    let s1 := X86.step k0 s
    obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp s hlive
    change s1.ms = none at hlive1
    change s1.mem = s.mem at hmem1
    change s1.rip = s.rip + 4#64 at hrip1
    change s1.flags.df = s.flags.df at hdf1
    change s1.regs.get .rsp = s.regs.get .rsp - 40#64 at hrsp1
    change ∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g at hother1
    have hpc1 : s1.rip = c0Base + BitVec.ofNat 64 4 := by rw [hrip1, hpc0, BitVec.add_assoc]; rfl
    have hf1 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s1 = some k4 :=
      c0Fetch_caller_lift s1 4 k4 (hmem1 ▸ hload0) hpc1 rfl (by decide)
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, k0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step k4 s1
      have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hlive1]
      have hs2_eq : s2 = (s1.writeMem .q (s1.regs.get .rsp) (s1.regs.get .rsi)).setRip (s1.rip + 4#64) := by
        simp [s2, k4, X86.step, hstop1, Op.lockIllegal, wellFormed2, Operand.isMem,
          Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
      have hlive2 : s2.ms = none := by rw [hs2_eq]; exact hlive1
      have hmem2 : s2.mem = s.mem.writeN (s.regs.get .rsp - 40#64) (addr outAddr) 8 := by
        rw [hs2_eq]; simp [Cpu.writeMem, Cpu.setRip, hmem1, hrsp1, hother1 .rsi (by decide), hrsi]; rfl
      have hpc2 : s2.rip = c0Base + BitVec.ofNat 64 8 := by
        rw [hs2_eq]; simp [Cpu.setRip, hpc1, BitVec.add_assoc]
      have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp - 40#64 := by rw [hs2_eq]; exact hrsp1
      have hrdi2 : s2.regs.get .rdi = s.regs.get .rdi := by rw [hs2_eq]; exact hother1 .rdi (by decide)
      have hs2_out : ∀ q, ¬stack e q → s2.mem.read q = s.mem.read q := fun q hnq => by
        rw [hmem2, ← had_sub40]
        exact writeN_read_outside_within _ _ _ _ hsub40_fit _ (fun hw => hnq (hstk_at_sub40 q hw))
      have hloads_s2 := hmem_pres_loads s2.mem hs2_out
      have hf2 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s2 = some k8 :=
        c0Fetch_caller_lift s2 8 k8 hloads_s2.1 hpc2 rfl (by decide)
      rcases hrun2 with _ | ⟨_, hf2', hrun3⟩
      · simp [closes, k0, k4, isReturn, isCall] at hcl
      · rw [hf2] at hf2'; cases hf2'
        let s3 := X86.step k8 s2
        obtain ⟨hlive3, hmem3, hrip3, hdf3, hrsi3, hother3⟩ := step_lea_rsp .rsi 8#64 s2 hlive2
        change s3.ms = none at hlive3
        change s3.mem = s2.mem at hmem3
        change s3.rip = s2.rip + 5#64 at hrip3
        change s3.flags.df = s2.flags.df at hdf3
        change s3.regs.get .rsi = s2.regs.get .rsp + 8#64 at hrsi3
        change (∀ g, g ≠ .rsi → s3.regs.get g = s2.regs.get g) at hother3
        have hpc3 : s3.rip = c0Base + BitVec.ofNat 64 13 := by rw [hrip3, hpc2, BitVec.add_assoc]; rfl
        have hrsp3 : s3.regs.get .rsp = s.regs.get .rsp - 40#64 := (hother3 .rsp (by decide)).trans hrsp2
        have hrdi3 : s3.regs.get .rdi = s.regs.get .rdi := (hother3 .rdi (by decide)).trans hrdi2
        have hrsi3' : s3.regs.get .rsi = s.regs.get .rsp - 32#64 := by rw [hrsi3, hrsp2]; bv_omega
        have hf3 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s3 = some k13 :=
          c0Fetch_caller_lift s3 13 k13 (hmem3 ▸ hloads_s2.1) hpc3 rfl (by change 13 + 5 ≤ 51; omega)
        rcases hrun3 with _ | ⟨_, hf3', hrun4⟩
        · simp [closes, k0, k4, k8, isReturn, isCall] at hcl
        · rw [hf3] at hf3'; cases hf3'
          have hcanon_c1 : canonical (s3.rip + 5#64 + disp1) = true := by
            rw [hpc3, show c0Base + BitVec.ofNat 64 13 + 5#64 + disp1 = c0Base + 18#64 + disp1 by bv_omega,
              hdisp1_eq]; exact hcanon1
          let s4 := X86.step k13 s3
          obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsp4, hother4⟩ := step_call_rel s3 disp1 hlive3 hcanon_c1
          change s4.ms = none at hlive4
          change s4.mem = s3.mem.writeN (s3.regs.get .rsp - 8#64) (s3.rip + 5#64) 8 at hmem4
          change s4.rip = s3.rip + 5#64 + disp1 at hrip4
          change s4.flags.df = s3.flags.df at hdf4
          change s4.regs.get .rsp = s3.regs.get .rsp - 8#64 at hrsp4
          change ∀ g, g ≠ .rsp → s4.regs.get g = s3.regs.get g at hother4
          have hpc4 : s4.rip = c1Base := by
            rw [hrip4, hpc3, BitVec.add_assoc c0Base 13#64 5#64,
              show (BitVec.ofNat 64 13 + 5#64 : Val) = 18#64 from rfl, hdisp1_eq]
          have hrsp4' : s4.regs.get .rsp = s.regs.get .rsp - 48#64 := by
            rw [hrsp4, hrsp3, BitVec.sub_sub]; rfl
          have hrdi4 : s4.regs.get .rdi = s.regs.get .rdi := (hother4 .rdi (by decide)).trans hrdi3
          have hrsi4 : s4.regs.get .rsi = s.regs.get .rsp - 32#64 := (hother4 .rsi (by decide)).trans hrsi3'
          have hmem4_eq : s4.mem = s2.mem.writeN (s.regs.get .rsp - 48#64) (c0Base + 18#64) 8 := by
            rw [hmem4, hmem3, hrsp3, hpc3, BitVec.sub_sub, BitVec.add_assoc]; rfl
          have hs4_out : ∀ q, ¬stack e q → s4.mem.read q = s.mem.read q := fun q hnq => by
            rw [hmem4_eq, ← had_sub48]
            rw [writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => hnq (hstk_at_sub48 q hw))]
            exact hs2_out q hnq
          have hloads_s4 := hmem_pres_loads s4.mem hs4_out
          have hs4_slot0 : s4.mem.readSize .q (s.regs.get .rsp - 40#64) = addr outAddr := by
            rw [hmem4_eq]
            have hread : (s2.mem.writeN (s.regs.get .rsp - 48#64) (c0Base + 18#64) 8).readSize .q
                (s.regs.get .rsp - 40#64) = s2.mem.readSize .q (s.regs.get .rsp - 40#64) := by
              apply readSize_q_eq_of_bytes; intro j hj
              rw [← had_sub48]
              apply writeN_read_outside_within _ _ _ _ hsub48_fit
              intro hw; unfold Within at hw
              rw [hsub48_toNat, BitVec.toNat_add, hsub40_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
              omega
            rw [hread, hmem2]
            exact readSize_q_writeN_self _ _ _ hsub40_fit
          have hs4_ret_val : s4.mem.readSize .q (s4.regs.get .rsp) = c0Base + 18#64 := by
            rw [hrsp4', hmem4_eq]
            exact readSize_q_writeN_self _ _ _ hsub48_fit
          have hcanon_ret4 : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
            rw [hs4_ret_val]
            have hk18 : (18 : Nat) < 51 := by decide
            simpa [show c0Base + BitVec.ofNat 64 18 = c0Base + 18#64 from rfl] using (hload0.2 ⟨18, hk18⟩).1
          have hcl_c1 := hcl
          simp only [closes, k0, k4, k8, k13, isReturn, isCall, Bool.false_eq_true, ↓reduceIte] at hcl_c1
          have hdisj3_tmp1 : ∀ k < 13, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (c3Base + BitVec.ofNat 64 k) := by
            intro k hk hw
            exact hstk_no_c3 _ (htmp1_sub _ hw) (by
              rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), c3Bytes_size p]; exact hk)
          have hdisjStack_tmp1 : ∀ j < 8, ¬Within (s.regs.get .rsp - 32#64).toNat 8 (s4.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj hw; unfold Within at hw
            rw [hrsp4', BitVec.toNat_add, hsub48_toNat, hsub32_toNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
            omega
          obtain ⟨trC1, trRest1, mid1, htr4, hrunRest1, hclRest1, hmid1_live, hmid1_rip, hmid1_rsp,
              hmid1_reg, hmid1_mem, htrC1_len, htrC1_reads, htrC1_writes, htrC1_nocall, htrC1_rsp,
              htrC1_fold, hmid1_tmp1⟩ :=
            gce_trace_steps (c0Fetch_c1_lift hdisj01 hdisj03) hloads_s4.2.1 hloads_s4.2.2.2 hvalid3
              hdisp3_eq hcanon3 hdisj13 hlive4 hpc4 (by rw [hrsi4, had_tmp1]) htmp1_fit
              hdisj3_tmp1 hdisjStack_tmp1 hcanon_ret4 hrun4 hcl_c1
          have hpc_mid1 : mid1.rip = c0Base + BitVec.ofNat 64 18 := by
            rw [hmid1_rip, hs4_ret_val]
          have hrsp_mid1 : mid1.regs.get .rsp = s.regs.get .rsp - 40#64 := by
            rw [hmid1_rsp, hrsp4']; bv_omega
          have hmid1_out : ∀ q, ¬stack e q → mid1.mem.read q = s.mem.read q := fun q hnq => by
            rw [hmid1_mem q (fun hw => hnq (htmp1_sub q hw)), hs4_out q hnq]
          have hloads_mid1 := hmem_pres_loads mid1.mem hmid1_out
          have hmid1_slot0 : mid1.mem.readSize .q (s.regs.get .rsp - 40#64) = addr outAddr := by
            rw [← hs4_slot0]
            apply readSize_q_eq_of_bytes; intro j hj
            apply hmid1_mem
            intro hw; unfold Within at hw
            rw [hsub32_toNat, BitVec.toNat_add, hsub40_toNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
            omega
          have hs4_read_rdi48 : s4.mem.readSize .q (s4.regs.get .rdi + 48#64) =
              s.mem.readSize .q (s.regs.get .rdi + 48#64) := by
            rw [hrdi4]
            apply readSize_q_eq_of_bytes; intro j hj
            exact hs4_out _ (hrdi48_no_stk j hj)
          have hmid1_tmp1' : mid1.mem.readSize .q (s.regs.get .rsp - 32#64) =
              s.mem.readSize .q (s.regs.get .rdi + 48#64) >>>
                Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) := by
            rw [had_tmp1] at hmid1_tmp1
            rw [← hs4_read_rdi48]
            exact hmid1_tmp1
          -- Step k18: movq $1, 16(%rsp)
          have hf_mid1 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p mid1 = some k18 :=
            c0Fetch_caller_lift mid1 18 k18 hloads_mid1.1 hpc_mid1 rfl (by decide)
          rcases hrunRest1 with _ | ⟨_, hfk18, hrun5⟩
          · simp [closes] at hclRest1
          · rw [hf_mid1] at hfk18; cases hfk18
            let s5 := X86.step k18 mid1
            have hstop_mid1 : mid1.stopped = false := by simp [Cpu.stopped, hmid1_live]
            have hs5_eq : s5 = (mid1.writeMem .q (mid1.regs.get .rsp + 16#64) 1#64).setRip (mid1.rip + 9#64) := by
              simp [s5, k18, X86.step, hstop_mid1, Op.lockIllegal, wellFormed2, Operand.isMem,
                Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand]
            have hlive5 : s5.ms = none := by rw [hs5_eq]; exact hmid1_live
            have hrip5 : s5.rip = c0Base + BitVec.ofNat 64 27 := by
              rw [hs5_eq, Cpu.setRip_rip, hpc_mid1, BitVec.add_assoc]; rfl
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp - 40#64 := by
              rw [hs5_eq]; exact hrsp_mid1
            have hmem5_eq : s5.mem = mid1.mem.writeN (s.regs.get .rsp - 24#64) 1#64 8 := by
              rw [hs5_eq]; simp [Cpu.writeMem, Cpu.setRip, hrsp_mid1, bv64_sub_40_add_16]; rfl
            have hs5_out : ∀ q, ¬stack e q → s5.mem.read q = s.mem.read q := fun q hnq => by
              rw [hmem5_eq, ← had_tmp2, writeN_read_outside_within _ _ _ _ htmp2_fit _ (fun hw => hnq (htmp2_sub q hw))]
              exact hmid1_out q hnq
            have hs5_slot0 : s5.mem.readSize .q (s.regs.get .rsp - 40#64) = addr outAddr := by
              rw [← hmid1_slot0, hmem5_eq]
              apply readSize_q_eq_of_bytes; intro j hj
              rw [← had_tmp2]
              apply writeN_read_outside_within _ _ _ _ htmp2_fit
              intro hw; unfold Within at hw
              rw [hsub24_toNat, BitVec.toNat_add, hsub40_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
              omega
            have hloads_s5 := hmem_pres_loads s5.mem hs5_out
            -- Step k27: leaq 8(%rsp), %rdi
            have hf5 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s5 = some k27 :=
              c0Fetch_caller_lift s5 27 k27 hloads_s5.1 hrip5 rfl (by decide)
            rcases hrun5 with _ | ⟨_, hf5', hrun6⟩
            · simp [closes, k18, isReturn, isCall] at hclRest1
            · rw [hf5] at hf5'; cases hf5'
              let s6 := X86.step k27 s5
              obtain ⟨hlive6, hmem6, hrip6, hdf6, hrdi6, hother6⟩ := step_lea_rsp .rdi 8#64 s5 hlive5
              change s6.ms = none at hlive6
              change s6.mem = s5.mem at hmem6
              change s6.rip = s5.rip + 5#64 at hrip6
              change s6.regs.get .rdi = s5.regs.get .rsp + 8#64 at hrdi6
              change ∀ g, g ≠ .rdi → s6.regs.get g = s5.regs.get g at hother6
              have hrip6' : s6.rip = c0Base + BitVec.ofNat 64 32 := by
                rw [hrip6, hrip5, BitVec.add_assoc]; rfl
              have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp - 40#64 := (hother6 .rsp (by decide)).trans hrsp5
              have hrdi6' : s6.regs.get .rdi = s.regs.get .rsp - 32#64 := by rw [hrdi6, hrsp5]; bv_omega
              -- Step k32: leaq 16(%rsp), %rsi
              have hf6 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s6 = some k32 :=
                c0Fetch_caller_lift s6 32 k32 (hmem6 ▸ hloads_s5.1) hrip6' rfl (by decide)
              rcases hrun6 with _ | ⟨_, hf6', hrun7⟩
              · simp [closes, k18, k27, isReturn, isCall] at hclRest1
              · rw [hf6] at hf6'; cases hf6'
                let s7 := X86.step k32 s6
                obtain ⟨hlive7, hmem7, hrip7, hdf7, hrsi7, hother7⟩ := step_lea_rsp .rsi 16#64 s6 hlive6
                change s7.ms = none at hlive7
                change s7.mem = s6.mem at hmem7
                change s7.rip = s6.rip + 5#64 at hrip7
                change s7.regs.get .rsi = s6.regs.get .rsp + 16#64 at hrsi7
                change ∀ g, g ≠ .rsi → s7.regs.get g = s6.regs.get g at hother7
                have hrip7' : s7.rip = c0Base + BitVec.ofNat 64 37 := by
                  rw [hrip7, hrip6', BitVec.add_assoc]; rfl
                have hrsp7 : s7.regs.get .rsp = s.regs.get .rsp - 40#64 := (hother7 .rsp (by decide)).trans hrsp6
                have hrdi7 : s7.regs.get .rdi = s.regs.get .rsp - 32#64 := (hother7 .rdi (by decide)).trans hrdi6'
                have hrsi7' : s7.regs.get .rsi = s.regs.get .rsp - 24#64 := by rw [hrsi7, hrsp6, bv64_sub_40_add_16]
                -- Step k37: movq (%rsp), %rdx
                have hf7 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s7 = some k37 :=
                  c0Fetch_caller_lift s7 37 k37 (hmem7 ▸ hmem6 ▸ hloads_s5.1) hrip7' rfl (by change 37 + 4 ≤ 51; omega)
                rcases hrun7 with _ | ⟨_, hf7', hrun8⟩
                · simp [closes, k18, k27, k32, isReturn, isCall] at hclRest1
                · rw [hf7] at hf7'; cases hf7'
                  let s8 := X86.step k37 s7
                  have hstop7 : s7.stopped = false := by simp [Cpu.stopped, hlive7]
                  have hs8_eq : s8 = (s7.setReg .q .rdx (s7.mem.readSize .q (s7.regs.get .rsp))).setRip (s7.rip + 4#64) := by
                    simp [s8, k37, X86.step, hstop7, Op.lockIllegal, wellFormed2, Operand.isMem,
                      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
                  have hlive8 : s8.ms = none := by rw [hs8_eq]; exact hlive7
                  have hmem8 : s8.mem = s5.mem := by rw [hs8_eq]; exact hmem7.trans hmem6
                  have hrip8 : s8.rip = c0Base + BitVec.ofNat 64 41 := by
                    rw [hs8_eq, Cpu.setRip_rip, hrip7', BitVec.add_assoc]; rfl
                  have hrsp8 : s8.regs.get .rsp = s.regs.get .rsp - 40#64 := by
                    rw [hs8_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hrsp7
                  have hrdi8 : s8.regs.get .rdi = s.regs.get .rsp - 32#64 := by
                    rw [hs8_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hrdi7
                  have hrsi8 : s8.regs.get .rsi = s.regs.get .rsp - 24#64 := by
                    rw [hs8_eq, Cpu.setRip_regs, setReg_q_ne _ _ _ _ (by decide)]; exact hrsi7'
                  have hrdx8 : s8.regs.get .rdx = addr outAddr := by
                    rw [hs8_eq, Cpu.setRip_regs, setReg_q_same, hmem7, hmem6, hrsp7]; exact hs5_slot0
                  -- Step k41: callq disp2
                  have hf8 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s8 = some k41 :=
                    c0Fetch_caller_lift s8 41 k41 (hmem8 ▸ hloads_s5.1) hrip8 rfl (by change 41 + 5 ≤ 51; omega)
                  rcases hrun8 with _ | ⟨_, hf8', hrun9⟩
                  · simp [closes, k18, k27, k32, k37, isReturn, isCall] at hclRest1
                  · rw [hf8] at hf8'; cases hf8'
                    have hcanon_c2 : canonical (s8.rip + 5#64 + disp2) = true := by
                      rw [hrip8, BitVec.add_assoc c0Base 41#64 5#64,
                        show (BitVec.ofNat 64 41 + 5#64 : Val) = 46#64 from rfl, hdisp2_eq]; exact hcanon2
                    let s9 := X86.step k41 s8
                    obtain ⟨hlive9, hmem9, hrip9, hdf9, hrsp9, hother9⟩ := step_call_rel s8 disp2 hlive8 hcanon_c2
                    change s9.ms = none at hlive9
                    change s9.mem = s8.mem.writeN (s8.regs.get .rsp - 8#64) (s8.rip + 5#64) 8 at hmem9
                    change s9.rip = s8.rip + 5#64 + disp2 at hrip9
                    change s9.regs.get .rsp = s8.regs.get .rsp - 8#64 at hrsp9
                    change ∀ g, g ≠ .rsp → s9.regs.get g = s8.regs.get g at hother9
                    have hpc9 : s9.rip = c2Base := by
                      rw [hrip9, hrip8, BitVec.add_assoc c0Base 41#64 5#64,
                        show (BitVec.ofNat 64 41 + 5#64 : Val) = 46#64 from rfl, hdisp2_eq]
                    have hrsp9' : s9.regs.get .rsp = s.regs.get .rsp - 48#64 := by
                      rw [hrsp9, hrsp8, bv64_sub_40_sub_8]
                    have hrdi9 : s9.regs.get .rdi = s.regs.get .rsp - 32#64 := (hother9 .rdi (by decide)).trans hrdi8
                    have hrsi9 : s9.regs.get .rsi = s.regs.get .rsp - 24#64 := (hother9 .rsi (by decide)).trans hrsi8
                    have hrdx9 : s9.regs.get .rdx = addr outAddr := (hother9 .rdx (by decide)).trans hrdx8
                    have hmem9_eq : s9.mem = s5.mem.writeN (s.regs.get .rsp - 48#64) (c0Base + 46#64) 8 := by
                      rw [hmem9, hmem8, hrsp8, hrip8, bv64_sub_40_sub_8, BitVec.add_assoc]; rfl
                    have hs9_out : ∀ q, ¬stack e q → s9.mem.read q = s.mem.read q := fun q hnq => by
                      rw [hmem9_eq, ← had_sub48,
                        writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => hnq (hstk_at_sub48 q hw))]
                      exact hs5_out q hnq
                    have hloads_s9 := hmem_pres_loads s9.mem hs9_out
                    have hs9_ret_val : s9.mem.readSize .q (s9.regs.get .rsp) = c0Base + 46#64 := by
                      rw [hrsp9', hmem9_eq]; exact readSize_q_writeN_self _ _ _ hsub48_fit
                    have hcanon_ret9 : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
                      rw [hs9_ret_val]
                      have hk46 : (46 : Nat) < 51 := by decide
                      simpa [show c0Base + BitVec.ofNat 64 46 = c0Base + 46#64 from rfl] using (hload0.2 ⟨46, hk46⟩).1
                    have hcl_c2 := hclRest1
                    simp only [closes, k18, k27, k32, k37, k41, isReturn, isCall, Bool.false_eq_true, ↓reduceIte] at hcl_c2
                    have hs9_rdi_read : s9.mem.readSize .q (s9.regs.get .rdi) = mid1.mem.readSize .q (s.regs.get .rsp - 32#64) := by
                      rw [hrdi9]; apply readSize_q_eq_of_bytes; intro j hj
                      rw [hmem9_eq, ← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
                        unfold Within at hw
                        rw [hsub48_toNat, BitVec.toNat_add, hsub32_toNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                        omega)]
                      rw [hmem5_eq, ← had_tmp2, writeN_read_outside_within _ _ _ _ htmp2_fit _ (fun hw => by
                        unfold Within at hw
                        rw [hsub24_toNat, BitVec.toNat_add, hsub32_toNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                        omega)]
                    have hs9_rsi_read : s9.mem.readSize .q (s9.regs.get .rsi) = 1#64 := by
                      rw [hrsi9]
                      have h5 : s5.mem.readSize .q (s.regs.get .rsp - 24#64) = 1#64 := by
                        rw [hmem5_eq]; exact readSize_q_writeN_self _ _ _ htmp2_fit
                      rw [← h5]; apply readSize_q_eq_of_bytes; intro j hj
                      rw [hmem9_eq, ← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
                        unfold Within at hw
                        rw [hsub48_toNat, BitVec.toNat_add, hsub24_toNat, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                        omega)]
                    obtain ⟨trC2, trRest2, mid2, htr9, hrunRest2, hclRest2, hmid2_live, hmid2_rip, hmid2_rsp,
                        hmid2_mem, htrC2_len, htrC2_reads, htrC2_writes, htrC2_nocall, htrC2_rsp, htrC2_fold⟩ :=
                      ssub_trace_steps (c0Fetch_c2_lift hdisj02 hdisj12 hdisj23) hloads_s9.2.2.1
                        hfitOut (fun k hk hw => hout_no_c2 k hk hw)
                        (fun j hj hw => by
                          rw [hrsp9', bv64_sub_48_eq_add8_sub56] at hw
                          exact hout_no_stk j (by omega) hw)
                        hcanon2_10 hcanon_ret9 hlive9 hpc9 hrdx9 hrun9 hcl_c2
                    have hpc_mid2 : mid2.rip = c0Base + BitVec.ofNat 64 46 := by
                      rw [hmid2_rip, hs9_ret_val]
                    have hrsp_mid2 : mid2.regs.get .rsp = s.regs.get .rsp - 40#64 := by
                      rw [hmid2_rsp, hrsp9']
                      exact bv64_sub_48_add_8 (s.regs.get .rsp)
                    have hmid2_out : ∀ q, ¬stack e q → mid2.mem.read q = s.mem.read q := fun q hnq => by
                      rw [hmid2_mem q (fun hw => hnq (by
                        unfold Within at hw
                        have hfq := hfitOut
                        have heq : q = addr outAddr + BitVec.ofNat 64 (q.toNat - outAddr) := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_add, addr_toNat_of_lt (by unfold Fits at hfq; omega),
                            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hfq; omega)]
                          omega
                        rw [heq]; exact hout_in _ (by omega))), hs9_out q hnq]
                    have hloads_mid2 := hmem_pres_loads mid2.mem hmid2_out
                    -- Step k46: addq $40, %rsp
                    have hf_mid2 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p mid2 = some k46 :=
                      c0Fetch_caller_lift mid2 46 k46 hloads_mid2.1 hpc_mid2 rfl (by decide)
                    rcases hrunRest2 with _ | ⟨_, hfk46, hrun10⟩
                    · simp [closes] at hclRest2
                    · rw [hf_mid2] at hfk46; cases hfk46
                      let s10 := X86.step k46 mid2
                      obtain ⟨hlive10, hmem10, hrip10, hdf10, hrsp10, hother10⟩ := step_add_rsp mid2 hmid2_live
                      change s10.ms = none at hlive10
                      change s10.mem = mid2.mem at hmem10
                      change s10.rip = mid2.rip + 4#64 at hrip10
                      change s10.regs.get .rsp = mid2.regs.get .rsp + 40#64 at hrsp10
                      change ∀ g, g ≠ .rsp → s10.regs.get g = mid2.regs.get g at hother10
                      have hrip10' : s10.rip = c0Base + BitVec.ofNat 64 50 := by
                        rw [hrip10, hpc_mid2, BitVec.add_assoc]; rfl
                      have hrsp10' : s10.regs.get .rsp = s.regs.get .rsp := by
                        rw [hrsp10, hrsp_mid2, bv64_sub_40_add_40]
                      have hcanon_ret10 : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
                        rw [hmem10, hrsp10']
                        have hread : mid2.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
                          apply readSize_q_eq_of_bytes; intro j hj
                          have hns_out : ¬Within outAddr 8 (s.regs.get .rsp + BitVec.ofNat 64 j) := by
                            rw [bv64_rsp_add_eq (s.regs.get .rsp) j]; exact hout_no_stk (48 + j) (by omega)
                          rw [hmid2_mem _ hns_out]
                          rw [hmem9_eq, ← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
                            unfold Within at hw
                            rw [hsub48_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                            omega)]
                          rw [hmem5_eq, ← had_tmp2, writeN_read_outside_within _ _ _ _ htmp2_fit _ (fun hw => by
                            unfold Within at hw
                            rw [hsub24_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                            omega)]
                          rw [hmid1_mem _ (fun hw => by
                            unfold Within at hw
                            rw [hsub32_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                            omega)]
                          rw [hmem4_eq, ← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
                            unfold Within at hw
                            rw [hsub48_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                            omega)]
                          rw [hmem2, ← had_sub40, writeN_read_outside_within _ _ _ _ hsub40_fit _ (fun hw => by
                            unfold Within at hw
                            rw [hsub40_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
                            omega)]
                        rw [hread]; exact hcanonRet
                      -- Step k50: retq
                      have hf10 : c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base p s10 = some k50 :=
                        c0Fetch_caller_lift s10 50 k50 (hmem10 ▸ hloads_mid2.1) hrip10' rfl (by decide)
                      rcases hrun10 with _ | ⟨_, hf10', hrun11⟩
                      · simp [closes, k46, isReturn, isCall] at hclRest2
                      · rw [hf10] at hf10'; cases hf10'
                        have hdone := hclRest2
                        simp only [closes, k46, isReturn, isCall, Bool.false_eq_true, ↓reduceIte] at hdone
                        cases hrun11 with
                        | step hlive_done hf_done hrun_done =>
                          exfalso; simp at hdone
                        | nil =>
                          let s11 := X86.step k50 s10
                          have hs11_live : s11.ms = none := (step_ret s10 hlive10 hcanon_ret10).1
                          rw [htr4, htr9]
                          let trFull : List (Val × Instr) :=
                            [(s.rip, k0), (s1.rip, k4), (s2.rip, k8), (s3.rip, k13)] ++
                              trC1 ++ [(mid1.rip, k18), (s5.rip, k27), (s6.rip, k32), (s7.rip, k37), (s8.rip, k41)] ++
                              trC2 ++ [(mid2.rip, k46), (s10.rip, k50)]
                          have htr_full_eq : ((s.rip, k0) :: (s1.rip, k4) :: (s2.rip, k8) :: (s3.rip, k13) ::
                              (trC1 ++ (mid1.rip, k18) :: (s5.rip, k27) :: (s6.rip, k32) :: (s7.rip, k37) :: (s8.rip, k41) ::
                                (trC2 ++ [(mid2.rip, k46), (s10.rip, k50)]))) = trFull := by
                            dsimp only [trFull]
                            simp only [List.cons_append, List.nil_append, List.append_assoc]
                          rw [htr_full_eq]
                          let obsPre : List (Cpu × Instr) := [(s, k0), (s1, k4), (s2, k8), (s3, k13)]
                          let obsC1 : List (Cpu × Instr) := observe s4 (trC1.map Prod.snd)
                          let obsMid : List (Cpu × Instr) := [(mid1, k18), (s5, k27), (s6, k32), (s7, k37), (s8, k41)]
                          let obsC2 : List (Cpu × Instr) := observe s9 (trC2.map Prod.snd)
                          let obsPost : List (Cpu × Instr) := [(mid2, k46), (s10, k50)]
                          have hobs_eq : observe s (trFull.map Prod.snd) =
                              obsPre ++ obsC1 ++ obsMid ++ obsC2 ++ obsPost := by
                            have h1 : X86.step k0 s = s1 := rfl
                            have h2 : X86.step k4 s1 = s2 := rfl
                            have h3 : X86.step k8 s2 = s3 := rfl
                            have h4 : X86.step k13 s3 = s4 := rfl
                            have h5 : X86.step k18 mid1 = s5 := rfl
                            have h6 : X86.step k27 s5 = s6 := rfl
                            have h7 : X86.step k32 s6 = s7 := rfl
                            have h8 : X86.step k37 s7 = s8 := rfl
                            have h9 : X86.step k41 s8 = s9 := rfl
                            have h10 : X86.step k46 mid2 = s10 := rfl
                            dsimp only [trFull]
                            simp only [List.map_append, List.map_cons, List.map_nil]
                            rw [observe_append, observe_append, observe_append, observe_append]
                            simp only [observe, List.foldl_append, List.foldl, h1, h2, h3, h4, htrC1_fold,
                              h5, h6, h7, h8, h9, htrC2_fold, h10]
                            rfl
                          have hfold_full : (trFull.map Prod.snd).foldl (fun cpu i => X86.step i cpu) s = s11 := by
                            have h1 : X86.step k0 s = s1 := rfl
                            have h2 : X86.step k4 s1 = s2 := rfl
                            have h3 : X86.step k8 s2 = s3 := rfl
                            have h4 : X86.step k13 s3 = s4 := rfl
                            have h5 : X86.step k18 mid1 = s5 := rfl
                            have h6 : X86.step k27 s5 = s6 := rfl
                            have h7 : X86.step k32 s6 = s7 := rfl
                            have h8 : X86.step k37 s7 = s8 := rfl
                            have h9 : X86.step k41 s8 = s9 := rfl
                            have h10 : X86.step k46 mid2 = s10 := rfl
                            dsimp only [trFull]
                            simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl,
                              h1, h2, h3, h4, htrC1_fold, h5, h6, h7, h8, h9, htrC2_fold, h10]
                            rfl
                          refine ⟨hs11_live, ?_, ?_, ?_, ?_, ?_, hfold_full⟩
                          · dsimp only [trFull]
                            rw [List.length_append, List.length_append, List.length_append, List.length_append]
                            simp only [List.length_cons, List.length_nil]
                            rw [htrC1_len, htrC2_len, hs9_rdi_read, hs9_rsi_read, hmid1_tmp1']
                            by_cases hif : (s.mem.readSize .q (s.regs.get .rdi + 48#64) >>>
                                Flags.shiftCount .q (if p = .mainnet then 5#8 else 3#8) < 1#64) <;> simp [hif]
                          · have hpre_acc : accessList obsPre =
                                [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s3.regs.get .rsp - 8#64, 8⟩] := by
                              simp [obsPre, accessList, accessOf, k0, k4, k8, k13, dataAccesses, operandAccess, Ea.addr, Ea.offset]
                            have hmid_acc : accessList obsMid =
                                [⟨true, mid1.regs.get .rsp + 16#64, 8⟩, ⟨false, s7.regs.get .rsp, 8⟩,
                                 ⟨true, s8.regs.get .rsp - 8#64, 8⟩] := by
                              simp [obsMid, accessList, accessOf, k18, k27, k32, k37, k41, dataAccesses, operandAccess, Ea.addr, Ea.offset]
                            have hpost_acc : accessList obsPost = [⟨false, s10.regs.get .rsp, 8⟩] := by
                              simp [obsPost, accessList, accessOf, k46, k50, dataAccesses, operandAccess, Ea.addr, Ea.offset]
                            have hpre_r : dataBytes e false obsPre = [] := by
                              unfold dataBytes; rw [hpre_acc]; rfl
                            have hmid_r : dataBytes e false obsMid = [] := by
                              have hflt : (accessList obsMid).filter (·.write == false) = [⟨false, s7.regs.get .rsp, 8⟩] := by
                                rw [hmid_acc]; rfl
                              unfold dataBytes; rw [hflt]
                              apply filter_stack_addresses_nil
                              intro d hd j hj
                              simp only [List.mem_singleton] at hd; subst hd
                              rw [hrsp7]; exact hstk_at_sub40_in j hj
                            have hpost_r : dataBytes e false obsPost = [] := by
                              have hflt : (accessList obsPost).filter (·.write == false) = [⟨false, s10.regs.get .rsp, 8⟩] := by
                                rw [hpost_acc]; rfl
                              unfold dataBytes; rw [hflt]
                              apply filter_stack_addresses_nil
                              intro d hd j hj
                              simp only [List.mem_singleton] at hd; subst hd
                              rw [hrsp10']; exact hstk_at_rsp_in j hj
                            have hc1_r : dataBytes e false obsC1 =
                                ((List.range 8).map (fun k => s.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)).filter
                                  (fun q => !decide (stack e q) && !decide (code e q)) := by
                              unfold dataBytes; rw [htrC1_reads]
                              have hrsp_nil : (([⟨false, s4.regs.get .rsp, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
                                  (fun q => !decide (stack e q) && !decide (code e q)) = [] :=
                                filter_stack_addresses_nil e _ fun d hd j hj => by
                                  simp only [List.mem_singleton] at hd; subst hd
                                  rw [hrsp4']; exact hstk_at_sub48_in j hj
                              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
                              have hnil' : (DataAccess.addresses ⟨false, s4.regs.get .rsp, 8⟩).filter
                                  (fun q => !decide (stack e q) && !decide (code e q)) = [] := by
                                simpa using hrsp_nil
                              rw [hnil', List.append_nil, hrdi4]; rfl
                            have hc2_r : dataBytes e false obsC2 = [] := by
                              unfold dataBytes; rw [htrC2_reads]
                              apply filter_stack_addresses_nil
                              intro d hd j hj
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                              rcases hd with rfl | rfl | rfl
                              · rw [hrdi9]; exact htmp1_in j hj
                              · rw [hrsi9]; exact htmp2_in j hj
                              · rw [hrsp9']; exact hstk_at_sub48_in j hj
                            rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
                              hpre_r, hc1_r, hmid_r, hc2_r, hpost_r]
                            simp
                          · have hpre_acc : accessList obsPre =
                                [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s3.regs.get .rsp - 8#64, 8⟩] := by
                              simp [obsPre, accessList, accessOf, k0, k4, k8, k13, dataAccesses, operandAccess, Ea.addr, Ea.offset]
                            have hmid_acc : accessList obsMid =
                                [⟨true, mid1.regs.get .rsp + 16#64, 8⟩, ⟨false, s7.regs.get .rsp, 8⟩,
                                 ⟨true, s8.regs.get .rsp - 8#64, 8⟩] := by
                              simp [obsMid, accessList, accessOf, k18, k27, k32, k37, k41, dataAccesses, operandAccess, Ea.addr, Ea.offset]
                            have hpost_acc : accessList obsPost = [⟨false, s10.regs.get .rsp, 8⟩] := by
                              simp [obsPost, accessList, accessOf, k46, k50, dataAccesses, operandAccess, Ea.addr, Ea.offset]
                            have hpre_w : dataBytes e true obsPre = [] := by
                              have hflt : (accessList obsPre).filter (·.write == true) =
                                  [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s3.regs.get .rsp - 8#64, 8⟩] := by rw [hpre_acc]; rfl
                              unfold dataBytes; rw [hflt]
                              apply filter_stack_addresses_nil; intro d hd j hj
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                              rcases hd with rfl | rfl
                              · rw [hrsp1]; exact hstk_at_sub40_in j hj
                              · rw [hrsp3, bv64_sub_40_sub_8]
                                exact hstk_at_sub48_in j hj
                            have hc1_w : dataBytes e true obsC1 = [] := by
                              unfold dataBytes; rw [htrC1_writes]
                              apply filter_stack_addresses_nil; intro d hd j hj
                              simp only [List.mem_singleton] at hd; subst hd
                              rw [hrsi4]; exact htmp1_in j hj
                            have hmid_w : dataBytes e true obsMid = [] := by
                              have hflt : (accessList obsMid).filter (·.write == true) =
                                  [⟨true, mid1.regs.get .rsp + 16#64, 8⟩, ⟨true, s8.regs.get .rsp - 8#64, 8⟩] := by
                                rw [hmid_acc]; rfl
                              unfold dataBytes; rw [hflt]
                              apply filter_stack_addresses_nil; intro d hd j hj
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                              rcases hd with rfl | rfl
                              · rw [hrsp_mid1, bv64_sub_40_add_16]
                                exact htmp2_in j hj
                              · rw [hrsp8, bv64_sub_40_sub_8]
                                exact hstk_at_sub48_in j hj
                            have hc2_w : dataBytes e true obsC2 = [] := by
                              unfold dataBytes; rw [htrC2_writes]
                              apply filter_stack_addresses_nil; intro d hd j hj
                              simp only [List.mem_singleton] at hd; subst hd
                              rw [hrdx9]
                              exact hout_in j hj
                            have hpost_w : dataBytes e true obsPost = [] := by
                              have hflt : (accessList obsPost).filter (·.write == true) = [] := by rw [hpost_acc]; rfl
                              unfold dataBytes; rw [hflt]; rfl
                            rw [hobs_eq, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
                              hpre_w, hc1_w, hmid_w, hc2_w, hpost_w]
                            simp
                          · rw [hobs_eq, calls_append, calls_append, calls_append, calls_append]
                            have hc1_nil : calls e obsC1 = [] := calls_eq_nil_of_no_call e _ htrC1_nocall
                            have hc2_nil : calls e obsC2 = [] := calls_eq_nil_of_no_call e _ htrC2_nocall
                            have hpost_nil : calls e obsPost = [] := by simp [obsPost, calls, callName]
                            have hpre_c : calls e obsPre = ["lantern_get_current_epoch"] := by
                              simp only [obsPre, calls, List.filterMap_cons, List.filterMap_nil, callName]
                              change [e.calleeName (s3.rip + BitVec.ofNat 64 5 + disp1)] = _
                              rw [hpc3, BitVec.add_assoc c0Base (BitVec.ofNat 64 13) (BitVec.ofNat 64 5), show (BitVec.ofNat 64 13 + BitVec.ofNat 64 5 : Val) = 18#64 from rfl, hdisp1_eq, hname1]
                            have hmid_c : calls e obsMid = ["lantern_saturating_sub"] := by
                              simp only [obsMid, calls, List.filterMap_cons, List.filterMap_nil, callName]
                              change [e.calleeName (s8.rip + BitVec.ofNat 64 5 + disp2)] = _
                              rw [hrip8, BitVec.add_assoc c0Base 41#64 5#64, show (BitVec.ofNat 64 41 + 5#64 : Val) = 46#64 from rfl, hdisp2_eq, hname2]
                            rw [hpre_c, hc1_nil, hmid_c, hc2_nil, hpost_nil]; rfl
                          · intro x hx
                            rw [hobs_eq] at hx
                            simp only [List.mem_append] at hx
                            rcases hx with (((hx | hx) | hx) | hx) | hx
                            · simp only [obsPre, List.mem_cons, List.not_mem_nil, or_false] at hx
                              rcases hx with rfl | rfl | rfl | rfl
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inl hrsp1)
                              · exact Or.inr (Or.inl hrsp2)
                              · exact Or.inr (Or.inl hrsp3)
                            · rw [htrC1_rsp x hx, hrsp4']; exact Or.inr (Or.inr rfl)
                            · simp only [obsMid, List.mem_cons, List.not_mem_nil, or_false] at hx
                              rcases hx with rfl | rfl | rfl | rfl | rfl
                              · exact Or.inr (Or.inl hrsp_mid1)
                              · exact Or.inr (Or.inl hrsp5)
                              · exact Or.inr (Or.inl hrsp6)
                              · exact Or.inr (Or.inl hrsp7)
                              · exact Or.inr (Or.inl hrsp8)
                            · rw [htrC2_rsp x hx, hrsp9']; exact Or.inr (Or.inr rfl)
                            · simp only [obsPost, List.mem_cons, List.not_mem_nil, or_false] at hx
                              rcases hx with rfl | rfl
                              · exact Or.inr (Or.inl hrsp_mid2)
                              · exact Or.inl hrsp10'

/-! ### Top-Level Caller Proof (`eval_fn`) -/

private theorem closes_cons_plain {d : Nat} {pc : Val} {ins : Instr} {rest : List (Val × Instr)}
    (hnr : isReturn ins = false) (hnc : isCall ins = false) :
    closes d ((pc, ins) :: rest) = closes d rest := by
  simp [closes, hnr, hnc]

private theorem bv64_sub_add_eq (r : Val) (a b : Nat) (ha : a ≤ 96) :
    r - BitVec.ofNat 64 a + BitVec.ofNat 64 b = r - 96#64 + BitVec.ofNat 64 (96 - a + b) := by
  have hlt : 96 - a + b = (96 - a) + b := rfl
  bv_omega

private theorem readLE_eq_of_bytes (m1 m2 : Memory) (a n : Nat)
    (h : ∀ j < n, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a n = readLE m2 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold readLE byteAt
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 2
    exact ih (a + 1) (fun j hj => by have := h (1 + j) (by omega); simpa [Nat.add_assoc] using this)

private theorem run_append {f : Cpu → Option Instr} :
    ∀ {a b c : Cpu} {t1 t2 : List (Val × Instr)},
      Run f a t1 b → Run f b t2 c → Run f a (t1 ++ t2) c
  | _, _, _, [], _, .nil _, h2 => h2
  | _, _, _, _ :: _, _, .step hl hf hrest, h2 => .step hl hf (run_append hrest h2)

set_option maxHeartbeats 1200000 in
private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) :
    ∃ (f : Cpu) (trace : List (Val × Instr)),
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length ≤ stepBound m a ∧
      HoldsU64 f.mem.read a.out (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) ∧
      (∀ q, ¬Within a.out 8 q → ¬stack e q → f.mem.read q = m q) ∧
      f.regs.get .rax = addr Status.OK ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        (((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)) ++
         ((List.range 8).map (fun k => e.cpu.regs.get .rdi + finDisp a.preset + BitVec.ofNat 64 k))).filter
          (fun q => !decide (stack e q) && !decide (code e q)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun q => !decide (stack e q) && !decide (code e q)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) =
        ["lantern_get_previous_epoch", "lantern_get_current_epoch", "lantern_saturating_sub"] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 104 ∧
      trace.length = 13 + (if (e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 48#64) >>>
          Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) < 1#64) then 25 else 24) := by
  rcases hCalleePreset with
    ⟨htext, hentryOff, hvalid, c0Base, c1Base, c2Base, c3Base,
     hdisp0_s, hdisp1_s, hdisp2_s, hdisp3_s,
     hcanon0, hcanon1, hcanon2, hcanon2_10, hcanon3,
     hbound0, hbound1, hbound2, hvalid3,
     hC0Name, hC1Name, hC2Name, hC3Name,
     hc0Perm, hc1Perm, hc2Perm, hc3Perm,
     hdisjBase0, hdisjBase1, hdisjBase2, hdisjBase3,
     hdisj01, hdisj02, hdisj03, hdisj12, hdisj13, hdisj23,
     hfetch_eq, hloaded_eq⟩
  let disp0 := c0Base - (e.base + 23#64)
  let disp1 := c1Base - (c0Base + 18#64)
  let disp2 := c2Base - (c0Base + 46#64)
  let disp3 := c3Base - (c1Base + 9#64)
  have hdisp0_eq : e.base + 23#64 + disp0 = c0Base := bv64_add_sub_cancel' _ _
  have hdisp1_eq : c0Base + 18#64 + disp1 = c1Base := bv64_add_sub_cancel' _ _
  have hdisp2_eq : c0Base + 46#64 + disp2 = c2Base := bv64_add_sub_cancel' _ _
  have hdisp3_eq : c1Base + 9#64 + disp3 = c3Base := bv64_add_sub_cancel' _ _
  have hLoaded0 := hBaseAdm.loaded
  rw [hloaded_eq] at hLoaded0
  rcases hLoaded0 with ⟨hload0, hload_c0, hload_c1, hload_c3, hload_c2⟩
  have hb104 : e.bound = 104 := by rw [hbound]; rfl
  have hsf := hBaseAdm.stackFits
  rw [hb104] at hsf
  have hrsp0_ge : 96 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by omega
  have hstackIn : ∀ j < 104, stack e (e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow
    rw [hb104]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 104 = e.cpu.regs.get .rsp - 96#64 := by bv_omega
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  have hsub40_toNat : (e.cpu.regs.get .rsp - 40#64).toNat = (e.cpu.regs.get .rsp).toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]; rfl
  have hsub48_toNat : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]; rfl
  have hsub32_toNat : (e.cpu.regs.get .rsp - 32#64).toNat = (e.cpu.regs.get .rsp).toNat - 32 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (32#64 : Val).toNat = 32 from rfl]; omega))]; rfl
  have hsub24_toNat : (e.cpu.regs.get .rsp - 24#64).toNat = (e.cpu.regs.get .rsp).toNat - 24 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (24#64 : Val).toNat = 24 from rfl]; omega))]; rfl
  let tmpAddr : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  have htmp_8 : tmpAddr % 8 = 0 := by
    dsimp [tmpAddr]; have := hBaseAdm.aligned; have := (e.cpu.regs.get .rsp).isLt; bv_omega
  have htmp_fit : Fits tmpAddr 8 := by
    unfold Fits; dsimp [tmpAddr]; have := (e.cpu.regs.get .rsp).isLt; bv_omega
  have hsub40_fit : Fits (e.cpu.regs.get .rsp - 40#64).toNat 8 := by
    unfold Fits; have := (e.cpu.regs.get .rsp).isLt; bv_omega
  have hsub32_fit : Fits (e.cpu.regs.get .rsp - 32#64).toNat 8 := by
    unfold Fits; have := (e.cpu.regs.get .rsp).isLt; bv_omega
  have hsub48_fit : Fits (e.cpu.regs.get .rsp - 48#64).toNat 8 := by
    unfold Fits; have := (e.cpu.regs.get .rsp).isLt; bv_omega
  have had_sub40 : addr (e.cpu.regs.get .rsp - 40#64).toNat = e.cpu.regs.get .rsp - 40#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have had_sub32 : addr (e.cpu.regs.get .rsp - 32#64).toNat = e.cpu.regs.get .rsp - 32#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have had_sub48 : addr (e.cpu.regs.get .rsp - 48#64).toNat = e.cpu.regs.get .rsp - 48#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr])
  have had_tmp : addr tmpAddr = e.cpu.regs.get .rsp - 24#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr, tmpAddr])
  have hstk_at_sub40 : ∀ q, Within (e.cpu.regs.get .rsp - 40#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw
    have hq : q = e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (56 + (q.toNat - ((e.cpu.regs.get .rsp).toNat - 40))) := by
      have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega
    rw [hq]; exact hstackIn _ (by have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega)
  have hstk_at_sub32 : ∀ q, Within (e.cpu.regs.get .rsp - 32#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw
    have hq : q = e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (64 + (q.toNat - ((e.cpu.regs.get .rsp).toNat - 32))) := by
      have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega
    rw [hq]; exact hstackIn _ (by have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega)
  have hstk_at_sub48 : ∀ q, Within (e.cpu.regs.get .rsp - 48#64).toNat 8 q → stack e q := fun q hw => by
    unfold Within at hw
    have hq : q = e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (48 + (q.toNat - ((e.cpu.regs.get .rsp).toNat - 48))) := by
      have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega
    rw [hq]; exact hstackIn _ (by have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega)
  have htmp_sub : ∀ q, Within tmpAddr 8 q → stack e q := fun q hw => by
    unfold Within at hw; dsimp [tmpAddr] at hw
    have hq : q = e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (72 + (q.toNat - ((e.cpu.regs.get .rsp).toNat - 24))) := by
      have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega
    rw [hq]; exact hstackIn _ (by have := (e.cpu.regs.get .rsp).isLt; have := q.isLt; bv_omega)
  have hstack_no_c0 : ∀ q, stack e q → ¬((q - c0Base).toNat < 51) := fun q hs hc =>
    (hc0Perm q hc).2.2 (hBaseAdm.stackPerm q hs).2
  have hstack_no_c1 : ∀ q, stack e q → ¬((q - c1Base).toNat < 9) := fun q hs hc =>
    (hc1Perm q hc).2.2 (hBaseAdm.stackPerm q hs).2
  have hstack_no_c2 : ∀ q, stack e q → ¬((q - c2Base).toNat < c2Bytes.size) := fun q hs hc =>
    (hc2Perm q hc).2.2 (hBaseAdm.stackPerm q hs).2
  have hstack_no_c3 : ∀ q, stack e q → ¬((q - c3Base).toNat < (c3Bytes a.preset).size) := fun q hs hc =>
    (hc3Perm q hc).2.2 (hBaseAdm.stackPerm q hs).2
  have hCallerFetch : ∀ st off i, bytesLoaded (linkedBytes a.preset disp0) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off → instrAt a.preset disp0 off = some i →
      off + i.len ≤ 54 → e.fetch st = some i := fun st off i hl hrip hi hlen => by
    rw [hfetch_eq]
    exact fetch_caller_lift st off i hl hrip hi hlen
  have hmem_pres_loads : ∀ mem : Mem,
      (∀ q, ¬stack e q → mem.read q = m q) →
      bytesLoaded (linkedBytes a.preset disp0) e.base mem ∧
      bytesLoaded (c0LinkedBytes disp1 disp2) c0Base mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base mem := fun mem hm => by
    have hwrite_outside : ∀ q, ¬stack e q → mem.read q = e.cpu.mem.read q := fun q hnq => by
      rw [hm q hnq, hBaseAdm.memory q]
    refine ⟨⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩,
      ⟨hload_c0.1, fun k => ⟨(hload_c0.2 k).1, ?_⟩⟩,
      ⟨hload_c1.1, fun k => ⟨(hload_c1.2 k).1, ?_⟩⟩,
      fun j hj => ?_, fun k => ?_⟩
    · rw [hwrite_outside _ (fun hs => (hBaseAdm.stackApart _ hs).1 (by
        have hk : k.val < 54 := by rw [← linkedBytes_size a.preset disp0]; exact k.isLt
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, presetBytes_size]; exact hk))]
      exact (hload0.2 k).2
    · rw [hwrite_outside _ (fun hs => hstack_no_c0 _ hs (by
        have hk : k.val < 51 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]; exact hk))]
      exact (hload_c0.2 k).2
    · rw [hwrite_outside _ (fun hs => hstack_no_c1 _ hs (by
        have hk : k.val < 9 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]; exact hk))]
      exact (hload_c1.2 k).2
    · rw [hwrite_outside _ (fun hs => hstack_no_c3 _ hs (by
        have hsz : (c3Bytes a.preset).size = 13 := c3Bytes_size a.preset
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]; exact hj))]
      exact hload_c3 j hj
    · rw [hwrite_outside _ (fun hs => hstack_no_c2 _ hs (by
        have hk : k.val < 16 := k.isLt
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]; exact hk))]
      exact hload_c2 k
  -- Initial state checks
  have hlive0 : e.cpu.ms = none := hBaseAdm.live
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentryOff] using hBaseAdm.pc
  have hdf0 : e.cpu.flags.df = false := hBaseAdm.direction
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList])
  -- Step 0: i0 (subq $40, %rsp)
  have hf0 : e.fetch e.cpu = some i0 :=
    hCallerFetch e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  let s1 := X86.step i0 e.cpu
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrsp1, hother1⟩ := step_sub_rsp e.cpu hlive0
  change s1.ms = none at hlive1
  change s1.mem = e.cpu.mem at hmem1
  change s1.rip = e.cpu.rip + 4#64 at hrip1
  change s1.flags.df = e.cpu.flags.df at hdf1
  change s1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 at hrsp1
  change ∀ g, g ≠ .rsp → s1.regs.get g = e.cpu.regs.get g at hother1
  have hpc1 : s1.rip = e.base + BitVec.ofNat 64 4 := by rw [hrip1, hpc0, BitVec.add_assoc]; rfl
  have hdf1' : s1.flags.df = false := hdf1.trans hdf0
  have hrdi1 : s1.regs.get .rdi = addr a.state := (hother1 .rdi (by decide)).trans hrdi0
  have hrsi1 : s1.regs.get .rsi = addr a.out := (hother1 .rsi (by decide)).trans hrsi0
  -- Step 1: i4 (movq %rdi, (%rsp))
  have hf1 : e.fetch s1 = some i4 :=
    hCallerFetch s1 4 i4 (hmem1 ▸ hload0) hpc1 rfl (by decide)
  let s2 := X86.step i4 s1
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hregs2⟩ := step_i4 s1 hlive1
  change s2.ms = none at hlive2
  change s2.mem = s1.mem.writeN (s1.regs.get .rsp) (s1.regs.get .rdi) 8 at hmem2
  change s2.rip = s1.rip + 4#64 at hrip2
  change s2.flags.df = s1.flags.df at hdf2
  change s2.regs = s1.regs at hregs2
  have hpc2 : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hrip2, hpc1, BitVec.add_assoc]; rfl
  have hdf2' : s2.flags.df = false := hdf2.trans hdf1'
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hregs2]; exact hrsp1
  have hrdi2 : s2.regs.get .rdi = addr a.state := by rw [hregs2]; exact hrdi1
  have hrsi2 : s2.regs.get .rsi = addr a.out := by rw [hregs2]; exact hrsi1
  have hmem2_eq : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 40#64) (addr a.state) 8 := by
    rw [hmem2, hmem1, hrsp1, hrdi1]
  have hs2_out : ∀ q, ¬stack e q → s2.mem.read q = m q := fun q hnq => by
    rw [hmem2_eq, ← had_sub40, writeN_read_outside_within _ _ _ _ hsub40_fit _ (fun hw => hnq (hstk_at_sub40 q hw))]
    exact hBaseAdm.memory q
  have hloads_s2 := hmem_pres_loads s2.mem hs2_out
  -- Step 2: i8 (movq %rsi, 8(%rsp))
  have hf2 : e.fetch s2 = some i8 :=
    hCallerFetch s2 8 i8 hloads_s2.1 hpc2 rfl (by decide)
  let s3 := X86.step i8 s2
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hregs3⟩ := step_i8 s2 hlive2
  change s3.ms = none at hlive3
  change s3.mem = s2.mem.writeN (s2.regs.get .rsp + 8#64) (s2.regs.get .rsi) 8 at hmem3
  change s3.rip = s2.rip + 5#64 at hrip3
  change s3.flags.df = s2.flags.df at hdf3
  change s3.regs = s2.regs at hregs3
  have hpc3 : s3.rip = e.base + BitVec.ofNat 64 13 := by rw [hrip3, hpc2, BitVec.add_assoc]; rfl
  have hdf3' : s3.flags.df = false := hdf3.trans hdf2'
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hregs3]; exact hrsp2
  have hrdi3 : s3.regs.get .rdi = addr a.state := by rw [hregs3]; exact hrdi2
  have hrsi3 : s3.regs.get .rsi = addr a.out := by rw [hregs3]; exact hrsi2
  have hmem3_eq : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 32#64) (addr a.out) 8 := by
    rw [hmem3, hrsp2, hrsi2, bv64_sub_40_add_8]
  have hs3_out : ∀ q, ¬stack e q → s3.mem.read q = m q := fun q hnq => by
    rw [hmem3_eq, ← had_sub32, writeN_read_outside_within _ _ _ _ hsub32_fit _ (fun hw => hnq (hstk_at_sub32 q hw))]
    exact hs2_out q hnq
  have hloads_s3 := hmem_pres_loads s3.mem hs3_out
  -- Step 3: i13 (lea 16(%rsp), %rsi)
  have hf3 : e.fetch s3 = some i13 :=
    hCallerFetch s3 13 i13 hloads_s3.1 hpc3 rfl (by decide)
  let s4 := X86.step i13 s3
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hrsi4, hother4⟩ := step_lea_rsp .rsi 16#64 s3 hlive3
  change s4.ms = none at hlive4
  change s4.mem = s3.mem at hmem4
  change s4.rip = s3.rip + 5#64 at hrip4
  change s4.flags.df = s3.flags.df at hdf4
  change s4.regs.get .rsi = s3.regs.get .rsp + 16#64 at hrsi4
  change ∀ g, g ≠ .rsi → s4.regs.get g = s3.regs.get g at hother4
  have hpc4 : s4.rip = e.base + BitVec.ofNat 64 18 := by rw [hrip4, hpc3, BitVec.add_assoc]; rfl
  have hdf4' : s4.flags.df = false := hdf4.trans hdf3'
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother4 .rsp (by decide)).trans hrsp3
  have hrdi4 : s4.regs.get .rdi = addr a.state := (hother4 .rdi (by decide)).trans hrdi3
  have hrsi4' : s4.regs.get .rsi = addr tmpAddr := by
    rw [hrsi4, hrsp3, bv64_sub_40_add_16, had_tmp]
  -- Step 4: i18 disp0 (call disp0 -> c0Base)
  have hf4 : e.fetch s4 = some (i18 disp0) :=
    hCallerFetch s4 18 (i18 disp0) (hmem4 ▸ hloads_s3.1) hpc4 rfl (by change 18 + 5 ≤ 54; omega)
  have hcanon_c0 : canonical (s4.rip + 5#64 + disp0) = true := by
    rw [hpc4, bv64_add_18_5_sub_23]; exact hcanon0
  let s5 := X86.step (i18 disp0) s4
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrsp5, hother5⟩ := step_call_rel s4 disp0 hlive4 hcanon_c0
  change s5.ms = none at hlive5
  change s5.mem = s4.mem.writeN (s4.regs.get .rsp - 8#64) (s4.rip + 5#64) 8 at hmem5
  change s5.rip = s4.rip + 5#64 + disp0 at hrip5
  change s5.flags.df = s4.flags.df at hdf5
  change s5.regs.get .rsp = s4.regs.get .rsp - 8#64 at hrsp5
  change ∀ g, g ≠ .rsp → s5.regs.get g = s4.regs.get g at hother5
  have hpc5 : s5.rip = c0Base := by rw [hrip5, hpc4, bv64_add_18_5_sub_23]
  have hdf5' : s5.flags.df = false := hdf5.trans hdf4'
  have hrsp5' : s5.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by rw [hrsp5, hrsp4]; bv_omega
  have hrdi5 : s5.regs.get .rdi = addr a.state := (hother5 .rdi (by decide)).trans hrdi4
  have hrsi5 : s5.regs.get .rsi = addr tmpAddr := (hother5 .rsi (by decide)).trans hrsi4'
  have hmem5_eq : s5.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 48#64) (e.base + 23#64) 8 := by
    rw [hmem5, hmem4, hrsp4, hpc4, bv64_sub_40_sub_8, bv64_add_18_5]
  have hs5_out : ∀ q, ¬stack e q → s5.mem.read q = m q := fun q hnq => by
    rw [hmem5_eq, ← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => hnq (hstk_at_sub48 q hw))]
    exact hs3_out q hnq
  have hloads_s5 := hmem_pres_loads s5.mem hs5_out
  have hs2_slot0 : s2.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.state := by
    rw [hmem2_eq]; exact readSize_q_writeN_self _ _ _ hsub40_fit
  have hs3_slot1 : s3.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = addr a.out := by
    rw [hmem3_eq]; exact readSize_q_writeN_self _ _ _ hsub32_fit
  have hs5_slot0 : s5.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.state := by
    rw [← hs2_slot0, hmem5_eq]
    apply readSize_q_eq_of_bytes; intro j hj
    rw [← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
      unfold Within at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega)]
    rw [hmem3_eq, ← had_sub32, writeN_read_outside_within _ _ _ _ hsub32_fit _ (fun hw => by
      unfold Within at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega)]
  have hs5_slot1 : s5.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = addr a.out := by
    rw [← hs3_slot1, hmem5_eq]
    apply readSize_q_eq_of_bytes; intro j hj
    rw [← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
      unfold Within at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega)]
  have hs5_ret_val : s5.mem.readSize .q (s5.regs.get .rsp) = e.base + 23#64 := by
    rw [hrsp5', hmem5_eq]; exact readSize_q_writeN_self _ _ _ hsub48_fit
  have hs5_ret_canon : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hs5_ret_val]
    have hk23 : (23 : Nat) < 54 := by decide
    simpa [show e.base + BitVec.ofNat 64 23 = e.base + 23#64 from rfl, linkedBytes_size] using (hload0.2 ⟨23, hk23⟩).1
  -- Compose callee `lantern_get_previous_epoch` at s5
  let c0Args : Lantern.Reference.GetPreviousEpoch.Args := ⟨a.preset, a.state, tmpAddr⟩
  have hc0Ent : Lantern.Reference.GetPreviousEpoch.spec.entry s5.mem.read c0Args := by
    rcases hentry with ⟨hs8, hsFit, _, _, _, _⟩
    refine ⟨hs8, hsFit, htmp_8, htmp_fit, ?_⟩
    exact Classical.byContradiction fun hnot => by
      dsimp only [c0Args] at *
      unfold Apart at hnot
      unfold Fits at htmp_fit hsFit
      have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      rcases not_or.mp hnot with ⟨h1, h2⟩
      have hm_lt : max tmpAddr a.state < 2 ^ 64 := by omega
      have hstk : stack e (addr (max tmpAddr a.state)) :=
        htmp_sub _ ⟨by rw [addr_toNat_of_lt hm_lt]; omega, by rw [addr_toNat_of_lt hm_lt]; omega⟩
      exact (hBaseAdm.stackApart _ hstk).2.1
        ⟨by rw [addr_toNat_of_lt hm_lt]; omega, by rw [addr_toNat_of_lt hm_lt]; omega⟩
  let eC0 : Contract.Env :=
    { base := c0Base
      textSize := c0Bytes.size
      fetch := c0Fetch disp1 disp2 disp3 c0Base c1Base c2Base c3Base a.preset
      loaded := fun mem =>
        bytesLoaded (c0LinkedBytes disp1 disp2) c0Base mem ∧
        bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
        Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) mem ∧
        Lantern.X86_64.lantern_saturating_sub.bytesLoaded c2Base mem
      valid := True
      calleeName := e.calleeName
      cpu := s5
      authority := e.authority
      bound := 56
      entryOffset := 0 }
  have hc0Sz : c0Bytes.size = 51 := rfl
  have hc0Stack_sub : ∀ q, (q - (e.cpu.regs.get .rsp - 48#64 + 8 - 56#64)).toNat < 56 → stack e q := fun q hst => by
    rw [bv64_sub_48_add_8_sub_56] at hst
    have hq : q = e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (q - (e.cpu.regs.get .rsp - 96#64)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv64_add_sub_cancel' _ _).symm
    rw [hq]; exact hstackIn _ (by omega)
  have hc0Disj1 : ∀ q, code eC0 q → ¬((q - c1Base).toNat < 9) := fun q hq =>
    hdisj01 q (by simpa [code, eC0, hc0Sz] using hq)
  have hc0Disj2 : ∀ q, code eC0 q → ¬((q - c2Base).toNat < c2Bytes.size) := fun q hq =>
    hdisj02 q (by simpa [code, eC0, hc0Sz] using hq)
  have hc0Disj3 : ∀ q, code eC0 q → ¬((q - c3Base).toNat < (c3Bytes a.preset).size) := fun q hq =>
    hdisj03 q (by simpa [code, eC0, hc0Sz] using hq)
  have hc0Preset : Lantern.Proofs.X86_64.lantern_get_previous_epoch.HasCalleePreset eC0 a.preset :=
    ⟨rfl, rfl, rfl, c1Base, c2Base, c3Base,
     hdisp1_s, hdisp2_s, hdisp3_s, hcanon1, hcanon2, hcanon2_10, hcanon3,
     hbound1, hbound2, hvalid3, hC1Name, hC2Name,
     hc1Perm, hc2Perm, hc3Perm,
     hc0Disj1, hc0Disj2, hc0Disj3, hdisj12, hdisj13, hdisj23, rfl, rfl⟩
  have hc0Adm : Lantern.X86_64.lantern_get_previous_epoch.machine.admissible eC0 s5.mem.read c0Args := by
    refine ⟨⟨⟨a.preset, hc0Preset⟩, ?_, rfl⟩, hc0Preset⟩
    refine
      { valid := trivial
        loaded := ⟨hloads_s5.2.1, hloads_s5.2.2.1, hloads_s5.2.2.2.1, hloads_s5.2.2.2.2⟩
        live := hlive5
        pc := by simpa [eC0] using hpc5
        memory := fun _ => rfl
        argCount := by simp [GetPreviousEpoch.argsList]
        argFit := by
          intro x hx
          simp only [GetPreviousEpoch.argsList, c0Args, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · have := hentry.2.1; unfold Fits at this
            have hmin : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
            omega
          · unfold Fits at htmp_fit; omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC0, c0Args, GetPreviousEpoch.argsList, sysvArgRegs] using hrdi5
          | 1 => simpa [eC0, c0Args, GetPreviousEpoch.argsList, sysvArgRegs] using hrsi5
          | _ + 2 => change _ < 2 at hi; omega
        direction := hdf5'
        aligned := by
          rw [hrsp5', hsub48_toNat]; have := hBaseAdm.aligned; omega
        stackFits := by
          rw [hrsp5', hsub48_toNat]; change 56 ≤ (e.cpu.regs.get .rsp).toNat - 48 + 8 ∧ _; omega
        returnCanonical := hs5_ret_canon
        stackApart := fun q hst => by
          have hst' : (q - (e.cpu.regs.get .rsp - 48#64 + 8 - 56#64)).toNat < 56 := by
            change (q - (eC0.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC0.bound)).toNat < eC0.bound at hst
            have hr : eC0.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp5'
            have hb : eC0.bound = 56 := rfl
            rw [hr, hb] at hst; exact hst
          have hstk := hc0Stack_sub q hst'
          refine ⟨?_, (hBaseAdm.stackApart q hstk).2.1, fun hw => ?_⟩
          · intro hc
            change (q - eC0.base).toNat < eC0.textSize at hc
            have hb : eC0.base = c0Base := rfl
            have ht : eC0.textSize = 51 := hc0Sz
            rw [hb, ht] at hc
            exact hstack_no_c0 q hstk hc
          · rw [bv64_sub_48_add_8_sub_56] at hst'
            dsimp only [Contract.Spec.writable, GetPreviousEpoch.spec, GetPreviousEpoch.writable, c0Args, Within] at hw
            have hpeq : q = e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (q - (e.cpu.regs.get .rsp - 96#64)).toNat := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv64_add_sub_cancel' _ _).symm
            have hlt : q.toNat < (e.cpu.regs.get .rsp).toNat - 40 := by
              have h1 := val_sub_96_add_off_toNat (e.cpu.regs.get .rsp) hrsp0_ge hrsp0_le (q - (e.cpu.regs.get .rsp - 96#64)).toNat (by omega)
              rw [← hpeq] at h1; omega
            dsimp [tmpAddr] at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega
        dataApart := fun q hw hc => by
          dsimp only [Contract.Spec.writable, GetPreviousEpoch.spec, GetPreviousEpoch.writable, c0Args] at hw
          have hc' : (q - c0Base).toNat < 51 := by simpa [code, eC0, hc0Sz] using hc
          exact (hc0Perm q hc').2.2 (hBaseAdm.stackPerm q (htmp_sub q hw)).2
        codePerm := fun q hc => by
          have hc' : (q - c0Base).toNat < 51 := by simpa [code, eC0, hc0Sz] using hc
          exact ⟨(hc0Perm q hc').1, (hc0Perm q hc').2.1⟩
        stackPerm := fun q hst => by
          have hst' : (q - (e.cpu.regs.get .rsp - 48#64 + 8 - 56#64)).toNat < 56 := by
            change (q - (eC0.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC0.bound)).toNat < eC0.bound at hst
            have hr : eC0.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp5'
            have hb : eC0.bound = 56 := rfl
            rw [hr, hb] at hst; exact hst
          exact hBaseAdm.stackPerm q (hc0Stack_sub q hst')
        readPerm := fun q hr => hBaseAdm.readPerm q hr
        writePerm := fun q hw => by
          dsimp only [Contract.Spec.writable, GetPreviousEpoch.spec, GetPreviousEpoch.writable, c0Args] at hw
          exact hBaseAdm.stackPerm q (htmp_sub q hw) }
  obtain ⟨⟨fc0, rc0, trC0, hrunC0, hclC0, hprojC0⟩, hguarC0⟩ :=
    Lantern.X86_64.lantern_get_previous_epoch.equal eC0 s5.mem.read c0Args hc0Ent hc0Adm
  change Cpu at fc0
  obtain ⟨⟨hfc0_res, _, _, hfc0_unmod, _, _, _, _, _, _⟩, hfc0_ret⟩ :=
    hguarC0 fc0 rc0 ⟨trC0, hrunC0, hclC0, hprojC0⟩
  rcases hfc0_ret with ⟨hfc0_rip_raw, hfc0_rsp_raw, hfc0_saved_raw, hfc0_df_raw⟩
  have hfc0_status : fc0.regs.get .rax = 0 := by
    rcases hfc0_res with ⟨hstat, _⟩
    rw [hprojC0] at hstat
    dsimp [project] at hstat
    have hlt := (fc0.regs.get .rax).isLt
    exact BitVec.eq_of_toNat_eq (by simpa [Status.OK] using hstat)
  have hfc0_rip : fc0.rip = e.base + 23#64 := by
    have hr := hfc0_rip_raw
    change fc0.rip = eC0.cpu.mem.readSize .q (eC0.cpu.regs.get .rsp) at hr
    rw [hr]; exact hs5_ret_val
  have hfc0_rsp : fc0.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have hr := hfc0_rsp_raw
    change fc0.regs.get .rsp = eC0.cpu.regs.get .rsp + 8#64 at hr
    rw [hr, hrsp5']; bv_omega
  have hfc0_df : fc0.flags.df = false := hfc0_df_raw
  have hfc0_saved : ∀ g ∈ sysvCalleeSaved, fc0.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg_ne : g ≠ .rsp ∧ g ≠ .rsi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    have h1 := hfc0_saved_raw g hg
    have h5 : eC0.cpu.regs.get g = e.cpu.regs.get g :=
      (hother5 g hg_ne.1).trans ((hother4 g hg_ne.2).trans (by rw [hregs3, hregs2]; exact hother1 g hg_ne.1))
    exact h1.trans h5
  have hfc0_out : ∀ q, ¬stack e q → fc0.mem.read q = m q := fun q hnq => by
    have hnw : ¬GetPreviousEpoch.spec.writable s5.mem.read c0Args q := fun hw => hnq (htmp_sub q hw)
    have hnr : ¬GetPreviousEpoch.spec.resourceFootprint s5.mem.read c0Args q := fun h => h
    have hns : ¬Lantern.Proofs.X86_64.Contract.stack eC0 q := fun hst => by
      apply hnq; apply hc0Stack_sub q
      change (q - (eC0.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC0.bound)).toNat < eC0.bound at hst
      have hr : eC0.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp5'
      have hb : eC0.bound = 56 := rfl
      rw [hr, hb] at hst; exact hst
    have h1 := hfc0_unmod q hnw hnr hns
    rw [hprojC0] at h1
    exact h1.trans (hs5_out q hnq)
  have hs5_read_slot : u64At s5.mem.read (a.state + 48) = u64At m (a.state + 48) := by
    unfold u64At; apply readLE_eq_of_bytes; intro j hj
    apply hs5_out; intro hs; apply (hBaseAdm.stackApart _ hs).2.1
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hfitS := hentry.2.1; unfold Fits at hfitS
    unfold Within; rw [addr_toNat_of_lt (by omega)]; omega
  have hRef_eq : GetPreviousEpoch.ref a.preset s5.mem.read a.state = GetPreviousEpoch.ref a.preset m a.state := by
    unfold GetPreviousEpoch.ref GetCurrentEpoch.stateAt GetCurrentEpoch.beaconStateSlotOffset
    rw [hs5_read_slot]
  have hfc0_tmp : fc0.mem.readSize .q (addr tmpAddr) = addr (GetPreviousEpoch.ref a.preset m a.state) := by
    rcases hfc0_res with ⟨_, hholds⟩
    rw [hprojC0, hRef_eq] at hholds
    rcases hholds with ⟨_, hle⟩
    rw [readSize_q_eq_ofNat_u64At fc0.mem fc0.mem.read tmpAddr (fun _ => rfl) htmp_fit]
    exact congrArg (BitVec.ofNat 64) hle
  have hfc0_slot0 : fc0.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = addr a.state := by
    rw [← hs5_slot0]; apply readSize_q_eq_of_bytes; intro j hj
    have hnw : ¬GetPreviousEpoch.spec.writable s5.mem.read c0Args (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
      intro hw; unfold Contract.Spec.writable GetPreviousEpoch.spec GetPreviousEpoch.writable c0Args Within at hw
      dsimp [tmpAddr] at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega
    have hnr : ¬GetPreviousEpoch.spec.resourceFootprint s5.mem.read c0Args (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := fun h => h
    have hns : ¬Lantern.Proofs.X86_64.Contract.stack eC0 (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
      intro hst
      change (_ - (eC0.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC0.bound)).toNat < eC0.bound at hst
      have hr : eC0.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp5'
      have hb : eC0.bound = 56 := rfl
      rw [hr, hb, bv64_sub_48_add_8_sub_56] at hst
      rw [show e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 96#64) =
        BitVec.ofNat 64 (56 + j) by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst; omega
    have h1 := hfc0_unmod _ hnw hnr hns
    rw [hprojC0] at h1; exact h1
  have hfc0_slot1 : fc0.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = addr a.out := by
    rw [← hs5_slot1]; apply readSize_q_eq_of_bytes; intro j hj
    have hnw : ¬GetPreviousEpoch.spec.writable s5.mem.read c0Args (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := by
      intro hw; unfold Contract.Spec.writable GetPreviousEpoch.spec GetPreviousEpoch.writable c0Args Within at hw
      dsimp [tmpAddr] at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega
    have hnr : ¬GetPreviousEpoch.spec.resourceFootprint s5.mem.read c0Args (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := fun h => h
    have hns : ¬Lantern.Proofs.X86_64.Contract.stack eC0 (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := by
      intro hst
      change (_ - (eC0.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC0.bound)).toNat < eC0.bound at hst
      have hr : eC0.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp5'
      have hb : eC0.bound = 56 := rfl
      rw [hr, hb, bv64_sub_48_add_8_sub_56] at hst
      rw [show e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 96#64) =
        BitVec.ofNat 64 (64 + j) by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst; omega
    have h1 := hfc0_unmod _ hnw hnr hns
    rw [hprojC0] at h1; exact h1
  have hfc0_ret_slot : fc0.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply readSize_q_eq_of_bytes; intro j hj
    have hnw : ¬GetPreviousEpoch.spec.writable s5.mem.read c0Args (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hw; unfold Contract.Spec.writable GetPreviousEpoch.spec GetPreviousEpoch.writable c0Args Within at hw
      dsimp [tmpAddr] at hw; have := (e.cpu.regs.get .rsp).isLt; bv_omega
    have hnr : ¬GetPreviousEpoch.spec.resourceFootprint s5.mem.read c0Args (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun h => h
    have hns : ¬Lantern.Proofs.X86_64.Contract.stack eC0 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro hst
      change (_ - (eC0.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC0.bound)).toNat < eC0.bound at hst
      have hr : eC0.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := hrsp5'
      have hb : eC0.bound = 56 := rfl
      rw [hr, hb, bv64_sub_48_add_8_sub_56] at hst
      rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 96#64) =
        BitVec.ofNat 64 (96 + j) by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hst; omega
    have h1 := hfc0_unmod _ hnw hnr hns
    rw [hprojC0] at h1
    have h2 : s5.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) = e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      rw [hmem5_eq, ← had_sub48, writeN_read_outside_within _ _ _ _ hsub48_fit _ (fun hw => by
        unfold Within at hw; rw [hsub48_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw; omega)]
      rw [hmem3_eq, ← had_sub32, writeN_read_outside_within _ _ _ _ hsub32_fit _ (fun hw => by
        unfold Within at hw; rw [hsub32_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw; omega)]
      rw [hmem2_eq, ← had_sub40, writeN_read_outside_within _ _ _ _ hsub40_fit _ (fun hw => by
        unfold Within at hw; rw [hsub40_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw; omega)]
    exact h1.trans h2
  -- Trace info for c0 (`lantern_get_previous_epoch`)
  have hstk56 : ∀ j < 56, stack e (s5.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 j) := by
    intro j hj; rw [hrsp5', bv64_sub_48_add_8_sub_56]; exact hstackIn j (by omega)
  have hrdi48_no_stk : ∀ j < 8, ¬stack e (s5.regs.get .rdi + 48#64 + BitVec.ofNat 64 j) := by
    intro j hj hs; apply (hBaseAdm.stackApart _ hs).2.1
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
    have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hfitS := hentry.2.1; unfold Fits at hfitS
    rw [hrdi5, show (48#64 : Val) = BitVec.ofNat 64 48 from rfl,
      addr_add_nat a.state 48 (by omega), addr_add_nat (a.state + 48) j (by omega)]
    unfold Within; rw [addr_toNat_of_lt (by omega)]; omega
  have hC0Trace := gpe_trace_info hloads_s5.2.1 hloads_s5.2.2.1 hloads_s5.2.2.2.2 hloads_s5.2.2.2.1 hvalid3
    hdisp1_eq hdisp2_eq hdisp3_eq hcanon1 hcanon2 hcanon2_10 hcanon3 hC1Name hC2Name
    hdisj01 hdisj02 hdisj03 hdisj12 hdisj13 hdisj23 hlive5 hpc5 hrsi5 htmp_fit
    (by rw [hrsp5', hsub48_toNat]; omega) (by rw [hrsp5', hsub48_toNat]; omega)
    hstk56 hstack_no_c0 hstack_no_c1 hstack_no_c2 hstack_no_c3
    (fun j hj => htmp_sub _ (within_of_add htmp_fit hj))
    (fun j hj hw => by
      have hlt : (s5.regs.get .rsp + 8 - 56#64 + BitVec.ofNat 64 j).toNat < (e.cpu.regs.get .rsp).toNat - 40 := by
        rw [hrsp5', bv64_sub_48_add_8_sub_56, val_sub_96_add_off_toNat _ hrsp0_ge hrsp0_le j (by omega)]; omega
      unfold Within at hw; dsimp [tmpAddr] at hw
      have := (e.cpu.regs.get .rsp).isLt; have := (s5.regs.get .rsp).isLt; bv_omega)
    (fun k hk hw => (hc0Perm _ (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk)).2.2
      (hBaseAdm.stackPerm _ (htmp_sub _ hw)).2)
    (fun k hk hw => (hc1Perm _ (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk)).2.2
      (hBaseAdm.stackPerm _ (htmp_sub _ hw)).2)
    (fun k hk hw => (hc2Perm _ (by
      have hsz : c2Bytes.size = 16 := c2Bytes_size
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), c2Bytes_size]
      exact hk)).2.2
      (hBaseAdm.stackPerm _ (htmp_sub _ hw)).2)
    (fun k hk hw => (hc3Perm _ (by
      have hsz : (c3Bytes a.preset).size = 13 := c3Bytes_size a.preset
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rwa [c3Bytes_size])).2.2
      (hBaseAdm.stackPerm _ (htmp_sub _ hw)).2)
    hs5_ret_canon hrdi48_no_stk hrunC0 hclC0
  rcases hC0Trace with ⟨hfc0_live, htrC0_len, htrC0_reads, htrC0_writes, htrC0_calls, htrC0_rsp, htrC0_fold⟩
  have hrunC0_lifted : Run e.fetch s5 trC0 fc0 :=
    run_mono (fun st ins hf => by
      rw [hfetch_eq]
      exact fetch_c0_lift
        (fun q hq hc => hdisjBase0 q (by simpa [code, htext, presetBytes_size] using hq) hc)
        (fun q hq hc => hdisjBase1 q (by simpa [code, htext, presetBytes_size] using hq) hc)
        (fun q hq hc => hdisjBase2 q (by simpa [code, htext, presetBytes_size] using hq) hc)
        (fun q hq hc => hdisjBase3 q (by simpa [code, htext, presetBytes_size] using hq) hc)
        st ins hf) hrunC0
  have hloads_fc0 := hmem_pres_loads fc0.mem hfc0_out
  -- Step 5: i23 (movq (%rsp), %rdi)
  have hfc0_rip' : fc0.rip = e.base + BitVec.ofNat 64 23 := hfc0_rip
  have hf5 : e.fetch fc0 = some i23 :=
    hCallerFetch fc0 23 i23 hloads_fc0.1 hfc0_rip' rfl (by decide)
  let s6 := X86.step i23 fc0
  obtain ⟨hlive6, hmem6, hrip6, hdf6, hrdi6, hother6⟩ := step_i23 fc0 hfc0_live
  change s6.ms = none at hlive6
  change s6.mem = fc0.mem at hmem6
  change s6.rip = fc0.rip + 4#64 at hrip6
  change s6.flags.df = fc0.flags.df at hdf6
  change s6.regs.get .rdi = fc0.mem.readSize .q (fc0.regs.get .rsp) at hrdi6
  change ∀ g, g ≠ .rdi → s6.regs.get g = fc0.regs.get g at hother6
  have hpc6 : s6.rip = e.base + BitVec.ofNat 64 27 := by rw [hrip6, hfc0_rip', BitVec.add_assoc]; rfl
  have hdf6' : s6.flags.df = false := hdf6.trans hfc0_df
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother6 .rsp (by decide)).trans hfc0_rsp
  have hrdi6' : s6.regs.get .rdi = addr a.state := by rw [hrdi6, hfc0_rsp]; exact hfc0_slot0
  -- Step 6: i27 (movq 16(%rsp), %rax)
  have hf6 : e.fetch s6 = some i27 :=
    hCallerFetch s6 27 i27 (hmem6 ▸ hloads_fc0.1) hpc6 rfl (by decide)
  let s7 := X86.step i27 s6
  obtain ⟨hlive7, hmem7, hrip7, hdf7, hrax7, hother7⟩ := step_i27 s6 hlive6
  change s7.ms = none at hlive7
  change s7.mem = s6.mem at hmem7
  change s7.rip = s6.rip + 5#64 at hrip7
  change s7.flags.df = s6.flags.df at hdf7
  change s7.regs.get .rax = s6.mem.readSize .q (s6.regs.get .rsp + 16#64) at hrax7
  change ∀ g, g ≠ .rax → s7.regs.get g = s6.regs.get g at hother7
  have hpc7 : s7.rip = e.base + BitVec.ofNat 64 32 := by rw [hrip7, hpc6, BitVec.add_assoc]; rfl
  have hdf7' : s7.flags.df = false := hdf7.trans hdf6'
  have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother7 .rsp (by decide)).trans hrsp6
  have hrdi7 : s7.regs.get .rdi = addr a.state := (hother7 .rdi (by decide)).trans hrdi6'
  have hrax7' : s7.regs.get .rax = addr (GetPreviousEpoch.ref a.preset m a.state) := by
    rw [hrax7, hmem6, hrsp6, bv64_sub_40_add_16, ← had_tmp]; exact hfc0_tmp
  -- Step 7: i32 a.preset (subq finDisp(%rdi), %rax)
  have hf7 : e.fetch s7 = some (i32 a.preset) :=
    hCallerFetch s7 32 (i32 a.preset) (hmem7 ▸ hmem6 ▸ hloads_fc0.1) hpc7 rfl (by change 32 + 7 ≤ 54; omega)
  let s8 := X86.step (i32 a.preset) s7
  obtain ⟨hlive8, hmem8, hrip8, hdf8, hrax8, hother8⟩ := step_i32 a.preset s7 hlive7
  change s8.ms = none at hlive8
  change s8.mem = s7.mem at hmem8
  change s8.rip = s7.rip + 7#64 at hrip8
  change s8.flags.df = s7.flags.df at hdf8
  change s8.regs.get .rax = s7.regs.get .rax - s7.mem.readSize .q (s7.regs.get .rdi + finDisp a.preset) at hrax8
  change ∀ g, g ≠ .rax → s8.regs.get g = s7.regs.get g at hother8
  have hpc8 : s8.rip = e.base + BitVec.ofNat 64 39 := by rw [hrip8, hpc7, BitVec.add_assoc]; rfl
  have hdf8' : s8.flags.df = false := hdf8.trans hdf7'
  have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother8 .rsp (by decide)).trans hrsp7
  have hs7_read_fin : s7.mem.readSize .q (s7.regs.get .rdi + finDisp a.preset) =
      addr (finalizedEpoch a.preset m a.state) := by
    have hfitS := hentry.2.1; unfold Fits at hfitS
    have hoff_eq : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hfitF : Fits (a.state + finalizedCheckpointEpochOffset a.preset) 8 := by unfold Fits; omega
    have haddr_fin : s7.regs.get .rdi + finDisp a.preset = addr (a.state + finalizedCheckpointEpochOffset a.preset) := by
      rw [hrdi7]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, addr_toNat_of_lt (by omega), finDisp_toNat,
        addr_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [haddr_fin, hmem7, hmem6]
    have hbytes_eq : fc0.mem.readSize .q (addr (a.state + finalizedCheckpointEpochOffset a.preset)) =
        e.cpu.mem.readSize .q (addr (a.state + finalizedCheckpointEpochOffset a.preset)) := by
      apply readSize_q_eq_of_bytes; intro j hj
      have hns : ¬stack e (addr (a.state + finalizedCheckpointEpochOffset a.preset) + BitVec.ofNat 64 j) := by
        intro hs; apply (hBaseAdm.stackApart _ hs).2.1
        dsimp only [Contract.Spec.readable, GetFinalityDelay.spec]
        unfold GetFinalityDelay.readable Within
        rw [addr_add_nat _ j (by omega), addr_toNat_of_lt (by omega)]; omega
      rw [hfc0_out _ hns, hBaseAdm.memory]
    rw [hbytes_eq]
    unfold finalizedEpoch
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hBaseAdm.memory hfitF
  have hrax8' : s8.regs.get .rax = addr (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) := by
    rw [hrax8, hrax7', hs7_read_fin]
    have hle : finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state := hentry.2.2.2.2.2
    have hlt_prev : GetPreviousEpoch.ref a.preset m a.state < 2 ^ 64 :=
      GetPreviousEpoch.ref_lt a.preset m a.state
    apply BitVec.eq_of_toNat_eq
    unfold addr
    have hlt_fin : finalizedEpoch a.preset m a.state < 2 ^ 64 := by omega
    have hlt_diff : GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt_fin, Nat.mod_eq_of_lt hlt_prev]; exact hle)),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt_fin, Nat.mod_eq_of_lt hlt_prev, Nat.mod_eq_of_lt hlt_diff]
  -- Step 8: i39 (movq 8(%rsp), %rsi)
  have hf8 : e.fetch s8 = some i39 :=
    hCallerFetch s8 39 i39 (hmem8 ▸ hmem7 ▸ hmem6 ▸ hloads_fc0.1) hpc8 rfl (by decide)
  let s9 := X86.step i39 s8
  obtain ⟨hlive9, hmem9, hrip9, hdf9, hrsi9, hother9⟩ := step_i39 s8 hlive8
  change s9.ms = none at hlive9
  change s9.mem = s8.mem at hmem9
  change s9.rip = s8.rip + 5#64 at hrip9
  change s9.flags.df = s8.flags.df at hdf9
  change s9.regs.get .rsi = s8.mem.readSize .q (s8.regs.get .rsp + 8#64) at hrsi9
  change ∀ g, g ≠ .rsi → s9.regs.get g = s8.regs.get g at hother9
  have hpc9 : s9.rip = e.base + BitVec.ofNat 64 44 := by rw [hrip9, hpc8, BitVec.add_assoc]; rfl
  have hdf9' : s9.flags.df = false := hdf9.trans hdf8'
  have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother9 .rsp (by decide)).trans hrsp8
  have hrax9 : s9.regs.get .rax = addr (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) :=
    (hother9 .rax (by decide)).trans hrax8'
  have hrsi9' : s9.regs.get .rsi = addr a.out := by
    rw [hrsi9, hmem8, hmem7, hmem6, hrsp8, bv64_sub_40_add_8]; exact hfc0_slot1
  -- Step 9: i44 (movq %rax, (%rsi))
  have hf9 : e.fetch s9 = some i44 :=
    hCallerFetch s9 44 i44 (hmem9 ▸ hmem8 ▸ hmem7 ▸ hmem6 ▸ hloads_fc0.1) hpc9 rfl (by decide)
  let s10 := X86.step i44 s9
  obtain ⟨hlive10, hmem10, hrip10, hdf10, hregs10⟩ := step_i44 s9 hlive9
  change s10.ms = none at hlive10
  change s10.mem = s9.mem.writeN (s9.regs.get .rsi) (s9.regs.get .rax) 8 at hmem10
  change s10.rip = s9.rip + 3#64 at hrip10
  change s10.flags.df = s9.flags.df at hdf10
  change s10.regs = s9.regs at hregs10
  have hpc10 : s10.rip = e.base + BitVec.ofNat 64 47 := by rw [hrip10, hpc9, BitVec.add_assoc]; rfl
  have hdf10' : s10.flags.df = false := hdf10.trans hdf9'
  have hrsp10 : s10.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hregs10]; exact hrsp9
  have hmem10_eq : s10.mem = fc0.mem.writeN (addr a.out) (addr (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state)) 8 := by
    rw [hmem10, hmem9, hmem8, hmem7, hmem6, hrsi9', hrax9]
  have hs10_out : ∀ q, ¬Within a.out 8 q → ¬stack e q → s10.mem.read q = m q := fun q hnw hns => by
    rw [hmem10_eq, writeN_read_outside_within _ _ _ _ hentry.2.2.2.1 q hnw]
    exact hfc0_out q hns
  have hload0_s10 : bytesLoaded (linkedBytes a.preset disp0) e.base s10.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [hmem10_eq, writeN_read_outside_within _ _ _ _ hentry.2.2.2.1 _ (fun hw => hBaseAdm.dataApart _ hw (by
      have hk : k.val < 54 := by rw [← linkedBytes_size a.preset disp0]; exact k.isLt
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), htext, presetBytes_size]; exact hk))]
    exact (hloads_fc0.1.2 k).2
  -- Step 10: i47 (xor %eax, %eax)
  have hf10 : e.fetch s10 = some i47 :=
    hCallerFetch s10 47 i47 hload0_s10 hpc10 rfl (by decide)
  let s11 := X86.step i47 s10
  obtain ⟨hlive11, hmem11, hrip11, hdf11, hrax11, hother11⟩ := step_i47 s10 hlive10
  change s11.ms = none at hlive11
  change s11.mem = s10.mem at hmem11
  change s11.rip = s10.rip + 2#64 at hrip11
  change s11.flags.df = s10.flags.df at hdf11
  change s11.regs.get .rax = 0#64 at hrax11
  change ∀ g, g ≠ .rax → s11.regs.get g = s10.regs.get g at hother11
  have hpc11 : s11.rip = e.base + BitVec.ofNat 64 49 := by rw [hrip11, hpc10, BitVec.add_assoc]; rfl
  have hdf11' : s11.flags.df = false := hdf11.trans hdf10'
  have hrsp11 : s11.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := (hother11 .rsp (by decide)).trans hrsp10
  -- Step 11: i49 (addq $40, %rsp)
  have hf11 : e.fetch s11 = some i49 :=
    hCallerFetch s11 49 i49 (hmem11 ▸ hload0_s10) hpc11 rfl (by decide)
  let s12 := X86.step i49 s11
  obtain ⟨hlive12, hmem12, hrip12, hdf12, hrsp12, hother12⟩ := step_add_rsp s11 hlive11
  change s12.ms = none at hlive12
  change s12.mem = s11.mem at hmem12
  change s12.rip = s11.rip + 4#64 at hrip12
  change s12.flags.df = s11.flags.df at hdf12
  change s12.regs.get .rsp = s11.regs.get .rsp + 40#64 at hrsp12
  change ∀ g, g ≠ .rsp → s12.regs.get g = s11.regs.get g at hother12
  have hpc12 : s12.rip = e.base + BitVec.ofNat 64 53 := by rw [hrip12, hpc11, BitVec.add_assoc]; rfl
  have hdf12' : s12.flags.df = false := hdf12.trans hdf11'
  have hrax12 : s12.regs.get .rax = 0#64 := (hother12 .rax (by decide)).trans hrax11
  have hrsp12' : s12.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hrsp12, hrsp11, BitVec.sub_add_cancel]
  have hs12_ret_val : s12.mem.readSize .q (s12.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hmem12, hmem11, hrsp12', hmem10_eq]
    rw [← hfc0_ret_slot]; apply readSize_q_eq_of_bytes; intro j hj
    apply writeN_read_outside_within _ _ _ _ hentry.2.2.2.1
    intro hw
    have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
          e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (96 + j) := by bv_omega
      rw [heq]; exact hstackIn _ (by omega)
    exact (hBaseAdm.stackApart _ hstk).2.2 hw
  have hcanon_ret12 : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
    rw [hs12_ret_val]; exact hBaseAdm.returnCanonical
  -- Step 12: i53 (retq)
  have hf12 : e.fetch s12 = some i53 :=
    hCallerFetch s12 53 i53 (hmem12 ▸ hmem11 ▸ hload0_s10) hpc12 rfl (by decide)
  let fFinal := X86.step i53 s12
  obtain ⟨hliveF, hmemF, hripF, hdfF, hrspF, hotherF⟩ := step_ret s12 hlive12 hcanon_ret12
  change fFinal.ms = none at hliveF
  change fFinal.mem = s12.mem at hmemF
  change fFinal.rip = s12.mem.readSize .q (s12.regs.get .rsp) at hripF
  change fFinal.flags.df = s12.flags.df at hdfF
  change fFinal.regs.get .rsp = s12.regs.get .rsp + 8#64 at hrspF
  change ∀ g, g ≠ .rsp → fFinal.regs.get g = s12.regs.get g at hotherF
  -- Assemble full trace
  let trPre : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i13), (s4.rip, i18 disp0)]
  let trPost : List (Val × Instr) :=
    [(fc0.rip, i23), (s6.rip, i27), (s7.rip, i32 a.preset), (s8.rip, i39), (s9.rip, i44), (s10.rip, i47), (s11.rip, i49), (s12.rip, i53)]
  let trace : List (Val × Instr) := trPre ++ trC0 ++ trPost
  have hrunPre : Run e.fetch e.cpu trPre s5 :=
    .step hlive0 hf0 (.step hlive1 hf1 (.step hlive2 hf2 (.step hlive3 hf3 (.step hlive4 hf4 (.nil _)))))
  have hrunPost : Run e.fetch fc0 trPost fFinal :=
    .step hfc0_live hf5 (.step hlive6 hf6 (.step hlive7 hf7 (.step hlive8 hf8 (.step hlive9 hf9 (.step hlive10 hf10 (.step hlive11 hf11 (.step hlive12 hf12 (.nil _))))))))
  have hrun : Run e.fetch e.cpu trace fFinal := by
    rw [show trace = trPre ++ (trC0 ++ trPost) from List.append_assoc _ _ _]
    exact run_append hrunPre (run_append hrunC0_lifted hrunPost)
  have hcl : closes 0 trace = true := by
    have hcl_post : closes 0 trPost = true := by
      simp [closes, trPost, isReturn, isCall]
    have hcl_call : closes 0 ((s4.rip, i18 disp0) :: (trC0 ++ trPost)) = true :=
      closes_call_append (by simp [isCall]) (by simp [isReturn]) hclC0 hcl_post
    rw [show trace = (e.cpu.rip, i0) :: (s1.rip, i4) :: (s2.rip, i8) :: (s3.rip, i13) ::
        ((s4.rip, i18 disp0) :: (trC0 ++ trPost)) by simp [trace, trPre]]
    rw [closes_cons_plain rfl rfl, closes_cons_plain rfl rfl, closes_cons_plain rfl rfl, closes_cons_plain rfl rfl]
    exact hcl_call
  have hs5_read_slot_val : s5.mem.readSize .q (s5.regs.get .rdi + 48#64) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 48#64) := by
    rw [hrdi5, hrdi0]
    apply readSize_q_eq_of_bytes; intro j hj
    rw [hs5_out _ (by
      intro hs; apply (hBaseAdm.stackApart _ hs).2.1
      change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) _
      have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      have hfitS := hentry.2.1; unfold Fits at hfitS
      rw [show (48#64 : Val) = BitVec.ofNat 64 48 from rfl, addr_add_nat a.state 48 (by omega), addr_add_nat (a.state + 48) j (by omega)]
      unfold Within; rw [addr_toNat_of_lt (by omega)]; omega), hBaseAdm.memory]
  have hlen_eq : trace.length = 13 + (if (e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 48#64) >>>
      Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) < 1#64) then 25 else 24) := by
    simp only [trace, trPre, trPost, List.length_append, List.length_cons, List.length_nil]
    rw [htrC0_len, hs5_read_slot_val]; omega
  have hlen_le : trace.length ≤ stepBound m a := by
    rw [hlen_eq]; dsimp [stepBound]
    by_cases hif : (e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 48#64) >>>
        Flags.shiftCount .q (if a.preset = .mainnet then 5#8 else 3#8) < 1#64) <;> simp [hif]
  have hOut : HoldsU64 fFinal.mem.read a.out (GetPreviousEpoch.ref a.preset m a.state - finalizedEpoch a.preset m a.state) := by
    have hle : finalizedEpoch a.preset m a.state ≤ GetPreviousEpoch.ref a.preset m a.state := hentry.2.2.2.2.2
    have hlt_prev : GetPreviousEpoch.ref a.preset m a.state < 2 ^ 64 := GetPreviousEpoch.ref_lt a.preset m a.state
    refine ⟨by omega, ?_⟩
    unfold u64At
    rw [hmemF, hmem12, hmem11, hmem10_eq]
    have hfitO := hentry.2.2.2.1; unfold Fits at hfitO
    rw [readLE_writeN fc0.mem a.out 8 _ hfitO (by omega), BitVec.toNat_ofNat,
      show (256 : Nat) ^ 8 = 2 ^ 64 by decide, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  have hUnch : ∀ q, ¬Within a.out 8 q → ¬stack e q → fFinal.mem.read q = m q := fun q hnw hns => by
    rw [hmemF, hmem12, hmem11]; exact hs10_out q hnw hns
  have hRax : fFinal.regs.get .rax = addr Status.OK := by
    rw [hotherF .rax (by decide), hrax12]; rfl
  have hRet : Returned e fFinal := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hripF, hs12_ret_val]
    · rw [hrspF, hrsp12']; rfl
    · intro g hg
      have hg_ne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_ne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_ne_rdi : g ≠ .rdi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_ne_rsi : g ≠ .rsi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hotherF g hg_ne_rsp, hother12 g hg_ne_rsp, hother11 g hg_ne_rax, hregs10,
        hother9 g hg_ne_rsi, hother8 g hg_ne_rax, hother7 g hg_ne_rax, hother6 g hg_ne_rdi]
      exact hfc0_saved g hg
    · rw [hdfF]; exact hdf12'
  -- Trace observations (`reads`, `writes`, `calls`, `stackUse`)
  let obsPre : List (Cpu × Instr) := [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18 disp0)]
  let obsC0 : List (Cpu × Instr) := observe s5 (trC0.map Prod.snd)
  let obsPost : List (Cpu × Instr) :=
    [(fc0, i23), (s6, i27), (s7, i32 a.preset), (s8, i39), (s9, i44), (s10, i47), (s11, i49), (s12, i53)]
  have hobs_eq : observe e.cpu (trace.map Prod.snd) = obsPre ++ obsC0 ++ obsPost := by
    have h1 : X86.step i0 e.cpu = s1 := rfl
    have h2 : X86.step i4 s1 = s2 := rfl
    have h3 : X86.step i8 s2 = s3 := rfl
    have h4 : X86.step i13 s3 = s4 := rfl
    have h5 : X86.step (i18 disp0) s4 = s5 := rfl
    have h6 : X86.step i23 fc0 = s6 := rfl
    have h7 : X86.step i27 s6 = s7 := rfl
    have h8 : X86.step (i32 a.preset) s7 = s8 := rfl
    have h9 : X86.step i39 s8 = s9 := rfl
    have h10 : X86.step i44 s9 = s10 := rfl
    have h11 : X86.step i47 s10 = s11 := rfl
    have h12 : X86.step i49 s11 = s12 := rfl
    simp only [trace, trPre, trPost, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append, observe_append]
    simp only [observe, List.foldl_append, List.foldl, h1, h2, h3, h4, h5, htrC0_fold,
      h6, h7, h8, h9, h10, h11, h12]
    rfl
  have hstk_at_rsp_in : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun j hj => by
    rw [show e.cpu.regs.get .rsp + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 96#64 + BitVec.ofNat 64 (96 + j) by
      simpa using bv64_sub_add_eq (e.cpu.regs.get .rsp) 0 j (by omega)]
    exact hstackIn _ (by omega)
  have hstk_at_sub40_in : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := fun j hj => by
    rw [bv64_sub_add_eq (e.cpu.regs.get .rsp) 40 j (by omega)]; exact hstackIn _ (by omega)
  have hstk_at_sub32_in : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := fun j hj => by
    rw [bv64_sub_add_eq (e.cpu.regs.get .rsp) 32 j (by omega)]; exact hstackIn _ (by omega)
  have hstk_at_sub24_in : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 24#64 + BitVec.ofNat 64 j) := fun j hj => by
    rw [bv64_sub_add_eq (e.cpu.regs.get .rsp) 24 j (by omega)]; exact hstackIn _ (by omega)
  have hstk_at_sub48_in : ∀ j < 8, stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := fun j hj => by
    rw [bv64_sub_add_eq (e.cpu.regs.get .rsp) 48 j (by omega)]; exact hstackIn _ (by omega)
  have hpre_acc : accessList obsPre =
      [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩, ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by
    simp [obsPre, accessList, accessOf, i0, i4, i8, i13, i18, dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hpost_acc : accessList obsPost =
      [⟨false, fc0.regs.get .rsp, 8⟩, ⟨false, s6.regs.get .rsp + 16#64, 8⟩,
       ⟨false, s7.regs.get .rdi + finDisp a.preset, 8⟩, ⟨false, s8.regs.get .rsp + 8#64, 8⟩,
       ⟨true, s9.regs.get .rsi, 8⟩, ⟨false, s12.regs.get .rsp, 8⟩] := by
    simp [obsPost, accessList, accessOf, i23, i27, i32, i39, i44, i47, i49, i53,
      dataAccesses, operandAccess, Ea.addr, Ea.offset]
  have hpre_r : dataBytes e false obsPre = [] := by unfold dataBytes; rw [hpre_acc]; rfl
  have hpre_w : dataBytes e true obsPre = [] := by
    have hflt : (accessList obsPre).filter (·.write == true) =
        [⟨true, s1.regs.get .rsp, 8⟩, ⟨true, s2.regs.get .rsp + 8#64, 8⟩, ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by
      rw [hpre_acc]; rfl
    unfold dataBytes; rw [hflt]
    apply filter_stack_addresses_nil; intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · rw [hrsp1]; exact hstk_at_sub40_in j hj
    · rw [hrsp2, bv64_sub_40_add_8]; exact hstk_at_sub32_in j hj
    · rw [hrsp4, bv64_sub_40_sub_8]; exact hstk_at_sub48_in j hj
  have hpost_r : dataBytes e false obsPost =
      ((List.range 8).map (fun k => e.cpu.regs.get .rdi + finDisp a.preset + BitVec.ofNat 64 k)).filter
        (fun q => !decide (stack e q) && !decide (code e q)) := by
    have hflt : (accessList obsPost).filter (·.write == false) =
        [⟨false, fc0.regs.get .rsp, 8⟩, ⟨false, s6.regs.get .rsp + 16#64, 8⟩,
         ⟨false, s7.regs.get .rdi + finDisp a.preset, 8⟩, ⟨false, s8.regs.get .rsp + 8#64, 8⟩,
         ⟨false, s12.regs.get .rsp, 8⟩] := by
      rw [hpost_acc]; rfl
    unfold dataBytes; rw [hflt]
    have h1_nil : (DataAccess.addresses ⟨false, fc0.regs.get .rsp, 8⟩).filter
        (fun q => !decide (stack e q) && !decide (code e q)) = [] := by
      simpa using filter_stack_addresses_nil e [⟨false, fc0.regs.get .rsp, 8⟩] fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd; rw [hfc0_rsp]; exact hstk_at_sub40_in j hj
    have h2_nil : (DataAccess.addresses ⟨false, s6.regs.get .rsp + 16#64, 8⟩).filter
        (fun q => !decide (stack e q) && !decide (code e q)) = [] := by
      simpa using filter_stack_addresses_nil e [⟨false, s6.regs.get .rsp + 16#64, 8⟩] fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd; rw [hrsp6, bv64_sub_40_add_16]; exact hstk_at_sub24_in j hj
    have h4_nil : (DataAccess.addresses ⟨false, s8.regs.get .rsp + 8#64, 8⟩).filter
        (fun q => !decide (stack e q) && !decide (code e q)) = [] := by
      simpa using filter_stack_addresses_nil e [⟨false, s8.regs.get .rsp + 8#64, 8⟩] fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd; rw [hrsp8, bv64_sub_40_add_8]; exact hstk_at_sub32_in j hj
    have h5_nil : (DataAccess.addresses ⟨false, s12.regs.get .rsp, 8⟩).filter
        (fun q => !decide (stack e q) && !decide (code e q)) = [] := by
      simpa using filter_stack_addresses_nil e [⟨false, s12.regs.get .rsp, 8⟩] fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd; rw [hrsp12']; exact hstk_at_rsp_in j hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      h1_nil, h2_nil, h4_nil, h5_nil, List.nil_append, List.append_nil]
    rw [hrdi7, hrdi0]; rfl
  have hpost_w : dataBytes e true obsPost =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun q => !decide (stack e q) && !decide (code e q)) := by
    have hflt : (accessList obsPost).filter (·.write == true) = [⟨true, s9.regs.get .rsi, 8⟩] := by
      rw [hpost_acc]; rfl
    unfold dataBytes; rw [hflt]
    simp [DataAccess.addresses, hrsi9', hrsi0]
  have hReads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
      (((List.range 8).map (fun k => e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)) ++
       ((List.range 8).map (fun k => e.cpu.regs.get .rdi + finDisp a.preset + BitVec.ofNat 64 k))).filter
        (fun q => !decide (stack e q) && !decide (code e q)) := by
    rw [hobs_eq, dataBytes_append, dataBytes_append, hpre_r, htrC0_reads, hpost_r, hrdi5, hrdi0]
    simp [List.filter_append]
  have hWrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun q => !decide (stack e q) && !decide (code e q)) := by
    rw [hobs_eq, dataBytes_append, dataBytes_append, hpre_w, htrC0_writes, hpost_w]; simp
  have hCalls : calls e (observe e.cpu (trace.map Prod.snd)) =
      ["lantern_get_previous_epoch", "lantern_get_current_epoch", "lantern_saturating_sub"] := by
    have hpre_c : calls e obsPre = ["lantern_get_previous_epoch"] := by
      simp only [obsPre, calls, List.filterMap_cons, List.filterMap_nil, callName]
      change [e.calleeName (s4.rip + BitVec.ofNat 64 5 + disp0)] = _
      rw [hpc4, bv64_add_18_5_sub_23, hC0Name]
    have hpost_c : calls e obsPost = [] := by simp [obsPost, calls, callName]
    rw [hobs_eq, calls_append, calls_append, hpre_c, htrC0_calls, hpost_c]; rfl
  have hStack : stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 104 := by
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_eq] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [obsPre, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [val_rsp_diff_8]; omega
      · dsimp only; rw [hrsp1, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp2, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp3, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp4, val_rsp_diff_48]; omega
    · rcases htrC0_rsp x hx with h | h | h
      · rw [h, hrsp5', val_rsp_diff_56]; omega
      · rw [h, hrsp5', bv64_sub_48_sub_40, val_rsp_diff_96]; omega
      · rw [h, hrsp5', bv64_sub_48_sub_48, val_rsp_diff_104]; omega
    · simp only [obsPost, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; rw [hfc0_rsp, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp6, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp7, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp8, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp9, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp10, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp11, val_rsp_diff_48]; omega
      · dsimp only; rw [hrsp12', val_rsp_diff_8]; omega
  exact ⟨fFinal, trace, hrun, hcl, hlen_le, hOut, hUnch, hRax, hRet, hReads, hWrites, hCalls, hStack, hlen_eq⟩

/-! ### Exported Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry ⟨⟨_, hBaseAdm, hbound⟩, hCalleePreset⟩
  change Lantern.Proofs.X86_64.Contract.Env at e
  obtain ⟨f, trace, hrun, hcl, hlen, hOut, hUnch, hRax, hRet, hReads, hWrites, hCalls, hStack, _⟩ :=
    eval_fn e m a hBaseAdm hbound hCalleePreset hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  have hres : spec.result m a (project e f trace).status (project e f trace).after := by
    dsimp only [spec]
    rw [GetFinalityDelay.result_iff hentry.2.2.2.2.2]
    exact ⟨by simpa [project, Status.OK] using congrArg BitVec.toNat hRax, hOut⟩
  refine ⟨⟨hres, ?_, ?_, fun p hnw _ hnst => hUnch p hnw hnst,
    fun h => absurd (by simpa [project, Status.OK] using congrArg BitVec.toNat hRax) h,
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
    simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    have hrdi : e.cpu.regs.get .rdi = addr a.state := by
      simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList])
    have hfitS := hentry.2.1; unfold Fits at hfitS
    rcases hp with ⟨⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩, _⟩
    · have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) (e.cpu.regs.get .rdi + 48#64 + BitVec.ofNat 64 k)
      rw [hrdi, show (48#64 : Val) = BitVec.ofNat 64 48 from rfl,
        addr_add_nat a.state 48 (by omega), addr_add_nat (a.state + 48) k (by omega)]
      unfold Within; rw [addr_toNat_of_lt (by omega)]; omega
    · have hoff_le : finalizedCheckpointEpochOffset a.preset + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) (e.cpu.regs.get .rdi + finDisp a.preset + BitVec.ofNat 64 k)
      have hsum : e.cpu.regs.get .rdi + finDisp a.preset + BitVec.ofNat 64 k =
          addr (a.state + finalizedCheckpointEpochOffset a.preset + k) := by
        rw [hrdi]; apply BitVec.eq_of_toNat_eq
        have hk_lt : k < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_add, addr_toNat_of_lt (by omega), finDisp_toNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt, addr_toNat_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsum]; unfold Within; rw [addr_toNat_of_lt (by omega)]; omega
  · intro c hc
    change c ∈ calls e (observe e.cpu (trace.map Prod.snd)) at hc
    rw [hCalls] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [spec]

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
  have hslot_eq : e1.cpu.mem.readSize .q (e1.cpu.regs.get .rdi + 48#64) =
      e2.cpu.mem.readSize .q (e2.cpu.regs.get .rdi + 48#64) := by
    rw [← hsame_rdi]
    apply readSize_q_eq_of_bytes; intro j hj
    have hrdi1 : e1.cpu.regs.get .rdi = addr a.state := by
      simpa [argsList, sysvArgRegs] using hadm1.argValues 0 (by simp [argsList])
    rw [hadm1.memory, hadm2.memory, hrdi1]
    apply hnonsec _ _ (by simp [spec])
    change Within a.state (GetCurrentEpoch.beaconStateMinBytes a.preset)
      (addr a.state + 48#64 + BitVec.ofNat 64 j)
    have hmin : 48 + 8 ≤ GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hfitS := ent1.2.1; unfold Fits at hfitS
    rw [show (48#64 : Val) = BitVec.ofNat 64 48 from rfl,
      addr_add_nat a.state 48 (by omega), addr_add_nat (a.state + 48) j (by omega)]
    unfold Within; rw [addr_toNat_of_lt (by omega)]; omega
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
  · simp only [project, hlen1, hlen2, hslot_eq]

/-! ### Non-vacuity Witness -/

section Witness

private def wBase : Val := 0x10000#64
private def wC0Base : Val := 0x10100#64
private def wC1Base : Val := 0x10200#64
private def wC2Base : Val := 0x10300#64
private def wC3Base : Val := 0x10400#64
private def wDisp0 : Val := wC0Base - (wBase + 23#64)
private def wDisp1 : Val := wC1Base - (wC0Base + 18#64)
private def wDisp2 : Val := wC2Base - (wC0Base + 46#64)
private def wDisp3 : Val := wC3Base - (wC1Base + 9#64)
private def wCallerBytes : ByteArray := linkedBytes .minimal wDisp0
private def wC0Bytes : ByteArray := c0LinkedBytes wDisp1 wDisp2
private def wC1Bytes : ByteArray := c1LinkedBytes wDisp3
private def wC2Bytes : ByteArray := c2Bytes
private def wC3Bytes : ByteArray := c3Bytes .minimal
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000⟩
private def wRsp : Val := 0x400008#64

private def wMem : Mem :=
  { bytes :=
      ((List.range wCallerBytes.size).map fun i => (wBase + BitVec.ofNat 64 i, wCallerBytes[i]!.toBitVec)) ++
      ((List.range wC0Bytes.size).map fun i => (wC0Base + BitVec.ofNat 64 i, wC0Bytes[i]!.toBitVec)) ++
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
    textSize := (presetBytes .minimal).size
    fetch := combinedFetch .minimal wDisp0 wDisp1 wDisp2 wDisp3 wBase wC0Base wC1Base wC2Base wC3Base
    loaded := fun mem =>
      bytesLoaded wCallerBytes wBase mem ∧
      bytesLoaded wC0Bytes wC0Base mem ∧
      bytesLoaded wC1Bytes wC1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes mem ∧
      Lantern.X86_64.lantern_saturating_sub.bytesLoaded wC2Base mem
    valid := True
    calleeName := fun a =>
      if a == wC0Base then "lantern_get_previous_epoch"
      else if a == wC1Base then "lantern_get_current_epoch"
      else if a == wC2Base then "lantern_saturating_sub"
      else if a == wC3Base then "lantern_compute_epoch_at_slot"
      else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104
        executable := fun p =>
          (p - wBase).toNat < (presetBytes .minimal).size ∨
          (p - wC0Base).toNat < 51 ∨
          (p - wC1Base).toNat < 9 ∨
          (p - wC2Base).toNat < c2Bytes.size ∨
          (p - wC3Base).toNat < wC3Bytes.size }
    bound := 104
    entryOffset := 0 }

private theorem wLoaded :
    bytesLoaded wCallerBytes wBase wMem ∧
    bytesLoaded wC0Bytes wC0Base wMem ∧
    bytesLoaded wC1Bytes wC1Base wMem ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes wMem ∧
    Lantern.X86_64.lantern_saturating_sub.bytesLoaded wC2Base wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩,
    ⟨by decide, fun k => ⟨?_, ?_⟩⟩, fun j hj => ?_, fun k => ?_⟩
  · have hDec : ∀ j : Fin wCallerBytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wCallerBytes.size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wCallerBytes[j.val]).toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC0Bytes.size, canonical (wC0Base + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wC0Bytes.size,
        wMem.read (wC0Base + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (wC0Bytes[j.val]).toNat := by decide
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
  refine ⟨rfl, rfl, rfl, wC0Base, wC1Base, wC2Base, wC3Base,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase wC3Base; decide,
    by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro q hq; refine ⟨trivial, Or.inr (Or.inl hq), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104)
    unfold Within wArgs wC0Base wRsp at *; dsimp only at *
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hq; refine ⟨trivial, Or.inr (Or.inr (Or.inl hq)), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104)
    unfold Within wArgs wC1Base wRsp at *; dsimp only at *
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hq; refine ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inl hq))), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104)
    unfold Within wArgs wC2Base wRsp at *; dsimp only at *; rw [c2Bytes_size] at hq
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hq; refine ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inr hq))), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104)
    unfold Within wArgs wC3Base wRsp at *; dsimp only at *; rw [c3Bytes_size] at hq
    intro hbad; rcases hbad with hw | hst <;> bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [presetBytes_size] at hc
    unfold wC0Base at *; bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [presetBytes_size] at hc
    unfold wC1Base at *; bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [presetBytes_size] at hc
    rw [c2Bytes_size]; unfold wC2Base at *; bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [presetBytes_size] at hc
    rw [c3Bytes_size]; unfold wC3Base at *; bv_omega
  · intro q _; unfold wC0Base wC1Base at *; bv_omega
  · intro q _; rw [c2Bytes_size]; unfold wC0Base wC2Base at *; bv_omega
  · intro q _; rw [c3Bytes_size]; unfold wC0Base wC3Base at *; bv_omega
  · intro q _; rw [c2Bytes_size]; unfold wC1Base wC2Base at *; bv_omega
  · intro q _; rw [c3Bytes_size]; unfold wC1Base wC3Base at *; bv_omega
  · intro q h2; rw [c2Bytes_size] at h2; rw [c3Bytes_size]; unfold wC2Base wC3Base at *; bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset⟩⟩
  · show entry wM wArgs
    refine ⟨by decide, by unfold Fits GetCurrentEpoch.beaconStateMinBytes wArgs; decide,
      by decide, by unfold Fits wArgs; decide, by unfold Apart GetCurrentEpoch.beaconStateMinBytes wArgs; decide, ?_⟩
    unfold finalizedEpoch GetPreviousEpoch.ref GetCurrentEpoch.stateAt
    simp [wM, wMem, wArgs, u64At, readLE, byteAt, finalizedCheckpointEpochOffset, GetCurrentEpoch.beaconStateSlotOffset,
      EthLib.Consensus.getPreviousEpoch, EthLib.Consensus.getCurrentEpoch, EthLib.Consensus.computeEpochAtSlot]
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
        stackPerm := fun p hs => ⟨trivial, Or.inr (by change (p - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104 at hs; exact hs)⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 104)).toNat < 104 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [presetBytes_size] at hcode; bv_omega
      · change ¬Within wArgs.state (GetCurrentEpoch.beaconStateMinBytes wArgs.preset) p
        unfold Within wArgs GetCurrentEpoch.beaconStateMinBytes; dsimp only; bv_omega
      · change ¬Within wArgs.out 8 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [presetBytes_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_finality_delay

namespace Lantern.X86_64.lantern_get_finality_delay

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetFinalityDelay.Args :=
  Lantern.Proofs.X86_64.lantern_get_finality_delay.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetFinalityDelay.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_finality_delay.stepBound

abbrev equal :
    Lantern.Reference.GetFinalityDelay.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_finality_delay.equal

abbrev publicTrace :
    Lantern.Reference.GetFinalityDelay.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_finality_delay.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetFinalityDelay.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_finality_delay.nonVacuity

end Lantern.X86_64.lantern_get_finality_delay
