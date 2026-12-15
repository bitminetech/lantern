import LanternReference.ActiveInputs
import X86.Theorems
import X86.Effects
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetCurrentEpoch
import LanternReference.GetTotalActiveBalance
import LanternModels.X86_64.lantern_compute_epoch_at_slotImage
import LanternModels.X86_64.lantern_get_current_epochImage
import LanternModels.X86_64.lantern_get_total_active_balanceImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_get_current_epoch.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_total_active_balance` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.X86_64.lantern_get_current_epoch.equal` across the `call` at `+0x1c`.
-/
namespace Lantern.Proofs.X86_64.lantern_get_total_active_balance

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_total_active_balance
open Lantern.Reference
open Lantern.Reference.GetTotalActiveBalance
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

def stepBound : Memory → Args → Nat := fun m a => 44 + 10 * validatorsCount m a

private abbrev i0   : Instr := ⟨.push .q (.reg .rbx), 1⟩
private abbrev i1   : Instr := ⟨.push .q (.reg .rbp), 1⟩
private abbrev i2   : Instr := ⟨.push .q (.reg .r12), 2⟩
private abbrev i4   : Instr := ⟨.push .q (.reg .r13), 2⟩
private abbrev i6   : Instr := ⟨.push .q (.reg .r14), 2⟩
private abbrev i8   : Instr := ⟨.push .q (.reg .r15), 2⟩
private abbrev i10  : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 0x38#64), 4⟩
private abbrev i14  : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
private abbrev i17  : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
private abbrev i20  : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
private abbrev i23  : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 0x20#64 }, 5⟩
private abbrev i28 (disp1 : Val) : Instr := ⟨.call (.rel disp1), 5⟩
private abbrev i33  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rbp }), 4⟩
private abbrev i37  : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 8#64), 4⟩
private abbrev i41 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rdx) (.mem { base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset p) }), 7⟩
private abbrev i48 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset p) }), 7⟩
private abbrev i55  : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩
private abbrev i58  : Instr := ⟨.lea .q .r8 { base := none, index := some .rdx, scale := .s8, disp := 0x18#64 }, 8⟩
private abbrev i66  : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private abbrev i69  : Instr := ⟨.jcc .b 0x64#64, 2⟩
private abbrev i71  : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 0x20#64 }), 5⟩
private abbrev i76  : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i78  : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
private abbrev i81  : Instr := ⟨.jcc .e 0x21#64, 2⟩
private abbrev i83  : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rcx, disp := BitVec.ofNat 64 validatorActivationEpochOffset }), 4⟩
private abbrev i87  : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rsi), 3⟩
private abbrev i90  : Instr := ⟨.jcc .a 0x0c#64, 2⟩
private abbrev i92  : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .rcx, disp := BitVec.ofNat 64 validatorExitEpochOffset }), 4⟩
private abbrev i96  : Instr := ⟨.jcc .ae 6#64, 2⟩
private abbrev i98  : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .rcx, disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset }), 4⟩
private abbrev i102 : Instr := ⟨.jcc .b 0x2f#64, 2⟩
private abbrev i104 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 0x80#64), 7⟩
private abbrev i111 : Instr := ⟨.un .dec .q (.reg .rdx), 3⟩
private abbrev i114 : Instr := ⟨.jcc .ne 0xffffffffffffffdf#64, 2⟩
private abbrev i116 : Instr := ⟨.mov .q (.reg .r8) (.imm (BitVec.ofNat 64 effectiveBalanceIncrement)), 7⟩
private abbrev i123 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
private abbrev i126 : Instr := ⟨.cmov .be .q .rax (.reg .r8), 4⟩
private abbrev i130 : Instr := ⟨.mov .q (.mem { base := some .r12 }) (.reg .rax), 4⟩
private abbrev i134 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i136 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x38#64), 4⟩
private abbrev i140 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev i142 : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev i144 : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev i146 : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev i148 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev i149 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev i150 : Instr := ⟨.ret, 1⟩
private abbrev i151 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev i156 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x38#64), 4⟩
private abbrev i160 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev i162 : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev i164 : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev i166 : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev i168 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev i169 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev i170 : Instr := ⟨.ret, 1⟩
private abbrev i171 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
private abbrev i176 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x38#64), 4⟩
private abbrev i180 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev i182 : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev i184 : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev i186 : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev i188 : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev i189 : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev i190 : Instr := ⟨.ret, 1⟩

def instrAt (disp1 : Val) (p : Preset) : Nat → Option Instr
  | 0   => some i0
  | 1   => some i1
  | 2   => some i2
  | 4   => some i4
  | 6   => some i6
  | 8   => some i8
  | 10  => some i10
  | 14  => some i14
  | 17  => some i17
  | 20  => some i20
  | 23  => some i23
  | 28  => some (i28 disp1)
  | 33  => some i33
  | 37  => some i37
  | 41  => some (i41 p)
  | 48  => some (i48 p)
  | 55  => some i55
  | 58  => some i58
  | 66  => some i66
  | 69  => some i69
  | 71  => some i71
  | 76  => some i76
  | 78  => some i78
  | 81  => some i81
  | 83  => some i83
  | 87  => some i87
  | 90  => some i90
  | 92  => some i92
  | 96  => some i96
  | 98  => some i98
  | 102 => some i102
  | 104 => some i104
  | 111 => some i111
  | 114 => some i114
  | 116 => some i116
  | 123 => some i123
  | 126 => some i126
  | 130 => some i130
  | 134 => some i134
  | 136 => some i136
  | 140 => some i140
  | 142 => some i142
  | 144 => some i144
  | 146 => some i146
  | 148 => some i148
  | 149 => some i149
  | 150 => some i150
  | 151 => some i151
  | 156 => some i156
  | 160 => some i160
  | 162 => some i162
  | 164 => some i164
  | 166 => some i166
  | 168 => some i168
  | 169 => some i169
  | 170 => some i170
  | 171 => some i171
  | 176 => some i176
  | 180 => some i180
  | 182 => some i182
  | 184 => some i184
  | 186 => some i186
  | 188 => some i188
  | 189 => some i189
  | 190 => some i190
  | _   => none

def linkedBytes (disp1 : Val) (p : Preset) : ByteArray :=
  let base := match p with | .mainnet => bytes0 | .minimal => bytes1
  let b0 := UInt8.ofNat disp1.toNat
  let b1 := UInt8.ofNat (disp1.toNat >>> 8)
  let b2 := UInt8.ofNat (disp1.toNat >>> 16)
  let b3 := UInt8.ofNat (disp1.toNat >>> 24)
  base.extract 0 29 ++ ByteArray.mk #[b0, b1, b2, b3] ++ base.extract 33 191

private theorem bytes0_size : bytes0.size = 191 := by decide +kernel
private theorem bytes1_size : bytes1.size = 191 := by decide +kernel
private theorem extract0_size : (bytes0.extract 0 29).size = 29 ∧ (bytes1.extract 0 29).size = 29 := by decide +kernel
private theorem extract33_size : (bytes0.extract 33 191).size = 158 ∧ (bytes1.extract 33 191).size = 158 := by decide +kernel

theorem linkedBytes_size (disp1 : Val) (p : Preset) : (linkedBytes disp1 p).size = 191 := by
  have hmid : (ByteArray.mk #[UInt8.ofNat disp1.toNat, UInt8.ofNat (disp1.toNat >>> 8),
      UInt8.ofNat (disp1.toNat >>> 16), UInt8.ofNat (disp1.toNat >>> 24)]).size = 4 := rfl
  cases p <;> simp only [linkedBytes, ByteArray.size_append]
  · rw [extract0_size.1, extract33_size.1, hmid]
  · rw [extract0_size.2, extract33_size.2, hmid]

abbrev c1Bytes := Lantern.Models.X86_64.lantern_get_current_epoch.bytes0
abbrev c1LinkedBytes := Lantern.Proofs.X86_64.lantern_get_current_epoch.linkedBytes
abbrev c1InstrAt := Lantern.Proofs.X86_64.lantern_get_current_epoch.instrAt
abbrev c1Fetch := Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch
abbrev c3Bytes (p : Preset) := Lantern.X86_64.lantern_compute_epoch_at_slot.presetBytes p

def combinedFetch (disp1 disp3 base c1Base c3Base : Val) (p : Preset) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp1 p) (instrAt disp1 p) base s with
  | some i => some i
  | none => c1Fetch disp3 c1Base c3Base p s

def LinkedAt (e : Contract.Env) (p : Preset) (c1Base c3Base : Val) : Prop :=
    let disp1 := c1Base - (e.base + 33#64)
    let disp3 := c3Base - (c1Base + 9#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp3 = (disp3.setWidth 32).signExtend 64 ∧
    canonical c1Base = true ∧
    canonical c3Base = true ∧
    c1Base.toNat + 9 ≤ 2 ^ 64 ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base (c3Bytes p).size ∧
    e.calleeName c1Base = "lantern_get_current_epoch" ∧
    (∀ q, (q - c1Base).toNat < 9 →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, (q - c3Base).toNat < (c3Bytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - c1Base).toNat < 9)) ∧
    (∀ q, code e q → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    (∀ q, (q - c1Base).toNat < 9 → ¬((q - c3Base).toNat < (c3Bytes p).size)) ∧
    e.fetch = combinedFetch disp1 disp3 e.base c1Base c3Base p ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes disp1 p) e.base mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) mem)

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ c1Base c3Base : Val, LinkedAt e p c1Base c3Base

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def FullArgumentPlacement (e : Contract.Env) (a : Args) : Prop :=
  (∀ p, argumentByte a p → ¬stack e p) ∧
  (∀ p, Within a.state a.stateBytes p → e.authority.readable p) ∧
  (∀ p, Within a.scratch a.scratchBytes p → e.authority.readable p ∧ e.authority.writable p) ∧
  (∀ p, Within a.scratch a.scratchBytes p → ¬code e p)

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset ∧ FullArgumentPlacement e a }

/-! ### Fetch Lifting & Trace Closing Helpers -/

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem run_append {fetch : Cpu → Option Instr} {s m f : Cpu} {t1 t2 : List (Val × Instr)}
    (h1 : Run fetch s t1 m) (h2 : Run fetch m t2 f) : Run fetch s (t1 ++ t2) f := by
  induction h1 with
  | nil _ => exact h2
  | step hms hf _ ih => exact .step hms hf (ih h2)

theorem instrAt_lt {disp1 : Val} {p : Preset} {n : Nat} {i : Instr}
    (h : instrAt disp1 p n = some i) :
    n < (linkedBytes disp1 p).size := by
  by_cases hlt : n < 191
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

theorem c3Bytes_size (p : Preset) : (c3Bytes p).size = 13 := by
  cases p <;> decide

theorem c1Fetch_off_lt {disp3 c1Base c3Base : Val} {p : Preset} {s : Cpu} {i : Instr}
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

private theorem fetchAt_caller_lift (disp1 disp3 base c1Base c3Base : Val) (p : Preset)
    {s : Cpu} {i : Instr}
    (hf : fetchAt (linkedBytes disp1 p) (instrAt disp1 p) base s = some i) :
    combinedFetch disp1 disp3 base c1Base c3Base p s = some i := by
  simp [combinedFetch, hf]

private theorem fetchAt_callee1_lift (disp1 disp3 base c1Base c3Base : Val) (p : Preset)
    (hdisj01 : ∀ q, (q - base).toNat < (linkedBytes disp1 p).size → ¬((q - c1Base).toNat < 9))
    (hdisj03 : ∀ q, (q - base).toNat < (linkedBytes disp1 p).size → ¬((q - c3Base).toNat < (c3Bytes p).size))
    (s : Cpu) (i : Instr)
    (hf : c1Fetch disp3 c1Base c3Base p s = some i) :
    combinedFetch disp1 disp3 base c1Base c3Base p s = some i := by
  have hoff := c1Fetch_off_lt hf
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp1 p).size) := by
    intro hc
    rcases hoff with h1 | h3
    · exact hdisj01 s.rip hc h1
    · exact hdisj03 s.rip hc h3
  have hnone0 : fetchAt (linkedBytes disp1 p) (instrAt disp1 p) base s = none := by
    unfold fetchAt; dsimp only
    cases hi0 : instrAt disp1 p (s.rip - base).toNat with
    | none => simp
    | some ins0 => exact absurd (instrAt_lt hi0) hncode
  unfold combinedFetch
  rw [hnone0]
  exact hf

private theorem closes_prefix_noncall_nonret {d : Nat} {pc : Val} {ins : Instr}
    {tr : List (Val × Instr)} (hnc : isCall ins = false) (hnr : isReturn ins = false) :
    closes d ((pc, ins) :: tr) = closes d tr := by
  simp [closes, hnc, hnr]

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

/-! ### BitVec, Stack & Memory Helpers -/

private theorem bv64_add_sub_cancel' (x y : Val) : (x - y) + y = x := by bv_omega

private theorem val_sub_112_add_off_toNat (v : Val) (hge : 112 ≤ v.toNat) (hle : v.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off < 120) :
    (v - 112#64 + BitVec.ofNat 64 off).toNat = v.toNat - 112 + off := by
  have h1 : (v - 112#64).toNat = v.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Val).toNat = 112 from rfl]; exact hge))]
    rfl
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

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

private theorem readN_eq_of_agree (m1 m2 : Mem) :
    ∀ n a, (∀ j < n, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) →
      m1.readN a n = m2.readN a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 : m1.read a = m2.read a := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : ∀ j < n, m1.read (a + 1 + BitVec.ofNat 64 j) = m2.read (a + 1 + BitVec.ofNat 64 j) := by
      intro j hj
      have hj' := h (j + 1) (Nat.succ_lt_succ hj)
      have ha1 : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [ha1]; exact hj'
    simp only [Mem.readN]
    rw [h0, readN_eq_of_agree m1 m2 n (a + 1) hrest]

private theorem readSize_eq_of_agree (m1 m2 : Mem) (sz : Size) (a : Val)
    (hagree : ∀ j < sz.bytes, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize sz a = m2.readSize sz a := by
  apply BitVec.eq_of_toNat_eq
  exact congrArg BitVec.toNat (readN_eq_of_agree m1 m2 sz.bytes a hagree)

private theorem writeN_readSize_outside_within (mem : Mem) (v : Val) (a0 : Nat) (hfit0 : Fits a0 8)
    (p : Val) (hdisj : ∀ j < 8, ¬Within a0 8 (p + BitVec.ofNat 64 j)) :
    (mem.writeN (addr a0) v 8).readSize .q p = mem.readSize .q p := by
  apply readSize_eq_of_agree
  intro j hj
  exact writeN_read_outside_within mem v 8 a0 hfit0 (p + BitVec.ofNat 64 j) (hdisj j hj)

private theorem u64At_eq_of_agree {m1 m2 : Lantern.Reference.Memory} {a : Nat}
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  unfold u64At
  suffices ∀ n off, (∀ j < n, m1 (addr (a + off + j)) = m2 (addr (a + off + j))) →
      readLE m1 (a + off) n = readLE m2 (a + off) n by
    exact this 8 0 (fun j hj => by simpa using h j hj)
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro off hall
    have h0 := hall 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero] at h0
    have hrest := ih (off + 1) (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hall (j + 1) (Nat.succ_lt_succ hj))
    have hrest' : readLE m1 (a + off + 1) n = readLE m2 (a + off + 1) n := by
      simpa [Nat.add_assoc] using hrest
    simp only [readLE, byteAt, h0, hrest']

private theorem val_rsp_sub_diff (rsp : Val) (d : Nat) (hd : d ≤ 112)
    (_hge : 112 ≤ rsp.toNat) (_hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    ((rsp + 8) - (rsp - BitVec.ofNat 64 d)).toNat = d + 8 := by
  have h : (rsp + 8) - (rsp - BitVec.ofNat 64 d) = BitVec.ofNat 64 (d + 8) := by bv_omega
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem val_rsp_plus8_diff (rsp : Val) :
    ((rsp + 8) - rsp).toNat = 8 := by
  have h : (rsp + 8) - rsp = 8#64 := by bv_omega
  rw [h]; decide

private theorem filter_stack_addresses_nil (e : Contract.Env)  (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (ds : List DataAccess)
    (hin : ∀ d ∈ ds, ∀ j < d.bytes, stack e (d.address + BitVec.ofNat 64 j)) :
    ((ds.flatMap DataAccess.addresses).filter fun p => !decide (stack viewer p) && !decide (code viewer p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨d, hd, j, hj, rfl⟩
  simp [incl _ (hin d hd j hj)]

private theorem within_of_add_of_le {base len off n j : Nat}
    (hfit : Fits base len) (hle : off + n ≤ len) (hj : j < n) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  unfold Fits at hfit
  rw [addr_add_nat (base + off) j (by omega)]
  unfold Within
  rw [addr_toNat_of_lt (by omega)]
  omega

private theorem validators_offset_fits (p : Preset) :
    validatorsOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem validators_count_offset_fits (p : Preset) :
    validatorsCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem slot_offset_fits (p : Preset) :
    48 + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem within_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {i : Nat} (hi : i < validatorsCount m a)
    (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) {j : Nat} (hj : j < 8) :
    Within (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)
      (addr (validatorAddr m a i) + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  unfold Fits at hfit_part
  unfold validatorAddr validatorAddrAt validatorsPartOffset at *
  have h1 : validatorMemBytes * i + off + j < validatorMemBytes * validatorsCount m a := by
    have : validatorMemBytes * (i + 1) ≤ validatorMemBytes * validatorsCount m a :=
      Nat.mul_le_mul_left validatorMemBytes hi
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [addr_add_nat _ off (by omega), addr_add_nat _ j (by omega)]
  unfold Within
  rw [addr_toNat_of_lt (by omega)]
  omega

private theorem fits_validator_field (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    {i : Nat} (hi : i < validatorsCount m a) (off : Nat) (hoff : off + 8 ≤ validatorMemBytes) :
    Fits (validatorAddr m a i + off) 8 := by
  unfold Fits at hfit_part ⊢
  unfold validatorAddr validatorAddrAt validatorsPartOffset at *
  have : validatorMemBytes * (i + 1) ≤ validatorMemBytes * validatorsCount m a :=
    Nat.mul_le_mul_left validatorMemBytes hi
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-! ### Instruction Step Helpers -/

private theorem step_push_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.push .q (.reg r), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.regs.get r) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have heq := step_push_reg (s := s) (len := len) .q r (by simp [Live, hlive])
  dsimp only
  rw [heq]
  refine ⟨hlive, ?_, rfl, rfl, ?_, ?_⟩
  · simp [Mem.writeSize, Size.bytes, Cpu.getReg]
  · simp [Size.bytes, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_pop_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) (hr : GPR.rsp ≠ r) :
    let s' := X86.step ⟨.pop .q (.reg r), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rsp → g ≠ r → s'.regs.get g = s.regs.get g) := by
  have heq := step_pop_reg (s := s) (len := len) .q r (by simp [Live, hlive]) hr
  dsimp only
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [Regs.get_set_ne _ _ _ _ hr.symm, Regs.get_set_same]; rfl
  · simp [Regs.get_set_same, Value.writeView_q]
  · intro g hgrsp hgr
    simp [Regs.get_set_ne _ _ _ _ hgr.symm, Regs.get_set_ne _ _ _ _ hgrsp.symm]

private theorem step_mov_reg_reg_q (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_reg .q dst src (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.getReg, Value.writeView_q, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_reg_mem_q (s : Cpu) (dst : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get dst = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_mem_reg_q (s : Cpu) (ea : Ea) (src : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.mem ea) (.reg src), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧ s'.regs = s.regs := by
  have h := step_mov_mem_reg .q ea src (s := s) (len := len) (by simp [Live, hlive]) hlock
  dsimp only; rw [h]
  refine ⟨hlive, ?_, rfl, rfl, rfl⟩
  simp [Mem.writeSize, Size.bytes, Cpu.getReg]

private theorem step_mov_reg_imm_q (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get dst = v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .q dst v (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_reg_imm_d (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d dst v (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_sub_reg_imm_q (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst - v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .sub .q (.reg dst) (.imm v), len⟩ s =
      ((s.setFlags (Flags.sub .q (s.getReg .q dst) (Value.trunc .q v) s.flags)).setReg .q dst
        (Value.trunc .q (s.getReg .q dst - Value.trunc .q v))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult]
  dsimp only; rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_reg_imm_q (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q dst false (.imm v) (s := s) (len := len) (by simp [Live, hlive]) rfl
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_add_reg_reg_q (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q dst src (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_add_reg_mem_q (s : Cpu) (dst : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q dst false (.mem ea) (s := s) (len := len) (by simp [Live, hlive]) hlock
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand, Cpu.readMem]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_lea_q (s : Cpu) (dst : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.lea .q dst ea, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get dst = ea.offset s (s.rip + BitVec.ofNat 64 len) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q dst ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  have hres : Value.writeView .d (s.regs.get r) (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)) = 0#64 := by
    rw [BitVec.xor_self]
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set r (Value.writeView .d (s.regs.get r) _)).get r = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_dec_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.dec .q (s.regs.get r) s.flags ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_dec_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [getReg_q]
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = Flags.sub .q (s.regs.get r) (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags)).setRip
          (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem]
  dsimp only; rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl⟩
  simp [getReg_q]

private theorem step_cmov_q (s : Cpu) (cc : Cc) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov cc .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get dst = (if Cc.eval cc s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov cc .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval cc s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  dsimp only; rw [heq]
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
  dsimp only; rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem cc_b_sub_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult, uval_q]

private theorem cc_ae_sub_q (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp [Nat.not_lt]

private theorem cc_a_sub_q (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult, Value.isZero,
    trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
    beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hne⟩
    have hne' : a.toNat ≠ b.toNat := fun h => hne (by rw [BitVec.eq_of_toNat_eq h]; exact BitVec.sub_self b)
    omega
  · intro hlt
    refine ⟨by omega, ?_⟩
    intro heq
    have hsub : a.toNat - b.toNat = 0 := by
      have h0 : (a - b).toNat = 0 := by rw [heq]; rfl
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))] at h0
      exact h0
    omega

private theorem cc_be_sub_q (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Flags.subResult, Value.isZero,
    trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (hlt | heq)
    · omega
    · have : a = b := by bv_omega
      rw [this]; exact Nat.le_refl _
  · intro hle
    by_cases hlt : a.toNat < b.toNat
    · exact Or.inl hlt
    · right
      have heq : a = b := BitVec.eq_of_toNat_eq (by omega)
      rw [heq, BitVec.sub_self]; rfl

private theorem cc_e_test_q (a : Val) (b : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q (Value.trunc .q (a &&& a)) b f) = decide (a == 0#64) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, BitVec.and_self]
  cases h : a == 0#64 <;> simp_all

private theorem cc_ne_dec_q (v : Val) (f : Flags) :
    Cc.eval .ne (Flags.dec .q v f) = decide (v - 1#64 ≠ 0#64) := by
  simp [Cc.eval, Flags.dec, Flags.fromResult, Flags.subResult, Value.isZero]
  cases h : v - 1#64 == 0#64 <;> simp_all

/-! ### Callee Trace Extraction (`lantern_get_current_epoch`) -/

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
    tr.map Prod.fst = [c1Base, c1Base + 4#64] ++ [c3Base, c3Base + 3#64, c3Base + 7#64, c3Base + 10#64, c3Base + 12#64] ∧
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
      rw [fetchAt_of_loaded (c1LinkedBytes disp3) (c1InstrAt disp3) c1Base s1 4 g4 (hmem1 ▸ hload1) hrip1 rfl
        (by rw [hc1_sz]; simp [g4])]
    rcases hrun1 with _ | ⟨_, hf1', hrun2⟩
    · simp [closes, g0, isReturn, isCall] at hcl
    · rw [hf1] at hf1'; cases hf1'
      let s2 := X86.step g4 s1
      have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hlive1]
      have hcanon2 : canonical (s1.rip + 5#64 + disp3) = true := by
        rw [hrip1, show c1Base + BitVec.ofNat 64 4 + 5#64 + disp3 = c1Base + 9#64 + disp3 by bv_omega,
          hdisp3_eq]
        exact hcanon3
      have hs2_eq : s2 = { s1 with rip := s1.rip + 5#64 + disp3 } := by
        simp [s2, g4, X86.step, hstop1, Cpu.setRipChecked, hcanon2]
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
        intro st off ins hof hripst hdec hldst
        have hnc1 : ¬((st.rip - c1Base).toNat < 9) := by
          intro h1
          have h3 : (st.rip - c3Base).toNat < (c3Bytes p).size := by
            rw [hripst, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), c3Bytes_size]
            exact decodeAt_lt (c3Bytes_size p) hdec
          exact hdisj13 st.rip h1 h3
        have hnone1 : fetchAt (c1LinkedBytes disp3) (c1InstrAt disp3) c1Base st = none := by
          unfold fetchAt; dsimp only
          cases hi : c1InstrAt disp3 (st.rip - c1Base).toNat with
          | none => simp
          | some ins1 => exact absurd (c1InstrAt_lt hi) hnc1
        have hvalid' : Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase c3Base 13 := by
          simpa [c3Bytes_size] using hvalid3
        have hfi := Lantern.X86_64.lantern_compute_epoch_at_slot.fetchImage_at hldst hripst hvalid' hdec hof
        unfold c1Fetch Lantern.Proofs.X86_64.lantern_get_current_epoch.combinedFetch
        rw [hnone1]; exact hfi
      have hf2 : c1Fetch disp3 c1Base c3Base p s2 = some ce0 :=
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
        have hf3 : c1Fetch disp3 c1Base c3Base p s3 = some ce1 :=
          hFetchC3 s3 3 ce1 (by simp [ce1, Lantern.X86_64.lantern_compute_epoch_at_slot.inst1]) hrip3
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
            hFetchC3 s4 7 ce2 (by simp [ce2, Lantern.X86_64.lantern_compute_epoch_at_slot.inst2]) hrip4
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
              rw [hs5_eq, hmem4, hrsi4, hrsi]; simp [Mem.writeSize, Size.bytes]
            have hrip5 : s5.rip = c3Base + BitVec.ofNat 64 10 := by
              rw [hs5_eq, hrip4, BitVec.add_assoc]; rfl
            have hrsp5 : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5_eq]; exact hrsp4
            have hload3_s5 : Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes p) s5.mem := by
              rw [hmem5_eq]
              intro k hk
              have hne : (s.mem.writeN (addr tmpAddr) (s4.regs.get .rax) 8).read (c3Base + BitVec.ofNat 64 k) =
                  s.mem.read (c3Base + BitVec.ofNat 64 k) :=
                writeN_read_outside_within _ _ _ tmpAddr hfitTmp _ (hdisj3 k (by rw [c3Bytes_size] at hk; exact hk))
              rw [hne]; exact hload3 k hk
            have hf5 : c1Fetch disp3 c1Base c3Base p s5 = some ce3 :=
              hFetchC3 s5 10 ce3 (by simp [ce3, Lantern.X86_64.lantern_compute_epoch_at_slot.inst3]) hrip5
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
                  simp [BitVec.xor_self, Value.trunc]
                have hwv : Value.writeView .d (s5.regs.get .rax) 0 = 0 := by
                  simp [Value.writeView, Value.trunc]
                rw [htrunc, hwv] at h
                exact h
              have hlive6 : s6.ms = none := by rw [hs6_eq]; exact hlive5
              have hmem6 : s6.mem = s5.mem := by rw [hs6_eq]
              have hrip6 : s6.rip = c3Base + BitVec.ofNat 64 12 := by
                rw [hs6_eq, hrip5, BitVec.add_assoc]; rfl
              have hrsp6 : s6.regs.get .rsp = s.regs.get .rsp := by
                rw [hs6_eq]; simpa [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)] using hrsp5
              have hf6 : c1Fetch disp3 c1Base c3Base p s6 = some ce4 :=
                hFetchC3 s6 12 ce4 (by simp [ce4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4]) hrip6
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
                    writeN_readSize_outside_within _ _ _ hfitTmp _ hdisjStack
                  rw [hread]; exact hcanonRet
                have hf_eq : X86.step ce4 s6 =
                    { s6.setReg .q .rsp (s6.regs.get .rsp + 8) with
                      rip := s6.mem.readSize .q (s6.regs.get .rsp) } := by
                  dsimp only [ce4, Lantern.X86_64.lantern_compute_epoch_at_slot.inst4]
                  have h := step_ret_taken (s := s6) (len := 1) hlive6 hcanon_ret6
                  simpa [Cpu.readMem] using h
                refine ⟨by rw [hf_eq]; exact hlive6, rfl, ?_, ?_, ?_, ?_, ?_⟩
                · change [s.rip, s1.rip, s2.rip, s3.rip, s4.rip, s5.rip, s6.rip] = _
                  rw [hpc, hrip1, hrip2, hrip3, hrip4, hrip5, hrip6]
                  rfl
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
                · simp only [observe, List.map_cons, List.map_nil]
                  intro x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                · simp only [observe, List.map_cons, List.map_nil]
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


/-- The checked ADD observes the original operands and follows the carry into the
status-4 epilogue without writing either a register besides RAX or any memory. -/
theorem checkedAccumStep (s : Cpu) (base : Val) (hlive : s.ms = none)
    (hpc : s.rip = base + 98#64) (hcanonical : canonical (base + 151#64) = true) :
    let sa := X86.step i98 s
    let sb := X86.step i102 sa
    let x := s.regs.get .rax
    let y := s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 validatorEffectiveBalanceOffset)
    sb.ms = none ∧ sb.mem = s.mem ∧ sb.regs.get .rax = x + y ∧
    (∀ g, g ≠ .rax → sb.regs.get g = s.regs.get g) ∧
    sb.rip = base + (if 2 ^ 64 ≤ x.toNat + y.toNat then 151#64 else 104#64) := by
  intro sa sb x y
  have ha := step_add_reg_mem_q s .rax {base := some .rcx, disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset}
    4 hlive rfl
  have hra : sa.rip = base + 102#64 := by
    rw [ha.2.2.1, hpc, BitVec.add_assoc]; rfl
  have hcarry : Cc.eval .b sa.flags = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
    have hadd := step_add_reg_op .q .rax false
      (.mem { base := some .rcx, disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset })
      (s := s) (len := 4) (by simp [Live, hlive]) (by rfl)
    change Cc.eval .b (X86.step i98 s).flags = _
    rw [hadd]
    simp [Cc.eval, Flags.add, Flags.addCF, Value.uval, Size.bits, getReg_q, Cpu.readOperand,
      Cpu.readMem, Ea.addr, Ea.offset, x, y]
  have hLiveA : Live sa := ha.1
  have hd : sa.rip + BitVec.ofNat 64 2 + 0x2f#64 = base + 151#64 := by
    rw [hra, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have hj := step_jcc .b 0x2f#64 (s := sa) (len := 2) hLiveA
    (fun _ => by rw [hd]; exact hcanonical)
  have hpcj : sb.rip = base + (if 2 ^ 64 ≤ x.toNat + y.toNat then 151#64 else 104#64) := by
    dsimp only [sb, i102]
    rw [hj, hcarry, hra]
    by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat <;> simp [h, BitVec.add_assoc]
  have hb : sb = {sa with rip := sb.rip} := by
    dsimp only [sb, i102]
    rw [hj]
  refine ⟨?_, ?_, ?_, ?_, hpcj⟩
  · rw [hb]; exact ha.1
  · rw [hb]; exact ha.2.1
  · rw [hb]; simpa [x, y, Ea.addr, Ea.offset] using ha.2.2.2.2.1
  · intro g hg; rw [hb]; exact ha.2.2.2.2.2 g hg

private def contribution (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : Nat :=
  if isActiveAt m a idx then validatorEffectiveBalance m a idx else 0

private def iterPrefix (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List Instr :=
  [i83, i87, i90] ++
    (if currentEpoch m a < validatorActivationEpoch m a idx then []
    else if validatorExitEpoch m a idx ≤ currentEpoch m a then [i92, i96]
    else [i92, i96, i98, i102])

def prefixPCs (b : Val) (m : Memory) (a : Args) (idx : Nat) : List Val :=
  [b + 83#64, b + 87#64, b + 90#64] ++
    (if currentEpoch m a < validatorActivationEpoch m a idx then []
    else if validatorExitEpoch m a idx ≤ currentEpoch m a then [b + 92#64, b + 96#64]
    else [b + 92#64, b + 96#64, b + 98#64, b + 102#64])

def loopPCs (b : Val) (m : Memory) (a : Args) : Nat → Nat → Nat → List Val
  | _, _, 0 => []
  | idx, acc, k + 1 =>
    let sum := acc + contribution m a idx
    prefixPCs b m a idx ++ if 2 ^ 64 ≤ sum then []
    else [b + 104#64, b + 111#64, b + 114#64] ++ loopPCs b m a (idx + 1) sum k

def iterReads (m : Lantern.Reference.Memory) (a : Args) (idx : Nat) : List DataAccess :=
  let rAct : DataAccess := ⟨false, addr (validatorAddr m a idx + validatorActivationEpochOffset), 8⟩
  if currentEpoch m a < validatorActivationEpoch m a idx then
    [rAct]
  else
    let rExit : DataAccess := ⟨false, addr (validatorAddr m a idx + validatorExitEpochOffset), 8⟩
    if validatorExitEpoch m a idx ≤ currentEpoch m a then
      [rAct, rExit]
    else
      [rAct, rExit, ⟨false, addr (validatorAddr m a idx + validatorEffectiveBalanceOffset), 8⟩]

def loopReads (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, k + 1 => iterReads m a idx ++ loopReads m a (idx + 1) k


set_option maxHeartbeats 1000000 in
private theorem eval_validator_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) (disp1 : Val)
    (hfetch : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 a.preset off = some ins →
      off + ins.len ≤ 191 →
      e.fetch st = some ins)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hcpu_mem : ∀ p, e.cpu.mem.read p = m p)
    (idx acc : Nat) (s : Cpu)
    (hidx_lt : idx < validatorsCount m a) (hacc : acc < 2 ^ 64) (hlive : s.ms = none)
    (hrip : s.rip = e.base + 83#64)
    (hload0 : bytesLoaded (linkedBytes disp1 a.preset) e.base s.mem)
    (hmem_read : ∀ p, spec.readable m a p → s.mem.read p = m p)
    (hdf : s.flags.df = false)
    (hrcx : s.regs.get .rcx = addr (validatorAddr m a idx))
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 (currentEpoch m a))
    (hrax : s.regs.get .rax = BitVec.ofNat 64 acc) :
    ∃ sf, sf = (iterPrefix m a idx).foldl (fun st i => X86.step i st) s ∧
      Run e.fetch s ((observe s (iterPrefix m a idx)).map fun x => (x.1.rip, x.2)) sf ∧
      (observe s (iterPrefix m a idx)).map (fun z => z.1.rip) = prefixPCs e.base m a idx ∧
      sf.ms = none ∧
      sf.rip = e.base + (if 2 ^ 64 ≤ acc + contribution m a idx then 151#64 else 104#64) ∧
      sf.mem = s.mem ∧ sf.flags.df = false ∧
      sf.regs.get .rax = BitVec.ofNat 64 (acc + contribution m a idx) ∧
      (∀ g, (g ≠ .rax ∧ g ≠ .r8) → sf.regs.get g = s.regs.get g) ∧
      (∀ z ∈ observe s (iterPrefix m a idx),
        z.1.regs.get .rsp = s.regs.get .rsp ∧ isCall z.2 = false ∧ isReturn z.2 = false) ∧
      accessList (observe s (iterPrefix m a idx)) = iterReads m a idx := by
    have hsz := linkedBytes_size disp1 a.preset
    have hload_s : bytesLoaded (linkedBytes disp1 a.preset) e.base s.mem := hload0
    -- Helper to read validator fields via hmem_read
    have hread_act : s.mem.readSize .q (addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorActivationEpochOffset) =
        BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      have hfit := fits_validator_field m a hfit_part hidx_lt validatorActivationEpochOffset (by decide)
      have ha_eq : addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorActivationEpochOffset =
          addr (validatorAddr m a idx + validatorActivationEpochOffset) := by
        unfold Fits at hfit; exact addr_add_nat _ _ (by omega)
      rw [ha_eq]
      rw [readSize_eq_of_agree s.mem e.cpu.mem .q _ (fun j hj => by
        have hw := within_validator_field m a hfit_part hidx_lt validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) hj
        rw [← ha_eq]; rw [hmem_read _ (Or.inr (Or.inl hw)), hcpu_mem])]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hcpu_mem hfit
    have hread_exit : s.mem.readSize .q (addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorExitEpochOffset) =
        BitVec.ofNat 64 (validatorExitEpoch m a idx) := by
      have hfit := fits_validator_field m a hfit_part hidx_lt validatorExitEpochOffset (by decide)
      have ha_eq : addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorExitEpochOffset =
          addr (validatorAddr m a idx + validatorExitEpochOffset) := by
        unfold Fits at hfit; exact addr_add_nat _ _ (by omega)
      rw [ha_eq]
      rw [readSize_eq_of_agree s.mem e.cpu.mem .q _ (fun j hj => by
        have hw := within_validator_field m a hfit_part hidx_lt validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) hj
        rw [← ha_eq]; rw [hmem_read _ (Or.inr (Or.inl hw)), hcpu_mem])]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hcpu_mem hfit
    have hread_eff : s.mem.readSize .q (addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorEffectiveBalanceOffset) =
        BitVec.ofNat 64 (validatorEffectiveBalance m a idx) := by
      have hfit := fits_validator_field m a hfit_part hidx_lt validatorEffectiveBalanceOffset (by decide)
      have ha_eq : addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorEffectiveBalanceOffset =
          addr (validatorAddr m a idx + validatorEffectiveBalanceOffset) := by
        unfold Fits at hfit; exact addr_add_nat _ _ (by omega)
      rw [ha_eq]
      rw [readSize_eq_of_agree s.mem e.cpu.mem .q _ (fun j hj => by
        have hw := within_validator_field m a hfit_part hidx_lt validatorEffectiveBalanceOffset (by unfold validatorEffectiveBalanceOffset validatorMemBytes; omega) hj
        rw [← ha_eq]; rw [hmem_read _ (Or.inr (Or.inl hw)), hcpu_mem])]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hcpu_mem hfit
    -- Step 1: i83: mov 0x68(%rcx), %r8 (83 -> 87)
    have hf83 : e.fetch s = some i83 := by
      exact hfetch s 83 i83 hload_s hrip rfl (by decide)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i83 s := ⟨_, rfl⟩
    have hs1_st := step_mov_reg_mem_q s .r8 { base := some .rcx, disp := BitVec.ofNat 64 validatorActivationEpochOffset } 4 hlive rfl
    have hs1_ea : Ea.addr { base := some .rcx, disp := BitVec.ofNat 64 validatorActivationEpochOffset } s (s.rip + BitVec.ofNat 64 4) =
        addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorActivationEpochOffset := by
      simp [Ea.addr, Ea.offset, hrcx]
    have hs1_live : s1.ms = none := by rw [hs1_raw]; exact hs1_st.1
    have hs1_mem : s1.mem = s.mem := by rw [hs1_raw]; exact hs1_st.2.1
    have hs1_rip : s1.rip = e.base + 87#64 := by
      rw [hs1_raw, hs1_st.2.2.1, hrip, BitVec.add_assoc]; congr 1
    have hs1_df : s1.flags.df = false := by rw [hs1_raw, hs1_st.2.2.2.1]; exact hdf
    have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 (validatorActivationEpoch m a idx) := by
      rw [hs1_raw, hs1_st.2.2.2.2.1, hs1_ea, hread_act]
    have hs1_reg : ∀ g, g ≠ .r8 → s1.regs.get g = s.regs.get g := by
      intro g hg; rw [hs1_raw]; exact hs1_st.2.2.2.2.2 g hg
    have hload_s1 : bytesLoaded (linkedBytes disp1 a.preset) e.base s1.mem := by rw [hs1_mem]; exact hload_s
    -- Step 2: i87: cmp %rsi, %r8 (87 -> 90)
    have hf87 : e.fetch s1 = some i87 := by
      exact hfetch s1 87 i87 hload_s1 hs1_rip rfl (by decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i87 s1 := ⟨_, rfl⟩
    have hstop1 : s1.stopped = false := by simp [Cpu.stopped, hs1_live]
    have hs2_eq : s2 = (s1.setFlags (Flags.sub .q (s1.getReg .q .r8) (s1.getReg .q .rsi) s1.flags)).setRip (s1.rip + 3#64) := by
      rw [hs2_raw]; simp [X86.step, hstop1, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
    have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
    have hs2_mem : s2.mem = s.mem := by rw [hs2_eq]; exact hs1_mem
    have hs2_rip : s2.rip = e.base + 90#64 := by rw [hs2_eq, hs1_rip, BitVec.add_assoc]; rfl
    have hs2_df : s2.flags.df = false := by rw [hs2_eq]; exact hs1_df
    have hs2_regs : s2.regs = s1.regs := by rw [hs2_eq]; rfl
    have hload_s2 : bytesLoaded (linkedBytes disp1 a.preset) e.base s2.mem := by rw [hs2_mem]; exact hload_s
    have hcc90 : Cc.eval .a s2.flags = decide (currentEpoch m a < validatorActivationEpoch m a idx) := by
      rw [hs2_eq]; dsimp only [Cpu.setRip, Cpu.setFlags]
      rw [getReg_q, getReg_q, cc_a_sub_q, hs1_r8, hs1_reg .rsi (by decide), hrsi]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show validatorActivationEpoch m a idx < 2 ^ 64 from Mem.u64At_lt m _)]
    have hf90 : e.fetch s2 = some i90 := by
      exact hfetch s2 90 i90 hload_s2 hs2_rip rfl (by decide)
    by_cases hlt_act : currentEpoch m a < validatorActivationEpoch m a idx
    · have hact_f : isActiveAt m a idx = false := by
        unfold isActiveAt; simp [Nat.not_le.mpr hlt_act]
      have hcc90_t : Cc.eval .a s2.flags = true := by rw [hcc90, decide_eq_true hlt_act]
      have hcan104 : canonical (s2.rip + 2#64 + 0x0c#64) = true := by
        rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 104 (by rw [hsz]; decide)
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i90 s2 := ⟨_, rfl⟩
      have hs3 : s3 = { s2 with rip := e.base + 104#64 } := by
        rw [hs3_raw]; dsimp only [i90]
        rw [step_jcc .a 0x0c#64 (by simp [Live, hs2_live]) (fun _ => hcan104), hcc90_t]
        have h104 : s2.rip + BitVec.ofNat 64 2 + 0x0c#64 = e.base + 104#64 := by
          rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [ite_true, h104]
      have hs3_reg : ∀ g, s3.regs.get g = s1.regs.get g := fun g => by rw [hs3, hs2_regs]
      have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
      have hs3_mem : s3.mem = s.mem := by rw [hs3]; exact hs2_mem
      have hs3_pc : s3.rip = e.base + 104#64 := by rw [hs3]
      have hs3_df : s3.flags.df = false := by rw [hs3]; exact hs2_df
      have hcarry : ¬ 2 ^ 64 ≤ acc + contribution m a idx := by
        simp [contribution, hact_f]
        exact hacc
      have hli : iterPrefix m a idx = [i83, i87, i90] := by simp [iterPrefix, hlt_act]
      rw [hli, ite_eq_right hcarry]
      refine ⟨s3, ?_, ?_, ?_, hs3_live, hs3_pc, hs3_mem, hs3_df, ?_, ?_, ?_, ?_⟩
      · simp [← hs1_raw, ← hs2_raw, ← hs3_raw]
      · simp only [observe, ← hs1_raw, ← hs2_raw, List.map_cons, List.map_nil]
        exact .step hlive hf83 (hs1_raw ▸ .step hs1_live hf87 (hs2_raw ▸ .step hs2_live hf90 (hs3_raw ▸ .nil _)))
      · simp [observe, prefixPCs, hlt_act, hrip, ← hs1_raw, ← hs2_raw,
          hs1_rip, hs2_rip]
      · rw [hs3_reg, hs1_reg .rax (by decide), hrax]; simp [contribution, hact_f]
      · intro g hg; rw [hs3_reg, hs1_reg g hg.2]
      · simp only [observe, List.mem_cons, List.not_mem_nil, or_false, ← hs1_raw, ← hs2_raw]
        rintro z (rfl | rfl | rfl)
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨hs1_reg .rsp (by decide), rfl, rfl⟩
        · exact ⟨by rw [hs2_regs, hs1_reg .rsp (by decide)], rfl, rfl⟩
      · simp only [observe, ← hs1_raw, ← hs2_raw, accessList, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, accessOf, dataAccesses, operandAccess, i83, i87, i90, hs1_ea]
        have hfit := fits_validator_field m a hfit_part hidx_lt validatorActivationEpochOffset (by decide)
        unfold Fits at hfit
        rw [addr_add_nat _ validatorActivationEpochOffset (by omega)]
        simp [iterReads, hlt_act]
    · have hact_ge : validatorActivationEpoch m a idx ≤ currentEpoch m a := Nat.le_of_not_lt hlt_act
      have hcc90_f : Cc.eval .a s2.flags = false := by rw [hcc90, decide_eq_false hlt_act]
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i90 s2 := ⟨_, rfl⟩
      have hs3 : s3 = { s2 with rip := e.base + 92#64 } := by
        rw [hs3_raw]; dsimp only [i90]
        rw [step_jcc .a 0x0c#64 (by simp [Live, hs2_live]) (fun hc => by rw [hcc90_f] at hc; cases hc), hcc90_f]
        have h92 : s2.rip + BitVec.ofNat 64 2 = e.base + 92#64 := by rw [hs2_rip, BitVec.add_assoc]; congr 1
        simp only [Bool.false_eq_true, ↓reduceIte, h92]
      have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
      have hs3_mem : s3.mem = s.mem := by rw [hs3]; exact hs2_mem
      have hs3_rip : s3.rip = e.base + 92#64 := by rw [hs3]
      have hs3_df : s3.flags.df = false := by rw [hs3]; exact hs2_df
      have hs3_reg : ∀ g, s3.regs.get g = s1.regs.get g := fun g => by rw [hs3, hs2_regs]
      have hld_s3 : bytesLoaded (linkedBytes disp1 a.preset) e.base s3.mem := by rw [hs3_mem]; exact hload_s
      -- Step 4: i92: cmp 0x70(%rcx), %rsi (92 -> 96)
      have hf92 : e.fetch s3 = some i92 := by
        exact hfetch s3 92 i92 hld_s3 hs3_rip rfl (by decide)
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i92 s3 := ⟨_, rfl⟩
      have hs4_st := step_cmp_reg_mem_q s3 .rsi { base := some .rcx, disp := BitVec.ofNat 64 validatorExitEpochOffset } 4 hs3_live rfl
      have hs4_ea : Ea.addr { base := some .rcx, disp := BitVec.ofNat 64 validatorExitEpochOffset } s3 (s3.rip + BitVec.ofNat 64 4) =
          addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorExitEpochOffset := by
        simp [Ea.addr, Ea.offset, hs3_reg, hs1_reg .rcx (by decide), hrcx]
      have hs4_live : s4.ms = none := by rw [hs4_raw]; exact hs4_st.1
      have hs4_mem : s4.mem = s.mem := by rw [hs4_raw, hs4_st.2.1]; exact hs3_mem
      have hs4_rip : s4.rip = e.base + 96#64 := by rw [hs4_raw, hs4_st.2.2.1, hs3_rip, BitVec.add_assoc]; congr 1
      have hs4_df : s4.flags.df = false := by rw [hs4_raw, hs4_st.2.2.2.1]; simp [Flags.sub, Flags.fromResult, hs3_df]
      have hs4_regs : s4.regs = s3.regs := by rw [hs4_raw]; exact hs4_st.2.2.2.2
      have hld_s4 : bytesLoaded (linkedBytes disp1 a.preset) e.base s4.mem := by rw [hs4_mem]; exact hload_s
      have hcc96 : Cc.eval .ae s4.flags = decide (validatorExitEpoch m a idx ≤ currentEpoch m a) := by
        rw [hs4_raw, hs4_st.2.2.2.1, hs4_ea, hs3_mem, hread_exit, hs3_reg .rsi, hs1_reg .rsi (by decide), hrsi, cc_ae_sub_q]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a),
          Nat.mod_eq_of_lt (show validatorExitEpoch m a idx < 2 ^ 64 from Mem.u64At_lt m _)]
      have hf96 : e.fetch s4 = some i96 := by
        exact hfetch s4 96 i96 hld_s4 hs4_rip rfl (by decide)
      by_cases hle_exit : validatorExitEpoch m a idx ≤ currentEpoch m a
      · have hact_f : isActiveAt m a idx = false := by
          unfold isActiveAt; simp [Nat.not_lt_of_ge hle_exit]
        have hcc96_t : Cc.eval .ae s4.flags = true := by rw [hcc96, decide_eq_true hle_exit]
        have hcan104 : canonical (s4.rip + 2#64 + 6#64) = true := by
          rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
          exact bytesLoaded_canonical_at hload0 104 (by rw [hsz]; decide)
        obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i96 s4 := ⟨_, rfl⟩
        have hs5 : s5 = { s4 with rip := e.base + 104#64 } := by
          rw [hs5_raw]; dsimp only [i96]
          rw [step_jcc .ae 6#64 (by simp [Live, hs4_live]) (fun _ => hcan104), hcc96_t]
          have h104 : s4.rip + BitVec.ofNat 64 2 + 6#64 = e.base + 104#64 := by
            rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp only [ite_true, h104]
        have hs5_reg : ∀ g, s5.regs.get g = s1.regs.get g := fun g => by rw [hs5, hs4_regs, hs3_reg]
        have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
        have hs5_mem : s5.mem = s.mem := by rw [hs5]; exact hs4_mem
        have hs5_pc : s5.rip = e.base + 104#64 := by rw [hs5]
        have hs5_df : s5.flags.df = false := by rw [hs5]; exact hs4_df
        have hcarry : ¬ 2 ^ 64 ≤ acc + contribution m a idx := by
          simpa [contribution, hact_f] using Nat.not_le_of_lt hacc
        have hli : iterPrefix m a idx = [i83, i87, i90, i92, i96] := by simp [iterPrefix, hlt_act, hle_exit]
        rw [hli, ite_eq_right hcarry]
        refine ⟨s5, ?_, ?_, ?_, hs5_live, hs5_pc, hs5_mem, hs5_df, ?_, ?_, ?_, ?_⟩
        · simp [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
        · simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, List.map_cons, List.map_nil]
          exact .step hlive hf83 (hs1_raw ▸ .step hs1_live hf87 (hs2_raw ▸ .step hs2_live hf90
            (hs3_raw ▸ .step hs3_live hf92 (hs4_raw ▸ .step hs4_live hf96 (hs5_raw ▸ .nil _)))))
        · simp [observe, prefixPCs, hlt_act, hle_exit, hrip, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
          hs1_rip, hs2_rip, hs3_rip, hs4_rip]
        · rw [hs5_reg, hs1_reg .rax (by decide), hrax]; simp [contribution, hact_f]
        · intro g hg; rw [hs5_reg, hs1_reg g hg.2]
        · simp only [observe, List.mem_cons, List.not_mem_nil, or_false, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
          rintro z (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨hs1_reg .rsp (by decide), rfl, rfl⟩
          · exact ⟨by rw [hs2_regs, hs1_reg .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [hs3_reg, hs1_reg .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [hs4_regs, hs3_reg, hs1_reg .rsp (by decide)], rfl, rfl⟩
        · simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, accessList,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
            dataAccesses, operandAccess, i83, i87, i90, i92, i96, hs1_ea, hs4_ea]
          have hfit1 := fits_validator_field m a hfit_part hidx_lt validatorActivationEpochOffset (by decide)
          have hfit2 := fits_validator_field m a hfit_part hidx_lt validatorExitEpochOffset (by decide)
          unfold Fits at hfit1 hfit2
          rw [addr_add_nat _ validatorActivationEpochOffset (by omega),
            addr_add_nat _ validatorExitEpochOffset (by omega)]
          simp [iterReads, hlt_act, hle_exit]
      · have hact_t : isActiveAt m a idx = true := by
          unfold isActiveAt
          exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hact_ge, decide_eq_true (Nat.lt_of_not_le hle_exit)⟩
        have hcc96_f : Cc.eval .ae s4.flags = false := by rw [hcc96, decide_eq_false hle_exit]
        obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i96 s4 := ⟨_, rfl⟩
        have hs5 : s5 = { s4 with rip := e.base + 98#64 } := by
          rw [hs5_raw]; dsimp only [i96]
          rw [step_jcc .ae 6#64 (by simp [Live, hs4_live]) (fun hc => by rw [hcc96_f] at hc; cases hc), hcc96_f]
          have h98 : s4.rip + BitVec.ofNat 64 2 = e.base + 98#64 := by rw [hs4_rip, BitVec.add_assoc]; congr 1
          simp only [Bool.false_eq_true, ↓reduceIte, h98]
        have hs5_live : s5.ms = none := by rw [hs5]; exact hs4_live
        have hs5_mem : s5.mem = s.mem := by rw [hs5]; exact hs4_mem
        have hs5_rip : s5.rip = e.base + 98#64 := by rw [hs5]
        have hs5_df : s5.flags.df = false := by rw [hs5]; exact hs4_df
        have hs5_reg : ∀ g, s5.regs.get g = s1.regs.get g := fun g => by rw [hs5, hs4_regs, hs3_reg]
        have hld_s5 : bytesLoaded (linkedBytes disp1 a.preset) e.base s5.mem := by rw [hs5_mem]; exact hload_s
        -- i98: add 0x50(%rcx), %rax (98 -> 102)
        have hf98 : e.fetch s5 = some i98 := by
          exact hfetch s5 98 i98 hld_s5 hs5_rip rfl (by decide)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i98 s5 := ⟨_, rfl⟩
        have hs6_st := step_add_reg_mem_q s5 .rax { base := some .rcx, disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset } 4 hs5_live rfl
        have hs6_ea : Ea.addr { base := some .rcx, disp := BitVec.ofNat 64 validatorEffectiveBalanceOffset } s5 (s5.rip + BitVec.ofNat 64 4) =
            addr (validatorAddr m a idx) + BitVec.ofNat 64 validatorEffectiveBalanceOffset := by
          simp [Ea.addr, Ea.offset, hs5_reg, hs1_reg .rcx (by decide), hrcx]
        have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (acc + validatorEffectiveBalance m a idx) := by
          rw [hs6_raw, hs6_st.2.2.2.2.1, hs6_ea, hs5_mem, hread_eff, hs5_reg .rax, hs1_reg .rax (by decide), hrax, BitVec.ofNat_add]
        have hs6_reg : ∀ g, g ≠ .rax → s6.regs.get g = s1.regs.get g := by
          intro g hg; rw [hs6_raw, hs6_st.2.2.2.2.2 g hg]; exact hs5_reg g
        have hs6_live : s6.ms = none := by rw [hs6_raw]; exact hs6_st.1
        have hs6_pc : s6.rip = e.base + 102#64 := by
          rw [hs6_raw, hs6_st.2.2.1, hs5_rip, BitVec.add_assoc]; rfl
        have hs6_mem : s6.mem = s.mem := by rw [hs6_raw, hs6_st.2.1, hs5_mem]
        have hs6_df : s6.flags.df = false := by rw [hs6_raw, hs6_st.2.2.2.1, hs5_df]
        have hload_s6 : bytesLoaded (linkedBytes disp1 a.preset) e.base s6.mem := by rw [hs6_mem]; exact hload_s
        have hf102 : e.fetch s6 = some i102 := hfetch s6 102 i102 hload_s6 hs6_pc rfl (by decide)
        let s7 := X86.step i102 s6
        have hcan := bytesLoaded_canonical_at hload0 151 (by rw [hsz]; decide)
        have htake : Cc.eval .b s6.flags = true → canonical (s6.rip + BitVec.ofNat 64 2 + 0x2f#64) := fun _ => by
          rw [hs6_pc, BitVec.add_assoc, BitVec.add_assoc]
          exact hcan
        have hs7 := step_jcc .b 0x2f#64 (s := s6) (len := 2) (by show s6.ms = none; exact hs6_live) htake
        have hcarry := (checkedAccumStep s5 e.base hs5_live hs5_rip hcan).2.2.2.2
        have hr5 : s5.regs.get .rax = BitVec.ofNat 64 acc := by
          rw [hs5_reg, hs1_reg .rax (by decide), hrax]
        have heff : s5.mem.readSize .q (s5.regs.get .rcx + BitVec.ofNat 64 validatorEffectiveBalanceOffset) =
            BitVec.ofNat 64 (validatorEffectiveBalance m a idx) := by
          rw [hs5_mem, hs5_reg, hs1_reg .rcx (by decide), hrcx, hread_eff]
        rw [hr5, heff, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
          Nat.mod_eq_of_lt (show validatorEffectiveBalance m a idx < 2 ^ 64 from Mem.u64At_lt m _)] at hcarry
        have hli : iterPrefix m a idx = [i83, i87, i90, i92, i96, i98, i102] := by
          simp [iterPrefix, hlt_act, hle_exit]
        rw [hli]
        refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [s7, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        · simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, List.map_cons, List.map_nil]
          exact .step hlive hf83 (hs1_raw ▸ .step hs1_live hf87 (hs2_raw ▸ .step hs2_live hf90
            (hs3_raw ▸ .step hs3_live hf92 (hs4_raw ▸ .step hs4_live hf96 (hs5_raw ▸ .step hs5_live hf98
              (hs6_raw ▸ .step hs6_live hf102 (.nil _)))))))
        · simp [observe, prefixPCs, hlt_act, hle_exit, hrip, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw,
          hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_pc]
        · dsimp only [s7, i102]; rw [hs7]; exact hs6_live
        · dsimp only [s7]; rw [hs6_raw, hcarry]; simp [contribution, hact_t]
        · dsimp only [s7, i102]; rw [hs7]; exact hs6_mem
        · dsimp only [s7, i102]; rw [hs7]; exact hs6_df
        · dsimp only [s7, i102]; rw [hs7, hs6_rax]; simp [contribution, hact_t]
        · intro g hg
          dsimp only [s7, i102]; rw [hs7, hs6_reg g hg.1, hs1_reg g hg.2]
        · simp only [observe, List.mem_cons, List.not_mem_nil, or_false, ← hs1_raw, ← hs2_raw, ← hs3_raw,
            ← hs4_raw, ← hs5_raw, ← hs6_raw]
          rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact ⟨rfl, rfl, rfl⟩
          · exact ⟨hs1_reg .rsp (by decide), rfl, rfl⟩
          · exact ⟨by rw [hs2_regs, hs1_reg .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [hs3_reg, hs1_reg .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [hs4_regs, hs3_reg, hs1_reg .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [hs5_reg, hs1_reg .rsp (by decide)], rfl, rfl⟩
          · exact ⟨by rw [hs6_reg .rsp (by decide), hs1_reg .rsp (by decide)], rfl, rfl⟩
        · simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, accessList,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
            dataAccesses, operandAccess, i83, i87, i90, i92, i96, i98, i102, hs1_ea, hs4_ea, hs6_ea]
          have hfit1 := fits_validator_field m a hfit_part hidx_lt validatorActivationEpochOffset (by decide)
          have hfit2 := fits_validator_field m a hfit_part hidx_lt validatorExitEpochOffset (by decide)
          have hfit3 := fits_validator_field m a hfit_part hidx_lt validatorEffectiveBalanceOffset (by decide)
          unfold Fits at hfit1 hfit2 hfit3
          rw [addr_add_nat _ validatorActivationEpochOffset (by omega),
            addr_add_nat _ validatorExitEpochOffset (by omega),
            addr_add_nat _ validatorEffectiveBalanceOffset (by omega)]
          simp [iterReads, hlt_act, hle_exit]

theorem loopReads_within (m : Lantern.Reference.Memory) (a : Args)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a)) :
    ∀ k idx, idx + k ≤ validatorsCount m a →
      ∀ d ∈ loopReads m a idx k, ∀ j < d.bytes, spec.readable m a (d.address + BitVec.ofNat 64 j)
  | 0, _, _, d, hd => by simp [loopReads] at hd
  | k + 1, idx, hle, d, hd => by
    simp only [loopReads, List.mem_append] at hd
    rcases hd with hd | hd
    · intro j hj
      have hi : idx < validatorsCount m a := by omega
      have hwa : ∀ off, off + 8 ≤ validatorMemBytes →
          addr (validatorAddr m a idx + off) + BitVec.ofNat 64 j =
          addr (validatorAddr m a idx) + BitVec.ofNat 64 off + BitVec.ofNat 64 j := fun off hoff => by
        have hfit := fits_validator_field m a hfit_part hi off hoff
        unfold Fits at hfit
        rw [addr_add_nat _ off (by omega)]
      unfold iterReads at hd
      by_cases h1 : currentEpoch m a < validatorActivationEpoch m a idx
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hd; subst hd
        have hw := within_validator_field m a hfit_part hi validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) hj
        rw [← hwa validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega)] at hw
        exact Or.inr (Or.inl hw)
      · by_cases h2 : validatorExitEpoch m a idx ≤ currentEpoch m a
        · simp only [h1, ↓reduceIte, h2, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · have hw := within_validator_field m a hfit_part hi validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) hj
            rw [← hwa validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega)] at hw
            exact Or.inr (Or.inl hw)
          · have hw := within_validator_field m a hfit_part hi validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) hj
            rw [← hwa validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega)] at hw
            exact Or.inr (Or.inl hw)
        · simp only [h1, ↓reduceIte, h2, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · have hw := within_validator_field m a hfit_part hi validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) hj
            rw [← hwa validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega)] at hw
            exact Or.inr (Or.inl hw)
          · have hw := within_validator_field m a hfit_part hi validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) hj
            rw [← hwa validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega)] at hw
            exact Or.inr (Or.inl hw)
          · have hw := within_validator_field m a hfit_part hi validatorEffectiveBalanceOffset (by unfold validatorEffectiveBalanceOffset validatorMemBytes; omega) hj
            rw [← hwa validatorEffectiveBalanceOffset (by unfold validatorEffectiveBalanceOffset validatorMemBytes; omega)] at hw
            exact Or.inr (Or.inl hw)
    · exact loopReads_within m a hfit_part k (idx + 1) (by omega) d hd


private def iterTail : List Instr := [i104, i111, i114]

set_option maxHeartbeats 700000 in
private theorem eval_validator_tail (e : Env) (m : Memory) (a : Args) (disp1 : Val)
    (hfetch : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 a.preset off = some ins →
      off + ins.len ≤ 191 →
      e.fetch st = some ins)
    (_hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (idx rem : Nat) (st : Cpu)
    (_hidx_lt : idx < validatorsCount m a) (hrem : rem < 2 ^ 64)
    (hst_live : st.ms = none) (hst_rip : st.rip = e.base + 104#64)
    (hload_st : bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem)
    (hst_df : st.flags.df = false)
    (hst_rcx : st.regs.get .rcx = addr (validatorAddr m a idx))
    (hst_rdx : st.regs.get .rdx = BitVec.ofNat 64 (rem + 1))
    (hst_rsp : st.regs.get .rsp = e.cpu.regs.get .rsp - 104#64) :
    ∃ sf, sf = iterTail.foldl (fun st i => X86.step i st) st ∧
      Run e.fetch st ((observe st iterTail).map fun x => (x.1.rip, x.2)) sf ∧
      (observe st iterTail).map (fun z => z.1.rip) = [e.base + 104#64, e.base + 111#64, e.base + 114#64] ∧
      sf.ms = none ∧ sf.rip = e.base + (if rem = 0 then 116#64 else 83#64) ∧
      sf.mem = st.mem ∧ sf.flags.df = false ∧
      sf.regs.get .rcx = addr (validatorAddr m a (idx + 1)) ∧ sf.regs.get .rdx = BitVec.ofNat 64 rem ∧
      (∀ g, g ≠ .rcx → g ≠ .rdx → sf.regs.get g = st.regs.get g) ∧
      (∀ z ∈ observe st iterTail,
        z.1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧ isCall z.2 = false ∧ isReturn z.2 = false) ∧
      accessList (observe st iterTail) = [] := by
  let hsz := linkedBytes_size disp1 a.preset
  have hfit_next : addr (validatorAddr m a idx) + 0x80#64 = addr (validatorAddr m a (idx + 1)) := by
    simp only [Lantern.Reference.addr, validatorAddr, validatorAddrAt, validatorMemBytes, ← BitVec.ofNat_add]
    apply congrArg (BitVec.ofNat 64); rw [Nat.mul_succ, Nat.add_assoc]
  have hrem_sub : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
    rw [BitVec.ofNat_add]; bv_omega
  have hf104 : e.fetch st = some i104 := by
    exact hfetch st 104 i104 hload_st hst_rip rfl (by decide)
  obtain ⟨st1, hst1_raw⟩ : ∃ st1, st1 = X86.step i104 st := ⟨_, rfl⟩
  have hst1_st := step_add_reg_imm_q st .rcx 0x80#64 7 hst_live
  have hst1_live : st1.ms = none := by rw [hst1_raw]; exact hst1_st.1
  have hst1_mem : st1.mem = st.mem := by rw [hst1_raw, hst1_st.2.1]
  have hst1_rip : st1.rip = e.base + 111#64 := by rw [hst1_raw, hst1_st.2.2.1, hst_rip, BitVec.add_assoc]; congr 1
  have hst1_df : st1.flags.df = false := by rw [hst1_raw, hst1_st.2.2.2.1]; exact hst_df
  have hst1_rcx : st1.regs.get .rcx = addr (validatorAddr m a (idx + 1)) := by
    rw [hst1_raw, hst1_st.2.2.2.2.1, hst_rcx]; exact hfit_next
  have hst1_reg : ∀ g, g ≠ .rcx → st1.regs.get g = st.regs.get g := by
    intro g hg; rw [hst1_raw]; exact hst1_st.2.2.2.2.2 g hg
  have hld_st1 : bytesLoaded (linkedBytes disp1 a.preset) e.base st1.mem := by rw [hst1_mem]; exact hload_st
  have hf111 : e.fetch st1 = some i111 := by
    exact hfetch st1 111 i111 hld_st1 hst1_rip rfl (by decide)
  obtain ⟨st2, hst2_raw⟩ : ∃ st2, st2 = X86.step i111 st1 := ⟨_, rfl⟩
  have hst2_st := step_dec_reg_q st1 .rdx 3 hst1_live
  have hst2_live : st2.ms = none := by rw [hst2_raw]; exact hst2_st.1
  have hst2_mem : st2.mem = st.mem := by rw [hst2_raw, hst2_st.2.1]; exact hst1_mem
  have hst2_rip : st2.rip = e.base + 114#64 := by rw [hst2_raw, hst2_st.2.2.1, hst1_rip, BitVec.add_assoc]; congr 1
  have hst2_df : st2.flags.df = false := by rw [hst2_raw, hst2_st.2.2.2.1]; exact hst1_df
  have hst2_rdx : st2.regs.get .rdx = BitVec.ofNat 64 rem := by
    rw [hst2_raw, hst2_st.2.2.2.2.1, hst1_reg .rdx (by decide), hst_rdx]; exact hrem_sub
  have hst2_reg : ∀ g, g ≠ .rdx → st2.regs.get g = st1.regs.get g := by
    intro g hg; rw [hst2_raw]; exact hst2_st.2.2.2.2.2 g hg
  have hcc114 : Cc.eval .ne st2.flags = decide (rem ≠ 0) := by
    rw [hst2_raw, hst2_st.2.2.2.1, hst1_reg .rdx (by decide), hst_rdx, cc_ne_dec_q, hrem_sub]
    have hne : BitVec.ofNat 64 rem ≠ 0#64 ↔ rem ≠ 0 := by
      constructor
      · intro hn he; subst rem; exact hn rfl
      · intro hn he
        have hh := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem] at hh
        exact hn hh
    simp only [hne]
  have hcan83 : canonical (st2.rip + 2#64 + 0xffffffffffffffdf#64) = true := by
    rw [hst2_rip, BitVec.add_assoc, BitVec.add_assoc]
    have h83 : BitVec.ofNat 64 114 + (2#64 + 0xffffffffffffffdf#64) = BitVec.ofNat 64 83 := by bv_omega
    rw [h83]
    exact bytesLoaded_canonical_at hload_st 83 (by rw [hsz]; decide)
  have hld_st2 : bytesLoaded (linkedBytes disp1 a.preset) e.base st2.mem := by rw [hst2_mem]; exact hload_st
  have hf114 : e.fetch st2 = some i114 := by
    exact hfetch st2 114 i114 hld_st2 hst2_rip rfl (by decide)
  obtain ⟨st3, hst3_raw⟩ : ∃ st3, st3 = X86.step i114 st2 := ⟨_, rfl⟩
  have hst3 : st3 = { st2 with rip := e.base + (if rem = 0 then 116#64 else 83#64) } := by
    rw [hst3_raw]; dsimp only [i114]
    rw [step_jcc .ne 0xffffffffffffffdf#64 (by simp [Live, hst2_live]) (fun _ => hcan83), hcc114]
    have h83 : st2.rip + BitVec.ofNat 64 2 + 0xffffffffffffffdf#64 = e.base + 83#64 := by
      rw [hst2_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
    have h116 : st2.rip + BitVec.ofNat 64 2 = e.base + 116#64 := by
      rw [hst2_rip, BitVec.add_assoc]; congr 1
    by_cases h : rem = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, h116]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, h83]
  have hst1_rsp : st1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    rw [hst1_reg .rsp (by decide)]; exact hst_rsp
  have hst2_rsp : st2.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    rw [hst2_reg .rsp (by decide)]; exact hst1_rsp
  have hst3_rsp : st3.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hst3]; exact hst2_rsp
  have h3_obs : observe st [i104, i111, i114] = [(st, i104), (st1, i111), (st2, i114)] := by
    simp only [observe, ← hst1_raw, ← hst2_raw]
  have h3_fold : [i104, i111, i114].foldl (fun x ins => X86.step ins x) st = st3 := by
    simp [← hst1_raw, ← hst2_raw, ← hst3_raw]
  have h3_run : Run e.fetch st ((observe st [i104, i111, i114]).map fun x => (x.1.rip, x.2)) st3 := by
    rw [h3_obs]
    exact .step hst_live hf104 (hst1_raw ▸ .step hst1_live hf111 (hst2_raw ▸ .step hst2_live hf114 (hst3_raw ▸ .nil _)))
  have h3_acc : accessList (observe st [i104, i111, i114]) = [] := by
    rw [h3_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i104, i111, i114]
    rfl

  refine ⟨st3, h3_fold.symm, h3_run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h3_acc⟩
  · simp only [iterTail, observe, ← hst1_raw, ← hst2_raw, List.map_cons, List.map_nil, hst_rip, hst1_rip, hst2_rip]
  · rw [hst3]; exact hst2_live
  · rw [hst3]
  · rw [hst3, hst2_mem]
  · rw [hst3]; exact hst2_df
  · rw [hst3, hst2_reg .rcx (by decide), hst1_rcx]
  · rw [hst3, hst2_rdx]
  · intro g hc hd; rw [hst3, hst2_reg g hd, hst1_reg g hc]
  · intro z hz
    change z ∈ observe st [i104, i111, i114] at hz
    rw [h3_obs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨hst_rsp, rfl, rfl⟩
    · exact ⟨hst1_rsp, rfl, rfl⟩
    · exact ⟨hst2_rsp, rfl, rfl⟩

def loopInstrs (m : Memory) (a : Args) : Nat → Nat → Nat → List Instr
  | _, _, 0 => []
  | idx, acc, k + 1 =>
    let sum := acc + contribution m a idx
    iterPrefix m a idx ++ if 2 ^ 64 ≤ sum then []
    else iterTail ++ loopInstrs m a (idx + 1) sum k

private theorem loopInstrs_length_le (m : Memory) (a : Args) (idx acc k : Nat) :
    (loopInstrs m a idx acc k).length ≤ 10 * k := by
  induction k generalizing idx acc with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hp : (iterPrefix m a idx).length ≤ 7 := by
      unfold iterPrefix
      split
      · decide
      · split <;> decide
    unfold loopInstrs
    rw [List.length_append]
    split
    · simp only [List.length_nil]; omega
    · rw [List.length_append, show iterTail.length = 3 from rfl]
      have hr := ih (idx + 1) (acc + contribution m a idx)
      omega


set_option maxHeartbeats 1500000 in
private theorem loop_eval (e : Env) (m : Memory) (a : Args) (disp1 : Val) (baseMem : Mem)
    (hfetch : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 a.preset off = some ins →
      off + ins.len ≤ 191 →
      e.fetch st = some ins)
    (hload0 : bytesLoaded (linkedBytes disp1 a.preset) e.base baseMem)
    (hfit_part : Fits (a.state + validatorsPartOffset m a) (validatorMemBytes * validatorsCount m a))
    (hcpu_mem : ∀ p, e.cpu.mem.read p = m p) :
    ∀ (k idx acc : Nat) (s : Cpu),
      0 < k → idx + k = validatorsCount m a → acc < 2 ^ 64 →
      s.ms = none → s.rip = e.base + 83#64 → s.mem = baseMem →
      (∀ p, spec.readable m a p → s.mem.read p = m p) →
      s.flags.df = false →
      s.regs.get .rcx = addr (validatorAddr m a idx) →
      s.regs.get .rdx = BitVec.ofNat 64 k →
      s.regs.get .rsi = BitVec.ofNat 64 (currentEpoch m a) →
      s.regs.get .rax = BitVec.ofNat 64 acc →
      s.regs.get .r12 = addr a.out →
      s.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 →
      (∀ g ∈ ([.r13, .r14, .r15] : List GPR), s.regs.get g = e.cpu.regs.get g) →
      ∃ sf, sf = (loopInstrs m a idx acc k).foldl (fun st i => X86.step i st) s ∧
        Run e.fetch s ((observe s (loopInstrs m a idx acc k)).map fun x => (x.1.rip, x.2)) sf ∧
        (observe s (loopInstrs m a idx acc k)).map (fun z => z.1.rip) = loopPCs e.base m a idx acc k ∧
        sf.ms = none ∧
        sf.rip = e.base + (if 2 ^ 64 ≤ acc + sumActiveBalancesRem m a k idx then 151#64 else 116#64) ∧
        sf.mem = s.mem ∧ sf.flags.df = false ∧
        (acc + sumActiveBalancesRem m a k idx < 2 ^ 64 →
          sf.regs.get .rax = BitVec.ofNat 64 (acc + sumActiveBalancesRem m a k idx)) ∧
        sf.regs.get .r12 = addr a.out ∧ sf.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
        (∀ g ∈ ([.r13, .r14, .r15] : List GPR), sf.regs.get g = e.cpu.regs.get g) ∧
        (∀ z ∈ observe s (loopInstrs m a idx acc k),
          z.1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧ isCall z.2 = false ∧ isReturn z.2 = false) ∧
        accessList (observe s (loopInstrs m a idx acc k)) =
          loopReads m a idx (checkedVisits m a idx acc k) := by
  intro k
  induction k with
  | zero => intro idx acc s hpos; omega
  | succ k ih =>
    intro idx acc s _ hlen hacc hlive hrip hmem hread hdf hrcx hrdx hrsi hrax hr12 hrsp hcs
    have hidx : idx < validatorsCount m a := by omega
    have hk : k < 2 ^ 64 := by
      have hc : validatorsCount m a < 2 ^ 64 := Mem.u64At_lt m _
      omega
    have hload : bytesLoaded (linkedBytes disp1 a.preset) e.base s.mem := hmem.symm ▸ hload0
    obtain ⟨sp, hpeq, hprun, hppcs, hplive, hppc, hpmem, hpdf, hprax, hpregs, hpobs, hpacc⟩ :=
      eval_validator_prefix e m a disp1 hfetch hfit_part hcpu_mem idx acc s hidx hacc hlive hrip hload hread hdf hrcx hrsi hrax
    have hpobs' : ∀ z ∈ observe s (iterPrefix m a idx),
        z.1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧ isCall z.2 = false ∧ isReturn z.2 = false := by
      intro z hz; simpa only [hrsp] using hpobs z hz
    have hnext : acc + sumActiveBalancesRem m a (k + 1) idx =
        (acc + contribution m a idx) + sumActiveBalancesRem m a k (idx + 1) := (Nat.add_assoc _ _ _).symm
    have hpcs : ∀ g ∈ ([.r13, .r14, .r15] : List GPR), sp.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hn : g ≠ .rax ∧ g ≠ .r8 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide
      rw [hpregs g hn, hcs g hg]
    have hpr12 : sp.regs.get .r12 = addr a.out := by rw [hpregs .r12 (by decide), hr12]
    have hprsp : sp.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hpregs .rsp (by decide), hrsp]
    by_cases hov : 2 ^ 64 ≤ acc + contribution m a idx
    · have hfull : 2 ^ 64 ≤ acc + sumActiveBalancesRem m a (k + 1) idx := by rw [hnext]; omega
      rw [loopInstrs, ite_eq_left hov, List.append_nil, checkedVisits]
      rw [ite_eq_left hov] at hppc
      rw [ite_eq_left hfull]
      refine ⟨sp, hpeq, hprun, by simpa only [loopPCs, hov, ↓reduceIte, List.append_nil] using hppcs, hplive, hppc, hpmem, hpdf, fun hh => False.elim (Nat.not_lt_of_ge hfull hh),
        hpr12, hprsp, hpcs, hpobs', ?_⟩
      change _ = loopReads m a idx (if 2 ^ 64 ≤ acc + contribution m a idx then 1 else _)
      rw [ite_eq_left hov, loopReads, loopReads, List.append_nil]
      exact hpacc
    · have hbound := Nat.lt_of_not_ge hov
      rw [ite_eq_right hov] at hppc
      obtain ⟨st, hteq, htrun, htpcs, htlive, htpc, htmem, htdf, htcx, htdx, htregs, htobs, htacc⟩ :=
        eval_validator_tail e m a disp1 hfetch hfit_part idx k sp hidx hk hplive hppc
          (hpmem.symm ▸ hload) hpdf (by rw [hpregs .rcx (by decide), hrcx])
          (by rw [hpregs .rdx (by decide), hrdx]) hprsp
      have htcarries : st.regs.get .rax = BitVec.ofNat 64 (acc + contribution m a idx) := by
        rw [htregs .rax (by decide) (by decide), hprax]
      have htr12 : st.regs.get .r12 = addr a.out := by rw [htregs .r12 (by decide) (by decide), hpr12]
      have htrsp : st.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [htregs .rsp (by decide) (by decide), hprsp]
      have htcs : ∀ g ∈ ([.r13, .r14, .r15] : List GPR), st.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hn : g ≠ .rcx ∧ g ≠ .rdx := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide
        rw [htregs g hn.1 hn.2, hpcs g hg]
      have hloop : loopInstrs m a idx acc (k + 1) =
          iterPrefix m a idx ++ (iterTail ++ loopInstrs m a (idx + 1) (acc + contribution m a idx) k) := by
        simp only [loopInstrs, ite_eq_right hov]
      have hv : checkedVisits m a idx acc (k + 1) = checkedVisits m a (idx + 1) (acc + contribution m a idx) k + 1 := by
        rw [checkedVisits]
        change (if 2 ^ 64 ≤ acc + contribution m a idx then 1 else _) = _
        rw [ite_eq_right hov, Nat.add_comm 1]
        rfl
      have hrest :
          ∃ sf, sf = (loopInstrs m a (idx + 1) (acc + contribution m a idx) k).foldl (fun st i => X86.step i st) st ∧
          Run e.fetch st ((observe st (loopInstrs m a (idx + 1) (acc + contribution m a idx) k)).map fun x => (x.1.rip, x.2)) sf ∧
          (observe st (loopInstrs m a (idx + 1) (acc + contribution m a idx) k)).map (fun z => z.1.rip) =
            loopPCs e.base m a (idx + 1) (acc + contribution m a idx) k ∧
          sf.ms = none ∧
          sf.rip = e.base + (if 2 ^ 64 ≤ acc + sumActiveBalancesRem m a (k + 1) idx then 151#64 else 116#64) ∧
          sf.mem = s.mem ∧ sf.flags.df = false ∧
          (acc + sumActiveBalancesRem m a (k + 1) idx < 2 ^ 64 →
            sf.regs.get .rax = BitVec.ofNat 64 (acc + sumActiveBalancesRem m a (k + 1) idx)) ∧
          sf.regs.get .r12 = addr a.out ∧ sf.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
          (∀ g ∈ ([.r13, .r14, .r15] : List GPR), sf.regs.get g = e.cpu.regs.get g) ∧
          (∀ z ∈ observe st (loopInstrs m a (idx + 1) (acc + contribution m a idx) k),
            z.1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧ isCall z.2 = false ∧ isReturn z.2 = false) ∧
          accessList (observe st (loopInstrs m a (idx + 1) (acc + contribution m a idx) k)) =
            loopReads m a (idx + 1) (checkedVisits m a (idx + 1) (acc + contribution m a idx) k) := by
        by_cases hzero : k = 0
        · subst k
          simp only [loopInstrs, List.foldl_nil, observe, List.map_nil, checkedVisits, loopReads]
          rw [hnext, sumActiveBalancesRem, Nat.add_zero (acc + contribution m a idx), ite_eq_right hov]
          exact ⟨st, rfl, .nil _, rfl, htlive, by simpa using htpc, htmem.trans hpmem, htdf,
            fun _ => htcarries, htr12, htrsp, htcs, fun _ hz => False.elim (List.not_mem_nil hz), rfl⟩
        · obtain ⟨sf, hf, hrun, rpcs, hl, hpc, hm, hd, hr, hr12, hrs, hcs, hobs, hacc⟩ :=
            ih (idx + 1) (acc + contribution m a idx) st (Nat.pos_of_ne_zero hzero) (by omega)
              hbound htlive (by simpa only [hzero, ↓reduceIte] using htpc)
              (htmem.trans (hpmem.trans hmem)) (fun q hq => by rw [htmem, hpmem]; exact hread q hq)
              htdf htcx htdx (by rw [htregs .rsi (by decide) (by decide), hpregs .rsi (by decide), hrsi])
              htcarries htr12 htrsp htcs
          exact ⟨sf, hf, hrun, rpcs, hl, by rw [hnext]; exact hpc, hm.trans (htmem.trans hpmem), hd,
            by rw [hnext]; exact hr, hr12, hrs, hcs, hobs, hacc⟩
      obtain ⟨sf, hf, hrun, rpcs, hl, hpc, hm, hd, hr, hr12, hrs, hcs, hobs, hac⟩ := hrest
      rw [hloop, hv]
      refine ⟨sf, ?_, ?_, ?_, hl, hpc, hm, hd, hr, hr12, hrs, hcs, ?_, ?_⟩
      · rw [List.foldl_append, ← hpeq, List.foldl_append, ← hteq]; exact hf
      · rw [observe_append, ← hpeq, observe_append, ← hteq, List.map_append, List.map_append]
        exact run_append hprun (run_append htrun hrun)
      · rw [observe_append, ← hpeq, observe_append, ← hteq, List.map_append, List.map_append,
          hppcs, htpcs, rpcs, loopPCs, ite_eq_right hov]
      · intro z hz
        rw [observe_append, ← hpeq, observe_append, ← hteq, List.mem_append, List.mem_append] at hz
        rcases hz with hz | hz | hz
        · exact hpobs' z hz
        · exact htobs z hz
        · exact hobs z hz
      · rw [observe_append, ← hpeq, observe_append, ← hteq]
        simp only [accessList, List.flatMap_append]
        change accessList (observe s (iterPrefix m a idx)) ++
          (accessList (observe sp iterTail) ++ accessList (observe st
            (loopInstrs m a (idx + 1) (acc + contribution m a idx) k))) = _
        rw [hpacc, htacc, hac, List.nil_append, loopReads]

private def epilInstrs : List Instr :=
  [i136, i140, i142, i144, i146, i148, i149, i150]

private theorem epil_instrAt (disp1 : Val) (p : Preset) (off : Nat) (hoff : off = 136 ∨ off = 156 ∨ off = 176) :
    instrAt disp1 p off = some i136 ∧
    instrAt disp1 p (off + 4) = some i140 ∧
    instrAt disp1 p (off + 6) = some i142 ∧
    instrAt disp1 p (off + 8) = some i144 ∧
    instrAt disp1 p (off + 10) = some i146 ∧
    instrAt disp1 p (off + 12) = some i148 ∧
    instrAt disp1 p (off + 13) = some i149 ∧
    instrAt disp1 p (off + 14) = some i150 ∧
    off + 15 ≤ 191 := by
  rcases hoff with rfl | rfl | rfl <;> refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

set_option maxHeartbeats 800000 in
private theorem bv_sub_diff_112 (x : Val) (d j : BitVec 64) : x - d + j - (x - 112#64) = (112#64 - d) + j := by bv_omega
private theorem bv_sub_d_add_j (x d j : Val) : x - d + j = x - 112#64 + ((112#64 - d) + j) := by bv_omega
private theorem bv_rsp_low (x : Val) : x + 8 - BitVec.ofNat 64 120 = x - 112#64 := by bv_omega
private theorem bv_rsp_112_add (x : Val) (j : Nat) : x + BitVec.ofNat 64 j = x - 112#64 + BitVec.ofNat 64 (112 + j) := by
  rw [BitVec.ofNat_add]; bv_omega
private theorem bv_rsp_c1_low (x : Val) : x - 112#64 + 8 - 8#64 = x - 112#64 := by bv_omega
private theorem bv_sub_off_add (x : Val) (d off j : Nat) (h : d + off = 112) :
    x - BitVec.ofNat 64 d + BitVec.ofNat 64 j = x - 112#64 + BitVec.ofNat 64 (off + j) := by
  have hd : BitVec.ofNat 64 d + BitVec.ofNat 64 off = 112#64 := by
    rw [← BitVec.ofNat_add, h]
  rw [← hd, BitVec.ofNat_add]; bv_omega
private theorem bv_sub_sub_eq (x d1 d2 d3 : Val) (h : d1 + d2 = d3) : x - d1 - d2 = x - d3 := by
  rw [← h]; bv_omega
private theorem bv_sub_add_eq (x d1 d2 d3 : Val) (h : d1 - d2 = d3) : x - d1 + d2 = x - d3 := by
  rw [← h]; bv_omega
private theorem bv_call_target1 (x y : Val) : x + (y - x) = y := by bv_omega
private theorem bv_call_target2 (b ripOff callLen sumOff c1 : Val) (h : ripOff + callLen = sumOff) :
    b + ripOff + (callLen + (c1 - (b + sumOff))) = c1 := by
  rw [← h]; bv_omega
private theorem bv_lea_add (b : Val) : b + (28#64 + 5#64) = b + 33#64 := by bv_omega
private theorem bv_ofNat_24_8 (n : Nat) :
    (BitVec.ofNat 64 24 + BitVec.ofNat 64 n * 8#64 : Val) = BitVec.ofNat 64 (24 + 8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]
private theorem bv_add_sub_cancel_symm (a b : Val) : b = a + (b - a) := by bv_omega
private theorem bv_sub_112_add_sub (x : Val) (k : Nat) (hk : k < 2 ^ 64) :
    (x - 112#64 + BitVec.ofNat 64 k - (x - 112#64)).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
private theorem bv_add_zero (x : Val) : x + 0 = x := BitVec.add_zero x
private theorem bv_sub_zero (x : Val) : x - BitVec.ofNat 64 0 = x := BitVec.sub_zero x
private theorem bv_zero_plus (x : Val) : 0 + x = x := BitVec.zero_add x
private theorem bv_ea_24_8 (n : Nat) :
    0 + BitVec.ofNat 64 n * 8#64 + 0x18#64 = BitVec.ofNat 64 (24 + 8 * n) := by
  rw [bv_zero_plus, BitVec.add_comm]; exact bv_ofNat_24_8 n


def popPCs (b : Val) (off : Nat) : List Val :=
  [b + BitVec.ofNat 64 (off), b + BitVec.ofNat 64 (off + 4), b + BitVec.ofNat 64 (off + 6), b + BitVec.ofNat 64 (off + 8), b + BitVec.ofNat 64 (off + 10), b + BitVec.ofNat 64 (off + 12), b + BitVec.ofNat 64 (off + 13), b + BitVec.ofNat 64 (off + 14)]

set_option maxHeartbeats 600000 in
private theorem eval_pop_epilogue (e : Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (disp1 : Val) (p : Preset)
    (hfetch : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 p) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 p off = some ins →
      off + ins.len ≤ 191 →
      e.fetch st = some ins)
    (hbound : e.bound = 120)
    (hstackFits : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretCanon : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (off : Nat) (hoff : off = 136 ∨ off = 156 ∨ off = 176) (s : Cpu)
    (hs_live : s.ms = none)
    (hs_rip : s.rip = e.base + BitVec.ofNat 64 off)
    (hs_load : bytesLoaded (linkedBytes disp1 p) e.base s.mem)
    (hs_df : s.flags.df = false)
    (hs_rsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (_hs_r13 : s.regs.get .r13 = e.cpu.regs.get .r13)
    (_hs_r14 : s.regs.get .r14 = e.cpu.regs.get .r14)
    (_hs_r15 : s.regs.get .r15 = e.cpu.regs.get .r15)
    (hs_saved :
      s.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      s.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      s.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      s.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      s.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      s.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hs_ret_mem : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) :
    ∃ sf,
      Run e.fetch s ((observe s epilInstrs).map fun x => (x.1.rip, x.2)) sf ∧
      (observe s epilInstrs).map (fun z => z.1.rip) = popPCs e.base off ∧
      sf.ms = none ∧
      sf.mem = s.mem ∧
      sf.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      sf.flags.df = false ∧
      sf.regs.get .rax = s.regs.get .rax ∧
      sf.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 ∧
      (∀ g ∈ sysvCalleeSaved, sf.regs.get g = e.cpu.regs.get g) ∧
      (∀ z ∈ observe s epilInstrs,
        ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
        (z.2 ≠ i150 → isCall z.2 = false ∧ isReturn z.2 = false)) ∧
      dataBytes viewer false (observe s epilInstrs) = [] ∧
      dataBytes viewer true (observe s epilInstrs) = [] := by
  have hsz := linkedBytes_size disp1 p
  have hrsp_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by omega
  have hstackIn : ∀ j < 120, stack e (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow; rw [hbound]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := by bv_omega
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hfit_end⟩ := epil_instrAt disp1 p off hoff
  -- s1: add $0x38, %rsp
  have hf0 : e.fetch s = some i136 := by
    exact hfetch s off i136 hs_load hs_rip hi0 (by simp; omega)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i136 s := ⟨_, rfl⟩
  have hs1_st := step_add_reg_imm_q s .rsp 0x38#64 4 hs_live
  have hs1_live : s1.ms = none := by rw [hs1_raw]; exact hs1_st.1
  have hs1_mem : s1.mem = s.mem := by rw [hs1_raw]; exact hs1_st.2.1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_raw, hs1_st.2.2.1, hs_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_df : s1.flags.df = false := by rw [hs1_raw, hs1_st.2.2.2.1]; exact hs_df
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hs1_raw, hs1_st.2.2.2.2.1, hs_rsp]; bv_omega
  have hs1_reg : ∀ g, g ≠ .rsp → s1.regs.get g = s.regs.get g := by
    intro g hg; rw [hs1_raw]; exact hs1_st.2.2.2.2.2 g hg
  have hs1_load : bytesLoaded (linkedBytes disp1 p) e.base s1.mem := by rw [hs1_mem]; exact hs_load
  -- s2: pop %r15
  have hf1 : e.fetch s1 = some i140 := by
    exact hfetch s1 (off + 4) i140 hs1_load hs1_rip hi1 (by simp; omega)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i140 s1 := ⟨_, rfl⟩
  have hs2_st := step_pop_q s1 .r15 2 hs1_live (by decide)
  have hs2_live : s2.ms = none := by rw [hs2_raw]; exact hs2_st.1
  have hs2_mem : s2.mem = s.mem := by rw [hs2_raw, hs2_st.2.1]; exact hs1_mem
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 (off + 6) := by
    rw [hs2_raw, hs2_st.2.2.1, hs1_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_df : s2.flags.df = false := by rw [hs2_raw, hs2_st.2.2.2.1]; exact hs1_df
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hs2_raw, hs2_st.2.2.2.2.1, hs1_rsp]; bv_omega
  have hs2_r15 : s2.regs.get .r15 = e.cpu.regs.get .r15 := by
    rw [hs2_raw, hs2_st.2.2.2.2.2.1, hs1_mem, hs1_rsp]; exact hs_saved.1
  have hs2_reg : ∀ g, g ≠ .rsp → g ≠ .r15 → s2.regs.get g = s1.regs.get g := by
    intro g hg1 hg2; rw [hs2_raw]; exact hs2_st.2.2.2.2.2.2 g hg1 hg2
  have hs2_load : bytesLoaded (linkedBytes disp1 p) e.base s2.mem := by rw [hs2_mem]; exact hs_load
  -- s3: pop %r14
  have hf2 : e.fetch s2 = some i142 := by
    exact hfetch s2 (off + 6) i142 hs2_load hs2_rip hi2 (by simp; omega)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i142 s2 := ⟨_, rfl⟩
  have hs3_st := step_pop_q s2 .r14 2 hs2_live (by decide)
  have hs3_live : s3.ms = none := by rw [hs3_raw]; exact hs3_st.1
  have hs3_mem : s3.mem = s.mem := by rw [hs3_raw, hs3_st.2.1]; exact hs2_mem
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 (off + 8) := by
    rw [hs3_raw, hs3_st.2.2.1, hs2_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs3_df : s3.flags.df = false := by rw [hs3_raw, hs3_st.2.2.2.1]; exact hs2_df
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp - 32#64 := by
    rw [hs3_raw, hs3_st.2.2.2.2.1, hs2_rsp]; bv_omega
  have hs3_r14 : s3.regs.get .r14 = e.cpu.regs.get .r14 := by
    rw [hs3_raw, hs3_st.2.2.2.2.2.1, hs2_mem, hs2_rsp]; exact hs_saved.2.1
  have hs3_reg : ∀ g, g ≠ .rsp → g ≠ .r14 → s3.regs.get g = s2.regs.get g := by
    intro g hg1 hg2; rw [hs3_raw]; exact hs3_st.2.2.2.2.2.2 g hg1 hg2
  have hs3_load : bytesLoaded (linkedBytes disp1 p) e.base s3.mem := by rw [hs3_mem]; exact hs_load
  -- s4: pop %r13
  have hf3 : e.fetch s3 = some i144 := by
    exact hfetch s3 (off + 8) i144 hs3_load hs3_rip hi3 (by simp; omega)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i144 s3 := ⟨_, rfl⟩
  have hs4_st := step_pop_q s3 .r13 2 hs3_live (by decide)
  have hs4_live : s4.ms = none := by rw [hs4_raw]; exact hs4_st.1
  have hs4_mem : s4.mem = s.mem := by rw [hs4_raw, hs4_st.2.1]; exact hs3_mem
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 (off + 10) := by
    rw [hs4_raw, hs4_st.2.2.1, hs3_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs4_df : s4.flags.df = false := by rw [hs4_raw, hs4_st.2.2.2.1]; exact hs3_df
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
    rw [hs4_raw, hs4_st.2.2.2.2.1, hs3_rsp]; bv_omega
  have hs4_r13 : s4.regs.get .r13 = e.cpu.regs.get .r13 := by
    rw [hs4_raw, hs4_st.2.2.2.2.2.1, hs3_mem, hs3_rsp]; exact hs_saved.2.2.1
  have hs4_reg : ∀ g, g ≠ .rsp → g ≠ .r13 → s4.regs.get g = s3.regs.get g := by
    intro g hg1 hg2; rw [hs4_raw]; exact hs4_st.2.2.2.2.2.2 g hg1 hg2
  have hs4_load : bytesLoaded (linkedBytes disp1 p) e.base s4.mem := by rw [hs4_mem]; exact hs_load
  -- s5: pop %r12
  have hf4 : e.fetch s4 = some i146 := by
    exact hfetch s4 (off + 10) i146 hs4_load hs4_rip hi4 (by simp; omega)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i146 s4 := ⟨_, rfl⟩
  have hs5_st := step_pop_q s4 .r12 2 hs4_live (by decide)
  have hs5_live : s5.ms = none := by rw [hs5_raw]; exact hs5_st.1
  have hs5_mem : s5.mem = s.mem := by rw [hs5_raw, hs5_st.2.1]; exact hs4_mem
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 (off + 12) := by
    rw [hs5_raw, hs5_st.2.2.1, hs4_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs5_df : s5.flags.df = false := by rw [hs5_raw, hs5_st.2.2.2.1]; exact hs4_df
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp - 16#64 := by
    rw [hs5_raw, hs5_st.2.2.2.2.1, hs4_rsp]; bv_omega
  have hs5_r12 : s5.regs.get .r12 = e.cpu.regs.get .r12 := by
    rw [hs5_raw, hs5_st.2.2.2.2.2.1, hs4_mem, hs4_rsp]; exact hs_saved.2.2.2.1
  have hs5_reg : ∀ g, g ≠ .rsp → g ≠ .r12 → s5.regs.get g = s4.regs.get g := by
    intro g hg1 hg2; rw [hs5_raw]; exact hs5_st.2.2.2.2.2.2 g hg1 hg2
  have hs5_load : bytesLoaded (linkedBytes disp1 p) e.base s5.mem := by rw [hs5_mem]; exact hs_load
  -- s6: pop %rbp
  have hf5 : e.fetch s5 = some i148 := by
    exact hfetch s5 (off + 12) i148 hs5_load hs5_rip hi5 (by simp; omega)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i148 s5 := ⟨_, rfl⟩
  have hs6_st := step_pop_q s5 .rbp 1 hs5_live (by decide)
  have hs6_live : s6.ms = none := by rw [hs6_raw]; exact hs6_st.1
  have hs6_mem : s6.mem = s.mem := by rw [hs6_raw, hs6_st.2.1]; exact hs5_mem
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 (off + 13) := by
    rw [hs6_raw, hs6_st.2.2.1, hs5_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs6_df : s6.flags.df = false := by rw [hs6_raw, hs6_st.2.2.2.1]; exact hs5_df
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := by
    rw [hs6_raw, hs6_st.2.2.2.2.1, hs5_rsp]; bv_omega
  have hs6_rbp : s6.regs.get .rbp = e.cpu.regs.get .rbp := by
    rw [hs6_raw, hs6_st.2.2.2.2.2.1, hs5_mem, hs5_rsp]; exact hs_saved.2.2.2.2.1
  have hs6_reg : ∀ g, g ≠ .rsp → g ≠ .rbp → s6.regs.get g = s5.regs.get g := by
    intro g hg1 hg2; rw [hs6_raw]; exact hs6_st.2.2.2.2.2.2 g hg1 hg2
  have hs6_load : bytesLoaded (linkedBytes disp1 p) e.base s6.mem := by rw [hs6_mem]; exact hs_load
  -- s7: pop %rbx
  have hf6 : e.fetch s6 = some i149 := by
    exact hfetch s6 (off + 13) i149 hs6_load hs6_rip hi6 (by simp; omega)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i149 s6 := ⟨_, rfl⟩
  have hs7_st := step_pop_q s6 .rbx 1 hs6_live (by decide)
  have hs7_live : s7.ms = none := by rw [hs7_raw]; exact hs7_st.1
  have hs7_mem : s7.mem = s.mem := by rw [hs7_raw, hs7_st.2.1]; exact hs6_mem
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 (off + 14) := by
    rw [hs7_raw, hs7_st.2.2.1, hs6_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs7_df : s7.flags.df = false := by rw [hs7_raw, hs7_st.2.2.2.1]; exact hs6_df
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs7_raw, hs7_st.2.2.2.2.1, hs6_rsp]; bv_omega
  have hs7_rbx : s7.regs.get .rbx = e.cpu.regs.get .rbx := by
    rw [hs7_raw, hs7_st.2.2.2.2.2.1, hs6_mem, hs6_rsp]; exact hs_saved.2.2.2.2.2
  have hs7_reg : ∀ g, g ≠ .rsp → g ≠ .rbx → s7.regs.get g = s6.regs.get g := by
    intro g hg1 hg2; rw [hs7_raw]; exact hs7_st.2.2.2.2.2.2 g hg1 hg2
  have hs7_load : bytesLoaded (linkedBytes disp1 p) e.base s7.mem := by rw [hs7_mem]; exact hs_load
  -- s8: ret
  have hf7 : e.fetch s7 = some i150 := by
    exact hfetch s7 (off + 14) i150 hs7_load hs7_rip hi7 (by simp; omega)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i150 s7 := ⟨_, rfl⟩
  have hs8_canon : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hs7_mem, hs7_rsp, hs_ret_mem]; exact hretCanon
  have hs8_eq : s8 = { s7.setReg .q .rsp (s7.regs.get .rsp + 8) with
      rip := s7.mem.readSize .q (s7.regs.get .rsp) } := by
    rw [hs8_raw]; dsimp only [i150]
    simpa [Cpu.readMem] using step_ret_taken (s := s7) (len := 1) hs7_live hs8_canon
  have hobs_eq : observe s epilInstrs =
      [(s, i136), (s1, i140), (s2, i142), (s3, i144), (s4, i146), (s5, i148), (s6, i149), (s7, i150)] := by
    simp only [epilInstrs, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
  refine ⟨s8, ?_, ?_, by rw [hs8_eq]; exact hs7_live, by rw [hs8_eq]; exact hs7_mem,
    by rw [hs8_eq, hs7_mem, hs7_rsp, hs_ret_mem], by rw [hs8_eq]; exact hs7_df, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hobs_eq]
    exact .step hs_live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸ .step hs2_live hf2
      (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸ .step hs4_live hf4
        (hs5_raw ▸ .step hs5_live hf5 (hs6_raw ▸ .step hs6_live hf6
          (hs7_raw ▸ .step hs7_live hf7 (hs8_raw ▸ .nil _))))))))
  · simp only [hobs_eq, List.map_cons, List.map_nil, popPCs, hs_rip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip]
  · rw [hs8_eq, Cpu.setReg]
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax)]
    rw [hs7_reg .rax (by decide) (by decide), hs6_reg .rax (by decide) (by decide),
      hs5_reg .rax (by decide) (by decide), hs4_reg .rax (by decide) (by decide),
      hs3_reg .rax (by decide) (by decide), hs2_reg .rax (by decide) (by decide),
      hs1_reg .rax (by decide)]
  · rw [hs8_eq, Cpu.setReg, Regs.get_set_same, hs7_rsp]; rfl
  · intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rw [hs8_eq, Cpu.setReg]
    have hgrsp : GPR.rsp ≠ g := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [Regs.get_set_ne _ _ _ _ hgrsp]
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs7_rbx
    · rw [hs7_reg .rbp (by decide) (by decide)]; exact hs6_rbp
    · rw [hs7_reg .r12 (by decide) (by decide), hs6_reg .r12 (by decide) (by decide)]; exact hs5_r12
    · rw [hs7_reg .r13 (by decide) (by decide), hs6_reg .r13 (by decide) (by decide), hs5_reg .r13 (by decide) (by decide)]; exact hs4_r13
    · rw [hs7_reg .r14 (by decide) (by decide), hs6_reg .r14 (by decide) (by decide), hs5_reg .r14 (by decide) (by decide), hs4_reg .r14 (by decide) (by decide)]; exact hs3_r14
    · rw [hs7_reg .r15 (by decide) (by decide), hs6_reg .r15 (by decide) (by decide), hs5_reg .r15 (by decide) (by decide), hs4_reg .r15 (by decide) (by decide), hs3_reg .r15 (by decide) (by decide)]; exact hs2_r15
  · rw [hobs_eq]
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs1_rsp, val_rsp_sub_diff _ 48 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs2_rsp, val_rsp_sub_diff _ 40 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs3_rsp, val_rsp_sub_diff _ 32 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs4_rsp, val_rsp_sub_diff _ 24 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs5_rsp, val_rsp_sub_diff _ 16 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩; rw [hs6_rsp, val_rsp_sub_diff _ 8 (by decide) hrsp_ge hrsp_le]; omega
    · refine ⟨?_, fun h => absurd rfl h⟩; rw [hs7_rsp, val_rsp_plus8_diff]; omega
  · rw [hobs_eq]; unfold dataBytes
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i136, i140, i142, i144, i146, i148, i149, i150]
    apply filter_stack_addresses_nil e viewer incl
    intro d hd j hj
    simp only [List.mem_filter, beq_iff_eq] at hd
    rcases hd with ⟨hd, _⟩
    simp only [Option.getD, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only; rw [hs1_rsp, bv_sub_off_add _ 48 64 j rfl]; exact hstackIn (64 + j) (by change j < 8 at hj; omega)
    · dsimp only; rw [hs2_rsp, bv_sub_off_add _ 40 72 j rfl]; exact hstackIn (72 + j) (by change j < 8 at hj; omega)
    · dsimp only; rw [hs3_rsp, bv_sub_off_add _ 32 80 j rfl]; exact hstackIn (80 + j) (by change j < 8 at hj; omega)
    · dsimp only; rw [hs4_rsp, bv_sub_off_add _ 24 88 j rfl]; exact hstackIn (88 + j) (by change j < 8 at hj; omega)
    · dsimp only; rw [hs5_rsp, bv_sub_off_add _ 16 96 j rfl]; exact hstackIn (96 + j) (by change j < 8 at hj; omega)
    · dsimp only; rw [hs6_rsp, bv_sub_off_add _ 8 104 j rfl]; exact hstackIn (104 + j) (by change j < 8 at hj; omega)
    · dsimp only; rw [hs7_rsp, bv_rsp_112_add _ j]; exact hstackIn (112 + j) (by change j < 8 at hj; omega)
  · rw [hobs_eq]; unfold dataBytes
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
      dataAccesses, operandAccess, i136, i140, i142, i144, i146, i148, i149, i150]
    rfl

/-! ### Full Function Evaluation (`eval_fn`) -/

private theorem sub_sub_8 (x d1 d2 : Val) (h : d1 + 8#64 = d2) : x - d1 - 8#64 = x - d2 := by
  rw [← h]; bv_omega

private theorem observe_map_snd (s : Cpu) (ls : List Instr) :
    (observe s ls).map Prod.snd = ls := by
  induction ls generalizing s with
  | nil => rfl
  | cons i ls ih => simp only [observe, List.map_cons, ih]

private theorem observe_length (s : Cpu) (ls : List Instr) :
    (observe s ls).length = ls.length := by
  induction ls generalizing s with
  | nil => rfl
  | cons x xs ih => simp [observe, ih]

private theorem list_filter_congr {α : Type} {f g : α → Bool} (h : ∀ x, f x = g x)
    (xs : List α) : xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filter_cons, h x, ih]

private abbrev overflows (m : Memory) (a : Args) : Prop :=
  2 ^ 64 ≤ sumActiveBalances m a

def midPCs (b : Val) (m : Memory) (a : Args) : List Val :=
  [b + 69#64, b + 71#64, b + 76#64, b + 78#64, b + 81#64] ++ loopPCs b m a 0 0 (validatorsCount m a)

def tailPCs (b : Val) (m : Memory) (a : Args) : List Val :=
  if overflows m a then [b + 151#64] ++ popPCs b 156
  else [b + 116#64, b + 123#64, b + 126#64, b + 130#64, b + 134#64] ++ popPCs b 136

def controlPCs (b c1Base c3Base : Val) (m : Memory) (a : Args) : List Val :=
  [b, b + 1#64, b + 2#64, b + 4#64, b + 6#64, b + 8#64, b + 10#64, b + 14#64, b + 17#64, b + 20#64, b + 23#64, b + 28#64] ++
    ([c1Base, c1Base + 4#64] ++ [c3Base, c3Base + 3#64, c3Base + 7#64, c3Base + 10#64, c3Base + 12#64]) ++
    [b + 33#64, b + 37#64, b + 41#64, b + 48#64, b + 55#64, b + 58#64, b + 66#64] ++
    (if scratchSize m a < requiredScratchSize m a then [b+69#64,b+171#64] ++ popPCs b 176
     else midPCs b m a ++ tailPCs b m a)

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2400000 in
theorem evalIn (e : Contract.Env) (viewer : Env) (incl : ∀ p, stack e p → stack viewer p) (m : Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) (c1Base c3Base : Val)
    (link : LinkedAt e a.preset c1Base c3Base) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.map Prod.fst = controlPCs e.base c1Base c3Base m a ∧
      f.ms = none ∧
      trace.length ≤ stepBound m a ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      Returned e f ∧
      dataBytes viewer false (observe e.cpu (trace.map Prod.snd)) =
        ((((⟨false, addr (a.state + 48), 8⟩ ::
            ⟨false, addr a.scratch, 8⟩ ::
            ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
            ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
            (if scratchSize m a < requiredScratchSize m a then []
             else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses)).filter
          fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
      dataBytes viewer true (observe e.cpu (trace.map Prod.snd)) =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
           fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_get_current_epoch"] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 120 ∧
      trace.length =
        if scratchSize m a < requiredScratchSize m a then 36
        else 31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
  rcases hCalleePreset with ⟨htext, heo, hval, _⟩
  rcases link with ⟨
    hdisp1, hdisp3, hC1Canon, hC3Canon, hC1Fit, hC3Valid, hC1Name,
    hC1Auth, hC3Auth, hDisj01, hDisj03, hDisj13, hfetch, hload⟩
  let disp1 := c1Base - (e.base + 33#64)
  let disp3 := c3Base - (c1Base + 9#64)
  have hsz := linkedBytes_size disp1 a.preset
  have hts191 : e.textSize = 191 := htext.trans bytes0_size
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hBaseAdm.pc, heo]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.scratch := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 1 (by simp [argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, sysvArgRegs] using hBaseAdm.argValues 2 (by simp [argsList])
  have hloadAll : bytesLoaded (linkedBytes disp1 a.preset) e.base e.cpu.mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base e.cpu.mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) e.cpu.mem := by
    simpa [hload] using hBaseAdm.loaded
  obtain ⟨hload0, hload1_0, hload3_0⟩ := hloadAll
  have hb120 : e.bound = 120 := by rw [hbound]; rfl
  have hsf := hBaseAdm.stackFits
  rw [hb120] at hsf
  have hrsp0_ge : 112 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by omega
  have hstackIn : ∀ j < 120, stack e (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow; rw [hb120]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_low _
    rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
    exact hj
  have hfit_scr8 : Fits a.scratch 8 := by
    obtain ⟨_, h8, hfit⟩ := hentry.2.2.2.2.2.1
    unfold Fits at hfit ⊢; omega
  have hstack_fit_off : ∀ d ≤ 112, Fits (e.cpu.regs.get .rsp - BitVec.ofNat 64 d).toNat 8 := by
    intro d hd
    have hsub : (e.cpu.regs.get .rsp - BitVec.ofNat 64 d).toNat = (e.cpu.regs.get .rsp).toNat - d := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; omega))]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    unfold Fits; omega
  have hstack_sub_in : ∀ (d : Nat) (hd : 8 ≤ d ∧ d ≤ 112),
      ∀ j < 8, stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
    intro d hd j hj
    have heq : e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j =
        e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 ((112 - d) + j) := by
      have hd_lt : d < 2 ^ 64 := by omega
      have h112_d : (BitVec.ofNat 64 (112 - d) : Val) = 112#64 - BitVec.ofNat 64 d := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; exact hd.2))]
        simp only [BitVec.toNat_ofNat, show (112#64 : Val).toNat = 112 from rfl,
          Nat.mod_eq_of_lt (by omega : 112 - d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
      rw [BitVec.ofNat_add, h112_d]; exact bv_sub_d_add_j _ _ _
    rw [heq]; exact hstackIn _ (by omega)
  have hCallerFetch : ∀ (st : Cpu) (off : Nat) (ins : Instr),
      bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem →
      st.rip = e.base + BitVec.ofNat 64 off →
      instrAt disp1 a.preset off = some ins →
      off + ins.len ≤ 191 →
      e.fetch st = some ins := by
    intro st off ins hld hrip hi hfit
    rw [hfetch]
    exact fetchAt_caller_lift disp1 disp3 e.base c1Base c3Base a.preset
      (fetchAt_of_loaded (linkedBytes disp1 a.preset) (instrAt disp1 a.preset) e.base st off ins hld hrip hi
        (by rw [hsz]; exact hfit))
  -- Prologue: 6 pushes + sub rsp, 0x38 + 3 movs + lea + call
  -- s1: push rbx (0 -> 1)
  have hf0 := hCallerFetch e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_st := step_push_q e.cpu .rbx 1 hBaseAdm.live
  have hs1_live : s1.ms = none := by rw [hs1_raw]; exact hs1_st.1
  have hs1_mem : s1.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 8#64) (e.cpu.regs.get .rbx) 8 := by
    rw [hs1_raw]; exact hs1_st.2.1
  have hs1_rip : s1.rip = e.base + 1#64 := by rw [hs1_raw, hs1_st.2.2.1, hpc0, BitVec.add_assoc]; congr 1
  have hs1_df : s1.flags.df = false := by rw [hs1_raw, hs1_st.2.2.2.1]; exact hBaseAdm.direction
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp - 8#64 := by rw [hs1_raw]; exact hs1_st.2.2.2.2.1
  have hs1_reg : ∀ g, g ≠ .rsp → s1.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs1_raw]; exact hs1_st.2.2.2.2.2 g hg
  -- Memory invariance outside stack helper for writeN at stack slots
  have hmem_push : ∀ (mem : Mem) (d : Nat) (hd : 8 ≤ d ∧ d ≤ 112) (v : Val) (p : Val),
      ¬stack e p → (mem.writeN (e.cpu.regs.get .rsp - BitVec.ofNat 64 d) v 8).read p = mem.read p := by
    intro mem d hd v p hnp
    have hfit := hstack_fit_off d hd.2
    have hnw : ¬Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 d).toNat 8 p := by
      intro hw
      unfold Within at hw
      have hdiff : (p - (e.cpu.regs.get .rsp - BitVec.ofNat 64 d)).toNat < 8 := by
        have hsub : p.toNat - (e.cpu.regs.get .rsp - BitVec.ofNat 64 d).toNat < 8 := by omega
        have hle : e.cpu.regs.get .rsp - BitVec.ofNat 64 d ≤ p := BitVec.le_def.mpr hw.1
        rw [BitVec.toNat_sub_of_le hle]; exact hsub
      have hpeq : p = e.cpu.regs.get .rsp - BitVec.ofNat 64 d +
          BitVec.ofNat 64 (p - (e.cpu.regs.get .rsp - BitVec.ofNat 64 d)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact bv_add_sub_cancel_symm _ _
      rw [hpeq] at hnp
      exact hnp (hstack_sub_in d hd _ hdiff)
    have haddr : addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 d).toNat = e.cpu.regs.get .rsp - BitVec.ofNat 64 d :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← haddr]
    exact writeN_read_outside_within mem v 8 _ hfit p hnw
  have hload_of_noStack : ∀ (mem : Mem), (∀ p, ¬stack e p → mem.read p = e.cpu.mem.read p) →
      bytesLoaded (linkedBytes disp1 a.preset) e.base mem ∧
      bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) mem := by
    intro mem hns
    refine ⟨⟨hload0.1, fun k => ?_⟩, ⟨hload1_0.1, fun k => ?_⟩, fun k hk => ?_⟩
    · have hnst : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
        intro hs; apply (hBaseAdm.stackApart _ hs).1
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hts191]
        simpa [hsz] using k.isLt
      rw [hns _ hnst]; exact hload0.2 k
    · have hnst : ¬stack e (c1Base + BitVec.ofNat 64 k.val) := by
        intro hs
        refine (hC1Auth _ ?_).2.2 (hBaseAdm.stackPerm _ hs).2
        have hlt_k : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [show (c1LinkedBytes disp3).size = 9 from rfl]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_k]
        exact k.isLt
      rw [hns _ hnst]; exact hload1_0.2 k
    · have hnst : ¬stack e (c3Base + BitVec.ofNat 64 k) := by
        intro hs
        refine (hC3Auth _ ?_).2.2 (hBaseAdm.stackPerm _ hs).2
        have hlt_k : k < 2 ^ 64 := by rw [c3Bytes_size] at hk; omega
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_k]
        exact hk
      rw [hns _ hnst]; exact hload3_0 k hk
  have hs1_noStack : ∀ p, ¬stack e p → s1.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs1_mem]; exact hmem_push e.cpu.mem 8 (by omega) _ p hnp
  -- s2: push rbp (1 -> 2)
  have hf1 := hCallerFetch s1 1 i1 (hload_of_noStack s1.mem hs1_noStack).1 hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hs2_st := step_push_q s1 .rbp 1 hs1_live
  have hs2_live : s2.ms = none := by rw [hs2_raw]; exact hs2_st.1
  have hs2_mem : s2.mem = s1.mem.writeN (e.cpu.regs.get .rsp - 16#64) (e.cpu.regs.get .rbp) 8 := by
    have ha : s1.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 16#64 := by rw [hs1_rsp]; exact sub_sub_8 _ 8#64 16#64 rfl
    rw [hs2_raw, hs2_st.2.1, ha, hs1_reg .rbp (by decide)]
  have hs2_rip : s2.rip = e.base + 2#64 := by rw [hs2_raw, hs2_st.2.2.1, hs1_rip, BitVec.add_assoc]; congr 1
  have hs2_df : s2.flags.df = false := by rw [hs2_raw, hs2_st.2.2.2.1]; exact hs1_df
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp - 16#64 := by
    rw [hs2_raw, hs2_st.2.2.2.2.1, hs1_rsp]; exact sub_sub_8 _ 8#64 16#64 rfl
  have hs2_reg : ∀ g, g ≠ .rsp → s2.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs2_raw, hs2_st.2.2.2.2.2 g hg]; exact hs1_reg g hg
  have hs2_noStack : ∀ p, ¬stack e p → s2.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs2_mem, hmem_push s1.mem 16 (by omega) _ p hnp]; exact hs1_noStack p hnp
  -- s3: push r12 (2 -> 4)
  have hf2 := hCallerFetch s2 2 i2 (hload_of_noStack s2.mem hs2_noStack).1 hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3_st := step_push_q s2 .r12 2 hs2_live
  have hs3_live : s3.ms = none := by rw [hs3_raw]; exact hs3_st.1
  have hs3_mem : s3.mem = s2.mem.writeN (e.cpu.regs.get .rsp - 24#64) (e.cpu.regs.get .r12) 8 := by
    have ha : s2.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 24#64 := by rw [hs2_rsp]; exact sub_sub_8 _ 16#64 24#64 rfl
    rw [hs3_raw, hs3_st.2.1, ha, hs2_reg .r12 (by decide)]
  have hs3_rip : s3.rip = e.base + 4#64 := by rw [hs3_raw, hs3_st.2.2.1, hs2_rip, BitVec.add_assoc]; congr 1
  have hs3_df : s3.flags.df = false := by rw [hs3_raw, hs3_st.2.2.2.1]; exact hs2_df
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp - 24#64 := by
    rw [hs3_raw, hs3_st.2.2.2.2.1, hs2_rsp]; exact sub_sub_8 _ 16#64 24#64 rfl
  have hs3_reg : ∀ g, g ≠ .rsp → s3.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs3_raw, hs3_st.2.2.2.2.2 g hg]; exact hs2_reg g hg
  have hs3_noStack : ∀ p, ¬stack e p → s3.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs3_mem, hmem_push s2.mem 24 (by omega) _ p hnp]; exact hs2_noStack p hnp
  -- s4: push r13 (4 -> 6)
  have hf3 := hCallerFetch s3 4 i4 (hload_of_noStack s3.mem hs3_noStack).1 hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i4 s3 := ⟨_, rfl⟩
  have hs4_st := step_push_q s3 .r13 2 hs3_live
  have hs4_live : s4.ms = none := by rw [hs4_raw]; exact hs4_st.1
  have hs4_mem : s4.mem = s3.mem.writeN (e.cpu.regs.get .rsp - 32#64) (e.cpu.regs.get .r13) 8 := by
    have ha : s3.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 32#64 := by rw [hs3_rsp]; exact sub_sub_8 _ 24#64 32#64 rfl
    rw [hs4_raw, hs4_st.2.1, ha, hs3_reg .r13 (by decide)]
  have hs4_rip : s4.rip = e.base + 6#64 := by rw [hs4_raw, hs4_st.2.2.1, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_df : s4.flags.df = false := by rw [hs4_raw, hs4_st.2.2.2.1]; exact hs3_df
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp - 32#64 := by
    rw [hs4_raw, hs4_st.2.2.2.2.1, hs3_rsp]; exact sub_sub_8 _ 24#64 32#64 rfl
  have hs4_reg : ∀ g, g ≠ .rsp → s4.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs4_raw, hs4_st.2.2.2.2.2 g hg]; exact hs3_reg g hg
  have hs4_noStack : ∀ p, ¬stack e p → s4.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs4_mem, hmem_push s3.mem 32 (by omega) _ p hnp]; exact hs3_noStack p hnp
  -- s5: push r14 (6 -> 8)
  have hf4 := hCallerFetch s4 6 i6 (hload_of_noStack s4.mem hs4_noStack).1 hs4_rip rfl (by decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i6 s4 := ⟨_, rfl⟩
  have hs5_st := step_push_q s4 .r14 2 hs4_live
  have hs5_live : s5.ms = none := by rw [hs5_raw]; exact hs5_st.1
  have hs5_mem : s5.mem = s4.mem.writeN (e.cpu.regs.get .rsp - 40#64) (e.cpu.regs.get .r14) 8 := by
    have ha : s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 40#64 := by rw [hs4_rsp]; exact sub_sub_8 _ 32#64 40#64 rfl
    rw [hs5_raw, hs5_st.2.1, ha, hs4_reg .r14 (by decide)]
  have hs5_rip : s5.rip = e.base + 8#64 := by rw [hs5_raw, hs5_st.2.2.1, hs4_rip, BitVec.add_assoc]; congr 1
  have hs5_df : s5.flags.df = false := by rw [hs5_raw, hs5_st.2.2.2.1]; exact hs4_df
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hs5_raw, hs5_st.2.2.2.2.1, hs4_rsp]; exact sub_sub_8 _ 32#64 40#64 rfl
  have hs5_reg : ∀ g, g ≠ .rsp → s5.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs5_raw, hs5_st.2.2.2.2.2 g hg]; exact hs4_reg g hg
  have hs5_noStack : ∀ p, ¬stack e p → s5.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs5_mem, hmem_push s4.mem 40 (by omega) _ p hnp]; exact hs4_noStack p hnp
  -- s6: push r15 (8 -> 10)
  have hf5 := hCallerFetch s5 8 i8 (hload_of_noStack s5.mem hs5_noStack).1 hs5_rip rfl (by decide)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i8 s5 := ⟨_, rfl⟩
  have hs6_st := step_push_q s5 .r15 2 hs5_live
  have hs6_live : s6.ms = none := by rw [hs6_raw]; exact hs6_st.1
  have hs6_mem : s6.mem = s5.mem.writeN (e.cpu.regs.get .rsp - 48#64) (e.cpu.regs.get .r15) 8 := by
    have ha : s5.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64 := by rw [hs5_rsp]; exact sub_sub_8 _ 40#64 48#64 rfl
    rw [hs6_raw, hs6_st.2.1, ha, hs5_reg .r15 (by decide)]
  have hs6_rip : s6.rip = e.base + 10#64 := by rw [hs6_raw, hs6_st.2.2.1, hs5_rip, BitVec.add_assoc]; congr 1
  have hs6_df : s6.flags.df = false := by rw [hs6_raw, hs6_st.2.2.2.1]; exact hs5_df
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hs6_raw, hs6_st.2.2.2.2.1, hs5_rsp]; exact sub_sub_8 _ 40#64 48#64 rfl
  have hs6_reg : ∀ g, g ≠ .rsp → s6.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs6_raw, hs6_st.2.2.2.2.2 g hg]; exact hs5_reg g hg
  have hs6_noStack : ∀ p, ¬stack e p → s6.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs6_mem, hmem_push s5.mem 48 (by omega) _ p hnp]; exact hs5_noStack p hnp
  -- Verify saved callee-saved values on s6.mem in [rsp0 - 48, rsp0)
  have hslot_disj : ∀ (d1 d2 : Nat) (hd1 : d1 ≤ 112) (hd2 : d2 ≤ 112) (hne : d2 + 8 ≤ d1 ∨ d1 + 8 ≤ d2),
      ∀ j < 8, ¬Within (e.cpu.regs.get .rsp - BitVec.ofNat 64 d1).toNat 8
        ((e.cpu.regs.get .rsp - BitVec.ofNat 64 d2) + BitVec.ofNat 64 j) := by
    intro d1 d2 hd1 hd2 hne j hj hw
    unfold Within at hw
    have ha1 : (e.cpu.regs.get .rsp - BitVec.ofNat 64 d1).toNat = (e.cpu.regs.get .rsp).toNat - d1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64)]; omega))]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64)]
    have ha2 : ((e.cpu.regs.get .rsp - BitVec.ofNat 64 d2) + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - d2 + j := by
      have hs : (e.cpu.regs.get .rsp - BitVec.ofNat 64 d2).toNat = (e.cpu.regs.get .rsp).toNat - d2 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d2 < 2 ^ 64)]; omega))]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d2 < 2 ^ 64)]
      rw [BitVec.toNat_add, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [ha1, ha2] at hw
    omega
  have hread_push_unchanged : ∀ (mem : Mem) (d1 d2 : Nat) (hd1 : d1 ≤ 112) (hd2 : d2 ≤ 112)
      (hne : d2 + 8 ≤ d1 ∨ d1 + 8 ≤ d2) (v : Val),
      (mem.writeN (e.cpu.regs.get .rsp - BitVec.ofNat 64 d1) v 8).readSize .q
        (e.cpu.regs.get .rsp - BitVec.ofNat 64 d2) =
      mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 d2) := by
    intro mem d1 d2 hd1 hd2 hne v
    have hfit := hstack_fit_off d1 hd1
    have haddr : addr (e.cpu.regs.get .rsp - BitVec.ofNat 64 d1).toNat = e.cpu.regs.get .rsp - BitVec.ofNat 64 d1 :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [← haddr]
    exact writeN_readSize_outside_within mem v _ hfit _ (hslot_disj d1 d2 hd1 hd2 hne)
  have hs6_saved :
      s6.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      s6.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      s6.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      s6.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      s6.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      s6.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx := by
    have hr15 : s6.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 := by
      rw [hs6_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 48 (by decide))
    have hr14 : s6.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 := by
      rw [hs6_mem, hread_push_unchanged _ 48 40 (by decide) (by decide) (by omega)]
      rw [hs5_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 40 (by decide))
    have hr13 : s6.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 := by
      rw [hs6_mem, hread_push_unchanged _ 48 32 (by decide) (by decide) (by omega)]
      rw [hs5_mem, hread_push_unchanged _ 40 32 (by decide) (by decide) (by omega)]
      rw [hs4_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 32 (by decide))
    have hr12 : s6.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 := by
      rw [hs6_mem, hread_push_unchanged _ 48 24 (by decide) (by decide) (by omega)]
      rw [hs5_mem, hread_push_unchanged _ 40 24 (by decide) (by decide) (by omega)]
      rw [hs4_mem, hread_push_unchanged _ 32 24 (by decide) (by decide) (by omega)]
      rw [hs3_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 24 (by decide))
    have hrbp : s6.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp := by
      rw [hs6_mem, hread_push_unchanged _ 48 16 (by decide) (by decide) (by omega)]
      rw [hs5_mem, hread_push_unchanged _ 40 16 (by decide) (by decide) (by omega)]
      rw [hs4_mem, hread_push_unchanged _ 32 16 (by decide) (by decide) (by omega)]
      rw [hs3_mem, hread_push_unchanged _ 24 16 (by decide) (by decide) (by omega)]
      rw [hs2_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 16 (by decide))
    have hrbx : s6.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx := by
      rw [hs6_mem, hread_push_unchanged _ 48 8 (by decide) (by decide) (by omega)]
      rw [hs5_mem, hread_push_unchanged _ 40 8 (by decide) (by decide) (by omega)]
      rw [hs4_mem, hread_push_unchanged _ 32 8 (by decide) (by decide) (by omega)]
      rw [hs3_mem, hread_push_unchanged _ 24 8 (by decide) (by decide) (by omega)]
      rw [hs2_mem, hread_push_unchanged _ 16 8 (by decide) (by decide) (by omega)]
      rw [hs1_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 8 (by decide))
    exact ⟨hr15, hr14, hr13, hr12, hrbp, hrbx⟩
  have hs6_ret_mem : s6.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [← bv_sub_zero (e.cpu.regs.get .rsp)]
    rw [hs6_mem, hread_push_unchanged _ 48 0 (by decide) (by decide) (by omega)]
    rw [hs5_mem, hread_push_unchanged _ 40 0 (by decide) (by decide) (by omega)]
    rw [hs4_mem, hread_push_unchanged _ 32 0 (by decide) (by decide) (by omega)]
    rw [hs3_mem, hread_push_unchanged _ 24 0 (by decide) (by decide) (by omega)]
    rw [hs2_mem, hread_push_unchanged _ 16 0 (by decide) (by decide) (by omega)]
    rw [hs1_mem, hread_push_unchanged _ 8 0 (by decide) (by decide) (by omega)]
  -- s7: sub $0x38, %rsp (10 -> 14)
  have hf6 := hCallerFetch s6 10 i10 (hload_of_noStack s6.mem hs6_noStack).1 hs6_rip rfl (by decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i10 s6 := ⟨_, rfl⟩
  have hs7_st := step_sub_reg_imm_q s6 .rsp 0x38#64 4 hs6_live
  have hs7_live : s7.ms = none := by rw [hs7_raw]; exact hs7_st.1
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_raw]; exact hs7_st.2.1
  have hs7_rip : s7.rip = e.base + 14#64 := by rw [hs7_raw, hs7_st.2.2.1, hs6_rip, BitVec.add_assoc]; congr 1
  have hs7_df : s7.flags.df = false := by rw [hs7_raw, hs7_st.2.2.2.1]; exact hs6_df
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    rw [hs7_raw, hs7_st.2.2.2.2.1, hs6_rsp]; exact bv_sub_sub_eq _ 48#64 0x38#64 104#64 rfl
  have hs7_reg : ∀ g, g ≠ .rsp → s7.regs.get g = e.cpu.regs.get g := by
    intro g hg; rw [hs7_raw, hs7_st.2.2.2.2.2 g hg]; exact hs6_reg g hg
  -- s8: mov %rdi, %rbx (14 -> 17)
  have hf7 := hCallerFetch s7 14 i14 (hload_of_noStack s7.mem (hs7_mem ▸ hs6_noStack)).1 hs7_rip rfl (by decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i14 s7 := ⟨_, rfl⟩
  have hs8_st := step_mov_reg_reg_q s7 .rbx .rdi 3 hs7_live
  have hs8_live : s8.ms = none := by rw [hs8_raw]; exact hs8_st.1
  have hs8_mem : s8.mem = s6.mem := by rw [hs8_raw, hs8_st.2.1]; exact hs7_mem
  have hs8_rip : s8.rip = e.base + 17#64 := by rw [hs8_raw, hs8_st.2.2.1, hs7_rip, BitVec.add_assoc]; congr 1
  have hs8_df : s8.flags.df = false := by rw [hs8_raw, hs8_st.2.2.2.1]; exact hs7_df
  have hs8_rbx : s8.regs.get .rbx = addr a.state := by
    rw [hs8_raw, hs8_st.2.2.2.2.1, hs7_reg .rdi (by decide), hrdi0]
  have hs8_reg : ∀ g, g ≠ .rbx → s8.regs.get g = s7.regs.get g := by
    intro g hg; rw [hs8_raw]; exact hs8_st.2.2.2.2.2 g hg
  -- s9: mov %rsi, %rbp (17 -> 20)
  have hf8 := hCallerFetch s8 17 i17 (hload_of_noStack s8.mem (hs8_mem ▸ hs6_noStack)).1 hs8_rip rfl (by decide)
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i17 s8 := ⟨_, rfl⟩
  have hs9_st := step_mov_reg_reg_q s8 .rbp .rsi 3 hs8_live
  have hs9_live : s9.ms = none := by rw [hs9_raw]; exact hs9_st.1
  have hs9_mem : s9.mem = s6.mem := by rw [hs9_raw, hs9_st.2.1]; exact hs8_mem
  have hs9_rip : s9.rip = e.base + 20#64 := by rw [hs9_raw, hs9_st.2.2.1, hs8_rip, BitVec.add_assoc]; congr 1
  have hs9_df : s9.flags.df = false := by rw [hs9_raw, hs9_st.2.2.2.1]; exact hs8_df
  have hs9_rbp : s9.regs.get .rbp = addr a.scratch := by
    rw [hs9_raw, hs9_st.2.2.2.2.1, hs8_reg .rsi (by decide), hs7_reg .rsi (by decide), hrsi0]
  have hs9_reg : ∀ g, g ≠ .rbp → s9.regs.get g = s8.regs.get g := by
    intro g hg; rw [hs9_raw]; exact hs9_st.2.2.2.2.2 g hg
  -- s10: mov %rdx, %r12 (20 -> 23)
  have hf9 := hCallerFetch s9 20 i20 (hload_of_noStack s9.mem (hs9_mem ▸ hs6_noStack)).1 hs9_rip rfl (by decide)
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i20 s9 := ⟨_, rfl⟩
  have hs10_st := step_mov_reg_reg_q s9 .r12 .rdx 3 hs9_live
  have hs10_live : s10.ms = none := by rw [hs10_raw]; exact hs10_st.1
  have hs10_mem : s10.mem = s6.mem := by rw [hs10_raw, hs10_st.2.1]; exact hs9_mem
  have hs10_rip : s10.rip = e.base + 23#64 := by rw [hs10_raw, hs10_st.2.2.1, hs9_rip, BitVec.add_assoc]; congr 1
  have hs10_df : s10.flags.df = false := by rw [hs10_raw, hs10_st.2.2.2.1]; exact hs9_df
  have hs10_r12 : s10.regs.get .r12 = addr a.out := by
    rw [hs10_raw, hs10_st.2.2.2.2.1, hs9_reg .rdx (by decide), hs8_reg .rdx (by decide),
      hs7_reg .rdx (by decide), hrdx0]
  have hs10_reg : ∀ g, g ≠ .r12 → s10.regs.get g = s9.regs.get g := by
    intro g hg; rw [hs10_raw]; exact hs10_st.2.2.2.2.2 g hg
  -- s11: lea 0x20(%rsp), %rsi (23 -> 28)
  have hf10 := hCallerFetch s10 23 i23 (hload_of_noStack s10.mem (hs10_mem ▸ hs6_noStack)).1 hs10_rip rfl (by decide)
  obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i23 s10 := ⟨_, rfl⟩
  have hs11_st := step_lea_q s10 .rsi { base := some .rsp, disp := 0x20#64 } 5 hs10_live rfl
  let tmpAddr : Nat := (e.cpu.regs.get .rsp - 72#64).toNat
  have htmp_fit : Fits tmpAddr 8 := hstack_fit_off 72 (by decide)
  have htmp_toNat : addr tmpAddr = e.cpu.regs.get .rsp - 72#64 :=
    BitVec.eq_of_toNat_eq (by simp [addr, tmpAddr])
  have htmp_in : ∀ j < 8, stack e (addr tmpAddr + BitVec.ofNat 64 j) := by
    rw [htmp_toNat]; exact hstack_sub_in 72 (by omega)
  have hs11_live : s11.ms = none := by rw [hs11_raw]; exact hs11_st.1
  have hs11_mem : s11.mem = s6.mem := by rw [hs11_raw, hs11_st.2.1]; exact hs10_mem
  have hs11_rip : s11.rip = e.base + 28#64 := by rw [hs11_raw, hs11_st.2.2.1, hs10_rip, BitVec.add_assoc]; congr 1
  have hs11_df : s11.flags.df = false := by rw [hs11_raw, hs11_st.2.2.2.1]; exact hs10_df
  have hs11_rsi : s11.regs.get .rsi = addr tmpAddr := by
    rw [hs11_raw, hs11_st.2.2.2.2.1]; dsimp only [Ea.offset]
    rw [hs10_reg .rsp (by decide), hs9_reg .rsp (by decide), hs8_reg .rsp (by decide), hs7_rsp, htmp_toNat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv_add_zero]
    exact bv_sub_add_eq _ 104#64 0x20#64 72#64 rfl
  have hs11_reg : ∀ g, g ≠ .rsi → s11.regs.get g = s10.regs.get g := by
    intro g hg; rw [hs11_raw]; exact hs11_st.2.2.2.2.2 g hg
  have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    rw [hs11_reg .rsp (by decide), hs10_reg .rsp (by decide), hs9_reg .rsp (by decide), hs8_reg .rsp (by decide)]; exact hs7_rsp
  have hs11_rdi : s11.regs.get .rdi = addr a.state := by
    rw [hs11_reg .rdi (by decide), hs10_reg .rdi (by decide), hs9_reg .rdi (by decide),
      hs8_reg .rdi (by decide), hs7_reg .rdi (by decide), hrdi0]
  -- s12: call rel32 (28 -> c1Base)
  have hf11 := hCallerFetch s11 28 (i28 disp1) (hload_of_noStack s11.mem (hs11_mem ▸ hs6_noStack)).1 hs11_rip rfl (by simp)
  obtain ⟨s12, hs12_raw⟩ : ∃ s12, s12 = X86.step (i28 disp1) s11 := ⟨_, rfl⟩
  have hcall_canon : canonical (s11.rip + 5#64 + disp1) = true := by
    have heq : s11.rip + 5#64 + disp1 = c1Base := by
      rw [hs11_rip, BitVec.add_assoc]; dsimp only [disp1]; exact bv_call_target2 e.base 28#64 5#64 33#64 c1Base rfl
    rw [heq]; exact hC1Canon
  have hs12_st := step_call_rel s11 disp1 hs11_live hcall_canon
  have hs12_live : s12.ms = none := by rw [hs12_raw]; exact hs12_st.1
  have hs12_mem : s12.mem = s6.mem.writeN (e.cpu.regs.get .rsp - 112#64) (e.base + 33#64) 8 := by
    rw [hs12_raw, hs12_st.2.1, hs11_mem, hs11_rsp, hs11_rip, BitVec.add_assoc, bv_sub_sub_eq _ 104#64 8#64 112#64 rfl, bv_lea_add]
  have hs12_rip : s12.rip = c1Base := by
    rw [hs12_raw, hs12_st.2.2.1, hs11_rip, BitVec.add_assoc]; dsimp only [disp1]; exact bv_call_target2 e.base 28#64 5#64 33#64 c1Base rfl
  have hs12_df : s12.flags.df = false := by rw [hs12_raw, hs12_st.2.2.2.1]; exact hs11_df
  have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := by
    rw [hs12_raw, hs12_st.2.2.2.2.1, hs11_rsp]; exact bv_sub_sub_eq _ 104#64 8#64 112#64 rfl
  have hs12_reg : ∀ g, g ≠ .rsp → s12.regs.get g = s11.regs.get g := by
    intro g hg; rw [hs12_raw]; exact hs12_st.2.2.2.2.2 g hg
  have hs12_noStack : ∀ p, ¬stack e p → s12.mem.read p = e.cpu.mem.read p := by
    intro p hnp; rw [hs12_mem, hmem_push s6.mem 112 (by omega) _ p hnp]; exact hs6_noStack p hnp
  have hs12_saved :
      s12.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      s12.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      s12.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      s12.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      s12.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      s12.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx := by
    rw [hs12_mem]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hread_push_unchanged _ 112 48 (by decide) (by decide) (by omega)]; exact hs6_saved.1
    · rw [hread_push_unchanged _ 112 40 (by decide) (by decide) (by omega)]; exact hs6_saved.2.1
    · rw [hread_push_unchanged _ 112 32 (by decide) (by decide) (by omega)]; exact hs6_saved.2.2.1
    · rw [hread_push_unchanged _ 112 24 (by decide) (by decide) (by omega)]; exact hs6_saved.2.2.2.1
    · rw [hread_push_unchanged _ 112 16 (by decide) (by decide) (by omega)]; exact hs6_saved.2.2.2.2.1
    · rw [hread_push_unchanged _ 112 8 (by decide) (by decide) (by omega)]; exact hs6_saved.2.2.2.2.2
  have hs12_ret_mem : s12.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [← bv_sub_zero (e.cpu.regs.get .rsp)]
    rw [hs12_mem, hread_push_unchanged _ 112 0 (by decide) (by decide) (by omega)]
    rw [bv_sub_zero]; exact hs6_ret_mem
  -- Invoke callee `lantern_get_current_epoch`
  let c1Args : GetCurrentEpoch.Args := ⟨a.preset, a.state, tmpAddr⟩
  have hfitSt : Fits a.state (GetCurrentEpoch.beaconStateMinBytes a.preset) := by
    have h1 := hentry.2.1
    have h2 : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    unfold Fits at h1 ⊢; omega
  have htmp_al : tmpAddr % 8 = 0 := by
    have hrsp_al := hBaseAdm.aligned
    have h72 : tmpAddr = (e.cpu.regs.get .rsp).toNat - 72 := by
      dsimp only [tmpAddr]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (72#64 : Val).toNat = 72 from rfl]; omega))]; rfl
    rw [h72]; omega
  have hc1Ent : GetCurrentEpoch.spec.entry s12.mem.read c1Args := by
    refine ⟨hentry.1, hfitSt, htmp_al, htmp_fit, ?_⟩
    unfold Apart
    apply Classical.byContradiction
    intro hnot
    change ¬(tmpAddr + 8 ≤ a.state ∨ a.state + GetCurrentEpoch.beaconStateMinBytes a.preset ≤ tmpAddr) at hnot
    have h2 : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hm_pos : 0 < GetCurrentEpoch.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    let qNat := max tmpAddr a.state
    have hq_tmp : tmpAddr ≤ qNat ∧ qNat < tmpAddr + 8 := by simp only [qNat]; omega
    have hq_st : a.state ≤ qNat ∧ qNat < a.state + beaconStateMinBytes a.preset := by simp only [qNat]; omega
    have hq_lt : qNat < 2 ^ 64 := by unfold Fits at htmp_fit; omega
    have hq_toNat : (addr qNat).toNat = qNat := addr_toNat_of_lt hq_lt
    have hst_q : stack e (addr qNat) := by
      have heq : addr qNat = addr tmpAddr + BitVec.ofNat 64 (qNat - tmpAddr) := by
        rw [← BitVec.ofNat_add, show tmpAddr + (qNat - tmpAddr) = qNat from by omega]
      rw [heq]
      exact htmp_in (qNat - tmpAddr) (by omega)
    exact (hBaseAdm.stackApart (addr qNat) hst_q).2.1
      (Or.inl (by unfold Within; rw [hq_toNat]; exact hq_st))
  have hc1Stack_sub : ∀ p, (p - (e.cpu.regs.get .rsp - 112#64 + 8 - 8#64)).toNat < 8 → stack e p := by
    intro p hp
    have heq : e.cpu.regs.get .rsp - 112#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_c1_low _
    rw [heq] at hp
    unfold stack stackLow; rw [hb120]
    have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_low _
    rw [hlow]; omega
  have hstack_no_c1 : ∀ p, stack e p → ¬((p - c1Base).toNat < 9) := fun p hs hc =>
    (hC1Auth p hc).2.2 (hBaseAdm.stackPerm p hs).2
  have hstack_no_c3 : ∀ p, stack e p → ¬((p - c3Base).toNat < (c3Bytes a.preset).size) := fun p hs hc =>
    (hC3Auth p hc).2.2 (hBaseAdm.stackPerm p hs).2
  have hc1RetCanon : canonical (s12.mem.readSize .q (s12.regs.get .rsp)) = true := by
    rw [hs12_rsp, hs12_mem, readSize_q_writeN_self _ _ _ (hstack_fit_off 112 (by decide))]
    exact bytesLoaded_canonical_at hload0 33 (by rw [hsz]; decide)
  let eC1 : Contract.Env :=
    { base := c1Base
      textSize := 9
      fetch := c1Fetch disp3 c1Base c3Base a.preset
      loaded := fun mem => bytesLoaded (c1LinkedBytes disp3) c1Base mem ∧
        Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded c3Base (c3Bytes a.preset) mem
      valid := True
      calleeName := e.calleeName
      cpu := s12
      authority :=
        { readable := fun p => spec.readable m a p ∨ stack e p ∨ (p - c1Base).toNat < 9 ∨ (p - c3Base).toNat < (c3Bytes a.preset).size
          writable := fun p => stack e p
          executable := fun p => (p - c1Base).toNat < 9 ∨ (p - c3Base).toNat < (c3Bytes a.preset).size }
      bound := 8
      entryOffset := 0 }
  have hc1Load_s12 := hload_of_noStack s12.mem hs12_noStack
  have hc1HasPreset : Lantern.Proofs.X86_64.lantern_get_current_epoch.HasCalleePreset eC1 a.preset :=
    ⟨rfl, rfl, rfl, c3Base, hdisp3, hC3Canon, hC3Valid,
      fun q hq => ⟨Or.inr (Or.inr (Or.inr hq)), Or.inr hq, fun hs => hstack_no_c3 q hs hq⟩,
      hDisj13, rfl, rfl⟩
  have hc1Adm : Lantern.X86_64.lantern_get_current_epoch.machine.admissible eC1 s12.mem.read c1Args := by
    refine ⟨⟨⟨a.preset, hc1HasPreset⟩, ?_, rfl⟩, hc1HasPreset⟩
    · refine
        { valid := trivial
          loaded := ⟨hc1Load_s12.2.1, hc1Load_s12.2.2⟩
          live := hs12_live
          pc := by simp [eC1, hs12_rip]
          memory := fun _ => rfl
          argCount := by simp [GetCurrentEpoch.argsList]
          argFit := by
            intro x hx
            simp only [GetCurrentEpoch.argsList, c1Args, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · have h1 := hentry.2.1; have hpos : 0 < beaconStateMinBytes a.preset := by cases a.preset <;> decide
              unfold Fits at h1; omega
            · have h1 := htmp_fit; unfold Fits at h1; omega
          argValues := fun i hi => by
            match i with
            | 0 => simpa [eC1, GetCurrentEpoch.argsList, c1Args, sysvArgRegs, hs12_reg .rdi (by decide)] using hs11_rdi
            | 1 => simpa [eC1, GetCurrentEpoch.argsList, c1Args, sysvArgRegs, hs12_reg .rsi (by decide)] using hs11_rsi
            | _ + 2 => change _ < 2 at hi; omega
          direction := hs12_df
          aligned := by
            have h112 : (e.cpu.regs.get .rsp - 112#64).toNat = (e.cpu.regs.get .rsp).toNat - 112 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Val).toNat = 112 from rfl]; omega))]; rfl
            change (s12.regs.get .rsp).toNat % 16 = 8
            rw [hs12_rsp, h112]
            have := hBaseAdm.aligned; omega
          stackFits := by
            have h112 : (e.cpu.regs.get .rsp - 112#64).toNat = (e.cpu.regs.get .rsp).toNat - 112 := by
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (112#64 : Val).toNat = 112 from rfl]; omega))]; rfl
            change 8 ≤ (s12.regs.get .rsp).toNat + 8 ∧ (s12.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
            rw [hs12_rsp, h112]; omega
          returnCanonical := hc1RetCanon
          stackApart := fun p hst => by
            have hst' : (p - (e.cpu.regs.get .rsp - 112#64 + 8 - 8#64)).toNat < 8 := by
              change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hst
              have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := hs12_rsp
              have hb : eC1.bound = 8 := rfl
              rw [hr, hb] at hst; exact hst
            have hse := hc1Stack_sub p hst'
            refine ⟨?_, ?_, ?_⟩
            · exact hstack_no_c1 p hse
            · intro hr
              apply (hBaseAdm.stackApart p hse).2.1
              exact Or.inl (by
                dsimp only [c1Args, GetCurrentEpoch.spec, GetCurrentEpoch.readable, Within] at hr ⊢
                have h2 : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
                omega)
            · intro hw
              dsimp only [c1Args, GetCurrentEpoch.spec, GetCurrentEpoch.writable, Within] at hw
              have hpeq : p = e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (p - (e.cpu.regs.get .rsp - 112#64)).toNat := by
                rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact bv_add_sub_cancel_symm _ _
              have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 104 := by
                have h1 := val_sub_112_add_off_toNat (e.cpu.regs.get .rsp) hrsp0_ge hrsp0_le (p - (e.cpu.regs.get .rsp - 112#64)).toNat (by
                  have heq : e.cpu.regs.get .rsp - 112#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_c1_low _
                  rw [heq] at hst'; exact Nat.lt_trans hst' (by decide))
                have hlt_8 : (p - (e.cpu.regs.get .rsp - 112#64)).toNat < 8 := by
                  have heq : e.cpu.regs.get .rsp - 112#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_c1_low _
                  rw [heq] at hst'; exact hst'
                rw [← hpeq] at h1; omega
              have h72 : tmpAddr = (e.cpu.regs.get .rsp).toNat - 72 := by
                dsimp only [tmpAddr]
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (72#64 : Val).toNat = 72 from rfl]; omega))]; rfl
              omega
          dataApart := fun p hp hc => hstack_no_c1 p (by
            dsimp only [c1Args, GetCurrentEpoch.spec, GetCurrentEpoch.writable, Within] at hp
            have haddr : (addr tmpAddr).toNat = tmpAddr := addr_toNat_of_lt (by unfold Fits at htmp_fit; omega)
            have hle : addr tmpAddr ≤ p := BitVec.le_def.mpr (by rw [haddr]; exact hp.1)
            have hlt : (p - addr tmpAddr).toNat < 8 := by rw [BitVec.toNat_sub_of_le hle, haddr]; omega
            have hpeq : addr tmpAddr + BitVec.ofNat 64 (p - addr tmpAddr).toNat = p := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv_add_sub_cancel_symm _ _).symm
            rw [← hpeq]; exact htmp_in _ hlt) hc
          codePerm := fun p hc => ⟨Or.inr (Or.inr (Or.inl hc)), Or.inl hc⟩
          stackPerm := fun p hst => by
            have hst' : (p - (e.cpu.regs.get .rsp - 112#64 + 8 - 8#64)).toNat < 8 := by
              change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hst
              have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := hs12_rsp
              have hb : eC1.bound = 8 := rfl
              rw [hr, hb] at hst; exact hst
            exact ⟨Or.inr (Or.inl (hc1Stack_sub p hst')), hc1Stack_sub p hst'⟩
          readPerm := fun p hp => Or.inl (Or.inl (by
            dsimp only [c1Args, GetCurrentEpoch.spec, GetCurrentEpoch.readable, Within] at hp ⊢
            have h2 : GetCurrentEpoch.beaconStateMinBytes a.preset ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
            omega))
          writePerm := fun p hp => by
            dsimp only [c1Args, GetCurrentEpoch.spec, GetCurrentEpoch.writable, Within] at hp
            have haddr : (addr tmpAddr).toNat = tmpAddr := addr_toNat_of_lt (by unfold Fits at htmp_fit; omega)
            have hle : addr tmpAddr ≤ p := BitVec.le_def.mpr (by rw [haddr]; exact hp.1)
            have hlt : (p - addr tmpAddr).toNat < 8 := by rw [BitVec.toNat_sub_of_le hle, haddr]; omega
            have hpeq : addr tmpAddr + BitVec.ofNat 64 (p - addr tmpAddr).toNat = p := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv_add_sub_cancel_symm _ _).symm
            have hst : stack e p := by rw [← hpeq]; exact htmp_in _ hlt
            exact ⟨Or.inr (Or.inl hst), hst⟩ }
  obtain ⟨⟨fc1, runC1, trC1, hrunC1, hclC1, rfl⟩, hForallC1⟩ :=
    Lantern.X86_64.lantern_get_current_epoch.equal eC1 s12.mem.read c1Args hc1Ent hc1Adm
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 trC1) ⟨trC1, hrunC1, hclC1, rfl⟩
  have hdisj3_tmp : ∀ k < 13, ¬Within tmpAddr 8 (c3Base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hst : stack e (c3Base + BitVec.ofNat 64 k) := by
      unfold Within at hw
      have haddr : (addr tmpAddr).toNat = tmpAddr := addr_toNat_of_lt (by unfold Fits at htmp_fit; omega)
      have hle : addr tmpAddr ≤ c3Base + BitVec.ofNat 64 k := BitVec.le_def.mpr (by rw [haddr]; exact hw.1)
      have hlt : (c3Base + BitVec.ofNat 64 k - addr tmpAddr).toNat < 8 := by rw [BitVec.toNat_sub_of_le hle, haddr]; omega
      have hpeq : addr tmpAddr + BitVec.ofNat 64 (c3Base + BitVec.ofNat 64 k - addr tmpAddr).toNat = c3Base + BitVec.ofNat 64 k := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv_add_sub_cancel_symm _ _).symm
      rw [← hpeq]; exact htmp_in _ hlt
    exact hstack_no_c3 _ hst (by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), c3Bytes_size]
      exact hk)
  have hdisjStack_tmp : ∀ j < 8, ¬Within tmpAddr 8 (s12.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hs12_rsp] at hw
    unfold Within at hw
    rw [val_sub_112_add_off_toNat _ hrsp0_ge hrsp0_le j (by omega)] at hw
    have h72 : tmpAddr = (e.cpu.regs.get .rsp).toNat - 72 := by
      dsimp only [tmpAddr]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (72#64 : Val).toNat = 72 from rfl]; omega))]; rfl
    omega
  obtain ⟨hfc1_live, hlenC1, hpcsC1, hreadsC1, hwritesC1, hnocallC1, hrspC1⟩ :=
    gce_trace_info hc1Load_s12.2.1 hc1Load_s12.2.2 hC3Valid
      (by dsimp only [disp3]; exact bv_call_target1 (c1Base + 9#64) c3Base) hC3Canon hDisj13 hs12_live hs12_rip
      (by rw [hs12_reg .rsi (by decide)]; exact hs11_rsi) htmp_fit hdisj3_tmp hdisjStack_tmp hc1RetCanon
      hrunC1 hclC1
  have hfc1_rip : fc1.rip = e.base + 33#64 := by
    have h1 := hRetC1.1
    have hret12 : s12.mem.readSize .q (s12.regs.get .rsp) = e.base + 33#64 := by
      rw [hs12_rsp, hs12_mem]; exact readSize_q_writeN_self _ _ _ (hstack_fit_off 112 (by decide))
    change fc1.rip = eC1.cpu.mem.readSize .q (eC1.cpu.regs.get .rsp) at h1
    rw [h1, hret12]
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
    have h1 := hRetC1.2.1
    change fc1.regs.get .rsp = s12.regs.get .rsp + 8 at h1
    rw [h1, hs12_rsp]; exact bv_sub_add_eq _ 112#64 8#64 104#64 rfl
  have hfc1_saved_regs : ∀ g ∈ sysvCalleeSaved, fc1.regs.get g = s12.regs.get g := fun g hg => hRetC1.2.2.1 g hg
  have hfc1_rbx : fc1.regs.get .rbx = addr a.state := by
    rw [hfc1_saved_regs .rbx (by simp [sysvCalleeSaved]), hs12_reg .rbx (by decide),
      hs11_reg .rbx (by decide), hs10_reg .rbx (by decide), hs9_reg .rbx (by decide), hs8_rbx]
  have hfc1_rbp : fc1.regs.get .rbp = addr a.scratch := by
    rw [hfc1_saved_regs .rbp (by simp [sysvCalleeSaved]), hs12_reg .rbp (by decide),
      hs11_reg .rbp (by decide), hs10_reg .rbp (by decide), hs9_rbp]
  have hfc1_r12 : fc1.regs.get .r12 = addr a.out := by
    rw [hfc1_saved_regs .r12 (by simp [sysvCalleeSaved]), hs12_reg .r12 (by decide),
      hs11_reg .r12 (by decide), hs10_r12]
  have hfc1_r13 : fc1.regs.get .r13 = e.cpu.regs.get .r13 := by
    rw [hfc1_saved_regs .r13 (by simp [sysvCalleeSaved]), hs12_reg .r13 (by decide),
      hs11_reg .r13 (by decide), hs10_reg .r13 (by decide), hs9_reg .r13 (by decide),
      hs8_reg .r13 (by decide), hs7_reg .r13 (by decide)]
  have hfc1_r14 : fc1.regs.get .r14 = e.cpu.regs.get .r14 := by
    rw [hfc1_saved_regs .r14 (by simp [sysvCalleeSaved]), hs12_reg .r14 (by decide),
      hs11_reg .r14 (by decide), hs10_reg .r14 (by decide), hs9_reg .r14 (by decide),
      hs8_reg .r14 (by decide), hs7_reg .r14 (by decide)]
  have hfc1_r15 : fc1.regs.get .r15 = e.cpu.regs.get .r15 := by
    rw [hfc1_saved_regs .r15 (by simp [sysvCalleeSaved]), hs12_reg .r15 (by decide),
      hs11_reg .r15 (by decide), hs10_reg .r15 (by decide), hs9_reg .r15 (by decide),
      hs8_reg .r15 (by decide), hs7_reg .r15 (by decide)]
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_noStack : ∀ p, ¬stack e p → fc1.mem.read p = e.cpu.mem.read p := by
    intro p hnp
    have hnw1 : ¬Within tmpAddr 8 p := fun hw => hnp (by
      unfold Within at hw
      have haddr : (addr tmpAddr).toNat = tmpAddr := addr_toNat_of_lt (by unfold Fits at htmp_fit; omega)
      have hle : addr tmpAddr ≤ p := BitVec.le_def.mpr (by rw [haddr]; exact hw.1)
      have hlt : (p - addr tmpAddr).toNat < 8 := by rw [BitVec.toNat_sub_of_le hle, haddr]; omega
      have hpeq : addr tmpAddr + BitVec.ofNat 64 (p - addr tmpAddr).toNat = p := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact (bv_add_sub_cancel_symm _ _).symm
      rw [← hpeq]; exact htmp_in _ hlt)
    have hnst1 : ¬stack eC1 p := fun hst => hnp (hc1Stack_sub p (by
      change (p - (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hst
      have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := hs12_rsp
      have hb : eC1.bound = 8 := rfl
      rw [hr, hb] at hst; exact hst))
    have hpu := hGC1.unchanged p hnw1 (fun h => h) hnst1
    change fc1.mem.read p = s12.mem.read p at hpu
    rw [hpu]; exact hs12_noStack p hnp
  have hfc1_unch_slot : ∀ d, (d = 48 ∨ d = 40 ∨ d = 32 ∨ d = 24 ∨ d = 16 ∨ d = 8 ∨ d = 0) →
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 d) =
      s12.mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 d) := by
      intro d hd
      apply readSize_eq_of_agree
      intro j hj; change j < 8 at hj
      have hnw : ¬Within tmpAddr 8 (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
        intro hw; unfold Within at hw
        have ha : (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - d + j := by
          have hd_le : d ≤ 112 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hs : (e.cpu.regs.get .rsp - BitVec.ofNat 64 d).toNat = (e.cpu.regs.get .rsp).toNat - d := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]; omega))]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
          rw [BitVec.toNat_add, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have h72 : tmpAddr = (e.cpu.regs.get .rsp).toNat - 72 := by
          dsimp only [tmpAddr]
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (72#64 : Val).toNat = 72 from rfl]; omega))]; rfl
        rw [ha, h72] at hw
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hnst : ¬stack eC1 (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
        intro hst
        change (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j -
            (eC1.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 eC1.bound)).toNat < eC1.bound at hst
        have hr : eC1.cpu.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 := hs12_rsp
        have hb : eC1.bound = 8 := rfl
        rw [hr, hb] at hst
        have hlow : e.cpu.regs.get .rsp - 112#64 + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_c1_low _
        rw [hlow] at hst
        have hd_le : d ≤ 48 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have h1 : (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 112#64)).toNat = 112 - d + j := by
          have hd_lt : d < 2 ^ 64 := by omega
          have hsub : e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp - 112#64) =
              BitVec.ofNat 64 (112 - d + j) := by
            have h112_d : (BitVec.ofNat 64 (112 - d) : Val) = 112#64 - BitVec.ofNat 64 d := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_lt, show (112#64 : Val).toNat = 112 from rfl]; omega))]
              simp only [BitVec.toNat_ofNat, show (112#64 : Val).toNat = 112 from rfl,
                Nat.mod_eq_of_lt (by omega : 112 - d < 2 ^ 64), Nat.mod_eq_of_lt hd_lt]
            rw [BitVec.ofNat_add, h112_d]; exact bv_sub_diff_112 _ _ _
          rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 112 - d + j < 2 ^ 64)]
        rw [h1] at hst; omega
      exact hGC1.unchanged _ hnw (fun h => h) hnst
  have hfc1_saved_mem :
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      fc1.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx :=
    ⟨by rw [hfc1_unch_slot 48 (by omega)]; exact hs12_saved.1,
     by rw [hfc1_unch_slot 40 (by omega)]; exact hs12_saved.2.1,
     by rw [hfc1_unch_slot 32 (by omega)]; exact hs12_saved.2.2.1,
     by rw [hfc1_unch_slot 24 (by omega)]; exact hs12_saved.2.2.2.1,
     by rw [hfc1_unch_slot 16 (by omega)]; exact hs12_saved.2.2.2.2.1,
     by rw [hfc1_unch_slot 8 (by omega)]; exact hs12_saved.2.2.2.2.2⟩
  have hfc1_ret_mem : fc1.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [← bv_sub_zero (e.cpu.regs.get .rsp)]
    rw [hfc1_unch_slot 0 (by omega), bv_sub_zero]
    exact hs12_ret_mem
  have hfc1_tmp_val : fc1.mem.readSize .q (addr tmpAddr) = BitVec.ofNat 64 (currentEpoch m a) := by
    have hhold := hGC1.result.2
    change HoldsU64 fc1.mem.read tmpAddr (GetCurrentEpoch.ref c1Args.preset s12.mem.read c1Args.state) at hhold
    have hs12_slot : u64At s12.mem.read (a.state + beaconStateSlotOffset) = u64At m (a.state + beaconStateSlotOffset) :=
      u64At_eq_of_agree (fun j hj => by
        have hw := within_of_add_of_le hentry.2.1 (slot_offset_fits a.preset) hj
        have hsl := slot_offset_fits a.preset
        rw [addr_add_nat _ j (by have h := hentry.2.1; unfold Fits at h; omega)] at hw
        have hnst : ¬stack e (addr (a.state + beaconStateSlotOffset + j)) := fun hs =>
          (hBaseAdm.stackApart _ hs).2.1 (Or.inl hw)
        rw [hs12_noStack _ hnst, hBaseAdm.memory])
    have href_eq : GetCurrentEpoch.ref c1Args.preset s12.mem.read c1Args.state = currentEpoch m a := by
      rw [GetCurrentEpoch.ref_eq_computeEpochAtSlot]
      unfold currentEpoch
      dsimp only [c1Args, GetCurrentEpoch.beaconStateSlotOffset]
      change ComputeEpochAtSlot.ref a.preset (u64At s12.mem.read (a.state + beaconStateSlotOffset)) =
        ComputeEpochAtSlot.ref a.preset (u64At m (a.state + beaconStateSlotOffset))
      rw [hs12_slot]
    rw [href_eq] at hhold
    unfold HoldsU64 at hhold
    apply BitVec.eq_of_toNat_eq
    rw [readSize_q_u64At fc1.mem fc1.mem.read tmpAddr (fun _ => rfl) htmp_fit, hhold.2]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (currentEpoch_lt m a)]
  have hfc1_m : ∀ p, spec.readable m a p → fc1.mem.read p = m p := by
    intro p hp
    have hnst : ¬stack e p := fun hs => (hBaseAdm.stackApart p hs).2.1 hp
    rw [hfc1_noStack p hnst]; exact hBaseAdm.memory p
  have hrunC1_lifted : Run e.fetch s12 trC1 fc1 := by
    refine run_mono (fun st ins hf => ?_) hrunC1
    rw [hfetch]
    exact fetchAt_callee1_lift disp1 disp3 e.base c1Base c3Base a.preset
      (fun q hq => hDisj01 q (by change (q - e.base).toNat < e.textSize; rw [htext, bytes0_size, ← hsz]; exact hq))
      (fun q hq => hDisj03 q (by change (q - e.base).toNat < e.textSize; rw [htext, bytes0_size, ← hsz]; exact hq))
      st ins hf
  -- Post-call size check: i33, i37, i41, i48, i55, i58, i66, i69
  have hload_fc1 := hload_of_noStack fc1.mem hfc1_noStack
  -- s13: mov (%rbp), %rax (33 -> 37)
  have hf12 := hCallerFetch fc1 33 i33 hload_fc1.1 hfc1_rip rfl (by decide)
  obtain ⟨s13, hs13_raw⟩ : ∃ s13, s13 = X86.step i33 fc1 := ⟨_, rfl⟩
  have hs13_st := step_mov_reg_mem_q fc1 .rax { base := some .rbp } 4 hfc1_live rfl
  have hs13_ea : Ea.addr { base := some .rbp } fc1 (fc1.rip + 4#64) = addr a.scratch := by
    simp [Ea.addr, Ea.offset, hfc1_rbp]
  have hs13_live : s13.ms = none := by rw [hs13_raw]; exact hs13_st.1
  have hs13_mem : s13.mem = fc1.mem := by rw [hs13_raw]; exact hs13_st.2.1
  have hs13_rip : s13.rip = e.base + 37#64 := by rw [hs13_raw, hs13_st.2.2.1, hfc1_rip, BitVec.add_assoc]; congr 1
  have hs13_df : s13.flags.df = false := by rw [hs13_raw, hs13_st.2.2.2.1]; exact hfc1_df
  have hs13_rax : s13.regs.get .rax = BitVec.ofNat 64 (scratchSize m a) := by
    rw [hs13_raw, hs13_st.2.2.2.2.1, hs13_ea]
    rw [readSize_eq_of_agree fc1.mem e.cpu.mem .q _ (fun j hj => by
      have hw := within_of_add_of_le (off := 0) (n := 8) hfit_scr8 (by decide) hj
      rw [Nat.add_zero] at hw
      rw [hfc1_m _ (Or.inr (Or.inr hw)), hBaseAdm.memory])]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.scratch hBaseAdm.memory hfit_scr8
  have hs13_reg : ∀ g, g ≠ .rax → s13.regs.get g = fc1.regs.get g := by
    intro g hg; rw [hs13_raw]; exact hs13_st.2.2.2.2.2 g hg
  -- s14: sub $8, %rax (37 -> 41)
  have hf13 := hCallerFetch s13 37 i37 (hs13_mem ▸ hload_fc1.1) hs13_rip rfl (by decide)
  obtain ⟨s14, hs14_raw⟩ : ∃ s14, s14 = X86.step i37 s13 := ⟨_, rfl⟩
  have hs14_st := step_sub_reg_imm_q s13 .rax 8#64 4 hs13_live
  have hs14_live : s14.ms = none := by rw [hs14_raw]; exact hs14_st.1
  have hs14_mem : s14.mem = fc1.mem := by rw [hs14_raw, hs14_st.2.1]; exact hs13_mem
  have hs14_rip : s14.rip = e.base + 41#64 := by rw [hs14_raw, hs14_st.2.2.1, hs13_rip, BitVec.add_assoc]; congr 1
  have hs14_df : s14.flags.df = false := by rw [hs14_raw, hs14_st.2.2.2.1]; exact hs13_df
  have hscr_ge8 : 8 ≤ scratchSize m a := hentry.2.2.2.2.2.1.2.1
  have hscr_lt64 : scratchSize m a < 2 ^ 64 := Mem.u64At_lt m _
  have hs14_rax : s14.regs.get .rax = BitVec.ofNat 64 (scratchSize m a - 8) := by
    rw [hs14_raw, hs14_st.2.2.2.2.1, hs13_rax]
    apply BitVec.eq_of_toNat_eq
    have hscr_toNat : (BitVec.ofNat 64 (scratchSize m a)).toNat = scratchSize m a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscr_lt64]
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [hscr_toNat]
      exact Nat.le_trans (by decide : (8#64 : Val).toNat ≤ 8) hscr_ge8))]
    rw [hscr_toNat, show (8#64 : Val).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : scratchSize m a - 8 < 2 ^ 64)]
  have hs14_reg : ∀ g, g ≠ .rax → s14.regs.get g = s13.regs.get g := by
    intro g hg; rw [hs14_raw]; exact hs14_st.2.2.2.2.2 g hg
  -- s15: mov validatorsCountOffset(%rbx), %rdx (41 -> 48)
  have hf14 := hCallerFetch s14 41 (i41 a.preset) (hs14_mem ▸ hload_fc1.1) hs14_rip rfl (by cases a.preset <;> decide)
  obtain ⟨s15, hs15_raw⟩ : ∃ s15, s15 = X86.step (i41 a.preset) s14 := ⟨_, rfl⟩
  have hs15_st := step_mov_reg_mem_q s14 .rdx { base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) } 7 hs14_live rfl
  have hs15_ea : Ea.addr { base := some .rbx, disp := BitVec.ofNat 64 (validatorsCountOffset a.preset) } s14 (s14.rip + 7#64) =
      addr (a.state + validatorsCountOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hs14_reg .rbx (by decide), hs13_reg .rbx (by decide), hfc1_rbx]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv_add_zero]
    have hfit := hentry.2.1; unfold Fits at hfit
    have hvc := validators_count_offset_fits a.preset
    exact addr_add_nat a.state (validatorsCountOffset a.preset) (by omega)
  have hs15_live : s15.ms = none := by rw [hs15_raw]; exact hs15_st.1
  have hs15_mem : s15.mem = fc1.mem := by rw [hs15_raw, hs15_st.2.1]; exact hs14_mem
  have hs15_rip : s15.rip = e.base + 48#64 := by rw [hs15_raw, hs15_st.2.2.1, hs14_rip, BitVec.add_assoc]; congr 1
  have hs15_df : s15.flags.df = false := by rw [hs15_raw, hs15_st.2.2.2.1]; exact hs14_df
  have hs15_rdx : s15.regs.get .rdx = BitVec.ofNat 64 (validatorsCount m a) := by
    rw [hs15_raw, hs15_st.2.2.2.2.1, hs15_ea, hs14_mem]
    have hfit_vc : Fits (a.state + validatorsCountOffset a.preset) 8 := by
      have hfit := hentry.2.1; have hvc := validators_count_offset_fits a.preset; unfold Fits at *; omega
    rw [readSize_eq_of_agree fc1.mem e.cpu.mem .q _ (fun j hj => by
      rw [hfc1_m _ (Or.inl (within_of_add_of_le hentry.2.1 (validators_count_offset_fits a.preset) hj)), hBaseAdm.memory])]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hBaseAdm.memory hfit_vc
  have hs15_reg : ∀ g, g ≠ .rdx → s15.regs.get g = s14.regs.get g := by
    intro g hg; rw [hs15_raw]; exact hs15_st.2.2.2.2.2 g hg
  -- s16: mov validatorsOffset(%rbx), %rcx (48 -> 55)
  have hf15 := hCallerFetch s15 48 (i48 a.preset) (hs15_mem ▸ hload_fc1.1) hs15_rip rfl (by cases a.preset <;> decide)
  obtain ⟨s16, hs16_raw⟩ : ∃ s16, s16 = X86.step (i48 a.preset) s15 := ⟨_, rfl⟩
  have hs16_st := step_mov_reg_mem_q s15 .rcx { base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset a.preset) } 7 hs15_live rfl
  have hs16_ea : Ea.addr { base := some .rbx, disp := BitVec.ofNat 64 (validatorsOffset a.preset) } s15 (s15.rip + 7#64) =
      addr (a.state + validatorsOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hs15_reg .rbx (by decide), hs14_reg .rbx (by decide),
      hs13_reg .rbx (by decide), hfc1_rbx]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [bv_add_zero]
    have hfit := hentry.2.1; unfold Fits at hfit
    have hvo := validators_offset_fits a.preset
    exact addr_add_nat a.state (validatorsOffset a.preset) (by omega)
  have hs16_live : s16.ms = none := by rw [hs16_raw]; exact hs16_st.1
  have hs16_mem : s16.mem = fc1.mem := by rw [hs16_raw, hs16_st.2.1]; exact hs15_mem
  have hs16_rip : s16.rip = e.base + 55#64 := by rw [hs16_raw, hs16_st.2.2.1, hs15_rip, BitVec.add_assoc]; congr 1
  have hs16_df : s16.flags.df = false := by rw [hs16_raw, hs16_st.2.2.2.1]; exact hs15_df
  have hs16_rcx : s16.regs.get .rcx = BitVec.ofNat 64 (validatorsPartOffset m a) := by
    rw [hs16_raw, hs16_st.2.2.2.2.1, hs16_ea, hs15_mem]
    have hfit_vo : Fits (a.state + validatorsOffset a.preset) 8 := by
      have hfit := hentry.2.1; have hvo := validators_offset_fits a.preset; unfold Fits at *; omega
    rw [readSize_eq_of_agree fc1.mem e.cpu.mem .q _ (fun j hj => by
      rw [hfc1_m _ (Or.inl (within_of_add_of_le hentry.2.1 (validators_offset_fits a.preset) hj)), hBaseAdm.memory])]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hBaseAdm.memory hfit_vo
  have hs16_reg : ∀ g, g ≠ .rcx → s16.regs.get g = s15.regs.get g := by
    intro g hg; rw [hs16_raw]; exact hs16_st.2.2.2.2.2 g hg
  -- s17: add %rbx, %rcx (55 -> 58)
  have hf16 := hCallerFetch s16 55 i55 (hs16_mem ▸ hload_fc1.1) hs16_rip rfl (by decide)
  obtain ⟨s17, hs17_raw⟩ : ∃ s17, s17 = X86.step i55 s16 := ⟨_, rfl⟩
  have hs17_st := step_add_reg_reg_q s16 .rcx .rbx 3 hs16_live
  have hs17_live : s17.ms = none := by rw [hs17_raw]; exact hs17_st.1
  have hs17_mem : s17.mem = fc1.mem := by rw [hs17_raw, hs17_st.2.1]; exact hs16_mem
  have hs17_rip : s17.rip = e.base + 58#64 := by rw [hs17_raw, hs17_st.2.2.1, hs16_rip, BitVec.add_assoc]; congr 1
  have hs17_df : s17.flags.df = false := by rw [hs17_raw, hs17_st.2.2.2.1]; exact hs16_df
  have hs17_rcx : s17.regs.get .rcx = addr (a.state + validatorsPartOffset m a) := by
    rw [hs17_raw, hs17_st.2.2.2.2.1, hs16_rcx, hs16_reg .rbx (by decide), hs15_reg .rbx (by decide),
      hs14_reg .rbx (by decide), hs13_reg .rbx (by decide), hfc1_rbx]
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add a.state (validatorsPartOffset m a)).symm
  have hs17_reg : ∀ g, g ≠ .rcx → s17.regs.get g = s16.regs.get g := by
    intro g hg; rw [hs17_raw]; exact hs17_st.2.2.2.2.2 g hg
  -- s18: lea 0x18(,%rdx,8), %r8 (58 -> 66)
  have hf17 := hCallerFetch s17 58 i58 (hs17_mem ▸ hload_fc1.1) hs17_rip rfl (by decide)
  obtain ⟨s18, hs18_raw⟩ : ∃ s18, s18 = X86.step i58 s17 := ⟨_, rfl⟩
  have hs18_st := step_lea_q s17 .r8 { base := none, index := some .rdx, scale := .s8, disp := 0x18#64 } 8 hs17_live rfl
  have hs18_live : s18.ms = none := by rw [hs18_raw]; exact hs18_st.1
  have hs18_mem : s18.mem = fc1.mem := by rw [hs18_raw, hs18_st.2.1]; exact hs17_mem
  have hs18_rip : s18.rip = e.base + 66#64 := by rw [hs18_raw, hs18_st.2.2.1, hs17_rip, BitVec.add_assoc]; congr 1
  have hs18_df : s18.flags.df = false := by rw [hs18_raw, hs18_st.2.2.2.1]; exact hs17_df
  have hs18_r8 : s18.regs.get .r8 = BitVec.ofNat 64 (24 + 8 * validatorsCount m a) := by
    rw [hs18_raw, hs18_st.2.2.2.2.1]; dsimp only [Ea.offset, Scale.toVal]
    rw [hs17_reg .rdx (by decide), hs16_reg .rdx (by decide), hs15_rdx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_ea_24_8 (validatorsCount m a)
  have hs18_reg : ∀ g, g ≠ .r8 → s18.regs.get g = s17.regs.get g := by
    intro g hg; rw [hs18_raw]; exact hs18_st.2.2.2.2.2 g hg
  -- s19: cmp %r8, %rax (66 -> 69)
  have hf18 := hCallerFetch s18 66 i66 (hs18_mem ▸ hload_fc1.1) hs18_rip rfl (by decide)
  obtain ⟨s19, hs19_raw⟩ : ∃ s19, s19 = X86.step i66 s18 := ⟨_, rfl⟩
  have hstop18 : s18.stopped = false := by simp [Cpu.stopped, hs18_live]
  have hs19_eq : s19 = (s18.setFlags (Flags.sub .q (s18.getReg .q .rax) (s18.getReg .q .r8) s18.flags)).setRip (s18.rip + 3#64) := by
    rw [hs19_raw]; simp [X86.step, hstop18, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  have hs19_live : s19.ms = none := by rw [hs19_eq]; exact hs18_live
  have hs19_mem : s19.mem = fc1.mem := by rw [hs19_eq]; exact hs18_mem
  have hs19_rip : s19.rip = e.base + 69#64 := by rw [hs19_eq, hs18_rip, BitVec.add_assoc]; rfl
  have hs19_df : s19.flags.df = false := by rw [hs19_eq]; exact hs18_df
  have hs19_regs : s19.regs = s18.regs := by rw [hs19_eq]; rfl
  have h24_lt : 24 + 8 * validatorsCount m a < 2 ^ 64 := by
    have hfit_part := hentry.2.2.2.2.1; unfold Fits validatorMemBytes at hfit_part; omega
  have hscr_lt : scratchSize m a - 8 < 2 ^ 64 := by
    have := Mem.u64At_lt m a.scratch; unfold scratchSize at *; omega
  have hcc69 : Cc.eval .b s19.flags = decide (scratchSize m a < requiredScratchSize m a) := by
    rw [hs19_eq]; dsimp only [Cpu.setRip, Cpu.setFlags]
    rw [getReg_q, getReg_q, cc_b_sub_q, hs18_r8,
      hs18_reg .rax (by decide), hs17_reg .rax (by decide), hs16_reg .rax (by decide),
      hs15_reg .rax (by decide), hs14_rax]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hscr_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24_lt]
    unfold requiredScratchSize
    congr 1; apply propext; omega
  have hf19 := hCallerFetch s19 69 i69 (hs19_mem ▸ hload_fc1.1) hs19_rip rfl (by decide)
  -- Shared pre-trace up to s19
  let preCaller1 : List Instr := [i0, i1, i2, i4, i6, i8, i10, i14, i17, i20, i23, i28 disp1]
  let preCaller2 : List Instr := [i33, i37, i41 a.preset, i48 a.preset, i55, i58, i66]
  have hpre1_obs : observe e.cpu preCaller1 =
      [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i4), (s4, i6), (s5, i8), (s6, i10), (s7, i14),
       (s8, i17), (s9, i20), (s10, i23), (s11, i28 disp1)] := by
    simp only [preCaller1, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
      ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw]
  have hpre1_run : Run e.fetch e.cpu ((observe e.cpu preCaller1).map fun x => (x.1.rip, x.2)) s12 := by
    rw [hpre1_obs]
    exact .step hBaseAdm.live hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸ .step hs2_live hf2
      (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸ .step hs4_live hf4 (hs5_raw ▸ .step hs5_live hf5
        (hs6_raw ▸ .step hs6_live hf6 (hs7_raw ▸ .step hs7_live hf7 (hs8_raw ▸ .step hs8_live hf8
          (hs9_raw ▸ .step hs9_live hf9 (hs10_raw ▸ .step hs10_live hf10
            (hs11_raw ▸ .step hs11_live hf11 (hs12_raw ▸ .nil _))))))))))))
  obtain ⟨fc1Cpu, hfc1Cpu⟩ : ∃ c : Cpu, c = fc1 := ⟨fc1, rfl⟩
  have hs13_raw_cpu : s13 = X86.step i33 fc1Cpu := hfc1Cpu ▸ hs13_raw
  have hpre2_obs : observe fc1 preCaller2 =
      [(fc1Cpu, i33), (s13, i37), (s14, i41 a.preset), (s15, i48 a.preset), (s16, i55), (s17, i58), (s18, i66)] := by
    rw [← hfc1Cpu]
    simp only [preCaller2, observe, ← hs13_raw_cpu, ← hs14_raw, ← hs15_raw, ← hs16_raw, ← hs17_raw, ← hs18_raw]
  have hpre2_run : Run e.fetch fc1 ((observe fc1 preCaller2).map fun x => (x.1.rip, x.2)) s19 := by
    rw [hpre2_obs, hfc1Cpu]
    exact .step hfc1_live hf12 (hs13_raw ▸ .step hs13_live hf13 (hs14_raw ▸ .step hs14_live hf14
      (hs15_raw ▸ .step hs15_live hf15 (hs16_raw ▸ .step hs16_live hf16
        (hs17_raw ▸ .step hs17_live hf17 (hs18_raw ▸ .step hs18_live hf18 (hs19_raw ▸ .nil _)))))))
  -- Check accesses & stack & calls of preCaller1, trC1, preCaller2
  have hpre1_rsp : ∀ z ∈ observe e.cpu preCaller1,
      ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧ isReturn z.2 = false := by
    intro z hz; rw [hpre1_obs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by rw [val_rsp_plus8_diff]; omega, rfl⟩
    · refine ⟨by rw [hs1_rsp, val_rsp_sub_diff _ 8 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs2_rsp, val_rsp_sub_diff _ 16 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs3_rsp, val_rsp_sub_diff _ 24 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs4_rsp, val_rsp_sub_diff _ 32 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs5_rsp, val_rsp_sub_diff _ 40 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs6_rsp, val_rsp_sub_diff _ 48 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs7_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs8_reg .rsp (by decide), hs7_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs9_reg .rsp (by decide), hs8_reg .rsp (by decide), hs7_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs10_reg .rsp (by decide), hs9_reg .rsp (by decide), hs8_reg .rsp (by decide), hs7_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
    · refine ⟨by rw [hs11_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl⟩
  have hpre1_dataR : dataBytes viewer false (observe e.cpu preCaller1) = [] := by
    rw [hpre1_obs]; unfold dataBytes
    simp [accessList, accessOf, dataAccesses, operandAccess, i0, i1, i2, i4, i6, i8, i10, i14, i17, i20, i23]
  have hpre1_dataW : dataBytes viewer true (observe e.cpu preCaller1) = [] := by
    have hacc1 : accessList (observe e.cpu preCaller1) =
        [⟨true, e.cpu.regs.get .rsp - 8#64, 8⟩,
         ⟨true, s1.regs.get .rsp - 8#64, 8⟩,
         ⟨true, s2.regs.get .rsp - 8#64, 8⟩,
         ⟨true, s3.regs.get .rsp - 8#64, 8⟩,
         ⟨true, s4.regs.get .rsp - 8#64, 8⟩,
         ⟨true, s5.regs.get .rsp - 8#64, 8⟩,
         ⟨true, s11.regs.get .rsp - 8#64, 8⟩] := by
      rw [hpre1_obs]
      simp [accessList, accessOf, dataAccesses, operandAccess, i0, i1, i2, i4, i6, i8, i10, i14, i17, i20, i23, i28]
    unfold dataBytes; rw [hacc1]
    simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true]
    apply filter_stack_addresses_nil e viewer incl
    intro d hd j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstack_sub_in 8 (by omega) j hj
    · dsimp only; rw [hs1_rsp]; have : e.cpu.regs.get .rsp - 8#64 - 8#64 = e.cpu.regs.get .rsp - 16#64 := bv_sub_sub_eq _ 8#64 8#64 16#64 rfl
      rw [this]; exact hstack_sub_in 16 (by omega) j hj
    · dsimp only; rw [hs2_rsp]; have : e.cpu.regs.get .rsp - 16#64 - 8#64 = e.cpu.regs.get .rsp - 24#64 := bv_sub_sub_eq _ 16#64 8#64 24#64 rfl
      rw [this]; exact hstack_sub_in 24 (by omega) j hj
    · dsimp only; rw [hs3_rsp]; have : e.cpu.regs.get .rsp - 24#64 - 8#64 = e.cpu.regs.get .rsp - 32#64 := bv_sub_sub_eq _ 24#64 8#64 32#64 rfl
      rw [this]; exact hstack_sub_in 32 (by omega) j hj
    · dsimp only; rw [hs4_rsp]; have : e.cpu.regs.get .rsp - 32#64 - 8#64 = e.cpu.regs.get .rsp - 40#64 := bv_sub_sub_eq _ 32#64 8#64 40#64 rfl
      rw [this]; exact hstack_sub_in 40 (by omega) j hj
    · dsimp only; rw [hs5_rsp]; have : e.cpu.regs.get .rsp - 40#64 - 8#64 = e.cpu.regs.get .rsp - 48#64 := bv_sub_sub_eq _ 40#64 8#64 48#64 rfl
      rw [this]; exact hstack_sub_in 48 (by omega) j hj
    · dsimp only; rw [hs11_rsp]; have : e.cpu.regs.get .rsp - 104#64 - 8#64 = e.cpu.regs.get .rsp - 112#64 := bv_sub_sub_eq _ 104#64 8#64 112#64 rfl
      rw [this]; exact hstack_sub_in 112 (by omega) j hj
  have hpre1_calls : calls e (observe e.cpu preCaller1) = ["lantern_get_current_epoch"] := by
    rw [hpre1_obs]
    simp only [calls, List.filterMap_cons, List.filterMap_nil, callName, i0, i1, i2, i4, i6, i8, i10, i14, i17, i20, i23, i28]
    change [e.calleeName (s11.rip + BitVec.ofNat 64 5 + disp1)] = _
    have hrip_c1 : s11.rip + BitVec.ofNat 64 5 + disp1 = c1Base := by
      rw [hs11_rip, BitVec.add_assoc]; dsimp only [disp1]; exact bv_call_target2 e.base 28#64 5#64 33#64 c1Base rfl
    rw [hrip_c1, hC1Name]
  have hpre2_rsp : ∀ z ∈ observe fc1 preCaller2,
      ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧ isCall z.2 = false ∧ isReturn z.2 = false := by
    intro z hz; rw [hpre2_obs] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h13 : s13.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs13_reg .rsp (by decide)]; exact hfc1_rsp
    have h14 : s14.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs14_reg .rsp (by decide)]; exact h13
    have h15 : s15.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs15_reg .rsp (by decide)]; exact h14
    have h16 : s16.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs16_reg .rsp (by decide)]; exact h15
    have h17 : s17.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs17_reg .rsp (by decide)]; exact h16
    have h18 : s18.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs18_reg .rsp (by decide)]; exact h17
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by rw [hfc1Cpu, hfc1_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl, rfl⟩
    · refine ⟨by rw [h13, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl, rfl⟩
    · refine ⟨by rw [h14, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, by cases a.preset <;> rfl, by cases a.preset <;> rfl⟩
    · refine ⟨by rw [h15, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, by cases a.preset <;> rfl, by cases a.preset <;> rfl⟩
    · refine ⟨by rw [h16, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl, rfl⟩
    · refine ⟨by rw [h17, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl, rfl⟩
    · refine ⟨by rw [h18, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega, rfl, rfl⟩
  have hpre2_acc : accessList (observe fc1 preCaller2) =
      [⟨false, addr a.scratch, 8⟩,
       ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩] := by
    rw [hpre2_obs]
    have hfitSt : Fits a.state (beaconStateMinBytes a.preset) := hentry.2.1
    have hvcFit : a.state + validatorsCountOffset a.preset < 2 ^ 64 := by
      have := validators_count_offset_fits a.preset; unfold Fits at hfitSt; omega
    have hvoFit : a.state + validatorsOffset a.preset < 2 ^ 64 := by
      have := validators_offset_fits a.preset; unfold Fits at hfitSt; omega
    revert hvcFit hvoFit
    cases a.preset <;> intro hvcFit hvoFit <;>
      · simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
          i33, i37, i41, i48, i55, i58, i66, hfc1Cpu,
          hfc1_rbp, hfc1_rbx, hs13_reg .rbx (by decide), hs14_reg .rbx (by decide),
          hs15_reg .rbx (by decide)]
        exact ⟨addr_add_nat _ _ hvcFit, addr_add_nat _ _ hvoFit⟩
  have hpre2_calls : calls e (observe fc1 preCaller2) = [] := by
    rw [hpre2_obs]; cases a.preset <;> simp [calls, callName, i33, i37, i41, i48, i55, i58, i66]
  have hc1_accR : dataBytes viewer false (observe s12 (trC1.map Prod.snd)) =
      ((DataAccess.addresses ⟨false, addr (a.state + 48), 8⟩).filter fun p => !decide (stack viewer p) && !decide (code viewer p)) := by
    unfold dataBytes; rw [hreadsC1]
    have hrsp_nil : (([⟨false, s12.regs.get .rsp, 8⟩] : List DataAccess).flatMap DataAccess.addresses).filter
        (fun p => !decide (stack viewer p) && !decide (code viewer p)) = [] :=
      filter_stack_addresses_nil e viewer incl _ fun d hd j hj => by
        simp only [List.mem_singleton] at hd; subst hd
        rw [hs12_rsp]; exact hstack_sub_in 112 (by omega) j hj
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    have hnil' : (DataAccess.addresses ⟨false, s12.regs.get .rsp, 8⟩).filter
        (fun p => !decide (stack viewer p) && !decide (code viewer p)) = [] := by simpa using hrsp_nil
    have hrdi12 : s12.regs.get .rdi + 48#64 = addr (a.state + 48) := by
      rw [hs12_reg .rdi (by decide), hs11_rdi]
      have hfit := hentry.2.1; unfold Fits at hfit
      have hs := slot_offset_fits a.preset
      exact addr_add_nat a.state 48 (by omega)
    rw [hnil', List.append_nil, hrdi12]
  have hc1_accW : dataBytes viewer true (observe s12 (trC1.map Prod.snd)) = [] := by
    unfold dataBytes; rw [hwritesC1]
    apply filter_stack_addresses_nil e viewer incl; intro d hd j hj
    simp only [List.mem_singleton] at hd; subst hd
    rw [hs12_reg .rsi (by decide), hs11_rsi]; exact htmp_in j hj
  have hc1_calls : calls e (observe s12 (trC1.map Prod.snd)) = [] :=
    calls_eq_nil_of_no_call e _ hnocallC1
  -- Case split on buffer capacity
  have hheadpcs :
      ((observe e.cpu preCaller1).map (fun z => z.1.rip) ++ trC1.map Prod.fst ++
        (observe fc1 preCaller2).map (fun z => z.1.rip)) =
      [e.base, e.base + 1#64, e.base + 2#64, e.base + 4#64, e.base + 6#64, e.base + 8#64, e.base + 10#64, e.base + 14#64, e.base + 17#64, e.base + 20#64, e.base + 23#64, e.base + 28#64] ++
      ([c1Base, c1Base + 4#64] ++ [c3Base, c3Base + 3#64, c3Base + 7#64, c3Base + 10#64, c3Base + 12#64]) ++
      [e.base + 33#64, e.base + 37#64, e.base + 41#64, e.base + 48#64, e.base + 55#64, e.base + 58#64, e.base + 66#64] := by
    simp only [hpre1_obs, hpre2_obs, List.map_cons, List.map_nil, hpc0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip, hs8_rip, hs9_rip, hs10_rip, hs11_rip, hpcsC1, hfc1Cpu, hfc1_rip, hs13_rip, hs14_rip, hs15_rip, hs16_rip, hs17_rip, hs18_rip]
    rw [BitVec.add_zero]
  by_cases hsmall : scratchSize m a < requiredScratchSize m a
  · -- Branch A: BUFFER_TOO_SMALL
    have hcc69_t : Cc.eval .b s19.flags = true := by rw [hcc69, decide_eq_true hsmall]
    have hcan171 : canonical (s19.rip + 2#64 + 0x64#64) = true := by
      rw [hs19_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 171 (by rw [hsz]; decide)
    obtain ⟨s20, hs20_raw⟩ : ∃ s20, s20 = X86.step i69 s19 := ⟨_, rfl⟩
    have hs20 : s20 = { s19 with rip := e.base + 171#64 } := by
      rw [hs20_raw]; dsimp only [i69]
      rw [step_jcc .b 0x64#64 (by simp [Live, hs19_live]) (fun _ => hcan171), hcc69_t]
      have h171 : s19.rip + BitVec.ofNat 64 2 + 0x64#64 = e.base + 171#64 := by
        rw [hs19_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp only [ite_true, h171]
    have hs20_live : s20.ms = none := by rw [hs20]; exact hs19_live
    have hs20_mem : s20.mem = fc1.mem := by rw [hs20]; exact hs19_mem
    have hs20_rip : s20.rip = e.base + 171#64 := by rw [hs20]
    have hs20_df : s20.flags.df = false := by rw [hs20]; exact hs19_df
    have hs20_reg : ∀ g, s20.regs.get g = s18.regs.get g := fun g => by rw [hs20, hs19_regs]
    -- s21: movl $1, %eax (171 -> 176)
    have hf20 := hCallerFetch s20 171 i171 (hs20_mem ▸ hload_fc1.1) hs20_rip rfl (by decide)
    obtain ⟨s21, hs21_raw⟩ : ∃ s21, s21 = X86.step i171 s20 := ⟨_, rfl⟩
    have hs21_st := step_mov_reg_imm_d s20 .rax 1#64 5 hs20_live
    have hs21_live : s21.ms = none := by rw [hs21_raw]; exact hs21_st.1
    have hs21_mem : s21.mem = fc1.mem := by rw [hs21_raw, hs21_st.2.1]; exact hs20_mem
    have hs21_rip : s21.rip = e.base + 176#64 := by rw [hs21_raw, hs21_st.2.2.1, hs20_rip, BitVec.add_assoc]; congr 1
    have hs21_df : s21.flags.df = false := by rw [hs21_raw, hs21_st.2.2.2.1]; exact hs20_df
    have hs21_rax : s21.regs.get .rax = 1#64 := by
      rw [hs21_raw, hs21_st.2.2.2.2.1]; decide
    have hs21_reg : ∀ g, g ≠ .rax → s21.regs.get g = s20.regs.get g := by
      intro g hg; rw [hs21_raw]; exact hs21_st.2.2.2.2.2 g hg
    have hs21_rsp : s21.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      rw [hs21_reg .rsp (by decide), hs20_reg .rsp, hs18_reg .rsp (by decide),
        hs17_reg .rsp (by decide), hs16_reg .rsp (by decide), hs15_reg .rsp (by decide),
        hs14_reg .rsp (by decide), hs13_reg .rsp (by decide)]; exact hfc1_rsp
    have hs21_r13 : s21.regs.get .r13 = e.cpu.regs.get .r13 := by
      rw [hs21_reg .r13 (by decide), hs20_reg .r13, hs18_reg .r13 (by decide),
        hs17_reg .r13 (by decide), hs16_reg .r13 (by decide), hs15_reg .r13 (by decide),
        hs14_reg .r13 (by decide), hs13_reg .r13 (by decide)]; exact hfc1_r13
    have hs21_r14 : s21.regs.get .r14 = e.cpu.regs.get .r14 := by
      rw [hs21_reg .r14 (by decide), hs20_reg .r14, hs18_reg .r14 (by decide),
        hs17_reg .r14 (by decide), hs16_reg .r14 (by decide), hs15_reg .r14 (by decide),
        hs14_reg .r14 (by decide), hs13_reg .r14 (by decide)]; exact hfc1_r14
    have hs21_r15 : s21.regs.get .r15 = e.cpu.regs.get .r15 := by
      rw [hs21_reg .r15 (by decide), hs20_reg .r15, hs18_reg .r15 (by decide),
        hs17_reg .r15 (by decide), hs16_reg .r15 (by decide), hs15_reg .r15 (by decide),
        hs14_reg .r15 (by decide), hs13_reg .r15 (by decide)]; exact hfc1_r15
    obtain ⟨fFinal, hepil_run, hpop, hf_live, hf_mem, hf_rip, hf_df, hf_rax, hf_rsp, hf_cs,
      hepil_obs, hepil_dataR, hepil_dataW⟩ :=
      eval_pop_epilogue e viewer incl disp1 a.preset hCallerFetch hb120 hBaseAdm.stackFits hBaseAdm.returnCanonical
        176 (Or.inr (Or.inr rfl)) s21 hs21_live hs21_rip (hs21_mem ▸ hload_fc1.1) hs21_df hs21_rsp
        hs21_r13 hs21_r14 hs21_r15 (hs21_mem ▸ hfc1_saved_mem) (hs21_mem ▸ hfc1_ret_mem)
    let midErr : List Instr := [i69, i171]
    have hmid_obs : observe s19 midErr = [(s19, i69), (s20, i171)] := by
      simp only [midErr, observe, ← hs20_raw]
    have hmid_run : Run e.fetch s19 ((observe s19 midErr).map fun x => (x.1.rip, x.2)) s21 := by
      rw [hmid_obs]; exact .step hs19_live hf19 (hs20_raw ▸ .step hs20_live hf20 (hs21_raw ▸ .nil _))
    let trPre1 := (observe e.cpu preCaller1).map fun x => (x.1.rip, x.2)
    let trPre2 := (observe fc1 preCaller2).map fun x => (x.1.rip, x.2)
    let trMid := (observe s19 midErr).map fun x => (x.1.rip, x.2)
    let trEpil := (observe s21 epilInstrs).map fun x => (x.1.rip, x.2)
    let trace := trPre1 ++ trC1 ++ trPre2 ++ trMid ++ trEpil
    have hrun_full : Run e.fetch e.cpu trace fFinal := by
      simpa [trace, List.append_assoc] using
        run_append hpre1_run (run_append hrunC1_lifted (run_append hpre2_run (run_append hmid_run hepil_run)))
    have hcl_epil : closes 0 trEpil = true := by
      simp [trEpil, epilInstrs, observe, closes, isReturn, isCall, i136, i140, i142, i144, i146, i148, i149, i150]
    have hcl_mid : closes 0 (trMid ++ trEpil) = true := by
      simp only [trMid, hmid_obs, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl]
      exact hcl_epil
    have hcl_pre2 : closes 0 (trPre2 ++ trMid ++ trEpil) = true := by
      simp only [trPre2, hpre2_obs, List.map, List.cons_append, List.nil_append]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret (by cases a.preset <;> rfl) (by cases a.preset <;> rfl),
        closes_prefix_noncall_nonret (by cases a.preset <;> rfl) (by cases a.preset <;> rfl),
        closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl]
      simpa [List.append_assoc] using hcl_mid
    have hcl_c1 : closes 0 ((s11.rip, i28 disp1) :: (trC1 ++ (trPre2 ++ trMid ++ trEpil))) = true :=
      closes_call_append rfl rfl hclC1 (by simpa [List.append_assoc] using hcl_pre2)
    have hcl_full : closes 0 trace = true := by
      simp only [trace, trPre1, hpre1_obs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.append_assoc] at hcl_c1 ⊢
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl]
      simpa [List.append_assoc] using hcl_c1
    have hobs_full : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu preCaller1 ++ observe s12 (trC1.map Prod.snd) ++ observe fc1 preCaller2 ++
        observe s19 midErr ++ observe s21 epilInstrs := by
      have hfold1 : preCaller1.foldl (fun st ins => X86.step ins st) e.cpu = s12 := by
        simp [preCaller1, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
          ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw]
      have hfold_c1 : (trC1.map Prod.snd).foldl (fun st ins => X86.step ins st) s12 = fc1 :=
        run_foldl_eq hrunC1
      have hfold2 : preCaller2.foldl (fun st ins => X86.step ins st) fc1 = s19 := by
        dsimp only [preCaller2, List.foldl]
        rw [← hs13_raw, ← hs14_raw, ← hs15_raw, ← hs16_raw, ← hs17_raw, ← hs18_raw, ← hs19_raw]
      have hfold_mid : midErr.foldl (fun st ins => X86.step ins st) s19 = s21 := by
        dsimp only [midErr, List.foldl]; rw [← hs20_raw, ← hs21_raw]
      have hmap : trace.map Prod.snd = preCaller1 ++ trC1.map Prod.snd ++ preCaller2 ++ midErr ++ epilInstrs := by
        simp only [trace, trPre1, trPre2, trMid, trEpil, List.map_append, List.map_map, Function.comp_def]
        have hm1 : (observe e.cpu preCaller1).map (fun x => x.2) = preCaller1 := by rw [hpre1_obs]; rfl
        have hm2 : (observe fc1 preCaller2).map (fun x => x.2) = preCaller2 := by rw [hpre2_obs]; rfl
        have hmm : (observe s19 midErr).map (fun x => x.2) = midErr := by rw [hmid_obs]; rfl
        have hme : (observe s21 epilInstrs).map (fun x => x.2) = epilInstrs := by
          simp [epilInstrs, observe]
        rw [hm1, hm2, hmm, hme, List.append_assoc]
      rw [hmap]
      rw [observe_append, observe_append, observe_append, observe_append]
      have hfA : preCaller1.foldl (fun x ins => X86.step ins x) e.cpu = s12 := hfold1
      have hfB : (preCaller1 ++ trC1.map Prod.snd).foldl (fun x ins => X86.step ins x) e.cpu = fc1 := by
        rw [List.foldl_append, hfA]; exact hfold_c1
      have hfC : (preCaller1 ++ trC1.map Prod.snd ++ preCaller2).foldl (fun x ins => X86.step ins x) e.cpu = s19 := by
        rw [List.foldl_append, hfB]; exact hfold2
      have hfD : (preCaller1 ++ trC1.map Prod.snd ++ preCaller2 ++ midErr).foldl (fun x ins => X86.step ins x) e.cpu = s21 := by
        rw [List.foldl_append, hfC]; exact hfold_mid
      rw [hfA, hfB, hfC, hfD]
    have hlen_eq : trace.length = 36 := by
      simp only [trace, trPre1, trPre2, trMid, trEpil, List.length_append, List.length_map,
        hpre1_obs, hpre2_obs, hmid_obs, hlenC1]
      simp [epilInstrs, observe]
    refine ⟨fFinal, trace, hrun_full, hcl_full, ?_, hf_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [trace, trPre1, trPre2, trEpil, trMid, List.map_append, List.map_map, Function.comp_def, hheadpcs, controlPCs]
      rw [ite_eq_left hsmall, List.append_assoc, hmid_obs, hpop]
      simp only [List.map_cons, List.map_nil, hs19_rip, hs20_rip]
    · rw [hlen_eq]; unfold stepBound; omega
    · dsimp only [spec]; rw [result_tooSmall hsmall, hf_rax, hs21_rax]
      exact ⟨rfl, fun q hq => by
        rw [hf_mem, hs21_mem, hfc1_noStack q (fun hs => (hBaseAdm.stackApart q hs).2.2 hq), hBaseAdm.memory q]⟩
    · intro p _ hnst; rw [hf_mem, hs21_mem, hfc1_noStack p hnst, hBaseAdm.memory p]
    · refine ⟨?_, hf_rsp, hf_cs, hf_df⟩
      rw [hf_rip]
    · rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hpre1_dataR, hc1_accR, hepil_dataR]
      have hmid_dataR : dataBytes viewer false (observe s19 midErr) = [] := by
        rw [hmid_obs]; unfold dataBytes; simp [accessList, accessOf, dataAccesses, operandAccess, i69, i171]
      have hpre2_dataR : dataBytes viewer false (observe fc1 preCaller2) =
          (([⟨false, addr a.scratch, 8⟩,
             ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
             ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩].flatMap DataAccess.addresses).filter
            fun p => !decide (stack viewer p) && !decide (code viewer p)) := by
        unfold dataBytes; rw [hpre2_acc]; simp
      rw [hmid_dataR, List.append_nil, List.nil_append]
      simp only [hpre2_dataR, ite_eq_left hsmall, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    · rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hpre1_dataW, hc1_accW, hepil_dataW]
      have hpre2_dataW : dataBytes viewer true (observe fc1 preCaller2) = [] := by
        unfold dataBytes; rw [hpre2_acc]; rfl
      have hmid_dataW : dataBytes viewer true (observe s19 midErr) = [] := by
        rw [hmid_obs]; unfold dataBytes; simp [accessList, accessOf, dataAccesses, operandAccess, i69, i171]
      rw [hpre2_dataW, hmid_dataW, ite_eq_left (Or.inl hsmall)]; simp
    · rw [hobs_full, calls_append, calls_append, calls_append, calls_append,
        hpre1_calls, hc1_calls, hpre2_calls]
      have hmid_c : calls e (observe s19 midErr) = [] := by rw [hmid_obs]; simp [calls, callName, i69, i171]
      have hepil_c : calls e (observe s21 epilInstrs) = [] := by
        simp [epilInstrs, observe, calls, callName, i136, i140, i142, i144, i146, i148, i149, i150]
      rw [hmid_c, hepil_c]; simp
    · apply stackUse_le_of_all
      intro z hz
      rw [hobs_full] at hz
      simp only [List.mem_append] at hz
      rcases hz with (((hz | hz) | hz) | hz) | hz
      · exact (hpre1_rsp z hz).1
      · have heq := hrspC1 z hz
        rw [heq, hs12_rsp, val_rsp_sub_diff _ 112 (by decide) hrsp0_ge hrsp0_le]; omega
      · exact (hpre2_rsp z hz).1
      · rw [hmid_obs] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · rw [hs19_regs, hs18_reg .rsp (by decide), hs17_reg .rsp (by decide), hs16_reg .rsp (by decide),
            hs15_reg .rsp (by decide), hs14_reg .rsp (by decide), hs13_reg .rsp (by decide),
            hfc1_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
        · rw [hs20_reg .rsp, hs18_reg .rsp (by decide), hs17_reg .rsp (by decide), hs16_reg .rsp (by decide),
            hs15_reg .rsp (by decide), hs14_reg .rsp (by decide), hs13_reg .rsp (by decide),
            hfc1_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · exact (hepil_obs z hz).1
    · rw [hlen_eq, ite_eq_left hsmall]
  · -- Branch B: sufficient scratch capacity -> OK path
    have hlarge : requiredScratchSize m a ≤ scratchSize m a := Nat.le_of_not_lt hsmall
    have hcc69_f : Cc.eval .b s19.flags = false := by rw [hcc69, decide_eq_false hsmall]
    obtain ⟨s20, hs20_raw⟩ : ∃ s20, s20 = X86.step i69 s19 := ⟨_, rfl⟩
    have hs20 : s20 = { s19 with rip := e.base + 71#64 } := by
      rw [hs20_raw]; dsimp only [i69]
      rw [step_jcc .b 0x64#64 (by simp [Live, hs19_live]) (fun hc => by rw [hcc69_f] at hc; cases hc), hcc69_f]
      have h71 : s19.rip + BitVec.ofNat 64 2 = e.base + 71#64 := by rw [hs19_rip, BitVec.add_assoc]; congr 1
      simp only [Bool.false_eq_true, ↓reduceIte, h71]
    have hs20_live : s20.ms = none := by rw [hs20]; exact hs19_live
    have hs20_mem : s20.mem = fc1.mem := by rw [hs20]; exact hs19_mem
    have hs20_rip : s20.rip = e.base + 71#64 := by rw [hs20]
    have hs20_df : s20.flags.df = false := by rw [hs20]; exact hs19_df
    have hs20_reg : ∀ g, s20.regs.get g = s18.regs.get g := fun g => by rw [hs20, hs19_regs]
    -- s21: mov 0x20(%rsp), %rsi (71 -> 76)
    have hf20 := hCallerFetch s20 71 i71 (hs20_mem ▸ hload_fc1.1) hs20_rip rfl (by decide)
    obtain ⟨s21, hs21_raw⟩ : ∃ s21, s21 = X86.step i71 s20 := ⟨_, rfl⟩
    have hs21_st := step_mov_reg_mem_q s20 .rsi { base := some .rsp, disp := 0x20#64 } 5 hs20_live rfl
    have hs21_rsp_eq : s20.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      rw [hs20_reg .rsp, hs18_reg .rsp (by decide), hs17_reg .rsp (by decide), hs16_reg .rsp (by decide),
        hs15_reg .rsp (by decide), hs14_reg .rsp (by decide), hs13_reg .rsp (by decide)]; exact hfc1_rsp
    have hs21_ea : Ea.addr { base := some .rsp, disp := 0x20#64 } s20 (s20.rip + 5#64) = addr tmpAddr := by
      simp only [Ea.addr, Ea.offset, hs21_rsp_eq, htmp_toNat, Bool.false_eq_true, ↓reduceIte]
      rw [bv_add_zero]
      exact bv_sub_add_eq _ 104#64 0x20#64 72#64 rfl
    have hs21_live : s21.ms = none := by rw [hs21_raw]; exact hs21_st.1
    have hs21_mem : s21.mem = fc1.mem := by rw [hs21_raw, hs21_st.2.1]; exact hs20_mem
    have hs21_rip : s21.rip = e.base + 76#64 := by rw [hs21_raw, hs21_st.2.2.1, hs20_rip, BitVec.add_assoc]; congr 1
    have hs21_df : s21.flags.df = false := by rw [hs21_raw, hs21_st.2.2.2.1]; exact hs20_df
    have hs21_rsi : s21.regs.get .rsi = BitVec.ofNat 64 (currentEpoch m a) := by
      rw [hs21_raw, hs21_st.2.2.2.2.1, hs21_ea, hs20_mem, hfc1_tmp_val]
    have hs21_reg : ∀ g, g ≠ .rsi → s21.regs.get g = s20.regs.get g := by
      intro g hg; rw [hs21_raw]; exact hs21_st.2.2.2.2.2 g hg
    -- s22: xor eax, eax (76 -> 78)
    have hf21 := hCallerFetch s21 76 i76 (hs21_mem ▸ hload_fc1.1) hs21_rip rfl (by decide)
    obtain ⟨s22, hs22_raw⟩ : ∃ s22, s22 = X86.step i76 s21 := ⟨_, rfl⟩
    have hs22_st := step_xor_d_self s21 .rax 2 hs21_live
    have hs22_live : s22.ms = none := by rw [hs22_raw]; exact hs22_st.1
    have hs22_mem : s22.mem = fc1.mem := by rw [hs22_raw, hs22_st.2.1]; exact hs21_mem
    have hs22_rip : s22.rip = e.base + 78#64 := by rw [hs22_raw, hs22_st.2.2.1, hs21_rip, BitVec.add_assoc]; congr 1
    have hs22_df : s22.flags.df = false := by rw [hs22_raw, hs22_st.2.2.2.1]; exact hs21_df
    have hs22_rax : s22.regs.get .rax = 0#64 := by rw [hs22_raw]; exact hs22_st.2.2.2.2.1
    have hs22_reg : ∀ g, g ≠ .rax → s22.regs.get g = s21.regs.get g := by
      intro g hg; rw [hs22_raw]; exact hs22_st.2.2.2.2.2 g hg
    -- s23: test rdx, rdx (78 -> 81)
    have hf22 := hCallerFetch s22 78 i78 (hs22_mem ▸ hload_fc1.1) hs22_rip rfl (by decide)
    obtain ⟨s23, hs23_raw⟩ : ∃ s23, s23 = X86.step i78 s22 := ⟨_, rfl⟩
    have hstop22 : s22.stopped = false := by simp [Cpu.stopped, hs22_live]
    have hs23_eq : s23 =
        { s22 with
          flags := Flags.logic .q (Value.trunc .q (s22.getReg .q .rdx &&& s22.getReg .q .rdx))
            (s22.oracle.bits s22.oracle.cursor) s22.flags,
          oracle := { s22.oracle with cursor := s22.oracle.cursor + 1 },
          rip := s22.rip + 3#64 } := by
      rw [hs23_raw]; dsimp only [i78]
      rw [step_test_reg_reg .q .rdx .rdx (by simp [Live, hs22_live])]
    have hs23_live : s23.ms = none := by rw [hs23_eq]; exact hs22_live
    have hs23_mem : s23.mem = fc1.mem := by rw [hs23_eq]; exact hs22_mem
    have hs23_rip : s23.rip = e.base + 81#64 := by rw [hs23_eq, hs22_rip, BitVec.add_assoc]; rfl
    have hs23_df : s23.flags.df = false := by rw [hs23_eq]; exact hs22_df
    have hs23_regs : s23.regs = s22.regs := by rw [hs23_eq]
    have hs23_rdx : s23.regs.get .rdx = BitVec.ofNat 64 (validatorsCount m a) := by
      rw [hs23_regs, hs22_reg .rdx (by decide), hs21_reg .rdx (by decide), hs20_reg .rdx,
        hs18_reg .rdx (by decide), hs17_reg .rdx (by decide), hs16_reg .rdx (by decide)]; exact hs15_rdx
    have hvc_lt : validatorsCount m a < 2 ^ 64 := Mem.u64At_lt m _
    have hcc81 : Cc.eval .e s23.flags = decide (validatorsCount m a = 0) := by
      rw [hs23_eq]; dsimp only
      rw [getReg_q, cc_e_test_q, hs22_reg .rdx (by decide), hs21_reg .rdx (by decide), hs20_reg .rdx,
        hs18_reg .rdx (by decide), hs17_reg .rdx (by decide), hs16_reg .rdx (by decide), hs15_rdx]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h0
        have h1 : (BitVec.ofNat 64 (validatorsCount m a)).toNat = 0 := by rw [h0]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvc_lt] at h1; exact h1
      · intro h0; rw [h0]
    have hf23 := hCallerFetch s23 81 i81 (hs23_mem ▸ hload_fc1.1) hs23_rip rfl (by decide)
    have hfinish : ∀ (st : Cpu) (trMidLoop : List (Val × Instr)) (obsMidLoop : List (Cpu × Instr)),
        Run e.fetch s19 trMidLoop st →
        obsMidLoop.map (fun x => (x.1.rip, x.2)) = trMidLoop →
        observe s19 (trMidLoop.map Prod.snd) = obsMidLoop →
        dataBytes viewer false obsMidLoop =
          ((loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a))).flatMap DataAccess.addresses).filter
            (fun p => !decide (stack viewer p) && !decide (code viewer p)) →
        dataBytes viewer true obsMidLoop = [] →
        (∀ z ∈ obsMidLoop,
          ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
          isCall z.2 = false ∧ isReturn z.2 = false) →
        calls e obsMidLoop = [] →
        trMidLoop.length = 5 + (loopInstrs m a 0 0 (validatorsCount m a)).length →
        trMidLoop.map Prod.fst = midPCs e.base m a →
        ∀ (tailOk : List Instr) (u5 fFinal : Cpu),
          Run e.fetch st ((observe st tailOk).map fun x => (x.1.rip, x.2)) u5 →
          Run e.fetch u5 ((observe u5 epilInstrs).map fun x => (x.1.rip, x.2)) fFinal →
          (observe st tailOk).map (fun x => x.1.rip) ++
            (observe u5 epilInstrs).map (fun x => x.1.rip) = tailPCs e.base m a →
          (∀ tr : List (Val × Instr), closes 0 tr = true →
            closes 0 (((observe st tailOk).map fun x => (x.1.rip, x.2)) ++ tr) = true) →
          tailOk.length = (if overflows m a then 1 else 5) →
          dataBytes viewer false (observe st tailOk) = [] →
          dataBytes viewer true (observe st tailOk) =
            (if overflows m a then [] else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
              fun p => !decide (stack viewer p) && !decide (code viewer p)) →
          calls e (observe st tailOk) = [] →
          (∀ z ∈ observe st tailOk, ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120) →
          (∀ z ∈ observe u5 epilInstrs, ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
            (z.2 ≠ i150 → isCall z.2 = false ∧ isReturn z.2 = false)) →
          dataBytes viewer false (observe u5 epilInstrs) = [] →
          dataBytes viewer true (observe u5 epilInstrs) = [] →
          fFinal.ms = none →
          fFinal.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) →
          fFinal.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 →
          (∀ g ∈ sysvCalleeSaved, fFinal.regs.get g = e.cpu.regs.get g) →
          fFinal.flags.df = false →
          spec.result m a (fFinal.regs.get .rax).toNat fFinal.mem.read →
          (∀ p, ¬spec.writable m a p → ¬stack e p → fFinal.mem.read p = m p) →
        ∃ f trace,
          Run e.fetch e.cpu trace f ∧
          closes 0 trace = true ∧
          trace.map Prod.fst = controlPCs e.base c1Base c3Base m a ∧
          f.ms = none ∧
          trace.length ≤ stepBound m a ∧
          spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
          (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
          Returned e f ∧
          dataBytes viewer false (observe e.cpu (trace.map Prod.snd)) =
            ((((⟨false, addr (a.state + 48), 8⟩ ::
                ⟨false, addr a.scratch, 8⟩ ::
                ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
                ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
                (if scratchSize m a < requiredScratchSize m a then []
                 else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses)).filter
              fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
          dataBytes viewer true (observe e.cpu (trace.map Prod.snd)) =
            (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
             else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
               fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
          calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_get_current_epoch"] ∧
          stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 120 ∧
          trace.length =
            if scratchSize m a < requiredScratchSize m a then 36
            else 31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
      intro st trMidLoop obsMidLoop hrun_ml hmap_ml hobs_ml hdataR_ml hdataW_ml hobs_props hcalls_ml hlen_eq_ml hmidpcs
        tailOk u5 fFinal htok_run hepil_run htailpcs htail_closes htail_len htail_read htail_write htail_calls htail_stack
        hepil_obs hepil_dataR hepil_dataW hf_live hf_rip hf_rsp hf_cs hf_df hresult hframe
      let trPre1 := (observe e.cpu preCaller1).map fun x => (x.1.rip, x.2)
      let trPre2 := (observe fc1 preCaller2).map fun x => (x.1.rip, x.2)
      let trTok := (observe st tailOk).map fun x => (x.1.rip, x.2)
      let trEpil := (observe u5 epilInstrs).map fun x => (x.1.rip, x.2)
      let trace := trPre1 ++ trC1 ++ trPre2 ++ trMidLoop ++ trTok ++ trEpil
      have hrun_full : Run e.fetch e.cpu trace fFinal := by
        simpa [trace, List.append_assoc] using
          run_append hpre1_run (run_append hrunC1_lifted (run_append hpre2_run
            (run_append hrun_ml (run_append htok_run hepil_run))))
      have hcl_epil : closes 0 trEpil = true := by
        simp [trEpil, epilInstrs, observe, closes, isReturn, isCall, i136, i140, i142, i144, i146, i148, i149, i150]
      have hcl_tok : closes 0 (trTok ++ trEpil) = true := by
        exact htail_closes _ hcl_epil
      have hcl_ml : closes 0 (trMidLoop ++ trTok ++ trEpil) = true := by
        have hrec : ∀ l : List (Val × Instr),
            (∀ p ∈ l, isCall p.2 = false ∧ isReturn p.2 = false) →
            closes 0 (l ++ (trTok ++ trEpil)) = closes 0 (trTok ++ trEpil) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons hd tl ih =>
            have hhd := hl hd (by simp)
            rw [List.cons_append, closes_prefix_noncall_nonret hhd.1 hhd.2]
            exact ih (fun p hp => hl p (by simp [hp]))
        rw [List.append_assoc, hrec trMidLoop (fun p hp => by
          rw [← hmap_ml, List.mem_map] at hp
          rcases hp with ⟨z, hz, rfl⟩
          exact ⟨(hobs_props z hz).2.1, (hobs_props z hz).2.2⟩)]
        exact hcl_tok
      have hcl_pre2 : closes 0 (trPre2 ++ trMidLoop ++ trTok ++ trEpil) = true := by
        simp only [trPre2, hpre2_obs, List.map, List.cons_append, List.nil_append]
        rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret (by cases a.preset <;> rfl) (by cases a.preset <;> rfl),
          closes_prefix_noncall_nonret (by cases a.preset <;> rfl) (by cases a.preset <;> rfl),
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        simpa [List.append_assoc] using hcl_ml
      have hcl_c1 : closes 0 ((s11.rip, i28 disp1) :: (trC1 ++ (trPre2 ++ trMidLoop ++ trTok ++ trEpil))) = true :=
        closes_call_append rfl rfl hclC1 (by simpa [List.append_assoc] using hcl_pre2)
      have hcl_full : closes 0 trace = true := by
        simp only [trace, trPre1, hpre1_obs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.append_assoc] at hcl_c1 ⊢
        rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        simpa [List.append_assoc] using hcl_c1
      have hobs_full : observe e.cpu (trace.map Prod.snd) =
          observe e.cpu preCaller1 ++ observe s12 (trC1.map Prod.snd) ++ observe fc1 preCaller2 ++
          obsMidLoop ++ observe st tailOk ++ observe u5 epilInstrs := by
        have hfold1 : preCaller1.foldl (fun st ins => X86.step ins st) e.cpu = s12 := by
          simp [preCaller1, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
            ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw]
        have hfold_c1 : (trC1.map Prod.snd).foldl (fun st ins => X86.step ins st) s12 = fc1 :=
          run_foldl_eq hrunC1
        have hfold2 : preCaller2.foldl (fun st ins => X86.step ins st) fc1 = s19 := by
          dsimp only [preCaller2, List.foldl]
          rw [← hs13_raw, ← hs14_raw, ← hs15_raw, ← hs16_raw, ← hs17_raw, ← hs18_raw, ← hs19_raw]
        have hfold_ml : (trMidLoop.map Prod.snd).foldl (fun st ins => X86.step ins st) s19 = st :=
          run_foldl_eq hrun_ml
        have hfold_tok : tailOk.foldl (fun x ins => X86.step ins x) st = u5 := by
          simpa only [List.map_map, Function.comp_def, observe_map_snd] using run_foldl_eq htok_run
        have hmap : trace.map Prod.snd =
            preCaller1 ++ trC1.map Prod.snd ++ preCaller2 ++ trMidLoop.map Prod.snd ++ tailOk ++ epilInstrs := by
          simp only [trace, trPre1, trPre2, trTok, trEpil, List.map_append, List.map_map, Function.comp_def]
          have hm1 : (observe e.cpu preCaller1).map (fun x => x.2) = preCaller1 := by rw [hpre1_obs]; rfl
          have hm2 : (observe fc1 preCaller2).map (fun x => x.2) = preCaller2 := by rw [hpre2_obs]; rfl
          have hmt : (observe st tailOk).map (fun x => x.2) = tailOk := by exact observe_map_snd st tailOk
          have hme : (observe u5 epilInstrs).map (fun x => x.2) = epilInstrs := by simp [epilInstrs, observe]
          rw [hm1, hm2, hmt, hme, List.append_assoc]
        rw [hmap]
        rw [observe_append, observe_append, observe_append, observe_append, observe_append]
        have hfA : preCaller1.foldl (fun x ins => X86.step ins x) e.cpu = s12 := hfold1
        have hfB : (preCaller1 ++ trC1.map Prod.snd).foldl (fun x ins => X86.step ins x) e.cpu = fc1 := by
          rw [List.foldl_append, hfA]; exact hfold_c1
        have hfC : (preCaller1 ++ trC1.map Prod.snd ++ preCaller2).foldl (fun x ins => X86.step ins x) e.cpu = s19 := by
          rw [List.foldl_append, hfB]; exact hfold2
        have hfD : (preCaller1 ++ trC1.map Prod.snd ++ preCaller2 ++ trMidLoop.map Prod.snd).foldl
            (fun x ins => X86.step ins x) e.cpu = st := by
          rw [List.foldl_append, hfC]; exact hfold_ml
        have hfE : (preCaller1 ++ trC1.map Prod.snd ++ preCaller2 ++ trMidLoop.map Prod.snd ++ tailOk).foldl
            (fun x ins => X86.step ins x) e.cpu = u5 := by
          rw [List.foldl_append, hfD]; exact hfold_tok
        rw [hfA, hfB, hfC, hfD, hfE, hobs_ml]
      have hlen_eq : trace.length =
          31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
        simp only [trace, trPre1, trPre2, trTok, trEpil, List.length_append, List.length_map,
          hpre1_obs, hpre2_obs, List.length_cons, List.length_nil, observe_length, hlenC1]
        rw [htail_len]
        have hh : epilInstrs.length = 8 := rfl
        rw [hh]
        by_cases h : overflows m a <;> simp only [h, ↓reduceIte] <;> omega
      refine ⟨fFinal, trace, hrun_full, hcl_full, ?_, hf_live, ?_, hresult, hframe, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [trace, trPre1, trPre2, trEpil, trTok, List.map_append, List.map_map, Function.comp_def, hheadpcs, controlPCs]
        rw [ite_eq_right hsmall, hmidpcs, List.append_assoc _ _ ((observe u5 epilInstrs).map _), htailpcs, List.append_assoc]
      · rw [hlen_eq]
        have hll := loopInstrs_length_le m a 0 0 (validatorsCount m a)
        unfold stepBound
        by_cases h : overflows m a <;> simp only [h, ↓reduceIte] <;> omega
      · refine ⟨?_, hf_rsp, hf_cs, hf_df⟩
        rw [hf_rip]
      · rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hpre1_dataR, hc1_accR, hepil_dataR]
        have hpre2_dataR : dataBytes viewer false (observe fc1 preCaller2) =
            (([⟨false, addr a.scratch, 8⟩,
               ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩,
               ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩].flatMap DataAccess.addresses).filter
              fun p => !decide (stack viewer p) && !decide (code viewer p)) := by
          unfold dataBytes; rw [hpre2_acc]; simp
        rw [hpre2_dataR, hdataR_ml, htail_read, ite_eq_right hsmall]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append, List.nil_append, List.append_assoc]
      · rw [hobs_full, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
          hpre1_dataW, hc1_accW, hepil_dataW]
        have hpre2_dataW : dataBytes viewer true (observe fc1 preCaller2) = [] := by
          unfold dataBytes; rw [hpre2_acc]; rfl
        rw [hpre2_dataW, hdataW_ml, htail_write]
        by_cases h : overflows m a <;> simp [hsmall, h]
      · rw [hobs_full, calls_append, calls_append, calls_append, calls_append, calls_append,
          hpre1_calls, hc1_calls, hpre2_calls, hcalls_ml]
        have hepil_c : calls e (observe u5 epilInstrs) = [] := by
          simp [epilInstrs, observe, calls, callName, i136, i140, i142, i144, i146, i148, i149, i150]
        rw [htail_calls, hepil_c]; simp
      · apply stackUse_le_of_all
        intro z hz; rw [hobs_full] at hz
        simp only [List.mem_append] at hz
        rcases hz with ((((hz | hz) | hz) | hz) | hz) | hz
        · exact (hpre1_rsp z hz).1
        · rw [hrspC1 z hz, hs12_rsp, val_rsp_sub_diff _ 112 (by decide) hrsp0_ge hrsp0_le]; omega
        · exact (hpre2_rsp z hz).1
        · exact (hobs_props z hz).1
        · exact htail_stack z hz
        · exact (hepil_obs z hz).1
      · rw [hlen_eq, ite_eq_right hsmall]
    have htail_ok : ¬ overflows m a → ∀ (st : Cpu) (trMidLoop : List (Val × Instr)) (obsMidLoop : List (Cpu × Instr)),
        Run e.fetch s19 trMidLoop st →
        obsMidLoop.map (fun x => (x.1.rip, x.2)) = trMidLoop →
        observe s19 (trMidLoop.map Prod.snd) = obsMidLoop →
        dataBytes viewer false obsMidLoop =
          ((loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a))).flatMap DataAccess.addresses).filter
            (fun p => !decide (stack viewer p) && !decide (code viewer p)) →
        dataBytes viewer true obsMidLoop = [] →
        (∀ z ∈ obsMidLoop,
          ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
          isCall z.2 = false ∧ isReturn z.2 = false) →
        calls e obsMidLoop = [] →
        trMidLoop.length = 5 + (loopInstrs m a 0 0 (validatorsCount m a)).length →
        trMidLoop.map Prod.fst = midPCs e.base m a →
        st.ms = none →
        st.rip = e.base + 116#64 →
        st.mem = fc1.mem →
        st.flags.df = false →
        st.regs.get .rax = BitVec.ofNat 64 (sumActiveBalances m a) →
        st.regs.get .r12 = addr a.out →
        st.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 →
        (∀ g ∈ ([.r13, .r14, .r15] : List GPR), st.regs.get g = e.cpu.regs.get g) →
        ∃ f trace,
          Run e.fetch e.cpu trace f ∧
          closes 0 trace = true ∧
          trace.map Prod.fst = controlPCs e.base c1Base c3Base m a ∧
          f.ms = none ∧
          trace.length ≤ stepBound m a ∧
          spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
          (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
          Returned e f ∧
          dataBytes viewer false (observe e.cpu (trace.map Prod.snd)) =
            ((((⟨false, addr (a.state + 48), 8⟩ ::
                ⟨false, addr a.scratch, 8⟩ ::
                ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
                ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
                (if scratchSize m a < requiredScratchSize m a then []
                 else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses)).filter
              fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
          dataBytes viewer true (observe e.cpu (trace.map Prod.snd)) =
            (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
             else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
               fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
          calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_get_current_epoch"] ∧
          stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 120 ∧
          trace.length =
            if scratchSize m a < requiredScratchSize m a then 36
            else 31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
      intro hNoOv st trMidLoop obsMidLoop hrun_ml hmap_ml hobs_ml hdataR_ml hdataW_ml hobs_props hcalls_ml hlen_eq_ml hmidpcs
        hst_live hst_rip hst_mem hst_df hst_rax hst_r12 hst_rsp hst_cs
      have hld_st : bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem := by rw [hst_mem]; exact hload_fc1.1
      -- i116: mov $0x3b9aca00, %r8 (116 -> 123)
      have hf24 := hCallerFetch st 116 i116 hld_st hst_rip rfl (by decide)
      obtain ⟨u1, hu1_raw⟩ : ∃ u1, u1 = X86.step i116 st := ⟨_, rfl⟩
      have hu1_st := step_mov_reg_imm_q st .r8 (BitVec.ofNat 64 effectiveBalanceIncrement) 7 hst_live
      have hu1_live : u1.ms = none := by rw [hu1_raw]; exact hu1_st.1
      have hu1_mem : u1.mem = fc1.mem := by rw [hu1_raw, hu1_st.2.1]; exact hst_mem
      have hu1_rip : u1.rip = e.base + 123#64 := by rw [hu1_raw, hu1_st.2.2.1, hst_rip, BitVec.add_assoc]; congr 1
      have hu1_df : u1.flags.df = false := by rw [hu1_raw, hu1_st.2.2.2.1]; exact hst_df
      have hu1_r8 : u1.regs.get .r8 = BitVec.ofNat 64 effectiveBalanceIncrement := by rw [hu1_raw]; exact hu1_st.2.2.2.2.1
      have hu1_reg : ∀ g, g ≠ .r8 → u1.regs.get g = st.regs.get g := by intro g hg; rw [hu1_raw]; exact hu1_st.2.2.2.2.2 g hg
      have hld_u1 : bytesLoaded (linkedBytes disp1 a.preset) e.base u1.mem := by rw [hu1_mem]; exact hload_fc1.1
      -- i123: cmp %r8, %rax (123 -> 126)
      have hf25 := hCallerFetch u1 123 i123 hld_u1 hu1_rip rfl (by decide)
      obtain ⟨u2, hu2_raw⟩ : ∃ u2, u2 = X86.step i123 u1 := ⟨_, rfl⟩
      have hstopu1 : u1.stopped = false := by simp [Cpu.stopped, hu1_live]
      have hu2_eq : u2 = (u1.setFlags (Flags.sub .q (u1.getReg .q .rax) (u1.getReg .q .r8) u1.flags)).setRip (u1.rip + 3#64) := by
        rw [hu2_raw]; simp [X86.step, hstopu1, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
      have hu2_live : u2.ms = none := by rw [hu2_eq]; exact hu1_live
      have hu2_mem : u2.mem = fc1.mem := by rw [hu2_eq]; exact hu1_mem
      have hu2_rip : u2.rip = e.base + 126#64 := by rw [hu2_eq, hu1_rip, BitVec.add_assoc]; rfl
      have hu2_df : u2.flags.df = false := by rw [hu2_eq]; exact hu1_df
      have hu2_regs : u2.regs = u1.regs := by rw [hu2_eq]; rfl
      have hebi_lt : effectiveBalanceIncrement < 2 ^ 64 := by unfold effectiveBalanceIncrement; decide
      have hsum_lt : sumActiveBalances m a < 2 ^ 64 := Nat.lt_of_not_ge hNoOv
      have hcc126 : Cc.eval .be u2.flags = decide (sumActiveBalances m a ≤ effectiveBalanceIncrement) := by
        rw [hu2_eq]; dsimp only [Cpu.setRip, Cpu.setFlags]
        rw [getReg_q, getReg_q, cc_be_sub_q, hu1_r8, hu1_reg .rax (by decide), hst_rax]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hebi_lt]
      have hld_u2 : bytesLoaded (linkedBytes disp1 a.preset) e.base u2.mem := by rw [hu2_mem]; exact hload_fc1.1
      -- i126: cmovbeq %r8, %rax (126 -> 130)
      have hf26 := hCallerFetch u2 126 i126 hld_u2 hu2_rip rfl (by decide)
      obtain ⟨u3, hu3_raw⟩ : ∃ u3, u3 = X86.step i126 u2 := ⟨_, rfl⟩
      have hu3_st := step_cmov_q u2 .be .rax .r8 4 hu2_live
      have hu3_live : u3.ms = none := by rw [hu3_raw]; exact hu3_st.1
      have hu3_mem : u3.mem = fc1.mem := by rw [hu3_raw, hu3_st.2.1]; exact hu2_mem
      have hu3_rip : u3.rip = e.base + 130#64 := by rw [hu3_raw, hu3_st.2.2.1, hu2_rip, BitVec.add_assoc]; congr 1
      have hu3_df : u3.flags.df = false := by rw [hu3_raw, hu3_st.2.2.2.1]; exact hu2_df
      have hu3_rax : u3.regs.get .rax = BitVec.ofNat 64 (expectedTotalActiveBalance m a) := by
        rw [hu3_raw, hu3_st.2.2.2.2.1, hcc126, hu2_regs, hu1_r8, hu1_reg .rax (by decide), hst_rax]
        unfold expectedTotalActiveBalance
        by_cases hle : sumActiveBalances m a ≤ effectiveBalanceIncrement
        · simp [hle, Nat.max_eq_left hle]
        · simp [hle, Nat.max_eq_right (Nat.le_of_not_le hle)]
      have hu3_reg : ∀ g, g ≠ .rax → u3.regs.get g = u1.regs.get g := by
        intro g hg; rw [hu3_raw, hu3_st.2.2.2.2.2 g hg, hu2_regs]
      have hld_u3 : bytesLoaded (linkedBytes disp1 a.preset) e.base u3.mem := by rw [hu3_mem]; exact hload_fc1.1
      -- i130: mov %rax, (%r12) (130 -> 134)
      have hf27 := hCallerFetch u3 130 i130 hld_u3 hu3_rip rfl (by decide)
      obtain ⟨u4, hu4_raw⟩ : ∃ u4, u4 = X86.step i130 u3 := ⟨_, rfl⟩
      have hu4_st := step_mov_mem_reg_q u3 { base := some .r12 } .rax 4 hu3_live rfl
      have hu4_ea : Ea.addr { base := some .r12 } u3 (u3.rip + 4#64) = addr a.out := by
        simp [Ea.addr, Ea.offset, hu3_reg .r12 (by decide), hu1_reg .r12 (by decide), hst_r12]
      have hu4_live : u4.ms = none := by rw [hu4_raw]; exact hu4_st.1
      have hu4_mem : u4.mem = fc1.mem.writeN (addr a.out) (BitVec.ofNat 64 (expectedTotalActiveBalance m a)) 8 := by
        rw [hu4_raw, hu4_st.2.1, hu3_mem, hu4_ea, hu3_rax]
      have hu4_rip : u4.rip = e.base + 134#64 := by rw [hu4_raw, hu4_st.2.2.1, hu3_rip, BitVec.add_assoc]; congr 1
      have hu4_df : u4.flags.df = false := by rw [hu4_raw, hu4_st.2.2.2.1]; exact hu3_df
      have hu4_regs : u4.regs = u3.regs := by rw [hu4_raw]; exact hu4_st.2.2.2.2
      have hfit_out : Fits a.out 8 := hentry.2.2.2.2.2.2.2.1
      have hload_u4 : bytesLoaded (linkedBytes disp1 a.preset) e.base u4.mem := by
        rw [hu4_mem]
        refine ⟨hload_fc1.1.1, fun k => ?_⟩
        have hdisj : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := fun hw => by
          apply hBaseAdm.dataApart _ hw
          change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64), hts191]
          simpa [hsz] using k.isLt
        rw [writeN_read_outside_within _ _ 8 a.out hfit_out _ hdisj]
        exact hload_fc1.1.2 k
      -- i134: xor eax, eax (134 -> 136)
      have hf28 := hCallerFetch u4 134 i134 hload_u4 hu4_rip rfl (by decide)
      obtain ⟨u5, hu5_raw⟩ : ∃ u5, u5 = X86.step i134 u4 := ⟨_, rfl⟩
      have hu5_st := step_xor_d_self u4 .rax 2 hu4_live
      have hu5_live : u5.ms = none := by rw [hu5_raw]; exact hu5_st.1
      have hu5_mem : u5.mem = u4.mem := by rw [hu5_raw, hu5_st.2.1]
      have hu5_rip : u5.rip = e.base + 136#64 := by rw [hu5_raw, hu5_st.2.2.1, hu4_rip, BitVec.add_assoc]; congr 1
      have hu5_df : u5.flags.df = false := by rw [hu5_raw, hu5_st.2.2.2.1]; exact hu4_df
      have hu5_rax : u5.regs.get .rax = 0#64 := by rw [hu5_raw]; exact hu5_st.2.2.2.2.1
      have hu5_reg : ∀ g, g ≠ .rax → u5.regs.get g = u4.regs.get g := by
        intro g hg; rw [hu5_raw]; exact hu5_st.2.2.2.2.2 g hg
      have hu5_rsp : u5.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
        rw [hu5_reg .rsp (by decide), hu4_regs, hu3_reg .rsp (by decide), hu1_reg .rsp (by decide)]; exact hst_rsp
      have hu5_saved :
          u5.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
          u5.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
          u5.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
          u5.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
          u5.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
          u5.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx := by
        have hdisj_out_stk : ∀ d, (d = 48 ∨ d = 40 ∨ d = 32 ∨ d = 24 ∨ d = 16 ∨ d = 8) →
            ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
          intro d hd j hj hw
          have hd_le : 8 ≤ d ∧ d ≤ 112 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          exact (hBaseAdm.stackApart _ (hstack_sub_in d hd_le j hj)).2.2 hw
        rw [hu5_mem, hu4_mem]
        exact ⟨by rw [writeN_readSize_outside_within _ _ a.out hfit_out _ (hdisj_out_stk 48 (by omega))]; exact hfc1_saved_mem.1,
          by rw [writeN_readSize_outside_within _ _ a.out hfit_out _ (hdisj_out_stk 40 (by omega))]; exact hfc1_saved_mem.2.1,
          by rw [writeN_readSize_outside_within _ _ a.out hfit_out _ (hdisj_out_stk 32 (by omega))]; exact hfc1_saved_mem.2.2.1,
          by rw [writeN_readSize_outside_within _ _ a.out hfit_out _ (hdisj_out_stk 24 (by omega))]; exact hfc1_saved_mem.2.2.2.1,
          by rw [writeN_readSize_outside_within _ _ a.out hfit_out _ (hdisj_out_stk 16 (by omega))]; exact hfc1_saved_mem.2.2.2.2.1,
          by rw [writeN_readSize_outside_within _ _ a.out hfit_out _ (hdisj_out_stk 8 (by omega))]; exact hfc1_saved_mem.2.2.2.2.2⟩
      have hu5_ret_mem : u5.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rw [hu5_mem, hu4_mem]
        have hdisj_ret : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := fun j hj hw => by
          have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
            have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j = e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 (112 + j) := by
              exact bv_rsp_112_add _ j
            unfold stack stackLow; rw [hb120]
            have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 120 = e.cpu.regs.get .rsp - 112#64 := bv_rsp_low _
            rw [hlow, heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 112 + j < 2 ^ 64)]
            omega
          exact (hBaseAdm.stackApart _ hstk).2.2 hw
        rw [writeN_readSize_outside_within _ _ a.out hfit_out _ hdisj_ret]; exact hfc1_ret_mem
      obtain ⟨fFinal, hepil_run, hpop, hf_live, hf_mem, hf_rip, hf_df, hf_rax, hf_rsp, hf_cs,
        hepil_obs, hepil_dataR, hepil_dataW⟩ :=
        eval_pop_epilogue e viewer incl disp1 a.preset hCallerFetch hb120 hBaseAdm.stackFits hBaseAdm.returnCanonical
          136 (Or.inl rfl) u5 hu5_live
          (hs_rip := hu5_rip) (hs_load := hu5_mem ▸ hload_u4) (hs_df := hu5_df) (hs_rsp := hu5_rsp)
          (by rw [hu5_reg .r13 (by decide), hu4_regs, hu3_reg .r13 (by decide), hu1_reg .r13 (by decide)]; exact hst_cs .r13 (by simp))
          (by rw [hu5_reg .r14 (by decide), hu4_regs, hu3_reg .r14 (by decide), hu1_reg .r14 (by decide)]; exact hst_cs .r14 (by simp))
          (by rw [hu5_reg .r15 (by decide), hu4_regs, hu3_reg .r15 (by decide), hu1_reg .r15 (by decide)]; exact hst_cs .r15 (by simp))
          hu5_saved hu5_ret_mem
      let tailOk : List Instr := [i116, i123, i126, i130, i134]
      have htok_obs : observe st tailOk = [(st, i116), (u1, i123), (u2, i126), (u3, i130), (u4, i134)] := by
        simp only [tailOk, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw]
      have htok_run : Run e.fetch st ((observe st tailOk).map fun x => (x.1.rip, x.2)) u5 := by
        rw [htok_obs]
        exact .step hst_live hf24 (hu1_raw ▸ .step hu1_live hf25 (hu2_raw ▸ .step hu2_live hf26
          (hu3_raw ▸ .step hu3_live hf27 (hu4_raw ▸ .step hu4_live hf28 (hu5_raw ▸ .nil _)))))
      refine hfinish st trMidLoop obsMidLoop hrun_ml hmap_ml hobs_ml hdataR_ml hdataW_ml hobs_props hcalls_ml hlen_eq_ml hmidpcs
        tailOk u5 fFinal htok_run hepil_run ?_ ?_ (by simp [tailOk, hNoOv]) ?_ ?_ ?_ ?_
        hepil_obs hepil_dataR hepil_dataW hf_live hf_rip hf_rsp hf_cs hf_df ?_ ?_
      · simp only [htok_obs, List.map_cons, List.map_nil, hst_rip, hu1_rip, hu2_rip, hu3_rip, hu4_rip, hpop, tailPCs, ite_eq_right hNoOv]
      · intro tr ht
        simp only [htok_obs, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl,
          closes_prefix_noncall_nonret rfl rfl]
        exact ht
      · rw [htok_obs]; unfold dataBytes
        simp [accessList, accessOf, dataAccesses, operandAccess, i116, i123, i126, i130, i134]
      · rw [htok_obs]; unfold dataBytes
        simp [hNoOv, accessList, accessOf, dataAccesses, operandAccess, Ea.offset,
          i116, i123, i126, i130, i134, hu3_reg .r12 (by decide), hu1_reg .r12 (by decide),
          hst_r12, DataAccess.addresses]
      · rw [htok_obs]; simp [calls, callName, i116, i123, i126, i130, i134]
      · intro z hz
        rw [htok_obs] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · rw [hst_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
        · rw [hu1_reg .rsp (by decide), hst_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
        · rw [hu2_regs, hu1_reg .rsp (by decide), hst_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
        · rw [hu3_reg .rsp (by decide), hu1_reg .rsp (by decide), hst_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
        · rw [hu4_regs, hu3_reg .rsp (by decide), hu1_reg .rsp (by decide), hst_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · dsimp only [spec]; rw [result_ok hlarge hsum_lt]
        refine ⟨by rw [hf_rax, hu5_rax]; rfl, UInt64.ofNat (expectedTotalActiveBalance m a),
          ethLibTotalActiveBalance_eq_getTotalActiveBalance m a hsum_lt, ?_⟩
        rw [hf_mem, hu5_mem, hu4_mem]
        unfold HoldsU64
        have hexp_lt := expectedTotalActiveBalance_lt m a hsum_lt
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hexp_lt]
        have h1 := readLE_write8 fc1.mem a.out (BitVec.ofNat 64 (expectedTotalActiveBalance m a)) hfit_out
        exact ⟨hexp_lt, by simpa [u64At, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hexp_lt] using h1⟩
      · intro p hnw hnst
        rw [hf_mem, hu5_mem, hu4_mem]
        rw [writeN_read_outside_within _ _ 8 a.out hfit_out p hnw, hfc1_noStack p hnst, hBaseAdm.memory p]
    have htail_overflow : overflows m a → ∀ (st : Cpu) (trMidLoop : List (Val × Instr)) (obsMidLoop : List (Cpu × Instr)),
        Run e.fetch s19 trMidLoop st →
        obsMidLoop.map (fun x => (x.1.rip, x.2)) = trMidLoop →
        observe s19 (trMidLoop.map Prod.snd) = obsMidLoop →
        dataBytes viewer false obsMidLoop =
          ((loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a))).flatMap DataAccess.addresses).filter
            (fun p => !decide (stack viewer p) && !decide (code viewer p)) →
        dataBytes viewer true obsMidLoop = [] →
        (∀ z ∈ obsMidLoop,
          ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
          isCall z.2 = false ∧ isReturn z.2 = false) →
        calls e obsMidLoop = [] →
        trMidLoop.length = 5 + (loopInstrs m a 0 0 (validatorsCount m a)).length →
        trMidLoop.map Prod.fst = midPCs e.base m a →
        st.ms = none →
        st.rip = e.base + 151#64 →
        st.mem = fc1.mem →
        st.flags.df = false →
        st.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 →
        (∀ g ∈ ([.r13, .r14, .r15] : List GPR), st.regs.get g = e.cpu.regs.get g) →
        ∃ f trace,
          Run e.fetch e.cpu trace f ∧
          closes 0 trace = true ∧
          trace.map Prod.fst = controlPCs e.base c1Base c3Base m a ∧
          f.ms = none ∧
          trace.length ≤ stepBound m a ∧
          spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
          (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
          Returned e f ∧
          dataBytes viewer false (observe e.cpu (trace.map Prod.snd)) =
            ((((⟨false, addr (a.state + 48), 8⟩ ::
                ⟨false, addr a.scratch, 8⟩ ::
                ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
                ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
                (if scratchSize m a < requiredScratchSize m a then []
                 else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses)).filter
              fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
          dataBytes viewer true (observe e.cpu (trace.map Prod.snd)) =
            (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
             else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
               fun p => !decide (stack viewer p) && !decide (code viewer p)) ∧
          calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_get_current_epoch"] ∧
          stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 120 ∧
          trace.length =
            if scratchSize m a < requiredScratchSize m a then 36
            else 31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
      intro hOv st trMidLoop obsMidLoop hrun_ml hmap_ml hobs_ml hdataR_ml hdataW_ml hobs_props hcalls_ml hlen_eq_ml hmidpcs
        hst_live hst_rip hst_mem hst_df hst_rsp hst_cs

      have hload_st : bytesLoaded (linkedBytes disp1 a.preset) e.base st.mem := hst_mem.symm ▸ hload_fc1.1
      have hfetch151 := hCallerFetch st 151 i151 hload_st hst_rip rfl (by decide)
      obtain ⟨u5, hu5_raw⟩ : ∃ u5, u5 = X86.step i151 st := ⟨_, rfl⟩
      have hu5_st := step_mov_reg_imm_d st .rax 4#64 5 hst_live
      have hu5_live : u5.ms = none := by rw [hu5_raw]; exact hu5_st.1
      have hu5_mem : u5.mem = fc1.mem := by rw [hu5_raw, hu5_st.2.1]; exact hst_mem
      have hu5_rip : u5.rip = e.base + 156#64 := by rw [hu5_raw, hu5_st.2.2.1, hst_rip, BitVec.add_assoc]; congr 1
      have hu5_df : u5.flags.df = false := by rw [hu5_raw, hu5_st.2.2.2.1]; exact hst_df
      have hu5_rax : u5.regs.get .rax = 4#64 := by rw [hu5_raw, hu5_st.2.2.2.2.1]; decide
      have hu5_reg : ∀ g, g ≠ .rax → u5.regs.get g = st.regs.get g := by
        intro g hg; rw [hu5_raw]; exact hu5_st.2.2.2.2.2 g hg
      have hu5_rsp : u5.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hu5_reg .rsp (by decide), hst_rsp]
      obtain ⟨fFinal, hepil_run, hpop, hf_live, hf_mem, hf_rip, hf_df, hf_rax, hf_rsp, hf_cs,
        hepil_obs, hepil_dataR, hepil_dataW⟩ :=
        eval_pop_epilogue e viewer incl disp1 a.preset hCallerFetch hb120 hBaseAdm.stackFits hBaseAdm.returnCanonical
          156 (Or.inr (Or.inl rfl)) u5 hu5_live hu5_rip (hu5_mem ▸ hload_fc1.1) hu5_df hu5_rsp
          (by rw [hu5_reg .r13 (by decide)]; exact hst_cs .r13 (by simp))
          (by rw [hu5_reg .r14 (by decide)]; exact hst_cs .r14 (by simp))
          (by rw [hu5_reg .r15 (by decide)]; exact hst_cs .r15 (by simp))
          (hu5_mem ▸ hfc1_saved_mem) (hu5_mem ▸ hfc1_ret_mem)
      have htok_run : Run e.fetch st ((observe st [i151]).map fun x => (x.1.rip, x.2)) u5 :=
        .step hst_live hfetch151 (hu5_raw ▸ .nil _)
      refine hfinish st trMidLoop obsMidLoop hrun_ml hmap_ml hobs_ml hdataR_ml hdataW_ml hobs_props hcalls_ml hlen_eq_ml hmidpcs
        [i151] u5 fFinal htok_run hepil_run ?_ ?_ (by simp [hOv]) ?_ ?_ ?_ ?_
        hepil_obs hepil_dataR hepil_dataW hf_live hf_rip hf_rsp hf_cs hf_df ?_ ?_
      · simp only [observe, List.map_cons, List.map_nil, hst_rip, hpop, tailPCs, ite_eq_left hOv]
      · intro tr ht
        change closes 0 ((st.rip, i151) :: tr) = true
        rw [closes_prefix_noncall_nonret (ins := i151) rfl rfl]
        exact ht
      · rfl
      · simp only [hOv, ↓reduceIte]; rfl
      · rfl
      · intro z hz
        change z ∈ [(st, i151)] at hz
        simp only [List.mem_singleton] at hz; subst z
        rw [hst_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · dsimp only [spec]; rw [result_overflow hlarge hOv, hf_rax, hu5_rax]
        exact ⟨rfl, fun q hq => by
          rw [hf_mem, hu5_mem, hfc1_noStack q (fun hs => (hBaseAdm.stackApart q hs).2.2 hq), hBaseAdm.memory q]⟩
      · intro q _ hq; rw [hf_mem, hu5_mem, hfc1_noStack q hq, hBaseAdm.memory q]
    -- Now split on validatorsCount m a = 0 vs > 0
    have h20_rsp : s20.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := hs21_rsp_eq
    have h21_rsp : s21.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      rw [hs21_reg .rsp (by decide)]; exact h20_rsp
    have h22_rsp : s22.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      rw [hs22_reg .rsp (by decide)]; exact h21_rsp
    have h23_rsp : s23.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by
      rw [hs23_regs]; exact h22_rsp
    have hmid_tmp_dataR : dataBytes viewer false [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)] = [] := by
      have hacc_mid : accessList [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)] =
          [⟨false, addr tmpAddr, 8⟩] := by
        simp [accessList, accessOf, dataAccesses, operandAccess, Ea.offset,
          i69, i71, i76, i78, i81, h20_rsp,
          bv_sub_add_eq _ 104#64 0x20#64 72#64 rfl, htmp_toNat]
      unfold dataBytes; rw [hacc_mid]
      simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, ite_true]
      apply filter_stack_addresses_nil e viewer incl
      intro d hd j hj
      simp only [List.mem_singleton] at hd
      subst hd
      exact htmp_in j hj
    have hmid_tmp_dataW : dataBytes viewer true [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)] = [] := by
      unfold dataBytes
      simp [accessList, accessOf, dataAccesses, operandAccess, i69, i71, i76, i78, i81]
    have hmid_tmp_calls : calls e [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)] = [] := by
      simp [calls, callName, i69, i71, i76, i78, i81]
    have hmid_tmp_obs_props : ∀ z ∈ [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)],
        ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
        isCall z.2 = false ∧ isReturn z.2 = false := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, rfl, rfl⟩
      · rw [hs19_regs, hs18_reg .rsp (by decide), hs17_reg .rsp (by decide), hs16_reg .rsp (by decide),
          hs15_reg .rsp (by decide), hs14_reg .rsp (by decide), hs13_reg .rsp (by decide),
          hfc1_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · rw [h20_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · rw [h21_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · rw [h22_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      · rw [h23_rsp, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
    by_cases hvc0 : validatorsCount m a = 0
    · have hcc81_t : Cc.eval .e s23.flags = true := by rw [hcc81, decide_eq_true hvc0]
      have hcan116 : canonical (s23.rip + 2#64 + 0x21#64) = true := by
        rw [hs23_rip, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact bytesLoaded_canonical_at hload0 116 (by rw [hsz]; decide)
      obtain ⟨s24, hs24_raw⟩ : ∃ s24, s24 = X86.step i81 s23 := ⟨_, rfl⟩
      have hs24 : s24 = { s23 with rip := e.base + 116#64 } := by
        rw [hs24_raw]; dsimp only [i81]
        rw [step_jcc .e 0x21#64 (by simp [Live, hs23_live]) (fun _ => hcan116), hcc81_t]
        have h116 : s23.rip + BitVec.ofNat 64 2 + 0x21#64 = e.base + 116#64 := by
          rw [hs23_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp only [ite_true, h116]
      let mid0 : List Instr := [i69, i71, i76, i78, i81]
      have hmid_obs : observe s19 mid0 = [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)] := by
        simp only [mid0, observe, ← hs20_raw, ← hs21_raw, ← hs22_raw, ← hs23_raw]
      have hmid_run : Run e.fetch s19 ((observe s19 mid0).map fun x => (x.1.rip, x.2)) s24 := by
        rw [hmid_obs]
        exact .step hs19_live hf19 (hs20_raw ▸ .step hs20_live hf20 (hs21_raw ▸ .step hs21_live hf21
          (hs22_raw ▸ .step hs22_live hf22 (hs23_raw ▸ .step hs23_live hf23 (hs24_raw ▸ .nil _)))))
      have hsum0 : sumActiveBalances m a = 0 := by unfold sumActiveBalances; rw [hvc0]; rfl
      have h24_reg : ∀ g, s24.regs.get g = s22.regs.get g := fun g => by rw [hs24, hs23_regs]
      have hs22_r12 : s22.regs.get .r12 = addr a.out := by
        rw [hs22_reg .r12 (by decide), hs21_reg .r12 (by decide), hs20_reg .r12,
          hs18_reg .r12 (by decide), hs17_reg .r12 (by decide), hs16_reg .r12 (by decide),
          hs15_reg .r12 (by decide), hs14_reg .r12 (by decide), hs13_reg .r12 (by decide)]; exact hfc1_r12
      have hNoOv : ¬overflows m a := by unfold overflows; rw [hsum0]; decide
      exact htail_ok hNoOv s24 ((observe s19 mid0).map fun x => (x.1.rip, x.2)) (observe s19 mid0)
        hmid_run rfl (by simp [hmid_obs, mid0, observe, ← hs20_raw, ← hs21_raw, ← hs22_raw, ← hs23_raw])
        (by rw [hmid_obs, hmid_tmp_dataR, hvc0]; simp [checkedVisits, loopReads])
        (by rw [hmid_obs]; exact hmid_tmp_dataW)
        (by rw [hmid_obs]; exact hmid_tmp_obs_props)
        (by rw [hmid_obs]; exact hmid_tmp_calls)
        (by rw [hmid_obs, hvc0]; simp [loopInstrs])
        (by simp [hmid_obs, midPCs, hvc0, loopPCs, hs19_rip, hs20_rip, hs21_rip, hs22_rip, hs23_rip])
        (by rw [hs24]; exact hs23_live) (by rw [hs24]) (by rw [hs24]; exact hs23_mem) (by rw [hs24]; exact hs23_df)
        (by rw [h24_reg, hs22_rax, hsum0]) (by rw [h24_reg]; exact hs22_r12)
        (by rw [h24_reg]; exact h22_rsp)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          have hne_rax : g ≠ .rax := by rcases hg with rfl | rfl | rfl <;> decide
          have hne_rsi : g ≠ .rsi := by rcases hg with rfl | rfl | rfl <;> decide
          have hne_r8  : g ≠ .r8  := by rcases hg with rfl | rfl | rfl <;> decide
          have hne_rcx : g ≠ .rcx := by rcases hg with rfl | rfl | rfl <;> decide
          have hne_rdx : g ≠ .rdx := by rcases hg with rfl | rfl | rfl <;> decide
          rw [h24_reg, hs22_reg g hne_rax, hs21_reg g hne_rsi, hs20_reg, hs18_reg g hne_r8,
            hs17_reg g hne_rcx, hs16_reg g hne_rcx, hs15_reg g hne_rdx, hs14_reg g hne_rax,
            hs13_reg g hne_rax]
          rcases hg with rfl | rfl | rfl
          · exact hfc1_r13
          · exact hfc1_r14
          · exact hfc1_r15)
    · -- Branch B2: validatorsCount m a = k + 1
      obtain ⟨k, hvc_succ⟩ := Nat.exists_eq_succ_of_ne_zero hvc0
      have hcc81_f : Cc.eval .e s23.flags = false := by rw [hcc81, decide_eq_false hvc0]
      obtain ⟨s24, hs24_raw⟩ : ∃ s24, s24 = X86.step i81 s23 := ⟨_, rfl⟩
      have hs24 : s24 = { s23 with rip := e.base + 83#64 } := by
        rw [hs24_raw]; dsimp only [i81]
        rw [step_jcc .e 0x21#64 (by simp [Live, hs23_live]) (fun hc => by rw [hcc81_f] at hc; cases hc), hcc81_f]
        have h83 : s23.rip + BitVec.ofNat 64 2 = e.base + 83#64 := by rw [hs23_rip, BitVec.add_assoc]; congr 1
        simp only [Bool.false_eq_true, ↓reduceIte, h83]
      let mid0 : List Instr := [i69, i71, i76, i78, i81]
      have hmid_obs : observe s19 mid0 = [(s19, i69), (s20, i71), (s21, i76), (s22, i78), (s23, i81)] := by
        simp only [mid0, observe, ← hs20_raw, ← hs21_raw, ← hs22_raw, ← hs23_raw]
      have hmid_fold : mid0.foldl (fun st ins => X86.step ins st) s19 = s24 := by
        simp [mid0, ← hs20_raw, ← hs21_raw, ← hs22_raw, ← hs23_raw, ← hs24_raw]
      have hmid_run : Run e.fetch s19 ((observe s19 mid0).map fun x => (x.1.rip, x.2)) s24 := by
        rw [hmid_obs]
        exact .step hs19_live hf19 (hs20_raw ▸ .step hs20_live hf20 (hs21_raw ▸ .step hs21_live hf21
          (hs22_raw ▸ .step hs22_live hf22 (hs23_raw ▸ .step hs23_live hf23 (hs24_raw ▸ .nil _)))))
      have h24_reg : ∀ g, s24.regs.get g = s22.regs.get g := fun g => by rw [hs24, hs23_regs]
      have h24_rcx : s24.regs.get .rcx = addr (validatorAddr m a 0) := by
        rw [h24_reg, hs22_reg .rcx (by decide), hs21_reg .rcx (by decide), hs20_reg,
          hs18_reg .rcx (by decide), hs17_rcx]
        unfold validatorAddr validatorAddrAt validatorsPartOffset; simp
      have h24_rdx : s24.regs.get .rdx = BitVec.ofNat 64 (k + 1) := by
        rw [h24_reg, hs22_reg .rdx (by decide), hs21_reg .rdx (by decide), hs20_reg,
          hs18_reg .rdx (by decide), hs17_reg .rdx (by decide), hs16_reg .rdx (by decide), hs15_rdx, hvc_succ]
      have h24_rsi : s24.regs.get .rsi = BitVec.ofNat 64 (currentEpoch m a) := by
        rw [h24_reg, hs22_reg .rsi (by decide), hs21_rsi]
      have h24_r12 : s24.regs.get .r12 = addr a.out := by
        rw [h24_reg, hs22_reg .r12 (by decide), hs21_reg .r12 (by decide), hs20_reg,
          hs18_reg .r12 (by decide), hs17_reg .r12 (by decide), hs16_reg .r12 (by decide),
          hs15_reg .r12 (by decide), hs14_reg .r12 (by decide), hs13_reg .r12 (by decide)]; exact hfc1_r12
      have h24_cs : ∀ g ∈ ([.r13, .r14, .r15] : List GPR), s24.regs.get g = e.cpu.regs.get g := by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have hne_rax : g ≠ .rax := by rcases hg with rfl | rfl | rfl <;> decide
        have hne_rsi : g ≠ .rsi := by rcases hg with rfl | rfl | rfl <;> decide
        have hne_r8  : g ≠ .r8  := by rcases hg with rfl | rfl | rfl <;> decide
        have hne_rcx : g ≠ .rcx := by rcases hg with rfl | rfl | rfl <;> decide
        have hne_rdx : g ≠ .rdx := by rcases hg with rfl | rfl | rfl <;> decide
        rw [h24_reg, hs22_reg g hne_rax, hs21_reg g hne_rsi, hs20_reg, hs18_reg g hne_r8,
          hs17_reg g hne_rcx, hs16_reg g hne_rcx, hs15_reg g hne_rdx, hs14_reg g hne_rax,
          hs13_reg g hne_rax]
        rcases hg with rfl | rfl | rfl
        · exact hfc1_r13
        · exact hfc1_r14
        · exact hfc1_r15
      have hloop := loop_eval e m a disp1 fc1.mem hCallerFetch hload_fc1.1 hentry.2.2.2.2.1
        hBaseAdm.memory (k + 1) 0 0 s24 (by omega) (by omega) (by decide)
        (by rw [hs24]; exact hs23_live) (by rw [hs24]) (by rw [hs24]; exact hs23_mem)
        (fun p hp => by rw [hs24, hs23_mem]; exact hfc1_m p hp) (by rw [hs24]; exact hs23_df)
        h24_rcx h24_rdx h24_rsi (by rw [h24_reg]; exact hs22_rax) h24_r12
        (by rw [h24_reg]; exact h22_rsp) h24_cs
      rcases hloop with ⟨sf, hsf_eq, hloop_run, hloop_pcs, hsf_live, hsf_rip, hsf_mem, hsf_df, hsf_rax,
        hsf_r12, hsf_rsp, hsf_cs, hloop_obs_props, hloop_acc⟩
      let obsML := observe s19 (mid0 ++ loopInstrs m a 0 0 (k + 1))
      let trML := obsML.map fun x => (x.1.rip, x.2)
      have hobsML_eq : obsML = observe s19 mid0 ++ observe s24 (loopInstrs m a 0 0 (k + 1)) := by
        simp only [obsML, observe_append, hmid_fold]
      have hrunML : Run e.fetch s19 trML sf := by
        simpa [trML, hobsML_eq, List.map_append] using run_append hmid_run hloop_run
      have hmapML : (trML.map Prod.snd) = mid0 ++ loopInstrs m a 0 0 (k + 1) := by
        have hm1 : (observe s19 mid0).map (fun x => x.2) = mid0 := by rw [hmid_obs]; rfl
        have hm2 : (observe s24 (loopInstrs m a 0 0 (k + 1))).map (fun x => x.2) = loopInstrs m a 0 0 (k + 1) := by
          have : ∀ (st : Cpu) (ls : List Instr), (observe st ls).map (fun x => x.2) = ls := by
            intro st ls; induction ls generalizing st with
            | nil => rfl
            | cons _ _ ih => simp [observe, ih]
          exact this s24 _
        simp only [trML, hobsML_eq, List.map_append, List.map_map, Function.comp_def]
        rw [hm1, hm2]
      have hobs_back : observe s19 (trML.map Prod.snd) = obsML := by rw [hmapML]
      have hloop_dataW : dataBytes viewer true (observe s24 (loopInstrs m a 0 0 (k + 1))) = [] := by
        unfold dataBytes; rw [hloop_acc]
        have hloop_f : ∀ k' idx' d, d ∈ loopReads m a idx' k' → d.write = false := by
          intro k'; induction k' with
          | zero => intro _ _ hd; simp [loopReads] at hd
          | succ k' ihk =>
            intro idx' d hd
            simp only [loopReads, List.mem_append] at hd
            rcases hd with hd | hd
            · unfold iterReads at hd
              by_cases h1 : currentEpoch m a < validatorActivationEpoch m a idx'
              · simp only [h1, ↓reduceIte, List.mem_singleton] at hd; subst hd; rfl
              · by_cases h2 : validatorExitEpoch m a idx' ≤ currentEpoch m a
                · simp only [h1, ↓reduceIte, h2, List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl <;> rfl
                · simp only [h1, ↓reduceIte, h2, List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl | rfl <;> rfl
            · exact ihk (idx' + 1) d hd
        have : ∀ ds : List DataAccess, (∀ d ∈ ds, d.write = false) → ds.filter (·.write == true) = [] := by
          intro ds hds; induction ds with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filter_cons]
            rw [hds x (by simp)]
            simp only [show (false == true) = false from rfl, Bool.false_eq_true, ite_false]
            exact ih (fun d hd => hds d (by simp [hd]))
        rw [this _ (hloop_f _ _)]; rfl
      have hloop_dataR : dataBytes viewer false (observe s24 (loopInstrs m a 0 0 (k + 1))) =
          ((loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a))).flatMap DataAccess.addresses).filter
            fun p => !decide (stack viewer p) && !decide (code viewer p) := by
        unfold dataBytes; rw [hloop_acc, hvc_succ]
        have hloop_f : ∀ k' idx' d, d ∈ loopReads m a idx' k' → d.write = false := by
          intro k'; induction k' with
          | zero => intro _ _ hd; simp [loopReads] at hd
          | succ k' ihk =>
            intro idx' d hd
            simp only [loopReads, List.mem_append] at hd
            rcases hd with hd | hd
            · unfold iterReads at hd
              by_cases h1 : currentEpoch m a < validatorActivationEpoch m a idx'
              · simp only [h1, ↓reduceIte, List.mem_singleton] at hd; subst hd; rfl
              · by_cases h2 : validatorExitEpoch m a idx' ≤ currentEpoch m a
                · simp only [h1, ↓reduceIte, h2, List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl <;> rfl
                · simp only [h1, ↓reduceIte, h2, List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl | rfl <;> rfl
            · exact ihk (idx' + 1) d hd
        have : ∀ ds : List DataAccess, (∀ d ∈ ds, d.write = false) → ds.filter (·.write == false) = ds := by
          intro ds hds; induction ds with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filter_cons]
            rw [hds x (by simp)]
            simp only [beq_self_eq_true, ite_true]
            exact congrArg (x :: ·) (ih (fun d hd => hds d (by simp [hd])))
        rw [this _ (hloop_f _ _)]
      have hloop_calls : calls e (observe s24 (loopInstrs m a 0 0 (k + 1))) = [] :=
        calls_eq_nil_of_no_call e _ (fun x hx => (hloop_obs_props x hx).2.1)
      have hsums : sumActiveBalancesRem m a (k + 1) 0 = sumActiveBalances m a := by
        unfold sumActiveBalances
        rw [hvc_succ]
      have hmlR : dataBytes viewer false obsML =
          ((loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a))).flatMap DataAccess.addresses).filter
            fun p => !decide (stack viewer p) && !decide (code viewer p) := by
        rw [hobsML_eq, dataBytes_append, hmid_obs, hmid_tmp_dataR, List.nil_append]; exact hloop_dataR
      have hmlW : dataBytes viewer true obsML = [] := by
        rw [hobsML_eq, dataBytes_append, hmid_obs, hmid_tmp_dataW, List.nil_append]; exact hloop_dataW
      have hmlObs : ∀ z ∈ obsML, ((e.cpu.regs.get .rsp + 8) - z.1.regs.get .rsp).toNat ≤ 120 ∧
          isCall z.2 = false ∧ isReturn z.2 = false := by
        intro z hz; rw [hobsML_eq, List.mem_append] at hz
        rcases hz with hz | hz
        · rw [hmid_obs] at hz; exact hmid_tmp_obs_props z hz
        · obtain ⟨hrsp_z, hnc_z, hnr_z⟩ := hloop_obs_props z hz
          refine ⟨?_, hnc_z, hnr_z⟩
          rw [hrsp_z, val_rsp_sub_diff _ 104 (by decide) hrsp0_ge hrsp0_le]; omega
      have hmlCalls : calls e obsML = [] := by
        rw [hobsML_eq, calls_append, hmid_obs, hmid_tmp_calls, hloop_calls]; rfl
      have hmlLen : trML.length = 5 + (loopInstrs m a 0 0 (validatorsCount m a)).length := by
        simp only [trML, List.length_map, hobsML_eq, List.length_append, hmid_obs,
          List.length_cons, List.length_nil, observe_length, hvc_succ]
      have hmidpcs : trML.map Prod.fst = midPCs e.base m a := by
        simp only [trML, hobsML_eq, List.map_append, List.map_map, Function.comp_def, hmid_obs,
          List.map_cons, List.map_nil, midPCs, hvc_succ, hloop_pcs, hs19_rip, hs20_rip, hs21_rip, hs22_rip, hs23_rip]
      have hsf_mem' : sf.mem = fc1.mem := by rw [hsf_mem, hs24]; exact hs23_mem
      rw [Nat.zero_add, hsums] at hsf_rip hsf_rax
      by_cases hOv : overflows m a
      · rw [ite_eq_left hOv] at hsf_rip
        exact htail_overflow hOv sf trML obsML hrunML rfl hobs_back hmlR hmlW hmlObs hmlCalls hmlLen hmidpcs
          hsf_live hsf_rip hsf_mem' hsf_df hsf_rsp hsf_cs
      · rw [ite_eq_right hOv] at hsf_rip
        exact htail_ok hOv sf trML obsML hrunML rfl hobs_back hmlR hmlW hmlObs hmlCalls hmlLen hmidpcs
          hsf_live hsf_rip hsf_mem' hsf_df (hsf_rax (Nat.lt_of_not_ge hOv)) hsf_r12 hsf_rsp hsf_cs


set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2400000 in
theorem evalAt (e : Contract.Env) (m : Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) (c1Base c3Base : Val)
    (link : LinkedAt e a.preset c1Base c3Base) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.map Prod.fst = controlPCs e.base c1Base c3Base m a ∧
      f.ms = none ∧
      trace.length ≤ stepBound m a ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((((⟨false, addr (a.state + 48), 8⟩ ::
            ⟨false, addr a.scratch, 8⟩ ::
            ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
            ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
            (if scratchSize m a < requiredScratchSize m a then []
             else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses)).filter
          fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
           fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_get_current_epoch"] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 120 ∧
      trace.length =
        if scratchSize m a < requiredScratchSize m a then 36
        else 31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
  exact evalIn e e (fun _ hp => hp) m a hBaseAdm hbound hCalleePreset hentry c1Base c3Base link

private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hBaseAdm : Lantern.Proofs.X86_64.Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hCalleePreset : HasCalleePreset e a.preset)
    (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length ≤ stepBound m a ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        ((((⟨false, addr (a.state + 48), 8⟩ ::
            ⟨false, addr a.scratch, 8⟩ ::
            ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
            ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
            (if scratchSize m a < requiredScratchSize m a then []
             else loopReads m a 0 (checkedVisits m a 0 0 (validatorsCount m a)))).flatMap DataAccess.addresses)).filter
          fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        (if scratchSize m a < requiredScratchSize m a ∨ overflows m a then []
         else ((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
           fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = ["lantern_get_current_epoch"] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 120 ∧
      trace.length =
        if scratchSize m a < requiredScratchSize m a then 36
        else 31 + (loopInstrs m a 0 0 (validatorsCount m a)).length + (if overflows m a then 9 else 13) := by
  obtain ⟨u, v, link⟩ := hCalleePreset.2.2.2
  obtain ⟨f, tr, hw, hc, _, _, rest⟩ := evalAt e m a hBaseAdm hbound hCalleePreset hentry u v link
  exact ⟨f, tr, hw, hc, rest⟩

/-! ### Exported Contract Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

/-- A caller may change private stack bytes or ordinary output data without
    changing any instruction address observed during the active balance call. -/
theorem pcs_congr {m n : Lantern.Reference.Memory} {a : Args}
    (h : BalanceCall.Inputs m n a) (b u v : BitVec 64) :
    controlPCs b u v m a = controlPCs b u v n a := by
  have loop : ∀ k i acc, i + k ≤ validatorsCount m a →
      loopPCs b m a i acc k = loopPCs b n a i acc k := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro i acc bound
      have hi : i < validatorsCount m a := by omega
      have c : contribution m a i = contribution n a i := by
        unfold contribution
        rw [h.active i hi, h.effective i hi]
      rw [loopPCs, loopPCs]
      simp only [prefixPCs, c, h.epoch, h.activation i hi, h.exitEpoch i hi,
        ih (i+1) (acc + contribution n a i) (by omega)]
  unfold controlPCs midPCs tailPCs overflows
  rw [h.scratch, h.required, h.total, ← h.count, loop _ 0 0 (by omega)]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1200000 in
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry ⟨⟨_, hBaseAdm, hbound⟩, hCalleePreset, _⟩
  obtain ⟨f, trace, hrun, hcl, hlen, hres, hUnch, hRet, hReads, hWrites, hCalls, hStack, _⟩ :=
    eval_fn e m a hBaseAdm hbound hCalleePreset hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  have hfit_scr8 : Fits a.scratch 8 := by
    obtain ⟨_, h8, hfit⟩ := hentry.2.2.2.2.2.1
    unfold Fits at hfit ⊢; omega
  refine ⟨⟨hres, ?_, ?_, fun p hnw _ hnst => hUnch p hnw hnst, fun _ _ h => False.elim h,
    fun _ => rfl, ?_, hStack, hlen, rfl⟩, hRet⟩
  · intro p hp
    change p ∈ dataBytes e true (observe e.cpu (trace.map Prod.snd)) at hp
    rw [hWrites] at hp
    by_cases hsmall : scratchSize m a < requiredScratchSize m a
    · simp [hsmall] at hp
    · by_cases hov : overflows m a
      · simp [hov] at hp
      simp only [hsmall, hov, or_self, ↓reduceIte, List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
      exact Or.inl (within_of_add_of_le (off := 0) (n := 8) hentry.2.2.2.2.2.2.2.1 (by decide) hk)
  · intro p hp
    change p ∈ dataBytes e false (observe e.cpu (trace.map Prod.snd)) at hp
    rw [hReads] at hp
    simp only [List.mem_filter, List.mem_flatMap, DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨d, hd, j, hj, rfl⟩, _⟩
    simp only [List.mem_cons] at hd
    rcases hd with rfl | rfl | rfl | rfl | hd
    · exact Or.inl (Or.inl (within_of_add_of_le hentry.2.1 (slot_offset_fits a.preset) hj))
    · exact Or.inl (Or.inr (Or.inr (by simpa using within_of_add_of_le (off := 0) (n := 8) hfit_scr8 (by decide) hj)))
    · exact Or.inl (Or.inl (within_of_add_of_le hentry.2.1 (validators_count_offset_fits a.preset) hj))
    · exact Or.inl (Or.inl (within_of_add_of_le hentry.2.1 (validators_offset_fits a.preset) hj))
    · by_cases hsmall : scratchSize m a < requiredScratchSize m a
      · simp [hsmall] at hd
      · simp only [hsmall, ↓reduceIte] at hd
        have hl := loopReads_within m a hentry.2.2.2.2.1 (checkedVisits m a 0 0 (validatorsCount m a)) 0 (by simpa using checkedVisits_le m a 0 0 _) d hd j hj
        exact Or.inl hl
  · intro c hc
    change c ∈ calls e (observe e.cpu (trace.map Prod.snd)) at hc
    rw [hCalls] at hc
    simp only [List.mem_singleton] at hc
    subst hc; simp [spec]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1600000 in
theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 ent1 ent2 adm1 adm2 hpub hnonsec hexec1 hexec2
  change Lantern.Proofs.X86_64.Contract.Env at e1 e2
  rcases adm1 with ⟨⟨_, hadm1, hbound1⟩, hCP1, _⟩
  rcases adm2 with ⟨⟨_, hadm2, hbound2⟩, hCP2, _⟩
  obtain ⟨f1', trace1, hrun1, hcl1, _, _, _, _, hreads1, hwrites1, hcalls1, _, hlen1⟩ :=
    eval_fn e1 m1 a hadm1 hbound1 hCP1 ent1
  obtain ⟨f2', trace2, hrun2, hcl2, _, _, _, _, hreads2, hwrites2, hcalls2, _, hlen2⟩ :=
    eval_fn e2 m2 a hadm2 hbound2 hCP2 ent2
  rcases hexec1 with ⟨tr1, htr1, htrc1, rfl⟩
  rcases hexec2 with ⟨tr2, htr2, htrc2, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htr1 htrc1 hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique htr2 htrc2 hrun2 hcl2
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _, _⟩
  have hagree : ∀ p, spec.readable m1 a p → m1 p = m2 p := fun p hp => hnonsec p hp (by simp [spec])
  have hfit_st := ent1.2.1
  have hfit_part := ent1.2.2.2.2.1
  have hfit_scr : Fits a.scratch 8 := by
    obtain ⟨_, h8, hfit⟩ := ent1.2.2.2.2.2.1
    unfold Fits at hfit ⊢; omega
  have hscr_eq : scratchSize m1 a = scratchSize m2 a := by
    unfold scratchSize
    exact u64At_eq_of_agree (fun j hj => by
      have hw := within_of_add_of_le (off := 0) (n := 8) hfit_scr (by decide) hj
      rw [Nat.add_zero, addr_add_nat _ j (by unfold Fits at hfit_scr; omega)] at hw
      exact hagree _ (Or.inr (Or.inr hw)))
  have hvc_eq : validatorsCount m1 a = validatorsCount m2 a := by
    unfold validatorsCount validatorsCountAt
    exact u64At_eq_of_agree (fun j hj => by
      have hvc_fit := validators_count_offset_fits a.preset
      have hw := within_of_add_of_le hfit_st hvc_fit hj
      rw [addr_add_nat _ j (by unfold Fits at hfit_st; omega)] at hw
      exact hagree _ (Or.inl hw))
  have hvo_eq : validatorsPartOffset m1 a = validatorsPartOffset m2 a := by
    unfold validatorsPartOffset validatorsPartOffsetAt
    exact u64At_eq_of_agree (fun j hj => by
      have hvo_fit := validators_offset_fits a.preset
      have hw := within_of_add_of_le hfit_st hvo_fit hj
      rw [addr_add_nat _ j (by unfold Fits at hfit_st; omega)] at hw
      exact hagree _ (Or.inl hw))
  have hreq_eq : requiredScratchSize m1 a = requiredScratchSize m2 a := by
    unfold requiredScratchSize; rw [hvc_eq]
  have hce_eq : currentEpoch m1 a = currentEpoch m2 a := by
    unfold currentEpoch
    have hslot : u64At m1 (a.state + beaconStateSlotOffset) =
        u64At m2 (a.state + beaconStateSlotOffset) :=
      u64At_eq_of_agree (fun j hj => by
        have hsl_fit := slot_offset_fits a.preset
        have hw := within_of_add_of_le hfit_st hsl_fit hj
        rw [addr_add_nat _ j (by unfold Fits at hfit_st; omega)] at hw
        exact hagree _ (Or.inl hw))
    rw [hslot]
  have hval_eq : ∀ i < validatorsCount m1 a,
      validatorAddr m1 a i = validatorAddr m2 a i ∧
      validatorActivationEpoch m1 a i = validatorActivationEpoch m2 a i ∧
      validatorExitEpoch m1 a i = validatorExitEpoch m2 a i ∧
      validatorEffectiveBalance m1 a i = validatorEffectiveBalance m2 a i := by
    intro i hi
    have hva : validatorAddr m1 a i = validatorAddr m2 a i := by
      unfold validatorAddr validatorAddrAt
      have hvo_eq' : validatorsPartOffsetAt a.preset m1 a.state = validatorsPartOffsetAt a.preset m2 a.state := hvo_eq
      rw [hvo_eq']
    refine ⟨hva, ?_, ?_, ?_⟩
    · unfold validatorActivationEpoch validatorActivationEpochAt
      rw [show validatorAddrAt a.preset m2 a.state i = validatorAddr m1 a i from hva.symm]
      exact u64At_eq_of_agree (fun j hj => by
        have hfit := fits_validator_field m1 a hfit_part hi validatorActivationEpochOffset (by decide)
        unfold Fits at hfit
        have hw := within_validator_field m1 a hfit_part hi validatorActivationEpochOffset (by unfold validatorActivationEpochOffset validatorMemBytes; omega) hj
        rw [addr_add_nat _ validatorActivationEpochOffset (by omega),
          addr_add_nat _ j (by omega)] at hw
        exact hagree _ (Or.inr (Or.inl hw)))
    · unfold validatorExitEpoch validatorExitEpochAt
      rw [show validatorAddrAt a.preset m2 a.state i = validatorAddr m1 a i from hva.symm]
      exact u64At_eq_of_agree (fun j hj => by
        have hfit := fits_validator_field m1 a hfit_part hi validatorExitEpochOffset (by decide)
        unfold Fits at hfit
        have hw := within_validator_field m1 a hfit_part hi validatorExitEpochOffset (by unfold validatorExitEpochOffset validatorMemBytes; omega) hj
        rw [addr_add_nat _ validatorExitEpochOffset (by omega),
          addr_add_nat _ j (by omega)] at hw
        exact hagree _ (Or.inr (Or.inl hw)))
    · unfold validatorEffectiveBalance validatorEffectiveBalanceAt
      rw [show validatorAddrAt a.preset m2 a.state i = validatorAddr m1 a i from hva.symm]
      exact u64At_eq_of_agree (fun j hj => by
        have hfit := fits_validator_field m1 a hfit_part hi validatorEffectiveBalanceOffset (by decide)
        unfold Fits at hfit
        have hw := within_validator_field m1 a hfit_part hi validatorEffectiveBalanceOffset (by unfold validatorEffectiveBalanceOffset validatorMemBytes; omega) hj
        rw [addr_add_nat _ validatorEffectiveBalanceOffset (by omega),
          addr_add_nat _ j (by omega)] at hw
        exact hagree _ (Or.inr (Or.inl hw)))
  have hactive : ∀ i, i < validatorsCount m1 a → isActiveAt m1 a i = isActiveAt m2 a i := by
    intro i hi
    obtain ⟨_, hact, hexit, _⟩ := hval_eq i hi
    unfold isActiveAt
    rw [hce_eq, hact, hexit]
  have hcontrib : ∀ i, i < validatorsCount m1 a → contribution m1 a i = contribution m2 a i := by
    intro i hi
    unfold contribution
    rw [hactive i hi, (hval_eq i hi).2.2.2]
  have hloop_eq : ∀ k idx acc, idx + k ≤ validatorsCount m1 a →
      loopInstrs m1 a idx acc k = loopInstrs m2 a idx acc k ∧ loopReads m1 a idx k = loopReads m2 a idx k := by
    intro k; induction k with
    | zero => intro _ _ _; exact ⟨rfl, rfl⟩
    | succ k ihk =>
      intro idx acc hle
      have hi : idx < validatorsCount m1 a := by omega
      obtain ⟨hva, hact, hexit, heff⟩ := hval_eq idx hi
      have hsub := ihk (idx + 1) (acc + contribution m2 a idx) (by omega)
      constructor
      · simp only [loopInstrs, iterPrefix, hce_eq, hact, hexit, hcontrib idx hi, hsub.1]
      · simp only [loopReads, iterReads, hce_eq, hva, hact, hexit, hsub.2]
  have hv_eq : checkedVisits m1 a 0 0 (validatorsCount m1 a) =
      checkedVisits m2 a 0 0 (validatorsCount m2 a) := by
    rw [← hvc_eq]
    exact checkedVisits_congr m1 m2 a 0 0 _ (fun i _ hi => hactive i (by omega))
      (fun i _ hi => (hval_eq i (by omega)).2.2.2)
  have hsum_eq : sumActiveBalances m1 a = sumActiveBalances m2 a := by
    unfold sumActiveBalances
    rw [← hvc_eq]
    have hsum : ∀ k idx, idx + k ≤ validatorsCount m1 a →
      sumActiveBalancesRem m1 a k idx = sumActiveBalancesRem m2 a k idx := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro idx hi
        rw [sumActiveBalancesRem, sumActiveBalancesRem, hactive idx (by omega),
          (hval_eq idx (by omega)).2.2.2, ih (idx + 1) (by omega)]
    exact hsum _ 0 (by omega)
  have hov_eq : overflows m1 a ↔ overflows m2 a := by unfold overflows; rw [hsum_eq]
  have hinstr_eq := (hloop_eq (validatorsCount m1 a) 0 0 (by omega)).1
  have hread_eq := (hloop_eq (checkedVisits m1 a 0 0 (validatorsCount m1 a)) 0 0
    (by simpa using checkedVisits_le m1 a 0 0 _)).2
  have hfilt_eq : ∀ xs : List Lantern.Reference.Address,
      xs.filter (fun p => !decide (stack e1 p) && !decide (code e1 p)) =
      xs.filter (fun p => !decide (stack e2 p) && !decide (code e2 p)) := by
    apply list_filter_congr; intro p
    have hs : decide (stack e1 p) = decide (stack e2 p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e1 p) = decide (code e2 p) := by
      rw [decide_eq_decide]; simp [code, hbase, hts]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project, hreads1, hreads2]
    have hxs :
        ((⟨false, addr (a.state + 48), 8⟩ ::
          ⟨false, addr a.scratch, 8⟩ ::
          ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
          ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
          (if scratchSize m1 a < requiredScratchSize m1 a then [] else loopReads m1 a 0 (checkedVisits m1 a 0 0 (validatorsCount m1 a)))).flatMap
          DataAccess.addresses) =
        ((⟨false, addr (a.state + 48), 8⟩ ::
          ⟨false, addr a.scratch, 8⟩ ::
          ⟨false, addr (a.state + validatorsCountOffset a.preset), 8⟩ ::
          ⟨false, addr (a.state + validatorsOffset a.preset), 8⟩ ::
          (if scratchSize m2 a < requiredScratchSize m2 a then [] else loopReads m2 a 0 (checkedVisits m2 a 0 0 (validatorsCount m2 a)))).flatMap
          DataAccess.addresses) := by
      rw [hscr_eq, hreq_eq, hread_eq, hv_eq]
    rw [hxs]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hscr_eq, hreq_eq, hov_eq]
    by_cases hsm : scratchSize m2 a < requiredScratchSize m2 a ∨ overflows m2 a
    · simp [hsm]
    · simp only [hsm, ↓reduceIte]; exact hfilt_eq _
  · simp only [project, hcalls1, hcalls2]
  · simp only [project, hlen1, hlen2, hscr_eq, hreq_eq]
    rw [hinstr_eq, hvc_eq]; simp only [hov_eq]

/-! ### Non-vacuity Witness -/

section Witness

private def wBase : Val := 0x4bb060#64
private def wC1Base : Val := 0x4bae40#64
private def wC3Base : Val := 0x4bacc0#64
private def wDisp1 : Val := wC1Base - (wBase + 33#64)
private def wDisp3 : Val := wC3Base - (wC1Base + 9#64)
private def wCallerBytes : ByteArray := linkedBytes wDisp1 .minimal
private def wC1Bytes : ByteArray := c1LinkedBytes wDisp3
private def wC3Bytes : ByteArray := c3Bytes .minimal
private def wArgs : Args := ⟨.minimal, 0x100000, 0x200000, 0x300000, .phase0, 0x1be8, 32⟩
private def wRsp : Val := 0x400008#64

private def wCodeMem : Mem :=
  { bytes :=
      (mkCodeMem wBase wCallerBytes).bytes ++
      (mkCodeMem wC1Base wC1Bytes).bytes ++
      (mkCodeMem wC3Base wC3Bytes).bytes }

private def wHeaderMem : Mem :=
  ((wCodeMem.writeN (addr (wArgs.state + validatorsOffset .minimal)) (BitVec.ofNat 64 0x1be8) 8).writeN
    (addr wArgs.scratch) 32#64 8)

private def wMem : Mem :=
  (wHeaderMem.writeN (addr wArgs.state) 0x1be8#64 8).writeN
    (addr (wArgs.state + validatorsOffset .minimal + 16)) 0x1be8#64 8

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.state, rsi := addr wArgs.scratch, rdx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch wDisp1 wDisp3 wBase wC1Base wC3Base .minimal
    loaded := fun mem =>
      bytesLoaded wCallerBytes wBase mem ∧
      bytesLoaded wC1Bytes wC1Base mem ∧
      Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes mem
    valid := True
    calleeName := fun a => if a == wC1Base then "lantern_get_current_epoch" else ""
    cpu := wCpu
    authority :=
      { readable := fun _ => True
        writable := fun p => Within wArgs.out 8 p ∨ Within wArgs.scratch 32 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120
        executable := fun p =>
          (p - wBase).toNat < bytes0.size ∨
          (p - wC1Base).toNat < 9 ∨
          (p - wC3Base).toNat < wC3Bytes.size }
    bound := 120
    entryOffset := 0 }

private theorem find?_append_some {α : Type} (p : α → Bool) (l1 l2 : List α) {y : α}
    (h : l1.find? p = some y) : (l1 ++ l2).find? p = some y := by
  induction l1 with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpx : p x
    · simp only [hpx] at h ⊢; exact ih h
    · simp only [hpx] at h ⊢; exact h

private theorem find?_append_none {α : Type} (p : α → Bool) (l1 l2 : List α)
    (h : l1.find? p = none) : (l1 ++ l2).find? p = l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpx : p x
    · simp only [hpx] at h ⊢; exact ih h
    · simp only [hpx] at h; cases h

private theorem mkCodeMem_find?_none (base : Val) (bytes : ByteArray) (p : Val)
    (hp : ∀ k : Fin bytes.size, base + BitVec.ofNat 64 k.val ≠ p) :
    (mkCodeMem base bytes).bytes.find? (fun x => x.1 == p) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  simp [hp k]

private theorem wCodeMem_outside (p : Val)
    (h0 : ∀ k : Fin wCallerBytes.size, wBase + BitVec.ofNat 64 k.val ≠ p)
    (h1 : ∀ k : Fin wC1Bytes.size, wC1Base + BitVec.ofNat 64 k.val ≠ p)
    (h3 : ∀ k : Fin wC3Bytes.size, wC3Base + BitVec.ofNat 64 k.val ≠ p) :
    wCodeMem.read p = 0#8 := by
  unfold wCodeMem Mem.read
  rw [List.append_assoc]
  rw [find?_append_none _ _ _ (mkCodeMem_find?_none _ _ _ h0)]
  rw [find?_append_none _ _ _ (mkCodeMem_find?_none _ _ _ h1)]
  rw [mkCodeMem_find?_none _ _ _ h3]
  rfl

private theorem wHeaderLoaded :
    bytesLoaded wCallerBytes wBase wHeaderMem ∧
    bytesLoaded wC1Bytes wC1Base wHeaderMem ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes wHeaderMem := by
  have hsz_w0 : wCallerBytes.size = 191 := linkedBytes_size wDisp1 .minimal
  have hsz_w1 : wC1Bytes.size = 9 := rfl
  have hsz_w3 : wC3Bytes.size = 13 := c3Bytes_size .minimal
  have h00 : bytesLoaded wCallerBytes wBase (mkCodeMem wBase wCallerBytes) :=
    mkCodeMem_bytesLoaded wBase wCallerBytes (by rw [hsz_w0]; decide) (by rw [hsz_w0]; decide)
  have h10 : bytesLoaded wC1Bytes wC1Base (mkCodeMem wC1Base wC1Bytes) :=
    mkCodeMem_bytesLoaded wC1Base wC1Bytes (by rw [hsz_w1]; decide) (by rw [hsz_w1]; decide)
  have hfind_mk : ∀ (base : Val) (bytes : ByteArray) (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
      (k : Fin bytes.size),
      (mkCodeMem base bytes).bytes.find? (fun x => x.1 == base + BitVec.ofNat 64 k.val) =
        some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
    intro base bytes hfit k
    have hgen : ∀ (l : List (Fin bytes.size)), k ∈ l →
        (l.map fun i => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes[i.val].toNat)).find?
          (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
          some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
      intro l hk
      induction l with
      | nil => cases hk
      | cons a as ih =>
        simp only [List.map_cons, List.find?_cons]
        by_cases heq : a = k
        · subst heq; simp
        · have hne : (base + BitVec.ofNat 64 a.val == base + BitVec.ofNat 64 k.val) = false := by
            apply Bool.eq_false_iff.mpr
            intro hbeq
            have haddr : base + BitVec.ofNat 64 a.val = base + BitVec.ofNat 64 k.val := beq_iff_eq.mp hbeq
            apply heq
            apply Fin.ext
            have ht := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp haddr)
            have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
            have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
            simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] using ht
          rw [hne]
          exact ih (by rcases List.mem_cons.mp hk with rfl | hmem; exact absurd rfl heq; exact hmem)
    exact hgen (List.finRange bytes.size) (List.mem_finRange k)
  have hw_code_read_w0 : ∀ k : Fin wCallerBytes.size,
      wCodeMem.read (wBase + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 wCallerBytes[k.val].toNat := by
    intro k; unfold wCodeMem Mem.read
    rw [List.append_assoc, find?_append_some _ _ _ (hfind_mk wBase wCallerBytes (by rw [hsz_w0]; decide) k)]
  have hw_code_read_w1 : ∀ k : Fin wC1Bytes.size,
      wCodeMem.read (wC1Base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 wC1Bytes[k.val].toNat := by
    intro k; unfold wCodeMem Mem.read
    have hnone0 : (mkCodeMem wBase wCallerBytes).bytes.find? (fun x => x.1 == wC1Base + BitVec.ofNat 64 k.val) = none :=
      mkCodeMem_find?_none _ _ _ (fun j heq => by
        have hbv := congrArg BitVec.toNat heq
        have hj : j.val < 191 := by simpa [hsz_w0] using j.isLt
        have hk : k.val < 9 := by simpa [hsz_w1] using k.isLt
        unfold wBase wC1Base at hbv; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hbv; omega)
    rw [List.append_assoc, find?_append_none _ _ _ hnone0]
    rw [find?_append_some _ _ _ (hfind_mk wC1Base wC1Bytes (by rw [hsz_w1]; decide) k)]
  have hw_code_read_w3 : ∀ k : Fin wC3Bytes.size,
      wCodeMem.read (wC3Base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 wC3Bytes[k.val].toNat := by
    intro k; unfold wCodeMem Mem.read
    have hnone0 : (mkCodeMem wBase wCallerBytes).bytes.find? (fun x => x.1 == wC3Base + BitVec.ofNat 64 k.val) = none :=
      mkCodeMem_find?_none _ _ _ (fun j heq => by
        have hbv := congrArg BitVec.toNat heq
        have hj : j.val < 191 := by simpa [hsz_w0] using j.isLt
        have hk : k.val < 13 := by simpa [hsz_w3] using k.isLt
        unfold wBase wC3Base at hbv; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hbv; omega)
    have hnone1 : (mkCodeMem wC1Base wC1Bytes).bytes.find? (fun x => x.1 == wC3Base + BitVec.ofNat 64 k.val) = none :=
      mkCodeMem_find?_none _ _ _ (fun j heq => by
        have hbv := congrArg BitVec.toNat heq
        have hj : j.val < 9 := by simpa [hsz_w1] using j.isLt
        have hk : k.val < 13 := by simpa [hsz_w3] using k.isLt
        unfold wC1Base wC3Base at hbv; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hbv; omega)
    rw [List.append_assoc, find?_append_none _ _ _ hnone0, find?_append_none _ _ _ hnone1]
    rw [hfind_mk wC3Base wC3Bytes (by rw [hsz_w3]; decide) k]
  have hw_unch : ∀ p : Val, ¬Within (wArgs.state + validatorsOffset .minimal) 8 p → ¬Within wArgs.scratch 8 p →
      wHeaderMem.read p = wCodeMem.read p := by
    intro p h1 h2
    unfold wHeaderMem
    rw [writeN_read_outside_within _ 32#64 8 wArgs.scratch (by unfold wArgs; decide) p h2]
    rw [writeN_read_outside_within _ (BitVec.ofNat 64 0x1be8) 8 (wArgs.state + validatorsOffset .minimal) (by unfold wArgs validatorsOffset; decide) p h1]
  refine ⟨⟨h00.1, fun k => ⟨(h00.2 k).1, ?_⟩⟩, ⟨h10.1, fun k => ⟨(h10.2 k).1, ?_⟩⟩, fun j hj => ?_⟩
  · have hk : k.val < 191 := by simpa [hsz_w0] using k.isLt
    have h1 : ¬Within (wArgs.state + validatorsOffset .minimal) 8 (wBase + BitVec.ofNat 64 k.val) := by
      unfold Within wArgs validatorsOffset wBase; bv_omega
    have h2 : ¬Within wArgs.scratch 8 (wBase + BitVec.ofNat 64 k.val) := by
      unfold Within wArgs wBase; bv_omega
    rw [hw_unch _ h1 h2]; exact hw_code_read_w0 k
  · have hk : k.val < 9 := by simpa [hsz_w1] using k.isLt
    have h1 : ¬Within (wArgs.state + validatorsOffset .minimal) 8 (wC1Base + BitVec.ofNat 64 k.val) := by
      unfold Within wArgs validatorsOffset wC1Base; bv_omega
    have h2 : ¬Within wArgs.scratch 8 (wC1Base + BitVec.ofNat 64 k.val) := by
      unfold Within wArgs wC1Base; bv_omega
    rw [hw_unch _ h1 h2]; exact hw_code_read_w1 k
  · have hj' : j < 13 := by simpa [hsz_w3] using hj
    have h1 : ¬Within (wArgs.state + validatorsOffset .minimal) 8 (wC3Base + BitVec.ofNat 64 j) := by
      unfold Within wArgs validatorsOffset wC3Base; bv_omega
    have h2 : ¬Within wArgs.scratch 8 (wC3Base + BitVec.ofNat 64 j) := by
      unfold Within wArgs wC3Base; bv_omega
    rw [hw_unch _ h1 h2, getElem!_pos wC3Bytes j hj]
    apply BitVec.eq_of_toNat_eq
    rw [hw_code_read_w3 ⟨j, hj⟩]
    simp


private theorem wMem_read_of_outside_state (q : Val) (h : ¬Within wArgs.state wArgs.stateBytes q) :
    wMem.read q = wHeaderMem.read q := by
  have h1 : ¬Within wArgs.state 8 q := fun hw => h (by
    unfold Within wArgs at *; dsimp only at *; omega)
  have h2 : ¬Within (wArgs.state + validatorsOffset .minimal + 16) 8 q := fun hw => h (by
    unfold Within wArgs validatorsOffset at *; dsimp only at *; omega)
  unfold wMem
  rw [writeN_read_outside_within _ _ 8 _ (by decide) _ h2,
    writeN_read_outside_within _ _ 8 _ (by decide) _ h1]

private theorem wLoaded :
    bytesLoaded wCallerBytes wBase wMem ∧
    bytesLoaded wC1Bytes wC1Base wMem ∧
    Lantern.X86_64.lantern_compute_epoch_at_slot.ImageLoaded wC3Base wC3Bytes wMem := by
  obtain ⟨h0, h1, h3⟩ := wHeaderLoaded
  refine ⟨⟨h0.1, fun k => ⟨(h0.2 k).1, ?_⟩⟩, ⟨h1.1, fun k => ⟨(h1.2 k).1, ?_⟩⟩, ?_⟩
  · rw [wMem_read_of_outside_state]
    · exact (h0.2 k).2
    · have hk : k.val < 191 := by rw [← linkedBytes_size wDisp1 .minimal]; exact k.isLt
      unfold Within wArgs wBase; dsimp only; bv_omega
  · rw [wMem_read_of_outside_state]
    · exact (h1.2 k).2
    · have hk : k.val < 9 := by rw [← show wC1Bytes.size = 9 from rfl]; exact k.isLt
      unfold Within wArgs wC1Base; dsimp only; bv_omega
  · intro k hk
    rw [wMem_read_of_outside_state]
    · exact h3 k hk
    · rw [show wC3Bytes.size = 13 from c3Bytes_size .minimal] at hk
      unfold Within wArgs wC3Base; dsimp only; bv_omega

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wC1Base, wC3Base,
    by decide, by decide, by decide, by decide, by decide,
    by unfold Lantern.X86_64.lantern_compute_epoch_at_slot.ValidBase wC3Base; decide,
    by decide,
    ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro q hq; refine ⟨trivial, Or.inr (Or.inl hq), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ Within wArgs.scratch 32 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120)
    unfold Within wArgs wC1Base wRsp at *; dsimp only at *
    intro hbad; rcases hbad with hw | hsc | hst <;> bv_omega
  · intro q hq; refine ⟨trivial, Or.inr (Or.inr hq), ?_⟩
    change ¬(Within wArgs.out 8 q ∨ Within wArgs.scratch 32 q ∨ (q - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120)
    unfold Within wArgs wC3Base wRsp at *; dsimp only at *; rw [c3Bytes_size] at hq
    intro hbad; rcases hbad with hw | hsc | hst <;> bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    unfold wC1Base at *; bv_omega
  · intro q hc; unfold code wEnv wBase at hc; dsimp only at hc; rw [bytes0_size] at hc
    rw [c3Bytes_size]; unfold wC3Base at *; bv_omega
  · intro q h1; rw [c3Bytes_size]; unfold wC1Base wC3Base at *; bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hvo : validatorsPartOffset wM wArgs = 0x1be8 := by decide +kernel
  have hvc : validatorsCount wM wArgs = 0 := by decide +kernel
  have hscr : scratchSize wM wArgs = 32 := by decide +kernel
  have hscr_u64 : u64At wM wArgs.scratch = 32 := hscr
  have hlayout : layout wM wArgs := by
    unfold layout
    rw [hvo, hvc, hscr]
    unfold Fits Apart
    decide +kernel
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_, rfl⟩, wCalleePreset, ?_⟩⟩
  · show entry wM wArgs
    refine ⟨by decide, by unfold Fits wArgs beaconStateMinBytes; decide,
      by rw [hvo]; unfold wArgs beaconStateMinBytes; decide, by rw [hvo],
      by rw [hvo, hvc]; unfold Fits wArgs validatorMemBytes; decide,
      ⟨by decide, by rw [hscr_u64]; decide, by rw [hscr_u64]; unfold Fits wArgs; decide⟩,
      by decide, by unfold Fits wArgs; decide,
      by unfold Apart wArgs beaconStateMinBytes; decide,
      by rw [hvo, hvc]; unfold Apart wArgs validatorMemBytes; decide,
      by rw [hscr]; unfold Apart wArgs; decide,
      by rw [hscr]; unfold Apart wArgs beaconStateMinBytes; decide,
      by rw [hscr, hvo, hvc]; unfold Apart wArgs validatorMemBytes; decide,
      hlayout⟩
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
          rcases hx with rfl | rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | _ + 3 => change _ < 3 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide +kernel
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨trivial, Or.inl hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr (Or.inr (by change (p - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120 at hs; exact hs))⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120 at hstk
      unfold wRsp at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega
      · unfold spec readable Within
        dsimp only
        rw [hvo, hvc]; unfold wArgs beaconStateMinBytes validatorMemBytes; bv_omega
      · change ¬Within wArgs.out 8 p
        unfold Within wArgs; dsimp only; bv_omega
    · intro p hw hcode
      change Within wArgs.out 8 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold code wEnv wBase at hcode; dsimp only at hcode; rw [bytes0_size] at hcode; bv_omega


  · refine ⟨?_, fun _ _ => trivial, fun p hp => ⟨trivial, Or.inr (Or.inl hp)⟩, ?_⟩
    · intro q hq hs
      change (q - (wRsp + 8 - BitVec.ofNat 64 120)).toNat < 120 at hs
      unfold argumentByte Within wArgs at hq; unfold wRsp at hs; dsimp only at hq
      rcases hq with hq | hq | hq <;> bv_omega
    · intro q hq hc
      change (q - wBase).toNat < bytes0.size at hc
      unfold Within wArgs at hq
      unfold wBase at hc
      rw [bytes0_size] at hc
      dsimp only at hq
      bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_get_total_active_balance

namespace Lantern.X86_64.lantern_get_total_active_balance

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetTotalActiveBalance.Args :=
  Lantern.Proofs.X86_64.lantern_get_total_active_balance.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.GetTotalActiveBalance.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_total_active_balance.stepBound

abbrev equal :
    Lantern.Reference.GetTotalActiveBalance.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_total_active_balance.equal

abbrev publicTrace :
    Lantern.Reference.GetTotalActiveBalance.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_total_active_balance.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.GetTotalActiveBalance.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_total_active_balance.nonVacuity

end Lantern.X86_64.lantern_get_total_active_balance
