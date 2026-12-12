import LanternReference.IsWithinSlotRange
import LanternReference.IsCurrentOrNextSlot
import LanternModels.X86_64.lantern_is_within_slot_rangeImage
import LanternModels.X86_64.lantern_is_current_or_next_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_is_within_slot_range.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_current_or_next_slot` (`gloas`, 62 bytes),
composing `Lantern.X86_64.lantern_is_within_slot_range.equal` across both
`call rel32` sites at `+0x17` and `+0x34`.
-/
namespace Lantern.Proofs.X86_64.lantern_is_current_or_next_slot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_current_or_next_slot
open Lantern.Reference
open Lantern.Reference.IsCurrentOrNextSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsCurrentOrNextSlot.spec
abbrev argsList := Lantern.Reference.IsCurrentOrNextSlot.argsList

def stepBound : Memory → Args → Nat := fun _ _ => 83

private abbrev i00 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40#64), 4⟩
private abbrev i04 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi), 4⟩
private abbrev i08 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rsi), 5⟩
private abbrev i0d : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rdx), 5⟩
private abbrev i12 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
private abbrev i15 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev i17 (disp1 : Val) : Instr := ⟨.call (.rel disp1), 5⟩
private abbrev i1c : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private abbrev i1f : Instr := ⟨.jcc .ne 0x18#64, 2⟩
private abbrev i21 : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp }), 4⟩
private abbrev i25 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i2a : Instr := ⟨.un .dec .q (.reg .rsi), 3⟩
private abbrev i2d : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev i2f : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i34 (disp2 : Val) : Instr := ⟨.call (.rel disp2), 5⟩
private abbrev i39 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40#64), 4⟩
private abbrev i3d : Instr := ⟨.ret, 1⟩

def instrAt (disp1 disp2 : Val) : Nat → Option Instr
  | 0x00 => some i00
  | 0x04 => some i04
  | 0x08 => some i08
  | 0x0d => some i0d
  | 0x12 => some i12
  | 0x15 => some i15
  | 0x17 => some (i17 disp1)
  | 0x1c => some i1c
  | 0x1f => some i1f
  | 0x21 => some i21
  | 0x25 => some i25
  | 0x2a => some i2a
  | 0x2d => some i2d
  | 0x2f => some i2f
  | 0x34 => some (i34 disp2)
  | 0x39 => some i39
  | 0x3d => some i3d
  | _    => none

def linkedBytes (disp1 disp2 : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0x83, 0xec, 0x28,
    0x48, 0x89, 0x3c, 0x24,
    0x48, 0x89, 0x74, 0x24, 0x08,
    0x48, 0x89, 0x54, 0x24, 0x10,
    0x48, 0x89, 0xd1,
    0x31, 0xd2,
    0xe8
  ] ++
  ByteArray.mk #[
    UInt8.ofNat disp1.toNat, UInt8.ofNat (disp1.toNat >>> 8),
    UInt8.ofNat (disp1.toNat >>> 16), UInt8.ofNat (disp1.toNat >>> 24)
  ] ++
  ByteArray.mk #[
    0x48, 0x85, 0xc0,
    0x75, 0x18,
    0x48, 0x8b, 0x3c, 0x24,
    0x48, 0x8b, 0x74, 0x24, 0x08,
    0x48, 0xff, 0xce,
    0x31, 0xd2,
    0x48, 0x8b, 0x4c, 0x24, 0x10,
    0xe8
  ] ++
  ByteArray.mk #[
    UInt8.ofNat disp2.toNat, UInt8.ofNat (disp2.toNat >>> 8),
    UInt8.ofNat (disp2.toNat >>> 16), UInt8.ofNat (disp2.toNat >>> 24)
  ] ++
  ByteArray.mk #[0x48, 0x83, 0xc4, 0x28, 0xc3]

private theorem bytes0_size : bytes0.size = 62 := rfl
private theorem linkedBytes_size (disp1 disp2 : Val) : (linkedBytes disp1 disp2).size = 62 := by
  simp [linkedBytes, ByteArray.size_append]; rfl

abbrev cBytes := Lantern.Models.X86_64.lantern_is_within_slot_range.bytes0
abbrev cInstrAt := Lantern.X86_64.lantern_is_within_slot_range.instrAt
set_option maxRecDepth 262144 in
private theorem cBytes_size : cBytes.size = 127 := by decide

def combinedFetch (disp1 disp2 callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) callerBase s with
  | some i => some i
  | none => fetchAt cBytes cInstrAt calleeBase s

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp1 := calleeBase - (e.base + 28#64)
    let disp2 := calleeBase - (e.base + 57#64)
    disp1 = (disp1.setWidth 32).signExtend 64 ∧
    disp2 = (disp2.setWidth 32).signExtend 64 ∧
    e.calleeName calleeBase = "lantern_is_within_slot_range" ∧
    canonical calleeBase = true ∧
    (∀ q, (q - calleeBase).toNat < cBytes.size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < cBytes.size)) ∧
    e.fetch = combinedFetch disp1 disp2 e.base calleeBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp1 disp2) e.base mem ∧
      bytesLoaded cBytes calleeBase mem)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

/-! ### Fetch & Run Lifting Helpers -/

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem run_append {f : Cpu → Option Instr} {a b c : Cpu} {t1 t2 : List (Val × Instr)} :
    Run f a t1 b → Run f b t2 c → Run f a (t1 ++ t2) c
  | .nil _, h2 => h2
  | .step hl hf h1, h2 => .step hl hf (run_append h1 h2)

private theorem instrAt_lt {disp1 disp2 : Val} {n : Nat} {i : Instr}
    (h : instrAt disp1 disp2 n = some i) : n < 62 := by
  by_cases hlt : n < 62
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem cInstrAt_lt {n : Nat} {i : Instr} (h : cInstrAt n = some i) : n < 127 := by
  by_cases hlt : n < 127
  · exact hlt
  · exfalso
    simp only [cInstrAt, Lantern.X86_64.lantern_is_within_slot_range.instrAt] at h
    split at h <;> simp_all

private theorem fetchAt_caller_agree {disp1 disp2 callerBase calleeBase : Val}
    (_hdisj : ∀ q, (q - callerBase).toNat < 62 → ¬((q - calleeBase).toNat < 127))
    (s : Cpu) (i : Instr)
    (hf : fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) callerBase s = some i) :
    combinedFetch disp1 disp2 callerBase calleeBase s = some i := by
  unfold combinedFetch; rw [hf]

private theorem fetchAt_callee_agree {disp1 disp2 callerBase calleeBase : Val}
    (hdisj : ∀ q, (q - callerBase).toNat < 62 → ¬((q - calleeBase).toNat < 127))
    (s : Cpu) (i : Instr)
    (hf : fetchAt cBytes cInstrAt calleeBase s = some i) :
    combinedFetch disp1 disp2 callerBase calleeBase s = some i := by
  have hnot : fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) callerBase s = none := by
    unfold fetchAt; dsimp only
    cases hin : instrAt disp1 disp2 (s.rip - callerBase).toNat with
    | none => rfl
    | some ins =>
      exfalso
      have hlt := instrAt_lt hin
      unfold fetchAt at hf; dsimp only at hf
      cases hcin : cInstrAt (s.rip - calleeBase).toNat with
      | none => rw [hcin] at hf; cases hf
      | some cins =>
        have hclt := cInstrAt_lt hcin
        exact hdisj s.rip hlt hclt
  unfold combinedFetch; rw [hnot, hf]

private theorem closes_cons_nonret {d : Nat} {pc : Val} {i : Instr} {t : List (Val × Instr)}
    (hnr : isReturn i = false) (hnc : isCall i = false) (hcl : closes d t = true) :
    closes d ((pc, i) :: t) = true := by
  unfold closes; simp [hnr, hnc, hcl]

private theorem closes_call_append {d : Nat} {t1 t2 : List (Val × Instr)}
    (hc1 : closes 0 t1 = true) (hc2 : closes d t2 = true) :
    closes (d + 1) (t1 ++ t2) = true := by
  suffices h : ∀ k t1, closes k t1 = true → closes (d + 1 + k) (t1 ++ t2) = true by
    simpa using h 0 t1 hc1
  intro k t1 h1
  induction t1 generalizing k with
  | nil => simp [closes] at h1
  | cons hd tl ih =>
    rcases hd with ⟨pc, ins⟩
    simp only [List.cons_append]
    unfold closes at h1 ⊢
    by_cases hret : isReturn ins = true
    · simp only [hret, ↓reduceIte] at h1 ⊢
      cases k with
      | zero =>
        cases tl with
        | nil => simpa [Nat.add_assoc] using hc2
        | cons _ _ => simp at h1
      | succ k' =>
        have ih' := ih k' h1
        simpa [Nat.add_assoc] using ih'
    · simp only [hret, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hcall : isCall ins = true
      · simp only [hcall, ↓reduceIte] at h1 ⊢
        have ih' := ih (k + 1) h1
        simpa [Nat.add_assoc] using ih'
      · simp only [hcall, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact ih k h1

private theorem closes_append_call {pc : Val} {i : Instr} (hc : isCall i = true)
    (hnr : isReturn i = false) {t1 t2 : List (Val × Instr)}
    (hc1 : closes 0 t1 = true) (hc2 : closes 0 t2 = true) :
    closes 0 ((pc, i) :: (t1 ++ t2)) = true := by
  unfold closes
  simp only [hnr, Bool.false_eq_true, ↓reduceIte, hc]
  exact closes_call_append hc1 hc2

/-! ### BitVec & Stack Address Helpers -/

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
  simpa using hN 8 (by omega) 0 (by omega)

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

private theorem stack_sub_40_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) :
    (rsp - 40#64).toNat = rsp.toNat - 40 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (40#64 : Val).toNat = 40 from rfl]; omega))]
  rfl

private theorem bv_sub40_sub8 (rsp : Val) :
    (rsp - 40#64) - 8#64 = rsp - 48#64 := by bv_omega

private theorem bv_sub48_add8 (rsp : Val) :
    (rsp - 48#64) + 8#64 = rsp - 40#64 := by bv_omega

private theorem bv_add8_sub40 (rsp : Val) :
    rsp + 8 - (rsp - 40#64) = 48#64 := by bv_omega

private theorem bv_add8_sub48 (rsp : Val) :
    rsp + 8 - (rsp - 48#64) = 56#64 := by bv_omega

private theorem bv_add8_sub_self (rsp : Val) :
    rsp + 8 - rsp = 8#64 := by bv_omega

private theorem bv_add_zero (x : Val) : x + 0 = x := by bv_omega

private theorem bv_sub40_sub_8 (x : Val) : (x - 40#64) - 8 = x - 48#64 := by bv_omega

private theorem bv_disp2_cancel (b cb : Val) :
    (b + 52#64) + 5#64 + (cb - (b + 57#64)) = cb := by bv_omega

private theorem stack_sub_48_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) :
    (rsp - 48#64).toNat = rsp.toNat - 48 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [show (48#64 : Val).toNat = 48 from rfl]; omega))]
  rfl

private theorem stack_slot_toNat (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off ≤ 24) :
    ((rsp - 40#64) + BitVec.ofNat 64 off).toNat = rsp.toNat - 40 + off := by
  have h1 := stack_sub_40_toNat rsp hge
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem stack_fits_slot (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off ≤ 24) :
    Fits ((rsp - 40#64) + BitVec.ofNat 64 off).toNat 8 := by
  unfold Fits; rw [stack_slot_toNat rsp hge hle off hoff]; omega

private theorem stack_sub48_fits (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    Fits (rsp - 48#64).toNat 8 := by
  unfold Fits; rw [stack_sub_48_toNat rsp hge]; omega

private theorem stack_in_caller (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (e : Env) (hrsp : e.cpu.regs.get .rsp = rsp) (hb : e.bound = 56) (p : Lantern.Reference.Address) :
    stack e p ↔ rsp.toNat - 48 ≤ p.toNat ∧ p.toNat < rsp.toNat + 8 := by
  unfold stack stackLow
  rw [hrsp, hb]
  have hlow : (rsp + 8 - BitVec.ofNat 64 56).toNat = rsp.toNat - 48 := by
    have h1 : rsp + 8 - BitVec.ofNat 64 56 = rsp - 48#64 := by bv_omega
    rw [h1, stack_sub_48_toNat rsp hge]
  have hp_lt := p.isLt
  constructor
  · intro hp
    by_cases hle' : rsp.toNat - 48 ≤ p.toNat
    · have hsub : (p - (rsp + 8 - BitVec.ofNat 64 56)).toNat = p.toNat - (rsp.toNat - 48) := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlow]; exact hle')), hlow]
      rw [hsub] at hp; omega
    · exfalso
      have hsub : (p - (rsp + 8 - BitVec.ofNat 64 56)).toNat =
          2 ^ 64 - (rsp.toNat - 48) + p.toNat := by
        rw [BitVec.toNat_sub, hlow]; omega
      rw [hsub] at hp; omega
  · intro ⟨h1, h2⟩
    have hsub : (p - (rsp + 8 - BitVec.ofNat 64 56)).toNat = p.toNat - (rsp.toNat - 48) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlow]; exact h1)), hlow]
    rw [hsub]; omega

private theorem within_slot_in_stack (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (e : Env) (hrsp : e.cpu.regs.get .rsp = rsp) (hb : e.bound = 56)
    (off : Nat) (hoff : off ≤ 24) (p : Lantern.Reference.Address)
    (hp : Within ((rsp - 40#64) + BitVec.ofNat 64 off).toNat 8 p) :
    stack e p := by
  unfold Within at hp
  rw [stack_slot_toNat rsp hge hle off hoff] at hp
  exact (stack_in_caller rsp hge hle e hrsp hb p).mpr (by omega)

private theorem within_sub48_in_stack (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (e : Env) (hrsp : e.cpu.regs.get .rsp = rsp) (hb : e.bound = 56) (p : Lantern.Reference.Address)
    (hp : Within (rsp - 48#64).toNat 8 p) :
    stack e p := by
  unfold Within at hp
  rw [stack_sub_48_toNat rsp hge] at hp
  exact (stack_in_caller rsp hge hle e hrsp hb p).mpr (by omega)

private theorem within_sub48_eq_callee_stack (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64)
    (eC : Env) (hrspC : eC.cpu.regs.get .rsp = rsp - 48#64) (hbC : eC.bound = 8) (p : Lantern.Reference.Address) :
    stack eC p ↔ Within (rsp - 48#64).toNat 8 p := by
  unfold stack stackLow Within
  rw [hrspC, hbC, stack_sub_48_toNat rsp hge]
  have hlow : (rsp - 48#64 + 8 - BitVec.ofNat 64 8).toNat = rsp.toNat - 48 := by
    have h1 : rsp - 48#64 + 8 - BitVec.ofNat 64 8 = rsp - 48#64 := by bv_omega
    rw [h1, stack_sub_48_toNat rsp hge]
  have hp_lt := p.isLt
  constructor
  · intro hp
    by_cases hle' : rsp.toNat - 48 ≤ p.toNat
    · have hsub : (p - (rsp - 48#64 + 8 - BitVec.ofNat 64 8)).toNat = p.toNat - (rsp.toNat - 48) := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlow]; exact hle')), hlow]
      rw [hsub] at hp; omega
    · exfalso
      have hsub : (p - (rsp - 48#64 + 8 - BitVec.ofNat 64 8)).toNat =
          2 ^ 64 - (rsp.toNat - 48) + p.toNat := by
        rw [BitVec.toNat_sub, hlow]; omega
      rw [hsub] at hp; omega
  · intro ⟨h1, h2⟩
    have hsub : (p - (rsp - 48#64 + 8 - BitVec.ofNat 64 8)).toNat = p.toNat - (rsp.toNat - 48) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlow]; exact h1)), hlow]
    rw [hsub]; omega

/-! ### Caller Instruction Step Lemmas -/

private theorem step_sub_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i00 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i00 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp - 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.subResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i39 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i39 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_store_rsp0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i04 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp) (s.regs.get .rdi) 8 ∧
    s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i04 s =
      (s.writeMem .q (s.regs.get .rsp) (s.regs.get .rdi)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_store_rsp_disp (disp : Val) (src : GPR) (s : Cpu) (hlive : s.ms = none) :
    let ins : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src), 5⟩
    let s' := X86.step ins s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src), 5⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) (s.regs.get src)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  dsimp only; rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_load_rsp0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp) ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i21 s =
      (s.setReg .q .rdi (s.mem.readSize .q (s.regs.get .rsp))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem]
  rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_load_rsp_disp (dst : GPR) (disp : Val) (s : Cpu) (hlive : s.ms = none) :
    let ins : Instr := ⟨.mov .q (.reg dst) (.mem { base := some .rsp, disp := disp }), 5⟩
    let s' := X86.step ins s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsp + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.mem { base := some .rsp, disp := disp }), 5⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsp + disp))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem]
  dsimp only; rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_reg (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get dst = s.regs.get src ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      (s.setReg .q dst (s.getReg .q src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_xor_edx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  have heq : X86.step i15 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))
        s.undefBit.1 s.undefBit.2.flags)).setReg .d .rdx
        (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq, htr]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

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
  rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_test_rax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i1c s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    Cc.eval .ne s'.flags = decide (s.regs.get .rax ≠ 0#64) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i1c s =
      let res := Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.undefBit.2.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Cc.eval, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  cases h : (s.regs.get .rax == 0#64) <;> simp_all

private theorem step_jne (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (if Cc.eval .ne s.flags then s.rip + 2#64 + 0x18#64 else s.rip + 2#64) = true) :
    let s' := X86.step i1f s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs ∧
    s'.rip = (if Cc.eval .ne s.flags then s.rip + 2#64 + 0x18#64 else s.rip + 2#64) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcc : Cc.eval .ne s.flags = true
  · have hc' : canonical (s.rip + 2#64 + 0x18#64) = true := by simpa [hcc] using hcanon
    have heq : X86.step i1f s = s.setRip (s.rip + 2#64 + 0x18#64) := by
      simp [X86.step, hstop, Op.lockIllegal, hcc, Cpu.setRipChecked, hc', Cpu.setRip]
    rw [heq, hcc]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hf' : Cc.eval .ne s.flags = false := by cases h : Cc.eval .ne s.flags <;> simp_all
    have heq : X86.step i1f s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, hf', Cpu.setRip]
    rw [heq, hf']; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_dec_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i2a s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = s.regs.get .rsi - 1#64 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i2a s =
      ((s.setFlags (Flags.dec .q (s.getReg .q .rsi) s.flags)).setReg .q .rsi
        (Flags.subResult .q (s.getReg .q .rsi) 1#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [Flags.subResult, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i3d s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3d s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcanon, Cpu.setRip]
  rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_ret_any (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    (X86.step ⟨.ret, len⟩ s).ms = none := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcanon, hlive]

/-! ### Callee Generic Step & Trace/Simulation Lemmas -/

private theorem c_step_mov_imm (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.regs.get dst = v ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s =
      (s.setReg .q dst v).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]; refine ⟨hlive, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem mov_imm_cf (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    (X86.step ⟨.mov .q (.reg dst) (.imm v), len⟩ s).flags.cf = s.flags.cf := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg]

private theorem mov_reg_cf (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    (X86.step ⟨.mov .q (.reg dst) (.reg src), len⟩ s).flags.cf = s.flags.cf := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg]

private theorem c_step_mov_d_one (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.regs.get .rax = 1#64 ∧ (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d 1#64 = 1#64 := by decide
  have heq : X86.step ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩ s =
      (s.setReg .d .rax (Value.trunc .d 1#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq, htr]; refine ⟨hlive, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, Size.mask]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem c_step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.regs.get .rax = 0#64 ∧ (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  have heq : X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq, htr]; refine ⟨hlive, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem c_step_mul_dur (s : Cpu) (hlive : s.ms = none) :
    let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let lo := s.regs.get .rax
    let s' := X86.step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.cf = Value.mulOverflow .q lo a ∧
    s'.regs.get .rax = (Value.mulPair .q lo a).1 ∧
    s'.regs.get .rdx = (Value.mulPair .q lo a).2 ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s =
      let a := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
      let lo := s.regs.get .rax
      let pair := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s1 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s1.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
          s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s1.flags)).setMdPair .q pair.1 pair.2).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, getReg_q]
  rw [heq]; refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit, regs_set_ne _ .rdx .rax (by decide)]
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit]
  · intro g h1 h2; simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, Cpu.undefBit,
      regs_set_ne _ .rdx g h2.symm, regs_set_ne _ .rax g h1.symm]

private theorem c_step_add_mem (dst : GPR) (disp : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.mem.readSize .q (s.regs.get .rdi + disp)
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) ∧
    s'.regs.get dst = a + b ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (s.regs.get .rdi + disp)
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]; dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem c_step_add_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get dst
    let b := s.regs.get src
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + b.toNat) ∧
    s'.regs.get dst = a + b ∧ (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s =
      let a := s.getReg .q dst
      let b := s.getReg .q src
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]; dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem c_step_add_imm1 (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get .rsi
    let s' := X86.step ⟨.bin .add .q (.reg .rsi) (.imm 1#64), 4⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.cf = decide (2 ^ 64 ≤ a.toNat + 1) ∧
    s'.regs.get .rsi = a + 1#64 ∧ (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg .rsi) (.imm 1#64), 4⟩ s =
      let a := s.getReg .q .rsi
      ((s.setFlags (Flags.add .q a 1#64 s.flags)).setReg .q .rsi (Flags.addResult .q a 1#64)).setRip
        (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]; dsimp only
  simp only [Flags.addResult, Flags.add, Flags.addCF, uval_q, getReg_q, trunc_q]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem c_step_cmp_rr (dst src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < (s.regs.get src).toNat) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.reg src), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q dst) (s.getReg .q src) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setFlags]
  rw [heq]; simp only [Flags.sub, Flags.subCF, uval_q, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem c_step_jcc_b (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .b d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.regs = s.regs ∧ s'.flags.cf = s.flags.cf := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step ⟨.jcc .b d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq]; refine ⟨hlive, rfl, ?_, rfl, rfl⟩; rw [hcf]; rfl
  · have hf' : s.flags.cf = false := by cases h : s.flags.cf <;> simp_all
    have heq : X86.step ⟨.jcc .b d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hf', Cpu.setRip]
    rw [heq]; refine ⟨hlive, rfl, ?_, rfl, rfl⟩; rw [hf']; rfl

private theorem c_step_jcc_ae (d : Val) (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = false → canonical (s.rip + 2#64 + d) = true) :
    let s' := X86.step ⟨.jcc .ae d, 2⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf then s.rip + 2#64 + d else s.rip + 2#64) ∧
    s'.regs = s.regs ∧ s'.flags.cf = s.flags.cf := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = false
  · have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64 + d) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq]; refine ⟨hlive, rfl, ?_, rfl, rfl⟩; rw [hcf]; rfl
  · have htrue : s.flags.cf = true := by cases h : s.flags.cf <;> simp_all
    have heq : X86.step ⟨.jcc .ae d, 2⟩ s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, Op.lockIllegal, Cc.eval, htrue, Cpu.setRip]
    rw [heq]; refine ⟨hlive, rfl, ?_, rfl, rfl⟩; rw [htrue]; rfl

private theorem cInstrAt_cases {off : Nat} {ins : Instr} (h : cInstrAt off = some ins) :
    off = 0 ∨ off = 3 ∨ off = 6 ∨ off = 13 ∨ off = 15 ∨ off = 19 ∨ off = 21 ∨
    off = 28 ∨ off = 31 ∨ off = 34 ∨ off = 41 ∨ off = 43 ∨ off = 50 ∨ off = 53 ∨ off = 55 ∨
    off = 58 ∨ off = 60 ∨ off = 64 ∨ off = 66 ∨ off = 69 ∨ off = 76 ∨ off = 78 ∨ off = 82 ∨
    off = 84 ∨ off = 91 ∨ off = 94 ∨ off = 97 ∨ off = 104 ∨ off = 106 ∨ off = 113 ∨ off = 116 ∨
    off = 118 ∨ off = 123 ∨ off = 124 ∨ off = 126 := by
  have hlt : off < 127 := cInstrAt_lt h
  have hsome : (cInstrAt off).isSome = true := by rw [h]; rfl
  have hfin : ∀ k : Fin 127, (cInstrAt k.val).isSome = true →
      k.val = 0 ∨ k.val = 3 ∨ k.val = 6 ∨ k.val = 13 ∨ k.val = 15 ∨ k.val = 19 ∨ k.val = 21 ∨
      k.val = 28 ∨ k.val = 31 ∨ k.val = 34 ∨ k.val = 41 ∨ k.val = 43 ∨ k.val = 50 ∨ k.val = 53 ∨
      k.val = 55 ∨ k.val = 58 ∨ k.val = 60 ∨ k.val = 64 ∨ k.val = 66 ∨ k.val = 69 ∨ k.val = 76 ∨
      k.val = 78 ∨ k.val = 82 ∨ k.val = 84 ∨ k.val = 91 ∨ k.val = 94 ∨ k.val = 97 ∨ k.val = 104 ∨
      k.val = 106 ∨ k.val = 113 ∨ k.val = 116 ∨ k.val = 118 ∨ k.val = 123 ∨ k.val = 124 ∨ k.val = 126 := by
    decide
  exact hfin ⟨off, hlt⟩ hsome

private theorem accessOf_none_mov (sz : Size) (d v : Operand) (len : Nat) (s : Cpu)
    (hd : ∀ ea, d ≠ .mem ea) (hv : ∀ ea, v ≠ .mem ea) :
    accessOf ⟨.mov sz d v, len⟩ s = [] := by
  cases d <;> cases v <;> simp_all [accessOf, dataAccesses, operandAccess]

private theorem accessOf_none_bin (k : BinKind) (sz : Size) (d v : Operand) (len : Nat) (s : Cpu)
    (hd : ∀ ea, d ≠ .mem ea) (hv : ∀ ea, v ≠ .mem ea) :
    accessOf ⟨.bin k sz d v, len⟩ s = [] := by
  cases d <;> cases v <;> simp_all [accessOf, dataAccesses, operandAccess] <;> cases k <;> rfl

private theorem accessOf_none_jcc (cc : Cc) (d : Val) (s : Cpu) :
    accessOf ⟨.jcc cc d, 2⟩ s = [] := by
  simp [accessOf, dataAccesses]

private theorem accessOf_mul_dur (s : Cpu) :
    accessOf ⟨.muldiv .mul .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩ s =
      [⟨false, s.regs.get .rdi + 0x1a0#64, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem accessOf_add_mem (dst : GPR) (disp : Val) (len : Nat) (s : Cpu) :
    accessOf ⟨.bin .add .q (.reg dst) (.mem { base := some .rdi, disp := disp }), len⟩ s =
      [⟨false, s.regs.get .rdi + disp, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes]

private theorem within_store_of_disp {storeAddr : Val}
    (hfit : Fits storeAddr.toNat IsWithinSlotRange.STORE_FIXED)
    {disp : Val} (hdisp : disp = 0x1a0#64 ∨ disp = 0x10#64 ∨ disp = 0x280#64)
    {p : Lantern.Reference.Address} (hp : p ∈ DataAccess.addresses ⟨false, storeAddr + disp, 8⟩) :
    Within storeAddr.toNat IsWithinSlotRange.STORE_FIXED p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩
  unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG
    IsWithinSlotRange.CONFIG_SIZE at hfit
  unfold Within IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG
    IsWithinSlotRange.CONFIG_SIZE
  rcases hdisp with rfl | rfl | rfl <;> bv_omega

private theorem c_nonret_step_info {cBase storeAddr : Val} {off : Nat}
    {ins : Instr} (hcCan : ∀ k < 127, canonical (cBase + BitVec.ofNat 64 k) = true)
    (hin : cInstrAt off = some ins) (hnret : ins.op ≠ .ret)
    {s : Cpu} (hlive : s.ms = none)
    (hrip : s.rip = cBase + BitVec.ofNat 64 off)
    (hrdi : s.regs.get .rdi = storeAddr)
    (hfit : Fits storeAddr.toNat IsWithinSlotRange.STORE_FIXED) :
    isCall ins = false ∧
    isReturn ins = false ∧
    (X86.step ins s).ms = none ∧
    (X86.step ins s).mem = s.mem ∧
    (X86.step ins s).regs.get .rdi = storeAddr ∧
    (X86.step ins s).regs.get .rsp = s.regs.get .rsp ∧
    (∀ a ∈ accessOf ins s, a.write = false ∧
      ∀ p ∈ a.addresses, Within storeAddr.toNat IsWithinSlotRange.STORE_FIXED p) := by
  have h_add : ∀ k : Nat, s.rip + BitVec.ofNat 64 k = cBase + BitVec.ofNat 64 (off + k) := by
    intro k; rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases cInstrAt_cases hin with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
      h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
      h0 | h0 | h0 | h0 | h0 | h0 <;>
    subst h0 <;> simp only [cInstrAt, Lantern.X86_64.lantern_is_within_slot_range.instrAt,
      Option.some.injEq] at hin <;> subst hin
  · have hst := step_mov_reg .r9 .rdx 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := step_mov_reg .rax .rsi 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := c_step_mul_dur s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2.2 .rdi (by decide) (by decide), hrdi]
    · rw [hst.2.2.2.2.2.2 .rsp (by decide) (by decide)]
    · intro a ha; rw [accessOf_mul_dur, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun p hp => within_store_of_disp hfit (Or.inl rfl) (by simpa [hrdi] using hp)⟩
  · have hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 21 (by omega)
    have hst := c_step_jcc_b 6#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_add_mem .rax 0x10#64 4 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_add_mem, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun p hp => within_store_of_disp hfit (Or.inr (Or.inl rfl)) (by simpa [hrdi] using hp)⟩
  · have hcan : s.flags.cf = false → canonical (s.rip + 2#64 + 7#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 28 (by omega)
    have hst := c_step_jcc_ae 7#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_mov_imm .rax 0xffffffffffffffff#64 7 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 7 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := step_mov_reg .r8 .rax 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := step_mov_reg .rdx .rcx 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := c_step_add_mem .rdx 0x280#64 7 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_add_mem, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun p hp => within_store_of_disp hfit (Or.inr (Or.inr rfl)) (by simpa [hrdi] using hp)⟩
  · have hcan : s.flags.cf = false → canonical (s.rip + 2#64 + 7#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 50 (by omega)
    have hst := c_step_jcc_ae 7#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_mov_imm .rdx 0xffffffffffffffff#64 7 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 7 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := c_step_cmp_rr .rdx .r8 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2, hrdi]
    · rw [hst.2.2.2.2]
    · intro a ha; rw [accessOf_none_bin .cmp .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 0x45#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 124 (by omega)
    have hst := c_step_jcc_b 0x45#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_add_rr .rsi .r9 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_bin .add .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 0x3a#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 118 (by omega)
    have hst := c_step_jcc_b 0x3a#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_add_imm1 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_bin .add .q _ _ 4 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 0x34#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 118 (by omega)
    have hst := c_step_jcc_b 0x34#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := step_mov_reg .rax .rsi 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := c_step_mul_dur s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2.2 .rdi (by decide) (by decide), hrdi]
    · rw [hst.2.2.2.2.2.2 .rsp (by decide) (by decide)]
    · intro a ha; rw [accessOf_mul_dur, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun p hp => within_store_of_disp hfit (Or.inl rfl) (by simpa [hrdi] using hp)⟩
  · have hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 84 (by omega)
    have hst := c_step_jcc_b 6#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_add_mem .rax 0x10#64 4 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_add_mem, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun p hp => within_store_of_disp hfit (Or.inr (Or.inl rfl)) (by simpa [hrdi] using hp)⟩
  · have hcan : s.flags.cf = false → canonical (s.rip + 2#64 + 7#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 91 (by omega)
    have hst := c_step_jcc_ae 7#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_mov_imm .rax 0xffffffffffffffff#64 7 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 7 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := step_mov_reg .r8 .rax 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := step_mov_reg .rdx .r8 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := c_step_add_mem .rdx 0x280#64 7 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_add_mem, List.mem_singleton] at ha; subst ha
      exact ⟨rfl, fun p hp => within_store_of_disp hfit (Or.inr (Or.inr rfl)) (by simpa [hrdi] using hp)⟩
  · have hcan : s.flags.cf = false → canonical (s.rip + 2#64 + 7#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 113 (by omega)
    have hst := c_step_jcc_ae 7#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_mov_imm .rdx 0xffffffffffffffff#64 7 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .q _ _ 7 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hst := c_step_cmp_rr .rdx .rcx 3 s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2, hrdi]
    · rw [hst.2.2.2.2]
    · intro a ha; rw [accessOf_none_bin .cmp .q _ _ 3 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · have hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true := fun _ => by
      rw [h_add 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcCan 124 (by omega)
    have hst := c_step_jcc_b 6#64 s hlive hcan
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.1, hrdi]
    · rw [hst.2.2.2.1]
    · intro a ha; rw [accessOf_none_jcc] at ha; cases ha
  · have hst := c_step_mov_d_one s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_mov .d _ _ 5 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · exact absurd rfl hnret
  · have hst := c_step_xor_eax s hlive
    refine ⟨rfl, rfl, hst.1, hst.2.1, ?_, ?_, ?_⟩
    · rw [hst.2.2.2.2 .rdi (by decide), hrdi]
    · rw [hst.2.2.2.2 .rsp (by decide)]
    · intro a ha; rw [accessOf_none_bin .xor .d _ _ 2 s (by intro; simp) (by intro; simp)] at ha; cases ha
  · exact absurd rfl hnret

private theorem callee_trace_info
    {e : Contract.Env} {cBase storeAddr : Val}
    (_hb8 : 8 ≤ e.bound ∧ e.bound < 2 ^ 64)
    (hrsp_stack : ∀ s_init : Cpu, s_init.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 →
      ∀ j < 8, stack e (s_init.regs.get .rsp + BitVec.ofNat 64 j))
    (hfit : Fits storeAddr.toNat IsWithinSlotRange.STORE_FIXED)
    (hcCan : ∀ k < 127, canonical (cBase + BitVec.ofNat 64 k) = true)
    {s f : Cpu} {tr : List (Val × Instr)}
    (hlive : s.ms = none)
    (hrdi : s.regs.get .rdi = storeAddr)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp - 48#64)
    (hrsp_can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (fetchAt cBytes cInstrAt cBase) s tr f)
    (hcl : closes 0 tr = true) :
    f.ms = none ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
    calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ p ∈ dataBytes e false (observe s (tr.map Prod.snd)),
      Within storeAddr.toNat IsWithinSlotRange.STORE_FIXED p) ∧
    dataBytes e true (observe s (tr.map Prod.snd)) = [] := by
  induction hrun with
  | nil _ => simp [closes] at hcl
  | step hlive_s hf hrest ih =>
    rename_i s_cur ins_cur tr_rest hrest_run
    unfold fetchAt at hf; dsimp only at hf
    cases hin : cInstrAt (s_cur.rip - cBase).toNat with
    | none => rw [hin] at hf; cases hf
    | some ins' =>
      rw [hin] at hf; dsimp only at hf
      split at hf
      · have hinj : ins' = ins_cur := Option.some.inj hf
        subst hinj
        have hrip_eq : s_cur.rip = cBase + BitVec.ofNat 64 (s_cur.rip - cBase).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
        by_cases hret : ins'.op = .ret
        · have hret_true : isReturn ins' = true := by simp [isReturn, hret]
          have htr_nil : tr_rest = [] := by
            unfold closes at hcl; simp [hret_true] at hcl; exact hcl
          subst htr_nil
          cases hrest
          cases ins' with
          | mk op len =>
          dsimp at hret; subst hret
          have hst : (X86.step ⟨.ret, len⟩ s_cur).ms = none :=
            step_ret_any len s_cur hlive_s hrsp_can
          have hobs_eq : observe s_cur [⟨.ret, len⟩] = [(s_cur, ⟨.ret, len⟩)] := rfl
          have hacc : accessOf ⟨.ret, len⟩ s_cur = [⟨false, s_cur.regs.get .rsp, 8⟩] := by
            simp [accessOf, dataAccesses]
          refine ⟨hst, ?_, ?_, ?_, ?_⟩
          · intro x hx; simp [observe] at hx; rw [hx]
          · have hnc : isCall ⟨.ret, len⟩ = false := by simp [isCall]
            rw [List.map_singleton, hobs_eq, calls, List.filterMap_cons,
              callName_none_of_not_call _ _ _ hnc]; rfl
          · intro p hp
            exfalso
            rw [List.map_singleton, hobs_eq] at hp
            simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
            rw [hacc] at hp
            simp only [List.filter_cons, beq_self_eq_true, List.filter_nil,
              List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
            rcases hp with ⟨hp_addr, hp_ns, _⟩
            change p ∈ (List.range 8).map (fun i => s_cur.regs.get .rsp + BitVec.ofNat 64 i) at hp_addr
            simp only [List.mem_map, List.mem_range] at hp_addr
            rcases hp_addr with ⟨j, hj, rfl⟩
            exact hp_ns (hrsp_stack s_cur hrsp j hj)
          · rw [List.map_singleton, hobs_eq]
            simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [hacc]; simp
        · have hinfo := c_nonret_step_info hcCan hin hret hlive_s hrip_eq hrdi hfit
          have hcl_rest : closes 0 tr_rest = true := by
            unfold closes at hcl
            simpa [hinfo.1, hinfo.2.1] using hcl
          have hrsp_next : (X86.step ins' s_cur).regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
            rw [hinfo.2.2.2.2.2.1, hrsp]
          have hcan_next : canonical ((X86.step ins' s_cur).mem.readSize .q
              ((X86.step ins' s_cur).regs.get .rsp)) = true := by
            rw [hinfo.2.2.2.1, hinfo.2.2.2.2.2.1]; exact hrsp_can
          obtain ⟨hf_live, hobs_rsp, hcalls_rest, hreads_rest, hwrites_rest⟩ :=
            ih hinfo.2.2.1 hinfo.2.2.2.2.1 hrsp_next hcan_next hcl_rest
          have hobs_cons : observe s_cur (ins' :: tr_rest.map Prod.snd) =
              (s_cur, ins') :: observe (X86.step ins' s_cur) (tr_rest.map Prod.snd) := rfl
          refine ⟨hf_live, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rw [List.map_cons, hobs_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · rfl
            · exact (hobs_rsp x hx).trans hinfo.2.2.2.2.2.1
          · rw [List.map_cons, hobs_cons, calls, List.filterMap_cons,
              callName_none_of_not_call _ _ _ hinfo.1]
            exact hcalls_rest
          · intro p hp
            rw [List.map_cons, hobs_cons] at hp
            change p ∈ dataBytes e false ([(s_cur, ins')] ++ observe (X86.step ins' s_cur) (tr_rest.map Prod.snd)) at hp
            rw [dataBytes_append e false [(s_cur, ins')] _] at hp
            rw [List.mem_append] at hp
            rcases hp with hp | hp
            · simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.mem_filter, List.mem_flatMap] at hp
              rcases hp with ⟨⟨a, ha, hp_a⟩, _⟩
              exact (hinfo.2.2.2.2.2.2 a ha.1).2 p hp_a
            · exact hreads_rest p hp
          · rw [List.map_cons, hobs_cons]
            change dataBytes e true ([(s_cur, ins')] ++ observe (X86.step ins' s_cur) (tr_rest.map Prod.snd)) = []
            rw [dataBytes_append e true [(s_cur, ins')] _, hwrites_rest, List.append_nil]
            rw [dataBytes, List.filter_eq_nil_iff]
            intro p hp
            exfalso
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
            rcases hp with ⟨a, ⟨ha, hwa⟩, _⟩
            have hwf := (hinfo.2.2.2.2.2.2 a ha).1
            rw [hwf] at hwa; cases hwa
      · cases hf

private structure CalleeSim (cBase₁ cBase₂ storeAddr : Val) (off : Nat) (s₁ s₂ : Cpu) : Prop where
  hlt : off < 127
  rip1 : s₁.rip = cBase₁ + BitVec.ofNat 64 off
  rip2 : s₂.rip = cBase₂ + BitVec.ofNat 64 off
  live1 : s₁.ms = none
  live2 : s₂.ms = none
  rdi1 : s₁.regs.get .rdi = storeAddr
  rdi2 : s₂.regs.get .rdi = storeAddr
  rsi_eq : s₁.regs.get .rsi = s₂.regs.get .rsi
  rdx_eq : s₁.regs.get .rdx = s₂.regs.get .rdx
  rcx_eq : s₁.regs.get .rcx = s₂.regs.get .rcx
  rsp_eq : s₁.regs.get .rsp = s₂.regs.get .rsp
  r9_eq : 3 ≤ off → s₁.regs.get .r9 = s₂.regs.get .r9
  rax_eq : 6 ≤ off → s₁.regs.get .rax = s₂.regs.get .rax
  cf_eq : 13 ≤ off ∧ off < 118 → s₁.flags.cf = s₂.flags.cf
  r8_eq : 31 ≤ off → s₁.regs.get .r8 = s₂.regs.get .r8
  mem_eq : ∀ p, Within storeAddr.toNat IsWithinSlotRange.STORE_FIXED p → s₁.mem.read p = s₂.mem.read p

private theorem readSize_q_store_eq {storeAddr : Val}
    (hfit : Fits storeAddr.toNat IsWithinSlotRange.STORE_FIXED)
    {s₁ s₂ : Cpu} (hm : ∀ p, Within storeAddr.toNat IsWithinSlotRange.STORE_FIXED p → s₁.mem.read p = s₂.mem.read p)
    {disp : Val} (hdisp : disp = 0x1a0#64 ∨ disp = 0x10#64 ∨ disp = 0x280#64) :
    s₁.mem.readSize .q (storeAddr + disp) = s₂.mem.readSize .q (storeAddr + disp) := by
  apply readSize_q_eq_of_bytes
  intro j hj
  apply hm
  exact within_store_of_disp hfit hdisp (by
    simp only [DataAccess.addresses, List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩)

private theorem cInstrAt_sim_step {cBase₁ cBase₂ storeAddr : Val}
    (hc1 : ∀ k < 127, canonical (cBase₁ + BitVec.ofNat 64 k) = true)
    (hc2 : ∀ k < 127, canonical (cBase₂ + BitVec.ofNat 64 k) = true)
    (hfit : Fits storeAddr.toNat IsWithinSlotRange.STORE_FIXED)
    {off : Nat} {s₁ s₂ : Cpu} (hsim : CalleeSim cBase₁ cBase₂ storeAddr off s₁ s₂)
    {ins : Instr} (hin : cInstrAt off = some ins) (hnret : ins.op ≠ .ret) :
    (∃ off', CalleeSim cBase₁ cBase₂ storeAddr off' (X86.step ins s₁) (X86.step ins s₂)) ∧
    accessOf ins s₁ = accessOf ins s₂ := by
  rcases hsim with ⟨hlt, hrip1, hrip2, hlive1, hlive2, hrdi1, hrdi2, hrsi, hrdx, hrcx, hrsp,
    hr9, hrax, hcf, hr8, hmem⟩
  have h_add1 : ∀ k : Nat, s₁.rip + BitVec.ofNat 64 k = cBase₁ + BitVec.ofNat 64 (off + k) := fun k => by
    rw [hrip1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have h_add2 : ∀ k : Nat, s₂.rip + BitVec.ofNat 64 k = cBase₂ + BitVec.ofNat 64 (off + k) := fun k => by
    rw [hrip2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm_eq_disp : ∀ disp, (disp = 0x1a0#64 ∨ disp = 0x10#64 ∨ disp = 0x280#64) →
      s₁.mem.readSize .q (storeAddr + disp) = s₂.mem.readSize .q (storeAddr + disp) :=
    fun disp hd => readSize_q_store_eq hfit hmem hd
  rcases cInstrAt_cases hin with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
      h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 |
      h0 | h0 | h0 | h0 | h0 | h0 <;>
    subst h0 <;> simp only [cInstrAt, Lantern.X86_64.lantern_is_within_slot_range.instrAt,
      Option.some.injEq] at hin <;> subst hin
  · -- 0: mov r9, rdx -> 3
    have h1 := step_mov_reg .r9 .rdx 3 s₁ hlive1
    have h2 := step_mov_reg .r9 .rdx 3 s₂ hlive2
    refine ⟨⟨3, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrdx],
      fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 3: mov rax, rsi -> 6
    have h1 := step_mov_reg .rax .rsi 3 s₁ hlive1
    have h2 := step_mov_reg .rax .rsi 3 s₂ hlive2
    refine ⟨⟨6, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrsi],
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 6: mul [rdi + 0x1a0] -> 13
    have h1 := c_step_mul_dur s₁ hlive1
    have h2 := c_step_mul_dur s₂ hlive2
    have hmem_a : s₁.mem.readSize .q (s₁.regs.get .rdi + 0x1a0#64) =
        s₂.mem.readSize .q (s₂.regs.get .rdi + 0x1a0#64) := by
      rw [hrdi1, hrdi2]; exact hm_eq_disp _ (Or.inl rfl)
    have hrax6 := hrax (by omega)
    refine ⟨⟨13, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2.2 .rdi (by decide) (by decide), hrdi1],
      by rw [h2.2.2.2.2.2.2 .rdi (by decide) (by decide), hrdi2],
      by rw [h1.2.2.2.2.2.2 .rsi (by decide) (by decide), h2.2.2.2.2.2.2 .rsi (by decide) (by decide), hrsi],
      by rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hmem_a, hrax6],
      by rw [h1.2.2.2.2.2.2 .rcx (by decide) (by decide), h2.2.2.2.2.2.2 .rcx (by decide) (by decide), hrcx],
      by rw [h1.2.2.2.2.2.2 .rsp (by decide) (by decide), h2.2.2.2.2.2.2 .rsp (by decide) (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2.2 .r9 (by decide) (by decide), h2.2.2.2.2.2.2 .r9 (by decide) (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hmem_a, hrax6],
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hmem_a, hrax6],
      fun h => absurd h (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_mul_dur, accessOf_mul_dur, hrdi1, hrdi2]⟩
  · -- 13: jcc .b 6 -> 21 or 15
    have h1 := c_step_jcc_b 6#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 21 (by omega))
    have h2 := c_step_jcc_b 6#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 21 (by omega))
    have hcf13 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = true
    · have hcfv2 : s₂.flags.cf = true := hcf13.symm.trans hcfv
      refine ⟨⟨21, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf13],
        fun h => absurd h (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = false := Bool.eq_false_iff.mpr hcfv
      have hcfv2 : s₂.flags.cf = false := hcf13.symm.trans hcfv'
      refine ⟨⟨15, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf13],
        fun h => absurd h (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 15: add rax, [rdi + 0x10] -> 19
    have h1 := c_step_add_mem .rax 0x10#64 4 s₁ hlive1
    have h2 := c_step_add_mem .rax 0x10#64 4 s₂ hlive2
    have hmem_a : s₁.mem.readSize .q (s₁.regs.get .rdi + 0x10#64) =
        s₂.mem.readSize .q (s₂.regs.get .rdi + 0x10#64) := by
      rw [hrdi1, hrdi2]; exact hm_eq_disp _ (Or.inr (Or.inl rfl))
    have hrax15 := hrax (by omega)
    refine ⟨⟨19, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrax15, hmem_a],
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrax15, hmem_a],
      fun h => absurd h (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_add_mem, accessOf_add_mem, hrdi1, hrdi2]⟩
  · -- 19: jcc .ae 7 -> 28 or 21
    have h1 := c_step_jcc_ae 7#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 28 (by omega))
    have h2 := c_step_jcc_ae 7#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 28 (by omega))
    have hcf19 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = false
    · have hcfv2 : s₂.flags.cf = false := hcf19.symm.trans hcfv
      refine ⟨⟨28, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf19],
        fun h => absurd h (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = true := by cases h : s₁.flags.cf <;> simp_all
      have hcfv2 : s₂.flags.cf = true := hcf19.symm.trans hcfv'
      refine ⟨⟨21, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf19],
        fun h => absurd h (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 21: mov rax, -1 -> 28
    have h1 := c_step_mov_imm .rax 0xffffffffffffffff#64 7 s₁ hlive1
    have h2 := c_step_mov_imm .rax 0xffffffffffffffff#64 7 s₂ hlive2
    refine ⟨⟨28, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2 .rsi (by decide), h2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2 .rdx (by decide), h2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2 .rcx (by decide), h2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2 .rsp (by decide), h2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2 .r9 (by decide), h2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1],
      fun _ => by rw [mov_imm_cf _ _ _ s₁ hlive1, mov_imm_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun h => absurd h (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 7 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 7 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 28: mov r8, rax -> 31
    have h1 := step_mov_reg .r8 .rax 3 s₁ hlive1
    have h2 := step_mov_reg .r8 .rax 3 s₂ hlive2
    have hrax28 := hrax (by omega)
    refine ⟨⟨31, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax28,
      fun _ => by rw [mov_reg_cf _ _ _ s₁ hlive1, mov_reg_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrax28],
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 31: mov rdx, rcx -> 34
    have h1 := step_mov_reg .rdx .rcx 3 s₁ hlive1
    have h2 := step_mov_reg .rdx .rcx 3 s₂ hlive2
    refine ⟨⟨34, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrcx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [mov_reg_cf _ _ _ s₁ hlive1, mov_reg_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 34: add rdx, [rdi + 0x280] -> 41
    have h1 := c_step_add_mem .rdx 0x280#64 7 s₁ hlive1
    have h2 := c_step_add_mem .rdx 0x280#64 7 s₂ hlive2
    have hmem_a : s₁.mem.readSize .q (s₁.regs.get .rdi + 0x280#64) =
        s₂.mem.readSize .q (s₂.regs.get .rdi + 0x280#64) := by
      rw [hrdi1, hrdi2]; exact hm_eq_disp _ (Or.inr (Or.inr rfl))
    refine ⟨⟨41, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrdx, hmem_a],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx, hmem_a],
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_add_mem, accessOf_add_mem, hrdi1, hrdi2]⟩
  · -- 41: jcc .ae 7 -> 50 or 43
    have h1 := c_step_jcc_ae 7#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 50 (by omega))
    have h2 := c_step_jcc_ae 7#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 50 (by omega))
    have hcf41 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = false
    · have hcfv2 : s₂.flags.cf = false := hcf41.symm.trans hcfv
      refine ⟨⟨50, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf41],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = true := by cases h : s₁.flags.cf <;> simp_all
      have hcfv2 : s₂.flags.cf = true := hcf41.symm.trans hcfv'
      refine ⟨⟨43, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf41],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 43: mov rdx, -1 -> 50
    have h1 := c_step_mov_imm .rdx 0xffffffffffffffff#64 7 s₁ hlive1
    have h2 := c_step_mov_imm .rdx 0xffffffffffffffff#64 7 s₂ hlive2
    refine ⟨⟨50, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2 .rsi (by decide), h2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.1, h2.2.2.2.1],
      by rw [h1.2.2.2.2 .rcx (by decide), h2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2 .rsp (by decide), h2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2 .r9 (by decide), h2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2 .rax (by decide), h2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [mov_imm_cf _ _ _ s₁ hlive1, mov_imm_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2 .r8 (by decide), h2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 7 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 7 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 50: cmp rdx, r8 -> 53
    have h1 := c_step_cmp_rr .rdx .r8 3 s₁ hlive1
    have h2 := c_step_cmp_rr .rdx .r8 3 s₂ hlive2
    have hr8_50 := hr8 (by omega)
    refine ⟨⟨53, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2, hrdi1], by rw [h2.2.2.2.2, hrdi2],
      by rw [h1.2.2.2.2, h2.2.2.2.2, hrsi], by rw [h1.2.2.2.2, h2.2.2.2.2, hrdx],
      by rw [h1.2.2.2.2, h2.2.2.2.2, hrcx], by rw [h1.2.2.2.2, h2.2.2.2.2, hrsp],
      fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2]; exact hrax (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx, hr8_50],
      fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2]; exact hr8_50,
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_bin .cmp .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_bin .cmp .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 53: jcc .b 0x45 -> 124 or 55
    have h1 := c_step_jcc_b 0x45#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 124 (by omega))
    have h2 := c_step_jcc_b 0x45#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 124 (by omega))
    have hcf53 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = true
    · have hcfv2 : s₂.flags.cf = true := hcf53.symm.trans hcfv
      refine ⟨⟨124, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = false := Bool.eq_false_iff.mpr hcfv
      have hcfv2 : s₂.flags.cf = false := hcf53.symm.trans hcfv'
      refine ⟨⟨55, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf53],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 55: add rsi, r9 -> 58
    have h1 := c_step_add_rr .rsi .r9 3 s₁ hlive1
    have h2 := c_step_add_rr .rsi .r9 3 s₂ hlive2
    have hr9_55 := hr9 (by omega)
    refine ⟨⟨58, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrsi, hr9_55],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9_55,
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi, hr9_55],
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_bin .add .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_bin .add .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 58: jcc .b 0x3a -> 118 or 60
    have h1 := c_step_jcc_b 0x3a#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 118 (by omega))
    have h2 := c_step_jcc_b 0x3a#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 118 (by omega))
    have hcf58 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = true
    · have hcfv2 : s₂.flags.cf = true := hcf58.symm.trans hcfv
      refine ⟨⟨118, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = false := Bool.eq_false_iff.mpr hcfv
      have hcfv2 : s₂.flags.cf = false := hcf58.symm.trans hcfv'
      refine ⟨⟨60, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf58],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 60: add rsi, 1 -> 64
    have h1 := c_step_add_imm1 s₁ hlive1
    have h2 := c_step_add_imm1 s₂ hlive2
    refine ⟨⟨64, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi],
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_bin .add .q _ _ 4 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_bin .add .q _ _ 4 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 64: jcc .b 0x34 -> 118 or 66
    have h1 := c_step_jcc_b 0x34#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 118 (by omega))
    have h2 := c_step_jcc_b 0x34#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 118 (by omega))
    have hcf64 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = true
    · have hcfv2 : s₂.flags.cf = true := hcf64.symm.trans hcfv
      refine ⟨⟨118, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = false := Bool.eq_false_iff.mpr hcfv
      have hcfv2 : s₂.flags.cf = false := hcf64.symm.trans hcfv'
      refine ⟨⟨66, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf64],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 66: mov rax, rsi -> 69
    have h1 := step_mov_reg .rax .rsi 3 s₁ hlive1
    have h2 := step_mov_reg .rax .rsi 3 s₂ hlive2
    refine ⟨⟨69, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrsi],
      fun _ => by rw [mov_reg_cf _ _ _ s₁ hlive1, mov_reg_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 69: mul [rdi + 0x1a0] -> 76
    have h1 := c_step_mul_dur s₁ hlive1
    have h2 := c_step_mul_dur s₂ hlive2
    have hmem_a : s₁.mem.readSize .q (s₁.regs.get .rdi + 0x1a0#64) =
        s₂.mem.readSize .q (s₂.regs.get .rdi + 0x1a0#64) := by
      rw [hrdi1, hrdi2]; exact hm_eq_disp _ (Or.inl rfl)
    have hrax69 := hrax (by omega)
    refine ⟨⟨76, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2.2 .rdi (by decide) (by decide), hrdi1],
      by rw [h2.2.2.2.2.2.2 .rdi (by decide) (by decide), hrdi2],
      by rw [h1.2.2.2.2.2.2 .rsi (by decide) (by decide), h2.2.2.2.2.2.2 .rsi (by decide) (by decide), hrsi],
      by rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, hmem_a, hrax69],
      by rw [h1.2.2.2.2.2.2 .rcx (by decide) (by decide), h2.2.2.2.2.2.2 .rcx (by decide) (by decide), hrcx],
      by rw [h1.2.2.2.2.2.2 .rsp (by decide) (by decide), h2.2.2.2.2.2.2 .rsp (by decide) (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2.2 .r9 (by decide) (by decide), h2.2.2.2.2.2.2 .r9 (by decide) (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hmem_a, hrax69],
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hmem_a, hrax69],
      fun _ => by rw [h1.2.2.2.2.2.2 .r8 (by decide) (by decide), h2.2.2.2.2.2.2 .r8 (by decide) (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_mul_dur, accessOf_mul_dur, hrdi1, hrdi2]⟩
  · -- 76: jcc .b 6 -> 84 or 78
    have h1 := c_step_jcc_b 6#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 84 (by omega))
    have h2 := c_step_jcc_b 6#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 84 (by omega))
    have hcf76 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = true
    · have hcfv2 : s₂.flags.cf = true := hcf76.symm.trans hcfv
      refine ⟨⟨84, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf76],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = false := Bool.eq_false_iff.mpr hcfv
      have hcfv2 : s₂.flags.cf = false := hcf76.symm.trans hcfv'
      refine ⟨⟨78, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf76],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 78: add rax, [rdi + 0x10] -> 82
    have h1 := c_step_add_mem .rax 0x10#64 4 s₁ hlive1
    have h2 := c_step_add_mem .rax 0x10#64 4 s₂ hlive2
    have hmem_a : s₁.mem.readSize .q (s₁.regs.get .rdi + 0x10#64) =
        s₂.mem.readSize .q (s₂.regs.get .rdi + 0x10#64) := by
      rw [hrdi1, hrdi2]; exact hm_eq_disp _ (Or.inr (Or.inl rfl))
    have hrax78 := hrax (by omega)
    refine ⟨⟨82, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrax78, hmem_a],
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrax78, hmem_a],
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_add_mem, accessOf_add_mem, hrdi1, hrdi2]⟩
  · -- 82: jcc .ae 7 -> 91 or 84
    have h1 := c_step_jcc_ae 7#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 91 (by omega))
    have h2 := c_step_jcc_ae 7#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 91 (by omega))
    have hcf82 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = false
    · have hcfv2 : s₂.flags.cf = false := hcf82.symm.trans hcfv
      refine ⟨⟨91, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf82],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = true := by cases h : s₁.flags.cf <;> simp_all
      have hcfv2 : s₂.flags.cf = true := hcf82.symm.trans hcfv'
      refine ⟨⟨84, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf82],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 84: mov rax, -1 -> 91
    have h1 := c_step_mov_imm .rax 0xffffffffffffffff#64 7 s₁ hlive1
    have h2 := c_step_mov_imm .rax 0xffffffffffffffff#64 7 s₂ hlive2
    refine ⟨⟨91, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2 .rsi (by decide), h2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2 .rdx (by decide), h2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2 .rcx (by decide), h2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2 .rsp (by decide), h2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2 .r9 (by decide), h2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1],
      fun _ => by rw [mov_imm_cf _ _ _ s₁ hlive1, mov_imm_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2 .r8 (by decide), h2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 7 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 7 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 91: mov r8, rax -> 94
    have h1 := step_mov_reg .r8 .rax 3 s₁ hlive1
    have h2 := step_mov_reg .r8 .rax 3 s₂ hlive2
    have hrax91 := hrax (by omega)
    refine ⟨⟨94, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.2 .rdx (by decide), h2.2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax91,
      fun _ => by rw [mov_reg_cf _ _ _ s₁ hlive1, mov_reg_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrax91],
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 94: mov rdx, r8 -> 97
    have h1 := step_mov_reg .rdx .r8 3 s₁ hlive1
    have h2 := step_mov_reg .rdx .r8 3 s₂ hlive2
    have hr8_94 := hr8 (by omega)
    refine ⟨⟨97, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hr8_94],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [mov_reg_cf _ _ _ s₁ hlive1, mov_reg_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8_94,
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 97: add rdx, [rdi + 0x280] -> 104
    have h1 := c_step_add_mem .rdx 0x280#64 7 s₁ hlive1
    have h2 := c_step_add_mem .rdx 0x280#64 7 s₂ hlive2
    have hmem_a : s₁.mem.readSize .q (s₁.regs.get .rdi + 0x280#64) =
        s₂.mem.readSize .q (s₂.regs.get .rdi + 0x280#64) := by
      rw [hrdi1, hrdi2]; exact hm_eq_disp _ (Or.inr (Or.inr rfl))
    refine ⟨⟨104, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2.2 .rsi (by decide), h2.2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2.1, h2.2.2.2.2.1, hrdx, hmem_a],
      by rw [h1.2.2.2.2.2 .rcx (by decide), h2.2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2.2 .rsp (by decide), h2.2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2.2 .r9 (by decide), h2.2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2.2 .rax (by decide), h2.2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx, hmem_a],
      fun _ => by rw [h1.2.2.2.2.2 .r8 (by decide), h2.2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_add_mem, accessOf_add_mem, hrdi1, hrdi2]⟩
  · -- 104: jcc .ae 7 -> 113 or 106
    have h1 := c_step_jcc_ae 7#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 113 (by omega))
    have h2 := c_step_jcc_ae 7#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 113 (by omega))
    have hcf104 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = false
    · have hcfv2 : s₂.flags.cf = false := hcf104.symm.trans hcfv
      refine ⟨⟨113, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf104],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = true := by cases h : s₁.flags.cf <;> simp_all
      have hcfv2 : s₂.flags.cf = true := hcf104.symm.trans hcfv'
      refine ⟨⟨106, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2, hcf104],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 106: mov rdx, -1 -> 113
    have h1 := c_step_mov_imm .rdx 0xffffffffffffffff#64 7 s₁ hlive1
    have h2 := c_step_mov_imm .rdx 0xffffffffffffffff#64 7 s₂ hlive2
    refine ⟨⟨113, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2 .rsi (by decide), h2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.1, h2.2.2.2.1],
      by rw [h1.2.2.2.2 .rcx (by decide), h2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2 .rsp (by decide), h2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2 .r9 (by decide), h2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2 .rax (by decide), h2.2.2.2.2 .rax (by decide)]; exact hrax (by omega),
      fun _ => by rw [mov_imm_cf _ _ _ s₁ hlive1, mov_imm_cf _ _ _ s₂ hlive2]; exact hcf ⟨by omega, by omega⟩,
      fun _ => by rw [h1.2.2.2.2 .r8 (by decide), h2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .q _ _ 7 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .q _ _ 7 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 113: cmp rdx, rcx -> 116
    have h1 := c_step_cmp_rr .rdx .rcx 3 s₁ hlive1
    have h2 := c_step_cmp_rr .rdx .rcx 3 s₂ hlive2
    refine ⟨⟨116, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2, hrdi1], by rw [h2.2.2.2.2, hrdi2],
      by rw [h1.2.2.2.2, h2.2.2.2.2, hrsi], by rw [h1.2.2.2.2, h2.2.2.2.2, hrdx],
      by rw [h1.2.2.2.2, h2.2.2.2.2, hrcx], by rw [h1.2.2.2.2, h2.2.2.2.2, hrsp],
      fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2]; exact hrax (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx, hrcx],
      fun _ => by rw [h1.2.2.2.2, h2.2.2.2.2]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_bin .cmp .q _ _ 3 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_bin .cmp .q _ _ 3 s₂ (by intro; simp) (by intro; simp)]⟩
  · -- 116: jcc .b 6 -> 124 or 118
    have h1 := c_step_jcc_b 6#64 s₁ hlive1 (fun _ => by rw [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc1 124 (by omega))
    have h2 := c_step_jcc_b 6#64 s₂ hlive2 (fun _ => by rw [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc2 124 (by omega))
    have hcf116 := hcf ⟨by omega, by omega⟩
    by_cases hcfv : s₁.flags.cf = true
    · have hcfv2 : s₂.flags.cf = true := hcf116.symm.trans hcfv
      refine ⟨⟨124, ⟨by omega, by rw [h1.2.2.1, hcfv]; simp [h_add1 2, BitVec.add_assoc, ← BitVec.ofNat_add],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2, BitVec.add_assoc, ← BitVec.ofNat_add], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
    · have hcfv' : s₁.flags.cf = false := Bool.eq_false_iff.mpr hcfv
      have hcfv2 : s₂.flags.cf = false := hcf116.symm.trans hcfv'
      refine ⟨⟨118, ⟨by omega, by rw [h1.2.2.1, hcfv']; simp [h_add1 2],
        by rw [h2.2.2.1, hcfv2]; simp [h_add2 2], h1.1, h2.1,
        by rw [h1.2.2.2.1, hrdi1], by rw [h2.2.2.2.1, hrdi2],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrsi], by rw [h1.2.2.2.1, h2.2.2.2.1, hrdx],
        by rw [h1.2.2.2.1, h2.2.2.2.1, hrcx], by rw [h1.2.2.2.1, h2.2.2.2.1, hrsp],
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr9 (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hrax (by omega),
        fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
        fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1]; exact hr8 (by omega),
        fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
        by rw [accessOf_none_jcc, accessOf_none_jcc]⟩
  · -- 118: mov eax, 1 -> 123
    have h1 := c_step_mov_d_one s₁ hlive1
    have h2 := c_step_mov_d_one s₂ hlive2
    refine ⟨⟨123, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2 .rsi (by decide), h2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2 .rdx (by decide), h2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2 .rcx (by decide), h2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2 .rsp (by decide), h2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2 .r9 (by decide), h2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1],
      fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
      fun _ => by rw [h1.2.2.2.2 .r8 (by decide), h2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_mov .d _ _ 5 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_mov .d _ _ 5 s₂ (by intro; simp) (by intro; simp)]⟩
  · exact absurd rfl hnret
  · -- 124: xor eax, eax -> 126
    have h1 := c_step_xor_eax s₁ hlive1
    have h2 := c_step_xor_eax s₂ hlive2
    refine ⟨⟨126, ⟨by omega, by rw [h1.2.2.1, h_add1], by rw [h2.2.2.1, h_add2], h1.1, h2.1,
      by rw [h1.2.2.2.2 .rdi (by decide), hrdi1], by rw [h2.2.2.2.2 .rdi (by decide), hrdi2],
      by rw [h1.2.2.2.2 .rsi (by decide), h2.2.2.2.2 .rsi (by decide), hrsi],
      by rw [h1.2.2.2.2 .rdx (by decide), h2.2.2.2.2 .rdx (by decide), hrdx],
      by rw [h1.2.2.2.2 .rcx (by decide), h2.2.2.2.2 .rcx (by decide), hrcx],
      by rw [h1.2.2.2.2 .rsp (by decide), h2.2.2.2.2 .rsp (by decide), hrsp],
      fun _ => by rw [h1.2.2.2.2 .r9 (by decide), h2.2.2.2.2 .r9 (by decide)]; exact hr9 (by omega),
      fun _ => by rw [h1.2.2.2.1, h2.2.2.2.1],
      fun ⟨_, hlt'⟩ => absurd hlt' (by omega),
      fun _ => by rw [h1.2.2.2.2 .r8 (by decide), h2.2.2.2.2 .r8 (by decide)]; exact hr8 (by omega),
      fun p hp => by rw [h1.2.1, h2.2.1]; exact hmem p hp⟩⟩,
      by rw [accessOf_none_bin .xor .d _ _ 2 s₁ (by intro; simp) (by intro; simp),
             accessOf_none_bin .xor .d _ _ 2 s₂ (by intro; simp) (by intro; simp)]⟩
  · exact absurd rfl hnret

private theorem callee_sim_obs_eq {cBase₁ cBase₂ storeAddr : Val}
    (hfit : Fits storeAddr.toNat IsWithinSlotRange.STORE_FIXED) :
    ∀ {off : Nat} {s₁ s₂ f₁ f₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)},
      bytesLoaded cBytes cBase₁ s₁.mem →
      bytesLoaded cBytes cBase₂ s₂.mem →
      CalleeSim cBase₁ cBase₂ storeAddr off s₁ s₂ →
      Run (fetchAt cBytes cInstrAt cBase₁) s₁ tr₁ f₁ → closes 0 tr₁ = true →
      Run (fetchAt cBytes cInstrAt cBase₂) s₂ tr₂ f₂ → closes 0 tr₂ = true →
      accessList (observe s₁ (tr₁.map Prod.snd)) = accessList (observe s₂ (tr₂.map Prod.snd)) ∧
      tr₁.length = tr₂.length := by
  intro off s₁ s₂ f₁ f₂ tr₁ tr₂ hl1 hl2 hsim hr1 hcl1 hr2 hcl2
  induction hr1 generalizing off s₂ tr₂ with
  | nil _ => simp [closes] at hcl1
  | step hlive1 hf1 hrest1 ih =>
    rename_i s1' ins1 tr1_rest _
    cases hr2 with
    | nil _ => simp [closes] at hcl2
    | step hlive2 hf2 hrest2 =>
      rename_i ins2 tr2_rest
      have hoff1 : (s1'.rip - cBase₁).toNat = off := by
        have hlt := hsim.hlt
        rw [hsim.rip1, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have hoff2 : (s₂.rip - cBase₂).toNat = off := by
        have hlt := hsim.hlt
        rw [hsim.rip2, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have hin1 : cInstrAt off = some ins1 := by
        unfold fetchAt at hf1; dsimp only at hf1
        rw [hoff1] at hf1
        cases hc : cInstrAt off with
        | none => rw [hc] at hf1; cases hf1
        | some i =>
          rw [hc] at hf1; dsimp only at hf1
          split at hf1
          · have hi : i = ins1 := Option.some.inj hf1
            simp [hi]
          · cases hf1
      have hin2 : cInstrAt off = some ins2 := by
        unfold fetchAt at hf2; dsimp only at hf2
        rw [hoff2] at hf2
        cases hc : cInstrAt off with
        | none => rw [hc] at hf2; cases hf2
        | some i =>
          rw [hc] at hf2; dsimp only at hf2
          split at hf2
          · have hi : i = ins2 := Option.some.inj hf2
            simp [hi]
          · cases hf2
      rw [hin1] at hin2
      have hins_eq : ins1 = ins2 := Option.some.inj hin2
      subst hins_eq
      by_cases hret : ins1.op = .ret
      · have hret_true : isReturn ins1 = true := by simp [isReturn, hret]
        have ht1 : tr1_rest = [] := by unfold closes at hcl1; simp [hret_true] at hcl1; exact hcl1
        have ht2 : tr2_rest = [] := by unfold closes at hcl2; simp [hret_true] at hcl2; exact hcl2
        subst ht1; subst ht2
        cases hrest1; cases hrest2
        have hacc : accessOf ins1 s1' = accessOf ins1 s₂ := by
          cases ins1 with
          | mk op len => dsimp at hret; subst hret; simp [accessOf, dataAccesses, hsim.rsp_eq]
        simp [observe, accessList, hacc]
      · have hc1 : ∀ k < 127, canonical (cBase₁ + BitVec.ofNat 64 k) = true :=
          fun k hk => bytesLoaded_canonical_at hl1 k (by rw [cBytes_size]; exact hk)
        have hc2 : ∀ k < 127, canonical (cBase₂ + BitVec.ofNat 64 k) = true :=
          fun k hk => bytesLoaded_canonical_at hl2 k (by rw [cBytes_size]; exact hk)
        obtain ⟨⟨off', hsim'⟩, hacc⟩ := cInstrAt_sim_step hc1 hc2 hfit hsim hin1 hret
        have hnc : isCall ins1 = false := by
          have h1 := c_nonret_step_info hc1 hin1 hret hsim.live1 hsim.rip1 hsim.rdi1 hfit
          exact h1.1
        have hnr : isReturn ins1 = false := by simp [isReturn]
        have hcl1' : closes 0 tr1_rest = true := by unfold closes at hcl1; simp [hnr, hnc] at hcl1; exact hcl1
        have hcl2' : closes 0 tr2_rest = true := by unfold closes at hcl2; simp [hnr, hnc] at hcl2; exact hcl2
        have hmem1 : (X86.step ins1 s1').mem = s1'.mem :=
          (c_nonret_step_info hc1 hin1 hret hsim.live1 hsim.rip1 hsim.rdi1 hfit).2.2.2.1
        have hmem2 : (X86.step ins1 s₂).mem = s₂.mem :=
          (c_nonret_step_info hc2 hin1 hret hsim.live2 hsim.rip2 hsim.rdi2 hfit).2.2.2.1
        obtain ⟨hobs_rest, hlen_rest⟩ :=
          ih (by rw [hmem1]; exact hl1) (by rw [hmem2]; exact hl2) hsim' hcl1' hrest2 hcl2'
        refine ⟨?_, by simp [hlen_rest]⟩
        change accessList ((s1', ins1) :: observe (X86.step ins1 s1') (tr1_rest.map Prod.snd)) =
          accessList ((s₂, ins1) :: observe (X86.step ins1 s₂) (tr2_rest.map Prod.snd))
        simp only [accessList, List.flatMap_cons]
        rw [hacc]; exact congrArg (accessOf ins1 s₂ ++ ·) hobs_rest



/-! ### Full Execution & Exported Theorems -/

private theorem addr_toNat_of_lt {a : Nat} (ha : a < 2 ^ 64) : (addr a).toNat = a := by
  simp [addr, Nat.mod_eq_of_lt ha]

private theorem u64At_eq_of_agree {m₁ m₂ : Memory} {base off : Nat}
    (hoff : off + 8 ≤ IsWithinSlotRange.STORE_FIXED) (hfit : Fits base IsWithinSlotRange.STORE_FIXED)
    (hagree : ∀ p, Within base IsWithinSlotRange.STORE_FIXED p → m₁ p = m₂ p) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  unfold u64At
  have hstep : ∀ w k, k + w ≤ 8 →
      readLE m₁ (base + off + k) w = readLE m₂ (base + off + k) w := by
    intro w; induction w with
    | zero => intro _ _; rfl
    | succ w ih =>
      intro k hk; unfold readLE byteAt
      have hp : Within base IsWithinSlotRange.STORE_FIXED (addr (base + off + k)) := by
        unfold Within addr
        unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_SIZE at hfit
        unfold IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_SIZE at hoff ⊢
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hagree _ hp]
      have ht := ih (k + 1) (by omega)
      rw [show base + off + (k + 1) = base + off + k + 1 by omega] at ht
      rw [ht]
  exact hstep 8 0 (by omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 262144 in
private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).calls =
        (if IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0
         then ["lantern_is_within_slot_range"]
         else ["lantern_is_within_slot_range", "lantern_is_within_slot_range"]) ∧
      ∃ calleeBase trC1 s7_init fc1 s15_init fc2 trC2,
        s7_init.rip = calleeBase ∧
        s7_init.regs.get .rdi = BitVec.ofNat 64 a.store ∧
        s7_init.regs.get .rsi = BitVec.ofNat 64 a.slot ∧
        s7_init.regs.get .rdx = 0#64 ∧
        s7_init.regs.get .rcx = BitVec.ofNat 64 a.current_time_ms ∧
        s7_init.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 ∧
        s7_init.ms = none ∧
        bytesLoaded cBytes calleeBase s7_init.mem ∧
        (∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s7_init.mem.read p = m p) ∧
        Run (fetchAt cBytes cInstrAt calleeBase) s7_init trC1 fc1 ∧ closes 0 trC1 = true ∧
        ((IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0 ∧
          accessList (observe e.cpu (trace.map Prod.snd)) =
            [⟨true, e.cpu.regs.get .rsp - 40#64, 8⟩,
             ⟨true, (e.cpu.regs.get .rsp - 40#64) + 8#64, 8⟩,
             ⟨true, (e.cpu.regs.get .rsp - 40#64) + 16#64, 8⟩,
             ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩] ++
            accessList (observe s7_init (trC1.map Prod.snd)) ++
            [⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
          trace.length = 11 + trC1.length) ∨
         (IsWithinSlotRange.expectedFlag m (toCurrArgs a) = 0 ∧
          s15_init.rip = calleeBase ∧
          s15_init.regs.get .rdi = BitVec.ofNat 64 a.store ∧
          s15_init.regs.get .rsi = BitVec.ofNat 64 (a.slot - 1) ∧
          s15_init.regs.get .rdx = 0#64 ∧
          s15_init.regs.get .rcx = BitVec.ofNat 64 a.current_time_ms ∧
          s15_init.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 ∧
          s15_init.ms = none ∧
          bytesLoaded cBytes calleeBase s15_init.mem ∧
          (∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s15_init.mem.read p = m p) ∧
          Run (fetchAt cBytes cInstrAt calleeBase) s15_init trC2 fc2 ∧ closes 0 trC2 = true ∧
          accessList (observe e.cpu (trace.map Prod.snd)) =
            [⟨true, e.cpu.regs.get .rsp - 40#64, 8⟩,
             ⟨true, (e.cpu.regs.get .rsp - 40#64) + 8#64, 8⟩,
             ⟨true, (e.cpu.regs.get .rsp - 40#64) + 16#64, 8⟩,
             ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩] ++
            accessList (observe s7_init (trC1.map Prod.snd)) ++
            [⟨false, e.cpu.regs.get .rsp - 40#64, 8⟩,
             ⟨false, (e.cpu.regs.get .rsp - 40#64) + 8#64, 8⟩,
             ⟨false, (e.cpu.regs.get .rsp - 40#64) + 16#64, 8⟩,
             ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩] ++
            accessList (observe s15_init (trC2.map Prod.snd)) ++
            [⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
          trace.length = 17 + trC1.length + trC2.length)) := by
  rcases hfix with ⟨hText, hEntryOff, hValid, calleeBase, hDisp1, hDisp2, hCalleeName,
    hCalleeCanon, hCalleeAuth, hCalleeDisj, hFetch, hLoaded⟩
  let disp1 := calleeBase - (e.base + 28#64)
  let disp2 := calleeBase - (e.base + 57#64)
  have hBaseLoad := hadm.loaded
  rw [hLoaded] at hBaseLoad
  obtain ⟨hCallerLoad, hCalleeLoad⟩ := hBaseLoad
  have hDisj01 : ∀ q, (q - e.base).toNat < 62 → ¬((q - calleeBase).toNat < 127) := fun q hq =>
    hCalleeDisj q (by change (q - e.base).toNat < e.textSize; rw [hText]; exact hq)
  have hAgreeCaller : ∀ s i, fetchAt (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s = some i →
      e.fetch s = some i := fun s i hf => by
    rw [hFetch]; exact fetchAt_caller_agree hDisj01 s i hf
  have hAgreeCallee : ∀ s i, fetchAt cBytes cInstrAt calleeBase s = some i →
      e.fetch s = some i := fun s i hf => by
    rw [hFetch]; exact fetchAt_callee_agree hDisj01 s i hf
  have hCanCaller : ∀ k < 62, canonical (e.base + BitVec.ofNat 64 k) = true :=
    fun k hk => bytesLoaded_canonical_at hCallerLoad k (by rw [linkedBytes_size]; exact hk)
  have hcCan : ∀ k < 127, canonical (calleeBase + BitVec.ofNat 64 k) = true :=
    fun k hk => bytesLoaded_canonical_at hCalleeLoad k (by rw [cBytes_size]; exact hk)
  have hrsp_al := hadm.aligned
  have hrsp_fits := hadm.stackFits
  rw [hbound] at hrsp_fits
  have hrsp0_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by
    change 56 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 at hrsp_fits
    omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hrsp_fits.2
  have hb8 : 8 ≤ e.bound ∧ e.bound < 2 ^ 64 := by
    rw [hbound]; simp only [spec, IsCurrentOrNextSlot.spec, stackBytes]; omega
  have hstack_no_callee : ∀ q, stack e q → ¬((q - calleeBase).toNat < 127) := by
    intro q hq hq'
    exact (hCalleeAuth q hq').2.2 (hadm.stackPerm q hq).2
  have hstack_no_read : ∀ q, stack e q → ¬Within a.store IsWithinSlotRange.STORE_FIXED q :=
    fun q hq hr => (hadm.stackApart q hq).2.1 hr
  have hrsp_stack : ∀ s_init : Cpu, s_init.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 →
      ∀ j < 8, stack e (s_init.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro s_init hs_rsp j hj
    apply within_sub48_in_stack (e.cpu.regs.get .rsp) hrsp0_ge hrsp0_le e rfl hbound
    unfold Within
    rw [hs_rsp, BitVec.toNat_add, stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have harg0 : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.store := by
    simpa [argsList, IsCurrentOrNextSlot.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, IsCurrentOrNextSlot.argsList])
  have harg1 : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.slot := by
    simpa [argsList, IsCurrentOrNextSlot.argsList, sysvArgRegs] using
      hadm.argValues 1 (by simp [argsList, IsCurrentOrNextSlot.argsList])
  have harg2 : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.current_time_ms := by
    simpa [argsList, IsCurrentOrNextSlot.argsList, sysvArgRegs] using
      hadm.argValues 2 (by simp [argsList, IsCurrentOrNextSlot.argsList])
  have hfit_store : Fits (BitVec.ofNat 64 a.store).toNat IsWithinSlotRange.STORE_FIXED := by
    have hlt : a.store < 2 ^ 64 := hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hent.2.1
  -- Step 0..6: s0 -> s7
  have hf0 : e.fetch e.cpu = some i00 := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base e.cpu 0 i00
      hCallerLoad (by rw [hadm.pc, hEntryOff]) rfl (by rw [linkedBytes_size]; decide))
  let s1 := X86.step i00 e.cpu
  have hs1 := step_sub_rsp e.cpu hadm.live
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1.2.2.1, hadm.pc, hEntryOff]; bv_omega
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := hs1.2.2.2.2.1
  have hs1_mem : s1.mem = e.cpu.mem := hs1.2.1
  have hf1 : e.fetch s1 = some i04 := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s1 4 i04
      (by rw [hs1_mem]; exact hCallerLoad) hs1_rip rfl (by rw [linkedBytes_size]; decide))
  let s2 := X86.step i04 s1
  have hs2 := step_store_rsp0 s1 hs1.1
  have hs2_rip : s2.rip = e.base + 8#64 := by rw [hs2.2.2.1, hs1_rip]; bv_omega
  have hs2_mem : s2.mem = e.cpu.mem.writeN (e.cpu.regs.get .rsp - 40#64) (BitVec.ofNat 64 a.store) 8 := by
    rw [hs2.2.1, hs1_mem, hs1_rsp, hs1.2.2.2.2.2 .rdi (by decide), harg0]
  have hstack_no_code : ∀ q, stack e q → ¬((q - e.base).toNat < 62) := fun q hq hc =>
    (hadm.stackApart q hq).1 (by change (q - e.base).toNat < e.textSize; rw [hText]; exact hc)
  have hslot_ne : ∀ (off : Nat) (hoff : off ≤ 24) (k : Fin (linkedBytes disp1 disp2).size) (j : Nat), j < 8 →
      e.base + BitVec.ofNat 64 k.val ≠ ((e.cpu.regs.get .rsp - 40#64) + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
    intro off hoff k j hj heq
    have hk_lt : k.val < 62 := by simpa [linkedBytes_size] using k.isLt
    apply hstack_no_code (e.base + BitVec.ofNat 64 k.val)
    · apply within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound off hoff
      rw [heq]
      unfold Within
      have hlt2 := stack_slot_toNat _ hrsp0_ge hrsp0_le off hoff
      rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hlt2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hk_lt
  have hf2 : e.fetch s2 = some i08 := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s2 8 i08
      (by
        refine ⟨hCallerLoad.1, fun k => ⟨(hCallerLoad.2 k).1, ?_⟩⟩
        rw [hs2_mem, writeN_read_outside _ _ _ _ _ (fun j hj => by
          simpa using hslot_ne 0 (by omega) k j hj)]
        exact (hCallerLoad.2 k).2)
      hs2_rip rfl (by rw [linkedBytes_size]; decide))
  let s3 := X86.step i08 s2
  have hs3 := step_store_rsp_disp 8#64 .rsi s2 hs2.1
  have hs3_rip : s3.rip = e.base + 13#64 := by rw [hs3.2.2.1, hs2_rip]; bv_omega
  have hs3_mem : s3.mem = s2.mem.writeN ((e.cpu.regs.get .rsp - 40#64) + 8#64) (BitVec.ofNat 64 a.slot) 8 := by
    rw [hs3.2.1, hs2.2.2.2.2, hs1_rsp, hs1.2.2.2.2.2 .rsi (by decide), harg1]
  have hs3_callerLoad : bytesLoaded (linkedBytes disp1 disp2) e.base s3.mem := by
    refine ⟨hCallerLoad.1, fun k => ⟨(hCallerLoad.2 k).1, ?_⟩⟩
    rw [hs3_mem, writeN_read_outside _ _ _ _ _ (fun j hj => hslot_ne 8 (by omega) k j hj)]
    rw [hs2_mem, writeN_read_outside _ _ _ _ _ (fun j hj => by
      simpa using hslot_ne 0 (by omega) k j hj)]
    exact (hCallerLoad.2 k).2
  have hf3 : e.fetch s3 = some i0d := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s3 13 i0d
      hs3_callerLoad hs3_rip rfl (by rw [linkedBytes_size]; decide))
  let s4 := X86.step i0d s3
  have hs4 := step_store_rsp_disp 16#64 .rdx s3 hs3.1
  have hs4_rip : s4.rip = e.base + 18#64 := by rw [hs4.2.2.1, hs3_rip]; bv_omega
  have hs4_mem : s4.mem = s3.mem.writeN ((e.cpu.regs.get .rsp - 40#64) + 16#64) (BitVec.ofNat 64 a.current_time_ms) 8 := by
    rw [hs4.2.1, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp, hs1.2.2.2.2.2 .rdx (by decide), harg2]
  have hs4_callerLoad : bytesLoaded (linkedBytes disp1 disp2) e.base s4.mem := by
    refine ⟨hCallerLoad.1, fun k => ⟨(hCallerLoad.2 k).1, ?_⟩⟩
    rw [hs4_mem, writeN_read_outside _ _ _ _ _ (fun j hj => hslot_ne 16 (by omega) k j hj)]
    exact (hs3_callerLoad.2 k).2
  have hf4 : e.fetch s4 = some i12 := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s4 18 i12
      hs4_callerLoad hs4_rip rfl (by rw [linkedBytes_size]; decide))
  let s5 := X86.step i12 s4
  have hs5 := step_mov_reg .rcx .rdx 3 s4 hs4.1
  have hs5_rip : s5.rip = e.base + 21#64 := by rw [hs5.2.2.1, hs4_rip]; bv_omega
  have hf5 : e.fetch s5 = some i15 := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s5 21 i15
      (by rw [hs5.2.1]; exact hs4_callerLoad) hs5_rip rfl (by rw [linkedBytes_size]; decide))
  let s6 := X86.step i15 s5
  have hs6 := step_xor_edx s5 hs5.1
  have hs6_rip : s6.rip = e.base + 23#64 := by rw [hs6.2.2.1, hs5_rip]; bv_omega
  have hs6_callerLoad : bytesLoaded (linkedBytes disp1 disp2) e.base s6.mem := by
    rw [hs6.2.1, hs5.2.1]; exact hs4_callerLoad
  have hf6 : e.fetch s6 = some (i17 disp1) := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s6 23 (i17 disp1)
      hs6_callerLoad hs6_rip rfl (by rw [linkedBytes_size]; dsimp only [i17]; decide))
  let s7 := X86.step (i17 disp1) s6
  have hs7_can : canonical (s6.rip + 5#64 + disp1) = true := by
    have h1 : s6.rip + 5#64 + disp1 = calleeBase := by
      rw [hs6_rip]; dsimp only [disp1]; bv_omega
    rw [h1]; exact hCalleeCanon
  have hs7 := step_call_rel s6 disp1 hs6.1 hs7_can
  have hs7_rip : s7.rip = calleeBase := by
    rw [hs7.2.2.1, hs6_rip]; dsimp only [disp1]; bv_omega
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hs7.2.2.2.2.1, hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide),
      hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]; bv_omega
  have hs7_rdi : s7.regs.get .rdi = BitVec.ofNat 64 a.store := by
    rw [hs7.2.2.2.2.2 .rdi (by decide), hs6.2.2.2.2.2 .rdi (by decide),
      hs5.2.2.2.2.2 .rdi (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2,
      hs1.2.2.2.2.2 .rdi (by decide), harg0]
  have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 a.slot := by
    rw [hs7.2.2.2.2.2 .rsi (by decide), hs6.2.2.2.2.2 .rsi (by decide),
      hs5.2.2.2.2.2 .rsi (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2,
      hs1.2.2.2.2.2 .rsi (by decide), harg1]
  have hs7_rdx : s7.regs.get .rdx = 0#64 := by
    rw [hs7.2.2.2.2.2 .rdx (by decide), hs6.2.2.2.2.1]
  have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 a.current_time_ms := by
    rw [hs7.2.2.2.2.2 .rcx (by decide), hs6.2.2.2.2.2 .rcx (by decide),
      hs5.2.2.2.2.1, hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2,
      hs1.2.2.2.2.2 .rdx (by decide), harg2]
  have hs7_df : s7.flags.df = false := by
    rw [hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1, hs1.2.2.2.1,
      hadm.direction]
  have hs7_mem_noStack : ∀ p, ¬stack e p → s7.mem.read p = m p := by
    intro p hp
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
    rw [hs7.2.1, writeN_read_outside _ _ _ _ _ (fun j hj heq => hp (within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound p (by
      rw [heq, hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)]
      unfold Within
      rw [BitVec.toNat_add, stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)))]
    rw [hs6.2.1, hs5.2.1, hs4_mem, writeN_read_outside _ _ _ _ _ (fun j hj heq => hp (within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 16 (by omega) p (by
      rw [heq]; unfold Within; have hlt2 := stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega)
      rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hlt2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)))]
    rw [hs3_mem, writeN_read_outside _ _ _ _ _ (fun j hj heq => hp (within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 8 (by omega) p (by
      rw [heq]; unfold Within; have hlt2 := stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega)
      rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hlt2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)))]
    rw [hs2_mem, writeN_read_outside _ _ _ _ _ (fun j hj heq => hp (within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 0 (by omega) p (by
      rw [heq]; unfold Within; have hlt2 := stack_slot_toNat _ hrsp0_ge hrsp0_le 0 (by omega)
      have hlt40 := stack_sub_40_toNat _ hrsp0_ge
      rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), hlt2, hlt40, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)))]
    exact hadm.memory p
  have hs7_calleeLoad : bytesLoaded cBytes calleeBase s7.mem := by
    refine ⟨hCalleeLoad.1, fun k => ⟨(hCalleeLoad.2 k).1, ?_⟩⟩
    have hk_lt : k.val < 127 := by simpa [cBytes_size] using k.isLt
    have hns : ¬stack e (calleeBase + BitVec.ofNat 64 k.val) := fun hst =>
      hstack_no_callee _ hst (by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; exact hk_lt)
    rw [hs7_mem_noStack _ hns, ← hadm.memory _]
    exact (hCalleeLoad.2 k).2
  have hs7_callerLoad : bytesLoaded (linkedBytes disp1 disp2) e.base s7.mem := by
    refine ⟨hCallerLoad.1, fun k => ⟨(hCallerLoad.2 k).1, ?_⟩⟩
    have hk_lt : k.val < 62 := by simpa [linkedBytes_size] using k.isLt
    have hns : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst =>
      (hadm.stackApart _ hst).1 (by
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), hText]; exact hk_lt)
    rw [hs7_mem_noStack _ hns, ← hadm.memory _]
    exact (hCallerLoad.2 k).2
  have hs7_ret : s7.mem.readSize .q (s7.regs.get .rsp) = e.base + 28#64 := by
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
    rw [hs7_rsp, hs7.2.1, hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp),
      readSize_q_writeN_self _ _ _ (stack_sub48_fits _ hrsp0_ge hrsp0_le), hs6_rip]
    bv_omega
  have hs7_ret_can : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hs7_ret]; exact hCanCaller 28 (by decide)
  have hs7_store_eq : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s7.mem.read p = m p :=
    fun p hp => hs7_mem_noStack p fun hst => hstack_no_read p hst hp
  -- Call 1: lantern_is_within_slot_range(store, slot, 0, current_time_ms)
  let eC1 : Contract.Env :=
    { base := calleeBase
      textSize := cBytes.size
      fetch := fetchAt cBytes cInstrAt calleeBase
      loaded := bytesLoaded cBytes calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s7
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hc1Ent : IsWithinSlotRange.spec.entry s7.mem.read (toCurrArgs a) := by
    have hent1 := entry_toCurr hent
    have hdur1 : IsWithinSlotRange.slotDurationMs s7.mem.read (toCurrArgs a) =
        IsWithinSlotRange.slotDurationMs m (toCurrArgs a) :=
      u64At_eq_of_agree (by
        unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
        omega)
        hent.2.1 hs7_store_eq
    have hdisp1 : IsWithinSlotRange.disparity s7.mem.read (toCurrArgs a) =
        IsWithinSlotRange.disparity m (toCurrArgs a) :=
      u64At_eq_of_agree (by
        unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
        omega)
        hent.2.1 hs7_store_eq
    refine ⟨hent1.1, hent1.2.1, hent1.2.2.1, hent1.2.2.2.1, hent1.2.2.2.2.1, ?_, ?_⟩
    · rw [hdur1]; exact hent1.2.2.2.2.2.1
    · rw [hdisp1]; exact hent1.2.2.2.2.2.2
  have hc1Adm : Lantern.X86_64.lantern_is_within_slot_range.machine.admissible eC1 s7.mem.read (toCurrArgs a) := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hs7_calleeLoad
        live := hs7.1
        pc := by dsimp [eC1]; rw [hs7_rip]; bv_omega
        memory := fun _ => rfl
        argCount := by simp [IsWithinSlotRange.argsList]
        argFit := fun x hx => by
          simp only [IsWithinSlotRange.argsList, toCurrArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
          · exact hadm.argFit a.slot (by simp [argsList, IsCurrentOrNextSlot.argsList])
          · decide
          · exact hadm.argFit a.current_time_ms (by simp [argsList, IsCurrentOrNextSlot.argsList])
        argValues := fun i hi => by
          match i with
          | 0 => exact hs7_rdi
          | 1 => exact hs7_rsi
          | 2 => exact hs7_rdx
          | 3 => exact hs7_rcx
          | n + 4 => simp [IsWithinSlotRange.argsList] at hi; omega
        direction := hs7_df
        aligned := by
          dsimp [eC1]; rw [hs7_rsp, stack_sub_48_toNat _ hrsp0_ge]
          omega
        stackFits := by
          dsimp [eC1]; rw [hs7_rsp, stack_sub_48_toNat _ hrsp0_ge]
          exact ⟨by omega, by omega⟩
        returnCanonical := hs7_ret_can
        stackApart := fun p hp => by
          have hst_p : stack e p :=
            within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _
              ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC1 hs7_rsp rfl p).mp hp)
          refine ⟨?_, ?_, False.elim⟩
          · intro hc; exact hstack_no_callee p hst_p hc
          · exact hstack_no_read p hst_p
        dataApart := fun _ h => False.elim h
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => hadm.stackPerm p (within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _
          ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC1 hs7_rsp rfl p).mp hp))
        readPerm := fun p hp => hadm.readPerm p hp
        writePerm := fun _ h => False.elim h }
  obtain ⟨⟨fc1, runC1, trC1, hrunC1, hclC1, rfl⟩, hForallC1⟩ :=
    Lantern.X86_64.lantern_is_within_slot_range.equal eC1 s7.mem.read (toCurrArgs a) hc1Ent hc1Adm
  change Cpu at fc1
  obtain ⟨hGC1, hRetC1⟩ := hForallC1 fc1 (project eC1 fc1 trC1) ⟨trC1, hrunC1, hclC1, rfl⟩
  obtain ⟨hfc1_live, hfc1_obs_rsp, hfc1_calls, hfc1_reads, hfc1_writes⟩ :=
    callee_trace_info hb8 hrsp_stack hfit_store hcCan hs7.1 hs7_rdi hs7_rsp hs7_ret_can hrunC1 hclC1
  have hfc1_rip : fc1.rip = e.base + 28#64 := by
    have h1 := hRetC1.1; change fc1.rip = s7.mem.readSize .q (s7.regs.get .rsp) at h1; rw [h1, hs7_ret]
  have hfc1_rsp : fc1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have h1 := hRetC1.2.1; change fc1.regs.get .rsp = s7.regs.get .rsp + 8 at h1
    rw [h1, hs7_rsp]; bv_omega
  have hfc1_df : fc1.flags.df = false := hRetC1.2.2.2
  have hfc1_mem_outside : ∀ p, ¬stack eC1 p → fc1.mem.read p = s7.mem.read p :=
    fun p hns => hGC1.unchanged p (fun h => h) (fun h => h) hns
  have hfc1_mem_noStack : ∀ p, ¬stack e p → fc1.mem.read p = m p := fun p hns =>
    (hfc1_mem_outside p fun hs => hns (within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _
      ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC1 hs7_rsp rfl p).mp hs))).trans (hs7_mem_noStack p hns)
  have hfc1_mem_slot : ∀ off ≤ 24, ∀ j < 8,
      fc1.mem.read (((e.cpu.regs.get .rsp - 40#64) + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) =
      s7.mem.read (((e.cpu.regs.get .rsp - 40#64) + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) := by
    intro off hoff j hj
    apply hfc1_mem_outside
    rw [within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC1 hs7_rsp rfl]
    unfold Within
    rw [stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_add, stack_slot_toNat _ hrsp0_ge hrsp0_le off hoff,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hfc1_callerLoad : bytesLoaded (linkedBytes disp1 disp2) e.base fc1.mem := by
    refine ⟨hCallerLoad.1, fun k => ⟨(hCallerLoad.2 k).1, ?_⟩⟩
    have hk_lt : k.val < 62 := by simpa [linkedBytes_size] using k.isLt
    have hns : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst =>
      (hadm.stackApart _ hst).1 (by
        change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), hText]; exact hk_lt)
    rw [hfc1_mem_noStack _ hns, ← hadm.memory _]
    exact (hCallerLoad.2 k).2
  have hfc1_calleeLoad : bytesLoaded cBytes calleeBase fc1.mem := by
    refine ⟨hCalleeLoad.1, fun k => ⟨(hCalleeLoad.2 k).1, ?_⟩⟩
    have hk_lt : k.val < 127 := by simpa [cBytes_size] using k.isLt
    have hns : ¬stack e (calleeBase + BitVec.ofNat 64 k.val) := fun hst =>
      hstack_no_callee _ hst (by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; exact hk_lt)
    rw [hfc1_mem_noStack _ hns, ← hadm.memory _]
    exact (hCalleeLoad.2 k).2
  have hfc1_saved : ∀ g ∈ sysvCalleeSaved, fc1.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hg_rsp : g ≠ .rsp := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_rdi : g ≠ .rdi := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_rdx : g ≠ .rdx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hg_rcx : g ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h1 := hRetC1.2.2.1 g hg
    change fc1.regs.get g = s7.regs.get g at h1
    rw [h1, hs7.2.2.2.2.2 g hg_rsp, hs6.2.2.2.2.2 g hg_rdx, hs5.2.2.2.2.2 g hg_rcx,
      hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1.2.2.2.2.2 g hg_rsp]
  have hfc1_ret_val : (fc1.regs.get .rax).toNat = IsWithinSlotRange.expectedFlag m (toCurrArgs a) := by
    have h1 : (fc1.regs.get .rax).toNat = IsWithinSlotRange.expectedFlag s7.mem.read (toCurrArgs a) :=
      hGC1.result.2
    rw [h1, IsWithinSlotRange.expectedFlag_eq _ _ hent.2.2.2.1 (by simp [toCurrArgs]) hent.2.2.2.2.1,
      IsWithinSlotRange.expectedFlag_eq _ _ hent.2.2.2.1 (by simp [toCurrArgs]) hent.2.2.2.2.1]
    have hdur1 := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_SLOT_DURATION_MS)
      (by
        unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
        omega)
      hent.2.1 hs7_store_eq
    have hgen1 := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_GENESIS_TIME_MS)
      (by
        unfold IsWithinSlotRange.STORE_GENESIS_TIME_MS IsWithinSlotRange.STORE_FIXED
          IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE
        omega)
      hent.2.1 hs7_store_eq
    have hdisp1 := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
      (by
        unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG
          IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
        omega)
      hent.2.1 hs7_store_eq
    have hb_eq : IsWithinSlotRange.isWithinSlotRangeNat s7.mem.read (toCurrArgs a) =
        IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a) := by
      unfold IsWithinSlotRange.isWithinSlotRangeNat
      rw [decide_eq_decide]
      dsimp only [IsWithinSlotRange.slotDurationMs, IsWithinSlotRange.genesisTimeMs,
        IsWithinSlotRange.disparity, toCurrArgs] at hdur1 hgen1 hdisp1 ⊢
      rw [hdur1, hgen1, hdisp1]
    rw [hb_eq]
  have hfc1_rax_eq : fc1.regs.get .rax = BitVec.ofNat 64 (IsWithinSlotRange.expectedFlag m (toCurrArgs a)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hfc1_ret_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      rw [IsWithinSlotRange.expectedFlag_eq _ _ hent.2.2.2.1 (by simp [toCurrArgs]) hent.2.2.2.2.1]
      split <;> decide)]
  -- Step 8..9: test rax, rax; jne +0x18
  have hf_fc1 : e.fetch fc1 = some i1c := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base fc1 28 i1c
      hfc1_callerLoad hfc1_rip rfl (by rw [linkedBytes_size]; decide))
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = X86.step i1c fc1 := ⟨_, rfl⟩
  have hs8 := step_test_rax fc1 hfc1_live
  rw [← hs8_def] at hs8
  have hs8_rip : s8.rip = e.base + 31#64 := by rw [hs8.2.2.1, hfc1_rip]; bv_omega
  have hf8 : e.fetch s8 = some i1f := hAgreeCaller _ _
    (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s8 31 i1f
      (by rw [hs8.2.1]; exact hfc1_callerLoad) hs8_rip rfl (by rw [linkedBytes_size]; decide))
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = X86.step i1f s8 := ⟨_, rfl⟩
  have hs9_can : canonical (if Cc.eval .ne s8.flags then s8.rip + 2#64 + 0x18#64 else s8.rip + 2#64) = true := by
    split
    · rw [hs8_rip]; simpa [BitVec.add_assoc] using hCanCaller 57 (by decide)
    · rw [hs8_rip]; simpa [BitVec.add_assoc] using hCanCaller 33 (by decide)
  have hs9 := step_jne s8 hs8.1 hs9_can
  rw [← hs9_def] at hs9
  let trPro : List (Val × Instr) :=
    [(e.cpu.rip, i00), (s1.rip, i04), (s2.rip, i08), (s3.rip, i0d), (s4.rip, i12), (s5.rip, i15)]
  let trPre : List (Val × Instr) := trPro ++ [(s6.rip, i17 disp1)]
  have hrunPre : Run e.fetch e.cpu trPre s7 :=
    .step hadm.live hf0 (.step hs1.1 hf1 (.step hs2.1 hf2 (.step hs3.1 hf3
      (.step hs4.1 hf4 (.step hs5.1 hf5 (.step hs6.1 hf6 (.nil s7)))))))
  have hrunC1_lifted : Run e.fetch s7 trC1 fc1 := run_mono hAgreeCallee hrunC1
  have htrPre_obs : observe e.cpu (trPre.map Prod.snd) =
      [(e.cpu, i00), (s1, i04), (s2, i08), (s3, i0d), (s4, i12), (s5, i15), (s6, i17 disp1)] := rfl
  have hPre_acc : accessList (observe e.cpu (trPre.map Prod.snd)) =
      [⟨true, e.cpu.regs.get .rsp - 40#64, 8⟩,
       ⟨true, (e.cpu.regs.get .rsp - 40#64) + 8#64, 8⟩,
       ⟨true, (e.cpu.regs.get .rsp - 40#64) + 16#64, 8⟩,
       ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩] := by
    rw [htrPre_obs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf, dataAccesses,
      operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
    rw [hs1_rsp, hs2.2.2.2.2, hs1_rsp, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp, hs6_rsp]
    simp only [show e.cpu.regs.get .rsp - 40#64 + 0 = e.cpu.regs.get .rsp - 40#64 by bv_omega,
      show (e.cpu.regs.get .rsp - 40#64) - 8 = e.cpu.regs.get .rsp - 48#64 by bv_omega]
  have hPre_reads : dataBytes e false (observe e.cpu (trPre.map Prod.snd)) = [] := by
    rw [dataBytes, hPre_acc]
    simp only [List.filter_cons, List.filter_nil, show (true == false) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, List.flatMap_nil]
  have hPre_writes : dataBytes e true (observe e.cpu (trPre.map Prod.snd)) = [] := by
    rw [dataBytes, hPre_acc, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      DataAccess.addresses, List.mem_map, List.mem_range] at hp
    have hst : stack e p := by
      rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 0 (by omega) _ (by
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_sub_40_toNat _ hrsp0_ge,
            stack_slot_toNat _ hrsp0_ge hrsp0_le 0 (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      · exact within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 8 (by omega) _ (by
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      · exact within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 16 (by omega) _ (by
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      · exact within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _ (by
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_sub_48_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    simp [hst]
  have hPre_calls : calls e (observe e.cpu (trPre.map Prod.snd)) = ["lantern_is_within_slot_range"] := by
    have hc_call : callName e s6 (i17 disp1) = some "lantern_is_within_slot_range" := by
      unfold callName; dsimp only [i17]
      rw [show s6.rip + BitVec.ofNat 64 5 + disp1 = calleeBase by rw [hs6_rip]; dsimp only [disp1]; bv_omega,
        hCalleeName]
    have hnc0 : callName e e.cpu i00 = none := rfl
    have hnc1 : callName e s1 i04 = none := rfl
    have hnc2 : callName e s2 i08 = none := rfl
    have hnc3 : callName e s3 i0d = none := rfl
    have hnc4 : callName e s4 i12 = none := rfl
    have hnc5 : callName e s5 i15 = none := rfl
    rw [htrPre_obs, calls]
    simp only [List.filterMap_cons, List.filterMap_nil, hnc0, hnc1, hnc2, hnc3, hnc4, hnc5, hc_call]
  have hPre_stk : ∀ x ∈ observe e.cpu (trPre.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
    rw [htrPre_obs]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := bv_add8_sub_self (e.cpu.regs.get .rsp)
      rw [this]; decide
    · rw [hs1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
      rw [this]; decide
    · rw [hs2.2.2.2.2, hs1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
      rw [this]; decide
    · rw [hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
      rw [this]; decide
    · rw [hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
      rw [this]; decide
    · rw [hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
      have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
      rw [this]; decide
    · rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
      have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
      rw [this]; decide
  have hC1_stk : ∀ x ∈ observe s7 (trC1.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
    intro x hx
    rw [hfc1_obs_rsp x hx, hs7_rsp]
    have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 48#64) = 56#64 := bv_add8_sub48 (e.cpu.regs.get .rsp)
    rw [this]; decide
  have hC1_len : trC1.length ≤ 33 := hGC1.steps
  by_cases hcurr : IsWithinSlotRange.expectedFlag m (toCurrArgs a) ≠ 0
  · -- Branch 1: short-circuit return 1
    have hrax_nz : fc1.regs.get .rax ≠ 0#64 := by
      rw [hfc1_rax_eq]; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        rw [IsWithinSlotRange.expectedFlag_eq _ _ hent.2.2.2.1 (by simp [toCurrArgs]) hent.2.2.2.2.1]
        split <;> decide)] at ht
      exact hcurr ht
    have hcc : Cc.eval .ne s8.flags = true := by rw [hs8.2.2.2.2.1]; simp [hrax_nz]
    have hs9_rip : s9.rip = e.base + 57#64 := by
      rw [hs9.2.2.2.2, hcc]; simp only [ite_true, hs8_rip]; bv_omega
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs9.2.2.2.1, hs8.2.2.2.2.2, hfc1_rsp]
    have hs9_mem : s9.mem = fc1.mem := by rw [hs9.2.1, hs8.2.1]
    have hf9 : e.fetch s9 = some i39 := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s9 57 i39
        (by rw [hs9_mem]; exact hfc1_callerLoad) hs9_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = X86.step i39 s9 := ⟨_, rfl⟩
    have hs10 := step_add_rsp s9 hs9.1
    rw [← hs10_def] at hs10
    have hs10_rip : s10.rip = e.base + 61#64 := by
      rw [hs10.2.2.1, hs9_rip, BitVec.add_assoc]; rfl
    have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs10.2.2.2.2.1, hs9_rsp]; exact BitVec.sub_add_cancel _ _
    have hs10_mem : s10.mem = fc1.mem := by rw [hs10.2.1, hs9_mem]
    have hf10 : e.fetch s10 = some i3d := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s10 61 i3d
        (by rw [hs10_mem]; exact hfc1_callerLoad) hs10_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨fFinal, hfFinal_def⟩ : ∃ fFinal, fFinal = X86.step i3d s10 := ⟨_, rfl⟩
    have hret_addr_eq : s10.mem.readSize .q (s10.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs10_mem, hs10_rsp]
      apply readSize_q_eq_of_bytes
      intro j hj
      have hnot_sub48 : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hw; unfold Within at hw
        rw [stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
        omega
      have hnot_ec1 : ¬stack eC1 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hs; exact hnot_sub48 ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC1 hs7_rsp rfl _).mp hs)
      have hfc1_eq : fc1.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          s7.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := hfc1_mem_outside _ hnot_ec1
      have hs7_eq : s7.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        have hnot_slot : ∀ off ≤ 24, ¬Within ((e.cpu.regs.get .rsp - 40#64) + BitVec.ofNat 64 off).toNat 8
            (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro off hoff hw; unfold Within at hw
          rw [stack_slot_toNat _ hrsp0_ge hrsp0_le off hoff, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
          omega
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
          rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
        rw [hs7.2.1, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_sub48 (by
          rw [heq, hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)]
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), stack_sub_48_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [hs6.2.1, hs5.2.1, hs4_mem, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_slot 16 (by omega) (by
          rw [heq]; unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k),
            stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [hs3_mem, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_slot 8 (by omega) (by
          rw [heq]; unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k),
            stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [hs2_mem, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_slot 0 (by omega) (by
          rw [heq]; unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k),
            stack_slot_toNat _ hrsp0_ge hrsp0_le 0 (by omega), stack_sub_40_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
      rw [hfc1_eq, hs7_eq]
    have hret_can : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
      rw [hret_addr_eq]; exact hadm.returnCanonical
    have hfFin := step_ret s10 hs10.1 hret_can
    rw [← hfFinal_def] at hfFin
    let trMid : List (Val × Instr) := [(fc1.rip, i1c), (s8.rip, i1f), (s9.rip, i39), (s10.rip, i3d)]
    let trace := trPre ++ trC1 ++ trMid
    have hrunMid : Run e.fetch fc1 trMid fFinal := by
      dsimp only [trMid]
      refine .step hfc1_live hf_fc1 ?_
      rw [← hs8_def]
      refine .step hs8.1 hf8 ?_
      rw [← hs9_def]
      refine .step hs9.1 hf9 ?_
      rw [← hs10_def]
      refine .step hs10.1 hf10 ?_
      rw [← hfFinal_def]
      exact .nil fFinal
    have hrunAll : Run e.fetch e.cpu trace fFinal :=
      run_append (run_append hrunPre hrunC1_lifted) hrunMid
    have hclMid : closes 0 trMid = true := by
      dsimp only [trMid, closes, isReturn, isCall, i1c, i1f, i39, i3d]; rfl
    have hclAll : closes 0 trace = true := by
      dsimp only [trace, trPre, trPro]
      simp only [List.cons_append, List.nil_append]
      exact closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl
        (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl
          (closes_append_call rfl rfl hclC1 hclMid))))))
    have hobs_all : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu (trPre.map Prod.snd) ++ observe s7 (trC1.map Prod.snd) ++
        observe fc1 (trMid.map Prod.snd) := by
      dsimp only [trace]
      rw [List.map_append, List.map_append, observe_append, observe_append, List.foldl_append,
        run_foldl_eq hrunPre, run_foldl_eq hrunC1_lifted, List.append_assoc]
    have hMid_obs : observe fc1 (trMid.map Prod.snd) =
        [(fc1, i1c), (s8, i1f), (s9, i39), (s10, i3d)] := by
      simp only [trMid, List.map_cons, List.map_nil]
      rw [show observe fc1 [i1c, i1f, i39, i3d] =
            (fc1, i1c) :: observe (X86.step i1c fc1) [i1f, i39, i3d] from rfl, ← hs8_def,
        show observe s8 [i1f, i39, i3d] =
            (s8, i1f) :: observe (X86.step i1f s8) [i39, i3d] from rfl, ← hs9_def,
        show observe s9 [i39, i3d] =
            (s9, i39) :: observe (X86.step i39 s9) [i3d] from rfl, ← hs10_def]
      rfl
    have hMid_acc : accessList (observe fc1 (trMid.map Prod.snd)) =
        [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      rw [hMid_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some,
        i1c, i1f, i39, i3d, List.nil_append]
      rw [hs10_rsp]
    have hMid_writes : dataBytes e true (observe fc1 (trMid.map Prod.snd)) = [] := by
      rw [dataBytes, hMid_acc]
      simp only [List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.flatMap_nil]
    have hMid_reads : dataBytes e false (observe fc1 (trMid.map Prod.snd)) = [] := by
      rw [dataBytes, hMid_acc, List.filter_eq_nil_iff]
      intro p hp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        (stack_in_caller _ hrsp0_ge hrsp0_le e rfl hbound _).mpr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hst]
    have hMid_calls : calls e (observe fc1 (trMid.map Prod.snd)) = [] := by
      have h0 : callName e fc1 i1c = none := rfl
      have h1 : callName e s8 i1f = none := rfl
      have h2 : callName e s9 i39 = none := rfl
      have h3 : callName e s10 i3d = none := rfl
      rw [hMid_obs]; unfold calls
      simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, h2, h3]
    have hMid_stk : ∀ x ∈ observe fc1 (trMid.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
      rw [hMid_obs]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hfc1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs8.2.2.2.2.2, hfc1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs9_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs10_rsp]; have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := bv_add8_sub_self (e.cpu.regs.get .rsp)
        rw [this]; decide
    have hcurr_one : IsWithinSlotRange.expectedFlag m (toCurrArgs a) = 1 := by
      rw [IsWithinSlotRange.expectedFlag_eq _ _ hent.2.2.2.1 (by simp [toCurrArgs]) hent.2.2.2.2.1] at hcurr ⊢
      cases h : IsWithinSlotRange.isWithinSlotRangeNat m (toCurrArgs a)
      · simp [h] at hcurr
      · rfl
    have hFinal_status : (fFinal.regs.get .rax).toNat = expectedFlag m a := by
      rw [hfFin.2.2.2.2.2 .rax (by decide), hs10.2.2.2.2.2 .rax (by decide), hs9.2.2.2.1,
        hs8.2.2.2.2.2, hfc1_ret_val, hcurr_one,
        expectedFlag_eq_compose m a hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.1]
      simp [hcurr]
    have hFinal_mem : ∀ p, ¬stack e p → fFinal.mem.read p = m p := fun p hns => by
      rw [hfFin.2.1, hs10_mem]; exact hfc1_mem_noStack p hns
    have hstore_nat : (BitVec.ofNat 64 a.store).toNat = a.store := by
      have hlt : a.store < 2 ^ 64 := hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hGuar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e fFinal trace) :=
      { result := hFinal_status
        writes := fun p hp => by
          dsimp only [project] at hp
          rw [hobs_all, dataBytes_append, dataBytes_append, hPre_writes, hfc1_writes, hMid_writes] at hp
          cases hp
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [hobs_all, dataBytes_append, dataBytes_append, hPre_reads, hMid_reads] at hp
          simp only [List.nil_append, List.append_nil] at hp
          left; have hr := hfc1_reads p hp; rw [hstore_nat] at hr; exact hr
        unchanged := fun p _ _ hns => hFinal_mem p hns
        rollback := fun _ p hs => by cases hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          dsimp only [project] at hc
          rw [hobs_all, calls_append, calls_append, hPre_calls, hfc1_calls, hMid_calls] at hc
          simp only [List.append_nil, List.mem_singleton] at hc
          subst hc; simp [spec, IsCurrentOrNextSlot.spec]
        stack := by
          dsimp only [project]
          apply stackUse_le_of_all
          intro x hx
          rw [hobs_all, List.mem_append, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact hPre_stk x hx
          · exact hC1_stk x hx
          · exact hMid_stk x hx
        steps := by
          dsimp only [project, trace, stepBound]
          simp only [List.length_append, trPre, trPro, trMid, List.length_cons, List.length_nil]
          omega
        effects := rfl }
    have hRet : Returned e fFinal :=
      ⟨by rw [hfFin.2.2.1, hret_addr_eq],
       by rw [hfFin.2.2.2.2.1, hs10_rsp]; rfl,
       fun g hg => by
         have hg_rsp : g ≠ .rsp := by
           simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
           rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
         rw [hfFin.2.2.2.2.2 g hg_rsp, hs10.2.2.2.2.2 g hg_rsp, hs9.2.2.2.1, hs8.2.2.2.2.2]
         exact hfc1_saved g hg,
       by rw [hfFin.2.2.2.1, hs10.2.2.2.1, hs9.2.2.1, hs8.2.2.2.1, hfc1_df]⟩
    have hCalls_eq : (project e fFinal trace).calls = ["lantern_is_within_slot_range"] := by
      dsimp only [project]
      rw [hobs_all, calls_append, calls_append, hPre_calls, hfc1_calls, hMid_calls]
      simp
    refine ⟨fFinal, trace, hrunAll, hclAll, hGuar, hRet, ?_, calleeBase, trC1, s7, fc1, s7, fc1, trC1,
      hs7_rip, hs7_rdi, hs7_rsi, hs7_rdx, hs7_rcx, hs7_rsp, hs7.1, hs7_calleeLoad, hs7_store_eq, hrunC1, hclC1,
      Or.inl ⟨hcurr, ?_, ?_⟩⟩
    · rw [hCalls_eq]; simp [hcurr]
    · rw [hobs_all]
      change accessList (observe e.cpu (trPre.map Prod.snd) ++ observe s7 (trC1.map Prod.snd) ++
          observe fc1 (trMid.map Prod.snd)) = _
      unfold accessList
      rw [List.flatMap_append, List.flatMap_append]
      change accessList (observe e.cpu (trPre.map Prod.snd)) ++
          accessList (observe s7 (trC1.map Prod.snd)) ++
          accessList (observe fc1 (trMid.map Prod.snd)) = _
      rw [hPre_acc, hMid_acc]
      rfl
    · dsimp only [trace, trPre, trPro, trMid]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · -- Branch 2: first call returned 0, call lantern_is_within_slot_range(store, slot - 1, 0, current_time_ms)
    have hcurr0 : IsWithinSlotRange.expectedFlag m (toCurrArgs a) = 0 :=
      Classical.not_not.mp hcurr
    have hrax_z : fc1.regs.get .rax = 0#64 := by rw [hfc1_rax_eq, hcurr0]
    have hcc : Cc.eval .ne s8.flags = false := by rw [hs8.2.2.2.2.1]; simp [hrax_z]
    have hs9_rip : s9.rip = e.base + 33#64 := by
      rw [hs9.2.2.2.2, hcc, hs8_rip]
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc]; rfl
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs9.2.2.2.1, hs8.2.2.2.2.2, hfc1_rsp]
    have hs9_mem : s9.mem = fc1.mem := by rw [hs9.2.1, hs8.2.1]
    have hf9 : e.fetch s9 = some i21 := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s9 33 i21
        (by rw [hs9_mem]; exact hfc1_callerLoad) hs9_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = X86.step i21 s9 := ⟨_, rfl⟩
    have hs10 := step_load_rsp0 s9 hs9.1
    rw [← hs10_def] at hs10
    have hs10_rip : s10.rip = e.base + 37#64 := by rw [hs10.2.2.1, hs9_rip, BitVec.add_assoc]; rfl
    have hs10_rsp : s10.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs10.2.2.2.2.2 .rsp (by decide), hs9_rsp]
    have hs10_mem : s10.mem = fc1.mem := by rw [hs10.2.1, hs9_mem]
    have hs10_rdi : s10.regs.get .rdi = BitVec.ofNat 64 a.store := by
      rw [hs10.2.2.2.2.1, hs9_mem, hs9_rsp]
      have hmem_slot0 : fc1.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) =
          s7.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) := by
        apply readSize_q_eq_of_bytes; intro j hj
        simpa using hfc1_mem_slot 0 (by omega) j hj
      have hs7_slot0 : s7.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = BitVec.ofNat 64 a.store := by
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
          rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
        have h_eq : s7.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) =
            s2.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) := by
          apply readSize_q_eq_of_bytes; intro k hk
          rw [hs7.2.1, writeN_read_outside _ _ _ _ _ (fun j hj heq => by
            rw [hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)] at heq
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_add, stack_sub_40_toNat _ hrsp0_ge, stack_sub_48_toNat _ hrsp0_ge,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1
            omega)]
          rw [hs6.2.1, hs5.2.1, hs4_mem, writeN_read_outside _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_add, stack_sub_40_toNat _ hrsp0_ge,
              stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1
            omega)]
          rw [hs3_mem, writeN_read_outside _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add, BitVec.toNat_add, stack_sub_40_toNat _ hrsp0_ge,
              stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega),
              BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at h1
            omega)]
        rw [h_eq, hs2_mem]
        exact readSize_q_writeN_self _ _ _ (by simpa using stack_fits_slot _ hrsp0_ge hrsp0_le 0 (by omega))
      rw [hmem_slot0, hs7_slot0]
    have hf10 : e.fetch s10 = some i25 := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s10 37 i25
        (by rw [hs10_mem]; exact hfc1_callerLoad) hs10_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = X86.step i25 s10 := ⟨_, rfl⟩
    have hs11 := step_load_rsp_disp .rsi 8#64 s10 hs10.1
    dsimp only at hs11
    rw [← hs11_def] at hs11
    have hs11_rip : s11.rip = e.base + 42#64 := by rw [hs11.2.2.1, hs10_rip, BitVec.add_assoc]; rfl
    have hs11_rsp : s11.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs11.2.2.2.2.2 .rsp (by decide), hs10_rsp]
    have hs11_mem : s11.mem = fc1.mem := by rw [hs11.2.1, hs10_mem]
    have hs11_rsi : s11.regs.get .rsi = BitVec.ofNat 64 a.slot := by
      rw [hs11.2.2.2.2.1, hs10_mem, hs10_rsp]
      have hmem_slot8 : fc1.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 8#64) =
          s7.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 8#64) := by
        apply readSize_q_eq_of_bytes; intro j hj; exact hfc1_mem_slot 8 (by omega) j hj
      have hs7_slot8 : s7.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 8#64) = BitVec.ofNat 64 a.slot := by
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
          rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
        have h_eq : s7.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 8#64) =
            s3.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 8#64) := by
          apply readSize_q_eq_of_bytes; intro k hk
          rw [hs7.2.1, writeN_read_outside _ _ _ _ _ (fun j hj heq => by
            rw [hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)] at heq
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega),
              stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            omega)]
          rw [hs6.2.1, hs5.2.1, hs4_mem, writeN_read_outside _ _ _ _ _ (fun j hj heq => by
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega),
              stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            omega)]
        rw [h_eq, hs3_mem]
        exact readSize_q_writeN_self _ _ _ (stack_fits_slot _ hrsp0_ge hrsp0_le 8 (by omega))
      rw [hmem_slot8, hs7_slot8]
    have hf11 : e.fetch s11 = some i2a := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s11 42 i2a
        (by rw [hs11_mem]; exact hfc1_callerLoad) hs11_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = X86.step i2a s11 := ⟨_, rfl⟩
    have hs12 := step_dec_rsi s11 hs11.1
    rw [← hs12_def] at hs12
    have hs12_rip : s12.rip = e.base + 45#64 := by rw [hs12.2.2.1, hs11_rip, BitVec.add_assoc]; rfl
    have hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs12.2.2.2.2.2 .rsp (by decide), hs11_rsp]
    have hs12_mem : s12.mem = fc1.mem := by rw [hs12.2.1, hs11_mem]
    have hs12_rsi : s12.regs.get .rsi = BitVec.ofNat 64 (a.slot - 1) := by
      rw [hs12.2.2.2.2.1, hs11_rsi]
      apply BitVec.eq_of_toNat_eq
      have hpos := hent.2.2.1; have hlt := hent.2.2.2.1
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]; omega))]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.slot - 1 < 2 ^ 64)]
    have hf12 : e.fetch s12 = some i2d := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s12 45 i2d
        (by rw [hs12_mem]; exact hfc1_callerLoad) hs12_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = X86.step i2d s12 := ⟨_, rfl⟩
    have hs13 := step_xor_edx s12 hs12.1
    rw [← hs13_def] at hs13
    have hs13_rip : s13.rip = e.base + 47#64 := by rw [hs13.2.2.1, hs12_rip, BitVec.add_assoc]; rfl
    have hs13_rsp : s13.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs13.2.2.2.2.2 .rsp (by decide), hs12_rsp]
    have hs13_mem : s13.mem = fc1.mem := by rw [hs13.2.1, hs12_mem]
    have hf13 : e.fetch s13 = some i2f := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s13 47 i2f
        (by rw [hs13_mem]; exact hfc1_callerLoad) hs13_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = X86.step i2f s13 := ⟨_, rfl⟩
    have hs14 := step_load_rsp_disp .rcx 16#64 s13 hs13.1
    dsimp only at hs14
    rw [← hs14_def] at hs14
    have hs14_rip : s14.rip = e.base + 52#64 := by rw [hs14.2.2.1, hs13_rip, BitVec.add_assoc]; rfl
    have hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      rw [hs14.2.2.2.2.2 .rsp (by decide), hs13_rsp]
    have hs14_mem : s14.mem = fc1.mem := by rw [hs14.2.1, hs13_mem]
    have hs14_rcx : s14.regs.get .rcx = BitVec.ofNat 64 a.current_time_ms := by
      rw [hs14.2.2.2.2.1, hs13_mem, hs13_rsp]
      have hmem_slot16 : fc1.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 16#64) =
          s7.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 16#64) := by
        apply readSize_q_eq_of_bytes; intro j hj; exact hfc1_mem_slot 16 (by omega) j hj
      have hs7_slot16 : s7.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 16#64) =
          BitVec.ofNat 64 a.current_time_ms := by
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
          rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
        have h_eq : s7.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 16#64) =
            s4.mem.readSize .q ((e.cpu.regs.get .rsp - 40#64) + 16#64) := by
          apply readSize_q_eq_of_bytes; intro k hk
          rw [hs7.2.1, writeN_read_outside _ _ _ _ _ (fun j hj heq => by
            rw [hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)] at heq
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega),
              stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            omega)]
          rw [hs6.2.1, hs5.2.1]
        rw [h_eq, hs4_mem]
        exact readSize_q_writeN_self _ _ _ (stack_fits_slot _ hrsp0_ge hrsp0_le 16 (by omega))
      rw [hmem_slot16, hs7_slot16]
    have hf14 : e.fetch s14 = some (i34 disp2) := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s14 52 (i34 disp2)
        (by rw [hs14_mem]; exact hfc1_callerLoad) hs14_rip rfl (by rw [linkedBytes_size]; dsimp only [i34]; decide))
    obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = X86.step (i34 disp2) s14 := ⟨_, rfl⟩
    have hs15_can : canonical (s14.rip + 5#64 + disp2) = true := by
      have h1 : s14.rip + 5#64 + disp2 = calleeBase := by
        rw [hs14_rip]; dsimp only [disp2]; exact bv_disp2_cancel e.base calleeBase
      rw [h1]; exact hCalleeCanon
    have hs15 := step_call_rel s14 disp2 hs14.1 hs15_can
    rw [← hs15_def] at hs15
    have hs15_rip : s15.rip = calleeBase := by
      rw [hs15.2.2.1, hs14_rip]; dsimp only [disp2]; exact bv_disp2_cancel e.base calleeBase
    have hs15_rsp : s15.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
      rw [hs15.2.2.2.2.1, hs14_rsp]; exact bv_sub40_sub8 (e.cpu.regs.get .rsp)
    have hs15_rdi : s15.regs.get .rdi = BitVec.ofNat 64 a.store := by
      rw [hs15.2.2.2.2.2 .rdi (by decide), hs14.2.2.2.2.2 .rdi (by decide),
        hs13.2.2.2.2.2 .rdi (by decide), hs12.2.2.2.2.2 .rdi (by decide),
        hs11.2.2.2.2.2 .rdi (by decide), hs10_rdi]
    have hs15_rsi : s15.regs.get .rsi = BitVec.ofNat 64 (a.slot - 1) := by
      rw [hs15.2.2.2.2.2 .rsi (by decide), hs14.2.2.2.2.2 .rsi (by decide),
        hs13.2.2.2.2.2 .rsi (by decide), hs12_rsi]
    have hs15_rdx : s15.regs.get .rdx = 0#64 := by
      rw [hs15.2.2.2.2.2 .rdx (by decide), hs14.2.2.2.2.2 .rdx (by decide), hs13.2.2.2.2.1]
    have hs15_rcx : s15.regs.get .rcx = BitVec.ofNat 64 a.current_time_ms := by
      rw [hs15.2.2.2.2.2 .rcx (by decide), hs14_rcx]
    have hs15_df : s15.flags.df = false := by
      rw [hs15.2.2.2.1, hs14.2.2.2.1, hs13.2.2.2.1, hs12.2.2.2.1, hs11.2.2.2.1, hs10.2.2.2.1,
        hs9.2.2.1, hs8.2.2.2.1, hfc1_df]
    have hs15_mem_noStack : ∀ p, ¬stack e p → s15.mem.read p = m p := by
      intro p hp
      rw [hs15.2.1, writeN_read_outside _ _ _ _ _ (fun j hj heq => hp (within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound p (by
        rw [heq, hs14_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)]
        unfold Within
        rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)))]
      rw [hs14_mem]; exact hfc1_mem_noStack p hp
    have hs15_calleeLoad : bytesLoaded cBytes calleeBase s15.mem := by
      refine ⟨hCalleeLoad.1, fun k => ⟨(hCalleeLoad.2 k).1, ?_⟩⟩
      have hk_lt : k.val < 127 := by simpa [cBytes_size] using k.isLt
      have hns : ¬stack e (calleeBase + BitVec.ofNat 64 k.val) := fun hst =>
        hstack_no_callee _ hst (by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]; exact hk_lt)
      rw [hs15_mem_noStack _ hns, ← hadm.memory _]
      exact (hCalleeLoad.2 k).2
    have hs15_ret : s15.mem.readSize .q (s15.regs.get .rsp) = e.base + 57#64 := by
      rw [hs15_rsp, hs15.2.1, hs14_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp),
        readSize_q_writeN_self _ _ _ (stack_sub48_fits _ hrsp0_ge hrsp0_le), hs14_rip, BitVec.add_assoc]
      rfl
    have hs15_ret_can : canonical (s15.mem.readSize .q (s15.regs.get .rsp)) = true := by
      rw [hs15_ret]; exact hCanCaller 57 (by decide)
    have hs15_store_eq : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → s15.mem.read p = m p :=
      fun p hp => hs15_mem_noStack p fun hst => hstack_no_read p hst hp
    -- Call 2: lantern_is_within_slot_range(store, slot - 1, 0, current_time_ms)
    let eC2 : Contract.Env :=
      { base := calleeBase
        textSize := cBytes.size
        fetch := fetchAt cBytes cInstrAt calleeBase
        loaded := bytesLoaded cBytes calleeBase
        valid := True
        calleeName := e.calleeName
        cpu := s15
        authority := e.authority
        bound := 8
        entryOffset := 0 }
    have hc2Ent : IsWithinSlotRange.spec.entry s15.mem.read (toPrevArgs a) := by
      have hent2 := entry_toPrev hent
      have hdur2 : IsWithinSlotRange.slotDurationMs s15.mem.read (toPrevArgs a) =
          IsWithinSlotRange.slotDurationMs m (toPrevArgs a) :=
        u64At_eq_of_agree (by
          unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG
            IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
          omega)
          hent.2.1 hs15_store_eq
      have hdisp2 : IsWithinSlotRange.disparity s15.mem.read (toPrevArgs a) =
          IsWithinSlotRange.disparity m (toPrevArgs a) :=
        u64At_eq_of_agree (by
          unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG
            IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
          omega)
          hent.2.1 hs15_store_eq
      refine ⟨hent2.1, hent2.2.1, hent2.2.2.1, hent2.2.2.2.1, hent2.2.2.2.2.1, ?_, ?_⟩
      · rw [hdur2]; exact hent2.2.2.2.2.2.1
      · rw [hdisp2]; exact hent2.2.2.2.2.2.2
    have hc2Adm : Lantern.X86_64.lantern_is_within_slot_range.machine.admissible eC2 s15.mem.read (toPrevArgs a) := by
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
      refine
        { valid := trivial
          loaded := hs15_calleeLoad
          live := hs15.1
          pc := by dsimp [eC2]; rw [hs15_rip]; exact (BitVec.add_zero _).symm
          memory := fun _ => rfl
          argCount := by simp [IsWithinSlotRange.argsList]
          argFit := fun x hx => by
            simp only [IsWithinSlotRange.argsList, toPrevArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
            · have := hadm.argFit a.slot (by simp [argsList, IsCurrentOrNextSlot.argsList]); omega
            · decide
            · exact hadm.argFit a.current_time_ms (by simp [argsList, IsCurrentOrNextSlot.argsList])
          argValues := fun i hi => by
            match i with
            | 0 => exact hs15_rdi
            | 1 => exact hs15_rsi
            | 2 => exact hs15_rdx
            | 3 => exact hs15_rcx
            | n + 4 => simp [IsWithinSlotRange.argsList] at hi; omega
          direction := hs15_df
          aligned := by dsimp [eC2]; rw [hs15_rsp, stack_sub_48_toNat _ hrsp0_ge]; omega
          stackFits := by dsimp [eC2]; rw [hs15_rsp, stack_sub_48_toNat _ hrsp0_ge]; exact ⟨by omega, by omega⟩
          returnCanonical := hs15_ret_can
          stackApart := fun p hp => by
            have hst_p : stack e p :=
              within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _
                ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC2 hs15_rsp rfl p).mp hp)
            refine ⟨?_, ?_, False.elim⟩
            · intro hc; exact hstack_no_callee p hst_p hc
            · exact hstack_no_read p hst_p
          dataApart := fun _ h => False.elim h
          codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
          stackPerm := fun p hp => hadm.stackPerm p (within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _
            ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC2 hs15_rsp rfl p).mp hp))
          readPerm := fun p hp => hadm.readPerm p hp
          writePerm := fun _ h => False.elim h }
    obtain ⟨⟨fc2, runC2, trC2, hrunC2, hclC2, rfl⟩, hForallC2⟩ :=
      Lantern.X86_64.lantern_is_within_slot_range.equal eC2 s15.mem.read (toPrevArgs a) hc2Ent hc2Adm
    change Cpu at fc2
    obtain ⟨hGC2, hRetC2⟩ := hForallC2 fc2 (project eC2 fc2 trC2) ⟨trC2, hrunC2, hclC2, rfl⟩
    obtain ⟨hfc2_live, hfc2_obs_rsp, hfc2_calls, hfc2_reads, hfc2_writes⟩ :=
      callee_trace_info hb8 hrsp_stack hfit_store hcCan hs15.1 hs15_rdi hs15_rsp hs15_ret_can hrunC2 hclC2
    have hfc2_rip : fc2.rip = e.base + 57#64 := by
      have h1 := hRetC2.1; change fc2.rip = s15.mem.readSize .q (s15.regs.get .rsp) at h1; rw [h1, hs15_ret]
    have hfc2_rsp : fc2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
      have h1 := hRetC2.2.1; change fc2.regs.get .rsp = s15.regs.get .rsp + 8 at h1
      rw [h1, hs15_rsp]; exact bv_sub48_add8 (e.cpu.regs.get .rsp)
    have hfc2_df : fc2.flags.df = false := hRetC2.2.2.2
    have hfc2_mem_outside : ∀ p, ¬stack eC2 p → fc2.mem.read p = s15.mem.read p :=
      fun p hns => hGC2.unchanged p (fun h => h) (fun h => h) hns
    have hfc2_mem_noStack : ∀ p, ¬stack e p → fc2.mem.read p = m p := fun p hns =>
      (hfc2_mem_outside p fun hs => hns (within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _
        ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC2 hs15_rsp rfl p).mp hs))).trans (hs15_mem_noStack p hns)
    have hfc2_callerLoad : bytesLoaded (linkedBytes disp1 disp2) e.base fc2.mem := by
      refine ⟨hCallerLoad.1, fun k => ⟨(hCallerLoad.2 k).1, ?_⟩⟩
      have hk_lt : k.val < 62 := by simpa [linkedBytes_size] using k.isLt
      have hns : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst =>
        (hadm.stackApart _ hst).1 (by
          change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), hText]; exact hk_lt)
      rw [hfc2_mem_noStack _ hns, ← hadm.memory _]
      exact (hCallerLoad.2 k).2
    have hfc2_saved : ∀ g ∈ sysvCalleeSaved, fc2.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hg_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_rdi : g ≠ .rdi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_rsi : g ≠ .rsi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_rdx : g ≠ .rdx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_rcx : g ≠ .rcx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h1 := hRetC2.2.2.1 g hg
      change fc2.regs.get g = s15.regs.get g at h1
      rw [h1, hs15.2.2.2.2.2 g hg_rsp, hs14.2.2.2.2.2 g hg_rcx, hs13.2.2.2.2.2 g hg_rdx,
        hs12.2.2.2.2.2 g hg_rsi, hs11.2.2.2.2.2 g hg_rsi, hs10.2.2.2.2.2 g hg_rdi,
        hs9.2.2.2.1, hs8.2.2.2.2.2]
      exact hfc1_saved g hg
    have hfc2_ret_val : (fc2.regs.get .rax).toNat = IsWithinSlotRange.expectedFlag m (toPrevArgs a) := by
      have h1 : (fc2.regs.get .rax).toNat = IsWithinSlotRange.expectedFlag s15.mem.read (toPrevArgs a) :=
        hGC2.result.2
      have hlt := hent.2.2.2.1
      have hprev_lt : (toPrevArgs a).slot < 2 ^ 64 := by change a.slot - 1 < 2 ^ 64; omega
      rw [h1, IsWithinSlotRange.expectedFlag_eq _ _ hprev_lt (by simp [toPrevArgs]) hent.2.2.2.2.1,
        IsWithinSlotRange.expectedFlag_eq _ _ hprev_lt (by simp [toPrevArgs]) hent.2.2.2.2.1]
      have hdur2 := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_SLOT_DURATION_MS)
        (by
          unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG
            IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
          omega)
        hent.2.1 hs15_store_eq
      have hgen2 := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_GENESIS_TIME_MS)
        (by
          unfold IsWithinSlotRange.STORE_GENESIS_TIME_MS IsWithinSlotRange.STORE_FIXED
            IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE
          omega)
        hent.2.1 hs15_store_eq
      have hdisp2 := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
        (by
          unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG
            IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
          omega)
        hent.2.1 hs15_store_eq
      have hb_eq : IsWithinSlotRange.isWithinSlotRangeNat s15.mem.read (toPrevArgs a) =
          IsWithinSlotRange.isWithinSlotRangeNat m (toPrevArgs a) := by
        unfold IsWithinSlotRange.isWithinSlotRangeNat
        rw [decide_eq_decide]
        dsimp only [IsWithinSlotRange.slotDurationMs, IsWithinSlotRange.genesisTimeMs,
          IsWithinSlotRange.disparity, toPrevArgs] at hdur2 hgen2 hdisp2 ⊢
        rw [hdur2, hgen2, hdisp2]
      rw [hb_eq]
    -- Epilogue: add rsp, 40; ret
    have hf_fc2 : e.fetch fc2 = some i39 := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base fc2 57 i39
        hfc2_callerLoad hfc2_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = X86.step i39 fc2 := ⟨_, rfl⟩
    have hs16 := step_add_rsp fc2 hfc2_live
    rw [← hs16_def] at hs16
    have hs16_rip : s16.rip = e.base + 61#64 := by rw [hs16.2.2.1, hfc2_rip, BitVec.add_assoc]; rfl
    have hs16_rsp : s16.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs16.2.2.2.2.1, hfc2_rsp]; exact BitVec.sub_add_cancel _ _
    have hs16_mem : s16.mem = fc2.mem := hs16.2.1
    have hf16 : e.fetch s16 = some i3d := hAgreeCaller _ _
      (fetchAt_of_loaded (linkedBytes disp1 disp2) (instrAt disp1 disp2) e.base s16 61 i3d
        (by rw [hs16_mem]; exact hfc2_callerLoad) hs16_rip rfl (by rw [linkedBytes_size]; decide))
    obtain ⟨fFinal, hfFinal_def⟩ : ∃ fFinal, fFinal = X86.step i3d s16 := ⟨_, rfl⟩
    have hret_addr_eq : s16.mem.readSize .q (s16.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs16_mem, hs16_rsp]
      apply readSize_q_eq_of_bytes
      intro j hj
      have hnot_sub48 : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hw; unfold Within at hw
        rw [stack_sub_48_toNat _ hrsp0_ge, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
        omega
      have hnot_ec2 : ¬stack eC2 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hs; exact hnot_sub48 ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC2 hs15_rsp rfl _).mp hs)
      have hnot_ec1 : ¬stack eC1 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hs; exact hnot_sub48 ((within_sub48_eq_callee_stack _ hrsp0_ge hrsp0_le eC1 hs7_rsp rfl _).mp hs)
      have hns15 : fc2.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          s15.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := hfc2_mem_outside _ hnot_ec2
      have hs15_eq : s15.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          fc1.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        rw [hs15.2.1, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_sub48 (by
          rw [heq, hs14_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)]
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), stack_sub_48_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)),
          hs14_mem]
      have hfc1_eq : fc1.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          s7.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := hfc1_mem_outside _ hnot_ec1
      have hs7_eq : s7.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
          e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        have hnot_slot : ∀ off ≤ 24, ¬Within ((e.cpu.regs.get .rsp - 40#64) + BitVec.ofNat 64 off).toNat 8
            (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro off hoff hw; unfold Within at hw
          rw [stack_slot_toNat _ hrsp0_ge hrsp0_le off hoff, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hw
          omega
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
          rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2, hs3.2.2.2.2, hs2.2.2.2.2, hs1_rsp]
        rw [hs7.2.1, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_sub48 (by
          rw [heq, hs6_rsp, bv_sub40_sub8 (e.cpu.regs.get .rsp)]
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k), stack_sub_48_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [hs6.2.1, hs5.2.1, hs4_mem, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_slot 16 (by omega) (by
          rw [heq]; unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k),
            stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [hs3_mem, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_slot 8 (by omega) (by
          rw [heq]; unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k),
            stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
        rw [hs2_mem, writeN_read_outside _ _ _ _ _ (fun k hk heq => hnot_slot 0 (by omega) (by
          rw [heq]; unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 k),
            stack_slot_toNat _ hrsp0_ge hrsp0_le 0 (by omega), stack_sub_40_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))]
      rw [hns15, hs15_eq, hfc1_eq, hs7_eq]
    have hret_can : canonical (s16.mem.readSize .q (s16.regs.get .rsp)) = true := by
      rw [hret_addr_eq]; exact hadm.returnCanonical
    have hfFin := step_ret s16 hs16.1 hret_can
    rw [← hfFinal_def] at hfFin
    let trMid7 : List (Val × Instr) :=
      [(fc1.rip, i1c), (s8.rip, i1f), (s9.rip, i21), (s10.rip, i25), (s11.rip, i2a), (s12.rip, i2d), (s13.rip, i2f)]
    let trMid : List (Val × Instr) := trMid7 ++ [(s14.rip, i34 disp2)]
    let trPost : List (Val × Instr) := [(fc2.rip, i39), (s16.rip, i3d)]
    let trace := trPre ++ trC1 ++ trMid ++ trC2 ++ trPost
    have hrunMid : Run e.fetch fc1 trMid s15 := by
      dsimp only [trMid, trMid7]
      simp only [List.cons_append, List.nil_append]
      refine .step hfc1_live hf_fc1 ?_
      rw [← hs8_def]; refine .step hs8.1 hf8 ?_
      rw [← hs9_def]; refine .step hs9.1 hf9 ?_
      rw [← hs10_def]; refine .step hs10.1 hf10 ?_
      rw [← hs11_def]; refine .step hs11.1 hf11 ?_
      rw [← hs12_def]; refine .step hs12.1 hf12 ?_
      rw [← hs13_def]; refine .step hs13.1 hf13 ?_
      rw [← hs14_def]; refine .step hs14.1 hf14 ?_
      rw [← hs15_def]; exact .nil s15
    have hrunC2_lifted : Run e.fetch s15 trC2 fc2 := run_mono hAgreeCallee hrunC2
    have hrunPost : Run e.fetch fc2 trPost fFinal := by
      dsimp only [trPost]
      refine .step hfc2_live hf_fc2 ?_
      rw [← hs16_def]; refine .step hs16.1 hf16 ?_
      rw [← hfFinal_def]; exact .nil fFinal
    have hrunAll : Run e.fetch e.cpu trace fFinal :=
      run_append (run_append (run_append (run_append hrunPre hrunC1_lifted) hrunMid) hrunC2_lifted) hrunPost
    have hclPost : closes 0 trPost = true := by dsimp only [trPost, closes, isReturn, isCall, i39, i3d]; rfl
    have hclMidRest : closes 0 (trMid ++ trC2 ++ trPost) = true := by
      dsimp only [trMid, trMid7]
      simp only [List.cons_append, List.nil_append]
      exact closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl
        (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl
          (closes_cons_nonret rfl rfl (closes_append_call rfl rfl hclC2 hclPost)))))))
    have hclAll : closes 0 trace = true := by
      dsimp only [trace, trPre, trPro]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl
        (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl (closes_cons_nonret rfl rfl
          (closes_append_call rfl rfl hclC1 hclMidRest))))))
    have hobs_all : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu (trPre.map Prod.snd) ++ observe s7 (trC1.map Prod.snd) ++
        observe fc1 (trMid.map Prod.snd) ++ observe s15 (trC2.map Prod.snd) ++
        observe fc2 (trPost.map Prod.snd) := by
      dsimp only [trace]
      simp only [List.map_append, observe_append,
        run_foldl_eq hrunPre, run_foldl_eq hrunC1_lifted,
        run_foldl_eq hrunMid, run_foldl_eq hrunC2_lifted, List.append_assoc]
    have hMid_obs : observe fc1 (trMid.map Prod.snd) =
        [(fc1, i1c), (s8, i1f), (s9, i21), (s10, i25), (s11, i2a), (s12, i2d), (s13, i2f), (s14, i34 disp2)] := by
      simp only [trMid, trMid7, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
      rw [show observe fc1 [i1c, i1f, i21, i25, i2a, i2d, i2f, i34 disp2] =
            (fc1, i1c) :: observe (X86.step i1c fc1) [i1f, i21, i25, i2a, i2d, i2f, i34 disp2] from rfl, ← hs8_def,
        show observe s8 [i1f, i21, i25, i2a, i2d, i2f, i34 disp2] =
            (s8, i1f) :: observe (X86.step i1f s8) [i21, i25, i2a, i2d, i2f, i34 disp2] from rfl, ← hs9_def,
        show observe s9 [i21, i25, i2a, i2d, i2f, i34 disp2] =
            (s9, i21) :: observe (X86.step i21 s9) [i25, i2a, i2d, i2f, i34 disp2] from rfl, ← hs10_def,
        show observe s10 [i25, i2a, i2d, i2f, i34 disp2] =
            (s10, i25) :: observe (X86.step i25 s10) [i2a, i2d, i2f, i34 disp2] from rfl, ← hs11_def,
        show observe s11 [i2a, i2d, i2f, i34 disp2] =
            (s11, i2a) :: observe (X86.step i2a s11) [i2d, i2f, i34 disp2] from rfl, ← hs12_def,
        show observe s12 [i2d, i2f, i34 disp2] =
            (s12, i2d) :: observe (X86.step i2d s12) [i2f, i34 disp2] from rfl, ← hs13_def,
        show observe s13 [i2f, i34 disp2] =
            (s13, i2f) :: observe (X86.step i2f s13) [i34 disp2] from rfl, ← hs14_def]
      rfl
    have hPost_obs : observe fc2 (trPost.map Prod.snd) = [(fc2, i39), (s16, i3d)] := by
      simp only [trPost, List.map_cons, List.map_nil]
      rw [show observe fc2 [i39, i3d] =
            (fc2, i39) :: observe (X86.step i39 fc2) [i3d] from rfl, ← hs16_def]
      rfl
    have hMid_acc : accessList (observe fc1 (trMid.map Prod.snd)) =
        [⟨false, e.cpu.regs.get .rsp - 40#64, 8⟩,
         ⟨false, (e.cpu.regs.get .rsp - 40#64) + 8#64, 8⟩,
         ⟨false, (e.cpu.regs.get .rsp - 40#64) + 16#64, 8⟩,
         ⟨true, e.cpu.regs.get .rsp - 48#64, 8⟩] := by
      rw [hMid_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte, i1c, i1f, i21, i25, i2a, i2d, i2f, i34,
        List.nil_append, List.cons_append]
      rw [hs9_rsp, hs10_rsp, hs13_rsp, hs14_rsp, bv_sub40_sub_8]
      simp only [bv_add_zero]
    have hMid_reads : dataBytes e false (observe fc1 (trMid.map Prod.snd)) = [] := by
      rw [dataBytes, hMid_acc, List.filter_eq_nil_iff]
      intro p hp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
        show (true == false) = false from rfl, Bool.false_eq_true, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp
      have hst : stack e p := by
        rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 0 (by omega) _ (by
            unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_sub_40_toNat _ hrsp0_ge,
              stack_slot_toNat _ hrsp0_ge hrsp0_le 0 (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        · exact within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 8 (by omega) _ (by
            unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 8 (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
        · exact within_slot_in_stack _ hrsp0_ge hrsp0_le e rfl hbound 16 (by omega) _ (by
            unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_slot_toNat _ hrsp0_ge hrsp0_le 16 (by omega),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hst]
    have hMid_writes : dataBytes e true (observe fc1 (trMid.map Prod.snd)) = [] := by
      rw [dataBytes, hMid_acc, List.filter_eq_nil_iff]
      intro p hp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
        show (false == true) = false from rfl, Bool.false_eq_true, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hst : stack e (e.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) :=
        within_sub48_in_stack _ hrsp0_ge hrsp0_le e rfl hbound _ (by
          unfold Within; rw [BitVec.toNat_add _ (BitVec.ofNat 64 j), stack_sub_48_toNat _ hrsp0_ge,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hst]
    have hMid_calls : calls e (observe fc1 (trMid.map Prod.snd)) = ["lantern_is_within_slot_range"] := by
      have hc_call : callName e s14 (i34 disp2) = some "lantern_is_within_slot_range" := by
        unfold callName; dsimp only [i34]
        rw [show s14.rip + BitVec.ofNat 64 5 + disp2 = calleeBase by rw [hs14_rip]; dsimp only [disp2]; exact bv_disp2_cancel e.base calleeBase,
          hCalleeName]
      have hn0 : callName e fc1 i1c = none := rfl
      have hn1 : callName e s8 i1f = none := rfl
      have hn2 : callName e s9 i21 = none := rfl
      have hn3 : callName e s10 i25 = none := rfl
      have hn4 : callName e s11 i2a = none := rfl
      have hn5 : callName e s12 i2d = none := rfl
      have hn6 : callName e s13 i2f = none := rfl
      rw [hMid_obs]; unfold calls
      simp only [List.filterMap_cons, List.filterMap_nil, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hc_call]
    have hPost_acc : accessList (observe fc2 (trPost.map Prod.snd)) =
        [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      rw [hPost_obs]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf,
        dataAccesses, operandAccess, Option.getD_some, i39, i3d, List.nil_append]
      rw [hs16_rsp]
    have hPost_reads : dataBytes e false (observe fc2 (trPost.map Prod.snd)) = [] := by
      rw [dataBytes, hPost_acc, List.filter_eq_nil_iff]
      intro p hp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
        (stack_in_caller _ hrsp0_ge hrsp0_le e rfl hbound _).mpr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega)
      simp [hst]
    have hPost_writes : dataBytes e true (observe fc2 (trPost.map Prod.snd)) = [] := by
      rw [dataBytes, hPost_acc]
      simp only [List.filter_cons, List.filter_nil, show (false == true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, List.flatMap_nil]
    have hPost_calls : calls e (observe fc2 (trPost.map Prod.snd)) = [] := by
      have hn0 : callName e fc2 i39 = none := rfl
      have hn1 : callName e s16 i3d = none := rfl
      rw [hPost_obs]; unfold calls; simp only [List.filterMap_cons, List.filterMap_nil, hn0, hn1]
    have hMid_stk : ∀ x ∈ observe fc1 (trMid.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
      rw [hMid_obs]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfc1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs8.2.2.2.2.2, hfc1_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs9_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs10_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs11_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs12_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs13_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs14_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
    have hC2_stk : ∀ x ∈ observe s15 (trC2.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
      intro x hx
      rw [hfc2_obs_rsp x hx, hs15_rsp]
      have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 48#64) = 56#64 := bv_add8_sub48 (e.cpu.regs.get .rsp)
      rw [this]; decide
    have hPost_stk : ∀ x ∈ observe fc2 (trPost.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 56 := by
      rw [hPost_obs]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [hfc2_rsp]; have : e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 := bv_add8_sub40 (e.cpu.regs.get .rsp)
        rw [this]; decide
      · rw [hs16_rsp]; have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := bv_add8_sub_self (e.cpu.regs.get .rsp)
        rw [this]; decide
    have hC2_len : trC2.length ≤ 33 := hGC2.steps
    have hFinal_status : (fFinal.regs.get .rax).toNat = expectedFlag m a := by
      rw [hfFin.2.2.2.2.2 .rax (by decide), hs16.2.2.2.2.2 .rax (by decide), hfc2_ret_val,
        expectedFlag_eq_compose m a hent.2.2.1 hent.2.2.2.1 hent.2.2.2.2.1]
      simp [hcurr0]
    have hFinal_mem : ∀ p, ¬stack e p → fFinal.mem.read p = m p := fun p hns => by
      rw [hfFin.2.1, hs16_mem]; exact hfc2_mem_noStack p hns
    have hstore_nat : (BitVec.ofNat 64 a.store).toNat = a.store := by
      have hlt : a.store < 2 ^ 64 := hadm.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hGuar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e fFinal trace) :=
      { result := hFinal_status
        writes := fun p hp => by
          dsimp only [project] at hp
          rw [hobs_all, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
            hPre_writes, hfc1_writes, hMid_writes, hfc2_writes, hPost_writes] at hp
          cases hp
        reads := fun p hp => by
          dsimp only [project] at hp
          rw [hobs_all, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
            hPre_reads, hMid_reads, hPost_reads] at hp
          simp only [List.nil_append, List.append_nil, List.mem_append] at hp
          left
          rcases hp with hp | hp
          · have hr := hfc1_reads p hp; rw [hstore_nat] at hr; exact hr
          · have hr := hfc2_reads p hp; rw [hstore_nat] at hr; exact hr
        unchanged := fun p _ _ hns => hFinal_mem p hns
        rollback := fun _ p hs => by cases hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          dsimp only [project] at hc
          rw [hobs_all, calls_append, calls_append, calls_append, calls_append,
            hPre_calls, hfc1_calls, hMid_calls, hfc2_calls, hPost_calls] at hc
          simp only [List.append_nil, List.mem_append, List.mem_singleton] at hc
          rcases hc with rfl | rfl <;> simp [spec, IsCurrentOrNextSlot.spec]
        stack := by
          dsimp only [project]
          apply stackUse_le_of_all
          intro x hx
          rw [hobs_all, List.mem_append, List.mem_append, List.mem_append, List.mem_append] at hx
          rcases hx with (((hx | hx) | hx) | hx) | hx
          · exact hPre_stk x hx
          · exact hC1_stk x hx
          · exact hMid_stk x hx
          · exact hC2_stk x hx
          · exact hPost_stk x hx
        steps := by
          dsimp only [project, trace, stepBound]
          simp only [List.length_append, trPre, trPro, trMid, trMid7, trPost, List.length_cons, List.length_nil]
          omega
        effects := rfl }
    have hRet : Returned e fFinal :=
      ⟨by rw [hfFin.2.2.1, hret_addr_eq],
       by rw [hfFin.2.2.2.2.1, hs16_rsp]; rfl,
       fun g hg => by
         have hg_rsp : g ≠ .rsp := by
           simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
           rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
         rw [hfFin.2.2.2.2.2 g hg_rsp, hs16.2.2.2.2.2 g hg_rsp]
         exact hfc2_saved g hg,
       by rw [hfFin.2.2.2.1, hs16.2.2.2.1, hfc2_df]⟩
    have hCalls_eq : (project e fFinal trace).calls =
        ["lantern_is_within_slot_range", "lantern_is_within_slot_range"] := by
      dsimp only [project]
      rw [hobs_all, calls_append, calls_append, calls_append, calls_append,
        hPre_calls, hfc1_calls, hMid_calls, hfc2_calls, hPost_calls]
      simp
    refine ⟨fFinal, trace, hrunAll, hclAll, hGuar, hRet, ?_, calleeBase, trC1, s7, fc1, s15, fc2, trC2,
      hs7_rip, hs7_rdi, hs7_rsi, hs7_rdx, hs7_rcx, hs7_rsp, hs7.1, hs7_calleeLoad, hs7_store_eq, hrunC1, hclC1,
      Or.inr ⟨hcurr0, hs15_rip, hs15_rdi, hs15_rsi, hs15_rdx, hs15_rcx, hs15_rsp, hs15.1, hs15_calleeLoad,
        hs15_store_eq, hrunC2, hclC2, ?_, ?_⟩⟩
    · rw [hCalls_eq]; simp [hcurr0]
    · rw [hobs_all]
      change accessList (observe e.cpu (trPre.map Prod.snd) ++ observe s7 (trC1.map Prod.snd) ++
          observe fc1 (trMid.map Prod.snd) ++ observe s15 (trC2.map Prod.snd) ++
          observe fc2 (trPost.map Prod.snd)) = _
      unfold accessList
      rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append]
      change accessList (observe e.cpu (trPre.map Prod.snd)) ++
          accessList (observe s7 (trC1.map Prod.snd)) ++
          accessList (observe fc1 (trMid.map Prod.snd)) ++
          accessList (observe s15 (trC2.map Prod.snd)) ++
          accessList (observe fc2 (trPost.map Prod.snd)) = _
      rw [hPre_acc, hMid_acc, hPost_acc]
      simp only [List.append_assoc]
      rfl
    · dsimp only [trace, trPre, trPro, trMid, trMid7, trPost]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hb⟩
  obtain ⟨f, tr, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hb
  refine ⟨⟨f, project e f tr, tr, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

set_option maxHeartbeats 800000 in
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hnonsec hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  obtain ⟨f₁', tr₁, hrun₁, hcl₁, _, _, hcalls₁,
    cb₁, trC1₁, s7₁, fc1₁, s15₁, fc2₁, trC2₁,
    h7rip₁, h7rdi₁, h7rsi₁, h7rdx₁, h7rcx₁, h7rsp₁, h7live₁, h7load₁, h7mem₁, h7run₁, h7cl₁, hbranch₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂, hrun₂, hcl₂, _, _, hcalls₂,
    cb₂, trC1₂, s7₂, fc1₂, s15₂, fc2₂, trC2₂,
    h7rip₂, h7rdi₂, h7rsi₂, h7rdx₂, h7rcx₂, h7rsp₂, h7live₂, h7load₂, h7mem₂, h7run₂, h7cl₂, hbranch₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr₁', hr₁', hc₁', rfl⟩
  rcases hex2 with ⟨tr₂', hr₂', hc₂', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hr₁' hc₁'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hr₂' hc₂'
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _, _⟩
  have hagree : ∀ p, Within a.store IsWithinSlotRange.STORE_FIXED p → m₁ p = m₂ p :=
    fun p hp => hnonsec p hp (by simp [spec, IsCurrentOrNextSlot.spec])
  have hdur_eq := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_SLOT_DURATION_MS)
    (by
      unfold IsWithinSlotRange.STORE_SLOT_DURATION_MS IsWithinSlotRange.STORE_CONFIG
        IsWithinSlotRange.CONFIG_SLOT_DURATION_MS IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
      omega)
    hent1.2.1 hagree
  have hgen_eq := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_GENESIS_TIME_MS)
    (by
      unfold IsWithinSlotRange.STORE_GENESIS_TIME_MS IsWithinSlotRange.STORE_FIXED
        IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE
      omega)
    hent1.2.1 hagree
  have hdisp_eq := u64At_eq_of_agree (base := a.store) (off := IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY)
    (by
      unfold IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_CONFIG
        IsWithinSlotRange.CONFIG_MAXIMUM_GOSSIP_CLOCK_DISPARITY IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.CONFIG_SIZE
      omega)
    hent1.2.1 hagree
  have hcurr_flag_eq :
      IsWithinSlotRange.expectedFlag m₁ (toCurrArgs a) =
      IsWithinSlotRange.expectedFlag m₂ (toCurrArgs a) := by
    rw [IsWithinSlotRange.expectedFlag_eq _ _ (entry_toCurr hent1).2.2.1 (by simp [toCurrArgs]) (entry_toCurr hent1).2.2.2.2.1,
      IsWithinSlotRange.expectedFlag_eq _ _ (entry_toCurr hent2).2.2.1 (by simp [toCurrArgs]) (entry_toCurr hent2).2.2.2.2.1]
    have hb_eq : IsWithinSlotRange.isWithinSlotRangeNat m₁ (toCurrArgs a) =
        IsWithinSlotRange.isWithinSlotRangeNat m₂ (toCurrArgs a) := by
      unfold IsWithinSlotRange.isWithinSlotRangeNat
      rw [decide_eq_decide]
      dsimp only [IsWithinSlotRange.slotDurationMs, IsWithinSlotRange.genesisTimeMs,
        IsWithinSlotRange.disparity, toCurrArgs] at hdur_eq hgen_eq hdisp_eq ⊢
      rw [hdur_eq, hgen_eq, hdisp_eq]
    rw [hb_eq]
  have hstore_nat : (BitVec.ofNat 64 a.store).toNat = a.store := by
    have hlt : a.store < 2 ^ 64 := hadm1.argFit a.store (by simp [argsList, IsCurrentOrNextSlot.argsList])
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hfit_store : Fits (BitVec.ofNat 64 a.store).toNat IsWithinSlotRange.STORE_FIXED := by
    rw [hstore_nat]; exact hent1.2.1
  have hfilt_eq : ∀ xs : List Lantern.Reference.Address,
      xs.filter (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    intro xs; apply List.filter_congr; intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      rw [decide_eq_decide]; simp [code, hbase, hts]
    rw [hs, hc]
  have hsim1 : CalleeSim cb₁ cb₂ (BitVec.ofNat 64 a.store) 0 s7₁ s7₂ :=
    ⟨by omega,
     by rw [h7rip₁]; bv_omega,
     by rw [h7rip₂]; bv_omega,
     h7live₁, h7live₂, h7rdi₁, h7rdi₂, by rw [h7rsi₁, h7rsi₂], by rw [h7rdx₁, h7rdx₂],
     by rw [h7rcx₁, h7rcx₂], by rw [h7rsp₁, h7rsp₂, hrsp],
     fun h => absurd h (by omega), fun h => absurd h (by omega),
     fun ⟨h, _⟩ => absurd h (by omega), fun h => absurd h (by omega),
     fun p hp => by
       rw [hstore_nat] at hp
       rw [h7mem₁ p hp, h7mem₂ p hp, hagree p hp]⟩
  obtain ⟨hobsC1_eq, hlenC1_eq⟩ :=
    callee_sim_obs_eq hfit_store h7load₁ h7load₂ hsim1 h7run₁ h7cl₁ h7run₂ h7cl₂
  by_cases hcurr : IsWithinSlotRange.expectedFlag m₁ (toCurrArgs a) ≠ 0
  · have hcurr₂ : IsWithinSlotRange.expectedFlag m₂ (toCurrArgs a) ≠ 0 := by
      rw [← hcurr_flag_eq]; exact hcurr
    rcases hbranch₁ with ⟨_, hacc₁, hlen₁⟩ | ⟨h0, _⟩
    · rcases hbranch₂ with ⟨_, hacc₂, hlen₂⟩ | ⟨h0, _⟩
      · have hcalls_eq : (project e₁ f₁' tr₁).calls = (project e₂ f₂' tr₂).calls := by
          rw [hcalls₁, hcalls₂]; simp [hcurr, hcurr₂]
        have hacc_eq : accessList (observe e₁.cpu (tr₁.map Prod.snd)) =
            accessList (observe e₂.cpu (tr₂.map Prod.snd)) := by
          rw [hacc₁, hacc₂, hrsp, hobsC1_eq]
        refine ⟨?_, ?_, hcalls_eq, rfl, ?_⟩
        · simp only [project, dataBytes]; rw [hacc_eq]; exact hfilt_eq _
        · simp only [project, dataBytes]; rw [hacc_eq]; exact hfilt_eq _
        · simp only [project, hlen₁, hlen₂, hlenC1_eq]
      · exact absurd h0 hcurr₂
    · exact absurd h0 hcurr
  · have hcurr0₁ : IsWithinSlotRange.expectedFlag m₁ (toCurrArgs a) = 0 := Classical.not_not.mp hcurr
    have hcurr0₂ : IsWithinSlotRange.expectedFlag m₂ (toCurrArgs a) = 0 := by
      rw [← hcurr_flag_eq]; exact hcurr0₁
    rcases hbranch₁ with ⟨hc, _⟩ | ⟨_, h15rip₁, h15rdi₁, h15rsi₁, h15rdx₁, h15rcx₁, h15rsp₁,
        h15live₁, h15load₁, h15mem₁, h15run₁, h15cl₁, hacc₁, hlen₁⟩
    · exact absurd hcurr0₁ hc
    · rcases hbranch₂ with ⟨hc, _⟩ | ⟨_, h15rip₂, h15rdi₂, h15rsi₂, h15rdx₂, h15rcx₂, h15rsp₂,
          h15live₂, h15load₂, h15mem₂, h15run₂, h15cl₂, hacc₂, hlen₂⟩
      · exact absurd hcurr0₂ hc
      · have hsim2 : CalleeSim cb₁ cb₂ (BitVec.ofNat 64 a.store) 0 s15₁ s15₂ :=
          ⟨by omega,
           by rw [h15rip₁]; bv_omega,
           by rw [h15rip₂]; bv_omega,
           h15live₁, h15live₂, h15rdi₁, h15rdi₂, by rw [h15rsi₁, h15rsi₂], by rw [h15rdx₁, h15rdx₂],
           by rw [h15rcx₁, h15rcx₂], by rw [h15rsp₁, h15rsp₂, hrsp],
           fun h => absurd h (by omega), fun h => absurd h (by omega),
           fun ⟨h, _⟩ => absurd h (by omega), fun h => absurd h (by omega),
           fun p hp => by
             rw [hstore_nat] at hp
             rw [h15mem₁ p hp, h15mem₂ p hp, hagree p hp]⟩
        obtain ⟨hobsC2_eq, hlenC2_eq⟩ :=
          callee_sim_obs_eq hfit_store h15load₁ h15load₂ hsim2 h15run₁ h15cl₁ h15run₂ h15cl₂
        have hcalls_eq : (project e₁ f₁' tr₁).calls = (project e₂ f₂' tr₂).calls := by
          rw [hcalls₁, hcalls₂]; simp [hcurr0₁, hcurr0₂]
        have hacc_eq : accessList (observe e₁.cpu (tr₁.map Prod.snd)) =
            accessList (observe e₂.cpu (tr₂.map Prod.snd)) := by
          rw [hacc₁, hacc₂, hrsp, hobsC1_eq, hobsC2_eq]
        refine ⟨?_, ?_, hcalls_eq, rfl, ?_⟩
        · simp only [project, dataBytes]; rw [hacc_eq]; exact hfilt_eq _
        · simp only [project, dataBytes]; rw [hacc_eq]; exact hfilt_eq _
        · simp only [project, hlen₁, hlen₂, hlenC1_eq, hlenC2_eq]

section Witness

private abbrev nvCallerBase : Val := 0x1000#64
private abbrev nvCalleeBase : Val := 0x2000#64
private abbrev nvDisp1 : Val := nvCalleeBase - (nvCallerBase + 28#64)
private abbrev nvDisp2 : Val := nvCalleeBase - (nvCallerBase + 57#64)
private abbrev nvCallerBytes : ByteArray := linkedBytes nvDisp1 nvDisp2
private abbrev nvRsp : Val := 0x10008#64
private abbrev nvStore : Nat := 0x20000

private def nvArgs : Args := ⟨nvStore, 1, 1000⟩

private def nvCodeMem : Mem :=
  { bytes :=
      ((List.range nvCallerBytes.size).map fun i => (nvCallerBase + BitVec.ofNat 64 i, nvCallerBytes[i]!.toBitVec)) ++
      ((List.range cBytes.size).map fun i => (nvCalleeBase + BitVec.ofNat 64 i, cBytes[i]!.toBitVec)) }

private def nvMem : Mem :=
  nvCodeMem.write (BitVec.ofNat 64 (nvStore + IsWithinSlotRange.STORE_SLOT_DURATION_MS)) 1#8

private def nvAuth : Authority :=
  { readable := fun p =>
      (p - nvCallerBase).toNat < 62 ∨ (p - nvCalleeBase).toNat < 127 ∨
      Within nvStore IsWithinSlotRange.STORE_FIXED p ∨
      (p - (nvRsp + 8#64 - 56#64)).toNat < 56
    writable := fun p => (p - (nvRsp + 8#64 - 56#64)).toNat < 56
    executable := fun p => (p - nvCallerBase).toNat < 62 ∨ (p - nvCalleeBase).toNat < 127 }

private def nvCpu : Cpu :=
  { regs := ({} : Regs)
      |>.set .rdi (BitVec.ofNat 64 nvArgs.store)
      |>.set .rsi (BitVec.ofNat 64 nvArgs.slot)
      |>.set .rdx (BitVec.ofNat 64 nvArgs.current_time_ms)
      |>.set .rsp nvRsp
    rip := nvCallerBase
    flags := {}
    mem := nvMem
    ms := none }

private def nvEnv : Contract.Env :=
  { textSize := bytes0.size
    entryOffset := 0
    valid := True
    authority := nvAuth
    base := nvCallerBase
    cpu := nvCpu
    bound := spec.stackBound .x86_64 nvMem.read nvArgs
    calleeName := fun q => if q = nvCalleeBase then "lantern_is_within_slot_range" else ""
    fetch := combinedFetch nvDisp1 nvDisp2 nvCallerBase nvCalleeBase
    loaded := fun mem => bytesLoaded nvCallerBytes nvCallerBase mem ∧
      bytesLoaded cBytes nvCalleeBase mem }

set_option maxRecDepth 262144 in
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hCallerLoad : bytesLoaded nvCallerBytes nvCallerBase nvMem := by
    refine ⟨by rw [linkedBytes_size]; decide, fun k => ⟨?_, ?_⟩⟩
    · have hk_lt : k.val < 62 := by simpa [linkedBytes_size] using k.isLt
      have hDec : ∀ j : Fin 62, canonical (nvCallerBase + BitVec.ofNat 64 j.val) = true := by decide
      exact hDec ⟨k.val, hk_lt⟩
    · have hk_lt : k.val < 62 := by simpa [linkedBytes_size] using k.isLt
      have hDec : ∀ j : Fin 62,
          nvMem.read (nvCallerBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (nvCallerBytes[j.val]!).toNat := by
        decide
      simpa using hDec ⟨k.val, hk_lt⟩
  have hCalleeLoad : bytesLoaded cBytes nvCalleeBase nvMem := by
    refine ⟨by rw [cBytes_size]; decide, fun k => ⟨?_, ?_⟩⟩
    · have hk_lt : k.val < 127 := by simpa [cBytes_size] using k.isLt
      have hDec : ∀ j : Fin 127, canonical (nvCalleeBase + BitVec.ofNat 64 j.val) = true := by decide
      exact hDec ⟨k.val, hk_lt⟩
    · have hk_lt : k.val < 127 := by simpa [cBytes_size] using k.isLt
      have hDec : ∀ j : Fin 127,
          nvMem.read (nvCalleeBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (cBytes[j.val]!).toNat := by
        decide
      simpa using hDec ⟨k.val, hk_lt⟩
  have hdur_pos : 0 < IsWithinSlotRange.slotDurationMs nvMem.read (toCurrArgs nvArgs) := by
    unfold IsWithinSlotRange.slotDurationMs u64At readLE byteAt
    have h0 : nvMem.read (BitVec.ofNat 64 ((toCurrArgs nvArgs).store + IsWithinSlotRange.STORE_SLOT_DURATION_MS)) = 1#8 := by
      decide
    rw [h0]
    have h1 : (⟨1#8⟩ : UInt8).toNat = 1 := rfl
    rw [h1]; omega
  have hdisp0 : IsWithinSlotRange.disparity nvMem.read (toCurrArgs nvArgs) = 0 := by
    unfold IsWithinSlotRange.disparity u64At
    have hDec : ∀ k : Fin 8,
        (byteAt nvMem.read ((toCurrArgs nvArgs).store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k.val)).toNat = 0 := by
      decide
    have hstep : ∀ w k, k + w ≤ 8 →
        readLE nvMem.read ((toCurrArgs nvArgs).store + IsWithinSlotRange.STORE_MAXIMUM_GOSSIP_CLOCK_DISPARITY + k) w = 0 := by
      intro w
      induction w with
      | zero => intro k _; rfl
      | succ w ih =>
        intro k hk
        unfold readLE
        rw [hDec ⟨k, by omega⟩]
        have htail := ih (k + 1) (by omega)
        rw [← Nat.add_assoc] at htail
        rw [htail]
    exact hstep 8 0 (by omega)
  have hclk : nvArgs.current_time_ms + IsWithinSlotRange.disparity nvMem.read (toCurrArgs nvArgs) < 2 ^ 64 - 1 := by
    rw [hdisp0]; decide
  have hent : spec.entry nvMem.read nvArgs :=
    ⟨by decide, by unfold Fits IsWithinSlotRange.STORE_FIXED IsWithinSlotRange.STORE_CONFIG IsWithinSlotRange.CONFIG_SIZE nvArgs nvStore; decide,
     by decide, by decide, by decide, hdur_pos, hclk⟩
  have hfix : fixEnv nvEnv := by
    refine ⟨rfl, rfl, rfl, nvCalleeBase, by decide, by decide, rfl, by decide, ?_, ?_, rfl, rfl⟩
    · intro q hq
      rw [cBytes_size] at hq
      exact ⟨Or.inr (Or.inl hq), Or.inr hq, by
        change ¬(q - (nvRsp + 8#64 - 56#64)).toNat < 56
        bv_omega⟩
    · intro q hc
      change (q - nvCallerBase).toNat < bytes0.size at hc
      rw [bytes0_size] at hc
      rw [cBytes_size]
      bv_omega
  refine ⟨nvEnv, nvMem.read, nvArgs, hent, ⟨hfix, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := ⟨hCallerLoad, hCalleeLoad⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, IsCurrentOrNextSlot.argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, IsCurrentOrNextSlot.argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (nvRsp + 8#64 - BitVec.ofNat 64 56)).toNat < 56 at hp
        have hsp : nvRsp + 8#64 - BitVec.ofNat 64 56 = 0xffd8#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0xffd8#64).toNat = 0xffd8 from rfl] at hp
        have hp_nat : 0xffd8 ≤ p.toNat ∧ p.toNat < 0x10010 := by have plt := p.isLt; omega
        refine ⟨?_, ?_, False.elim⟩
        · change ¬(p - nvCallerBase).toNat < bytes0.size; rw [bytes0_size]; bv_omega
        · rintro ⟨h1, h2⟩
          dsimp only [nvArgs] at h1 h2
          dsimp only [nvStore, IsWithinSlotRange.STORE_FIXED, IsWithinSlotRange.STORE_CONFIG, IsWithinSlotRange.CONFIG_SIZE] at h1 h2
          omega
      dataApart := fun _ h => False.elim h
      codePerm := fun p hp => by
        change (p - nvCallerBase).toNat < bytes0.size at hp
        rw [bytes0_size] at hp
        exact ⟨Or.inl hp, Or.inl hp⟩
      stackPerm := fun p hp => by
        change (p - (nvRsp + 8#64 - BitVec.ofNat 64 56)).toNat < 56 at hp
        exact ⟨Or.inr (Or.inr (Or.inr hp)), hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun _ h => False.elim h }

end Witness

end Lantern.Proofs.X86_64.lantern_is_current_or_next_slot

namespace Lantern.X86_64.lantern_is_current_or_next_slot

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsCurrentOrNextSlot.Args :=
  Lantern.Proofs.X86_64.lantern_is_current_or_next_slot.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsCurrentOrNextSlot.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_current_or_next_slot.stepBound

abbrev equal :
    Lantern.Reference.IsCurrentOrNextSlot.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_current_or_next_slot.equal

abbrev publicTrace :
    Lantern.Reference.IsCurrentOrNextSlot.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_current_or_next_slot.publicTrace

abbrev nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsCurrentOrNextSlot.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_current_or_next_slot.nonVacuity

end Lantern.X86_64.lantern_is_current_or_next_slot
