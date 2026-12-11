import X86.Theorems
import LanternReference.GetValidatorChurnLimit
import LanternReference.GetValidatorActivationChurnLimit
import LanternModels.X86_64.lantern_get_validator_churn_limitImage
import LanternModels.X86_64.lantern_get_validator_activation_churn_limitImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_get_validator_churn_limit.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_get_validator_activation_churn_limit` (`deneb` × `mainnet`/`minimal`,
61 bytes, `rel32` call at `+0x13` to `lantern_get_validator_churn_limit`).
-/
namespace Lantern.X86_64.lantern_get_validator_activation_churn_limit

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_validator_activation_churn_limit
open Lantern.Reference
open Lantern.Reference.GetValidatorActivationChurnLimit
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetValidatorActivationChurnLimit.spec
abbrev argsList := Lantern.Reference.GetValidatorActivationChurnLimit.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  32 + 10 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)

private abbrev cBytes (p : Preset) : ByteArray :=
  Lantern.X86_64.lantern_get_validator_churn_limit.presetBytes p

private abbrev cInstrAt (p : Preset) : Nat → Option Instr :=
  Lantern.X86_64.lantern_get_validator_churn_limit.instrAt p

private theorem cBytes_size (p : Preset) : (cBytes p).size = 91 := by
  cases p <;> decide

private abbrev i0  : Instr := ⟨.bin .sub .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i4  : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi false), 4⟩
private abbrev i8  : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8#64 }) (.reg .rdx false), 5⟩
private abbrev i13 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 16#64 }, 5⟩
private abbrev i18 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev i23 : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsp }), 4⟩
private abbrev i27 : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private abbrev i32 : Instr :=
  ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi, disp := BitVec.ofNat 64 maxPerEpochActivationChurnLimitOffset }), 7⟩
private abbrev i39 : Instr := ⟨.bin .cmp .q (.reg .rax false) (.reg .rcx false), 3⟩
private abbrev i42 : Instr := ⟨.cmov .a .q .rax (.reg .rcx false), 4⟩
private abbrev i46 : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private abbrev i51 : Instr := ⟨.mov .q (.mem { base := some .rcx }) (.reg .rax false), 3⟩
private abbrev i54 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i56 : Instr := ⟨.bin .add .q (.reg .rsp false) (.imm 40#64), 4⟩
private abbrev i60 : Instr := ⟨.ret, 1⟩

def instrAt (disp : Val) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 13 => some i13
  | 18 => some (i18 disp)
  | 23 => some i23
  | 27 => some i27
  | 32 => some i32
  | 39 => some i39
  | 42 => some i42
  | 46 => some i46
  | 51 => some i51
  | 54 => some i54
  | 56 => some i56
  | 60 => some i60
  | _  => none

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[0x48, 0x83, 0xec, 0x28, 0x48, 0x89, 0x34, 0x24, 0x48, 0x89, 0x54, 0x24, 0x08] ++
  ByteArray.mk #[0x48, 0x8d, 0x54, 0x24, 0x10, 0xe8,
    UInt8.ofNat disp.toNat, UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16), UInt8.ofNat (disp.toNat >>> 24)] ++
  ByteArray.mk #[0x48, 0x8b, 0x34, 0x24, 0x48, 0x8b, 0x44, 0x24, 0x10] ++
  ByteArray.mk #[0x48, 0x8b, 0x8e, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x48, 0x0f, 0x47, 0xc1] ++
  ByteArray.mk #[0x48, 0x8b, 0x4c, 0x24, 0x08, 0x48, 0x89, 0x01, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0xc3]

private theorem bytes0_size : bytes0.size = 61 := rfl
private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 61 := by
  simp [linkedBytes, ByteArray.size]

def combinedFetch (disp callerBase calleeBase : Val) (p : Preset) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp) (instrAt disp) callerBase s with
  | some i => some i
  | none => fetchAt (cBytes p) (cInstrAt p) calleeBase s

def HasCalleePreset (e : Lantern.Proofs.X86_64.Contract.Env) (p : Preset) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 23#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.calleeName calleeBase = "lantern_get_validator_churn_limit" ∧
    canonical calleeBase = true ∧
    (∀ q, (q - calleeBase).toNat < (cBytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes p).size)) ∧
    e.fetch = combinedFetch disp e.base calleeBase p ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      bytesLoaded (cBytes p) calleeBase mem)

def fixEnv (e : Lantern.Proofs.X86_64.Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Fetch, Trace & Memory Helpers -/

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    n < (linkedBytes disp).size := by
  by_cases hlt : n < 61
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem cInstrAt_lt {p : Preset} {n : Nat} {i : Instr} (h : cInstrAt p n = some i) :
    n < (cBytes p).size := by
  rw [cBytes_size]
  by_cases hlt : n < 91
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [cInstrAt, Lantern.X86_64.lantern_get_validator_churn_limit.instrAt] at h

private theorem fetchAt_caller_agree (disp base calleeBase : Val) (p : Preset) (s : Cpu) (i : Instr)
    (hf : fetchAt (linkedBytes disp) (instrAt disp) base s = some i) :
    combinedFetch disp base calleeBase p s = some i := by
  simp [combinedFetch, hf]

private theorem fetchAt_callee_agree (disp base calleeBase : Val) (p : Preset)
    (hdisj : ∀ q, (q - base).toNat < bytes0.size → ¬((q - calleeBase).toNat < (cBytes p).size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt (cBytes p) (cInstrAt p) calleeBase s = some i) :
    combinedFetch disp base calleeBase p s = some i := by
  have hmemC : (s.rip - calleeBase).toNat < (cBytes p).size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : cInstrAt p (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact cInstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m₁ (addr (a + j)) = m₂ (addr (a + j))) :
    u64At m₁ a = u64At m₂ a := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [u64At, readLE, byteAt, addr, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  simp only [Nat.add_assoc]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readSize_q_of_agree (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 8) (h : ∀ j < 8, mem.read (addr (a + j)) = m (addr (a + j))) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  rw [readSize_q_eq_ofNat_u64At mem mem.read a (fun _ => rfl) hfit, u64At_eq_of_agree mem.read m a h]

private theorem bytesLoaded_of_agree {bytes : ByteArray} {base : Val} {mem1 mem2 : Mem}
    (hload : bytesLoaded bytes base mem1)
    (h : ∀ k : Fin bytes.size, mem2.read (base + BitVec.ofNat 64 k.val) = mem1.read (base + BitVec.ofNat 64 k.val)) :
    bytesLoaded bytes base mem2 := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, (h k).trans (hload.2 k).2⟩⟩

private theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hc : isCall p.2 = false) (hr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hc, hr]

private theorem closes_call_compose {tPre tC tPost : List (Val × Instr)} {pCall : Val × Instr}
    (hpre : ∀ x ∈ tPre, isCall x.2 = false ∧ isReturn x.2 = false)
    (hcall : isCall pCall.2 = true)
    (hret : isReturn pCall.2 = false)
    (hclC : closes 0 tC = true)
    (hclPost : closes 0 tPost = true) :
    closes 0 (tPre ++ pCall :: (tC ++ tPost)) = true := by
  induction tPre with
  | nil =>
    simp only [List.nil_append, closes, hret, hcall, Bool.false_eq_true, ↓reduceIte]
    have hcomp : ∀ (d : Nat) (t1 t2 : List (Val × Instr)),
        closes d t1 = true → closes (d + 1) (t1 ++ t2) = closes 0 t2 := by
      intro d t1
      induction t1 generalizing d with
      | nil => intro _ h; simp [closes] at h
      | cons y ys ih =>
        intro t2 h
        by_cases hyr : isReturn y.2 = true
        · cases d with
          | zero =>
            simp only [closes, hyr, ↓reduceIte, List.isEmpty_iff] at h
            subst h
            simp [closes, hyr]
          | succ d' =>
            simp only [closes, hyr, ↓reduceIte] at h
            simp only [List.cons_append, closes, hyr, ↓reduceIte]
            exact ih d' t2 h
        · have hyrf : isReturn y.2 = false := Bool.eq_false_iff.mpr hyr
          by_cases hyc : isCall y.2 = true
          · simp only [closes, hyrf, Bool.false_eq_true, ↓reduceIte, hyc] at h
            simp only [List.cons_append, closes, hyrf, Bool.false_eq_true, ↓reduceIte, hyc]
            exact ih (d + 1) t2 h
          · have hycf : isCall y.2 = false := Bool.eq_false_iff.mpr hyc
            simp only [closes, hyrf, Bool.false_eq_true, ↓reduceIte, hycf] at h
            simp only [List.cons_append, closes, hyrf, Bool.false_eq_true, ↓reduceIte, hycf]
            exact ih d t2 h
    rw [hcomp 0 tC tPost hclC, hclPost]
  | cons x xs ih =>
    obtain ⟨hxc, hxr⟩ := hpre x (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hxr, hxc, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy))

private theorem val_sub_toNat_lt {a : Val} {n : Nat} (hge : n ≤ a.toNat) (hle : a.toNat ≤ 2 ^ 64 - 8) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have hn : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  omega

private theorem val_sub_add_off {a : Val} {n k : Nat} (hge : n ≤ a.toNat)
    (hle : a.toNat + 8 ≤ 2 ^ 64) (hk : k < n + 8) :
    (a - BitVec.ofNat 64 n + BitVec.ofNat 64 k).toNat = a.toNat - n + k := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hsub : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := val_sub_toNat_lt hge (by omega)
  have hk' : k < 2 ^ 64 := by omega
  have hsum : a.toNat - n + k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hsum]

private theorem val_sub_48_aligned (rsp : Val) (hge : 48 ≤ rsp.toNat) (hal : rsp.toNat % 16 = 8) :
    (rsp - 48#64).toNat % 16 = 8 := by
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := val_sub_toNat_lt hge (by omega)
  rw [hsub]; omega

private theorem val_sub_48_stackFits (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    8 ≤ (rsp - 48#64).toNat + 8 ∧ (rsp - 48#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := val_sub_toNat_lt hge (by omega)
  rw [hsub]; omega

private theorem stack_sub_caller (rsp : Val)
    (p : Lantern.Reference.Address) (hp : (p - (rsp - 48#64 + 8 - 8#64)).toNat < 8) :
    (p - (rsp + 8 - 56#64)).toNat < 56 := by
  have h1 : rsp - 48#64 + 8 - 8#64 = rsp - 48#64 := by bv_omega
  have h2 : rsp + 8 - 56#64 = rsp - 48#64 := by bv_omega
  rw [h1] at hp
  rw [h2]
  omega

private theorem slot_in_caller_stack (rsp : Val) (hrsp : 48 ≤ rsp.toNat) (off : Nat) (hoff : off + 8 ≤ 56)
    (p : Lantern.Reference.Address) (hp : Within (rsp.toNat - 48 + off) 8 p) :
    (p - (rsp + 8 - 56#64)).toNat < 56 := by
  have h2 : (rsp + 8 - 56#64) = rsp - 48#64 := by bv_omega
  rw [h2]
  unfold Within at hp
  have h48 : (48#64 : Val).toNat = 48 := rfl
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := by
    rw [BitVec.toNat_sub, h48]; have := rsp.isLt; omega
  have hdiff : (p - (rsp - 48#64)).toNat = p.toNat - (rsp.toNat - 48) := by
    rw [BitVec.toNat_sub, hsub]; have := p.isLt; omega
  rw [hdiff]; omega

private theorem readSize_eq_of_agree {m₁ m₂ : Mem} {p : Val}
    (h : ∀ j < 8, m₁.read (p + BitVec.ofNat 64 j) = m₂.read (p + BitVec.ofNat 64 j)) :
    m₁.readSize .q p = m₂.readSize .q p := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁.read (p + BitVec.ofNat 64 (off + j)) =
      m₂.read (p + BitVec.ofNat 64 (off + j))) →
      m₁.readN (p + BitVec.ofNat 64 off) n = m₂.readN (p + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have had : p + BitVec.ofNat 64 off + (1 : Val) = p + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hstep := hsub (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hstep)
      simp only [Mem.readN, h0]
      rw [had, hrest]
  have h0 : p + BitVec.ofNat 64 0 = p := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem bv_add_0x1e_exit (b : Val) : b + 0x1e#64 + 2#64 + 0x1b#64 = b + 0x3b#64 := by bv_omega
private theorem bv_add_0x1e_next (b : Val) : b + 0x1e#64 + 2#64 = b + 0x20#64 := by bv_omega
private theorem bv_add_0x24_next (b : Val) : b + 0x24#64 + 2#64 = b + 0x26#64 := by bv_omega
private theorem bv_add_0x24_jump (b : Val) : b + 0x24#64 + 2#64 + 0x09#64 = b + 0x2f#64 := by bv_omega
private theorem bv_add_0x2a_next (b : Val) : b + 0x2a#64 + 2#64 = b + 0x2c#64 := by bv_omega
private theorem bv_add_0x2a_jump (b : Val) : b + 0x2a#64 + 2#64 + 0x03#64 = b + 0x2f#64 := by bv_omega
private theorem bv_add_0x39_back (b : Val) : b + 0x39#64 + 2#64 + 0xffffffffffffffe0#64 = b + 27#64 := by bv_omega
private theorem bv_sub_40_add_40 (x : Val) : x - 40#64 + 40#64 = x := by bv_omega
private theorem bv_sub40_add16 (x : Val) : x - 40#64 + 16#64 = x - 24#64 := by bv_omega
private theorem bv_sub40_add8 (x : Val) : x - 40#64 + 8#64 = x - 32#64 := by bv_omega
private theorem bv_sub48_add8_sub8 (x : Val) : x - 48#64 + 8 - 8#64 = x - 48#64 := by bv_omega
private theorem bv_sub48_add8 (x : Val) : x - 48#64 + 8#64 = x - 40#64 := by bv_omega
private theorem bv_add8_sub56 (x : Val) : x + 8 - BitVec.ofNat 64 56 = x - 48#64 := by bv_omega
private theorem bv_add8_sub_self (x : Val) : x + 8 - x = 8#64 := by bv_omega
private theorem bv_add8_sub40 (x : Val) : x + 8 - (x - 40#64) = 48#64 := by bv_omega
private theorem bv_add8_sub48 (x : Val) : x + 8 - (x - 48#64) = 56#64 := by bv_omega
private theorem bv_add18_5 (b cb : Val) : b + 18#64 + BitVec.ofNat 64 5 + (cb - (b + 23#64)) = cb := by bv_omega

private theorem u64At_eq_readSize_q_toNat (mem : Mem) (a : Nat) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At mem.read a :=
  readSize_q_u64At mem mem.read a (fun _ => rfl) hfit

private theorem readSize_q_writeN_self (mem : Mem) (p : Val) (v : Val) (hfit : Fits p.toNat 8) :
    (mem.writeN p v 8).readSize .q p = v := by
  have hp : p = addr p.toNat := by simp [addr, BitVec.ofNat_toNat]
  rw [hp, readSize_q_eq_ofNat_u64At _ _ p.toNat (fun _ => rfl) hfit]
  change BitVec.ofNat 64 (readLE (mem.writeN (addr p.toNat) v 8).read p.toNat 8) = _
  rw [readLE_write8 mem p.toNat v hfit]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem writeN_q_unchanged (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8)
    (q : Val) (hq : ¬Within p.toNat 8 q) :
    (mem.writeN p v 8).read q = mem.read q := by
  have hp : p = addr p.toNat := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [hp]
  exact writeSize_q_unchanged mem p.toNat v hfit q hq

private theorem foldl_max_le {α : Type} (f : α → Nat) (l : List α) (acc bound : Nat)
    (hacc : acc ≤ bound) (hl : ∀ x ∈ l, f x ≤ bound) :
    l.foldl (fun a x => max a (f x)) acc ≤ bound := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (Nat.max_le.mpr ⟨hacc, hl x (List.mem_cons_self ..)⟩)
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-! ### Instruction Stepping Lemmas -/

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
    let s' := X86.step i56 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 40#64 = 40#64 := by decide
  have heq : X86.step i56 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Value.trunc .q (s.getReg .q .rsp + 40#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q, trunc_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_store_rsp_disp (s : Cpu) (disp : Val) (src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp + disp) (s.regs.get src) 8 ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem { base := some .rsp, disp := disp }) (.reg src false), len⟩ s =
      (s.writeMem .q (s.regs.get .rsp + disp) (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_lea_rdx_rsp16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = s.regs.get .rsp + 16#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      (s.setReg .q .rdx (s.regs.get .rsp + 16#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, Ea.offset, Cpu.setReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_call_rel (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (i18 disp) s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i18 disp) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_mov_load_rsp (s : Cpu) (dst : GPR) (disp : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsp + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsp, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsp + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_mov_load_rsi (s : Cpu) (disp : Val) (dst : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsi, disp := disp }), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (s.regs.get .rsi + disp) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.reg dst false) (.mem { base := some .rsi, disp := disp }), len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rsi + disp))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_cmp_q_rax_rcx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i39 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i39 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (s.getReg .q .rcx) s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, by rw [Cpu.setRip_flags, Cpu.setFlags_flags, getReg_q, getReg_q], rfl⟩

private theorem step_cmov_a_q (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov .a .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = (if Cc.eval .a s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov .a .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval .a s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem cc_a_cmp_q (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hnlt, hne⟩
    have hne' : a ≠ b := fun he => hne (by rw [he, BitVec.sub_self]; rfl)
    have hne_nat : a.toNat ≠ b.toNat := fun h => hne' (BitVec.eq_of_toNat_eq h)
    omega
  · intro hgt
    refine ⟨by omega, ?_⟩
    intro h0
    have he : a = b := by
      have := congrArg (· + b) h0
      simpa [BitVec.sub_add_cancel, BitVec.zero_add] using this
    have he_nat := congrArg BitVec.toNat he
    omega

private theorem step_mov_store_rcx (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i51 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rcx) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i51 s =
      (s.writeMem .q (s.regs.get .rcx) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i54 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstep := step_xor_reg_reg .d .rax .rax (s := s) (len := 2) (by simp [Live, hlive])
  rw [hstep]
  have hres : Value.writeView .d (s.regs.get .rax) (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)) = 0#64 := by
    rw [BitVec.xor_self]; simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set .rax (Value.writeView .d (s.regs.get .rax) _)).get .rax = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem step_ret_q (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i60 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i60 s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

/-! ### Callee Trace Characterization (`lantern_get_validator_churn_limit`) -/

private abbrev ci0  : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.beaconStateSlotOffset }), 4⟩
private abbrev ci1 (p : Preset) : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 (BitVec.ofNat 8 (GetValidatorChurnLimit.log2SlotsPerEpoch p))), 4⟩
private abbrev ci2 (p : Preset) : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCountOffset p) }), 7⟩
private abbrev ci3 (p : Preset) : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsOffset p) }), 7⟩
private abbrev ci4  : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private abbrev ci5  : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev ci6  : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private abbrev ci7  : Instr := ⟨.jcc .e 0x1b#64, 2⟩
private abbrev ci8  : Instr := ⟨.bin .cmp .q (.mem { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset }) (.reg .r8), 4⟩
private abbrev ci9  : Instr := ⟨.jcc .a 0x09#64, 2⟩
private abbrev ci10 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorExitEpochOffset }), 4⟩
private abbrev ci11 : Instr := ⟨.jcc .ae 0x03#64, 2⟩
private abbrev ci12 : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private abbrev ci13 : Instr := ⟨.bin .add .q (.reg .r9) (.imm (BitVec.ofNat 64 GetValidatorChurnLimit.validatorMemBytes)), 7⟩
private abbrev ci14 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private abbrev ci15 : Instr := ⟨.jmp (.rel 0xffffffffffffffe0#64), 2⟩
private abbrev ci16 : Instr := ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩
private abbrev ci17 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private abbrev ci18 : Instr := ⟨.muldiv .div .q (.mem { base := some .rsi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.churnLimitQuotientOffset }), 7⟩
private abbrev ci19 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.minPerEpochChurnLimitOffset }), 7⟩
private abbrev ci20 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
private abbrev ci21 : Instr := ⟨.cmov .b .q .rax (.reg .rcx), 4⟩
private abbrev ci22 : Instr := ⟨.mov .q (.mem { base := some .r9 }) (.reg .rax), 3⟩
private abbrev ci23 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev ci24 : Instr := ⟨.ret, 1⟩

private def cLoopInstrs (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) (idx : Nat) : Nat → List Instr
  | 0 => [ci6, ci7]
  | rem + 1 =>
    (if GetValidatorChurnLimit.validatorActivationEpoch m a idx ≤ GetValidatorChurnLimit.currentEpoch m a then
      if GetValidatorChurnLimit.currentEpoch m a < GetValidatorChurnLimit.validatorExitEpoch m a idx then
        [ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13, ci14, ci15]
      else
        [ci6, ci7, ci8, ci9, ci10, ci11, ci13, ci14, ci15]
    else
      [ci6, ci7, ci8, ci9, ci13, ci14, ci15]) ++ cLoopInstrs m a (idx + 1) rem

private def cFullInstrs (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) : List Instr :=
  [ci0, ci1 a.preset, ci2 a.preset, ci3 a.preset, ci4, ci5] ++
    cLoopInstrs m a 0 (GetValidatorChurnLimit.validatorsCount m a) ++
    [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24]

private def cLoopAccesses (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) :
    Nat → Nat → List DataAccess
  | _, 0 => []
  | idx, rem + 1 =>
    (if GetValidatorChurnLimit.validatorActivationEpoch m a idx ≤ GetValidatorChurnLimit.currentEpoch m a then
      [⟨false, addr (GetValidatorChurnLimit.validatorAddr m a idx + GetValidatorChurnLimit.validatorActivationEpochOffset), 8⟩,
       ⟨false, addr (GetValidatorChurnLimit.validatorAddr m a idx + GetValidatorChurnLimit.validatorExitEpochOffset), 8⟩]
    else
      [⟨false, addr (GetValidatorChurnLimit.validatorAddr m a idx + GetValidatorChurnLimit.validatorActivationEpochOffset), 8⟩]) ++
    cLoopAccesses m a (idx + 1) rem

private def cFullAccesses (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) (rspC : Val) : List DataAccess :=
  [⟨false, addr (a.state + GetValidatorChurnLimit.beaconStateSlotOffset), 8⟩,
   ⟨false, addr (a.state + GetValidatorChurnLimit.validatorsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + GetValidatorChurnLimit.validatorsOffset a.preset), 8⟩] ++
    cLoopAccesses m a 0 (GetValidatorChurnLimit.validatorsCount m a) ++
    [⟨false, addr (a.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
     ⟨false, addr (a.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
     ⟨true, addr a.out, 8⟩,
     ⟨false, rspC, 8⟩]

private theorem cLoopInstrs_length_le (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) :
    ∀ rem idx, (cLoopInstrs m a idx rem).length ≤ 2 + 10 * rem
  | 0, _ => by simp [cLoopInstrs]
  | rem + 1, idx => by
    simp only [cLoopInstrs, List.length_append]
    have ih := cLoopInstrs_length_le m a rem (idx + 1)
    by_cases h1 : GetValidatorChurnLimit.validatorActivationEpoch m a idx ≤ GetValidatorChurnLimit.currentEpoch m a <;>
      by_cases h2 : GetValidatorChurnLimit.currentEpoch m a < GetValidatorChurnLimit.validatorExitEpoch m a idx <;>
      simp [h1, h2] <;> omega

private theorem cFullInstrs_length_le (m : Lantern.Reference.Memory) (a : GetValidatorChurnLimit.Args) :
    (cFullInstrs m a).length ≤ 17 + 10 * GetValidatorChurnLimit.validatorsCount m a := by
  simp only [cFullInstrs, List.length_append]
  have h := cLoopInstrs_length_le m a (GetValidatorChurnLimit.validatorsCount m a) 0
  simp only [List.length_cons, List.length_nil] at h ⊢
  omega

private theorem c_step_mov_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  simpa [Value.writeView_q, Cpu.readMem] using h

private theorem c_step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r'),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  simpa [Value.writeView_q, getReg_q] using h

private theorem c_step_shr_q_nz (s : Cpu) (r : GPR) (c : BitVec 8) (len : Nat)
    (hlive : s.ms = none) (hc_nz : c.toNat % 64 ≠ 0) :
    let s' := X86.step ⟨.shift .shr .q (.reg r) (.imm8 c), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r >>> (c.toNat % 64) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hcnt : Flags.shiftCount .q c ≠ 0 := by
    simpa [Flags.shiftCount, Size.bits] using hc_nz
  have hstep := step_shift_reg_nonzero .shr .q r c (s := s) (len := len) (by simp [Live, hlive]) hcnt
  rw [hstep]
  dsimp only
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, getReg_q, Flags.shiftCount]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem c_step_add_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_add_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem c_step_add_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_add_reg_op .q r false (.imm v) (s := s) (len := len) (by simp [Live, hlive]) rfl
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q, Cpu.readOperand]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem c_step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_xor_reg_reg .d r r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  have hres : Value.writeView .d (s.regs.get r) (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)) = 0#64 := by
    rw [BitVec.xor_self]; simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · change ((s.setFlags _).regs.set r (Value.writeView .d (s.regs.get r) _)).get r = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem c_step_test_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .e s'.flags = decide ((s.regs.get r).toNat = 0) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s =
      let res := Value.trunc .q (s.getReg .q r &&& s.getReg .q r)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.undefBit.2.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Cc.eval, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

private theorem c_step_jcc (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcanon : canonical (if Cc.eval cc s.flags then s.rip + BitVec.ofNat 64 len + disp
        else s.rip + BitVec.ofNat 64 len) = true) :
    let s' := X86.step ⟨.jcc cc disp, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if Cc.eval cc s.flags then s.rip + BitVec.ofNat 64 len + disp else s.rip + BitVec.ofNat 64 len) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcc : Cc.eval cc s.flags = true
  · simp only [hcc, ite_true] at hcanon ⊢
    have heq : X86.step ⟨.jcc cc disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len + disp) := by
      simp [X86.step, hstop, hcc, Cpu.setRipChecked, hcanon, Cpu.setRip]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have hccf : Cc.eval cc s.flags = false := Bool.eq_false_iff.mpr hcc
    simp only [hccf, Bool.false_eq_true, ite_false]
    have heq : X86.step ⟨.jcc cc disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, hccf, Cpu.setRip]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem c_step_jmp (s : Cpu) (disp : Val) (len : Nat) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    let s' := X86.step ⟨.jmp (.rel disp), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + disp ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.jmp (.rel disp), len⟩ s =
      s.setRip (s.rip + BitVec.ofNat 64 len + disp) := by
    simp [X86.step, hstop, Cpu.setRipChecked, hcanon, Cpu.setRip]
  rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem c_step_cmp_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.mem ea) (.reg r), len⟩ s
    let lhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    let rhs := s.regs.get r
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .a s'.flags = decide (rhs.toNat < lhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.mem ea) (.reg r), len⟩ s =
      (s.setFlags (Flags.sub .q
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
        (s.regs.get r) s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact cc_a_cmp_q _ _ _

private theorem c_step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s
    let lhs := s.regs.get r
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    Cc.eval .ae s'.flags = decide (rhs.toNat ≤ lhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      (s.setFlags (Flags.sub .q
        (s.regs.get r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)))
        s.flags)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Cc.eval, Flags.sub, Flags.subCF, uval_q]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem c_step_inc_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .inc .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_inc_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_⟩
  intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem c_step_dec_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstep := step_dec_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hstep]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ hg.symm]

private theorem c_step_div_mem (s : Cpu) (ea : Ea) (hlive : s.ms = none)
    (hlock : ea.lock = false) (hrdx : s.regs.get .rdx = 0#64)
    (hdiv_nz : s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) ≠ 0#64) :
    let s' := X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem ea) =
      s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64)) := by
    simp [Cpu.readOperand, Cpu.readMem]
  have hcnz : (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat ≠ 0 := by
    intro h0; apply hdiv_nz; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem ea)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat /
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat %
          (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat)) := by
    rw [hhi, ha]; unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat /
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat
        (s.mem.readSize .q (Ea.addr ea s (s.rip + 7#64))).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step ⟨.muldiv .div .q (.mem ea), 7⟩ s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 7#64) (.mem ea)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 7#64)) := by
    simp [X86.step, hstop, Op.lockIllegal, hlock]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_⟩
  intro g hg1 hg2
  simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2,
    setReg_q_ne _ .rax g _ hg1]

private theorem c_step_cmov_b_q (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_⟩
  intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem c_step_mov_store_r9 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ci22 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .r9) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ci22 s =
      (s.writeMem .q (s.regs.get .r9) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem cInstrAt_eq (p : Preset) :
    cInstrAt p 0x00 = some ci0 ∧
    cInstrAt p 0x04 = some (ci1 p) ∧
    cInstrAt p 0x08 = some (ci2 p) ∧
    cInstrAt p 0x0f = some (ci3 p) ∧
    cInstrAt p 0x16 = some ci4 ∧
    cInstrAt p 0x19 = some ci5 ∧
    cInstrAt p 0x1b = some ci6 ∧
    cInstrAt p 0x1e = some ci7 ∧
    cInstrAt p 0x20 = some ci8 ∧
    cInstrAt p 0x24 = some ci9 ∧
    cInstrAt p 0x26 = some ci10 ∧
    cInstrAt p 0x2a = some ci11 ∧
    cInstrAt p 0x2c = some ci12 ∧
    cInstrAt p 0x2f = some ci13 ∧
    cInstrAt p 0x36 = some ci14 ∧
    cInstrAt p 0x39 = some ci15 ∧
    cInstrAt p 0x3b = some ci16 ∧
    cInstrAt p 0x3e = some ci17 ∧
    cInstrAt p 0x40 = some ci18 ∧
    cInstrAt p 0x47 = some ci19 ∧
    cInstrAt p 0x4e = some ci20 ∧
    cInstrAt p 0x51 = some ci21 ∧
    cInstrAt p 0x55 = some ci22 ∧
    cInstrAt p 0x58 = some ci23 ∧
    cInstrAt p 0x5a = some ci24 := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem callee_trace_info {calleeBase : Val}
    {m : Lantern.Reference.Memory} {cArgs : GetValidatorChurnLimit.Args}
    {s : Cpu} {tr : List (Val × Instr)} {f : Cpu}
    (hent : GetValidatorChurnLimit.entry m cArgs)
    (hload : bytesLoaded (cBytes cArgs.preset) calleeBase s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = calleeBase)
    (hmem_read : ∀ p, GetValidatorChurnLimit.readable m cArgs p → s.mem.read p = m p)
    (hrdi : s.regs.get .rdi = addr cArgs.state)
    (hrsi : s.regs.get .rsi = addr cArgs.config)
    (hrdx : s.regs.get .rdx = addr cArgs.out)
    (hdisjOut : ∀ k < 91, ¬Within cArgs.out 8 (calleeBase + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within cArgs.out 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (fetchAt (cBytes cArgs.preset) (cInstrAt cArgs.preset) calleeBase) s tr f)
    (hcl : closes 0 tr = true) :
    tr.map Prod.snd = cFullInstrs m cArgs ∧
    accessList (observe s (tr.map Prod.snd)) = cFullAccesses m cArgs (s.regs.get .rsp) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  rcases hent with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, hq_pos, _, hfit_out, _⟩
  have hsz : (cBytes cArgs.preset).size = 91 := cBytes_size cArgs.preset
  have hci := cInstrAt_eq cArgs.preset
  have hslot_fits : GetValidatorChurnLimit.beaconStateSlotOffset + 8 ≤
      GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset := by cases cArgs.preset <;> decide
  have hcnt_fits : GetValidatorChurnLimit.validatorsCountOffset cArgs.preset + 8 ≤
      GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset := by cases cArgs.preset <;> decide
  have hoff_fits : GetValidatorChurnLimit.validatorsOffset cArgs.preset + 8 ≤
      GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset := by cases cArgs.preset <;> decide
  have hread_st : ∀ off, off + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset →
      s.mem.readSize .q (addr (cArgs.state + off)) = BitVec.ofNat 64 (u64At m (cArgs.state + off)) := by
    intro off hoff
    have hfit_f : Fits (cArgs.state + off) 8 := by dsimp only [Fits, toChurnArgs] at hfit_st ⊢; omega
    apply readSize_q_of_agree s.mem m (cArgs.state + off) hfit_f
    intro j hj
    apply hmem_read; left
    show Within cArgs.state (GetValidatorChurnLimit.beaconStateMinBytes cArgs.preset) (addr (cArgs.state + off + j))
    unfold Within
    have ha : (addr (cArgs.state + off + j)).toNat = cArgs.state + off + j := by
      unfold Fits at hfit_st; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cArgs.state + off + j < 2 ^ 64)]
    rw [ha]; omega
  have hread_cfg : ∀ off, off + 8 ≤ GetValidatorChurnLimit.configSize →
      s.mem.readSize .q (addr (cArgs.config + off)) = BitVec.ofNat 64 (u64At m (cArgs.config + off)) := by
    intro off hoff
    have hfit_f : Fits (cArgs.config + off) 8 := by dsimp only [Fits, toChurnArgs] at hfit_cfg ⊢; omega
    apply readSize_q_of_agree s.mem m (cArgs.config + off) hfit_f
    intro j hj
    apply hmem_read; right; right
    show Within cArgs.config GetValidatorChurnLimit.configSize (addr (cArgs.config + off + j))
    unfold Within
    have ha : (addr (cArgs.config + off + j)).toNat = cArgs.config + off + j := by
      unfold Fits at hfit_cfg; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cArgs.config + off + j < 2 ^ 64)]
    rw [ha]; omega
  have hread_val : ∀ idx off, idx < GetValidatorChurnLimit.validatorsCount m cArgs → off + 8 ≤ 128 →
      s.mem.readSize .q (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + off)) =
        BitVec.ofNat 64 (u64At m (GetValidatorChurnLimit.validatorAddr m cArgs idx + off)) := by
    intro idx off hidx hoff
    have h128 : GetValidatorChurnLimit.validatorMemBytes = 128 := rfl
    have hmul : GetValidatorChurnLimit.validatorMemBytes * idx + 128 ≤
        GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs := by
      calc GetValidatorChurnLimit.validatorMemBytes * idx + 128
          = GetValidatorChurnLimit.validatorMemBytes * (idx + 1) := by rw [h128, Nat.mul_add, Nat.mul_one]
        _ ≤ GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs :=
            Nat.mul_le_mul_left _ hidx
    have hfit_p : cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs +
        GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs ≤ 2 ^ 64 := hfit_part
    have hlt_va : GetValidatorChurnLimit.validatorAddr m cArgs idx + off + 8 ≤ 2 ^ 64 := by
      unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
      change cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs +
        GetValidatorChurnLimit.validatorMemBytes * idx + off + 8 ≤ 2 ^ 64
      omega
    have hfit_f : Fits (GetValidatorChurnLimit.validatorAddr m cArgs idx + off) 8 := hlt_va
    apply readSize_q_of_agree s.mem m _ hfit_f
    intro j hj
    apply hmem_read; right; left
    show Within (cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs)
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m cArgs)
      (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + off + j))
    unfold Within
    have ha : (addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + off + j)).toNat =
        GetValidatorChurnLimit.validatorAddr m cArgs idx + off + j := by
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : GetValidatorChurnLimit.validatorAddr m cArgs idx + off + j < 2 ^ 64)]
    rw [ha]
    unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
    unfold Fits at hfit_part
    change cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs ≤
      cArgs.state + GetValidatorChurnLimit.validatorsPartOffset m cArgs +
        GetValidatorChurnLimit.validatorMemBytes * idx + off + j ∧ _
    unfold GetValidatorChurnLimit.validatorMemBytes GetValidatorChurnLimit.validatorsPartOffset at *; omega
  let cFetch := fetchAt (cBytes cArgs.preset) (cInstrAt cArgs.preset) calleeBase
  -- Prologue: ci0..ci5
  have hpc0 : s.rip = calleeBase + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : cFetch s = some ci0 :=
    fetchAt_of_loaded (cBytes cArgs.preset) (cInstrAt cArgs.preset) calleeBase s 0 ci0 hload hpc0 hci.1 (by rw [hsz]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci0 s := ⟨_, rfl⟩
  have ha0 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.beaconStateSlotOffset }
      s (s.rip + 4#64) = addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset) := by
    simp [Ea.addr, Ea.offset, hrdi, ← BitVec.ofNat_add]
  have hv0 : s.mem.readSize .q (addr (cArgs.state + GetValidatorChurnLimit.beaconStateSlotOffset)) =
      BitVec.ofNat 64 (GetValidatorChurnLimit.stateSlotAt m cArgs.state) :=
    hread_st _ hslot_fits
  have hs1 : s1 = { s with
      regs := s.regs.set .r8 (BitVec.ofNat 64 (GetValidatorChurnLimit.stateSlotAt m cArgs.state)),
      rip := calleeBase + 4#64 } := by
    rw [hs1_raw]; dsimp only [ci0]
    rw [c_step_mov_reg_mem_q s .r8 _ 4 hlive rfl, ha0, hv0, hpc]
  have hs1_load : bytesLoaded (cBytes cArgs.preset) calleeBase s1.mem := by rw [hs1]; exact hload
  have hs1_rip : s1.rip = calleeBase + 4#64 := by rw [hs1]
  have hf1 : cFetch s1 = some (ci1 cArgs.preset) :=
    fetchAt_of_loaded _ _ calleeBase s1 4 (ci1 cArgs.preset) hs1_load hs1_rip hci.2.1 (by dsimp only [ci1]; rw [hsz]; omega)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (ci1 cArgs.preset) s1 := ⟨_, rfl⟩
  have hc_nz : (BitVec.ofNat 8 (GetValidatorChurnLimit.log2SlotsPerEpoch cArgs.preset)).toNat % 64 ≠ 0 := by
    cases cArgs.preset <;> decide
  have hs2_st := c_step_shr_q_nz s1 .r8 (BitVec.ofNat 8 (GetValidatorChurnLimit.log2SlotsPerEpoch cArgs.preset)) 4 (by rw [hs1]; exact hlive) hc_nz
  have hs2_eq' : X86.step (ci1 cArgs.preset) s1 = s2 := hs2_raw.symm
  dsimp only [ci1] at hs2_eq'; dsimp only at hs2_st; rw [hs2_eq'] at hs2_st
  obtain ⟨hs2_live, hs2_mem, hs2_rip_raw, _, hs2_r8_raw, hs2_reg⟩ := hs2_st
  have hs2_rip : s2.rip = calleeBase + 8#64 := by
    rw [hs2_rip_raw, show s1.rip = calleeBase + 4#64 from by rw [hs1], BitVec.add_assoc]; congr 1
  have hs2_r8 : s2.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.currentEpoch m cArgs) := by
    have hs1_r8 : s1.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.stateSlotAt m cArgs.state) := by
      rw [hs1, regs_set_same]
    rw [hs2_r8_raw, hs1_r8]
    have hsh : (BitVec.ofNat 8 (GetValidatorChurnLimit.log2SlotsPerEpoch cArgs.preset)).toNat % 64 =
        GetValidatorChurnLimit.log2SlotsPerEpoch cArgs.preset := by cases cArgs.preset <;> decide
    rw [hsh]
    apply BitVec.eq_of_toNat_eq
    have hlt_slot : GetValidatorChurnLimit.stateSlotAt m cArgs.state < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
    have hlt_cur : GetValidatorChurnLimit.currentEpoch m cArgs < 2 ^ 64 := by
      unfold GetValidatorChurnLimit.currentEpoch GetValidatorChurnLimit.currentEpochAt
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt_slot
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt_slot, Nat.mod_eq_of_lt hlt_cur, Nat.shiftRight_eq_div_pow]
    unfold GetValidatorChurnLimit.currentEpoch GetValidatorChurnLimit.currentEpochAt
    cases cArgs.preset <;> rfl
  have hs2_load : bytesLoaded (cBytes cArgs.preset) calleeBase s2.mem := by rw [hs2_mem, hs1]; exact hload
  have hf2 : cFetch s2 = some (ci2 cArgs.preset) :=
    fetchAt_of_loaded _ _ calleeBase s2 8 (ci2 cArgs.preset) hs2_load
      hs2_rip hci.2.2.1 (by dsimp only [ci2]; rw [hsz]; omega)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (ci2 cArgs.preset) s2 := ⟨_, rfl⟩
  have hs2_rdi : s2.regs.get .rdi = addr cArgs.state := by
    rw [hs2_reg .rdi (by decide), hs1, regs_set_ne _ _ _ (by decide)]; exact hrdi
  have ha2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) }
      s2 (s2.rip + 7#64) = addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) := by
    simp [Ea.addr, Ea.offset, hs2_rdi, ← BitVec.ofNat_add]
  have hv2 : s2.mem.readSize .q (addr (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset)) =
      BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCount m cArgs) := by
    rw [hs2_mem, hs1]; exact hread_st _ hcnt_fits
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .rcx (BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCount m cArgs)),
      rip := calleeBase + 15#64 } := by
    rw [hs3_raw]; dsimp only [ci2]
    rw [c_step_mov_reg_mem_q s2 .rcx _ 7 hs2_live rfl, ha2, hv2, hs2_rip, BitVec.add_assoc]; congr 1
  have hs3_load : bytesLoaded (cBytes cArgs.preset) calleeBase s3.mem := by rw [hs3, hs2_mem, hs1]; exact hload
  have hs3_rip : s3.rip = calleeBase + 15#64 := by rw [hs3]
  have hf3 : cFetch s3 = some (ci3 cArgs.preset) :=
    fetchAt_of_loaded _ _ calleeBase s3 15 (ci3 cArgs.preset) hs3_load hs3_rip hci.2.2.2.1 (by dsimp only [ci3]; rw [hsz]; omega)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (ci3 cArgs.preset) s3 := ⟨_, rfl⟩
  have hs3_rdi : s3.regs.get .rdi = addr cArgs.state := by
    rw [hs3, regs_set_ne _ _ _ (by decide)]; exact hs2_rdi
  have ha3 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsOffset cArgs.preset) }
      s3 (s3.rip + 7#64) = addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset) := by
    simp [Ea.addr, Ea.offset, hs3_rdi, ← BitVec.ofNat_add]
  have hv3 : s3.mem.readSize .q (addr (cArgs.state + GetValidatorChurnLimit.validatorsOffset cArgs.preset)) =
      BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsPartOffset m cArgs) := by
    rw [hs3, hs2_mem, hs1]; exact hread_st _ hoff_fits
  have hs4 : s4 = { s3 with
      regs := s3.regs.set .r9 (BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsPartOffset m cArgs)),
      rip := calleeBase + 22#64 } := by
    rw [hs4_raw]; dsimp only [ci3]
    rw [c_step_mov_reg_mem_q s3 .r9 _ 7 (by rw [hs3]; exact hs2_live) rfl, ha3, hv3, show s3.rip = calleeBase + 15#64 from by rw [hs3], BitVec.add_assoc]; congr 1
  have hs4_load : bytesLoaded (cBytes cArgs.preset) calleeBase s4.mem := by rw [hs4, hs3, hs2_mem, hs1]; exact hload
  have hs4_rip : s4.rip = calleeBase + 22#64 := by rw [hs4]
  have hf4 : cFetch s4 = some ci4 :=
    fetchAt_of_loaded _ _ calleeBase s4 22 ci4 hs4_load hs4_rip hci.2.2.2.2.1 (by rw [hsz]; decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci4 s4 := ⟨_, rfl⟩
  have hs5_st := c_step_add_reg_reg_q s4 .r9 .rdi 3 (by rw [hs4, hs3]; exact hs2_live)
  have hs5_eq' : X86.step ci4 s4 = s5 := hs5_raw.symm
  dsimp only [ci4] at hs5_eq'; dsimp only at hs5_st; rw [hs5_eq'] at hs5_st
  obtain ⟨hs5_live, hs5_mem_raw, hs5_rip_raw, _, hs5_r9_raw, hs5_reg⟩ := hs5_st
  have hs5_rip : s5.rip = calleeBase + 25#64 := by
    rw [hs5_rip_raw, show s4.rip = calleeBase + 22#64 from by rw [hs4], BitVec.add_assoc]; congr 1
  have hs5_mem : s5.mem = s.mem := by rw [hs5_mem_raw, hs4, hs3, hs2_mem, hs1]
  have hs5_r9 : s5.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs 0) := by
    have h1 : s4.regs.get .r9 = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsPartOffset m cArgs) := by
      rw [hs4, regs_set_same]
    have h2 : s4.regs.get .rdi = addr cArgs.state := by
      rw [hs4, regs_set_ne _ _ _ (by decide)]; exact hs3_rdi
    rw [hs5_r9_raw, h1, h2]
    simp [GetValidatorChurnLimit.validatorAddr, GetValidatorChurnLimit.validatorAddrAt,
      GetValidatorChurnLimit.validatorsPartOffset, addr, ← BitVec.ofNat_add, Nat.add_comm]
  have hf5 : cFetch s5 = some ci5 :=
    fetchAt_of_loaded _ _ calleeBase s5 25 ci5 (hs5_mem ▸ hload) hs5_rip hci.2.2.2.2.2.1 (by rw [hsz]; decide)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step ci5 s5 := ⟨_, rfl⟩
  have hs6_st := c_step_xor_d_self s5 .rax 2 hs5_live
  have hs6_eq' : X86.step ci5 s5 = s6 := hs6_raw.symm
  dsimp only [ci5] at hs6_eq'; dsimp only at hs6_st; rw [hs6_eq'] at hs6_st
  obtain ⟨hs6_live, hs6_mem_raw, hs6_rip_raw, _, _, hs6_reg⟩ := hs6_st
  have hs6_rip : s6.rip = calleeBase + 27#64 := by
    rw [hs6_rip_raw, hs5_rip, BitVec.add_assoc]; congr 1
  have hs6_mem : s6.mem = s.mem := by rw [hs6_mem_raw, hs5_mem]
  have hs6_r8 : s6.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.currentEpoch m cArgs) := by
    rw [hs6_reg .r8 (by decide), hs5_reg .r8 (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide)]; exact hs2_r8
  have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCount m cArgs) := by
    rw [hs6_reg .rcx (by decide), hs5_reg .rcx (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_same]
  have hs6_r9 : s6.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs 0) := by
    rw [hs6_reg .r9 (by decide)]; exact hs5_r9
  have hs6_rsi : s6.regs.get .rsi = addr cArgs.config := by
    rw [hs6_reg .rsi (by decide), hs5_reg .rsi (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsi (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    exact hrsi
  have hs6_rdx : s6.regs.get .rdx = addr cArgs.out := by
    rw [hs6_reg .rdx (by decide), hs5_reg .rdx (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rdx (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    exact hrdx
  have hs6_rsp : s6.regs.get .rsp = s.regs.get .rsp := by
    rw [hs6_reg .rsp (by decide), hs5_reg .rsp (by decide), hs4, regs_set_ne _ _ _ (by decide),
      hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
  -- Tail helper starting at calleeBase + 0x3b (59)
  have htail : ∀ (sT : Cpu),
      sT.ms = none → sT.rip = calleeBase + 0x3b#64 → sT.mem = s.mem →
      sT.regs.get .rsi = addr cArgs.config → sT.regs.get .rdx = addr cArgs.out →
      sT.regs.get .rsp = s.regs.get .rsp →
      ∃ fT trT, Run cFetch sT trT fT ∧ closes 0 trT = true ∧
        trT.map Prod.snd = [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24] ∧
        accessList (observe sT (trT.map Prod.snd)) =
          [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
           ⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
           ⟨true, addr cArgs.out, 8⟩,
           ⟨false, s.regs.get .rsp, 8⟩] ∧
        (∀ x ∈ observe sT (trT.map Prod.snd), isCall x.2 = false) ∧
        (∀ x ∈ observe sT (trT.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
    intro sT hT_live hT_rip hT_mem hT_rsi hT_rdx hT_rsp
    have hf16 : cFetch sT = some ci16 :=
      fetchAt_of_loaded _ _ calleeBase sT 0x3b ci16 (hT_mem ▸ hload) hT_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t1, ht1_raw⟩ : ∃ t1, t1 = X86.step ci16 sT := ⟨_, rfl⟩
    have ht1 : t1 = { sT with regs := sT.regs.set .r9 (sT.regs.get .rdx), rip := calleeBase + 0x3e#64 } := by
      rw [ht1_raw]; dsimp only [ci16]
      rw [c_step_mov_reg_reg_q sT .r9 .rdx 3 hT_live, hT_rip, BitVec.add_assoc]; congr 1
    have ht1_live : t1.ms = none := by rw [ht1]; exact hT_live
    have ht1_rip : t1.rip = calleeBase + 0x3e#64 := by rw [ht1]
    have ht1_mem : t1.mem = s.mem := by rw [ht1]; exact hT_mem
    have hf17 : cFetch t1 = some ci17 :=
      fetchAt_of_loaded _ _ calleeBase t1 0x3e ci17 (ht1_mem ▸ hload) ht1_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t2, ht2_raw⟩ : ∃ t2, t2 = X86.step ci17 t1 := ⟨_, rfl⟩
    have ht2_st := c_step_xor_d_self t1 .rdx 2 ht1_live
    have ht2_eq' : X86.step ci17 t1 = t2 := ht2_raw.symm
    dsimp only [ci17] at ht2_eq'; dsimp only at ht2_st; rw [ht2_eq'] at ht2_st
    obtain ⟨ht2_live, ht2_mem_raw, ht2_rip_raw, _, ht2_rdx, ht2_reg⟩ := ht2_st
    have ht2_rip : t2.rip = calleeBase + 0x40#64 := by rw [ht2_rip_raw, ht1_rip, BitVec.add_assoc]; congr 1
    have ht2_mem : t2.mem = s.mem := ht2_mem_raw.trans ht1_mem
    have ht2_rsi : t2.regs.get .rsi = addr cArgs.config := by
      rw [ht2_reg .rsi (by decide), ht1, regs_set_ne _ _ _ (by decide)]; exact hT_rsi
    have ha18 : Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.churnLimitQuotientOffset }
        t2 (t2.rip + 7#64) = addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset) := by
      simp [Ea.addr, Ea.offset, ht2_rsi, ← BitVec.ofNat_add]
    have hq_fits : GetValidatorChurnLimit.churnLimitQuotientOffset + 8 ≤ GetValidatorChurnLimit.configSize := by decide
    have hq_nz : t2.mem.readSize .q (Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.churnLimitQuotientOffset } t2 (t2.rip + 7#64)) ≠ 0#64 := by
      rw [ha18, ht2_mem, hread_cfg _ hq_fits]
      intro hz
      have h0 := congrArg BitVec.toNat hz
      have hq_lt : GetValidatorChurnLimit.churnLimitQuotient m cArgs < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
      change (BitVec.ofNat 64 (GetValidatorChurnLimit.churnLimitQuotient m cArgs)).toNat = (0#64 : Val).toNat at h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, show (0#64 : Val).toNat = 0 from rfl] at h0
      omega
    have hf18 : cFetch t2 = some ci18 :=
      fetchAt_of_loaded _ _ calleeBase t2 0x40 ci18 (ht2_mem ▸ hload) ht2_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t3, ht3_raw⟩ : ∃ t3, t3 = X86.step ci18 t2 := ⟨_, rfl⟩
    have ht3_st := c_step_div_mem t2 _ ht2_live rfl ht2_rdx hq_nz
    have ht3_eq' : X86.step ci18 t2 = t3 := ht3_raw.symm
    dsimp only [ci18] at ht3_eq'; dsimp only at ht3_st; rw [ht3_eq'] at ht3_st
    obtain ⟨ht3_live, ht3_mem_raw, ht3_rip_raw, _, ht3_reg⟩ := ht3_st
    have ht3_rip : t3.rip = calleeBase + 0x47#64 := by rw [ht3_rip_raw, ht2_rip, BitVec.add_assoc]; congr 1
    have ht3_mem : t3.mem = s.mem := ht3_mem_raw.trans ht2_mem
    have ht3_rsi : t3.regs.get .rsi = addr cArgs.config := by rw [ht3_reg .rsi (by decide) (by decide)]; exact ht2_rsi
    have hf19 : cFetch t3 = some ci19 :=
      fetchAt_of_loaded _ _ calleeBase t3 0x47 ci19 (ht3_mem ▸ hload) ht3_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t4, ht4_raw⟩ : ∃ t4, t4 = X86.step ci19 t3 := ⟨_, rfl⟩
    have ht4 : t4 = { t3 with
        regs := t3.regs.set .rcx (t3.mem.readSize .q (Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.minPerEpochChurnLimitOffset } t3 (t3.rip + 7#64))),
        rip := calleeBase + 0x4e#64 } := by
      rw [ht4_raw]; dsimp only [ci19]
      rw [c_step_mov_reg_mem_q t3 .rcx _ 7 ht3_live rfl, ht3_rip, BitVec.add_assoc]; congr 1
    have ht4_load : bytesLoaded (cBytes cArgs.preset) calleeBase t4.mem := by rw [ht4, ht3_mem]; exact hload
    have ht4_rip : t4.rip = calleeBase + 0x4e#64 := by rw [ht4]
    have hf20 : cFetch t4 = some ci20 :=
      fetchAt_of_loaded _ _ calleeBase t4 0x4e ci20 ht4_load ht4_rip
        hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t5, ht5_raw⟩ : ∃ t5, t5 = X86.step ci20 t4 := ⟨_, rfl⟩
    have ht5_live : t4.ms = none := by rw [ht4]; exact ht3_live
    have ht5_st := step_cmp_q_rax_rcx t4 ht5_live
    have ht5_eq' : X86.step ci20 t4 = t5 := ht5_raw.symm
    have hci20_eq : ci20 = i39 := rfl
    rw [hci20_eq] at ht5_eq'; rw [ht5_eq'] at ht5_st
    obtain ⟨ht5_live', ht5_mem_raw, ht5_rip_raw, _, _, ht5_regs⟩ := ht5_st
    have ht5_rip : t5.rip = calleeBase + 0x51#64 := by
      rw [ht5_rip_raw, show t4.rip = calleeBase + 0x4e#64 from by rw [ht4], BitVec.add_assoc]; congr 1
    have ht5_mem : t5.mem = s.mem := by rw [ht5_mem_raw, ht4, ht3_mem]
    have hf21 : cFetch t5 = some ci21 :=
      fetchAt_of_loaded _ _ calleeBase t5 0x51 ci21 (ht5_mem ▸ hload) ht5_rip
        hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t6, ht6_raw⟩ : ∃ t6, t6 = X86.step ci21 t5 := ⟨_, rfl⟩
    have ht6_st := c_step_cmov_b_q t5 .rax .rcx 4 ht5_live'
    have ht6_eq' : X86.step ci21 t5 = t6 := ht6_raw.symm
    dsimp only [ci21] at ht6_eq'; dsimp only at ht6_st; rw [ht6_eq'] at ht6_st
    obtain ⟨ht6_live, ht6_mem_raw, ht6_rip_raw, _, ht6_reg⟩ := ht6_st
    have ht6_rip : t6.rip = calleeBase + 0x55#64 := by rw [ht6_rip_raw, ht5_rip, BitVec.add_assoc]; congr 1
    have ht6_mem : t6.mem = s.mem := ht6_mem_raw.trans ht5_mem
    have ht6_r9 : t6.regs.get .r9 = addr cArgs.out := by
      rw [ht6_reg .r9 (by decide), ht5_regs, ht4, regs_set_ne _ _ _ (by decide),
        ht3_reg .r9 (by decide) (by decide), ht2_reg .r9 (by decide), ht1, regs_set_same]; exact hT_rdx
    have hf22 : cFetch t6 = some ci22 :=
      fetchAt_of_loaded _ _ calleeBase t6 0x55 ci22 (ht6_mem ▸ hload) ht6_rip
        hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t7, ht7_raw⟩ : ∃ t7, t7 = X86.step ci22 t6 := ⟨_, rfl⟩
    have ht7_st := c_step_mov_store_r9 t6 ht6_live
    have ht7_eq' : X86.step ci22 t6 = t7 := ht7_raw.symm
    rw [ht7_eq'] at ht7_st
    obtain ⟨ht7_live, ht7_mem_raw, ht7_rip_raw, _, ht7_regs⟩ := ht7_st
    have ht7_rip : t7.rip = calleeBase + 0x58#64 := by rw [ht7_rip_raw, ht6_rip, BitVec.add_assoc]; congr 1
    have ht7_load : bytesLoaded (cBytes cArgs.preset) calleeBase t7.mem := by
      refine bytesLoaded_of_agree hload (fun k => ?_)
      rw [ht7_mem_raw, ht6_mem, ht6_r9]
      exact writeSize_q_unchanged s.mem cArgs.out (t6.regs.get .rax) hfit_out _ (hdisjOut k.val (hsz ▸ k.isLt))
    have hf23 : cFetch t7 = some ci23 :=
      fetchAt_of_loaded _ _ calleeBase t7 0x58 ci23 ht7_load ht7_rip
        hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
    obtain ⟨t8, ht8_raw⟩ : ∃ t8, t8 = X86.step ci23 t7 := ⟨_, rfl⟩
    have ht8_st := c_step_xor_d_self t7 .rax 2 ht7_live
    have ht8_eq' : X86.step ci23 t7 = t8 := ht8_raw.symm
    dsimp only [ci23] at ht8_eq'; dsimp only at ht8_st; rw [ht8_eq'] at ht8_st
    obtain ⟨ht8_live, ht8_mem_raw, ht8_rip_raw, _, _, ht8_reg⟩ := ht8_st
    have ht8_rip : t8.rip = calleeBase + 0x5a#64 := by rw [ht8_rip_raw, ht7_rip, BitVec.add_assoc]; congr 1
    have ht8_load : bytesLoaded (cBytes cArgs.preset) calleeBase t8.mem := by rw [ht8_mem_raw]; exact ht7_load
    have ht8_rsp : t8.regs.get .rsp = s.regs.get .rsp := by
      rw [ht8_reg .rsp (by decide), ht7_regs, ht6_reg .rsp (by decide), ht5_regs, ht4,
        regs_set_ne _ _ _ (by decide), ht3_reg .rsp (by decide) (by decide),
        ht2_reg .rsp (by decide), ht1, regs_set_ne _ _ _ (by decide), hT_rsp]
    have ht8_canon : canonical (t8.mem.readSize .q (t8.regs.get .rsp)) = true := by
      have hread_rsp : t8.mem.readSize .q (t8.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
        rw [ht8_mem_raw, ht7_mem_raw, ht6_mem, ht6_r9, ht8_rsp]
        apply readSize_eq_of_agree
        intro j hj
        exact writeSize_q_unchanged s.mem cArgs.out (t6.regs.get .rax) hfit_out _ (hdisjStack j hj)
      rw [hread_rsp]; exact hcanonRet
    have hf24 : cFetch t8 = some ci24 :=
      fetchAt_of_loaded _ _ calleeBase t8 0x5a ci24 ht8_load ht8_rip
        hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [hsz]; decide)
    obtain ⟨t9, ht9_raw⟩ : ∃ t9, t9 = X86.step ci24 t8 := ⟨_, rfl⟩
    have hci24_eq : ci24 = i60 := rfl
    have ht9_st := step_ret_q t8 ht8_live ht8_canon
    rw [← hci24_eq, ← ht9_raw] at ht9_st
    let trT : List (Val × Instr) :=
      [(sT.rip, ci16), (t1.rip, ci17), (t2.rip, ci18), (t3.rip, ci19), (t4.rip, ci20),
       (t5.rip, ci21), (t6.rip, ci22), (t7.rip, ci23), (t8.rip, ci24)]
    have hrunT : Run cFetch sT trT t9 :=
      .step hT_live hf16 (ht1_raw ▸ .step ht1_live hf17 (ht2_raw ▸ .step ht2_live hf18
        (ht3_raw ▸ .step ht3_live hf19 (ht4_raw ▸ .step ht5_live hf20 (ht5_raw ▸ .step ht5_live' hf21
          (ht6_raw ▸ .step ht6_live hf22 (ht7_raw ▸ .step ht7_live hf23
            (ht8_raw ▸ .step ht8_live hf24 (ht9_raw ▸ .nil t9)))))))))
    have hclT : closes 0 trT = true := by
      simp [trT, closes, isReturn, isCall]
    have ha19 : Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.minPerEpochChurnLimitOffset }
        t3 (t3.rip + 7#64) = addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset) := by
      simp [Ea.addr, Ea.offset, ht3_rsi, ← BitVec.ofNat_add]
    have ht1_rsp : t1.regs.get .rsp = s.regs.get .rsp := by rw [ht1, regs_set_ne _ _ _ (by decide), hT_rsp]
    have ht2_rsp : t2.regs.get .rsp = s.regs.get .rsp := by rw [ht2_reg .rsp (by decide), ht1_rsp]
    have ht3_rsp : t3.regs.get .rsp = s.regs.get .rsp := by rw [ht3_reg .rsp (by decide) (by decide), ht2_rsp]
    have ht4_rsp : t4.regs.get .rsp = s.regs.get .rsp := by rw [ht4, regs_set_ne _ _ _ (by decide), ht3_rsp]
    have ht5_rsp : t5.regs.get .rsp = s.regs.get .rsp := by rw [ht5_regs, ht4_rsp]
    have ht6_rsp : t6.regs.get .rsp = s.regs.get .rsp := by rw [ht6_reg .rsp (by decide), ht5_rsp]
    have ht7_rsp : t7.regs.get .rsp = s.regs.get .rsp := by rw [ht7_regs, ht6_rsp]
    have hobsT : observe sT (trT.map Prod.snd) =
        [(sT, ci16), (t1, ci17), (t2, ci18), (t3, ci19), (t4, ci20),
         (t5, ci21), (t6, ci22), (t7, ci23), (t8, ci24)] := by
      simp only [trT, List.map, observe, ← ht1_raw, ← ht2_raw, ← ht3_raw, ← ht4_raw,
        ← ht5_raw, ← ht6_raw, ← ht7_raw, ← ht8_raw]
    refine ⟨t9, trT, hrunT, hclT, rfl, ?_, ?_, ?_⟩
    · rw [hobsT]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have h16 : accessOf ci16 sT = [] := by simp [accessOf, dataAccesses, operandAccess]
      have h17 : accessOf ci17 t1 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have h18 : accessOf ci18 t2 = [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩] := by
        simp only [accessOf, dataAccesses, operandAccess, Option.getD_some, Size.bytes]
        exact congrArg (fun x : Val => ([⟨false, x, 8⟩] : List DataAccess)) ha18
      have h19 : accessOf ci19 t3 = [⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩] := by
        simp only [accessOf, dataAccesses, operandAccess, Option.getD_some, Size.bytes]
        exact congrArg (fun x : Val => ([⟨false, x, 8⟩] : List DataAccess)) ha19
      have h20 : accessOf ci20 t4 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have h21 : accessOf ci21 t5 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have h22 : accessOf ci22 t6 = [⟨true, addr cArgs.out, 8⟩] := by
        simp only [accessOf, dataAccesses, operandAccess, Option.getD_some, Size.bytes, Ea.addr, Ea.offset,
          Bool.false_eq_true, ite_false, ht6_r9]
        simp [BitVec.add_zero]
      have h23 : accessOf ci23 t7 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have h24 : accessOf ci24 t8 = [⟨false, s.regs.get .rsp, 8⟩] := by
        simp only [accessOf, dataAccesses, ht8_rsp]; rfl
      rw [h16, h17, h18, h19, h20, h21, h22, h23, h24]; rfl
    · intro x hx
      rw [hobsT] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isCall]
    · intro x hx
      rw [hobsT] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hT_rsp
      · exact ht1_rsp
      · exact ht2_rsp
      · exact ht3_rsp
      · exact ht4_rsp
      · exact ht5_rsp
      · exact ht6_rsp
      · exact ht7_rsp
      · exact ht8_rsp
  -- Loop induction
  have hloop : ∀ (rem idx : Nat) (sL : Cpu),
      idx + rem = GetValidatorChurnLimit.validatorsCount m cArgs →
      sL.ms = none → sL.rip = calleeBase + 27#64 → sL.mem = s.mem →
      sL.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.currentEpoch m cArgs) →
      sL.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) →
      sL.regs.get .rcx = BitVec.ofNat 64 rem →
      sL.regs.get .rsi = addr cArgs.config → sL.regs.get .rdx = addr cArgs.out →
      sL.regs.get .rsp = s.regs.get .rsp →
      ∃ fL trL, Run cFetch sL trL fL ∧ closes 0 trL = true ∧
        trL.map Prod.snd =
          cLoopInstrs m cArgs idx rem ++ [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24] ∧
        accessList (observe sL (trL.map Prod.snd)) =
          cLoopAccesses m cArgs idx rem ++
            [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
             ⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
             ⟨true, addr cArgs.out, 8⟩,
             ⟨false, s.regs.get .rsp, 8⟩] ∧
        (∀ x ∈ observe sL (trL.map Prod.snd), isCall x.2 = false) ∧
        (∀ x ∈ observe sL (trL.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
    intro rem
    induction rem with
    | zero =>
      intro idx sL _ hL_live hL_rip hL_mem _ _ hL_rcx hL_rsi hL_rdx hL_rsp
      have hf6 : cFetch sL = some ci6 :=
        fetchAt_of_loaded _ _ calleeBase sL 0x1b ci6 (hL_mem ▸ hload) hL_rip hci.2.2.2.2.2.2.1 (by rw [hsz]; decide)
      obtain ⟨u1, hu1_raw⟩ : ∃ u1, u1 = X86.step ci6 sL := ⟨_, rfl⟩
      have hu1_st := c_step_test_self sL .rcx 3 hL_live
      have hu1_eq' : X86.step ci6 sL = u1 := hu1_raw.symm
      dsimp only [ci6] at hu1_eq'; dsimp only at hu1_st; rw [hu1_eq'] at hu1_st
      obtain ⟨hu1_live, hu1_mem_raw, hu1_rip_raw, _, hu1_cc, hu1_regs⟩ := hu1_st
      have hu1_rip : u1.rip = calleeBase + 0x1e#64 := by rw [hu1_rip_raw, hL_rip, BitVec.add_assoc]; congr 1
      have hu1_mem : u1.mem = s.mem := hu1_mem_raw.trans hL_mem
      have hcc_t : Cc.eval .e u1.flags = true := by rw [hu1_cc, hL_rcx]; decide
      have hcan_j : canonical (u1.rip + 2#64 + 0x1b#64) = true := by
        have hsum : u1.rip + 2#64 + 0x1b#64 = calleeBase + BitVec.ofNat 64 0x3b := by rw [hu1_rip]; exact bv_add_0x1e_exit calleeBase
        rw [hsum]; exact bytesLoaded_canonical_at hload 0x3b (by rw [hsz]; decide)
      have hf7 : cFetch u1 = some ci7 :=
        fetchAt_of_loaded _ _ calleeBase u1 0x1e ci7 (hu1_mem ▸ hload) hu1_rip hci.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
      obtain ⟨u2, hu2_raw⟩ : ∃ u2, u2 = X86.step ci7 u1 := ⟨_, rfl⟩
      have hu2_st := c_step_jcc u1 .e 0x1b#64 2 hu1_live (by rw [hcc_t]; exact hcan_j)
      have hu2_eq' : X86.step ci7 u1 = u2 := hu2_raw.symm
      dsimp only [ci7] at hu2_eq'; dsimp only at hu2_st; rw [hu2_eq'] at hu2_st
      obtain ⟨hu2_live, hu2_mem_raw, hu2_rip_raw, _, hu2_regs⟩ := hu2_st
      have hu2_rip : u2.rip = calleeBase + 0x3b#64 := by simp only [hu2_rip_raw, hcc_t, ite_true, hu1_rip]; exact bv_add_0x1e_exit calleeBase
      have hu2_mem : u2.mem = s.mem := hu2_mem_raw.trans hu1_mem
      obtain ⟨fT, trT, hrunT, hclT, hmapT, haccT, hncT, hrspT⟩ :=
        htail u2 hu2_live hu2_rip hu2_mem (by rw [hu2_regs, hu1_regs]; exact hL_rsi)
          (by rw [hu2_regs, hu1_regs]; exact hL_rdx) (by rw [hu2_regs, hu1_regs]; exact hL_rsp)
      refine ⟨fT, (sL.rip, ci6) :: (u1.rip, ci7) :: trT,
        .step hL_live hf6 (hu1_raw ▸ .step hu1_live hf7 (hu2_raw ▸ hrunT)), ?_, ?_, ?_, ?_, ?_⟩
      · rw [closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
          closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]), hclT]
      · simp [cLoopInstrs, hmapT]
      · simp only [cLoopAccesses, List.nil_append, List.map_cons, observe, ← hu1_raw, ← hu2_raw,
          accessList, List.flatMap_cons]
        have hacc6 : accessOf ci6 sL = [] := by simp [accessOf, dataAccesses, operandAccess]
        have hacc7 : accessOf ci7 u1 = [] := by simp [accessOf, dataAccesses]
        rw [hacc6, hacc7, List.nil_append, List.nil_append]
        exact haccT
      · intro x hx
        simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp [isCall]
        · simp [isCall]
        · exact hncT x hx
      · intro x hx
        simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hL_rsp
        · rw [hu1_regs]; exact hL_rsp
        · exact hrspT x hx
    | succ rem ih =>
      intro idx sL hsum hL_live hL_rip hL_mem hL_r8 hL_r9 hL_rcx hL_rsi hL_rdx hL_rsp
      have hidx_lt : idx < GetValidatorChurnLimit.validatorsCount m cArgs := by omega
      have hrem_lt : rem + 1 < 2 ^ 64 := by
        have := GetValidatorChurnLimit.u64At_lt m (cArgs.state + GetValidatorChurnLimit.validatorsCountOffset cArgs.preset)
        change GetValidatorChurnLimit.validatorsCount m cArgs < 2 ^ 64 at this; omega
      have hcur_lt : GetValidatorChurnLimit.currentEpoch m cArgs < 2 ^ 64 := by
        unfold GetValidatorChurnLimit.currentEpoch GetValidatorChurnLimit.currentEpochAt
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (GetValidatorChurnLimit.u64At_lt m _)
      have hact_lt : GetValidatorChurnLimit.validatorActivationEpoch m cArgs idx < 2 ^ 64 :=
        GetValidatorChurnLimit.u64At_lt m _
      have hexit_lt : GetValidatorChurnLimit.validatorExitEpoch m cArgs idx < 2 ^ 64 :=
        GetValidatorChurnLimit.u64At_lt m _
      have hf6 : cFetch sL = some ci6 :=
        fetchAt_of_loaded _ _ calleeBase sL 0x1b ci6 (hL_mem ▸ hload) hL_rip hci.2.2.2.2.2.2.1 (by rw [hsz]; decide)
      obtain ⟨u1, hu1_raw⟩ : ∃ u1, u1 = X86.step ci6 sL := ⟨_, rfl⟩
      have hu1_st := c_step_test_self sL .rcx 3 hL_live
      have hu1_eq' : X86.step ci6 sL = u1 := hu1_raw.symm
      dsimp only [ci6] at hu1_eq'; dsimp only at hu1_st; rw [hu1_eq'] at hu1_st
      obtain ⟨hu1_live, hu1_mem_raw, hu1_rip_raw, _, hu1_cc, hu1_regs⟩ := hu1_st
      have hu1_rip : u1.rip = calleeBase + 0x1e#64 := by rw [hu1_rip_raw, hL_rip, BitVec.add_assoc]; congr 1
      have hu1_mem : u1.mem = s.mem := hu1_mem_raw.trans hL_mem
      have hcc_f : Cc.eval .e u1.flags = false := by
        rw [hu1_cc, hL_rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]; simp
      have hcan_n : canonical (u1.rip + 2#64) = true := by
        have h20 : u1.rip + 2#64 = calleeBase + BitVec.ofNat 64 0x20 := by rw [hu1_rip]; exact bv_add_0x1e_next calleeBase
        rw [h20]; exact bytesLoaded_canonical_at hload 0x20 (by rw [hsz]; decide)
      have hf7 : cFetch u1 = some ci7 :=
        fetchAt_of_loaded _ _ calleeBase u1 0x1e ci7 (hu1_mem ▸ hload) hu1_rip hci.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
      obtain ⟨u2, hu2_raw⟩ : ∃ u2, u2 = X86.step ci7 u1 := ⟨_, rfl⟩
      have hu2_st := c_step_jcc u1 .e 0x1b#64 2 hu1_live (by rw [hcc_f]; exact hcan_n)
      have hu2_eq' : X86.step ci7 u1 = u2 := hu2_raw.symm
      dsimp only [ci7] at hu2_eq'; dsimp only at hu2_st; rw [hu2_eq'] at hu2_st
      obtain ⟨hu2_live, hu2_mem_raw, hu2_rip_raw, _, hu2_regs⟩ := hu2_st
      have hu2_rip : u2.rip = calleeBase + 0x20#64 := by simp only [hu2_rip_raw, hcc_f, Bool.false_eq_true, ite_false, hu1_rip]; exact bv_add_0x1e_next calleeBase
      have hu2_mem : u2.mem = s.mem := hu2_mem_raw.trans hu1_mem
      have hu2_r9 : u2.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by
        rw [hu2_regs, hu1_regs]; exact hL_r9
      have hu2_r8 : u2.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.currentEpoch m cArgs) := by
        rw [hu2_regs, hu1_regs]; exact hL_r8
      have hf8 : cFetch u2 = some ci8 :=
        fetchAt_of_loaded _ _ calleeBase u2 0x20 ci8 (hu2_mem ▸ hload) hu2_rip hci.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
      obtain ⟨u3, hu3_raw⟩ : ∃ u3, u3 = X86.step ci8 u2 := ⟨_, rfl⟩
      have hu3_st := c_step_cmp_mem_reg_q u2 { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset } .r8 4 hu2_live rfl
      have hu3_eq' : X86.step ci8 u2 = u3 := hu3_raw.symm
      dsimp only [ci8] at hu3_eq'; dsimp only at hu3_st; rw [hu3_eq'] at hu3_st
      obtain ⟨hu3_live, hu3_mem_raw, hu3_rip_raw, _, hu3_cc, hu3_regs⟩ := hu3_st
      have hu3_rip : u3.rip = calleeBase + 0x24#64 := by rw [hu3_rip_raw, hu2_rip, BitVec.add_assoc]; congr 1
      have hu3_mem : u3.mem = s.mem := hu3_mem_raw.trans hu2_mem
      have ha8 : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset }
          u2 (u2.rip + 4#64) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorActivationEpochOffset) := by
        simp [Ea.addr, Ea.offset, hu2_r9, ← BitVec.ofNat_add]
      have hv8 : u2.mem.readSize .q (Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset } u2 (u2.rip + 4#64)) =
          BitVec.ofNat 64 (GetValidatorChurnLimit.validatorActivationEpoch m cArgs idx) := by
        rw [ha8, hu2_mem]; exact hread_val idx _ hidx_lt (by decide)
      -- Suffix helper from +0x2f (ci13, ci14, ci15 -> back to +0x1b)
      have hsuf : ∀ (sS : Cpu),
          sS.ms = none → sS.rip = calleeBase + 0x2f#64 → sS.mem = s.mem →
          sS.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.currentEpoch m cArgs) →
          sS.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) →
          sS.regs.get .rcx = BitVec.ofNat 64 (rem + 1) →
          sS.regs.get .rsi = addr cArgs.config → sS.regs.get .rdx = addr cArgs.out →
          sS.regs.get .rsp = s.regs.get .rsp →
          ∃ fS trS, Run cFetch sS trS fS ∧ closes 0 trS = true ∧
            trS.map Prod.snd = [ci13, ci14, ci15] ++ cLoopInstrs m cArgs (idx + 1) rem ++
              [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24] ∧
            accessList (observe sS (trS.map Prod.snd)) =
              cLoopAccesses m cArgs (idx + 1) rem ++
                [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
                 ⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
                 ⟨true, addr cArgs.out, 8⟩,
                 ⟨false, s.regs.get .rsp, 8⟩] ∧
            (∀ x ∈ observe sS (trS.map Prod.snd), isCall x.2 = false) ∧
            (∀ x ∈ observe sS (trS.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
        intro sS hS_live hS_rip hS_mem hS_r8 hS_r9 hS_rcx hS_rsi hS_rdx hS_rsp
        have hf13 : cFetch sS = some ci13 :=
          fetchAt_of_loaded _ _ calleeBase sS 0x2f ci13 (hS_mem ▸ hload) hS_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
        obtain ⟨v1, hv1_raw⟩ : ∃ v1, v1 = X86.step ci13 sS := ⟨_, rfl⟩
        have hv1_st := c_step_add_reg_imm_q sS .r9 (BitVec.ofNat 64 GetValidatorChurnLimit.validatorMemBytes) 7 hS_live
        have hv1_eq' : X86.step ci13 sS = v1 := hv1_raw.symm
        dsimp only [ci13] at hv1_eq'; dsimp only at hv1_st; rw [hv1_eq'] at hv1_st
        obtain ⟨hv1_live, hv1_mem_raw, hv1_rip_raw, _, hv1_r9_raw, hv1_reg⟩ := hv1_st
        have hv1_rip : v1.rip = calleeBase + 0x36#64 := by rw [hv1_rip_raw, hS_rip, BitVec.add_assoc]; congr 1
        have hv1_mem : v1.mem = s.mem := hv1_mem_raw.trans hS_mem
        have hv1_r9 : v1.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs (idx + 1)) := by
          rw [hv1_r9_raw, hS_r9]
          unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt addr
          rw [← BitVec.ofNat_add]
          apply congrArg (BitVec.ofNat 64)
          unfold GetValidatorChurnLimit.validatorMemBytes; omega
        have hf14 : cFetch v1 = some ci14 :=
          fetchAt_of_loaded _ _ calleeBase v1 0x36 ci14 (hv1_mem ▸ hload) hv1_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
        obtain ⟨v2, hv2_raw⟩ : ∃ v2, v2 = X86.step ci14 v1 := ⟨_, rfl⟩
        have hv2_st := c_step_dec_reg_q v1 .rcx 3 hv1_live
        have hv2_eq' : X86.step ci14 v1 = v2 := hv2_raw.symm
        dsimp only [ci14] at hv2_eq'; dsimp only at hv2_st; rw [hv2_eq'] at hv2_st
        obtain ⟨hv2_live, hv2_mem_raw, hv2_rip_raw, _, hv2_rcx_raw, hv2_reg⟩ := hv2_st
        have hv2_rip : v2.rip = calleeBase + 0x39#64 := by rw [hv2_rip_raw, hv1_rip, BitVec.add_assoc]; congr 1
        have hv2_mem : v2.mem = s.mem := hv2_mem_raw.trans hv1_mem
        have hv2_rcx : v2.regs.get .rcx = BitVec.ofNat 64 rem := by
          rw [hv2_rcx_raw, hv1_reg .rcx (by decide), hS_rcx]
          apply BitVec.eq_of_toNat_eq
          have h1 : (BitVec.ofNat 64 (rem + 1) - 1#64 : Val).toNat = rem := by
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt, show (1 : Nat) % 2 ^ 64 = 1 from rfl]; omega
          rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hcan_back : canonical (v2.rip + 2#64 + 0xffffffffffffffe0#64) = true := by
          have hb : v2.rip + 2#64 + 0xffffffffffffffe0#64 = calleeBase + BitVec.ofNat 64 27 := by rw [hv2_rip]; exact bv_add_0x39_back calleeBase
          rw [hb]; exact bytesLoaded_canonical_at hload 27 (by rw [hsz]; decide)
        have hf15 : cFetch v2 = some ci15 :=
          fetchAt_of_loaded _ _ calleeBase v2 0x39 ci15 (hv2_mem ▸ hload) hv2_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
        obtain ⟨v3, hv3_raw⟩ : ∃ v3, v3 = X86.step ci15 v2 := ⟨_, rfl⟩
        have hv3_st := c_step_jmp v2 0xffffffffffffffe0#64 2 hv2_live hcan_back
        have hv3_eq' : X86.step ci15 v2 = v3 := hv3_raw.symm
        dsimp only [ci15] at hv3_eq'; dsimp only at hv3_st; rw [hv3_eq'] at hv3_st
        obtain ⟨hv3_live, hv3_mem_raw, hv3_rip_raw, _, hv3_regs⟩ := hv3_st
        have hv3_rip : v3.rip = calleeBase + 27#64 := by rw [hv3_rip_raw, hv2_rip]; exact bv_add_0x39_back calleeBase
        have hv3_mem : v3.mem = s.mem := hv3_mem_raw.trans hv2_mem
        obtain ⟨fR, trR, hrunR, hclR, hmapR, haccR, hncR, hrspR⟩ :=
          ih (idx + 1) v3 (by omega) hv3_live hv3_rip hv3_mem
            (by rw [hv3_regs, hv2_reg .r8 (by decide), hv1_reg .r8 (by decide)]; exact hS_r8)
            (by rw [hv3_regs, hv2_reg .r9 (by decide)]; exact hv1_r9)
            (by rw [hv3_regs]; exact hv2_rcx)
            (by rw [hv3_regs, hv2_reg .rsi (by decide), hv1_reg .rsi (by decide)]; exact hS_rsi)
            (by rw [hv3_regs, hv2_reg .rdx (by decide), hv1_reg .rdx (by decide)]; exact hS_rdx)
            (by rw [hv3_regs, hv2_reg .rsp (by decide), hv1_reg .rsp (by decide)]; exact hS_rsp)
        refine ⟨fR, (sS.rip, ci13) :: (v1.rip, ci14) :: (v2.rip, ci15) :: trR,
          .step hS_live hf13 (hv1_raw ▸ .step hv1_live hf14 (hv2_raw ▸ .step hv2_live hf15 (hv3_raw ▸ hrunR))), ?_, ?_, ?_, ?_, ?_⟩
        · rw [closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
            closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
            closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]), hclR]
        · simp [hmapR]
        · simp only [List.map_cons, observe, ← hv1_raw, ← hv2_raw, ← hv3_raw, accessList, List.flatMap_cons]
          have h13 : accessOf ci13 sS = [] := by simp [accessOf, dataAccesses, operandAccess]
          have h14 : accessOf ci14 v1 = [] := by simp [accessOf, dataAccesses, operandAccess]
          have h15 : accessOf ci15 v2 = [] := by simp [accessOf, dataAccesses]
          rw [h13, h14, h15, List.nil_append, List.nil_append, List.nil_append]
          exact haccR
        · intro x hx
          simp only [List.map_cons, observe, ← hv1_raw, ← hv2_raw, ← hv3_raw, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | hx
          · simp [isCall]
          · simp [isCall]
          · simp [isCall]
          · exact hncR x hx
        · intro x hx
          simp only [List.map_cons, observe, ← hv1_raw, ← hv2_raw, ← hv3_raw, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | hx
          · exact hS_rsp
          · rw [hv1_reg .rsp (by decide)]; exact hS_rsp
          · rw [hv2_reg .rsp (by decide), hv1_reg .rsp (by decide)]; exact hS_rsp
          · exact hrspR x hx
      have hact_iff : Cc.eval .a u3.flags =
          decide (GetValidatorChurnLimit.currentEpoch m cArgs < GetValidatorChurnLimit.validatorActivationEpoch m cArgs idx) := by
        rw [hu3_cc, hv8, hu2_r8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcur_lt, Nat.mod_eq_of_lt hact_lt]
      have hf9 : cFetch u3 = some ci9 :=
        fetchAt_of_loaded _ _ calleeBase u3 0x24 ci9 (hu3_mem ▸ hload) hu3_rip hci.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
      by_cases hact : GetValidatorChurnLimit.validatorActivationEpoch m cArgs idx ≤ GetValidatorChurnLimit.currentEpoch m cArgs
      · have hcc9 : Cc.eval .a u3.flags = false := by rw [hact_iff, decide_eq_false_iff_not]; omega
        have hcan9 : canonical (u3.rip + 2#64) = true := by
          have h26 : u3.rip + 2#64 = calleeBase + BitVec.ofNat 64 0x26 := by rw [hu3_rip]; exact bv_add_0x24_next calleeBase
          rw [h26]; exact bytesLoaded_canonical_at hload 0x26 (by rw [hsz]; decide)
        obtain ⟨u4, hu4_raw⟩ : ∃ u4, u4 = X86.step ci9 u3 := ⟨_, rfl⟩
        have hu4_st := c_step_jcc u3 .a 0x09#64 2 hu3_live (by rw [hcc9]; exact hcan9)
        have hu4_eq' : X86.step ci9 u3 = u4 := hu4_raw.symm
        dsimp only [ci9] at hu4_eq'; dsimp only at hu4_st; rw [hu4_eq'] at hu4_st
        obtain ⟨hu4_live, hu4_mem_raw, hu4_rip_raw, _, hu4_regs⟩ := hu4_st
        have hu4_rip : u4.rip = calleeBase + 0x26#64 := by simp only [hu4_rip_raw, hcc9, Bool.false_eq_true, ite_false, hu3_rip]; exact bv_add_0x24_next calleeBase
        have hu4_mem : u4.mem = s.mem := hu4_mem_raw.trans hu3_mem
        have hu4_r8 : u4.regs.get .r8 = BitVec.ofNat 64 (GetValidatorChurnLimit.currentEpoch m cArgs) := by
          rw [hu4_regs, hu3_regs]; exact hu2_r8
        have hu4_r9 : u4.regs.get .r9 = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx) := by
          rw [hu4_regs, hu3_regs]; exact hu2_r9
        have hf10 : cFetch u4 = some ci10 :=
          fetchAt_of_loaded _ _ calleeBase u4 0x26 ci10 (hu4_mem ▸ hload) hu4_rip hci.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
        obtain ⟨u5, hu5_raw⟩ : ∃ u5, u5 = X86.step ci10 u4 := ⟨_, rfl⟩
        have hu5_st := c_step_cmp_reg_mem_q u4 .r8 { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorExitEpochOffset } 4 hu4_live rfl
        have hu5_eq' : X86.step ci10 u4 = u5 := hu5_raw.symm
        dsimp only [ci10] at hu5_eq'; dsimp only at hu5_st; rw [hu5_eq'] at hu5_st
        obtain ⟨hu5_live, hu5_mem_raw, hu5_rip_raw, _, hu5_cc, hu5_regs⟩ := hu5_st
        have hu5_rip : u5.rip = calleeBase + 0x2a#64 := by rw [hu5_rip_raw, hu4_rip, BitVec.add_assoc]; congr 1
        have hu5_mem : u5.mem = s.mem := hu5_mem_raw.trans hu4_mem
        have ha10 : Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorExitEpochOffset }
            u4 (u4.rip + 4#64) = addr (GetValidatorChurnLimit.validatorAddr m cArgs idx + GetValidatorChurnLimit.validatorExitEpochOffset) := by
          simp [Ea.addr, Ea.offset, hu4_r9, ← BitVec.ofNat_add]
        have hv10 : u4.mem.readSize .q (Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorExitEpochOffset } u4 (u4.rip + 4#64)) =
            BitVec.ofNat 64 (GetValidatorChurnLimit.validatorExitEpoch m cArgs idx) := by
          rw [ha10, hu4_mem]; exact hread_val idx _ hidx_lt (by decide)
        have hex_iff : Cc.eval .ae u5.flags =
            decide (GetValidatorChurnLimit.validatorExitEpoch m cArgs idx ≤ GetValidatorChurnLimit.currentEpoch m cArgs) := by
          rw [hu5_cc, hv10, hu4_r8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hexit_lt, Nat.mod_eq_of_lt hcur_lt]
        have hf11 : cFetch u5 = some ci11 :=
          fetchAt_of_loaded _ _ calleeBase u5 0x2a ci11 (hu5_mem ▸ hload) hu5_rip hci.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
        by_cases hexit : GetValidatorChurnLimit.currentEpoch m cArgs < GetValidatorChurnLimit.validatorExitEpoch m cArgs idx
        · have hcc11 : Cc.eval .ae u5.flags = false := by rw [hex_iff, decide_eq_false_iff_not]; omega
          have hcan11 : canonical (u5.rip + 2#64) = true := by
            have h2c : u5.rip + 2#64 = calleeBase + BitVec.ofNat 64 0x2c := by rw [hu5_rip]; exact bv_add_0x2a_next calleeBase
            rw [h2c]; exact bytesLoaded_canonical_at hload 0x2c (by rw [hsz]; decide)
          obtain ⟨u6, hu6_raw⟩ : ∃ u6, u6 = X86.step ci11 u5 := ⟨_, rfl⟩
          have hu6_st := c_step_jcc u5 .ae 0x03#64 2 hu5_live (by rw [hcc11]; exact hcan11)
          have hu6_eq' : X86.step ci11 u5 = u6 := hu6_raw.symm
          dsimp only [ci11] at hu6_eq'; dsimp only at hu6_st; rw [hu6_eq'] at hu6_st
          obtain ⟨hu6_live, hu6_mem_raw, hu6_rip_raw, _, hu6_regs⟩ := hu6_st
          have hu6_rip : u6.rip = calleeBase + 0x2c#64 := by simp only [hu6_rip_raw, hcc11, Bool.false_eq_true, ite_false, hu5_rip]; exact bv_add_0x2a_next calleeBase
          have hu6_mem : u6.mem = s.mem := hu6_mem_raw.trans hu5_mem
          have hf12 : cFetch u6 = some ci12 :=
            fetchAt_of_loaded _ _ calleeBase u6 0x2c ci12 (hu6_mem ▸ hload) hu6_rip hci.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsz]; decide)
          obtain ⟨u7, hu7_raw⟩ : ∃ u7, u7 = X86.step ci12 u6 := ⟨_, rfl⟩
          have hu7_st := c_step_inc_reg_q u6 .rax 3 hu6_live
          have hu7_eq' : X86.step ci12 u6 = u7 := hu7_raw.symm
          dsimp only [ci12] at hu7_eq'; dsimp only at hu7_st; rw [hu7_eq'] at hu7_st
          obtain ⟨hu7_live, hu7_mem_raw, hu7_rip_raw, _, hu7_reg⟩ := hu7_st
          have hu7_rip : u7.rip = calleeBase + 0x2f#64 := by rw [hu7_rip_raw, hu6_rip, BitVec.add_assoc]; congr 1
          have hu7_mem : u7.mem = s.mem := hu7_mem_raw.trans hu6_mem
          obtain ⟨fS, trS, hrunS, hclS, hmapS, haccS, hncS, hrspS⟩ :=
            hsuf u7 hu7_live hu7_rip hu7_mem
              (by rw [hu7_reg .r8 (by decide), hu6_regs, hu5_regs]; exact hu4_r8)
              (by rw [hu7_reg .r9 (by decide), hu6_regs, hu5_regs]; exact hu4_r9)
              (by rw [hu7_reg .rcx (by decide), hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rcx)
              (by rw [hu7_reg .rsi (by decide), hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsi)
              (by rw [hu7_reg .rdx (by decide), hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rdx)
              (by rw [hu7_reg .rsp (by decide), hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp)
          refine ⟨fS, (sL.rip, ci6) :: (u1.rip, ci7) :: (u2.rip, ci8) :: (u3.rip, ci9) ::
              (u4.rip, ci10) :: (u5.rip, ci11) :: (u6.rip, ci12) :: trS,
            .step hL_live hf6 (hu1_raw ▸ .step hu1_live hf7 (hu2_raw ▸ .step hu2_live hf8 (hu3_raw ▸ .step hu3_live hf9
              (hu4_raw ▸ .step hu4_live hf10 (hu5_raw ▸ .step hu5_live hf11 (hu6_raw ▸ .step hu6_live hf12 (hu7_raw ▸ hrunS))))))), ?_, ?_, ?_, ?_, ?_⟩
          · rw [closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]), hclS]
          · simp [cLoopInstrs, hact, hexit, hmapS]
          · simp only [cLoopAccesses, hact, ↓reduceIte, List.append_assoc, List.map_cons, observe,
              ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, ← hu5_raw, ← hu6_raw, ← hu7_raw,
              accessList, List.flatMap_cons]
            have h6 : accessOf ci6 sL = [] := by simp [accessOf, dataAccesses, operandAccess]
            have h7 : accessOf ci7 u1 = [] := by simp [accessOf, dataAccesses]
            have h8 : accessOf ci8 u2 = [⟨false, Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset } u2 (u2.rip + 4#64), 8⟩] := by
              simp [accessOf, dataAccesses, operandAccess]
            have h9 : accessOf ci9 u3 = [] := by simp [accessOf, dataAccesses]
            have h10 : accessOf ci10 u4 = [⟨false, Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorExitEpochOffset } u4 (u4.rip + 4#64), 8⟩] := by
              simp [accessOf, dataAccesses, operandAccess]
            have h11 : accessOf ci11 u5 = [] := by simp [accessOf, dataAccesses]
            have h12 : accessOf ci12 u6 = [] := by simp [accessOf, dataAccesses, operandAccess]
            rw [h6, h7, h8, h9, h10, h11, h12, ha8, ha10]
            simpa [accessList] using haccS
          · intro x hx
            simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, ← hu5_raw, ← hu6_raw, ← hu7_raw, List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · exact hncS x hx
          · intro x hx
            simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, ← hu5_raw, ← hu6_raw, ← hu7_raw, List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hx
            · exact hL_rsp
            · rw [hu1_regs]; exact hL_rsp
            · rw [hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · exact hrspS x hx
        · have hcc11 : Cc.eval .ae u5.flags = true := by rw [hex_iff, decide_eq_true_eq]; omega
          have hcan11 : canonical (u5.rip + 2#64 + 0x03#64) = true := by
            have h2f : u5.rip + 2#64 + 0x03#64 = calleeBase + BitVec.ofNat 64 0x2f := by rw [hu5_rip]; exact bv_add_0x2a_jump calleeBase
            rw [h2f]; exact bytesLoaded_canonical_at hload 0x2f (by rw [hsz]; decide)
          obtain ⟨u6, hu6_raw⟩ : ∃ u6, u6 = X86.step ci11 u5 := ⟨_, rfl⟩
          have hu6_st := c_step_jcc u5 .ae 0x03#64 2 hu5_live (by rw [hcc11]; exact hcan11)
          have hu6_eq' : X86.step ci11 u5 = u6 := hu6_raw.symm
          dsimp only [ci11] at hu6_eq'; dsimp only at hu6_st; rw [hu6_eq'] at hu6_st
          obtain ⟨hu6_live, hu6_mem_raw, hu6_rip_raw, _, hu6_regs⟩ := hu6_st
          have hu6_rip : u6.rip = calleeBase + 0x2f#64 := by simp only [hu6_rip_raw, hcc11, ite_true, hu5_rip]; exact bv_add_0x2a_jump calleeBase
          have hu6_mem : u6.mem = s.mem := hu6_mem_raw.trans hu5_mem
          obtain ⟨fS, trS, hrunS, hclS, hmapS, haccS, hncS, hrspS⟩ :=
            hsuf u6 hu6_live hu6_rip hu6_mem
              (by rw [hu6_regs, hu5_regs]; exact hu4_r8)
              (by rw [hu6_regs, hu5_regs]; exact hu4_r9)
              (by rw [hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rcx)
              (by rw [hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsi)
              (by rw [hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rdx)
              (by rw [hu6_regs, hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp)
          refine ⟨fS, (sL.rip, ci6) :: (u1.rip, ci7) :: (u2.rip, ci8) :: (u3.rip, ci9) ::
              (u4.rip, ci10) :: (u5.rip, ci11) :: trS,
            .step hL_live hf6 (hu1_raw ▸ .step hu1_live hf7 (hu2_raw ▸ .step hu2_live hf8 (hu3_raw ▸ .step hu3_live hf9
              (hu4_raw ▸ .step hu4_live hf10 (hu5_raw ▸ .step hu5_live hf11 (hu6_raw ▸ hrunS)))))), ?_, ?_, ?_, ?_, ?_⟩
          · rw [closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
              closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]), hclS]
          · simp [cLoopInstrs, hact, hexit, hmapS]
          · simp only [cLoopAccesses, hact, ↓reduceIte, List.append_assoc, List.map_cons, observe,
              ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, ← hu5_raw, ← hu6_raw,
              accessList, List.flatMap_cons]
            have h6 : accessOf ci6 sL = [] := by simp [accessOf, dataAccesses, operandAccess]
            have h7 : accessOf ci7 u1 = [] := by simp [accessOf, dataAccesses]
            have h8 : accessOf ci8 u2 = [⟨false, Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset } u2 (u2.rip + 4#64), 8⟩] := by
              simp [accessOf, dataAccesses, operandAccess]
            have h9 : accessOf ci9 u3 = [] := by simp [accessOf, dataAccesses]
            have h10 : accessOf ci10 u4 = [⟨false, Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorExitEpochOffset } u4 (u4.rip + 4#64), 8⟩] := by
              simp [accessOf, dataAccesses, operandAccess]
            have h11 : accessOf ci11 u5 = [] := by simp [accessOf, dataAccesses]
            rw [h6, h7, h8, h9, h10, h11, ha8, ha10]
            simpa [accessList] using haccS
          · intro x hx
            simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, ← hu5_raw, ← hu6_raw, List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · simp [isCall]
            · exact hncS x hx
          · intro x hx
            simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, ← hu5_raw, ← hu6_raw, List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx
            · exact hL_rsp
            · rw [hu1_regs]; exact hL_rsp
            · rw [hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · rw [hu5_regs, hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
            · exact hrspS x hx
      · have hcc9 : Cc.eval .a u3.flags = true := by rw [hact_iff, decide_eq_true_eq]; omega
        have hcan9 : canonical (u3.rip + 2#64 + 0x09#64) = true := by
          have h2f : u3.rip + 2#64 + 0x09#64 = calleeBase + BitVec.ofNat 64 0x2f := by rw [hu3_rip]; exact bv_add_0x24_jump calleeBase
          rw [h2f]; exact bytesLoaded_canonical_at hload 0x2f (by rw [hsz]; decide)
        obtain ⟨u4, hu4_raw⟩ : ∃ u4, u4 = X86.step ci9 u3 := ⟨_, rfl⟩
        have hu4_st := c_step_jcc u3 .a 0x09#64 2 hu3_live (by rw [hcc9]; exact hcan9)
        have hu4_eq' : X86.step ci9 u3 = u4 := hu4_raw.symm
        dsimp only [ci9] at hu4_eq'; dsimp only at hu4_st; rw [hu4_eq'] at hu4_st
        obtain ⟨hu4_live, hu4_mem_raw, hu4_rip_raw, _, hu4_regs⟩ := hu4_st
        have hu4_rip : u4.rip = calleeBase + 0x2f#64 := by simp only [hu4_rip_raw, hcc9, ite_true, hu3_rip]; exact bv_add_0x24_jump calleeBase
        have hu4_mem : u4.mem = s.mem := hu4_mem_raw.trans hu3_mem
        obtain ⟨fS, trS, hrunS, hclS, hmapS, haccS, hncS, hrspS⟩ :=
          hsuf u4 hu4_live hu4_rip hu4_mem
            (by rw [hu4_regs, hu3_regs]; exact hu2_r8)
            (by rw [hu4_regs, hu3_regs]; exact hu2_r9)
            (by rw [hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rcx)
            (by rw [hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsi)
            (by rw [hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rdx)
            (by rw [hu4_regs, hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp)
        refine ⟨fS, (sL.rip, ci6) :: (u1.rip, ci7) :: (u2.rip, ci8) :: (u3.rip, ci9) :: trS,
          .step hL_live hf6 (hu1_raw ▸ .step hu1_live hf7 (hu2_raw ▸ .step hu2_live hf8 (hu3_raw ▸ .step hu3_live hf9 (hu4_raw ▸ hrunS)))), ?_, ?_, ?_, ?_, ?_⟩
        · rw [closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
            closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
            closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
            closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]), hclS]
        · simp [cLoopInstrs, hact, hmapS]
        · simp only [cLoopAccesses, hact, ↓reduceIte, List.append_assoc, List.map_cons, observe,
            ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw,
            accessList, List.flatMap_cons]
          have h6 : accessOf ci6 sL = [] := by simp [accessOf, dataAccesses, operandAccess]
          have h7 : accessOf ci7 u1 = [] := by simp [accessOf, dataAccesses]
          have h8 : accessOf ci8 u2 = [⟨false, Ea.addr { base := some .r9, disp := BitVec.ofNat 64 GetValidatorChurnLimit.validatorActivationEpochOffset } u2 (u2.rip + 4#64), 8⟩] := by
            simp [accessOf, dataAccesses, operandAccess]
          have h9 : accessOf ci9 u3 = [] := by simp [accessOf, dataAccesses]
          rw [h6, h7, h8, h9, ha8]
          simpa [accessList] using haccS
        · intro x hx
          simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hx
          · simp [isCall]
          · simp [isCall]
          · simp [isCall]
          · simp [isCall]
          · exact hncS x hx
        · intro x hx
          simp only [List.map_cons, observe, ← hu1_raw, ← hu2_raw, ← hu3_raw, ← hu4_raw, List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hx
          · exact hL_rsp
          · rw [hu1_regs]; exact hL_rsp
          · rw [hu2_regs, hu1_regs]; exact hL_rsp
          · rw [hu3_regs, hu2_regs, hu1_regs]; exact hL_rsp
          · exact hrspS x hx
  -- Stitch prologue + loop
  obtain ⟨f0, trL, hrunL, hclL, hmapL, haccL, hncL, hrspL⟩ :=
    hloop (GetValidatorChurnLimit.validatorsCount m cArgs) 0 s6 (Nat.zero_add _)
      hs6_live hs6_rip hs6_mem hs6_r8 hs6_r9 hs6_rcx hs6_rsi hs6_rdx hs6_rsp
  let trPreC : List (Val × Instr) :=
    [(s.rip, ci0), (s1.rip, ci1 cArgs.preset), (s2.rip, ci2 cArgs.preset),
     (s3.rip, ci3 cArgs.preset), (s4.rip, ci4), (s5.rip, ci5)]
  let tr0 : List (Val × Instr) := trPreC ++ trL
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs4_live : s4.ms = none := by rw [hs4, hs3]; exact hs2_live
  have hrun_preC : Run cFetch s trPreC s6 :=
    .step hlive hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸ .step hs2_live hf2
      (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸ .step hs4_live hf4
        (hs5_raw ▸ .step hs5_live hf5 (hs6_raw ▸ .nil s6))))))
  have hrun0 : Run cFetch s tr0 f0 := Run.append hrun_preC hrunL
  have hcl0 : closes 0 tr0 = true := by
    simp only [tr0, trPreC, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
      closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
      closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
      closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
      closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]),
      closes_prefix_noncall_nonret (by simp [isCall]) (by simp [isReturn]), hclL]
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun0 hcl0
  have hmap0 : tr0.map Prod.snd = cFullInstrs m cArgs := by
    simp [tr0, trPreC, hmapL, cFullInstrs]
  have hobs0 : observe s (cFullInstrs m cArgs) =
      [(s, ci0), (s1, ci1 cArgs.preset), (s2, ci2 cArgs.preset), (s3, ci3 cArgs.preset), (s4, ci4), (s5, ci5)] ++
      observe s6 (cLoopInstrs m cArgs 0 (GetValidatorChurnLimit.validatorsCount m cArgs) ++
        [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24]) := by
    have hsp : cFullInstrs m cArgs =
        [ci0, ci1 cArgs.preset, ci2 cArgs.preset, ci3 cArgs.preset, ci4, ci5] ++
        (cLoopInstrs m cArgs 0 (GetValidatorChurnLimit.validatorsCount m cArgs) ++
          [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24]) := by
      simp [cFullInstrs]
    rw [hsp, observe_append]
    simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
    have hfold6 : ([ci0, ci1 cArgs.preset, ci2 cArgs.preset, ci3 cArgs.preset, ci4, ci5] : List Instr).foldl
        (fun st i => X86.step i st) s = s6 := by
      simp only [List.foldl_cons, List.foldl_nil, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
    rw [hfold6]
  refine ⟨hmap0, ?_, ?_, ?_⟩
  · rw [hmap0, hobs0]
    simp only [accessList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h0 : accessOf ci0 s = [⟨false, Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 GetValidatorChurnLimit.beaconStateSlotOffset } s (s.rip + 4#64), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]
    have h1 : accessOf (ci1 cArgs.preset) s1 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have h2 : accessOf (ci2 cArgs.preset) s2 = [⟨false, Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsCountOffset cArgs.preset) } s2 (s2.rip + 7#64), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]
    have h3 : accessOf (ci3 cArgs.preset) s3 = [⟨false, Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (GetValidatorChurnLimit.validatorsOffset cArgs.preset) } s3 (s3.rip + 7#64), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]
    have h4 : accessOf ci4 s4 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have h5 : accessOf ci5 s5 = [] := by simp [accessOf, dataAccesses, operandAccess]
    rw [h0, h1, h2, h3, h4, h5, ha0, ha2, ha3]
    have haccL' : (observe s6 (cLoopInstrs m cArgs 0 (GetValidatorChurnLimit.validatorsCount m cArgs) ++
        [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24])).flatMap (fun x => accessOf x.2 x.1) =
        cLoopAccesses m cArgs 0 (GetValidatorChurnLimit.validatorsCount m cArgs) ++
          [⟨false, addr (cArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset), 8⟩,
           ⟨false, addr (cArgs.config + GetValidatorChurnLimit.minPerEpochChurnLimitOffset), 8⟩,
           ⟨true, addr cArgs.out, 8⟩, ⟨false, s.regs.get .rsp, 8⟩] := by
      simpa [accessList, hmapL] using haccL
    rw [haccL']
    simp [cFullAccesses]
  · intro x hx
    rw [hmap0, hobs0, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isCall]
    · have hx' : x ∈ observe s6 (trL.map Prod.snd) := by rwa [hmapL]
      exact hncL x hx'
  · intro x hx
    rw [hmap0, hobs0, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [hs1, regs_set_ne _ _ _ (by decide)]
      · rw [hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
      · rw [hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
      · rw [hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
      · rw [hs5_reg .rsp (by decide), hs4, regs_set_ne _ _ _ (by decide), hs3, regs_set_ne _ _ _ (by decide), hs2_reg .rsp (by decide), hs1, regs_set_ne _ _ _ (by decide)]
    · have hx' : x ∈ observe s6 (trL.map Prod.snd) := by rwa [hmapL]
      exact hrspL x hx'


private theorem apart_of_not_both_within {a n b k : Nat}
    (ha : Fits a n) (hb : Fits b k) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → ¬Within b k p) : Apart a n b k := by
  by_cases hap : a + n ≤ b ∨ b + k ≤ a
  · exact hap
  · exfalso
    have hlt1 : b < a + n := by omega
    have hlt2 : a < b + k := by omega
    have hlt_a : a < 2 ^ 64 := by unfold Fits at ha; omega
    have hlt_b : b < 2 ^ 64 := by unfold Fits at hb; omega
    by_cases hle : a ≤ b
    · apply h (addr b)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_b]; omega
    · apply h (addr a)
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega
      · unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; omega

private theorem apart_zero_of_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) :
    Apart a 8 b 0 := by
  unfold Apart; omega

private theorem list_split_last {α : Type} : ∀ (l : List α) (hne : l ≠ []),
    l = l.dropLast ++ [l.getLast hne]
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: y :: rest, _ => by
    simpa [List.dropLast, List.getLast] using list_split_last (y :: rest) (by simp)

private theorem step_ret_live_or_rip (s : Cpu) (hlive : s.ms = none) :
    (X86.step i60 s).ms = none ∨ (X86.step i60 s).rip = s.rip := by
  by_cases hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  · left; exact (step_ret_q s hlive hc).1
  · right
    have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
    have hrc : s.readMem .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := rfl
    have hli : Op.ret.lockIllegal = false := by decide
    dsimp only [i60, X86.step]
    simp only [hstop, Bool.false_eq_true, ↓reduceIte, hrc, hli]
    rw [ite_eq_right (fun hcan => absurd hcan hc)]
    simp [Cpu.halt, hlive]

private theorem run_last_step {fetch : Cpu → Option Instr} {s f : Cpu} {tr : List (Val × Instr)}
    {p : Val × Instr} (hrun : Run fetch s (tr ++ [p]) f) :
    ∃ s', s'.ms = none ∧ fetch s' = some p.2 ∧ s'.rip = p.1 ∧ f = X86.step p.2 s' := by
  induction tr generalizing s with
  | nil =>
    cases hrun with
    | step hlive hf hrest =>
      cases hrest with
      | nil => exact ⟨s, hlive, hf, rfl, rfl⟩
  | cons _ _ ih =>
    cases hrun with
    | step _ _ hrest => exact ih hrest

private theorem fetchAt_some_lt (bytes : ByteArray) (instrAt : Nat → Option Instr) (base : Val) (s : Cpu) (i : Instr)
    (hi : 0 < i.len) (hf : fetchAt bytes instrAt base s = some i) :
    (s.rip - base).toNat < bytes.size := by
  dsimp only [fetchAt] at hf
  cases h1 : instrAt (s.rip - base).toNat with
  | none =>
    simp only [h1] at hf
    cases hf
  | some i' =>
    simp only [h1] at hf
    split at hf
    · rename_i hcond; cases hf; omega
    · cases hf

private theorem list_getLast_append_ne {α : Type} (l₁ l₂ : List α) (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast (by simp [h₂]) = l₂.getLast h₂ := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons _ _ => rfl
    | cons _ _ => simpa using ih

/-! ### Main Caller Execution & Composition (`eval_fn`) -/

private structure PreCallResult (e : Lantern.Proofs.X86_64.Contract.Env) (m : Lantern.Reference.Memory) (a : Args) where
  calleeBase : Val
  s1 : Cpu
  s2 : Cpu
  s3 : Cpu
  s4 : Cpu
  s5 : Cpu
  fc : Cpu
  trC : List (Val × Instr)
  hs1_raw : s1 = X86.step i0 e.cpu
  hs2_raw : s2 = X86.step i4 s1
  hs3_raw : s3 = X86.step i8 s2
  hs4_raw : s4 = X86.step i13 s3
  hs5_raw : s5 = X86.step (i18 (calleeBase - (e.base + 23#64))) s4
  hs1_live : s1.ms = none
  hs2_live : s2.ms = none
  hs3_live : s3.ms = none
  hs4_live : s4.ms = none
  hfc_live : fc.ms = none
  hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64
  hs1_reg : ∀ g, g ≠ .rsp → s1.regs.get g = e.cpu.regs.get g
  hs2_regs : s2.regs = s1.regs
  hs2_slot0 : s1.regs.get .rsp + 0#64 = e.cpu.regs.get .rsp - 40#64
  hs3_regs : s3.regs = s2.regs
  hs3_slot8 : s2.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 32#64
  hs4_rip : s4.rip = e.base + 18#64
  hs4_reg : ∀ g, g ≠ .rdx → s4.regs.get g = s3.regs.get g
  hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp - 48#64
  hs5_reg : ∀ g, g ≠ .rsp → s5.regs.get g = s4.regs.get g
  hs5_ret_slot : s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64
  hf0 : e.fetch e.cpu = some i0
  hf4 : e.fetch s1 = some i4
  hf8 : e.fetch s2 = some i8
  hf13 : e.fetch s3 = some i13
  hf18 : e.fetch s4 = some (i18 (calleeBase - (e.base + 23#64)))
  hAgreeCaller : ∀ s i, fetchAt (linkedBytes (calleeBase - (e.base + 23#64))) (instrAt (calleeBase - (e.base + 23#64))) e.base s = some i → e.fetch s = some i
  hAgreeCallee : ∀ s i, fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase s = some i → e.fetch s = some i
  hrunC : Run (fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase) s5 trC fc
  hclC : closes 0 trC = true
  htext : e.textSize = bytes0.size
  hfc_cs : ∀ g ∈ sysvCalleeSaved, fc.regs.get g = s5.regs.get g
  hC_map : trC.map Prod.snd = cFullInstrs m (toChurnArgs a (e.cpu.regs.get .rsp - 24#64).toNat)
  hC_acc : accessList (observe s5 (trC.map Prod.snd)) = cFullAccesses m (toChurnArgs a (e.cpu.regs.get .rsp - 24#64).toNat) (e.cpu.regs.get .rsp - 48#64)
  hC_nc : ∀ x ∈ observe s5 (trC.map Prod.snd), isCall x.2 = false
  hC_rsp : ∀ x ∈ observe s5 (trC.map Prod.snd), x.1.regs.get .rsp = s5.regs.get .rsp
  hfc_rip : fc.rip = e.base + 23#64
  hfc_rsp : fc.regs.get .rsp = e.cpu.regs.get .rsp - 40#64
  hfc_df : fc.flags.df = false
  hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read p = m p
  hfc_ret_agree : ∀ j < 8, fc.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) = e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)
  hfc_loadP : bytesLoaded (linkedBytes (calleeBase - (e.base + 23#64))) e.base fc.mem
  hfc_slot0 : fc.mem.readSize .q (fc.regs.get .rsp) = addr a.config
  hfc_slot8 : fc.mem.readSize .q (fc.regs.get .rsp + 8#64) = addr a.out
  hfc_slot16 : fc.mem.readSize .q (fc.regs.get .rsp + 16#64) = BitVec.ofNat 64 (expectedChurnLimit m a)
  hcalleeName : e.calleeName calleeBase = "lantern_get_validator_churn_limit"
  htmpOut_addr : addr (e.cpu.regs.get .rsp - 24#64).toNat = e.cpu.regs.get .rsp - 24#64

private theorem eval_pre_call (e : Lantern.Proofs.X86_64.Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hcp : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    Nonempty (PreCallResult e m a) := by
  have hent_orig := hent
  rcases hent with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, hq_pos, _, hfit_out, _, _, _⟩
  rcases hcp with ⟨htext, hentOff, _, calleeBase, hdisp, hcalleeName, hcanonCallee, hCAuth, hCDisj, hfetch, hload⟩
  let disp : Val := calleeBase - (e.base + 23#64)
  have hload0 : bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rwa [hload] at hl
  have hloadC0 : bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := hload0.2
  have hloadP0 : bytesLoaded (linkedBytes disp) e.base e.cpu.mem := hload0.1
  have hpc0 : e.cpu.rip = e.base := by
    have := hadm.pc; rw [hentOff] at this; simpa using this
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hsf := hadm.stackFits
  rw [hbound] at hsf
  change 56 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 at hsf
  have hrsp0_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hsf.2
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    have h0 := hadm.argValues 0 (by dsimp [argsList, GetValidatorActivationChurnLimit.argsList]; decide); dsimp [argsList, sysvArgRegs] at h0; exact h0
  have hrsi0 : e.cpu.regs.get .rsi = addr a.config := by
    have h1 := hadm.argValues 1 (by dsimp [argsList, GetValidatorActivationChurnLimit.argsList]; decide); dsimp [argsList, sysvArgRegs] at h1; exact h1
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    have h2 := hadm.argValues 2 (by dsimp [argsList, GetValidatorActivationChurnLimit.argsList]; decide); dsimp [argsList, sysvArgRegs] at h2; exact h2
  have hAgreeCaller : ∀ s i, fetchAt (linkedBytes disp) (instrAt disp) e.base s = some i → e.fetch s = some i :=
    fun s i hf => by rw [hfetch]; exact fetchAt_caller_agree disp e.base calleeBase a.preset s i hf
  have hAgreeCallee : ∀ s i, fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase s = some i → e.fetch s = some i :=
    fun s i hf => by
      rw [hfetch]
      exact fetchAt_callee_agree disp e.base calleeBase a.preset
        (fun q hq => hCDisj q (by show (q - e.base).toNat < e.textSize; rw [htext]; exact hq)) s i hf
  have hszP : (linkedBytes disp).size = 61 := linkedBytes_size disp
  have hszC : (cBytes a.preset).size = 91 := cBytes_size a.preset
  -- Step 0: sub $40, %rsp at +0
  have hf0 : e.fetch e.cpu = some i0 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base e.cpu 0 i0 hloadP0 (by simpa using hpc0) rfl (by rw [hszP]; decide))
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_st := step_sub_rsp e.cpu hadm.live
  have hs1_eq' : X86.step i0 e.cpu = s1 := hs1_raw.symm
  rw [hs1_eq'] at hs1_st
  obtain ⟨hs1_live, hs1_mem_raw, hs1_rip_raw, hs1_df_raw, hs1_rsp_raw, hs1_reg⟩ := hs1_st
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1_rip_raw, hpc0]
  have hs1_mem : s1.mem = e.cpu.mem := hs1_mem_raw
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := hs1_rsp_raw
  have hs1_df : s1.flags.df = false := hs1_df_raw.trans hadm.direction
  -- Step 1: mov %rsi, (%rsp) at +4
  have hf4 : e.fetch s1 = some i4 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s1 4 i4 (hs1_mem ▸ hloadP0) hs1_rip rfl (by rw [hszP]; decide))
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  have hs2_st := step_mov_store_rsp_disp s1 0 .rsi 4 hs1_live
  have hs2_eq' : X86.step i4 s1 = s2 := hs2_raw.symm
  dsimp only [i4] at hs2_eq'; dsimp only at hs2_st; rw [hs2_eq'] at hs2_st
  obtain ⟨hs2_live, hs2_mem_raw, hs2_rip_raw, hs2_df_raw, hs2_regs⟩ := hs2_st
  have hs2_rip : s2.rip = e.base + 8#64 := by rw [hs2_rip_raw, hs1_rip, BitVec.add_assoc]; congr 1
  have hs2_slot0 : s1.regs.get .rsp + (0 : Val) = e.cpu.regs.get .rsp - 40#64 := by rw [show (0 : Val) = 0#64 from rfl, BitVec.add_zero, hs1_rsp]
  have hs2_fit0 : Fits (e.cpu.regs.get .rsp - 40#64).toNat 8 := by
    unfold Fits; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  have hslot0_stack : ∀ p, Within (e.cpu.regs.get .rsp - 40#64).toNat 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack (e.cpu.regs.get .rsp) hrsp0_ge 8 (by omega)
    rw [val_sub_toNat_lt (by omega) (by omega), show (e.cpu.regs.get .rsp).toNat - 40 = (e.cpu.regs.get .rsp).toNat - 48 + 8 from by omega] at hp
    exact hp
  have hs2_loadP : bytesLoaded (linkedBytes disp) e.base s2.mem := by
    refine bytesLoaded_of_agree hloadP0 (fun k => ?_)
    rw [hs2_mem_raw, hs1_mem, hs2_slot0]
    apply writeN_q_unchanged e.cpu.mem _ _ hs2_fit0
    intro hw
    have hstk := hslot0_stack _ hw
    have hnc := (hadm.stackApart _ hstk).1
    unfold code at hnc
    have hk_lt : k.val < 61 := by rw [← hszP]; exact k.isLt
    have hk : k.val < e.textSize := by rw [htext, bytes0_size]; exact hk_lt
    have hsub : (e.base + BitVec.ofNat 64 k.val - e.base).toNat = k.val := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
    exact hnc (by show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize; rw [hsub]; exact hk)
  -- Step 2: mov %rdx, 8(%rsp) at +8
  have hf8 : e.fetch s2 = some i8 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s2 8 i8 hs2_loadP hs2_rip rfl (by rw [hszP]; decide))
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hs3_st := step_mov_store_rsp_disp s2 8#64 .rdx 5 hs2_live
  have hs3_eq' : X86.step i8 s2 = s3 := hs3_raw.symm
  dsimp only [i8] at hs3_eq'; dsimp only at hs3_st; rw [hs3_eq'] at hs3_st
  obtain ⟨hs3_live, hs3_mem_raw, hs3_rip_raw, hs3_df_raw, hs3_regs⟩ := hs3_st
  have hs3_rip : s3.rip = e.base + 13#64 := by rw [hs3_rip_raw, hs2_rip, BitVec.add_assoc]; congr 1
  have hs3_slot8 : s2.regs.get .rsp + 8#64 = e.cpu.regs.get .rsp - 32#64 := by
    rw [hs2_regs, hs1_rsp]; bv_omega
  have hs3_fit8 : Fits (e.cpu.regs.get .rsp - 32#64).toNat 8 := by
    unfold Fits; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  have hslot8_stack : ∀ p, Within (e.cpu.regs.get .rsp - 32#64).toNat 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack (e.cpu.regs.get .rsp) hrsp0_ge 16 (by omega)
    rw [val_sub_toNat_lt (by omega) (by omega), show (e.cpu.regs.get .rsp).toNat - 32 = (e.cpu.regs.get .rsp).toNat - 48 + 16 from by omega] at hp
    exact hp
  have hs3_loadP : bytesLoaded (linkedBytes disp) e.base s3.mem := by
    refine bytesLoaded_of_agree hs2_loadP (fun k => ?_)
    rw [hs3_mem_raw, hs3_slot8]
    apply writeN_q_unchanged s2.mem _ _ hs3_fit8
    intro hw
    have hstk := hslot8_stack _ hw
    have hnc := (hadm.stackApart _ hstk).1
    unfold code at hnc
    have hk_lt : k.val < 61 := by rw [← hszP]; exact k.isLt
    have hk : k.val < e.textSize := by rw [htext, bytes0_size]; exact hk_lt
    have hsub : (e.base + BitVec.ofNat 64 k.val - e.base).toNat = k.val := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
    exact hnc (by show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize; rw [hsub]; exact hk)
  -- Step 3: lea 16(%rsp), %rdx at +13
  have hf13 : e.fetch s3 = some i13 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s3 13 i13 hs3_loadP hs3_rip rfl (by rw [hszP]; decide))
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i13 s3 := ⟨_, rfl⟩
  have hs4_st := step_lea_rdx_rsp16 s3 hs3_live
  have hs4_eq' : X86.step i13 s3 = s4 := hs4_raw.symm
  rw [hs4_eq'] at hs4_st
  obtain ⟨hs4_live, hs4_mem_raw, hs4_rip_raw, hs4_df_raw, hs4_rdx_raw, hs4_reg⟩ := hs4_st
  have hs4_rip : s4.rip = e.base + 18#64 := by rw [hs4_rip_raw, hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_mem : s4.mem = s3.mem := hs4_mem_raw
  have hs4_loadP : bytesLoaded (linkedBytes disp) e.base s4.mem := hs4_mem ▸ hs3_loadP
  -- Step 4: call rel32 at +18
  have hcanon4 : canonical (s4.rip + 5#64 + disp) = true := by
    have htar : s4.rip + 5#64 + disp = calleeBase := by
      rw [hs4_rip]; dsimp only [disp]; bv_omega
    rw [htar]; exact hcanonCallee
  have hf18 : e.fetch s4 = some (i18 disp) :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s4 18 (i18 disp) hs4_loadP hs4_rip rfl (by dsimp only [i18]; rw [hszP]; omega))
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step (i18 disp) s4 := ⟨_, rfl⟩
  have hs5_st := step_call_rel s4 disp hs4_live hcanon4
  have hs5_eq' : X86.step (i18 disp) s4 = s5 := hs5_raw.symm
  rw [hs5_eq'] at hs5_st
  obtain ⟨hs5_live, hs5_mem_raw, hs5_rip_raw, hs5_df_raw, hs5_rsp_raw, hs5_reg⟩ := hs5_st
  have hs5_rip : s5.rip = calleeBase := by
    rw [hs5_rip_raw, hs4_rip]; dsimp only [disp]; bv_omega
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 := by
    rw [hs5_rsp_raw, hs4_reg .rsp (by decide), hs3_regs, hs2_regs, hs1_rsp]; bv_omega
  have hs5_ret_slot : s4.regs.get .rsp - 8#64 = e.cpu.regs.get .rsp - 48#64 := by
    rw [hs4_reg .rsp (by decide), hs3_regs, hs2_regs, hs1_rsp]; bv_omega
  have hs5_fit_ret : Fits (e.cpu.regs.get .rsp - 48#64).toNat 8 := by
    unfold Fits; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  have hslot_ret_stack : ∀ p, Within (e.cpu.regs.get .rsp - 48#64).toNat 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack (e.cpu.regs.get .rsp) hrsp0_ge 0 (by omega)
    rwa [val_sub_toNat_lt (by omega) (by omega)] at hp
  have hs5_df : s5.flags.df = false := by
    rw [hs5_df_raw, hs4_df_raw, hs3_df_raw, hs2_df_raw, hs1_df]
  let tmpOut : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  have htmpOut_addr : addr tmpOut = e.cpu.regs.get .rsp - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, tmpOut, BitVec.toNat_ofNat]
  have htmpOut_fit : Fits tmpOut 8 := by
    unfold Fits tmpOut; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  have htmpOut_stack : ∀ p, Within tmpOut 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack (e.cpu.regs.get .rsp) hrsp0_ge 24 (by omega)
    unfold tmpOut at hp
    rw [val_sub_toNat_lt (by omega) (by omega), show (e.cpu.regs.get .rsp).toNat - 24 = (e.cpu.regs.get .rsp).toNat - 48 + 24 from by omega] at hp
    exact hp
  have hs5_rdi : s5.regs.get .rdi = addr a.state := by
    rw [hs5_reg .rdi (by decide), hs4_reg .rdi (by decide), hs3_regs, hs2_regs, hs1_reg .rdi (by decide)]
    exact hrdi0
  have hs5_rsi : s5.regs.get .rsi = addr a.config := by
    rw [hs5_reg .rsi (by decide), hs4_reg .rsi (by decide), hs3_regs, hs2_regs, hs1_reg .rsi (by decide)]
    exact hrsi0
  have hs5_rdx : s5.regs.get .rdx = addr tmpOut := by
    rw [htmpOut_addr, hs5_reg .rdx (by decide), hs4_rdx_raw, hs3_regs, hs2_regs, hs1_rsp]; bv_omega
  -- Agreement of s5.mem with m outside stack e
  have hs5_mem_nonstack : ∀ p, ¬stack e p → s5.mem.read p = e.cpu.mem.read p := by
    intro p hnst
    have hn_ret : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 p := fun h => hnst (hslot_ret_stack p h)
    have hn_8 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 p := fun h => hnst (hslot8_stack p h)
    have hn_0 : ¬Within (e.cpu.regs.get .rsp - 40#64).toNat 8 p := fun h => hnst (hslot0_stack p h)
    rw [hs5_mem_raw, hs5_ret_slot, writeN_q_unchanged s4.mem _ _ hs5_fit_ret p hn_ret,
      hs4_mem, hs3_mem_raw, hs3_slot8, writeN_q_unchanged s2.mem _ _ hs3_fit8 p hn_8,
      hs2_mem_raw, hs1_mem, hs2_slot0, writeN_q_unchanged e.cpu.mem _ _ hs2_fit0 p hn_0]
  have hs5_mem_read : ∀ p, GetValidatorChurnLimit.readable m (toChurnArgs a tmpOut) p → s5.mem.read p = m p := by
    intro p hp
    have hr : spec.readable m a p := hp
    have hnst : ¬stack e p := fun hst => (hadm.stackApart p hst).2.1 hr
    rw [hs5_mem_nonstack p hnst, hmem0]
  have hloadC5 : bytesLoaded (cBytes a.preset) calleeBase s5.mem := by
    refine bytesLoaded_of_agree hloadC0 (fun k => ?_)
    apply hs5_mem_nonstack
    intro hst
    have hk_lt : k.val < 91 := by rw [← hszC]; exact k.isLt
    have hk' : (calleeBase + BitVec.ofNat 64 k.val - calleeBase).toNat < (cBytes a.preset).size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
      exact k.isLt
    exact (hCAuth _ hk').2.2 (hadm.stackPerm _ hst).2
  -- Build callee Env & Admissible
  let cArgs : GetValidatorChurnLimit.Args := toChurnArgs a tmpOut
  let vC : Lantern.Models.X86_64.lantern_get_validator_churn_limit.Variant :=
    ⟨none, a.preset, some .deneb, match a.preset with | .mainnet => 0 | .minimal => 1⟩
  have hvC_mem : vC ∈ Lantern.Models.X86_64.lantern_get_validator_churn_limit.variants := by
    dsimp only [vC]; cases a.preset <;> decide
  have hvC_pre : vC.preset = a.preset := rfl
  have hvC_bytes : Lantern.X86_64.lantern_get_validator_churn_limit.variantBytes vC = cBytes a.preset := by
    dsimp only [vC]; cases a.preset <;> rfl
  let eC : Lantern.Proofs.X86_64.Contract.Env :=
    { base := calleeBase
      textSize := (cBytes a.preset).size
      fetch := fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase
      loaded := bytesLoaded (cBytes a.preset) calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s5
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hcEnt : GetValidatorChurnLimit.entry s5.mem.read cArgs := by
    have hu_eq : ∀ a0, Fits a0 8 → (∀ j < 8, ¬stack e (addr (a0 + j))) → u64At s5.mem.read a0 = u64At m a0 := by
      intro a0 hf0 hns
      apply u64At_eq_of_agree
      intro j hj
      rw [hs5_mem_nonstack _ (hns j hj), hmem0]
    have hpart_off : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read cArgs =
        GetValidatorChurnLimit.validatorsPartOffset m cArgs := by
      apply hu_eq
      · have : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢; omega
      · intro j hj hst
        apply (hadm.stackApart _ hst).2.1
        left
        show Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) (addr (a.state + GetValidatorChurnLimit.validatorsOffset a.preset + j))
        have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    have hpart_cnt : GetValidatorChurnLimit.validatorsCount s5.mem.read cArgs =
        GetValidatorChurnLimit.validatorsCount m cArgs := by
      apply hu_eq
      · have : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢; omega
      · intro j hj hst
        apply (hadm.stackApart _ hst).2.1
        left
        show Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) (addr (a.state + GetValidatorChurnLimit.validatorsCountOffset a.preset + j))
        have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
          cases a.preset <;> decide
        unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    have hquot_eq : GetValidatorChurnLimit.churnLimitQuotient s5.mem.read cArgs =
        GetValidatorChurnLimit.churnLimitQuotient m cArgs := by
      apply hu_eq
      · have : GetValidatorChurnLimit.churnLimitQuotientOffset + 8 ≤ GetValidatorChurnLimit.configSize := by decide
        dsimp only [Fits, cArgs, toChurnArgs] at hfit_cfg ⊢; omega
      · intro j hj hst
        apply (hadm.stackApart _ hst).2.1
        right; right
        show Within a.config GetValidatorChurnLimit.configSize (addr (a.config + GetValidatorChurnLimit.churnLimitQuotientOffset + j))
        have h1 : GetValidatorChurnLimit.churnLimitQuotientOffset + 8 ≤ GetValidatorChurnLimit.configSize := by decide
        unfold Within; dsimp only [Fits, toChurnArgs] at hfit_cfg
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    refine ⟨hent_orig.1, hfit_st, ?_, ?_, ?_, hent_orig.2.2.2.2.2.1, hfit_cfg, ?_,
      ?_, htmpOut_fit, ?_, ?_, ?_⟩
    · rw [hpart_off]; exact hent_orig.2.2.1
    · rw [hpart_off]; exact hent_orig.2.2.2.1
    · rw [hpart_off, hpart_cnt]; exact hfit_part
    · rw [hquot_eq]; exact hq_pos
    · dsimp only [cArgs, toChurnArgs, tmpOut]; rw [val_sub_toNat_lt (by omega) (by omega)]
      have hal_raw := hadm.aligned
      have hal : (e.cpu.regs.get .rsp).toNat % 8 = 0 := by omega
      omega
    · have hst_pos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      apply apart_of_not_both_within htmpOut_fit hfit_st (by omega) hst_pos
      intro p hp1 hp2; exact (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inl hp2)
    · rw [hpart_off, hpart_cnt]
      have hcnt_eq : GetValidatorChurnLimit.validatorsCount m cArgs = GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
      rw [hcnt_eq]
      by_cases hcz : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) = 0
      · rw [hcz, Nat.mul_zero]
        have htmp_al : tmpOut % 8 = 0 := by
          dsimp only [tmpOut]; rw [val_sub_toNat_lt (by omega) (by omega)]
          have hal := hadm.aligned; omega
        have hsa_al : a.state % 8 = 0 := hent_orig.1
        have hvpo_al : GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) % 8 = 0 := hent_orig.2.2.1
        change Apart tmpOut 8 (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a)) 0
        exact apart_zero_of_mod8 htmp_al (by omega)
      · have hhk : 0 < GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
          unfold GetValidatorChurnLimit.validatorMemBytes; omega
        apply apart_of_not_both_within htmpOut_fit hfit_part (by omega) hhk
          (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inl hp2)))
    · apply apart_of_not_both_within htmpOut_fit hfit_cfg (by omega) (by decide)
      intro p hp1 hp2; exact (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inr hp2))
  have hc_ret_slot : s5.mem.readSize .q (s5.regs.get .rsp) = e.base + 23#64 := by
    rw [hs5_rsp, hs5_mem_raw, hs5_ret_slot]
    have hret_val : s4.rip + 5#64 = e.base + 23#64 := by rw [hs4_rip, BitVec.add_assoc]; congr 1
    rw [hret_val, readSize_q_writeN_self _ _ _ (by rw [val_sub_toNat_lt hrsp0_ge (by omega)]; unfold Fits at hs5_fit_ret ⊢; omega)]
  have hcanonC5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hc_ret_slot]
    exact bytesLoaded_canonical_at hloadP0 23 (by rw [hszP]; omega)
  have hcStack_sub : ∀ p, stack eC p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    dsimp only [stack, stackLow, eC] at hp
    rw [hs5_rsp] at hp
    exact stack_sub_caller (e.cpu.regs.get .rsp) p hp
  have hcAdm : Lantern.X86_64.lantern_get_validator_churn_limit.machine.admissible eC s5.mem.read cArgs := by
    refine ⟨⟨⟨vC, hvC_mem, ?_⟩, ?_, rfl⟩, ⟨vC, hvC_mem, hvC_pre, ?_⟩⟩
    · refine ⟨by rw [hvC_bytes], by rw [hvC_bytes, hvC_pre], by rw [hvC_bytes], rfl, rfl⟩
    · refine
        { valid := trivial
          loaded := hloadC5
          live := hs5_live
          pc := by simp [eC, hs5_rip]
          memory := fun _ => rfl
          argCount := by dsimp [GetValidatorChurnLimit.argsList]; decide
          argFit := fun x hx => by
            simp only [GetValidatorChurnLimit.argsList, cArgs, toChurnArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · dsimp only [Fits, toChurnArgs] at hfit_st
              have hpos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
              omega
            · dsimp only [Fits, toChurnArgs, GetValidatorChurnLimit.configSize] at hfit_cfg; omega
            · unfold Fits at htmpOut_fit; omega
          argValues := fun i hi => by
            have hi3 : i < 3 := by simp [GetValidatorChurnLimit.argsList] at hi; exact hi
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
            · simpa [eC, cArgs, toChurnArgs, GetValidatorChurnLimit.argsList, sysvArgRegs] using hs5_rdi
            · simpa [eC, cArgs, toChurnArgs, GetValidatorChurnLimit.argsList, sysvArgRegs] using hs5_rsi
            · simpa [eC, cArgs, toChurnArgs, GetValidatorChurnLimit.argsList, sysvArgRegs] using hs5_rdx
          direction := hs5_df
          aligned := by dsimp only [eC]; rw [hs5_rsp]; exact val_sub_48_aligned _ hrsp0_ge hadm.aligned
          stackFits := by dsimp only [eC]; rw [hs5_rsp]; exact val_sub_48_stackFits _ hrsp0_ge hrsp0_le
          returnCanonical := hcanonC5
          stackApart := fun p hp => by
            have hp' := hcStack_sub p hp
            refine ⟨fun hc => (hCAuth p hc).2.2 (hadm.stackPerm p hp').2, ?_, ?_⟩
            · intro hr
              apply (hadm.stackApart p hp').2.1
              change Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) p ∨
                Within (a.state + GetValidatorChurnLimit.validatorsPartOffset s5.mem.read cArgs)
                  (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount s5.mem.read cArgs) p ∨
                Within a.config GetValidatorChurnLimit.configSize p at hr
              have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read cArgs =
                  GetValidatorChurnLimit.validatorsPartOffset m cArgs := by
                apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
                intro hst; apply (hadm.stackApart _ hst).2.1; left
                have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
                  cases a.preset <;> decide
                unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
                rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
              have hvc_eq : GetValidatorChurnLimit.validatorsCount s5.mem.read cArgs =
                  GetValidatorChurnLimit.validatorsCount m cArgs := by
                apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
                intro hst; apply (hadm.stackApart _ hst).2.1; left
                have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
                  cases a.preset <;> decide
                unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
                rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
              rwa [hpo_eq, hvc_eq] at hr
            · intro hw
              change Within tmpOut 8 p at hw
              have hsub : (p - (e.cpu.regs.get .rsp - 48#64)).toNat < 8 := by
                dsimp only [stack, stackLow, eC] at hp
                rw [hs5_rsp] at hp
                have h1 : e.cpu.regs.get .rsp - 48#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 48#64 := bv_sub48_add8_sub8 _
                rwa [h1] at hp
              have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat - 40 := by
                have h48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 :=
                  val_sub_toNat_lt hrsp0_ge (by omega)
                have hsum : (e.cpu.regs.get .rsp - 48#64).toNat + (p - (e.cpu.regs.get .rsp - 48#64)).toNat < 2 ^ 64 := by
                  rw [h48]; omega
                have heq : p = (e.cpu.regs.get .rsp - 48#64) + (p - (e.cpu.regs.get .rsp - 48#64)) := by
                  rw [BitVec.add_comm, BitVec.sub_add_cancel]
                have hto := congrArg BitVec.toNat heq
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum, h48] at hto
                omega
              unfold Within tmpOut at hw
              rw [val_sub_toNat_lt (by omega) (by omega)] at hw
              omega
          dataApart := fun p hp hc => (hCAuth p hc).2.2 (hadm.stackPerm p (htmpOut_stack p hp)).2
          codePerm := fun p hc => ⟨(hCAuth p hc).1, (hCAuth p hc).2.1⟩
          stackPerm := fun p hp => hadm.stackPerm p (hcStack_sub p hp)
          readPerm := fun p hp => by
            apply hadm.readPerm p
            change Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) p ∨
              Within (a.state + GetValidatorChurnLimit.validatorsPartOffset s5.mem.read cArgs)
                (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount s5.mem.read cArgs) p ∨
              Within a.config GetValidatorChurnLimit.configSize p at hp
            have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read cArgs =
                GetValidatorChurnLimit.validatorsPartOffset m cArgs := by
              apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
              intro hst; apply (hadm.stackApart _ hst).2.1; left
              have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
                cases a.preset <;> decide
              unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
            have hvc_eq : GetValidatorChurnLimit.validatorsCount s5.mem.read cArgs =
                GetValidatorChurnLimit.validatorsCount m cArgs := by
              apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
              intro hst; apply (hadm.stackApart _ hst).2.1; left
              have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
                cases a.preset <;> decide
              unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
            rwa [hpo_eq, hvc_eq] at hp
          writePerm := fun p hp => hadm.stackPerm p (htmpOut_stack p hp) }
    · refine ⟨by rw [hvC_bytes], by rw [hvC_bytes, hvC_pre], by rw [hvC_bytes], rfl, rfl⟩
  -- Invoke callee's equal theorem
  obtain ⟨⟨(fc : Cpu), runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
    Lantern.X86_64.lantern_get_validator_churn_limit.equal eC s5.mem.read cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  -- Invoke callee_trace_info for exact accessList, length, calls, stack
  have hdisjOutC : ∀ k < 91, ¬Within tmpOut 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hk' : (calleeBase + BitVec.ofNat 64 k - calleeBase).toNat < (cBytes a.preset).size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), hszC]
      exact hk
    exact (hCAuth _ hk').2.2 (hadm.stackPerm _ (htmpOut_stack _ hw)).2
  have hdisjStackC : ∀ j < 8, ¬Within tmpOut 8 (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hs5_rsp] at hw
    unfold Within tmpOut at hw
    rw [val_sub_add_off hrsp0_ge hrsp0_le (by omega), val_sub_toNat_lt (by omega) (by omega)] at hw
    omega
  have hcEnt_m : GetValidatorChurnLimit.entry m cArgs := by
    have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read cArgs =
        GetValidatorChurnLimit.validatorsPartOffset m cArgs := by
      apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
      intro hst; apply (hadm.stackApart _ hst).2.1; left
      have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    have hvc_eq : GetValidatorChurnLimit.validatorsCount s5.mem.read cArgs =
        GetValidatorChurnLimit.validatorsCount m cArgs := by
      apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
      intro hst; apply (hadm.stackApart _ hst).2.1; left
      have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      unfold Within; dsimp only [Fits, cArgs, toChurnArgs] at hfit_st ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    refine ⟨hent_orig.1, hfit_st, hent_orig.2.2.1, hent_orig.2.2.2.1, hfit_part,
      hent_orig.2.2.2.2.2.1, hfit_cfg, hq_pos, hcEnt.2.2.2.2.2.2.2.2.1, htmpOut_fit, ?_, ?_, ?_⟩
    · have hst_pos : 0 < GetValidatorChurnLimit.beaconStateMinBytes a.preset := by cases a.preset <;> decide
      apply apart_of_not_both_within htmpOut_fit hfit_st (by omega) hst_pos
      intro p hp1 hp2; exact (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inl hp2)
    · have hcnt_eq : GetValidatorChurnLimit.validatorsCount m cArgs = GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
      rw [hcnt_eq]
      by_cases hcz : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) = 0
      · rw [hcz, Nat.mul_zero]
        have htmp_al : tmpOut % 8 = 0 := by
          dsimp only [tmpOut]; rw [val_sub_toNat_lt (by omega) (by omega)]
          have hal := hadm.aligned; omega
        have hsa_al : a.state % 8 = 0 := hent_orig.1
        have hvpo_al : GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) % 8 = 0 := hent_orig.2.2.1
        change Apart tmpOut 8 (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a)) 0
        exact apart_zero_of_mod8 htmp_al (by omega)
      · have hhk : 0 < GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
          unfold GetValidatorChurnLimit.validatorMemBytes; omega
        apply apart_of_not_both_within htmpOut_fit hfit_part (by omega) hhk
          (fun p hp1 hp2 => (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inl hp2)))
    · apply apart_of_not_both_within htmpOut_fit hfit_cfg (by omega) (by decide)
      intro p hp1 hp2; exact (hadm.stackApart p (htmpOut_stack p hp1)).2.1 (Or.inr (Or.inr hp2))
  obtain ⟨hC_map, hC_acc, hC_nc, hC_rsp⟩ :=
    callee_trace_info hcEnt_m hloadC5 hs5_live hs5_rip hs5_mem_read hs5_rdi hs5_rsi hs5_rdx
      hdisjOutC hdisjStackC hcanonC5 hrunC hclC
  -- Extract post-call state fc properties
  have hfc_df : fc.flags.df = false := hRetC.2.2.2
  have hfc_rip : fc.rip = e.base + 23#64 := by
    have h1 := hRetC.1
    change fc.rip = s5.mem.readSize .q (s5.regs.get .rsp) at h1
    rw [h1, hc_ret_slot]
  have hfc_live : fc.ms = none := by
    have hne : trC ≠ [] := by
      intro he; rw [he] at hC_map
      have hlen := congrArg List.length hC_map
      simp [cFullInstrs] at hlen
    have hsplit : trC = trC.dropLast ++ [trC.getLast hne] := list_split_last trC hne
    have hrunC' : Run eC.fetch eC.cpu (trC.dropLast ++ [trC.getLast hne]) fc := hsplit ▸ hrunC
    obtain ⟨sLast, hsL_live, hsL_fetch, hsL_rip, hfc_eq⟩ := run_last_step hrunC'
    have hlast_instr : (trC.getLast hne).2 = i60 := by
      have hgl : (trC.map Prod.snd).getLast (by simp [hne]) = (trC.getLast hne).2 :=
        List.getLast_map (f := Prod.snd) (by simp [hne])
      rw [← hgl]
      have hl2 : (cFullInstrs m cArgs).getLast (by simp [cFullInstrs]) = ci24 := by
        dsimp only [cFullInstrs]
        exact list_getLast_append_ne _ [ci16, ci17, ci18, ci19, ci20, ci21, ci22, ci23, ci24] (by simp)
      have heq : (trC.map Prod.snd).getLast (by simp [hne]) =
          (cFullInstrs m cArgs).getLast (by simp [cFullInstrs]) := by
        congr 1
      rw [heq]; exact hl2
    have hsL_lt : (sLast.rip - calleeBase).toNat < (cBytes a.preset).size :=
      fetchAt_some_lt (cBytes a.preset) (cInstrAt a.preset) calleeBase sLast i60 (by decide) (hlast_instr ▸ hsL_fetch)
    have hne_rip : fc.rip ≠ sLast.rip := by
      intro heq
      apply hCDisj (e.base + 23#64)
      · unfold code; rw [htext, bytes0_size]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; decide
      · rw [← hfc_rip, heq]; exact hsL_lt
    rw [hfc_eq, hlast_instr]
    rcases step_ret_live_or_rip sLast hsL_live with h1 | h2
    · exact h1
    · exfalso; rw [hfc_eq, hlast_instr] at hne_rip; exact hne_rip h2
  have hfc_rsp : fc.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    have h1 := hRetC.2.1
    change fc.regs.get .rsp = s5.regs.get .rsp + 8#64 at h1
    rw [h1, hs5_rsp]; exact bv_sub48_add8 _
  have hfc_unch : ∀ p, ¬Within tmpOut 8 p → ¬stack eC p → fc.mem.read p = s5.mem.read p :=
    fun p hnw hnst => hGC.unchanged p hnw (fun h => h) hnst
  have hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read p = m p := by
    intro p hnst
    have hnw : ¬Within tmpOut 8 p := fun h => hnst (htmpOut_stack p h)
    have hnc : ¬stack eC p := fun h => hnst (hcStack_sub p h)
    rw [hfc_unch p hnw hnc, hs5_mem_nonstack p hnst, hmem0]
  have hfc_loadP : bytesLoaded (linkedBytes disp) e.base fc.mem := by
    refine bytesLoaded_of_agree hloadP0 (fun k => ?_)
    have hnst : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
      intro hst; apply (hadm.stackApart _ hst).1
      unfold code
      have hk_lt : k.val < 61 := by rw [← hszP]; exact k.isLt
      have hk : k.val < e.textSize := by rw [htext, bytes0_size]; exact hk_lt
      have hsub : (e.base + BitVec.ofNat 64 k.val - e.base).toNat = k.val := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize; rw [hsub]; exact hk
    rw [hfc_mem_nonstack _ hnst, hmem0]
  have hfc_slot0 : fc.mem.readSize .q (fc.regs.get .rsp) = addr a.config := by
    rw [hfc_rsp]
    have h1 : fc.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = s4.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) := by
      apply readSize_eq_of_agree
      intro j hj
      have hj_lt : (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j).toNat =
          (e.cpu.regs.get .rsp).toNat - 40 + j := val_sub_add_off (by omega) hrsp0_le (by omega)
      have hnw : ¬Within tmpOut 8 (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
        unfold Within tmpOut; rw [hj_lt, val_sub_toNat_lt (by omega) (by omega)]; omega
      have hnc : ¬stack eC (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j) := by
        dsimp only [stack, stackLow, eC]; rw [hs5_rsp]
        have h1 : e.cpu.regs.get .rsp - 48#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 48#64 := bv_sub48_add8_sub8 _
        rw [h1, BitVec.toNat_sub, val_sub_toNat_lt hrsp0_ge (by omega), hj_lt]; omega
      rw [hfc_unch _ hnw hnc, hs5_mem_raw, hs5_ret_slot,
        writeN_q_unchanged s4.mem _ _ hs5_fit_ret _ (by
          unfold Within; rw [hj_lt, val_sub_toNat_lt hrsp0_ge (by omega)]; omega)]
    rw [h1, hs4_mem]
    have h2 : s3.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = s2.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) := by
      apply readSize_eq_of_agree; intro j hj
      have hj_lt : (e.cpu.regs.get .rsp - 40#64 + BitVec.ofNat 64 j).toNat =
          (e.cpu.regs.get .rsp).toNat - 40 + j := val_sub_add_off (by omega) hrsp0_le (by omega)
      rw [hs3_mem_raw, hs3_slot8]
      exact writeN_q_unchanged s2.mem _ _ hs3_fit8 _ (by
        unfold Within; rw [hj_lt, val_sub_toNat_lt (by omega) (by omega)]; omega)
    rw [h2, hs2_mem_raw, hs1_mem, hs2_slot0, readSize_q_writeN_self _ _ _ (by rw [val_sub_toNat_lt (by omega) (by omega)]; unfold Fits at hs2_fit0 ⊢; omega), hs1_reg .rsi (by decide)]
    exact hrsi0
  have hfc_slot8 : fc.mem.readSize .q (fc.regs.get .rsp + 8#64) = addr a.out := by
    rw [hfc_rsp, show e.cpu.regs.get .rsp - 40#64 + 8#64 = e.cpu.regs.get .rsp - 32#64 from bv_sub40_add8 _]
    have h1 : fc.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = s3.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) := by
      apply readSize_eq_of_agree; intro j hj
      have hj_lt : (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j).toNat =
          (e.cpu.regs.get .rsp).toNat - 32 + j := val_sub_add_off (by omega) hrsp0_le (by omega)
      have hnw : ¬Within tmpOut 8 (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := by
        unfold Within tmpOut; rw [hj_lt, val_sub_toNat_lt (by omega) (by omega)]; omega
      have hnc : ¬stack eC (e.cpu.regs.get .rsp - 32#64 + BitVec.ofNat 64 j) := by
        dsimp only [stack, stackLow, eC]; rw [hs5_rsp]
        have h1 : e.cpu.regs.get .rsp - 48#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 48#64 := bv_sub48_add8_sub8 _
        rw [h1, BitVec.toNat_sub, val_sub_toNat_lt hrsp0_ge (by omega), hj_lt]; omega
      rw [hfc_unch _ hnw hnc, hs5_mem_raw, hs5_ret_slot,
        writeN_q_unchanged s4.mem _ _ hs5_fit_ret _ (by
          unfold Within; rw [hj_lt, val_sub_toNat_lt hrsp0_ge (by omega)]; omega), hs4_mem]
    rw [h1, hs3_mem_raw, hs3_slot8, readSize_q_writeN_self _ _ _ (by rw [val_sub_toNat_lt (by omega) (by omega)]; unfold Fits at hs3_fit8 ⊢; omega), hs2_regs, hs1_reg .rdx (by decide)]
    exact hrdx0
  have hfc_slot16 : fc.mem.readSize .q (fc.regs.get .rsp + 16#64) =
      BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hfc_rsp, show e.cpu.regs.get .rsp - 40#64 + 16#64 = addr tmpOut from by rw [htmpOut_addr]; exact bv_sub40_add16 _]
    have hresC := hGC.result
    dsimp only [project, GetValidatorChurnLimit.spec] at hresC
    change GetValidatorChurnLimit.result s5.mem.read cArgs (fc.regs.get .rax).toNat fc.mem.read at hresC
    rw [GetValidatorChurnLimit.result_iff hcEnt] at hresC
    have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset s5.mem.read (toChurnArgs a) =
        GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a) := by
      apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
      intro hst; apply (hadm.stackApart _ hst).2.1; left
      have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      unfold Within; dsimp only [Fits, toChurnArgs] at hfit_st ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    have hvc_eq : GetValidatorChurnLimit.validatorsCount s5.mem.read (toChurnArgs a) =
        GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := by
      apply u64At_eq_of_agree; intro j hj; rw [hs5_mem_nonstack, hmem0]
      intro hst; apply (hadm.stackApart _ hst).2.1; left
      have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      unfold Within; dsimp only [Fits, toChurnArgs] at hfit_st ⊢
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    have hs5_agree : ∀ p, readable s5.mem.read a p → s5.mem.read p = m p := by
      intro p hp
      have hp' : spec.readable m a p := by
        dsimp only [spec, readable, GetValidatorChurnLimit.readable] at hp ⊢
        rwa [hpo_eq, hvc_eq] at hp
      exact (hs5_mem_nonstack p (fun hst => (hadm.stackApart p hst).2.1 hp')).trans (hmem0 p)
    have hfit_part_s5 : Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset s5.mem.read (toChurnArgs a))
        (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount s5.mem.read (toChurnArgs a)) := by
      rw [hpo_eq, hvc_eq]; exact hfit_part
    have hexp_eq : GetValidatorChurnLimit.expectedChurnLimit s5.mem.read cArgs = expectedChurnLimit m a := by
      unfold expectedChurnLimit
      exact Congruence.expectedChurnLimit_eq_of_agree (out₁ := tmpOut) (out₂ := a.out) hfit_st hfit_part_s5 hfit_cfg hs5_agree
    have hhold := hresC.2
    rw [hexp_eq] at hhold
    exact readSize_q_eq_ofNat_u64At fc.mem fc.mem.read tmpOut (fun _ => rfl) htmpOut_fit |>.trans
      (congrArg (BitVec.ofNat 64) hhold.2)
  exact ⟨{
    calleeBase := calleeBase
    s1 := s1, s2 := s2, s3 := s3, s4 := s4, s5 := s5, fc := fc, trC := trC
    hs1_raw := hs1_raw, hs2_raw := hs2_raw, hs3_raw := hs3_raw, hs4_raw := hs4_raw, hs5_raw := hs5_raw
    hs1_live := hs1_live, hs2_live := hs2_live, hs3_live := hs3_live, hs4_live := hs4_live, hfc_live := hfc_live
    hs1_rsp := hs1_rsp, hs1_reg := hs1_reg, hs2_regs := hs2_regs, hs2_slot0 := hs2_slot0
    hs3_regs := hs3_regs, hs3_slot8 := hs3_slot8, hs4_rip := hs4_rip, hs4_reg := hs4_reg
    hs5_rsp := hs5_rsp, hs5_reg := hs5_reg, hs5_ret_slot := hs5_ret_slot
    hf0 := hf0, hf4 := hf4, hf8 := hf8, hf13 := hf13, hf18 := hf18
    hAgreeCaller := hAgreeCaller, hAgreeCallee := hAgreeCallee
    hrunC := hrunC, hclC := hclC
    htext := htext
    hfc_cs := fun g hg => hRetC.2.2.1 g hg
    hC_map := hC_map
    hC_acc := by dsimp only [cArgs, tmpOut] at hC_acc; rw [hs5_rsp] at hC_acc; exact hC_acc
    hC_nc := hC_nc, hC_rsp := hC_rsp
    hfc_rip := hfc_rip, hfc_rsp := hfc_rsp, hfc_df := hfc_df
    hfc_mem_nonstack := hfc_mem_nonstack
    hfc_ret_agree := fun j hj => by
      have hj_lt : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
        have h1 := (e.cpu.regs.get .rsp).isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hnw_tmp : ¬Within tmpOut 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within tmpOut; rw [hj_lt, val_sub_toNat_lt (by omega) (by omega)]; omega
      have hnw_stkC : ¬stack eC (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        dsimp only [stack, stackLow, eC]; rw [hs5_rsp]
        have h1 : e.cpu.regs.get .rsp - 48#64 + 8 - 8#64 = e.cpu.regs.get .rsp - 48#64 := bv_sub48_add8_sub8 _
        rw [h1, BitVec.toNat_sub, val_sub_toNat_lt hrsp0_ge (by omega), hj_lt]; omega
      have hnw_ret : ¬Within (e.cpu.regs.get .rsp - 48#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within; rw [hj_lt, val_sub_toNat_lt hrsp0_ge (by omega)]; omega
      have hnw_8 : ¬Within (e.cpu.regs.get .rsp - 32#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within; rw [hj_lt, val_sub_toNat_lt (by omega) (by omega)]; omega
      have hnw_0 : ¬Within (e.cpu.regs.get .rsp - 40#64).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Within; rw [hj_lt, val_sub_toNat_lt (by omega) (by omega)]; omega
      rw [hfc_unch _ hnw_tmp hnw_stkC, hs5_mem_raw, hs5_ret_slot,
        writeN_q_unchanged s4.mem _ _ hs5_fit_ret _ hnw_ret,
        hs4_mem, hs3_mem_raw, hs3_slot8,
        writeN_q_unchanged s2.mem _ _ hs3_fit8 _ hnw_8,
        hs2_mem_raw, hs1_mem, hs2_slot0,
        writeN_q_unchanged e.cpu.mem _ _ hs2_fit0 _ hnw_0]
    hfc_loadP := hfc_loadP
    hfc_slot0 := hfc_slot0, hfc_slot8 := hfc_slot8, hfc_slot16 := hfc_slot16
    hcalleeName := hcalleeName, htmpOut_addr := htmpOut_addr
  }⟩

private theorem eval_fn (e : Lantern.Proofs.X86_64.Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hcp : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((cFullAccesses m (toChurnArgs a (e.cpu.regs.get .rsp - 24#64).toNat) (e.cpu.regs.get .rsp - 48#64) ++
           ([⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩] : List DataAccess)).filter
            (fun x => x.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        ([⟨true, addr a.out, 8⟩].flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = ["lantern_get_validator_churn_limit"] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = 15 + (cFullInstrs m (toChurnArgs a (e.cpu.regs.get .rsp - 24#64).toNat)).length := by
  have hent_orig := hent
  rcases hent with ⟨_, hfit_st, _, _, hfit_part, _, hfit_cfg, _, _, hfit_out, _, _, _⟩
  change Fits a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) at hfit_st
  change Fits (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
    (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) at hfit_part
  change Fits a.config GetValidatorChurnLimit.configSize at hfit_cfg
  change Fits a.out 8 at hfit_out
  obtain ⟨pre⟩ := eval_pre_call e m a hent_orig hcp hadm hbound
  rcases pre with ⟨calleeBase, s1, s2, s3, s4, s5, fc, trC,
    hs1_raw, hs2_raw, hs3_raw, hs4_raw, hs5_raw,
    hs1_live, hs2_live, hs3_live, hs4_live, hfc_live,
    hs1_rsp, hs1_reg, hs2_regs, hs2_slot0, hs3_regs, hs3_slot8, hs4_rip, hs4_reg,
    hs5_rsp, hs5_reg, hs5_ret_slot,
    hf0, hf4, hf8, hf13, hf18,
    hAgreeCaller, hAgreeCallee, hrunC, hclC, htext, hfc_cs,
    hC_map, hC_acc, hC_nc, hC_rsp,
    hfc_rip, hfc_rsp, hfc_df, hfc_mem_nonstack, hfc_ret_agree, hfc_loadP,
    hfc_slot0, hfc_slot8, hfc_slot16, hcalleeName, htmpOut_addr⟩
  let disp : Val := calleeBase - (e.base + 23#64)
  let tmpOut : Nat := (e.cpu.regs.get .rsp - 24#64).toNat
  let cArgs : GetValidatorChurnLimit.Args := toChurnArgs a tmpOut
  have hszP : (linkedBytes disp).size = 61 := linkedBytes_size disp
  have hsf := hadm.stackFits
  rw [hbound] at hsf
  change 56 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 at hsf
  have hrsp0_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hsf.2
  have hs2_fit0 : Fits (e.cpu.regs.get .rsp - 40#64).toNat 8 := by
    unfold Fits; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  have hs3_fit8 : Fits (e.cpu.regs.get .rsp - 32#64).toNat 8 := by
    unfold Fits; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  have hs5_fit_ret : Fits (e.cpu.regs.get .rsp - 48#64).toNat 8 := by
    unfold Fits; rw [val_sub_toNat_lt hrsp0_ge (by omega)]; omega
  have htmpOut_fit : Fits tmpOut 8 := by
    unfold Fits; dsimp only [tmpOut]; rw [val_sub_toNat_lt (by omega) (by omega)]; omega
  -- Post-call steps: i23, i27, i32, i39, i42, i46, i51, i54, i56, i60
  -- +23: mov (%rsp), %rsi
  have hf23 : e.fetch fc = some i23 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base fc 23 i23 hfc_loadP hfc_rip rfl (by rw [hszP]; decide))
  obtain ⟨p1, hp1_raw⟩ : ∃ p1, p1 = X86.step i23 fc := ⟨_, rfl⟩
  have hp1_st := step_mov_load_rsp fc .rsi 0 4 hfc_live
  have hp1_eq' : X86.step i23 fc = p1 := hp1_raw.symm
  dsimp only [i23] at hp1_eq'; dsimp only at hp1_st; rw [hp1_eq'] at hp1_st
  obtain ⟨hp1_live, hp1_mem_raw, hp1_rip_raw, hp1_df_raw, hp1_rsi_raw, hp1_reg⟩ := hp1_st
  have hp1_rip : p1.rip = e.base + 27#64 := by rw [hp1_rip_raw, hfc_rip, BitVec.add_assoc]; congr 1
  have hp1_rsi : p1.regs.get .rsi = addr a.config := by
    rw [hp1_rsi_raw, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]; exact hfc_slot0
  have hp1_rsp : p1.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hp1_reg .rsp (by decide), hfc_rsp]
  -- +27: mov 16(%rsp), %rax
  have hf27 : e.fetch p1 = some i27 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p1 27 i27 (hp1_mem_raw ▸ hfc_loadP) hp1_rip rfl (by rw [hszP]; decide))
  obtain ⟨p2, hp2_raw⟩ : ∃ p2, p2 = X86.step i27 p1 := ⟨_, rfl⟩
  have hp2_st := step_mov_load_rsp p1 .rax 16#64 5 hp1_live
  have hp2_eq' : X86.step i27 p1 = p2 := hp2_raw.symm
  dsimp only [i27] at hp2_eq'; dsimp only at hp2_st; rw [hp2_eq'] at hp2_st
  obtain ⟨hp2_live, hp2_mem_raw, hp2_rip_raw, hp2_df_raw, hp2_rax_raw, hp2_reg⟩ := hp2_st
  have hp2_rip : p2.rip = e.base + 32#64 := by rw [hp2_rip_raw, hp1_rip, BitVec.add_assoc]; congr 1
  have hp2_rax : p2.regs.get .rax = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hp2_rax_raw, hp1_mem_raw, hp1_rsp, ← hfc_rsp, hfc_slot16]
  have hp2_rsi : p2.regs.get .rsi = addr a.config := by rw [hp2_reg .rsi (by decide)]; exact hp1_rsi
  have hp2_rsp : p2.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by rw [hp2_reg .rsp (by decide)]; exact hp1_rsp
  -- +32: mov 168(%rsi), %rcx
  have hf32 : e.fetch p2 = some i32 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p2 32 i32 (hp2_mem_raw ▸ hp1_mem_raw ▸ hfc_loadP) hp2_rip rfl (by rw [hszP]; decide))
  obtain ⟨p3, hp3_raw⟩ : ∃ p3, p3 = X86.step i32 p2 := ⟨_, rfl⟩
  have hp3_st := step_mov_load_rsi p2 (BitVec.ofNat 64 maxPerEpochActivationChurnLimitOffset) .rcx 7 hp2_live
  have hp3_eq' : X86.step i32 p2 = p3 := hp3_raw.symm
  dsimp only [i32] at hp3_eq'; dsimp only at hp3_st; rw [hp3_eq'] at hp3_st
  obtain ⟨hp3_live, hp3_mem_raw, hp3_rip_raw, hp3_df_raw, hp3_rcx_raw, hp3_reg⟩ := hp3_st
  have hp3_rip : p3.rip = e.base + 39#64 := by rw [hp3_rip_raw, hp2_rip, BitVec.add_assoc]; congr 1
  have hp3_rcx : p3.regs.get .rcx = BitVec.ofNat 64 (maxPerEpochActivationChurnLimit m a) := by
    rw [hp3_rcx_raw, hp2_mem_raw, hp1_mem_raw, hp2_rsi]
    have hadd : addr a.config + BitVec.ofNat 64 maxPerEpochActivationChurnLimitOffset =
        addr (a.config + maxPerEpochActivationChurnLimitOffset) := by simp [addr, ← BitVec.ofNat_add]
    rw [hadd]
    have hcap_fits : Fits (a.config + maxPerEpochActivationChurnLimitOffset) 8 := by
      dsimp only [Fits, toChurnArgs] at hfit_cfg ⊢; unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
    apply readSize_q_of_agree fc.mem m _ hcap_fits
    intro j hj
    apply hfc_mem_nonstack
    intro hst; apply (hadm.stackApart _ hst).2.1
    right; right
    show Within a.config GetValidatorChurnLimit.configSize (addr (a.config + maxPerEpochActivationChurnLimitOffset + j))
    unfold Within; dsimp only [Fits, toChurnArgs] at hfit_cfg
    have hlt : a.config + maxPerEpochActivationChurnLimitOffset + j < 2 ^ 64 := by
      unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    unfold maxPerEpochActivationChurnLimitOffset GetValidatorChurnLimit.configSize at *; omega
  have hp3_rax : p3.regs.get .rax = BitVec.ofNat 64 (expectedChurnLimit m a) := by
    rw [hp3_reg .rax (by decide)]; exact hp2_rax
  have hp3_rsp : p3.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hp3_reg .rsp (by decide)]; exact hp2_rsp
  -- +39: cmp %rcx, %rax
  have hf39 : e.fetch p3 = some i39 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p3 39 i39 (hp3_mem_raw ▸ hp2_mem_raw ▸ hp1_mem_raw ▸ hfc_loadP) hp3_rip rfl (by rw [hszP]; decide))
  obtain ⟨p4, hp4_raw⟩ : ∃ p4, p4 = X86.step i39 p3 := ⟨_, rfl⟩
  have hp4_st := step_cmp_q_rax_rcx p3 hp3_live
  have hp4_eq' : X86.step i39 p3 = p4 := hp4_raw.symm
  rw [hp4_eq'] at hp4_st
  obtain ⟨hp4_live, hp4_mem_raw, hp4_rip_raw, hp4_df_raw, hp4_flags, hp4_regs⟩ := hp4_st
  have hp4_rip : p4.rip = e.base + 42#64 := by rw [hp4_rip_raw, hp3_rip, BitVec.add_assoc]; congr 1
  -- +42: cmova %rcx, %rax
  have hf42 : e.fetch p4 = some i42 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p4 42 i42 (hp4_mem_raw ▸ hp3_mem_raw ▸ hp2_mem_raw ▸ hp1_mem_raw ▸ hfc_loadP) hp4_rip rfl (by rw [hszP]; decide))
  obtain ⟨p5, hp5_raw⟩ : ∃ p5, p5 = X86.step i42 p4 := ⟨_, rfl⟩
  have hp5_st := step_cmov_a_q p4 .rax .rcx 4 hp4_live
  have hp5_eq' : X86.step i42 p4 = p5 := hp5_raw.symm
  dsimp only [i42] at hp5_eq'; dsimp only at hp5_st; rw [hp5_eq'] at hp5_st
  obtain ⟨hp5_live, hp5_mem_raw, hp5_rip_raw, hp5_df_raw, hp5_rax_raw, hp5_reg⟩ := hp5_st
  have hp5_rip : p5.rip = e.base + 46#64 := by rw [hp5_rip_raw, hp4_rip, BitVec.add_assoc]; congr 1
  have hp5_rax : p5.regs.get .rax = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
    rw [hp5_rax_raw, hp4_regs, hp4_flags, hp3_rax, hp3_rcx, cc_a_cmp_q]
    have hch_lt : expectedChurnLimit m a < 2 ^ 64 :=
      GetValidatorChurnLimit.expectedChurnLimit_lt m (toChurnArgs a)
    have hcap_lt : maxPerEpochActivationChurnLimit m a < 2 ^ 64 := GetValidatorChurnLimit.u64At_lt m _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hch_lt, Nat.mod_eq_of_lt hcap_lt]
    unfold expectedActivationChurnLimit
    by_cases hlt : maxPerEpochActivationChurnLimit m a < expectedChurnLimit m a
    · simp [hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · simp [hlt, Nat.min_eq_right (Nat.not_lt.mp hlt)]
  have hp5_rsp : p5.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hp5_reg .rsp (by decide), hp4_regs]; exact hp3_rsp
  -- +46: mov 8(%rsp), %rcx
  have hf46 : e.fetch p5 = some i46 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p5 46 i46 (hp5_mem_raw ▸ hp4_mem_raw ▸ hp3_mem_raw ▸ hp2_mem_raw ▸ hp1_mem_raw ▸ hfc_loadP) hp5_rip rfl (by rw [hszP]; decide))
  obtain ⟨p6, hp6_raw⟩ : ∃ p6, p6 = X86.step i46 p5 := ⟨_, rfl⟩
  have hp6_st := step_mov_load_rsp p5 .rcx 8#64 5 hp5_live
  have hp6_eq' : X86.step i46 p5 = p6 := hp6_raw.symm
  dsimp only [i46] at hp6_eq'; dsimp only at hp6_st; rw [hp6_eq'] at hp6_st
  obtain ⟨hp6_live, hp6_mem_raw, hp6_rip_raw, hp6_df_raw, hp6_rcx_raw, hp6_reg⟩ := hp6_st
  have hp6_rip : p6.rip = e.base + 51#64 := by rw [hp6_rip_raw, hp5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hp6_rcx : p6.regs.get .rcx = addr a.out := by
    rw [hp6_rcx_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw, hp5_rsp, ← hfc_rsp, hfc_slot8]
  have hp6_rax : p6.regs.get .rax = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
    rw [hp6_reg .rax (by decide)]; exact hp5_rax
  have hp6_rsp : p6.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hp6_reg .rsp (by decide)]; exact hp5_rsp
  -- +51: mov %rax, (%rcx)
  have hf51 : e.fetch p6 = some i51 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p6 51 i51 (hp6_mem_raw ▸ hp5_mem_raw ▸ hp4_mem_raw ▸ hp3_mem_raw ▸ hp2_mem_raw ▸ hp1_mem_raw ▸ hfc_loadP) hp6_rip rfl (by rw [hszP]; decide))
  obtain ⟨p7, hp7_raw⟩ : ∃ p7, p7 = X86.step i51 p6 := ⟨_, rfl⟩
  have hp7_st := step_mov_store_rcx p6 hp6_live
  have hp7_eq' : X86.step i51 p6 = p7 := hp7_raw.symm
  rw [hp7_eq'] at hp7_st
  obtain ⟨hp7_live, hp7_mem_raw, hp7_rip_raw, hp7_df_raw, hp7_regs⟩ := hp7_st
  have hp7_rip : p7.rip = e.base + 54#64 := by rw [hp7_rip_raw, hp6_rip, BitVec.add_assoc]; congr 1
  have hp7_loadP : bytesLoaded (linkedBytes disp) e.base p7.mem := by
    refine bytesLoaded_of_agree hfc_loadP (fun k => ?_)
    rw [hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw, hp6_rcx]
    have haout_lt : a.out < 2 ^ 64 := by dsimp only [Fits, toChurnArgs] at hfit_out; omega
    apply writeN_q_unchanged fc.mem (addr a.out) (p6.regs.get .rax) (by dsimp only [Fits, toChurnArgs] at hfit_out ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haout_lt]; exact hfit_out)
    intro hw
    have hw' : Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
      rwa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haout_lt] at hw
    have hnc := hadm.dataApart _ hw'
    unfold code at hnc
    have hk_lt : k.val < 61 := by rw [← hszP]; exact k.isLt
    have hk : k.val < e.textSize := by rw [htext, bytes0_size]; exact hk_lt
    have hsub : (e.base + BitVec.ofNat 64 k.val - e.base).toNat = k.val := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
    exact hnc (by show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize; rw [hsub]; exact hk)
  -- +54: xor %eax, %eax
  have hf54 : e.fetch p7 = some i54 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p7 54 i54 hp7_loadP hp7_rip rfl (by rw [hszP]; decide))
  obtain ⟨p8, hp8_raw⟩ : ∃ p8, p8 = X86.step i54 p7 := ⟨_, rfl⟩
  have hp8_st := step_xor_eax p7 hp7_live
  have hp8_eq' : X86.step i54 p7 = p8 := hp8_raw.symm
  rw [hp8_eq'] at hp8_st
  obtain ⟨hp8_live, hp8_mem_raw, hp8_rip_raw, hp8_df_raw, hp8_rax, hp8_reg⟩ := hp8_st
  have hp8_rip : p8.rip = e.base + 56#64 := by rw [hp8_rip_raw, hp7_rip, BitVec.add_assoc]; congr 1
  have hp8_mem : p8.mem = p7.mem := hp8_mem_raw
  have hp8_rsp : p8.regs.get .rsp = e.cpu.regs.get .rsp - 40#64 := by
    rw [hp8_reg .rsp (by decide), hp7_regs]; exact hp6_rsp
  -- +56: add $40, %rsp
  have hf56 : e.fetch p8 = some i56 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p8 56 i56 (hp8_mem ▸ hp7_loadP) hp8_rip rfl (by rw [hszP]; decide))
  obtain ⟨p9, hp9_raw⟩ : ∃ p9, p9 = X86.step i56 p8 := ⟨_, rfl⟩
  have hp9_st := step_add_rsp p8 hp8_live
  have hp9_eq' : X86.step i56 p8 = p9 := hp9_raw.symm
  rw [hp9_eq'] at hp9_st
  obtain ⟨hp9_live, hp9_mem_raw, hp9_rip_raw, hp9_df_raw, hp9_rsp_raw, hp9_reg⟩ := hp9_st
  have hp9_rip : p9.rip = e.base + 60#64 := by rw [hp9_rip_raw, hp8_rip, BitVec.add_assoc]; congr 1
  have hp9_mem : p9.mem = p7.mem := hp9_mem_raw.trans hp8_mem
  have hp9_rsp : p9.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hp9_rsp_raw, hp8_rsp]; exact bv_sub_40_add_40 _
  have hp9_ret_agree : ∀ j < 8, p9.mem.read (p9.regs.get .rsp + BitVec.ofNat 64 j) =
      e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    have hj_lt : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat + j := by
      have h1 := (e.cpu.regs.get .rsp).isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hst_j : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 56 from rfl]
      have h2 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 48#64 := bv_add8_sub56 _
      have h48 : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 :=
        val_sub_toNat_lt hrsp0_ge (by omega)
      rw [h2, BitVec.toNat_sub, h48, hj_lt]; omega
    have hnw_out : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
      (hadm.stackApart _ hst_j).2.2
    rw [hp9_mem, hp9_rsp, hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw,
      hp2_mem_raw, hp1_mem_raw, hp6_rcx]
    have haout_lt : a.out < 2 ^ 64 := by dsimp only [Fits, toChurnArgs] at hfit_out; omega
    rw [writeN_q_unchanged fc.mem (addr a.out) _ (by dsimp only [Fits, toChurnArgs] at hfit_out ⊢; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haout_lt]; exact hfit_out) _ (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haout_lt]; exact hnw_out)]
    exact hfc_ret_agree j hj
  have hp9_ret_val : p9.mem.readSize .q (p9.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hp9_rsp]
    exact readSize_eq_of_agree (fun j hj => by simpa [hp9_rsp] using hp9_ret_agree j hj)
  have hcanon9 : canonical (p9.mem.readSize .q (p9.regs.get .rsp)) = true := by
    rw [hp9_ret_val]; exact hadm.returnCanonical
  -- +60: ret
  have hf60 : e.fetch p9 = some i60 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p9 60 i60 (hp9_mem ▸ hp7_loadP) hp9_rip rfl (by rw [hszP]; decide))
  obtain ⟨p10, hp10_raw⟩ : ∃ p10, p10 = X86.step i60 p9 := ⟨_, rfl⟩
  have hp10_st := step_ret_q p9 hp9_live hcanon9
  have hp10_eq' : X86.step i60 p9 = p10 := hp10_raw.symm
  rw [hp10_eq'] at hp10_st
  obtain ⟨hp10_live, hp10_mem_raw, hp10_rip_raw, hp10_df_raw, hp10_rsp_raw, hp10_reg⟩ := hp10_st
  have hp10_rip : p10.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) :=
    hp10_rip_raw.trans hp9_ret_val
  have hp10_rsp : p10.regs.get .rsp = e.cpu.regs.get .rsp + 8#64 := by
    rw [hp10_rsp_raw, hp9_rsp]
  have hp10_df : p10.flags.df = false := by
    rw [hp10_df_raw, hp9_df_raw, hp8_df_raw, hp7_df_raw, hp6_df_raw, hp5_df_raw,
      hp4_df_raw, hp3_df_raw, hp2_df_raw, hp1_df_raw, hfc_df]
  have hp10_rax : p10.regs.get .rax = 0#64 := by
    rw [hp10_reg .rax (by decide), hp9_reg .rax (by decide)]; exact hp8_rax
  have hp10_cs : ∀ g ∈ sysvCalleeSaved, p10.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rsp ∧ g ≠ .rsi ∧ g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    rw [hp10_reg g hne.1, hp9_reg g hne.1, hp8_reg g hne.2.2.1, hp7_regs,
      hp6_reg g hne.2.2.2.1, hp5_reg g hne.2.2.1, hp4_regs, hp3_reg g hne.2.2.2.1,
      hp2_reg g hne.2.2.1, hp1_reg g hne.2.1, hfc_cs g hg,
      hs5_reg g hne.1, hs4_reg g hne.2.2.2.2, hs3_regs, hs2_regs, hs1_reg g hne.1]
  have hp10_mem_read : ∀ p, p10.mem.read p = p7.mem.read p := by
    intro p; rw [hp10_mem_raw, hp9_mem]
  have hret : Returned e p10 := ⟨hp10_rip, hp10_rsp, hp10_cs, hp10_df⟩
  have hout_hold : HoldsU64 p10.mem.read a.out (expectedActivationChurnLimit m a) := by
    have hread : p10.mem.readSize .q (addr a.out) = BitVec.ofNat 64 (expectedActivationChurnLimit m a) := by
      have h1 : ∀ j < 8, p10.mem.read (addr (a.out + j)) = p7.mem.read (addr (a.out + j)) :=
        fun j _ => hp10_mem_read _
      rw [readSize_eq_of_agree (fun j hj => by simpa [addr, ← BitVec.ofNat_add] using h1 j hj)]
      have haout_lt : a.out < 2 ^ 64 := by dsimp only [Fits, toChurnArgs] at hfit_out; omega
      rw [hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw,
        hp1_mem_raw, hp6_rcx, readSize_q_writeN_self _ _ _ (by dsimp only [Fits, toChurnArgs] at hfit_out; unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haout_lt]; exact hfit_out), hp6_rax]
    have hlt : expectedActivationChurnLimit m a < 2 ^ 64 := expectedActivationChurnLimit_lt m a
    have h2 : u64At p10.mem.read a.out = (p10.mem.readSize .q (addr a.out)).toNat :=
      (u64At_eq_readSize_q_toNat p10.mem a.out hfit_out).symm
    unfold HoldsU64
    rw [h2, hread, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact ⟨hlt, rfl⟩
  have hunch : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
      p10.mem.read p = m p := by
    intro p hnw _ hnst
    have hnw' : ¬Within a.out 8 p := hnw
    rw [hp10_mem_read, hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw,
      hp2_mem_raw, hp1_mem_raw, hp6_rcx,
      writeN_q_unchanged fc.mem (addr a.out) _ (by dsimp only [Fits, toChurnArgs] at hfit_out; unfold Fits; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hfit_out) p (by dsimp only [Fits, toChurnArgs] at hfit_out; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hnw'),
      hfc_mem_nonstack p hnst]
  -- Assemble full Run and trace
  let tPre : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i13)]
  let pCall : Val × Instr := (s4.rip, i18 disp)
  let tPost : List (Val × Instr) :=
    [(fc.rip, i23), (p1.rip, i27), (p2.rip, i32), (p3.rip, i39), (p4.rip, i42),
     (p5.rip, i46), (p6.rip, i51), (p7.rip, i54), (p8.rip, i56), (p9.rip, i60)]
  let trace : List (Val × Instr) := tPre ++ pCall :: (trC ++ tPost)
  have hrunPre : Run e.fetch e.cpu tPre s4 :=
    .step hadm.live hf0 (hs1_raw ▸ .step hs1_live hf4 (hs2_raw ▸ .step hs2_live hf8
      (hs3_raw ▸ .step hs3_live hf13 (hs4_raw ▸ .nil s4))))
  have hrunPost : Run e.fetch fc tPost p10 :=
    .step hfc_live hf23 (hp1_raw ▸ .step hp1_live hf27 (hp2_raw ▸ .step hp2_live hf32
      (hp3_raw ▸ .step hp3_live hf39 (hp4_raw ▸ .step hp4_live hf42
        (hp5_raw ▸ .step hp5_live hf46 (hp6_raw ▸ .step hp6_live hf51
          (hp7_raw ▸ .step hp7_live hf54 (hp8_raw ▸ .step hp8_live hf56
            (hp9_raw ▸ .step hp9_live hf60 (hp10_raw ▸ .nil p10))))))))))
  have hrunC_e : Run e.fetch s5 trC fc := run_mono hAgreeCallee hrunC
  have hrun : Run e.fetch e.cpu trace p10 :=
    Run.append hrunPre (.step hs4_live hf18 (hs5_raw ▸ Run.append hrunC_e hrunPost))
  have hclPost : closes 0 tPost = true := by
    simp [tPost, closes, isReturn, isCall]
  have hcl : closes 0 trace = true := by
    apply closes_call_compose _ (by simp [isCall, pCall]) (by simp [isReturn, pCall]) hclC hclPost
    intro x hx
    simp only [tPre, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [isCall, isReturn]
  have hrun_foldl : ∀ {f : Cpu → Option Instr} {a b : Cpu} {tr : List (Val × Instr)},
      Run f a tr b → (tr.map Prod.snd).foldl (fun st i => X86.step i st) a = b := by
    intro f a b tr hr
    induction hr with
    | nil _ => rfl
    | step _ _ _ ih => exact ih
  have hfold_pre : ([i0, i4, i8, i13, i18 disp] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s5 := by
    simp only [List.foldl_cons, List.foldl_nil, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
    dsimp only [disp]; exact hs5_raw.symm
  have hfold_C : (cFullInstrs m cArgs).foldl (fun st i => X86.step i st) s5 = fc := by
    rw [← hC_map]; exact hrun_foldl hrunC
  have hobs_pre : observe e.cpu [i0, i4, i8, i13, i18 disp] =
      [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18 disp)] := by
    simp only [observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
  have hobs_post : observe fc [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60] =
      [(fc, i23), (p1, i27), (p2, i32), (p3, i39), (p4, i42),
       (p5, i46), (p6, i51), (p7, i54), (p8, i56), (p9, i60)] := by
    simp only [observe, ← hp1_raw, ← hp2_raw, ← hp3_raw, ← hp4_raw, ← hp5_raw,
      ← hp6_raw, ← hp7_raw, ← hp8_raw, ← hp9_raw]
  have hmap_full : trace.map Prod.snd =
      [i0, i4, i8, i13, i18 disp] ++ cFullInstrs m cArgs ++ [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60] := by
    simp only [trace, tPre, pCall, tPost, List.map_append, List.map_cons, List.map_nil, hC_map]
    dsimp only [cArgs, tmpOut]; simp
  have hobs_full : observe e.cpu (trace.map Prod.snd) =
      observe e.cpu [i0, i4, i8, i13, i18 disp] ++
      observe s5 (cFullInstrs m cArgs) ++
      observe fc [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60] := by
    rw [hmap_full, observe_append, observe_append, hfold_pre, List.foldl_append, hfold_pre, hfold_C]
  have ha32 : Ea.addr { base := some .rsi, disp := BitVec.ofNat 64 maxPerEpochActivationChurnLimitOffset }
      p2 (p2.rip + 7#64) = addr (a.config + maxPerEpochActivationChurnLimitOffset) := by
    simp [Ea.addr, Ea.offset, hp2_rsi, ← BitVec.ofNat_add]
  have ha51 : Ea.addr { base := some .rcx } p6 (p6.rip + 3#64) = addr a.out := by
    simp [Ea.addr, Ea.offset, hp6_rcx]
  have hacc_pre : accessList (observe e.cpu [i0, i4, i8, i13, i18 disp]) =
      [⟨true, s1.regs.get .rsp + 0#64, 8⟩,
       ⟨true, s2.regs.get .rsp + 8#64, 8⟩,
       ⟨true, s4.regs.get .rsp - 8#64, 8⟩] := by
    rw [hobs_pre]
    simp [accessList, accessOf, dataAccesses, operandAccess, i0, i4, i8, i13, i18, Ea.addr, Ea.offset]
  have hacc_post : accessList (observe fc [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60]) =
      [⟨false, fc.regs.get .rsp + 0#64, 8⟩,
       ⟨false, p1.regs.get .rsp + 16#64, 8⟩,
       ⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩,
       ⟨false, p5.regs.get .rsp + 8#64, 8⟩,
       ⟨true, addr a.out, 8⟩,
       ⟨false, p9.regs.get .rsp, 8⟩] := by
    rw [hobs_post]
    simp [accessList, accessOf, dataAccesses, operandAccess, i23, i27, i32, i39, i42, i46, i51, i54, i56, i60,
      Ea.addr, Ea.offset]
    exact ⟨by rw [hp2_rsi]; simp [addr, ← BitVec.ofNat_add], hp6_rcx⟩
  have hcalls_eq : (project e p10 trace).calls = ["lantern_get_validator_churn_limit"] := by
    dsimp only [project, calls]
    rw [hobs_full, List.filterMap_append, List.filterMap_append, hobs_pre, hobs_post]
    have hcC_aux : ∀ obs : List (Cpu × Instr), (∀ x ∈ obs, isCall x.2 = false) →
        obs.filterMap (fun x => callName e x.1 x.2) = [] := by
      intro obs
      induction obs with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro hnc'
        have hy : isCall y.2 = false := hnc' y (List.mem_cons_self ..)
        have hcn : callName e y.1 y.2 = none := by
          cases ho : y.2.op <;> simp [isCall, ho] at hy <;> simp [callName, ho]
        simp only [List.filterMap_cons, hcn]
        exact ih (fun z hz => hnc' z (List.mem_cons_of_mem _ hz))
    have hcC : (observe s5 (cFullInstrs m cArgs)).filterMap (fun x => callName e x.1 x.2) = [] := by
      rw [← hC_map]; apply hcC_aux; exact hC_nc
    have hcPre : ([(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18 disp)]).filterMap
        (fun x => callName e x.1 x.2) = ["lantern_get_validator_churn_limit"] := by
      have htar : s4.rip + BitVec.ofNat 64 (i18 disp).len + disp = calleeBase := by
        rw [hs4_rip]; dsimp only [i18, disp]; exact bv_add18_5 _ _
      simp [callName, htar, hcalleeName]
    have hcPost : ([(fc, i23), (p1, i27), (p2, i32), (p3, i39), (p4, i42),
        (p5, i46), (p6, i51), (p7, i54), (p8, i56), (p9, i60)]).filterMap
        (fun x => callName e x.1 x.2) = [] := by
      simp [callName]
    rw [hcPre, hcC, hcPost]; rfl
  have hsteps_eq : (project e p10 trace).steps =
      15 + (cFullInstrs m (toChurnArgs a (e.cpu.regs.get .rsp - 24#64).toNat)).length := by
    dsimp only [project, trace, tPre, pCall, tPost]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hlenC : trC.length = (cFullInstrs m cArgs).length := by
      rw [← hC_map, List.length_map]
    dsimp only [cArgs, tmpOut] at hlenC
    omega
  have hstack_addr_lt : ∀ (w : Bool) (b : Val) (hb : b.toNat + 8 ≤ 2 ^ 64)
      (hsub : (e.cpu.regs.get .rsp).toNat - 48 ≤ b.toNat)
      (hle : b.toNat + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8)
      p, p ∈ DataAccess.addresses ⟨w, b, 8⟩ → stack e p := by
    intro w b hb hsub hle p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 56 from rfl]
    have h48 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 56 = e.cpu.regs.get .rsp - 48#64 := bv_add8_sub56 _
    have h48v : (e.cpu.regs.get .rsp - 48#64).toNat = (e.cpu.regs.get .rsp).toNat - 48 :=
      val_sub_toNat_lt hrsp0_ge (by omega)
    have hadd : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h48, BitVec.toNat_sub, h48v, hadd]; omega
  have hfilter_da : ∀ (da : DataAccess), (∀ p ∈ da.addresses, stack e p) →
      (da.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
    intro da hda
    rw [List.filter_eq_nil_iff]
    intro p hp; simp [hda p hp]
  have hacc_full : accessList (observe e.cpu (trace.map Prod.snd)) =
      accessList (observe e.cpu [i0, i4, i8, i13, i18 disp]) ++
      cFullAccesses m (toChurnArgs a tmpOut) (e.cpu.regs.get .rsp - 48#64) ++
      accessList (observe fc [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60]) := by
    rw [hobs_full]
    simp only [accessList, List.flatMap_append]
    rw [show (observe s5 (cFullInstrs m cArgs)).flatMap (fun x => accessOf x.2 x.1) =
        cFullAccesses m (toChurnArgs a tmpOut) (e.cpu.regs.get .rsp - 48#64) from by
      rw [← hC_map]; exact hC_acc]
  have hfc_rsp_0 : (fc.regs.get .rsp + 0#64).toNat = (e.cpu.regs.get .rsp).toNat - 40 := by
    rw [BitVec.add_zero, hfc_rsp, val_sub_toNat_lt (by omega) (by omega)]
  have hpost_stk_0 : ∀ p ∈ DataAccess.addresses ⟨false, fc.regs.get .rsp + 0#64, 8⟩, stack e p :=
    hstack_addr_lt false _
      (by rw [hfc_rsp_0]; omega)
      (by rw [hfc_rsp_0]; omega)
      (by rw [hfc_rsp_0]; omega)
  have hp1_rsp_16 : (p1.regs.get .rsp + 16#64).toNat = (e.cpu.regs.get .rsp).toNat - 24 := by
    rw [hp1_rsp, val_sub_add_off (by omega) hrsp0_le (by omega)]; omega
  have hpost_stk_16 : ∀ p ∈ DataAccess.addresses ⟨false, p1.regs.get .rsp + 16#64, 8⟩, stack e p :=
    hstack_addr_lt false _ (by rw [hp1_rsp_16]; omega) (by rw [hp1_rsp_16]; omega) (by rw [hp1_rsp_16]; omega)
  have hp5_rsp_8 : (p5.regs.get .rsp + 8#64).toNat = (e.cpu.regs.get .rsp).toNat - 32 := by
    rw [hp5_rsp, val_sub_add_off (by omega) hrsp0_le (by omega)]; omega
  have hpost_stk_8 : ∀ p ∈ DataAccess.addresses ⟨false, p5.regs.get .rsp + 8#64, 8⟩, stack e p :=
    hstack_addr_lt false _ (by rw [hp5_rsp_8]; omega) (by rw [hp5_rsp_8]; omega) (by rw [hp5_rsp_8]; omega)
  have hpost_stk_ret : ∀ p ∈ DataAccess.addresses ⟨false, p9.regs.get .rsp, 8⟩, stack e p :=
    hstack_addr_lt false _ (by rw [hp9_rsp]; omega) (by rw [hp9_rsp]; omega) (by rw [hp9_rsp]; omega)
  have hreads : (project e p10 trace).reads =
      (((cFullAccesses m (toChurnArgs a (e.cpu.regs.get .rsp - 24#64).toNat) (e.cpu.regs.get .rsp - 48#64) ++
         ([⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩] : List DataAccess)).filter
          (fun x => x.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    dsimp only [project, dataBytes]
    rw [hacc_full, List.filter_append, List.filter_append, List.flatMap_append, List.flatMap_append,
      List.filter_append, List.filter_append]
    have hpre_r : (((accessList (observe e.cpu [i0, i4, i8, i13, i18 disp])).filter (·.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      rw [hacc_pre]; rfl
    have hpost_r : (((accessList (observe fc [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60])).filter
        (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) =
        ((([⟨false, addr (a.config + maxPerEpochActivationChurnLimitOffset), 8⟩] : List DataAccess).filter
          (·.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [hacc_post]
      simp only [BitVec.add_zero] at hpost_stk_0
      simp [hfilter_da _ hpost_stk_0, hfilter_da _ hpost_stk_16, hfilter_da _ hpost_stk_8,
        hfilter_da _ hpost_stk_ret]
    rw [hpre_r, hpost_r, List.nil_append]
    simp only [List.filter_append, List.flatMap_append, List.filter_append]; rfl
  have hwrites : (project e p10 trace).writes =
      ([⟨true, addr a.out, 8⟩].flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    dsimp only [project, dataBytes]
    rw [hacc_full, List.filter_append, List.filter_append, List.flatMap_append, List.flatMap_append,
      List.filter_append, List.filter_append]
    have hpre_stk_0 : ∀ p ∈ DataAccess.addresses ⟨true, s1.regs.get .rsp + 0#64, 8⟩, stack e p :=
      hstack_addr_lt true _
        (by rw [hs2_slot0, val_sub_toNat_lt (by omega) (by omega)]; omega)
        (by rw [hs2_slot0, val_sub_toNat_lt (by omega) (by omega)]; omega)
        (by rw [hs2_slot0, val_sub_toNat_lt (by omega) (by omega)]; omega)
    have hpre_stk_8 : ∀ p ∈ DataAccess.addresses ⟨true, s2.regs.get .rsp + 8#64, 8⟩, stack e p :=
      hstack_addr_lt true _
        (by rw [hs3_slot8, val_sub_toNat_lt (by omega) (by omega)]; omega)
        (by rw [hs3_slot8, val_sub_toNat_lt (by omega) (by omega)]; omega)
        (by rw [hs3_slot8, val_sub_toNat_lt (by omega) (by omega)]; omega)
    have hpre_stk_ret : ∀ p ∈ DataAccess.addresses ⟨true, s4.regs.get .rsp - 8#64, 8⟩, stack e p :=
      hstack_addr_lt true _
        (by rw [hs5_ret_slot, val_sub_toNat_lt hrsp0_ge (by omega)]; omega)
        (by rw [hs5_ret_slot, val_sub_toNat_lt hrsp0_ge (by omega)]; omega)
        (by rw [hs5_ret_slot, val_sub_toNat_lt hrsp0_ge (by omega)]; omega)
    have htmp_stk_w : ∀ p ∈ DataAccess.addresses ⟨true, addr (toChurnArgs a tmpOut).out, 8⟩, stack e p := by
      change ∀ p ∈ DataAccess.addresses ⟨true, addr tmpOut, 8⟩, stack e p
      exact hstack_addr_lt true _
        (by rw [htmpOut_addr, val_sub_toNat_lt (by omega) (by omega)]; omega)
        (by rw [htmpOut_addr, val_sub_toNat_lt (by omega) (by omega)]; omega)
        (by rw [htmpOut_addr, val_sub_toNat_lt (by omega) (by omega)]; omega)
    have hpre_w : (((accessList (observe e.cpu [i0, i4, i8, i13, i18 disp])).filter (·.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      rw [hacc_pre]
      simp only [BitVec.add_zero] at hpre_stk_0
      simp [hfilter_da _ hpre_stk_0, hfilter_da _ hpre_stk_8, hfilter_da _ hpre_stk_ret]
    have hC_w : (((cFullAccesses m (toChurnArgs a tmpOut) (e.cpu.regs.get .rsp - 48#64)).filter
        (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      have hloop_w : ∀ rem idx, (cLoopAccesses m (toChurnArgs a tmpOut) idx rem).filter (·.write == true) = [] := by
        intro rem
        induction rem with
        | zero => intro idx; rfl
        | succ rem ih =>
          intro idx
          simp only [cLoopAccesses, List.filter_append, ih (idx + 1), List.append_nil]
          by_cases h1 : GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a tmpOut) idx ≤
              GetValidatorChurnLimit.currentEpoch m (toChurnArgs a tmpOut)
          · simp [h1]
          · simp [h1]
      unfold cFullAccesses
      rw [List.filter_append, List.filter_append, hloop_w]
      dsimp only [List.filter]
      simp [hfilter_da _ htmp_stk_w]
    have hpost_w : (((accessList (observe fc [i23, i27, i32, i39, i42, i46, i51, i54, i56, i60])).filter
        (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) =
        ([⟨true, addr a.out, 8⟩].flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      rw [hacc_post]; rfl
    rw [hpre_w, hC_w, hpost_w]; rfl
  have hstatus_eq : (project e p10 trace).status = 0 := by
    dsimp only [project]; rw [hp10_rax]; rfl
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e p10 trace) := by
    refine
      { result := (GetValidatorActivationChurnLimit.result_iff hent_orig).mpr ⟨hstatus_eq, hout_hold⟩
        writes := fun p hp => by
          rw [hwrites] at hp
          simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ⟨⟨da, rfl, hmem⟩, _⟩
          left
          change Within a.out 8 p
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, hk, rfl⟩
          exact within_of_add hfit_out hk
        reads := ?_
        unchanged := hunch
        rollback := fun hne => absurd hstatus_eq hne
        noFailedEffects := fun hne => absurd hstatus_eq hne
        calls := fun c hc => by
          rw [hcalls_eq] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; simp [spec, GetValidatorActivationChurnLimit.spec]
        stack := ?_
        steps := ?_
        effects := rfl }
    · intro p hp
      rw [hreads] at hp
      simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.mem_flatMap] at hp
      rcases hp with ⟨⟨da, hda, hmem⟩, hnst, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
      rcases hda with ⟨hda | rfl, _⟩
      · simp only [cFullAccesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hda
        rcases hda with ((rfl | rfl | rfl) | hloop_da) | (rfl | rfl | rfl | rfl)
        · left; left
          have h1 : GetValidatorChurnLimit.beaconStateSlotOffset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, hk, rfl⟩
          dsimp only [cArgs, toChurnArgs]
          rw [addr_add_nat _ k (by unfold Fits at hfit_st; omega)]
          unfold Within; unfold Fits at hfit_st
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
        · left; left
          have h1 : GetValidatorChurnLimit.validatorsCountOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, hk, rfl⟩
          dsimp only [cArgs, toChurnArgs]
          rw [addr_add_nat _ k (by unfold Fits at hfit_st; omega)]
          unfold Within; unfold Fits at hfit_st
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
        · left; left
          have h1 : GetValidatorChurnLimit.validatorsOffset a.preset + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, hk, rfl⟩
          dsimp only [cArgs, toChurnArgs]
          rw [addr_add_nat _ k (by unfold Fits at hfit_st; omega)]
          unfold Within; unfold Fits at hfit_st
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
        · left; right; left
          have hloop_w : ∀ rem idx, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) →
              da ∈ cLoopAccesses m (toChurnArgs a tmpOut) idx rem →
              Within (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
                (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) p := by
            intro rem
            induction rem with
            | zero => intro idx _ h0; simp [cLoopAccesses] at h0
            | succ rem ih =>
              intro idx hle hmemC
              simp only [cLoopAccesses, List.mem_append] at hmemC
              rcases hmemC with hhead | htail
              · have hin_part : ∀ (off : Nat) (hoff : off + 8 ≤ GetValidatorChurnLimit.validatorMemBytes),
                    da = ⟨false, addr (GetValidatorChurnLimit.validatorAddr m (toChurnArgs a) idx + off), 8⟩ →
                    Within (a.state + GetValidatorChurnLimit.validatorsPartOffset m (toChurnArgs a))
                      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) p := by
                  intro off hoff heq
                  subst heq
                  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
                  rcases hmem with ⟨k, hk, rfl⟩
                  unfold Fits at hfit_part
                  unfold GetValidatorChurnLimit.validatorAddr GetValidatorChurnLimit.validatorAddrAt
                  unfold GetValidatorChurnLimit.validatorsPartOffset at hfit_part ⊢
                  unfold GetValidatorChurnLimit.validatorMemBytes at hfit_part hoff ⊢
                  dsimp only [toChurnArgs] at hfit_part hle ⊢
                  rw [addr_add_nat _ k (by omega)]
                  unfold Within
                  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
                  omega
                by_cases h1 : GetValidatorChurnLimit.validatorActivationEpoch m (toChurnArgs a tmpOut) idx ≤
                    GetValidatorChurnLimit.currentEpoch m (toChurnArgs a tmpOut)
                · simp only [h1, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hhead
                  rcases hhead with rfl | rfl
                  · exact hin_part _ (by decide) rfl
                  · exact hin_part _ (by decide) rfl
                · simp only [h1, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hhead
                  exact hin_part _ (by decide) hhead
              · exact ih (idx + 1) (by omega) htail
          exact hloop_w (GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)) 0 (Nat.le_of_eq (Nat.zero_add _)) hloop_da
        · left; right; right
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, hk, rfl⟩
          unfold Fits at hfit_cfg
          unfold GetValidatorChurnLimit.configSize at hfit_cfg ⊢
          unfold GetValidatorChurnLimit.churnLimitQuotientOffset
          dsimp only [toChurnArgs]
          rw [addr_add_nat _ k (by omega)]
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
          omega
        · left; right; right
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
          rcases hmem with ⟨k, hk, rfl⟩
          unfold Fits at hfit_cfg
          unfold GetValidatorChurnLimit.configSize at hfit_cfg ⊢
          unfold GetValidatorChurnLimit.minPerEpochChurnLimitOffset
          dsimp only [toChurnArgs]
          rw [addr_add_nat _ k (by omega)]
          unfold Within
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
          omega
        · have hst_tmp : ∀ q ∈ DataAccess.addresses ⟨true, addr (toChurnArgs a tmpOut).out, 8⟩, stack e q := by
            change ∀ q ∈ DataAccess.addresses ⟨true, addr tmpOut, 8⟩, stack e q
            exact hstack_addr_lt true _
              (by rw [htmpOut_addr, val_sub_toNat_lt (by omega) (by omega)]; omega)
              (by rw [htmpOut_addr, val_sub_toNat_lt (by omega) (by omega)]; omega)
              (by rw [htmpOut_addr, val_sub_toNat_lt (by omega) (by omega)]; omega)
          exact absurd (hst_tmp p hmem) hnst
        · have hst_retC : ∀ q ∈ DataAccess.addresses ⟨false, e.cpu.regs.get .rsp - 48#64, 8⟩, stack e q :=
            hstack_addr_lt false _
              (by rw [val_sub_toNat_lt hrsp0_ge (by omega)]; omega)
              (by rw [val_sub_toNat_lt hrsp0_ge (by omega)]; omega)
              (by rw [val_sub_toNat_lt hrsp0_ge (by omega)]; omega)
          exact absurd (hst_retC p hmem) hnst
      · left; right; right
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨k, hk, rfl⟩
        unfold Fits at hfit_cfg
        unfold GetValidatorChurnLimit.configSize at hfit_cfg ⊢
        unfold maxPerEpochActivationChurnLimitOffset
        dsimp only [toChurnArgs]
        rw [addr_add_nat _ k (by omega)]
        unfold Within
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
        omega
    · dsimp only [project, stackUse]
      rw [hobs_full, hobs_pre, hobs_post]
      change ((([(e.cpu, i0), (s1, i4), (s2, i8), (s3, i13), (s4, i18 disp)] ++
          observe s5 (cFullInstrs m cArgs)) ++
          [(fc, i23), (p1, i27), (p2, i32), (p3, i39), (p4, i42),
           (p5, i46), (p6, i51), (p7, i54), (p8, i56), (p9, i60)]).foldl
        (fun acc x => max acc (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) 0) ≤
        spec.stackBound .x86_64 m a
      have hbd56 : spec.stackBound .x86_64 m a = 56 := rfl
      rw [hbd56]
      apply foldl_max_le _ _ 0 56 (by omega)
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl | rfl | rfl | rfl) | hxC) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · rw [show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 from bv_add8_sub_self _]; decide
      · rw [hs1_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hs2_regs, hs1_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hs3_regs, hs2_regs, hs1_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hs4_reg .rsp (by decide), hs3_regs, hs2_regs, hs1_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · have hxC' : x ∈ observe s5 (trC.map Prod.snd) := by rwa [hC_map]
        rw [hC_rsp x hxC', hs5_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 48#64) = 56#64 from bv_add8_sub48 _]; decide
      · rw [hfc_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp1_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp2_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp3_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp4_regs, hp3_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp5_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp6_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp7_regs, hp6_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp8_rsp, show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - 40#64) = 48#64 from bv_add8_sub40 _]; decide
      · rw [hp9_rsp, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 from bv_add8_sub_self _]; decide
    · rw [hsteps_eq]
      have hlen := cFullInstrs_length_le m (toChurnArgs a tmpOut)
      have hvc : GetValidatorChurnLimit.validatorsCount m (toChurnArgs a tmpOut) =
          GetValidatorChurnLimit.validatorsCount m (toChurnArgs a) := rfl
      rw [hvc] at hlen
      unfold stepBound
      change 15 + (cFullInstrs m (toChurnArgs a tmpOut)).length ≤
        32 + 10 * GetValidatorChurnLimit.validatorsCount m (toChurnArgs a)
      omega
  exact ⟨p10, trace, hrun, hcl, hguar, hret, hreads, hwrites, hcalls_eq, rfl, hsteps_eq⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm, hbound⟩, hcp⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hcp hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨_, hadm1, hb1⟩, hcp1⟩ ⟨⟨_, hadm2, hb2⟩, hcp2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hcp1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hcp2 hadm2 hb2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr2 hc2
  have hfit_st := hent1.2.1
  have hfit_part := hent1.2.2.2.2.1
  have hwithin_st : ∀ {off : Nat}, off + 8 ≤ GetValidatorChurnLimit.beaconStateMinBytes a.preset →
      ∀ j < 8, spec.readable m₁ a (addr (a.state + off + j)) := by
    intro off hoff j hj
    left
    show Within a.state (GetValidatorChurnLimit.beaconStateMinBytes a.preset) (addr (a.state + off + j))
    dsimp only [Fits, toChurnArgs] at hfit_st
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.state + off + j < 2 ^ 64)]; omega
  have hslot_eq : GetValidatorChurnLimit.stateSlotAt m₁ a.state =
      GetValidatorChurnLimit.stateSlotAt m₂ a.state := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (hwithin_st (by unfold GetValidatorChurnLimit.beaconStateSlotOffset; cases a.preset <;> decide) j hj) (fun h => h)
  have hcur_eq : GetValidatorChurnLimit.currentEpoch m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.currentEpoch m₂ (toChurnArgs a) := by
    dsimp only [GetValidatorChurnLimit.currentEpoch, GetValidatorChurnLimit.currentEpochAt, toChurnArgs]; rw [hslot_eq]
  have hpo_eq : GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.validatorsPartOffset m₂ (toChurnArgs a) := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (hwithin_st (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj) (fun h => h)
  have hvc_eq : GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) =
      GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a) := by
    apply u64At_eq_of_agree
    intro j hj
    exact hnonsec _ (hwithin_st (by dsimp only [toChurnArgs]; cases a.preset <;> decide) j hj) (fun h => h)
  have hva_eq : ∀ i, GetValidatorChurnLimit.validatorAddr m₁ (toChurnArgs a) i =
      GetValidatorChurnLimit.validatorAddr m₂ (toChurnArgs a) i := by
    intro i
    dsimp only [GetValidatorChurnLimit.validatorAddr, GetValidatorChurnLimit.validatorAddrAt, toChurnArgs]
    rw [show GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₁ a.state =
        GetValidatorChurnLimit.validatorsPartOffsetAt a.preset m₂ a.state from hpo_eq]
  have hact_eq : ∀ i < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a),
      GetValidatorChurnLimit.validatorActivationEpoch m₁ (toChurnArgs a) i =
      GetValidatorChurnLimit.validatorActivationEpoch m₂ (toChurnArgs a) i := by
    intro i hi
    unfold GetValidatorChurnLimit.validatorActivationEpoch GetValidatorChurnLimit.validatorActivationEpochAt
    have hva : GetValidatorChurnLimit.validatorAddrAt a.preset m₂ a.state i =
        GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state i := hva_eq i |>.symm
    dsimp only [toChurnArgs] at hva ⊢; rw [hva]
    apply u64At_eq_of_agree
    intro j hj
    apply hnonsec _ (Or.inr (Or.inl ?_)) (fun h => h)
    show Within (a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a))
      (addr (GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state i +
        GetValidatorChurnLimit.validatorActivationEpochOffset + j))
    dsimp only [Fits, toChurnArgs] at hfit_part
    have hmul : 128 * (i + 1) ≤ 128 * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) :=
      Nat.mul_le_mul_left 128 hi
    unfold GetValidatorChurnLimit.validatorAddrAt GetValidatorChurnLimit.validatorActivationEpochOffset
    unfold GetValidatorChurnLimit.validatorsPartOffset at hfit_part ⊢
    dsimp only [toChurnArgs] at *
    unfold GetValidatorChurnLimit.validatorMemBytes at *
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
  have hex_eq : ∀ i < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a),
      GetValidatorChurnLimit.validatorExitEpoch m₁ (toChurnArgs a) i =
      GetValidatorChurnLimit.validatorExitEpoch m₂ (toChurnArgs a) i := by
    intro i hi
    unfold GetValidatorChurnLimit.validatorExitEpoch GetValidatorChurnLimit.validatorExitEpochAt
    have hva : GetValidatorChurnLimit.validatorAddrAt a.preset m₂ a.state i =
        GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state i := hva_eq i |>.symm
    dsimp only [toChurnArgs] at hva ⊢; rw [hva]
    apply u64At_eq_of_agree
    intro j hj
    apply hnonsec _ (Or.inr (Or.inl ?_)) (fun h => h)
    show Within (a.state + GetValidatorChurnLimit.validatorsPartOffset m₁ (toChurnArgs a))
      (GetValidatorChurnLimit.validatorMemBytes * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a))
      (addr (GetValidatorChurnLimit.validatorAddrAt a.preset m₁ a.state i +
        GetValidatorChurnLimit.validatorExitEpochOffset + j))
    dsimp only [Fits, toChurnArgs] at hfit_part
    have hmul : 128 * (i + 1) ≤ 128 * GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) :=
      Nat.mul_le_mul_left 128 hi
    unfold GetValidatorChurnLimit.validatorAddrAt GetValidatorChurnLimit.validatorExitEpochOffset
    unfold GetValidatorChurnLimit.validatorsPartOffset at hfit_part ⊢
    dsimp only [toChurnArgs] at *
    unfold GetValidatorChurnLimit.validatorMemBytes at *
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _⟩
  let tmpOut1 : Nat := (e₁.cpu.regs.get .rsp - 24#64).toNat
  have htmp_eq : tmpOut1 = (e₂.cpu.regs.get .rsp - 24#64).toNat := by
    dsimp only [tmpOut1]; rw [hrsp]
  have hla_eq : ∀ rem idx, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) →
      cLoopAccesses m₁ (toChurnArgs a tmpOut1) idx rem =
      cLoopAccesses m₂ (toChurnArgs a tmpOut1) idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      have hi : idx < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := by omega
      have hact' : GetValidatorChurnLimit.validatorActivationEpoch m₁ (toChurnArgs a tmpOut1) idx =
          GetValidatorChurnLimit.validatorActivationEpoch m₂ (toChurnArgs a tmpOut1) idx := hact_eq idx hi
      have hcur' : GetValidatorChurnLimit.currentEpoch m₁ (toChurnArgs a tmpOut1) =
          GetValidatorChurnLimit.currentEpoch m₂ (toChurnArgs a tmpOut1) := hcur_eq
      have hva' : GetValidatorChurnLimit.validatorAddr m₁ (toChurnArgs a tmpOut1) idx =
          GetValidatorChurnLimit.validatorAddr m₂ (toChurnArgs a tmpOut1) idx := hva_eq idx
      simp only [cLoopAccesses, hact', hcur', hva']
      rw [ih (idx + 1) (by omega)]
  have hli_eq : ∀ rem idx, idx + rem ≤ GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) →
      cLoopInstrs m₁ (toChurnArgs a tmpOut1) idx rem =
      cLoopInstrs m₂ (toChurnArgs a tmpOut1) idx rem := by
    intro rem
    induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      have hi : idx < GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := by omega
      have hact' : GetValidatorChurnLimit.validatorActivationEpoch m₁ (toChurnArgs a tmpOut1) idx =
          GetValidatorChurnLimit.validatorActivationEpoch m₂ (toChurnArgs a tmpOut1) idx := hact_eq idx hi
      have hex' : GetValidatorChurnLimit.validatorExitEpoch m₁ (toChurnArgs a tmpOut1) idx =
          GetValidatorChurnLimit.validatorExitEpoch m₂ (toChurnArgs a tmpOut1) idx := hex_eq idx hi
      have hcur' : GetValidatorChurnLimit.currentEpoch m₁ (toChurnArgs a tmpOut1) =
          GetValidatorChurnLimit.currentEpoch m₂ (toChurnArgs a tmpOut1) := hcur_eq
      simp only [cLoopInstrs, hact', hex', hcur']
      rw [ih (idx + 1) (by omega)]
  have hfa_eq : cFullAccesses m₁ (toChurnArgs a tmpOut1) (e₁.cpu.regs.get .rsp - 48#64) =
      cFullAccesses m₂ (toChurnArgs a tmpOut1) (e₁.cpu.regs.get .rsp - 48#64) := by
    simp only [cFullAccesses]
    have hvc1 : GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a tmpOut1) =
        GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := rfl
    have hvc2 : GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a tmpOut1) =
        GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a) := rfl
    have hla' := hla_eq (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 (Nat.le_of_eq (Nat.zero_add _))
    rw [hvc1, hvc2, ← hvc_eq, hla']
  have hfi_eq : cFullInstrs m₁ (toChurnArgs a tmpOut1) = cFullInstrs m₂ (toChurnArgs a tmpOut1) := by
    simp only [cFullInstrs]
    have hvc1 : GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a tmpOut1) =
        GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a) := rfl
    have hvc2 : GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a tmpOut1) =
        GetValidatorChurnLimit.validatorsCount m₂ (toChurnArgs a) := rfl
    have hli' := hli_eq (GetValidatorChurnLimit.validatorsCount m₁ (toChurnArgs a)) 0 (Nat.le_of_eq (Nat.zero_add _))
    rw [hvc1, hvc2, ← hvc_eq, hli']
  have hpred_eq : ∀ p,
      (!(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (!(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro p
    have hst : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, hrsp, hbd]
    have hcd : code e₁ p ↔ code e₂ p := by simp only [code, hbase, hts]
    have hd1 : ∀ (q1 q2 : Prop) [Decidable q1] [Decidable q2], (q1 ↔ q2) → decide q1 = decide q2 := by
      intro q1 q2 _ _ hq
      by_cases h1 : q1
      · simp [h1, hq.mp h1]
      · simp [h1, mt hq.mpr h1]
    rw [hd1 _ _ hst, hd1 _ _ hcd]
  rw [hproj1, hproj2, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, heff1, heff2, hstp1, hstp2]
  have hfa_eq' : cFullAccesses m₁ (toChurnArgs a (e₁.cpu.regs.get .rsp - 24#64).toNat) (e₁.cpu.regs.get .rsp - 48#64) =
      cFullAccesses m₂ (toChurnArgs a (e₂.cpu.regs.get .rsp - 24#64).toNat) (e₂.cpu.regs.get .rsp - 48#64) := by
    rw [← hrsp]; exact hfa_eq
  have hfi_eq' : cFullInstrs m₁ (toChurnArgs a (e₁.cpu.regs.get .rsp - 24#64).toNat) =
      cFullInstrs m₂ (toChurnArgs a (e₂.cpu.regs.get .rsp - 24#64).toNat) := by
    rw [← hrsp]; exact hfi_eq
  rw [hfa_eq', hfi_eq']
  exact ⟨List.filter_congr fun p _ => hpred_eq p, List.filter_congr fun p _ => hpred_eq p, rfl, rfl, rfl⟩

section Witness

private def wArgs : Args := ⟨.minimal, 0x300000, 0x400000, 0x500000⟩
private def wBase : Val := 0x10000#64
private def wCalleeBase : Val := 0x12000#64
private def wDisp : Val := wCalleeBase - (wBase + 23#64)
private def wRsp : Val := 0x200008#64
private def wBytesP : ByteArray := linkedBytes wDisp
private def wBytesC : ByteArray := cBytes .minimal
private def wMemP : Mem := mkCodeMem wBase wBytesP
private def wMemC : Mem := mkCodeMem wCalleeBase wBytesC
private def wMem0 : Mem := { bytes := wMemP.bytes ++ wMemC.bytes }
private def wMem1 : Mem := wMem0.writeSize .q (addr (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal))
  (BitVec.ofNat 64 (GetValidatorChurnLimit.beaconStateMinBytes .minimal))
private def wMem : Mem := wMem1.writeSize .q (addr (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)) 1#64
private def wM : Lantern.Reference.Memory := fun p => wMem.read p
private def wRegs : Regs :=
  (((({} : Regs).set .rsp wRsp).set .rdi (addr wArgs.state)).set .rsi (addr wArgs.config)).set .rdx (addr wArgs.out)
private def wCpu : Cpu := { regs := wRegs, rip := wBase, flags := {}, mem := wMem, ms := none }
private def wAuth : Authority :=
  { readable := fun _ => True
    writable := fun p => Within wArgs.out 8 p ∨ (p - (wRsp + 8 - BitVec.ofNat 64 56)).toNat < 56
    executable := fun p => (p - wBase).toNat < bytes0.size ∨ (p - wCalleeBase).toNat < wBytesC.size }
private def wEnv : Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch wDisp wBase wCalleeBase .minimal
    loaded := (fun mem' => bytesLoaded wBytesP wBase mem' ∧ bytesLoaded wBytesC wCalleeBase mem')
    entryOffset := 0
    valid := True
    calleeName := (fun q => if q == wCalleeBase then "lantern_get_validator_churn_limit" else "")
    cpu := wCpu
    authority := wAuth
    bound := 56 }

private theorem wLoadP_sub : bytesLoaded wBytesP wBase wMemP :=
  mkCodeMem_bytesLoaded wBase wBytesP (by rw [wBytesP, linkedBytes_size]; decide) (by rw [wBytesP, linkedBytes_size]; decide)

private theorem wLoadC_sub : bytesLoaded wBytesC wCalleeBase wMemC :=
  mkCodeMem_bytesLoaded wCalleeBase wBytesC (by rw [wBytesC, cBytes_size]; decide) (by rw [wBytesC, cBytes_size]; decide)

private theorem wFind_append {α : Type} (p : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).find? p = match l1.find? p with | some x => some x | none => l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons]
    cases hpx : p x
    · exact ih
    · rfl

private theorem wFind_none_of_not_mem (l : List (Val × BitVec 8)) (q : Val)
    (hne : ∀ x ∈ l, x.1 ≠ q) : l.find? (fun p => p.1 == q) = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons]
    have hx : (x.1 == q) = false := beq_false_of_ne (hne x (List.mem_cons_self ..))
    rw [hx]; exact ih (fun y hy => hne y (List.mem_cons_of_mem _ hy))

private theorem wMemP_range : ∀ x ∈ wMemP.bytes, 0x10000 ≤ x.1.toNat ∧ x.1.toNat < 0x1003d := by
  intro x hx
  simp only [wMemP, mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  have hlt : k.val < 61 := (linkedBytes_size wDisp) ▸ k.isLt
  have h1 : (wBase + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
    change (0x10000#64 + BitVec.ofNat 64 k.val).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x10000 + k.val < 2 ^ 64)]
  rw [h1]; omega

private theorem wMemC_range : ∀ x ∈ wMemC.bytes, 0x12000 ≤ x.1.toNat ∧ x.1.toNat < 0x1205b := by
  intro x hx
  simp only [wMemC, mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  have hlt : k.val < 91 := (cBytes_size .minimal) ▸ k.isLt
  have h1 : (wCalleeBase + BitVec.ofNat 64 k.val).toNat = 0x12000 + k.val := by
    change (0x12000#64 + BitVec.ofNat 64 k.val).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 0x12000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x12000 + k.val < 2 ^ 64)]
  rw [h1]; omega

private theorem wMem0_outside (q : Val) (h1 : ¬(0x10000 ≤ q.toNat ∧ q.toNat < 0x1003d))
    (h2 : ¬(0x12000 ≤ q.toNat ∧ q.toNat < 0x1205b)) : wMem0.read q = 0#8 := by
  simp only [Mem.read, wMem0, wFind_append]
  rw [wFind_none_of_not_mem wMemP.bytes q (fun x hx heq => h1 (heq ▸ wMemP_range x hx)),
    wFind_none_of_not_mem wMemC.bytes q (fun x hx heq => h2 (heq ▸ wMemC_range x hx))]; rfl

private theorem wLoadP0 : bytesLoaded wBytesP wBase wMem0 := by
  refine ⟨wLoadP_sub.1, fun k => ⟨(wLoadP_sub.2 k).1, ?_⟩⟩
  have hsub := (wLoadP_sub.2 k).2
  simp only [Mem.read, wMem0, wFind_append] at hsub ⊢
  cases hf : wMemP.bytes.find? (fun p => p.1 == wBase + BitVec.ofNat 64 k.val) with
  | some v => simpa [hf] using hsub
  | none =>
    exfalso
    have hmem : (wBase + BitVec.ofNat 64 k.val, BitVec.ofNat 8 wBytesP[k.val].toNat) ∈ wMemP.bytes := by
      simp only [wMemP, mkCodeMem, List.mem_map, List.mem_finRange]
      exact ⟨k, trivial, rfl⟩
    have hfa := List.find?_eq_none.mp hf _ hmem
    simp at hfa

private theorem wLoadC0 : bytesLoaded wBytesC wCalleeBase wMem0 := by
  refine ⟨wLoadC_sub.1, fun k => ⟨(wLoadC_sub.2 k).1, ?_⟩⟩
  have hsub := (wLoadC_sub.2 k).2
  simp only [Mem.read, wMem0, wFind_append] at hsub ⊢
  have hnone_p : wMemP.bytes.find? (fun p => p.1 == wCalleeBase + BitVec.ofNat 64 k.val) = none := by
    apply wFind_none_of_not_mem
    intro x hx heq
    have hpr := wMemP_range x hx
    have hlt : k.val < 91 := (cBytes_size .minimal) ▸ k.isLt
    have h1 : (wCalleeBase + BitVec.ofNat 64 k.val).toNat = 0x12000 + k.val := by
      change (0x12000#64 + BitVec.ofNat 64 k.val).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x12000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x12000 + k.val < 2 ^ 64)]
    rw [heq, h1] at hpr; omega
  rw [hnone_p]; exact hsub

private theorem wDisj (a0 : Nat) (h1 : 0x300000 ≤ a0) (h2 : a0 + 8 ≤ 0x500008) :
    (∀ k : Fin wBytesP.size, ¬Within a0 8 (wBase + BitVec.ofNat 64 k.val)) ∧
    (∀ k : Fin wBytesC.size, ¬Within a0 8 (wCalleeBase + BitVec.ofNat 64 k.val)) := by
  constructor
  · intro k hw
    have hlt : k.val < 61 := (linkedBytes_size wDisp) ▸ k.isLt
    have hk : (wBase + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
      change (0x10000#64 + BitVec.ofNat 64 k.val).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x10000 + k.val < 2 ^ 64)]
    unfold Within at hw; omega
  · intro k hw
    have hlt : k.val < 91 := (cBytes_size .minimal) ▸ k.isLt
    have hk : (wCalleeBase + BitVec.ofNat 64 k.val).toNat = 0x12000 + k.val := by
      change (0x12000#64 + BitVec.ofNat 64 k.val).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x12000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x12000 + k.val < 2 ^ 64)]
    unfold Within at hw; omega

private theorem wMem_nonwrite (q : Val)
    (h1 : ¬Within (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal) 8 q)
    (h2 : ¬Within (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset) 8 q) :
    wMem.read q = wMem0.read q := by
  dsimp only [wMem]
  rw [writeSize_q_unchanged wMem1 _ _ (by unfold Fits wArgs GetValidatorChurnLimit.churnLimitQuotientOffset; decide) _ h2]
  dsimp only [wMem1]
  exact writeSize_q_unchanged wMem0 _ _ (by unfold Fits wArgs GetValidatorChurnLimit.validatorsOffset; decide) _ h1

private theorem wLoadP : bytesLoaded wBytesP wBase wMem := by
  have hw_state := wDisj (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal)
    (by dsimp only [wArgs, GetValidatorChurnLimit.validatorsOffset]; omega)
    (by dsimp only [wArgs, GetValidatorChurnLimit.validatorsOffset]; omega)
  have hw_cfg := wDisj (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)
    (by dsimp only [wArgs, GetValidatorChurnLimit.churnLimitQuotientOffset]; omega)
    (by dsimp only [wArgs, GetValidatorChurnLimit.churnLimitQuotientOffset]; omega)
  refine bytesLoaded_of_agree wLoadP0 (fun k => ?_)
  exact wMem_nonwrite _ (hw_state.1 k) (hw_cfg.1 k)

private theorem wLoadC : bytesLoaded wBytesC wCalleeBase wMem := by
  have hw_state := wDisj (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal)
    (by dsimp only [wArgs, GetValidatorChurnLimit.validatorsOffset]; omega)
    (by dsimp only [wArgs, GetValidatorChurnLimit.validatorsOffset]; omega)
  have hw_cfg := wDisj (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)
    (by dsimp only [wArgs, GetValidatorChurnLimit.churnLimitQuotientOffset]; omega)
    (by dsimp only [wArgs, GetValidatorChurnLimit.churnLimitQuotientOffset]; omega)
  refine bytesLoaded_of_agree wLoadC0 (fun k => ?_)
  exact wMem_nonwrite _ (hw_state.2 k) (hw_cfg.2 k)

private theorem wPartOff : GetValidatorChurnLimit.validatorsPartOffset wM (toChurnArgs wArgs) =
    GetValidatorChurnLimit.beaconStateMinBytes .minimal := by
  have hread : wMem.readSize .q (addr (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal)) =
      BitVec.ofNat 64 (GetValidatorChurnLimit.beaconStateMinBytes .minimal) := by
    have hnw : ∀ j < 8, ¬Within (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset) 8
        (addr (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal) + BitVec.ofNat 64 j) := by
      intro j hj hw
      dsimp only [Within, wArgs, GetValidatorChurnLimit.validatorsOffset, GetValidatorChurnLimit.churnLimitQuotientOffset] at hw
      have h1 : (addr (0x300000 + 4392) + BitVec.ofNat 64 j).toNat = 0x300000 + 4392 + j := by
        rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hw; omega
    have heq : wMem.readSize .q (addr (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal)) =
        wMem1.readSize .q (addr (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal)) :=
      readSize_eq_of_agree (fun j hj =>
        writeSize_q_unchanged wMem1 _ _ (by unfold Fits wArgs GetValidatorChurnLimit.churnLimitQuotientOffset; decide) _ (hnw j hj))
    rw [heq]; dsimp only [wMem1, Mem.writeSize]
    exact readSize_q_writeN_self wMem0 _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat]; unfold wArgs GetValidatorChurnLimit.validatorsOffset; decide)
  have h1 := u64At_eq_readSize_q_toNat wMem (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal)
    (by unfold Fits wArgs GetValidatorChurnLimit.validatorsOffset; decide)
  unfold GetValidatorChurnLimit.validatorsPartOffset GetValidatorChurnLimit.validatorsPartOffsetAt wM
  dsimp only [toChurnArgs]
  change u64At wMem.read (wArgs.state + GetValidatorChurnLimit.validatorsOffset .minimal) = _
  rw [← h1, hread, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold GetValidatorChurnLimit.beaconStateMinBytes; decide)]

private theorem wPartCnt : GetValidatorChurnLimit.validatorsCount wM (toChurnArgs wArgs) = 0 := by
  have hread : wMem.readSize .q (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal)) = 0#64 := by
    refine (readSize_eq_of_agree (m₂ := ({ bytes := [] } : Mem)) fun j hj => ?_).trans (by decide)
    have h1 : (addr (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal) + BitVec.ofNat 64 j).toNat =
        0x300000 + 4400 + j := by
      change (addr (0x300000 + 4400) + BitVec.ofNat 64 j).toNat = _
      rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [wMem_nonwrite _ (fun hw => by dsimp only [Within, wArgs, GetValidatorChurnLimit.validatorsOffset] at hw; dsimp only [wArgs] at h1; rw [h1] at hw; omega)
      (fun hw => by dsimp only [Within, wArgs, GetValidatorChurnLimit.churnLimitQuotientOffset] at hw; dsimp only [wArgs] at h1; rw [h1] at hw; omega)]
    exact wMem0_outside _ (by omega) (by omega)
  have h1 := u64At_eq_readSize_q_toNat wMem (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal)
    (by unfold Fits wArgs GetValidatorChurnLimit.validatorsCountOffset; decide)
  unfold GetValidatorChurnLimit.validatorsCount GetValidatorChurnLimit.validatorsCountAt wM
  dsimp only [toChurnArgs]
  change u64At wMem.read (wArgs.state + GetValidatorChurnLimit.validatorsCountOffset .minimal) = 0
  rw [← h1, hread]; decide

private theorem wQuot : GetValidatorChurnLimit.churnLimitQuotient wM (toChurnArgs wArgs) = 1 := by
  have hread : wMem.readSize .q (addr (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)) = 1#64 := by
    dsimp only [wMem, Mem.writeSize]
    exact readSize_q_writeN_self wMem1 _ _ (by unfold Fits; rw [addr, BitVec.toNat_ofNat]; unfold wArgs GetValidatorChurnLimit.churnLimitQuotientOffset; decide)
  have h1 := u64At_eq_readSize_q_toNat wMem (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset)
    (by unfold Fits wArgs GetValidatorChurnLimit.churnLimitQuotientOffset; decide)
  unfold GetValidatorChurnLimit.churnLimitQuotient wM
  dsimp only [toChurnArgs]
  change u64At wMem.read (wArgs.config + GetValidatorChurnLimit.churnLimitQuotientOffset) = 1
  rw [← h1, hread]; decide

private theorem wCodeP_range : ∀ p : Val, code wEnv p → 0x10000 ≤ p.toNat ∧ p.toNat < 0x1003d := by
  intro p hc
  have hsz0 : bytes0.size = 61 := rfl
  have hc' : (p - 0x10000#64).toNat < 61 := by simpa [code, wEnv, wBase, hsz0] using hc
  have hsum : (0x10000#64 : Val).toNat + (p - 0x10000#64).toNat < 2 ^ 64 := by
    change 0x10000 + (p - 0x10000#64).toNat < 2 ^ 64; omega
  have heq : p = 0x10000#64 + (p - 0x10000#64) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto
  change p.toNat = 0x10000 + (p - 0x10000#64).toNat at hto
  omega

private theorem wCodeC_range : ∀ p : Val, (p - wCalleeBase).toNat < wBytesC.size → 0x12000 ≤ p.toNat ∧ p.toNat < 0x1205b := by
  intro p hc
  have hszC : wBytesC.size = 91 := cBytes_size .minimal
  have hc' : (p - 0x12000#64).toNat < 91 := by simpa [wCalleeBase, hszC] using hc
  have hsum : (0x12000#64 : Val).toNat + (p - 0x12000#64).toNat < 2 ^ 64 := by
    change 0x12000 + (p - 0x12000#64).toNat < 2 ^ 64; omega
  have heq : p = 0x12000#64 + (p - 0x12000#64) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto
  change p.toNat = 0x12000 + (p - 0x12000#64).toNat at hto
  omega

private theorem wStk_range : ∀ p : Val, stack wEnv p → 0x1fffd8 ≤ p.toNat ∧ p.toNat < 0x200010 := by
  intro p hp
  have hp' : (p - 0x1fffd8#64).toNat < 56 := by
    dsimp only [stack, stackLow, wEnv, wCpu, wRegs, wRsp] at hp; exact hp
  have hsum : (0x1fffd8#64 : Val).toNat + (p - 0x1fffd8#64).toNat < 2 ^ 64 := by
    change 0x1fffd8 + (p - 0x1fffd8#64).toNat < 2 ^ 64; omega
  have heq : p = 0x1fffd8#64 + (p - 0x1fffd8#64) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto
  change p.toNat = 0x1fffd8 + (p - 0x1fffd8#64).toNat at hto
  omega

private theorem wCalleePreset : HasCalleePreset wEnv wArgs.preset := by
  refine ⟨rfl, rfl, rfl, wCalleeBase, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · dsimp only [wEnv, wBase, wCalleeBase]; decide
  · dsimp only [wEnv, wCalleeBase]; decide
  · dsimp only [wCalleeBase]; decide
  · intro q hq
    have hcr := wCodeC_range q hq
    refine ⟨trivial, Or.inr hq, ?_⟩
    intro hw
    rcases hw with hw | hw
    · dsimp only [Within, wArgs] at hw; omega
    · have hsr : stack wEnv q := by dsimp only [stack, stackLow, wEnv, wCpu, wRegs, wRsp]; exact hw
      have hst := wStk_range q hsr
      omega
  · intro q hq hqc
    have hp1 := wCodeP_range q hq
    have hp2 := wCodeC_range q hqc
    omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hent : spec.entry wM wArgs := by
    refine ⟨by unfold wArgs; decide, by unfold Fits wArgs GetValidatorChurnLimit.beaconStateMinBytes; decide,
      by rw [wPartOff]; decide, by rw [wPartOff]; decide,
      by rw [wPartOff, wPartCnt]; unfold Fits wArgs GetValidatorChurnLimit.beaconStateMinBytes GetValidatorChurnLimit.validatorMemBytes; decide,
      by unfold wArgs; decide, by unfold Fits wArgs GetValidatorChurnLimit.configSize; decide,
      by rw [wQuot]; decide,
      by unfold wArgs; decide, by unfold Fits wArgs; decide,
      by unfold Apart wArgs GetValidatorChurnLimit.beaconStateMinBytes; decide,
      by rw [wPartOff, wPartCnt]; unfold Apart wArgs GetValidatorChurnLimit.beaconStateMinBytes GetValidatorChurnLimit.validatorMemBytes; decide,
      by unfold Apart wArgs GetValidatorChurnLimit.configSize; decide⟩
  have hadm : Admissible (argsList wArgs) (spec.readable wM wArgs) (spec.writable wM wArgs) wEnv wM :=
    { valid := trivial
      loaded := ⟨wLoadP, wLoadC⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        dsimp only [argsList, GetValidatorActivationChurnLimit.argsList, wArgs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        have hi3 : i < 3 := by dsimp [argsList, GetValidatorActivationChurnLimit.argsList] at hi; exact hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          (dsimp only [wEnv, wCpu, wRegs, argsList, GetValidatorActivationChurnLimit.argsList, wArgs, sysvArgRegs, addr]
           simp [Regs.get_set_same, Regs.get_set_ne]; rfl)
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by
        have hr : wMem.readSize .q wRsp = wMem0.readSize .q wRsp := by
          apply readSize_eq_of_agree
          intro j hj
          have h1 : (wRsp + BitVec.ofNat 64 j).toNat = 0x200008 + j := by
            change (0x200008#64 + BitVec.ofNat 64 j).toNat = _
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x200008 + j < 2 ^ 64)]
          exact wMem_nonwrite _
            (fun hw => by dsimp only [Within, wArgs, GetValidatorChurnLimit.validatorsOffset] at hw; rw [h1] at hw; omega)
            (fun hw => by dsimp only [Within, wArgs, GetValidatorChurnLimit.churnLimitQuotientOffset] at hw; rw [h1] at hw; omega)
        have hr0 : wMem0.readSize .q wRsp = ({ bytes := [] } : Mem).readSize .q wRsp := by
          apply readSize_eq_of_agree
          intro j hj
          have h1 : (wRsp + BitVec.ofNat 64 j).toNat = 0x200008 + j := by
            change (0x200008#64 + BitVec.ofNat 64 j).toNat = _
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x200008 + j < 2 ^ 64)]
          exact wMem0_outside _ (by omega) (by omega)
        change canonical (wMem.readSize .q wRsp) = true
        rw [hr, hr0]; decide
      stackApart := fun p hp => by
        have hsr := wStk_range p hp
        refine ⟨?_, ?_, ?_⟩
        · intro hc; have hcr := wCodeP_range p hc; omega
        · dsimp only [spec, GetValidatorActivationChurnLimit.spec, readable, GetValidatorChurnLimit.readable]
          rw [wPartOff, wPartCnt]
          dsimp only [Within, wArgs, toChurnArgs, GetValidatorChurnLimit.beaconStateMinBytes, GetValidatorChurnLimit.configSize]
          omega
        · dsimp only [spec, GetValidatorActivationChurnLimit.spec, writable, Within, wArgs]; omega
      dataApart := fun p hw hc => by
        dsimp only [spec, GetValidatorActivationChurnLimit.spec, writable, Within, wArgs] at hw
        have hcr := wCodeP_range p hc
        omega
      codePerm := fun _ hc => ⟨trivial, Or.inl hc⟩
      stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
      readPerm := fun _ _ => trivial
      writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }
  exact ⟨wEnv, wM, wArgs, hent, ⟨⟨⟨.minimal, wCalleePreset⟩, hadm, rfl⟩, wCalleePreset⟩⟩

end Witness

end Lantern.X86_64.lantern_get_validator_activation_churn_limit
