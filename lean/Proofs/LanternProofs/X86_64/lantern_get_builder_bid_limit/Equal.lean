import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternReference.GetBuilderBidLimit
import LanternModels.X86_64.lantern_get_pending_balance_to_withdraw_for_builderImage
import LanternModels.X86_64.lantern_get_builder_bid_limitImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.Equal
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `return_limit`,
`publicTrace`, `nonVacuity`) for `lantern_get_builder_bid_limit` (`fork` object, 107 bytes,
presets `mainnet`/`minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`),
composing `Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.equal`
across the linked `rel32` call at `+0x1d` (`+0x1e` relocation).
-/
namespace Lantern.X86_64.lantern_get_builder_bid_limit

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_builder_bid_limit
open Lantern.Reference
open Lantern.Reference.GetBuilderBidLimit
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetBuilderBidLimit.spec
private abbrev ABIEntry := Lantern.Reference.GetBuilderBidLimit.ABI.Entry
private abbrev ABISpec := Lantern.Reference.GetBuilderBidLimit.ABI.spec
abbrev argsList := Lantern.Reference.GetBuilderBidLimit.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  27 + Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0)

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 107 := by
  cases p <;> decide

private abbrev cBytes (p : Preset) : ByteArray :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.presetBytes p

private abbrev cInstrAt (p : Preset) : Nat → Option Instr :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.instrAt p

private theorem cBytes_size (p : Preset) : (cBytes p).size = 93 := by
  cases p <;> decide

private theorem cInstrAt_lt {p : Preset} {n : Nat} {i : Instr} (h : cInstrAt p n = some i) :
    n < (cBytes p).size := by
  rw [cBytes_size]
  by_cases hlt : n < 93
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [cInstrAt, Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.instrAt] at h

/-! ### Caller Instructions & Linked Image -/

private def i00 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40#64), 4⟩
private def i04 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 16#64 }) (.reg .rdi), 5⟩
private def iSaveOut : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 24#64 }) (.reg .rdx), 5⟩
private def iReadIndex : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def i09 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rsi), 4⟩
private def i0d : Instr := ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
private def i10 : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 8#64 }, 5⟩
private def i15 (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private def i1a : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def i1d : Instr := ⟨.jcc .ne 0x3f#64, 2⟩
private def i1f : Instr := ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 16#64 }), 5⟩
private def i24 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private def i2b (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset p) }), 7⟩
private def i32 : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩
private def i35 : Instr := ⟨.imulr .q .rdx (.mem { base := some .rsp }) (some 0x60#64), 5⟩
private def i3a : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .rcx, index := some .rdx, scale := .s1, disp := 0x48#64 }), 5⟩
private def i3f : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rsp, disp := 8#64 }), 5⟩
private def i44 : Instr := ⟨.jcc .ae 2#64, 2⟩
private def i46 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i48 : Instr := ⟨.mov .q (.reg .rcx) (.imm (BitVec.ofNat 64 ethToGwei)), 7⟩
private def i4f : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i51 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def i54 : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 24#64 }), 5⟩
private def iWriteLimit : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i57 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i59 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 40#64), 4⟩
private def i5d : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (disp : Val) : Nat → Option Instr
  | 0x0 => some i00
  | 0x4 => some i04
  | 0x09 => some iSaveOut
  | 0x0e => some iReadIndex
  | 0x11 => some i09
  | 0x15 => some i0d
  | 0x18 => some i10
  | 0x1d => some (i15 disp)
  | 0x22 => some i1a
  | 0x25 => some i1d
  | 0x27 => some i1f
  | 0x2c => some (i24 p)
  | 0x33 => some (i2b p)
  | 0x3a => some i32
  | 0x3d => some i35
  | 0x42 => some i3a
  | 0x47 => some i3f
  | 0x4c => some i44
  | 0x4e => some i46
  | 0x50 => some i48
  | 0x57 => some i4f
  | 0x59 => some i51
  | 0x5c => some i54
  | 0x61 => some iWriteLimit
  | 0x64 => some i57
  | 0x66 => some i59
  | 0x6a => some i5d
  | _    => none

def linkedBytes (p : Preset) (disp : Val) : ByteArray :=
  let bs := presetBytes p
  ByteArray.mk (Array.ofFn fun i : Fin 107 =>
    if i.val = 0x1e then UInt8.ofNat disp.toNat
    else if i.val = 0x1f then UInt8.ofNat (disp.toNat >>> 8)
    else if i.val = 0x20 then UInt8.ofNat (disp.toNat >>> 16)
    else if i.val = 0x21 then UInt8.ofNat (disp.toNat >>> 24)
    else bs[i.val]!)

private theorem linkedBytes_size (p : Preset) (disp : Val) : (linkedBytes p disp).size = 107 := by
  unfold linkedBytes; simp only [ByteArray.size, Array.size_ofFn]

private theorem instrAt_lt {p : Preset} {disp : Val} {n : Nat} {i : Instr}
    (h : instrAt p disp n = some i) : n < (linkedBytes p disp).size := by
  rw [linkedBytes_size]
  by_cases hlt : n < 107
  · exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

def combinedFetch (p : Preset) (disp callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp) (instrAt p disp) callerBase s with
  | some i => some i
  | none => fetchAt (cBytes p) (cInstrAt p) calleeBase s

def HasCalleePreset (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 34#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    e.calleeName calleeBase = "lantern_get_pending_balance_to_withdraw_for_builder" ∧
    canonical calleeBase = true ∧
    (∀ q, (q - calleeBase).toNat < (cBytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes p).size)) ∧
    e.fetch = combinedFetch p disp e.base calleeBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes p disp) e.base mem ∧
      bytesLoaded (cBytes p) calleeBase mem)

def fixEnv (e : Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

abbrev nonintegerState :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.nonintegerState

/-- The relocated call instruction is part of the public executable configuration. -/
def linkedCallInstruction (e : Env) : Option Instr :=
  e.fetch { e.cpu with rip := e.base + 29#64 }

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine ABISpec argsList fixEnv
  { base with
    admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset
    returned := fun e f => base.returned e f ∧ nonintegerState f = nonintegerState e.cpu
    samePublic := fun e₁ e₂ => base.samePublic e₁ e₂ ∧ linkedCallInstruction e₁ = linkedCallInstruction e₂ }

/-! ### Fetch, Trace, Arithmetic & Step Helpers -/

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem fetchAt_caller_agree (p : Preset) (disp base calleeBase : Val) (s : Cpu) (i : Instr)
    (hf : fetchAt (linkedBytes p disp) (instrAt p disp) base s = some i) :
    combinedFetch p disp base calleeBase s = some i := by
  simp [combinedFetch, hf]

private theorem fetchAt_callee_agree (p : Preset) (disp base calleeBase : Val)
    (hdisj : ∀ q, (q - base).toNat < 107 → ¬((q - calleeBase).toNat < (cBytes p).size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt (cBytes p) (cInstrAt p) calleeBase s = some i) :
    combinedFetch p disp base calleeBase s = some i := by
  have hc : (s.rip - calleeBase).toNat < (cBytes p).size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : cInstrAt p (s.rip - calleeBase).toNat with
    | none => simp only [hi] at hf; cases hf
    | some ins => exact cInstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes p disp).size) := by
    rw [linkedBytes_size]
    exact fun h => hdisj s.rip h hc
  have hcallerNone : fetchAt (linkedBytes p disp) (instrAt p disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt p disp (s.rip - base).toNat with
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

private theorem closes_ret {d : Nat} {p : Val × Instr} {rest : List (Val × Instr)}
    (hr : isReturn p.2 = true) : closes (d + 1) (p :: rest) = closes d rest := by
  simp [closes, hr]

private theorem closes_call {d : Nat} {p : Val × Instr} {rest : List (Val × Instr)}
    (hr : isReturn p.2 = false) (hc : isCall p.2 = true) :
    closes d (p :: rest) = closes (d + 1) rest := by
  simp [closes, hr, hc]

private theorem closes_other {d : Nat} {p : Val × Instr} {rest : List (Val × Instr)}
    (hr : isReturn p.2 = false) (hc : isCall p.2 = false) :
    closes d (p :: rest) = closes d rest := by
  simp [closes, hr, hc]

private theorem closes_call_compose {tPre tC tPost : List (Val × Instr)} {pCall : Val × Instr}
    (hpre : ∀ x ∈ tPre, isCall x.2 = false ∧ isReturn x.2 = false)
    (hcall : isCall pCall.2 = true)
    (hret : isReturn pCall.2 = false)
    (hclC : closes 0 tC = true)
    (hclPost : closes 0 tPost = true) :
    closes 0 (tPre ++ pCall :: (tC ++ tPost)) = true := by
  induction tPre with
  | nil =>
    simp only [List.nil_append, closes, hret, hcall, ↓reduceIte]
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
            rw [closes_ret hyr] at h
            rw [List.cons_append, closes_ret hyr]
            exact ih d' t2 h
        · have hyr' : isReturn y.2 = false := Bool.eq_false_iff.mpr hyr
          by_cases hyc : isCall y.2 = true
          · rw [closes_call hyr' hyc] at h
            rw [List.cons_append, closes_call hyr' hyc]
            exact ih (d + 1) t2 h
          · have hyc' : isCall y.2 = false := Bool.eq_false_iff.mpr hyc
            rw [closes_other hyr' hyc'] at h
            rw [List.cons_append, closes_other hyr' hyc']
            exact ih d t2 h
    rw [hcomp 0 tC tPost hclC]
    exact hclPost
  | cons x xs ih =>
    have hx := hpre x (List.mem_cons_self ..)
    rw [List.cons_append, closes_prefix_noncall_nonret hx.1 hx.2]
    exact ih (fun y hy => hpre y (List.mem_cons_of_mem _ hy))

private theorem val_sub_toNat_lt {a : Val} {n : Nat} (hge : n ≤ a.toNat) (hle : n < 2 ^ 64) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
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
  rw [val_sub_toNat_lt hge (by decide)]; omega

private theorem val_sub_48_stackFits (rsp : Val) (hge : 48 ≤ rsp.toNat) (hle : rsp.toNat + 8 ≤ 2 ^ 64) :
    8 ≤ (rsp - 48#64).toNat + 8 ∧ (rsp - 48#64).toNat + 8 ≤ 2 ^ 64 := by
  rw [val_sub_toNat_lt hge (by decide)]; omega

private theorem stack_sub_caller (rsp : Val)
    (p : Lantern.Reference.Address) (hp : (p - (rsp - 48#64 + 8 - 8#64)).toNat < 8) :
    (p - (rsp + 8 - 56#64)).toNat < 56 := by
  have h1 : rsp - 48#64 + 8 - 8#64 = rsp - 48#64 := by bv_omega
  have h2 : rsp + 8 - 56#64 = rsp - 48#64 := by bv_omega
  rw [h1] at hp; rw [h2]; omega

private theorem slot_in_caller_stack (rsp : Val) (hrsp : 48 ≤ rsp.toNat) (off : Nat) (hoff : off + 8 ≤ 56)
    (p : Lantern.Reference.Address) (hp : Within (rsp.toNat - 48 + off) 8 p) :
    (p - (rsp + 8 - 56#64)).toNat < 56 := by
  have h2 : (rsp + 8 - 56#64) = rsp - 48#64 := by bv_omega
  rw [h2]
  unfold Within at hp
  have hsub : (rsp - 48#64).toNat = rsp.toNat - 48 := val_sub_toNat_lt hrsp (by decide)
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

private theorem writeN_q_unchanged (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8)
    (q : Val) (hq : ¬Within p.toNat 8 q) :
    (mem.writeN p v 8).read q = mem.read q := by
  have hp : p = addr p.toNat := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [hp]
  exact writeSize_q_unchanged mem p.toNat v hfit q hq

private theorem readSize_q_writeN_self (mem : Mem) (p v : Val) (hfit : Fits p.toNat 8) :
    (mem.writeN p v 8).readSize .q p = v := by
  have hp : p = addr p.toNat := by simp [addr, BitVec.ofNat_toNat]
  rw [hp, readSize_q_eq_ofNat_u64At _ _ p.toNat (fun _ => rfl) hfit]
  change BitVec.ofNat 64 (readLE (mem.writeN (addr p.toNat) v 8).read p.toNat 8) = _
  rw [readLE_write8 mem p.toNat v hfit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem apart_of_not_both_within {a na b nb : Nat}
    (ha : Fits a na) (_hb : Fits b nb) (hna : 0 < na) (hnb : 0 < nb)
    (hdisj : ∀ p, Within a na p → ¬Within b nb p) :
    Apart a na b nb := by
  refine Classical.byContradiction (fun hnot => ?_)
  unfold Apart at hnot
  have h1 : b < a + na := by omega
  have h2 : a < b + nb := by omega
  let m := max a b
  have hm_a : a ≤ m := Nat.le_max_left a b
  have hm_b : b ≤ m := Nat.le_max_right a b
  have hm_na : m < a + na := by omega
  have hm_nb : m < b + nb := by omega
  have hm_lt : m < 2 ^ 64 := by unfold Fits at ha; omega
  have hwA : Within a na (addr m) := by
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]; exact ⟨hm_a, hm_na⟩
  have hwB : Within b nb (addr m) := by
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]; exact ⟨hm_b, hm_nb⟩
  exact hdisj (addr m) hwA hwB

private theorem apart_zero_of_mod8 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) : Apart a 8 b 0 := by
  unfold Apart; omega

private theorem callee_saved_ne_rax {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rax := by
  intro h; subst h; simp [sysvCalleeSaved] at hg
private theorem callee_saved_ne_rcx {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rcx := by
  intro h; subst h; simp [sysvCalleeSaved] at hg
private theorem callee_saved_ne_rdx {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rdx := by
  intro h; subst h; simp [sysvCalleeSaved] at hg
private theorem callee_saved_ne_rsi {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsi := by
  intro h; subst h; simp [sysvCalleeSaved] at hg
private theorem callee_saved_ne_rdi {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rdi := by
  intro h; subst h; simp [sysvCalleeSaved] at hg
private theorem callee_saved_ne_r8 {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .r8 := by
  intro h; subst h; simp [sysvCalleeSaved] at hg
private theorem callee_saved_ne_rsp {g : GPR} (hg : g ∈ sysvCalleeSaved) : g ≠ .rsp := by
  intro h; subst h; simp [sysvCalleeSaved] at hg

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
    let s' := X86.step i00 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_sub_reg_imm .q .rsp 40#64 (len := 4) hlive
  dsimp only [i00]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.sub, Flags.fromResult], ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ .rsp g hg.symm]

private theorem step_add_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i59 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i59 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rsp) 40#64 s.flags)).setReg .q .rsp
        (Flags.addResult .q (s.getReg .q .rsp) 40#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i59, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, by simp [Flags.add, Flags.fromResult], ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, regs_set_ne _ .rsp g hg.symm]

private theorem step_mov_mem_reg_q (ea : Ea) (r : GPR) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hea : ea.lock = false := by rfl) :
    X86.step ⟨.mov .q (.mem ea) (.reg r), len⟩ s =
      (s.writeMem .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have h := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hea
  simpa [Cpu.writeMem, Cpu.setRip, getReg_q] using h

private theorem step_mov_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hea : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hea
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private theorem step_mov_reg_reg_q (r r' : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r' ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_reg .q r r' (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, getReg_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private theorem step_mov_reg_imm_q (r : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = v ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .q r v (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private theorem step_lea_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hea : ea.lock = false := by rfl) (hseg : ea.seg = none := by rfl) :
    let s' := X86.step ⟨.lea .q r ea, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = ea.addr s (s.rip + BitVec.ofNat 64 len) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q r ea (s := s) (len := len) (by simp [Live, hlive]) hea
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Ea.addr, hseg]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private theorem c_step_mov_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hl : ea.lock = false := by rfl) :
    X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hl
  simpa [Cpu.readMem, Value.writeView_q] using h

private theorem step_call_rel_q (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (i15 disp) s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsp - 8#64) (s.rip + 5#64) 8 ∧
    s'.rip = s.rip + 5#64 + disp ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i15 disp) s =
      ((s.writeMem .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)).setReg .q .rsp
        (s.regs.get .rsp - 8#64)).setRip (s.rip + 5#64 + disp) := by
    simp [X86.step, hstop, i15, Cpu.push, Size.bytes, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Value.writeView_q]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, Cpu.writeMem, regs_set_ne _ .rsp g hg.symm]

private theorem step_test_self (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_test_reg_reg .q r r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Flags.logic, Flags.fromResult, Value.isZero, getReg_q, trunc_q]
  have hand : s.regs.get r &&& s.regs.get r = s.regs.get r := BitVec.and_self
  rw [hand]
  by_cases h0 : s.regs.get r = 0#64 <;> simp [h0]

private theorem step_add_reg_reg_q (r r' : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q r r' (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.add, Flags.fromResult], ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private theorem step_imulr_mem_rsp (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i35 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = (Value.imulPair .q (s.mem.readSize .q (s.regs.get .rsp)) 0x60#64).1 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .rdx (.mem { base := some .rsp }) (some 0x60#64) (len := 5) hlive rfl rfl
  dsimp only [i35]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.mulFlags], ?_, ?_⟩
  · simp [Cpu.readOperand, Ea.addr, Ea.offset, Cpu.readMem, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem imulPair_q_of_small (k c : Nat) (hk : k < 2 ^ 63) (hc : c < 2 ^ 63) :
    (Value.imulPair .q (BitVec.ofNat 64 k) (BitVec.ofNat 64 c)).1 = BitVec.ofNat 64 (k * c) := by
  have hklt : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hclt : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmk : Value.msb .q (BitVec.ofNat 64 k) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hklt]
    exact Nat.testBit_lt_two_pow hk
  have hmc : Value.msb .q (BitVec.ofNat 64 c) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hclt]
    exact Nat.testBit_lt_two_pow hc
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits, Bool.false_eq_true,
    ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem step_sub_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hea : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.bin .sub .q (.reg r) (.mem ea), len⟩ s
    let srcVal := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get r).toNat < srcVal.toNat) ∧
    s'.regs.get r = s.regs.get r - srcVal ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .sub .q (.reg r) (.mem ea), len⟩ s =
      ((s.setFlags (Flags.sub .q (s.getReg .q r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags)).setReg .q r
        (Flags.subResult .q (s.getReg .q r)
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hea, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, by simp [Flags.sub, Flags.fromResult], ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  · simp [Cpu.setRip, Cpu.setReg, Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, regs_set_ne _ r g hg.symm]

private theorem step_xor_d_self (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r))
        s.undefBit.1 s.flags)).setReg .d r
        (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r))).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ r g hg.symm]

private theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step i51 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0; apply hrcx; apply BitVec.eq_of_toNat_eq; simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i51 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, i51, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_ret_q (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i5d s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i5d s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, i5d, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_jcc_q (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (hlive : s.ms = none)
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
    simp only [hccf]
    have heq : X86.step ⟨.jcc cc disp, len⟩ s = s.setRip (s.rip + BitVec.ofNat 64 len) := by
      simp [X86.step, hstop, hccf, Cpu.setRip]
    rw [heq]; exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem list_split_last {α : Type} : ∀ (l : List α) (hne : l ≠ []),
    l = l.dropLast ++ [l.getLast hne]
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: y :: rest, _ => by
    simpa [List.dropLast, List.getLast] using list_split_last (y :: rest) (by simp)

private theorem list_getLast_congr {α : Type} {a b : List α} (hab : a = b) {ha : a ≠ []} {hb : b ≠ []} :
    a.getLast ha = b.getLast hb := by
  subst hab; rfl

private theorem list_getLast_append_ne {α : Type} (l1 l2 : List α) (hne : l2 ≠ []) :
    (l1 ++ l2).getLast (by simp [hne]) = l2.getLast hne :=
  List.getLast_append_of_ne_nil (h₁ := by simp [hne]) hne

private theorem step_ret_live_or_rip (s : Cpu) (hlive : s.ms = none) :
    (X86.step i5d s).ms = none ∨ (X86.step i5d s).rip = s.rip := by
  by_cases hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  · left; exact (step_ret_q s hlive hc).1
  · right
    have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
    have hrc : s.readMem .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := rfl
    have hli : Op.ret.lockIllegal = false := by decide
    dsimp only [i5d, X86.step]
    simp only [hstop, hrc, hli]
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

private theorem bv_sub48_add8 (x : Val) : (x - 48#64) + 8#64 = x - 40#64 := by bv_omega
private theorem bv_sub40_add8 (x : Val) : (x - 40#64) + 8#64 = x - 32#64 := by bv_omega
private theorem bv_sub40_sub8 (x : Val) : (x - 40#64) - 8#64 = x - 48#64 := by bv_omega
private theorem bv_sub40_add16 (x : Val) : (x - 40#64) + 16#64 = x - 24#64 := by bv_omega
private theorem bv_add_disp (b c : Val) : b + 0x1d#64 + 5#64 + (c - (b + 34#64)) = c := by bv_omega

private theorem within_of_sub_lt8 {base : Val} {baseNat : Nat}
    (hba : base = addr baseNat) (hfit : Fits baseNat 8) {p : Val}
    (hlt : (p - base).toNat < 8) : Within baseNat 8 p := by
  have hsub : p = base + (p - base) := by bv_omega
  have hbn : base.toNat = baseNat := by
    rw [hba, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  have hp' : p.toNat = (base + (p - base)).toNat := congrArg BitVec.toNat hsub
  have hpn : p.toNat = baseNat + (p - base).toNat := by
    rw [hp', BitVec.toNat_add, hbn, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  unfold Within; omega
private theorem bv_sub48_add8_sub8 (x : Val) : x - 48#64 + 8 - 8#64 = x - 48#64 := by bv_omega
private theorem bv_sub_40_add_40 (x : Val) : (x - 40#64) + 40#64 = x := by bv_omega
private theorem bv_add8_sub56 (x : Val) : x + 8 - BitVec.ofNat 64 56 = x - 48#64 := by bv_omega
private theorem bv_add8_sub48 (x : Val) : x + 8 - (x - 48#64) = 56#64 := by bv_omega
private theorem bv_add8_sub40 (x : Val) : x + 8 - (x - 40#64) = 48#64 := by bv_omega
private theorem bv_add8_sub_self (x : Val) : x + 8 - x = 8#64 := by bv_omega

private theorem bv_ofNat_sub_of_le {x y : Nat} (hle : y ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]; exact hle),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem hstack_addr_lt (rsp0 : Val) (hrsp_ge : 48 ≤ rsp0.toNat) (hrsp_le : rsp0.toNat + 8 ≤ 2 ^ 64)
    (w : Bool) (b : Val) (hb_ge : rsp0.toNat - 48 ≤ b.toNat) (hb_le : b.toNat + 8 ≤ rsp0.toNat + 8)
    (e : Env) (hbound : e.bound = 56) (hrsp_eq : e.cpu.regs.get .rsp = rsp0) :
    ∀ p ∈ DataAccess.addresses ⟨w, b, 8⟩, stack e p := by
  intro p hp
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩
  unfold stack stackLow; rw [hbound, hrsp_eq, bv_add8_sub56]
  have h48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := val_sub_toNat_lt hrsp_ge (by omega)
  have hadd : (b + BitVec.ofNat 64 k).toNat = b.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, h48, hadd]; omega

private theorem cc_e_of_zf (f : Flags) : Cc.eval .e f = f.zf := rfl
private theorem cc_ne_of_zf (f : Flags) : Cc.eval .ne f = !f.zf := rfl
private theorem cc_b_of_cf (f : Flags) : Cc.eval .b f = f.cf := rfl
private theorem cc_ae_of_cf (f : Flags) : Cc.eval .ae f = !f.cf := rfl

/-! ### Callee Trace Characterization (`lantern_get_pending_balance_to_withdraw_for_builder`) -/

private abbrev CArgs := Lantern.Reference.GetPendingBalanceToWithdrawForBuilder.Args
private abbrev CMemory := Lantern.Reference.Memory

private def ci0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private def ci1 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset p) }), 7⟩
private def ci2 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsOffset p) }), 7⟩
private def ci3 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def ci4 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def ci5 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def ci6 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private def ci7 : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x20#64 }), 4⟩
private def ci8 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private def ci9 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 0x18#64 }), 4⟩
private def ci10 : Instr := ⟨.jcc .b 0x30#64, 2⟩
private def ci11 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 withdrawalMemBytes)), 4⟩
private def ci12 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def ci13 : Instr := ⟨.jmp (.rel 0xffffffffffffffe6#64), 2⟩
private def ci14 (p : Preset) : Instr :=
  ⟨.lea .q .r8 { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingPaymentsOffset p) }, 7⟩
private def ci15 (p : Preset) : Instr :=
  ⟨.mov .d (.reg .rcx) (.imm (BitVec.ofNat 64 (paymentsCount p))), 5⟩
private def ci16 : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x28#64 }), 4⟩
private def ci17 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private def ci18 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 0x20#64 }), 4⟩
private def ci19 : Instr := ⟨.jcc .b 0x0f#64, 2⟩
private def ci20 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 paymentMemBytes)), 4⟩
private def ci21 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def ci22 : Instr := ⟨.jcc .ne 0xffffffffffffffeb#64, 2⟩
private def ci23 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def ci24 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def ciRet : Instr := ⟨.ret, 1⟩
private def ci26 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩

private theorem cInstrAt_matches (p : Preset) :
    cInstrAt p 0x00 = some ci0 ∧
    cInstrAt p 0x03 = some (ci1 p) ∧
    cInstrAt p 0x0a = some (ci2 p) ∧
    cInstrAt p 0x11 = some ci3 ∧
    cInstrAt p 0x14 = some ci4 ∧
    cInstrAt p 0x16 = some ci5 ∧
    cInstrAt p 0x19 = some ci6 ∧
    cInstrAt p 0x1b = some ci7 ∧
    cInstrAt p 0x1f = some ci8 ∧
    cInstrAt p 0x21 = some ci9 ∧
    cInstrAt p 0x25 = some ci10 ∧
    cInstrAt p 0x27 = some ci11 ∧
    cInstrAt p 0x2b = some ci12 ∧
    cInstrAt p 0x2e = some ci13 ∧
    cInstrAt p 0x30 = some (ci14 p) ∧
    cInstrAt p 0x37 = some (ci15 p) ∧
    cInstrAt p 0x3c = some ci16 ∧
    cInstrAt p 0x40 = some ci17 ∧
    cInstrAt p 0x42 = some ci18 ∧
    cInstrAt p 0x46 = some ci19 ∧
    cInstrAt p 0x48 = some ci20 ∧
    cInstrAt p 0x4c = some ci21 ∧
    cInstrAt p 0x4f = some ci22 ∧
    cInstrAt p 0x51 = some ci23 ∧
    cInstrAt p 0x54 = some ci24 ∧
    cInstrAt p 0x56 = some ciRet ∧
    cInstrAt p 0x57 = some ci26 ∧
    cInstrAt p 0x5c = some ciRet := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem c_step_mov_reg_imm_d (r : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = (v &&& 0xffffffff#64) ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d r v (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Value.writeView, Value.trunc, Size.mask, regs_set_same]; rw [BitVec.and_assoc, BitVec.and_self]; exact congrArg (v &&& ·) (by decide)
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private theorem c_step_cmp_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hea : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get r = rhs) ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      (s.setFlags (Flags.sub .q (s.getReg .q r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hea, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem]
  rw [heq]
  refine ⟨hlive, rfl, rfl, by simp [Flags.sub, Flags.fromResult], ?_, fun _ => rfl⟩
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, getReg_q, trunc_q]
  by_cases h : s.regs.get r = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
  · simp [h]
  · have hne : s.regs.get r - s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ≠ 0#64 := by
      intro h0; exact h (by bv_omega)
    simp [h, hne]

private theorem c_step_add_reg_mem_q (r : GPR) (ea : Ea) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hea : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.mem ea), len⟩ s
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + rhs ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get r).toNat + rhs.toNat) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg r) (.mem ea), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q r)
        (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags)).setReg .q r
        (Flags.addResult .q (s.getReg .q r)
          (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, hea, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, by simp [Flags.add, Flags.fromResult], ?_, ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView_q, Flags.addResult, getReg_q]
  · simp [Flags.add, Flags.addCF, uval_q, getReg_q]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, regs_set_ne _ r g hg.symm]

private theorem c_step_add_reg_imm_q (r : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + v ∧ (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s =
      ((s.setFlags (Flags.add .q (s.getReg .q r) v s.flags)).setReg .q r
        (Flags.addResult .q (s.getReg .q r) v)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, by simp [Flags.add, Flags.fromResult], ?_, ?_⟩
  · simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; simp [Cpu.setRip, Cpu.setReg, Cpu.setFlags, regs_set_ne _ r g hg.symm]

private theorem c_step_dec_reg_q (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .dec .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - 1#64 ∧
    s'.flags.zf = decide (s.regs.get r - 1#64 = 0#64) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_dec_reg .q r (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.dec, Flags.fromResult], ?_, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · simp only [Flags.dec, Flags.fromResult, Value.isZero, Flags.subResult, getReg_q]
    by_cases h0 : s.regs.get r - 1#64 = 0#64 <;> simp [h0]
  · intro g hg; simp [regs_set_ne _ r g hg.symm]

private def cLoop1Instrs (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → List Instr
  | _, _, 0 => [ci5, ci6]
  | acc, idx, rem + 1 =>
    if GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      if acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64 then
        [ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13] ++
          cLoop1Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem
      else
        [ci5, ci6, ci7, ci8, ci9, ci10]
    else
      [ci5, ci6, ci7, ci8, ci11, ci12, ci13] ++ cLoop1Instrs m ca acc (idx + 1) rem

private def cLoop2Instrs (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → List Instr
  | acc, idx, 0 =>
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      if acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 then
        [ci16, ci17, ci18, ci19, ci20, ci21, ci22]
      else
        [ci16, ci17, ci18, ci19]
    else
      [ci16, ci17, ci20, ci21, ci22]
  | acc, idx, rem' + 1 =>
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      if acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 then
        [ci16, ci17, ci18, ci19, ci20, ci21, ci22] ++
          cLoop2Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem'
      else
        [ci16, ci17, ci18, ci19]
    else
      [ci16, ci17, ci20, ci21, ci22] ++ cLoop2Instrs m ca acc (idx + 1) rem'

private def cMidAndLoop2Instrs (m : CMemory) (ca : CArgs) : List Instr :=
  match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
  | some acc1 =>
    [ci14 ca.preset, ci15 ca.preset] ++
      cLoop2Instrs m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1)
  | none => []

private def cTailInstrs (m : CMemory) (ca : CArgs) : List Instr :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
  | some _ => [ci23, ci24, ciRet]
  | none => [ci26, ciRet]

private def cFullInstrs (m : CMemory) (ca : CArgs) : List Instr :=
  [ci0, ci1 ca.preset, ci2 ca.preset, ci3, ci4] ++
    cLoop1Instrs m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ++
    cMidAndLoop2Instrs m ca ++
    cTailInstrs m ca

private def cLoop1Accesses (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩
    if GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      let rdAmt : DataAccess :=
        ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset), 8⟩
      if acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64 then
        rdIdx :: rdAmt ::
          cLoop1Accesses m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem
      else [rdIdx, rdAmt]
    else rdIdx :: cLoop1Accesses m ca acc (idx + 1) rem

private def cLoop2Accesses (m : CMemory) (ca : CArgs) : Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      [rdIdx, ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩]
    else [rdIdx]
  | acc, idx, rem' + 1 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩
    if GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca then
      let rdAmt : DataAccess :=
        ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
          GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩
      if acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 then
        rdIdx :: rdAmt ::
          cLoop2Accesses m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem'
      else [rdIdx, rdAmt]
    else rdIdx :: cLoop2Accesses m ca acc (idx + 1) rem'

private def cMidAndLoop2Accesses (m : CMemory) (ca : CArgs) : List DataAccess :=
  match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
  | some acc1 =>
    cLoop2Accesses m ca acc1 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1)
  | none => []

private def cTailAccesses (m : CMemory) (ca : CArgs) (rsp : Val) : List DataAccess :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
  | some _ => [⟨true, addr ca.out, 8⟩, ⟨false, rsp, 8⟩]
  | none => [⟨false, rsp, 8⟩]

private def cFullAccesses (m : CMemory) (ca : CArgs) (rsp : Val) : List DataAccess :=
  [⟨false, addr ca.builderIndex, 8⟩,
   ⟨false, addr (ca.state + builderPendingWithdrawalsCountOffset ca.preset), 8⟩,
   ⟨false, addr (ca.state + builderPendingWithdrawalsOffset ca.preset), 8⟩] ++
  cLoop1Accesses m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ++
  cMidAndLoop2Accesses m ca ++
  cTailAccesses m ca rsp

private theorem accessList_append (a b : List (Cpu × Instr)) :
    accessList (a ++ b) = accessList a ++ accessList b := by
  simp [accessList, List.flatMap_append]

private theorem c_tail_trace {cFetch : Cpu → Option Instr}
    {m : CMemory} {ca : CArgs} {calleeBase : Val} {s : Cpu}
    (hfetch : cFetch = fetchAt (cBytes ca.preset) (cInstrAt ca.preset) calleeBase)
    (hload0 : bytesLoaded (cBytes ca.preset) calleeBase s.mem)
    (hsz : (cBytes ca.preset).size = 93)
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ k < 93, ¬Within ca.out 8 (calleeBase + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within ca.out 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = addr ca.out)
    (hout : match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
      | some tot => s.rip = calleeBase + 0x51#64 ∧ s.regs.get .rax = BitVec.ofNat 64 tot
      | none => s.rip = calleeBase + 0x57#64) :
    ∃ f tr, Run cFetch s tr f ∧ closes 0 tr = true ∧
      tr.map Prod.snd = cTailInstrs m ca ∧
      accessList (observe s (cTailInstrs m ca)) = cTailAccesses m ca (s.regs.get .rsp) ∧
      (∀ x ∈ observe s (cTailInstrs m ca), isCall x.2 = false) ∧
      (∀ x ∈ observe s (cTailInstrs m ca), x.1.regs.get .rsp = s.regs.get .rsp) := by
  have hm := cInstrAt_matches ca.preset
  cases hpo : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca with
  | some tot =>
    rw [hpo] at hout
    have hrip : s.rip = calleeBase + 0x51#64 := hout.1
    have hf23 : cFetch s = some ci23 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0x51 ci23
        hload0 hrip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci23]; omega)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci23 s := ⟨_, rfl⟩
    have hs1 : s1 = { s with
        mem := s.mem.writeN (addr ca.out) (s.regs.get .rax) 8,
        rip := calleeBase + 0x54#64 } := by
      rw [hs1_raw]; dsimp only [ci23]
      rw [step_mov_mem_reg_q { base := some .rdx } .rax 3 s hlive rfl]
      have hea : Ea.addr { base := some .rdx } s (s.rip + BitVec.ofNat 64 3) = addr ca.out := by
        simp [Ea.addr, Ea.offset, hrdx]
      have h54 : s.rip + BitVec.ofNat 64 3 = calleeBase + 0x54#64 := by
        rw [hrip, BitVec.add_assoc]; congr 1
      rw [hea, h54]; rfl
    have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
    have hs1_rip : s1.rip = calleeBase + 0x54#64 := by rw [hs1]
    have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by
      rw [hs1]; dsimp only
      apply bytesLoaded_of_agree hload0
      intro k
      apply writeN_q_unchanged s.mem (addr ca.out) (s.regs.get .rax)
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]; exact hfit_out)
      intro hw
      have hk' : k.val < 93 := hsz ▸ k.isLt
      exact hdisjOut k.val hk' (by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)] at hw
        exact hw)
    have hf24 : cFetch s1 = some ci24 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 0x54 ci24
        hs1_load hs1_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci24]; omega)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci24 s1 := ⟨_, rfl⟩
    have hst2 := step_xor_d_self .rax 2 s1 hs1_live
    have hs2_raw' := hs2_raw; dsimp only [ci24] at hs2_raw'; rw [← hs2_raw'] at hst2
    rcases hst2 with ⟨hs2_live, hs2_mem, hs2_rip', _, _, hs2_oth⟩
    have hs2_rip : s2.rip = calleeBase + 0x56#64 := by
      rw [hs2_rip', hs1_rip, BitVec.add_assoc]; congr 1
    have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hs1_load
    have hfRet : cFetch s2 = some ciRet := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x56 ciRet
        hs2_load hs2_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ciRet]; omega)
    have hs2_rsp : s2.regs.get .rsp = s.regs.get .rsp := by
      rw [hs2_oth .rsp (by decide), hs1]
    have hcan2 : canonical (s2.mem.readSize .q (s2.regs.get .rsp)) = true := by
      rw [hs2_mem, hs2_rsp, hs1]; dsimp only
      have hag : ∀ j < 8, (s.mem.writeN (addr ca.out) (s.regs.get .rax) 8).read (s.regs.get .rsp + BitVec.ofNat 64 j) =
          s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj
        exact writeN_q_unchanged s.mem (addr ca.out) (s.regs.get .rax)
          (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]; exact hfit_out) _
          (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_out; omega)]
              exact hdisjStack j hj)
      rw [readSize_eq_of_agree hag]
      exact hcanonRet
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step ciRet s2 := ⟨_, rfl⟩
    let tr : List (Val × Instr) := [(s.rip, ci23), (s1.rip, ci24), (s2.rip, ciRet)]
    refine ⟨s3, tr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact .step hlive hf23 (hs1_raw ▸ .step hs1_live hf24 (hs2_raw ▸ .step hs2_live hfRet (hs3_raw ▸ .nil s3)))
    · simp [tr, closes, isReturn, isCall, ci23, ci24, ciRet]
    · simp [tr, cTailInstrs, hpo]
    · simp only [cTailInstrs, hpo, cTailAccesses, observe, ← hs1_raw, ← hs2_raw,
        accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf, dataAccesses, operandAccess]
      have ha23 : Ea.addr { base := some .rdx } s (s.rip + BitVec.ofNat 64 ci23.len) = addr ca.out := by
        simp [Ea.addr, Ea.offset, hrdx]
      have haRet : s2.regs.get .rsp = s.regs.get .rsp := hs2_rsp
      simp [ci23, ci24, ciRet]
      exact ⟨ha23, haRet⟩
    · intro x hx
      simp only [cTailInstrs, hpo, observe, ← hs1_raw, ← hs2_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [isCall, ci23, ci24, ciRet]
    · intro x hx
      simp only [cTailInstrs, hpo, observe, ← hs1_raw, ← hs2_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · rw [hs1]
      · exact hs2_rsp
  | none =>
    rw [hpo] at hout
    have hrip : s.rip = calleeBase + 0x57#64 := hout
    have hf26 : cFetch s = some ci26 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0x57 ci26
        hload0 hrip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci26]; omega)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci26 s := ⟨_, rfl⟩
    have hst1 := c_step_mov_reg_imm_d .rax 4#64 5 s hlive
    have hs1_raw' := hs1_raw; dsimp only [ci26] at hs1_raw'; rw [← hs1_raw'] at hst1
    rcases hst1 with ⟨hs1_live, hs1_mem, hs1_rip', _, _, hs1_oth⟩
    have hs1_rip : s1.rip = calleeBase + 0x5c#64 := by
      rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by rw [hs1_mem]; exact hload0
    have hfRet : cFetch s1 = some ciRet := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 0x5c ciRet
        hs1_load hs1_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by dsimp [ciRet]; omega)
    have hs1_rsp : s1.regs.get .rsp = s.regs.get .rsp := hs1_oth .rsp (by decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ciRet s1 := ⟨_, rfl⟩
    let tr : List (Val × Instr) := [(s.rip, ci26), (s1.rip, ciRet)]
    refine ⟨s2, tr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact .step hlive hf26 (hs1_raw ▸ .step hs1_live hfRet (hs2_raw ▸ .nil s2))
    · simp [tr, closes, isReturn, isCall, ci26, ciRet]
    · simp [tr, cTailInstrs, hpo]
    · simp only [cTailInstrs, hpo, cTailAccesses, observe, ← hs1_raw,
        accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, accessOf, dataAccesses, operandAccess]
      simp [ci26, ciRet, hs1_rsp]
    · intro x hx
      simp only [cTailInstrs, hpo, observe, ← hs1_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [isCall, ci26, ciRet]
    · intro x hx
      simp only [cTailInstrs, hpo, observe, ← hs1_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact hs1_rsp

private theorem c_loop2_trace {cFetch : Cpu → Option Instr}
    {m : CMemory} {ca : CArgs} {calleeBase : Val} {mem0 : Mem} {rsp0 : Val}
    (hfetch : cFetch = fetchAt (cBytes ca.preset) (cInstrAt ca.preset) calleeBase)
    (hload0 : bytesLoaded (cBytes ca.preset) calleeBase mem0)
    (hsz : (cBytes ca.preset).size = 93)
    (hfit_st : Fits ca.state (beaconStateMinBytes ca.preset))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ k < 93, ¬Within ca.out 8 (calleeBase + BitVec.ofNat 64 k))
    (hdisjStack0 : ∀ j < 8, ¬Within ca.out 8 (rsp0 + BitVec.ofNat 64 j))
    (hcanonRet : canonical (mem0.readSize .q rsp0) = true)
    (hmem_fixed : ∀ p, Within ca.state (beaconStateMinBytes ca.preset) p → mem0.read p = m p) :
    ∀ rem idx acc (s : Cpu),
      idx + rem + 1 = GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      acc < 2 ^ 64 →
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc idx (rem + 1) =
        GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca →
      s.ms = none →
      s.mem = mem0 →
      s.rip = calleeBase + 0x3c#64 →
      s.regs.get .rsp = rsp0 →
      s.regs.get .rdi = addr ca.state →
      s.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
      s.regs.get .rdx = addr ca.out →
      s.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) →
      s.regs.get .rcx = BitVec.ofNat 64 (rem + 1) →
      s.regs.get .rax = BitVec.ofNat 64 acc →
      ∃ f tr, Run cFetch s tr f ∧ closes 0 tr = true ∧
        tr.map Prod.snd =
          cLoop2Instrs m ca acc idx rem ++ cTailInstrs m ca ∧
        accessList (observe s (cLoop2Instrs m ca acc idx rem ++ cTailInstrs m ca)) =
          cLoop2Accesses m ca acc idx rem ++ cTailAccesses m ca rsp0 ∧
        (∀ x ∈ observe s (cLoop2Instrs m ca acc idx rem ++ cTailInstrs m ca), isCall x.2 = false) ∧
        (∀ x ∈ observe s (cLoop2Instrs m ca acc idx rem ++ cTailInstrs m ca), x.1.regs.get .rsp = rsp0) := by
  have hm := cInstrAt_matches ca.preset
  have hpay_bounds : ∀ k, k < GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset →
      Fits (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca k +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) 8 ∧
      Fits (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca k +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) 8 ∧
      (∀ j < 8, mem0.read (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca k +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset + j)) =
          m (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca k +
            GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset + j))) ∧
      (∀ j < 8, mem0.read (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca k +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset + j)) =
          m (addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca k +
            GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset + j))) := by
    intro k hk
    have hle : GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset ca.preset +
        GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * k +
        GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset + 8 ≤
          beaconStateMinBytes ca.preset ∧
        GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset ca.preset +
        GetPendingBalanceToWithdrawForBuilder.paymentMemBytes * k +
        GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset + 8 ≤
          beaconStateMinBytes ca.preset := by
      rcases hpr : ca.preset with _ | _ <;>
        simp only [hpr, GetPendingBalanceToWithdrawForBuilder.paymentsCount,
          GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset,
          GetPendingBalanceToWithdrawForBuilder.paymentMemBytes,
          GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset,
          GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset,
          beaconStateMinBytes, GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes,
          GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset,
          GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hk ⊢ <;> omega
    unfold Fits at hfit_st ⊢
    unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr
    refine ⟨by omega, by omega, fun j hj => hmem_fixed _ ?_, fun j hj => hmem_fixed _ ?_⟩
    · unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
    · unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; omega
  intro rem
  induction rem with
  | zero =>
    intro idx acc s hsum hacc hpo_eq hlive hmem hrip hrsp hrdi hrsi hrdx hr8 hrcx hrax
    have hpb := hpay_bounds idx (by omega)
    have hf16 : cFetch s = some ci16 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0x3c ci16
        (hmem ▸ hload0) hrip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci16]; omega)
    have hEa16 : Ea.addr { base := some .r8, disp := 0x28#64 } s (s.rip + BitVec.ofNat 64 4) =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
          GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hr8, show (0 : Val) = 0#64 from rfl,
        BitVec.add_zero]
      rw [show (0x28#64 : Val) = BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset from rfl,
        ← BitVec.ofNat_add]
    have hRead16 : s.mem.readSize .q (Ea.addr { base := some .r8, disp := 0x28#64 } s (s.rip + BitVec.ofNat 64 4)) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
      rw [hEa16, hmem]
      exact readSize_q_of_agree mem0 m _ hpb.1 hpb.2.2.1
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci16 s := ⟨_, rfl⟩
    have hst1 := c_step_cmp_reg_mem_q .rsi { base := some .r8, disp := 0x28#64 } 4 s hlive
    have hs1_raw' := hs1_raw; dsimp only [ci16] at hs1_raw'; rw [← hs1_raw'] at hst1
    rcases hst1 with ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_zf, hs1_oth⟩
    have hs1_rip : s1.rip = calleeBase + 0x40#64 := by rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by rw [hs1_mem, hmem]; exact hload0
    have hbi_lt : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx < 2 ^ 64 := Mem.u64At_lt m _
    have hb_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := Mem.u64At_lt m _
    have hzf1 : s1.flags.zf = decide (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs1_zf, hrsi, hRead16]
      simp only [decide_eq_decide]
      exact ⟨fun h => by have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbi_lt] at ht; exact ht.symm, fun h => by rw [h]⟩
    have hf17 : cFetch s1 = some ci17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 0x40 ci17
        hs1_load hs1_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci17]; omega)
    have hcan17 : canonical (s1.rip + 2#64 + 0x06#64) = true := by
      have h72 : s1.rip + 2#64 + 0x06#64 = calleeBase + BitVec.ofNat 64 72 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h72]; exact bytesLoaded_canonical_at hload0 72 (by rw [hsz]; decide)
    by_cases hmatch : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = false := by rw [cc_ne_of_zf, hzf1, decide_eq_true hmatch]; rfl
      have hs2 : s2 = { s1 with rip := calleeBase + 0x42#64 } := by
        rw [hs2_raw]; dsimp only [ci17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun _ => hcan17), hcc_ne]
        have h42 : s1.rip + BitVec.ofNat 64 2 = calleeBase + 0x42#64 := by
          rw [hs1_rip, BitVec.add_assoc]; congr 1
        simp [h42]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = calleeBase + 0x42#64 := by rw [hs2]
      have hs2_mem : s2.mem = mem0 := by rw [hs2, hs1_mem, hmem]
      have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
      have hf18 : cFetch s2 = some ci18 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x42 ci18
          hs2_load hs2_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci18]; omega)
      have hs2_r8 : s2.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) := by
        rw [hs2, hs1_oth .r8, hr8]
      have hEa18 : Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
          addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
            GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_r8, show (0 : Val) = 0#64 from rfl,
          BitVec.add_zero]
        rw [show (0x20#64 : Val) = BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset from rfl,
          ← BitVec.ofNat_add]
      have hRead18 : s2.mem.readSize .q (Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4)) =
          BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
        rw [hEa18, hs2_mem]
        exact readSize_q_of_agree mem0 m _ hpb.2.1 hpb.2.2.2
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step ci18 s2 := ⟨_, rfl⟩
      have hst3 := c_step_add_reg_mem_q .rax { base := some .r8, disp := 0x20#64 } 4 s2 hs2_live
      have hs3_raw' := hs3_raw; dsimp only [ci18] at hs3_raw'; rw [← hs3_raw'] at hst3
      rcases hst3 with ⟨hs3_live, hs3_mem, hs3_rip', hs3_df, hs3_rax, hs3_cf, hs3_oth⟩
      have hs3_rip : s3.rip = calleeBase + 0x46#64 := by rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
      have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hs2_load
      have hamt_lt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 := Mem.u64At_lt m _
      have hcf3 : s3.flags.cf = decide (2 ^ 64 ≤ acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
        rw [hs3_cf, hRead18, hs2, hs1_oth .rax, hrax,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt]
      have hf19 : cFetch s3 = some ci19 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 0x46 ci19
          hs3_load hs3_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci19]; omega)
      have hcan19 : canonical (s3.rip + 2#64 + 0x0f#64) = true := by
        have h87 : s3.rip + 2#64 + 0x0f#64 = calleeBase + BitVec.ofNat 64 87 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h87]; exact bytesLoaded_canonical_at hload0 87 (by rw [hsz]; decide)
      by_cases hstep : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64
      · obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = false := by rw [cc_b_of_cf, hcf3, decide_eq_false (by omega)]
        have hs4 : s4 = { s3 with rip := calleeBase + 0x48#64 } := by
          rw [hs4_raw]; dsimp only [ci19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun _ => hcan19), hcc_b]
          have h48 : s3.rip + BitVec.ofNat 64 2 = calleeBase + 0x48#64 := by
            rw [hs3_rip, BitVec.add_assoc]; congr 1
          simp [h48]
        have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
        have hs4_rip : s4.rip = calleeBase + 0x48#64 := by rw [hs4]
        have hs4_mem : s4.mem = mem0 := by rw [hs4, hs3_mem, hs2_mem]
        have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem]; exact hload0
        have hf20 : cFetch s4 = some ci20 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 0x48 ci20
            hs4_load hs4_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci20]; omega)
        obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci20 s4 := ⟨_, rfl⟩
        have hst5 := c_step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s4 hs4_live
        have hs5_raw' := hs5_raw; dsimp only [ci20] at hs5_raw'; rw [← hs5_raw'] at hst5
        rcases hst5 with ⟨hs5_live, hs5_mem, hs5_rip', _, _, hs5_oth⟩
        have hs5_rip : s5.rip = calleeBase + 0x4c#64 := by rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
        have hs5_load : bytesLoaded (cBytes ca.preset) calleeBase s5.mem := by rw [hs5_mem]; exact hs4_load
        have hf21 : cFetch s5 = some ci21 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s5 0x4c ci21
            hs5_load hs5_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci21]; omega)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step ci21 s5 := ⟨_, rfl⟩
        have hst6 := c_step_dec_reg_q .rcx 3 s5 hs5_live
        have hs6_raw' := hs6_raw; dsimp only [ci21] at hs6_raw'; rw [← hs6_raw'] at hst6
        rcases hst6 with ⟨hs6_live, hs6_mem, hs6_rip', _, hs6_rcx, hs6_zf, hs6_oth⟩
        have hs6_rip : s6.rip = calleeBase + 0x4f#64 := by rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
        have hs6_load : bytesLoaded (cBytes ca.preset) calleeBase s6.mem := by rw [hs6_mem]; exact hs5_load
        have hrcx_s5 : s5.regs.get .rcx = 1#64 := by
          rw [hs5_oth .rcx (by decide), hs4, hs3_oth .rcx (by decide), hs2, hs1_oth .rcx]; exact hrcx
        have hzf6 : s6.flags.zf = true := by rw [hs6_zf, hrcx_s5]; decide
        have hf22 : cFetch s6 = some ci22 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s6 0x4f ci22
            hs6_load hs6_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci22]; omega)
        have hcan22 : canonical (s6.rip + 2#64 + 0xffffffffffffffeb#64) = true := by
          have h60 : s6.rip + 2#64 + 0xffffffffffffffeb#64 = calleeBase + BitVec.ofNat 64 60 := by
            rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h60]; exact bytesLoaded_canonical_at hload0 60 (by rw [hsz]; decide)
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step ci22 s6 := ⟨_, rfl⟩
        have hcc_ne22 : Cc.eval .ne s6.flags = false := by rw [cc_ne_of_zf, hzf6]; rfl
        have hs7 : s7 = { s6 with rip := calleeBase + 0x51#64 } := by
          rw [hs7_raw]; dsimp only [ci22]
          rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs6_live]) (fun _ => hcan22), hcc_ne22]
          have h51 : s6.rip + BitVec.ofNat 64 2 = calleeBase + 0x51#64 := by
            rw [hs6_rip, BitVec.add_assoc]; congr 1
          simp [h51]
        have hs7_mem : s7.mem = mem0 := by rw [hs7, hs6_mem, hs5_mem, hs4_mem]
        have hs7_rsp : s7.regs.get .rsp = rsp0 := by
          rw [hs7, hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        have hs7_rdx : s7.regs.get .rdx = addr ca.out := by
          rw [hs7, hs6_oth .rdx (by decide), hs5_oth .rdx (by decide), hs4, hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
        have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
          rw [hs7, hs6_oth .rax (by decide), hs5_oth .rax (by decide), hs4, hs3_rax, hRead18, hs2, hs1_oth .rax, hrax]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt, BitVec.toNat_ofNat]
        have hpo_some : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca =
            some (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
          rw [← hpo_eq]
          simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hstep]
        obtain ⟨f, trT, hrunT, hclT, hmapT, haccT, hncT, hrspT⟩ :=
          c_tail_trace hfetch (hs7_mem ▸ hload0) hsz hfit_out hdisjOut
            (hs7_rsp ▸ hdisjStack0) (hs7_mem ▸ hs7_rsp ▸ hcanonRet) (by rw [hs7]; exact hs6_live) hs7_rdx
            (by rw [hpo_some]; exact ⟨by rw [hs7], hs7_rax⟩)
        let pre : List Instr := [ci16, ci17, ci18, ci19, ci20, ci21, ci22]
        let trPre : List (Val × Instr) :=
          [(s.rip, ci16), (s1.rip, ci17), (s2.rip, ci18), (s3.rip, ci19), (s4.rip, ci20), (s5.rip, ci21), (s6.rip, ci22)]
        have hrunPre : Run cFetch s trPre s7 :=
          .step hlive hf16 (hs1_raw ▸ .step hs1_live hf17 (hs2_raw ▸ .step hs2_live hf18
            (hs3_raw ▸ .step hs3_live hf19 (hs4_raw ▸ .step hs4_live hf20
              (hs5_raw ▸ .step hs5_live hf21 (hs6_raw ▸ .step hs6_live hf22 (hs7_raw ▸ .nil s7)))))))
        have hclAll : closes 0 (trPre ++ trT) = true := by
          simp only [trPre, List.cons_append, List.nil_append]
          repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci16, ci17, ci18, ci19, ci20, ci21, ci22])
            (by simp [isReturn, ci16, ci17, ci18, ci19, ci20, ci21, ci22])]
          exact hclT
        have hloop_eq : cLoop2Instrs m ca acc idx 0 = pre := by simp [cLoop2Instrs, hmatch, hstep, pre]
        have hacc_eq : cLoop2Accesses m ca acc idx 0 =
            [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩,
             ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩] := by
          simp [cLoop2Accesses, hmatch]
        have hfold_s7 : pre.foldl (fun st i => X86.step i st) s = s7 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
        have hobs_pre : observe s pre = [(s, ci16), (s1, ci17), (s2, ci18), (s3, ci19), (s4, ci20), (s5, ci21), (s6, ci22)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        refine ⟨f, trPre ++ trT, Run.append hrunPre hrunT, hclAll, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hmapT, hloop_eq]; simp [trPre, pre]
        · have hs7_rsp : s7.regs.get .rsp = rsp0 := by
            rw [hs7, hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          rw [hloop_eq, observe_append, hfold_s7, accessList_append, haccT, hs7_rsp, hacc_eq, hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci16, ci17, ci18, ci19, ci20, ci21, ci22, Option.getD, Size.bytes, hEa16, hEa18]
        · rw [hloop_eq, observe_append, hfold_s7]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [isCall, ci16, ci17, ci18, ci19, ci20, ci21, ci22]
          · exact hncT x hx
        · rw [hloop_eq, observe_append, hfold_s7]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_oth .rsp, hrsp]
            · rw [hs2, hs1_oth .rsp, hrsp]
            · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
            · rw [hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
            · rw [hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
            · rw [hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          · exact (hrspT x hx).trans (by rw [hs7, hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp])
      · -- Overflow at last payment
        obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = true := by rw [cc_b_of_cf, hcf3, decide_eq_true (by omega)]
        have hs4 : s4 = { s3 with rip := calleeBase + 0x57#64 } := by
          rw [hs4_raw]; dsimp only [ci19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun _ => hcan19), hcc_b]
          have h57 : s3.rip + BitVec.ofNat 64 2 + 0x0f#64 = calleeBase + 0x57#64 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp [h57]
        have hs4_mem : s4.mem = mem0 := by rw [hs4, hs3_mem, hs2_mem]
        have hs4_rsp : s4.regs.get .rsp = rsp0 := by
          rw [hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        have hs4_rdx : s4.regs.get .rdx = addr ca.out := by
          rw [hs4, hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
        have hpo_none : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca = none := by
          rw [← hpo_eq]
          simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hstep]
        obtain ⟨f, trT, hrunT, hclT, hmapT, haccT, hncT, hrspT⟩ :=
          c_tail_trace hfetch (hs4_mem ▸ hload0) hsz hfit_out hdisjOut
            (hs4_rsp ▸ hdisjStack0) (hs4_mem ▸ hs4_rsp ▸ hcanonRet) (by rw [hs4]; exact hs3_live) hs4_rdx
            (by rw [hpo_none]; rw [hs4])
        let pre : List Instr := [ci16, ci17, ci18, ci19]
        let trPre : List (Val × Instr) := [(s.rip, ci16), (s1.rip, ci17), (s2.rip, ci18), (s3.rip, ci19)]
        have hrunPre : Run cFetch s trPre s4 :=
          .step hlive hf16 (hs1_raw ▸ .step hs1_live hf17 (hs2_raw ▸ .step hs2_live hf18
            (hs3_raw ▸ .step hs3_live hf19 (hs4_raw ▸ .nil s4))))
        have hclAll : closes 0 (trPre ++ trT) = true := by
          simp only [trPre, List.cons_append, List.nil_append]
          repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci16, ci17, ci18, ci19])
            (by simp [isReturn, ci16, ci17, ci18, ci19])]
          exact hclT
        have hloop_eq : cLoop2Instrs m ca acc idx 0 = pre := by simp [cLoop2Instrs, hmatch, hstep, pre]
        have hacc_eq : cLoop2Accesses m ca acc idx 0 =
            [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩,
             ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩] := by
          simp [cLoop2Accesses, hmatch]
        have hfold_s4 : pre.foldl (fun st i => X86.step i st) s = s4 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
        have hobs_pre : observe s pre = [(s, ci16), (s1, ci17), (s2, ci18), (s3, ci19)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
        refine ⟨f, trPre ++ trT, Run.append hrunPre hrunT, hclAll, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hmapT, hloop_eq]; simp [trPre, pre]
        · rw [hloop_eq, observe_append, hfold_s4, accessList_append, haccT, hs4_rsp, hacc_eq, hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci16, ci17, ci18, ci19, Option.getD, Size.bytes, hEa16, hEa18]
        · rw [hloop_eq, observe_append, hfold_s4]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp [isCall, ci16, ci17, ci18, ci19]
          · exact hncT x hx
        · rw [hloop_eq, observe_append, hfold_s4]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_oth .rsp, hrsp]
            · rw [hs2, hs1_oth .rsp, hrsp]
            · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          · exact (hrspT x hx).trans (by rw [hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp])
    · -- No match at last payment
      obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = true := by rw [cc_ne_of_zf, hzf1, decide_eq_false hmatch]; rfl
      have hs2 : s2 = { s1 with rip := calleeBase + 0x48#64 } := by
        rw [hs2_raw]; dsimp only [ci17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun _ => hcan17), hcc_ne]
        have h48 : s1.rip + BitVec.ofNat 64 2 + 0x06#64 = calleeBase + 0x48#64 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp [h48]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = calleeBase + 0x48#64 := by rw [hs2]
      have hs2_mem : s2.mem = mem0 := by rw [hs2, hs1_mem, hmem]
      have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
      have hf20 : cFetch s2 = some ci20 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x48 ci20
          hs2_load hs2_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci20]; omega)
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step ci20 s2 := ⟨_, rfl⟩
      have hst3 := c_step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s2 hs2_live
      have hs3_raw' := hs3_raw; dsimp only [ci20] at hs3_raw'; rw [← hs3_raw'] at hst3
      rcases hst3 with ⟨hs3_live, hs3_mem, hs3_rip', _, _, hs3_oth⟩
      have hs3_rip : s3.rip = calleeBase + 0x4c#64 := by rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
      have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hs2_load
      have hf21 : cFetch s3 = some ci21 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 0x4c ci21
          hs3_load hs3_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci21]; omega)
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci21 s3 := ⟨_, rfl⟩
      have hst4 := c_step_dec_reg_q .rcx 3 s3 hs3_live
      have hs4_raw' := hs4_raw; dsimp only [ci21] at hs4_raw'; rw [← hs4_raw'] at hst4
      rcases hst4 with ⟨hs4_live, hs4_mem, hs4_rip', _, _, hs4_zf, hs4_oth⟩
      have hs4_rip : s4.rip = calleeBase + 0x4f#64 := by rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
      have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem]; exact hs3_load
      have hrcx_s3 : s3.regs.get .rcx = 1#64 := by
        rw [hs3_oth .rcx (by decide), hs2, hs1_oth .rcx]; exact hrcx
      have hzf4 : s4.flags.zf = true := by rw [hs4_zf, hrcx_s3]; decide
      have hf22 : cFetch s4 = some ci22 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 0x4f ci22
          hs4_load hs4_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci22]; omega)
      have hcan22 : canonical (s4.rip + 2#64 + 0xffffffffffffffeb#64) = true := by
        have h60 : s4.rip + 2#64 + 0xffffffffffffffeb#64 = calleeBase + BitVec.ofNat 64 60 := by
          rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h60]; exact bytesLoaded_canonical_at hload0 60 (by rw [hsz]; decide)
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci22 s4 := ⟨_, rfl⟩
      have hcc_ne22 : Cc.eval .ne s4.flags = false := by rw [cc_ne_of_zf, hzf4]; rfl
      have hs5 : s5 = { s4 with rip := calleeBase + 0x51#64 } := by
        rw [hs5_raw]; dsimp only [ci22]
        rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs4_live]) (fun _ => hcan22), hcc_ne22]
        have h51 : s4.rip + BitVec.ofNat 64 2 = calleeBase + 0x51#64 := by
          rw [hs4_rip, BitVec.add_assoc]; congr 1
        simp [h51]
      have hs5_mem : s5.mem = mem0 := by rw [hs5, hs4_mem, hs3_mem, hs2_mem]
      have hs5_rsp : s5.regs.get .rsp = rsp0 := by
        rw [hs5, hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
      have hs5_rdx : s5.regs.get .rdx = addr ca.out := by
        rw [hs5, hs4_oth .rdx (by decide), hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs5, hs4_oth .rax (by decide), hs3_oth .rax (by decide), hs2, hs1_oth .rax, hrax]
      have hpo_some : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca = some acc := by
        rw [← hpo_eq]
        simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch]
      obtain ⟨f, trT, hrunT, hclT, hmapT, haccT, hncT, hrspT⟩ :=
        c_tail_trace hfetch (hs5_mem ▸ hload0) hsz hfit_out hdisjOut
          (hs5_rsp ▸ hdisjStack0) (hs5_mem ▸ hs5_rsp ▸ hcanonRet) (by rw [hs5]; exact hs4_live) hs5_rdx
          (by rw [hpo_some]; exact ⟨by rw [hs5], hs5_rax⟩)
      let pre : List Instr := [ci16, ci17, ci20, ci21, ci22]
      let trPre : List (Val × Instr) := [(s.rip, ci16), (s1.rip, ci17), (s2.rip, ci20), (s3.rip, ci21), (s4.rip, ci22)]
      have hrunPre : Run cFetch s trPre s5 :=
        .step hlive hf16 (hs1_raw ▸ .step hs1_live hf17 (hs2_raw ▸ .step hs2_live hf20
          (hs3_raw ▸ .step hs3_live hf21 (hs4_raw ▸ .step hs4_live hf22 (hs5_raw ▸ .nil s5)))))
      have hclAll : closes 0 (trPre ++ trT) = true := by
        simp only [trPre, List.cons_append, List.nil_append]
        repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci16, ci17, ci20, ci21, ci22])
          (by simp [isReturn, ci16, ci17, ci20, ci21, ci22])]
        exact hclT
      have hloop_eq : cLoop2Instrs m ca acc idx 0 = pre := by simp [cLoop2Instrs, hmatch, pre]
      have hacc_eq : cLoop2Accesses m ca acc idx 0 =
          [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
              GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩] := by
        simp [cLoop2Accesses, hmatch]
      have hfold_s5 : pre.foldl (fun st i => X86.step i st) s = s5 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
      have hobs_pre : observe s pre = [(s, ci16), (s1, ci17), (s2, ci20), (s3, ci21), (s4, ci22)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
      refine ⟨f, trPre ++ trT, Run.append hrunPre hrunT, hclAll, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, hmapT, hloop_eq]; simp [trPre, pre]
      · have hs5_rsp : s5.regs.get .rsp = rsp0 := by
          rw [hs5, hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        rw [hloop_eq, observe_append, hfold_s5, accessList_append, haccT, hs5_rsp, hacc_eq, hobs_pre]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci16, ci17, ci20, ci21, ci22, Option.getD, Size.bytes, hEa16]
      · rw [hloop_eq, observe_append, hfold_s5]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [isCall, ci16, ci17, ci20, ci21, ci22]
        · exact hncT x hx
      · rw [hloop_eq, observe_append, hfold_s5]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_oth .rsp, hrsp]
          · rw [hs2, hs1_oth .rsp, hrsp]
          · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          · rw [hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        · exact (hrspT x hx).trans (by rw [hs5, hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp])
  | succ rem' ih =>
    intro idx acc s hsum hacc hpo_eq hlive hmem hrip hrsp hrdi hrsi hrdx hr8 hrcx hrax
    have hpc_lt : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset ≤ 64 := by cases ca.preset <;> decide
    have hpb := hpay_bounds idx (by omega)
    have hf16 : cFetch s = some ci16 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0x3c ci16
        (hmem ▸ hload0) hrip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci16]; omega)
    have hEa16 : Ea.addr { base := some .r8, disp := 0x28#64 } s (s.rip + BitVec.ofNat 64 4) =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
          GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hr8, show (0 : Val) = 0#64 from rfl,
        BitVec.add_zero]
      rw [show (0x28#64 : Val) = BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset from rfl,
        ← BitVec.ofNat_add]
    have hRead16 : s.mem.readSize .q (Ea.addr { base := some .r8, disp := 0x28#64 } s (s.rip + BitVec.ofNat 64 4)) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx) := by
      rw [hEa16, hmem]; exact readSize_q_of_agree mem0 m _ hpb.1 hpb.2.2.1
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci16 s := ⟨_, rfl⟩
    have hst1 := c_step_cmp_reg_mem_q .rsi { base := some .r8, disp := 0x28#64 } 4 s hlive
    have hs1_raw' := hs1_raw; dsimp only [ci16] at hs1_raw'; rw [← hs1_raw'] at hst1
    rcases hst1 with ⟨hs1_live, hs1_mem, hs1_rip', _, hs1_zf, hs1_oth⟩
    have hs1_rip : s1.rip = calleeBase + 0x40#64 := by rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by rw [hs1_mem, hmem]; exact hload0
    have hbi_lt : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx < 2 ^ 64 := Mem.u64At_lt m _
    have hb_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := Mem.u64At_lt m _
    have hzf1 : s1.flags.zf = decide (GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs1_zf, hrsi, hRead16]
      simp only [decide_eq_decide]
      exact ⟨fun h => by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbi_lt] at this; exact this.symm,
             fun h => by rw [h]⟩
    have hf17 : cFetch s1 = some ci17 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 0x40 ci17
        hs1_load hs1_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci17]; omega)
    have hcan17 : canonical (s1.rip + 2#64 + 0x06#64) = true := by
      have h72 : s1.rip + 2#64 + 0x06#64 = calleeBase + BitVec.ofNat 64 72 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h72]; exact bytesLoaded_canonical_at hload0 72 (by rw [hsz]; decide)
    have hr8_next : addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) + BitVec.ofNat 64 paymentMemBytes =
        addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca (idx + 1)) := by
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr
      rw [← BitVec.ofNat_add]; congr 1
    have hrcx_sub : (BitVec.ofNat 64 (rem' + 1 + 1) - 1#64) = BitVec.ofNat 64 (rem' + 1) := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    have hrcx_ne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
    by_cases hmatch : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = false := by rw [cc_ne_of_zf, hzf1, decide_eq_true hmatch]; rfl
      have hs2 : s2 = { s1 with rip := calleeBase + 0x42#64 } := by
        rw [hs2_raw]; dsimp only [ci17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun _ => hcan17), hcc_ne]
        have h42 : s1.rip + BitVec.ofNat 64 2 = calleeBase + 0x42#64 := by
          rw [hs1_rip, BitVec.add_assoc]; congr 1
        simp [h42]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = calleeBase + 0x42#64 := by rw [hs2]
      have hs2_mem : s2.mem = mem0 := by rw [hs2, hs1_mem, hmem]
      have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
      have hf18 : cFetch s2 = some ci18 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x42 ci18
          hs2_load hs2_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci18]; omega)
      have hs2_r8 : s2.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx) := by
        rw [hs2, hs1_oth .r8, hr8]
      have hEa18 : Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
          addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
            GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_r8, show (0 : Val) = 0#64 from rfl,
          BitVec.add_zero]
        rw [show (0x20#64 : Val) = BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset from rfl,
          ← BitVec.ofNat_add]
      have hRead18 : s2.mem.readSize .q (Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4)) =
          BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
        rw [hEa18, hs2_mem]; exact readSize_q_of_agree mem0 m _ hpb.2.1 hpb.2.2.2
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step ci18 s2 := ⟨_, rfl⟩
      have hst3 := c_step_add_reg_mem_q .rax { base := some .r8, disp := 0x20#64 } 4 s2 hs2_live
      have hs3_raw' := hs3_raw; dsimp only [ci18] at hs3_raw'; rw [← hs3_raw'] at hst3
      rcases hst3 with ⟨hs3_live, hs3_mem, hs3_rip', _, hs3_rax, hs3_cf, hs3_oth⟩
      have hs3_rip : s3.rip = calleeBase + 0x46#64 := by rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
      have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hs2_load
      have hamt_lt : GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64 := Mem.u64At_lt m _
      have hcf3 : s3.flags.cf = decide (2 ^ 64 ≤ acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
        rw [hs3_cf, hRead18, hs2, hs1_oth .rax, hrax,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt]
      have hf19 : cFetch s3 = some ci19 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 0x46 ci19
          hs3_load hs3_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci19]; omega)
      have hcan19 : canonical (s3.rip + 2#64 + 0x0f#64) = true := by
        have h87 : s3.rip + 2#64 + 0x0f#64 = calleeBase + BitVec.ofNat 64 87 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h87]; exact bytesLoaded_canonical_at hload0 87 (by rw [hsz]; decide)
      by_cases hstep : acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx < 2 ^ 64
      · obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = false := by rw [cc_b_of_cf, hcf3, decide_eq_false (by omega)]
        have hs4 : s4 = { s3 with rip := calleeBase + 0x48#64 } := by
          rw [hs4_raw]; dsimp only [ci19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun _ => hcan19), hcc_b]
          have h48 : s3.rip + BitVec.ofNat 64 2 = calleeBase + 0x48#64 := by
            rw [hs3_rip, BitVec.add_assoc]; congr 1
          simp [h48]
        have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
        have hs4_rip : s4.rip = calleeBase + 0x48#64 := by rw [hs4]
        have hs4_mem : s4.mem = mem0 := by rw [hs4, hs3_mem, hs2_mem]
        have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem]; exact hload0
        have hf20 : cFetch s4 = some ci20 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 0x48 ci20
            hs4_load hs4_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci20]; omega)
        obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci20 s4 := ⟨_, rfl⟩
        have hst5 := c_step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s4 hs4_live
        have hs5_raw' := hs5_raw; dsimp only [ci20] at hs5_raw'; rw [← hs5_raw'] at hst5
        rcases hst5 with ⟨hs5_live, hs5_mem, hs5_rip', _, hs5_r8, hs5_oth⟩
        have hs5_rip : s5.rip = calleeBase + 0x4c#64 := by rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
        have hs5_load : bytesLoaded (cBytes ca.preset) calleeBase s5.mem := by rw [hs5_mem]; exact hs4_load
        have hf21 : cFetch s5 = some ci21 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s5 0x4c ci21
            hs5_load hs5_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci21]; omega)
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step ci21 s5 := ⟨_, rfl⟩
        have hst6 := c_step_dec_reg_q .rcx 3 s5 hs5_live
        have hs6_raw' := hs6_raw; dsimp only [ci21] at hs6_raw'; rw [← hs6_raw'] at hst6
        rcases hst6 with ⟨hs6_live, hs6_mem, hs6_rip', _, hs6_rcx, hs6_zf, hs6_oth⟩
        have hs6_rip : s6.rip = calleeBase + 0x4f#64 := by rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
        have hs6_load : bytesLoaded (cBytes ca.preset) calleeBase s6.mem := by rw [hs6_mem]; exact hs5_load
        have hs6_rcx' : s6.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) := by
          rw [hs6_rcx, hs5_oth .rcx (by decide), hs4, hs3_oth .rcx (by decide), hs2, hs1_oth .rcx, hrcx]
          exact hrcx_sub
        have hzf6 : s6.flags.zf = false := by
          rw [hs6_zf, hs5_oth .rcx (by decide), hs4, hs3_oth .rcx (by decide), hs2, hs1_oth .rcx, hrcx, hrcx_sub]
          exact decide_eq_false hrcx_ne0
        have hf22 : cFetch s6 = some ci22 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s6 0x4f ci22
            hs6_load hs6_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci22]; omega)
        have hcan22 : canonical (s6.rip + 2#64 + 0xffffffffffffffeb#64) = true := by
          have h60 : s6.rip + 2#64 + 0xffffffffffffffeb#64 = calleeBase + BitVec.ofNat 64 60 := by
            rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h60]; exact bytesLoaded_canonical_at hload0 60 (by rw [hsz]; decide)
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step ci22 s6 := ⟨_, rfl⟩
        have hcc_ne22 : Cc.eval .ne s6.flags = true := by rw [cc_ne_of_zf, hzf6]; rfl
        have hs7 : s7 = { s6 with rip := calleeBase + 0x3c#64 } := by
          rw [hs7_raw]; dsimp only [ci22]
          rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs6_live]) (fun _ => hcan22), hcc_ne22]
          have h3c : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 = calleeBase + 0x3c#64 := by
            rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp [h3c]
        have hs7_mem : s7.mem = mem0 := by rw [hs7, hs6_mem, hs5_mem, hs4_mem]
        have hs7_rsp : s7.regs.get .rsp = rsp0 := by
          rw [hs7, hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        have hs7_rdi : s7.regs.get .rdi = addr ca.state := by
          rw [hs7, hs6_oth .rdi (by decide), hs5_oth .rdi (by decide), hs4, hs3_oth .rdi (by decide), hs2, hs1_oth .rdi, hrdi]
        have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
          rw [hs7, hs6_oth .rsi (by decide), hs5_oth .rsi (by decide), hs4, hs3_oth .rsi (by decide), hs2, hs1_oth .rsi, hrsi]
        have hs7_rdx : s7.regs.get .rdx = addr ca.out := by
          rw [hs7, hs6_oth .rdx (by decide), hs5_oth .rdx (by decide), hs4, hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
        have hs7_r8 : s7.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca (idx + 1)) := by
          rw [hs7, hs6_oth .r8 (by decide), hs5_r8, hs4, hs3_oth .r8 (by decide), hs2_r8]; exact hr8_next
        have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) := by
          rw [hs7, hs6_oth .rax (by decide), hs5_oth .rax (by decide), hs4, hs3_rax, hRead18, hs2, hs1_oth .rax, hrax]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt, BitVec.toNat_ofNat]
        have hpo_next : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca
            (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) (rem' + 1) =
            GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca := by
          rw [← hpo_eq]
          simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hstep]
        obtain ⟨f, trRest, hrunRest, hclRest, hmapRest, haccRest, hncRest, hrspRest⟩ :=
          ih (idx + 1) (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) s7
            (by omega) hstep hpo_next (by rw [hs7]; exact hs6_live) hs7_mem (by rw [hs7])
            hs7_rsp hs7_rdi hs7_rsi hs7_rdx hs7_r8 (by rw [hs7]; exact hs6_rcx') hs7_rax
        let pre : List Instr := [ci16, ci17, ci18, ci19, ci20, ci21, ci22]
        let trPre : List (Val × Instr) :=
          [(s.rip, ci16), (s1.rip, ci17), (s2.rip, ci18), (s3.rip, ci19), (s4.rip, ci20), (s5.rip, ci21), (s6.rip, ci22)]
        have hrunPre : Run cFetch s trPre s7 :=
          .step hlive hf16 (hs1_raw ▸ .step hs1_live hf17 (hs2_raw ▸ .step hs2_live hf18
            (hs3_raw ▸ .step hs3_live hf19 (hs4_raw ▸ .step hs4_live hf20
              (hs5_raw ▸ .step hs5_live hf21 (hs6_raw ▸ .step hs6_live hf22 (hs7_raw ▸ .nil s7)))))))
        have hclAll : closes 0 (trPre ++ trRest) = true := by
          simp only [trPre, List.cons_append, List.nil_append]
          repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci16, ci17, ci18, ci19, ci20, ci21, ci22])
            (by simp [isReturn, ci16, ci17, ci18, ci19, ci20, ci21, ci22])]
          exact hclRest
        have hloop_eq : cLoop2Instrs m ca acc idx (rem' + 1) =
            pre ++ cLoop2Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem' := by
          simp [cLoop2Instrs, hmatch, hstep, pre]
        have hacc_eq : cLoop2Accesses m ca acc idx (rem' + 1) =
            [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩,
             ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩] ++
            cLoop2Accesses m ca (acc + GetPendingBalanceToWithdrawForBuilder.paymentAmount m ca idx) (idx + 1) rem' := by
          simp [cLoop2Accesses, hmatch, hstep]
        have hfold_s7 : pre.foldl (fun st i => X86.step i st) s = s7 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
        have hobs_pre : observe s pre = [(s, ci16), (s1, ci17), (s2, ci18), (s3, ci19), (s4, ci20), (s5, ci21), (s6, ci22)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        refine ⟨f, trPre ++ trRest, Run.append hrunPre hrunRest, hclAll, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hmapRest, hloop_eq, List.append_assoc]; simp [trPre, pre]
        · rw [hloop_eq, List.append_assoc, observe_append, hfold_s7, accessList_append, haccRest, hacc_eq, List.append_assoc, hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci16, ci17, ci18, ci19, ci20, ci21, ci22, Option.getD, Size.bytes, hEa16, hEa18]
        · rw [hloop_eq, List.append_assoc, observe_append, hfold_s7]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [isCall, ci16, ci17, ci18, ci19, ci20, ci21, ci22]
          · exact hncRest x hx
        · rw [hloop_eq, List.append_assoc, observe_append, hfold_s7]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_oth .rsp, hrsp]
            · rw [hs2, hs1_oth .rsp, hrsp]
            · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
            · rw [hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
            · rw [hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
            · rw [hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          · exact hrspRest x hx
      · -- Overflow in loop2
        obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci19 s3 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s3.flags = true := by rw [cc_b_of_cf, hcf3, decide_eq_true (by omega)]
        have hs4 : s4 = { s3 with rip := calleeBase + 0x57#64 } := by
          rw [hs4_raw]; dsimp only [ci19]
          rw [step_jcc .b 0x0f#64 (by simp [Live, hs3_live]) (fun _ => hcan19), hcc_b]
          have h57 : s3.rip + BitVec.ofNat 64 2 + 0x0f#64 = calleeBase + 0x57#64 := by
            rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp [h57]
        have hs4_mem : s4.mem = mem0 := by rw [hs4, hs3_mem, hs2_mem]
        have hs4_rsp : s4.regs.get .rsp = rsp0 := by
          rw [hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        have hs4_rdx : s4.regs.get .rdx = addr ca.out := by
          rw [hs4, hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
        have hpo_none : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca = none := by
          rw [← hpo_eq]
          simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch, hstep]
        obtain ⟨f, trT, hrunT, hclT, hmapT, haccT, hncT, hrspT⟩ :=
          c_tail_trace hfetch (hs4_mem ▸ hload0) hsz hfit_out hdisjOut
            (hs4_rsp ▸ hdisjStack0) (hs4_mem ▸ hs4_rsp ▸ hcanonRet) (by rw [hs4]; exact hs3_live) hs4_rdx
            (by rw [hpo_none]; rw [hs4])
        let pre : List Instr := [ci16, ci17, ci18, ci19]
        let trPre : List (Val × Instr) := [(s.rip, ci16), (s1.rip, ci17), (s2.rip, ci18), (s3.rip, ci19)]
        have hrunPre : Run cFetch s trPre s4 :=
          .step hlive hf16 (hs1_raw ▸ .step hs1_live hf17 (hs2_raw ▸ .step hs2_live hf18
            (hs3_raw ▸ .step hs3_live hf19 (hs4_raw ▸ .nil s4))))
        have hclAll : closes 0 (trPre ++ trT) = true := by
          simp only [trPre, List.cons_append, List.nil_append]
          repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci16, ci17, ci18, ci19])
            (by simp [isReturn, ci16, ci17, ci18, ci19])]
          exact hclT
        have hloop_eq : cLoop2Instrs m ca acc idx (rem' + 1) = pre := by simp [cLoop2Instrs, hmatch, hstep, pre]
        have hacc_eq : cLoop2Accesses m ca acc idx (rem' + 1) =
            [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩,
             ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
                GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset), 8⟩] := by
          simp [cLoop2Accesses, hmatch, hstep]
        have hfold_s4 : pre.foldl (fun st i => X86.step i st) s = s4 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
        have hobs_pre : observe s pre = [(s, ci16), (s1, ci17), (s2, ci18), (s3, ci19)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
        refine ⟨f, trPre ++ trT, Run.append hrunPre hrunT, hclAll, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hmapT, hloop_eq]; simp [trPre, pre]
        · rw [hloop_eq, observe_append, hfold_s4, accessList_append, haccT, hs4_rsp, hacc_eq, hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci16, ci17, ci18, ci19, Option.getD, Size.bytes, hEa16, hEa18]
        · rw [hloop_eq, observe_append, hfold_s4]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> simp [isCall, ci16, ci17, ci18, ci19]
          · exact hncT x hx
        · rw [hloop_eq, observe_append, hfold_s4]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_oth .rsp, hrsp]
            · rw [hs2, hs1_oth .rsp, hrsp]
            · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          · exact (hrspT x hx).trans (by rw [hs4, hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp])
    · -- No match in loop2
      obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci17 s1 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s1.flags = true := by rw [cc_ne_of_zf, hzf1, decide_eq_false hmatch]; rfl
      have hs2 : s2 = { s1 with rip := calleeBase + 0x48#64 } := by
        rw [hs2_raw]; dsimp only [ci17]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs1_live]) (fun _ => hcan17), hcc_ne]
        have h48 : s1.rip + BitVec.ofNat 64 2 + 0x06#64 = calleeBase + 0x48#64 := by
          rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp [h48]
      have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
      have hs2_rip : s2.rip = calleeBase + 0x48#64 := by rw [hs2]
      have hs2_mem : s2.mem = mem0 := by rw [hs2, hs1_mem, hmem]
      have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
      have hf20 : cFetch s2 = some ci20 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x48 ci20
          hs2_load hs2_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci20]; omega)
      obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step ci20 s2 := ⟨_, rfl⟩
      have hst3 := c_step_add_reg_imm_q .r8 (BitVec.ofNat 64 paymentMemBytes) 4 s2 hs2_live
      have hs3_raw' := hs3_raw; dsimp only [ci20] at hs3_raw'; rw [← hs3_raw'] at hst3
      rcases hst3 with ⟨hs3_live, hs3_mem, hs3_rip', _, hs3_r8, hs3_oth⟩
      have hs3_rip : s3.rip = calleeBase + 0x4c#64 := by rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
      have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hs2_load
      have hf21 : cFetch s3 = some ci21 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 0x4c ci21
          hs3_load hs3_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci21]; omega)
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci21 s3 := ⟨_, rfl⟩
      have hst4 := c_step_dec_reg_q .rcx 3 s3 hs3_live
      have hs4_raw' := hs4_raw; dsimp only [ci21] at hs4_raw'; rw [← hs4_raw'] at hst4
      rcases hst4 with ⟨hs4_live, hs4_mem, hs4_rip', _, hs4_rcx, hs4_zf, hs4_oth⟩
      have hs4_rip : s4.rip = calleeBase + 0x4f#64 := by rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
      have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem]; exact hs3_load
      have hs4_rcx' : s4.regs.get .rcx = BitVec.ofNat 64 (rem' + 1) := by
        rw [hs4_rcx, hs3_oth .rcx (by decide), hs2, hs1_oth .rcx, hrcx]; exact hrcx_sub
      have hzf4 : s4.flags.zf = false := by
          rw [hs4_zf, hs3_oth .rcx (by decide), hs2, hs1_oth .rcx, hrcx, hrcx_sub]
          exact decide_eq_false hrcx_ne0
      have hf22 : cFetch s4 = some ci22 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 0x4f ci22
          hs4_load hs4_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci22]; omega)
      have hcan22 : canonical (s4.rip + 2#64 + 0xffffffffffffffeb#64) = true := by
        have h60 : s4.rip + 2#64 + 0xffffffffffffffeb#64 = calleeBase + BitVec.ofNat 64 60 := by
          rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h60]; exact bytesLoaded_canonical_at hload0 60 (by rw [hsz]; decide)
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci22 s4 := ⟨_, rfl⟩
      have hcc_ne22 : Cc.eval .ne s4.flags = true := by rw [cc_ne_of_zf, hzf4]; rfl
      have hs5 : s5 = { s4 with rip := calleeBase + 0x3c#64 } := by
        rw [hs5_raw]; dsimp only [ci22]
        rw [step_jcc .ne 0xffffffffffffffeb#64 (by simp [Live, hs4_live]) (fun _ => hcan22), hcc_ne22]
        have h3c : s4.rip + BitVec.ofNat 64 2 + 0xffffffffffffffeb#64 = calleeBase + 0x3c#64 := by
          rw [hs4_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp [h3c]
      have hs5_mem : s5.mem = mem0 := by rw [hs5, hs4_mem, hs3_mem, hs2_mem]
      have hs5_rsp : s5.regs.get .rsp = rsp0 := by
        rw [hs5, hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
      have hs5_rdi : s5.regs.get .rdi = addr ca.state := by
        rw [hs5, hs4_oth .rdi (by decide), hs3_oth .rdi (by decide), hs2, hs1_oth .rdi, hrdi]
      have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
        rw [hs5, hs4_oth .rsi (by decide), hs3_oth .rsi (by decide), hs2, hs1_oth .rsi, hrsi]
      have hs5_rdx : s5.regs.get .rdx = addr ca.out := by
        rw [hs5, hs4_oth .rdx (by decide), hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
      have hs5_r8 : s5.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca (idx + 1)) := by
        rw [hs5, hs4_oth .r8 (by decide), hs3_r8, hs2, hs1_oth .r8, hr8]; exact hr8_next
      have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs5, hs4_oth .rax (by decide), hs3_oth .rax (by decide), hs2, hs1_oth .rax, hrax]
      have hpo_next : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc (idx + 1) (rem' + 1) =
          GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca := by
        rw [← hpo_eq]; simp [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome, hmatch]
      obtain ⟨f, trRest, hrunRest, hclRest, hmapRest, haccRest, hncRest, hrspRest⟩ :=
        ih (idx + 1) acc s5 (by omega) hacc hpo_next (by rw [hs5]; exact hs4_live) hs5_mem
          (by rw [hs5]) hs5_rsp hs5_rdi hs5_rsi hs5_rdx hs5_r8 (by rw [hs5]; exact hs4_rcx') hs5_rax
      let pre : List Instr := [ci16, ci17, ci20, ci21, ci22]
      let trPre : List (Val × Instr) :=
        [(s.rip, ci16), (s1.rip, ci17), (s2.rip, ci20), (s3.rip, ci21), (s4.rip, ci22)]
      have hrunPre : Run cFetch s trPre s5 :=
        .step hlive hf16 (hs1_raw ▸ .step hs1_live hf17 (hs2_raw ▸ .step hs2_live hf20
          (hs3_raw ▸ .step hs3_live hf21 (hs4_raw ▸ .step hs4_live hf22 (hs5_raw ▸ .nil s5)))))
      have hclAll : closes 0 (trPre ++ trRest) = true := by
        simp only [trPre, List.cons_append, List.nil_append]
        repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci16, ci17, ci20, ci21, ci22])
          (by simp [isReturn, ci16, ci17, ci20, ci21, ci22])]
        exact hclRest
      have hloop_eq : cLoop2Instrs m ca acc idx (rem' + 1) =
          pre ++ cLoop2Instrs m ca acc (idx + 1) rem' := by
        simp [cLoop2Instrs, hmatch, pre]
      have hacc_eq : cLoop2Accesses m ca acc idx (rem' + 1) =
          [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca idx +
              GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset), 8⟩] ++
          cLoop2Accesses m ca acc (idx + 1) rem' := by
        simp [cLoop2Accesses, hmatch]
      have hfold_s5 : pre.foldl (fun st i => X86.step i st) s = s5 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
      have hobs_pre : observe s pre = [(s, ci16), (s1, ci17), (s2, ci20), (s3, ci21), (s4, ci22)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
      refine ⟨f, trPre ++ trRest, Run.append hrunPre hrunRest, hclAll, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, hmapRest, hloop_eq, List.append_assoc]; simp [trPre, pre]
      · rw [hloop_eq, List.append_assoc, observe_append, hfold_s5, accessList_append, haccRest, hacc_eq, List.append_assoc, hobs_pre]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci16, ci17, ci20, ci21, ci22, Option.getD, Size.bytes, hEa16]
      · rw [hloop_eq, List.append_assoc, observe_append, hfold_s5]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [isCall, ci16, ci17, ci20, ci21, ci22]
        · exact hncRest x hx
      · rw [hloop_eq, List.append_assoc, observe_append, hfold_s5]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_oth .rsp, hrsp]
          · rw [hs2, hs1_oth .rsp, hrsp]
          · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
          · rw [hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        · exact hrspRest x hx

set_option maxHeartbeats 800000 in
private theorem c_loop1_trace {cFetch : Cpu → Option Instr}
    {m : CMemory} {ca : CArgs} {calleeBase : Val} {mem0 : Mem} {rsp0 : Val}
    (hfetch : cFetch = fetchAt (cBytes ca.preset) (cInstrAt ca.preset) calleeBase)
    (hload0 : bytesLoaded (cBytes ca.preset) calleeBase mem0)
    (hsz : (cBytes ca.preset).size = 93)
    (hfit_st : Fits ca.state (beaconStateMinBytes ca.preset))
    (hfit_w : Fits (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca))
    (hfit_out : Fits ca.out 8)
    (hdisjOut : ∀ k < 93, ¬Within ca.out 8 (calleeBase + BitVec.ofNat 64 k))
    (hdisjStack0 : ∀ j < 8, ¬Within ca.out 8 (rsp0 + BitVec.ofNat 64 j))
    (hcanonRet : canonical (mem0.readSize .q rsp0) = true)
    (hmem_fixed : ∀ p, Within ca.state (beaconStateMinBytes ca.preset) p → mem0.read p = m p)
    (hmem_w : ∀ p, Within (ca.state + GetPendingBalanceToWithdrawForBuilder.partOffset m ca)
      (withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount m ca) p → mem0.read p = m p) :
    ∀ rem idx acc (s : Cpu),
      idx + rem = GetPendingBalanceToWithdrawForBuilder.partCount m ca →
      acc < 2 ^ 64 →
      (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx rem with
       | some acc1 => GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
           (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
       | none => none) =
        GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca →
      (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx rem with
       | some acc1 =>
         (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
             (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
          | some acc0 => acc1 = acc0
          | none => False)
       | none =>
         GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
           (GetPendingBalanceToWithdrawForBuilder.partCount m ca) = none) →
      s.ms = none →
      s.mem = mem0 →
      s.rip = calleeBase + 0x16#64 →
      s.regs.get .rsp = rsp0 →
      s.regs.get .rdi = addr ca.state →
      s.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) →
      s.regs.get .rdx = addr ca.out →
      s.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx) →
      s.regs.get .rcx = BitVec.ofNat 64 rem →
      s.regs.get .rax = BitVec.ofNat 64 acc →
      ∃ f tr, Run cFetch s tr f ∧ closes 0 tr = true ∧
        tr.map Prod.snd =
          cLoop1Instrs m ca acc idx rem ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca ∧
        accessList (observe s (cLoop1Instrs m ca acc idx rem ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca)) =
          cLoop1Accesses m ca acc idx rem ++ cMidAndLoop2Accesses m ca ++ cTailAccesses m ca rsp0 ∧
        (∀ x ∈ observe s (cLoop1Instrs m ca acc idx rem ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca), isCall x.2 = false) ∧
        (∀ x ∈ observe s (cLoop1Instrs m ca acc idx rem ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca), x.1.regs.get .rsp = rsp0) := by
  have hm := cInstrAt_matches ca.preset
  have hw_bounds : ∀ k, k < GetPendingBalanceToWithdrawForBuilder.partCount m ca →
      Fits (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca k +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset) 8 ∧
      Fits (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca k +
        GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset) 8 ∧
      (∀ j < 8, mem0.read (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca k +
        GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset + j)) =
          m (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca k +
            GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset + j))) ∧
      (∀ j < 8, mem0.read (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca k +
        GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset + j)) =
          m (addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca k +
            GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset + j))) := by
    intro k hk
    unfold Fits at hfit_w ⊢
    unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
    have hmem_sz : GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes = 40 := rfl
    have hbi_off : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset = 32 := rfl
    have hamt_off : GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset = 24 := rfl
    have hw_eq : withdrawalMemBytes = 40 := rfl
    rw [hw_eq] at hfit_w
    rw [hbi_off, hamt_off, hmem_sz]
    have hmul : 40 * (k + 1) ≤ 40 * GetPendingBalanceToWithdrawForBuilder.partCount m ca := Nat.mul_le_mul_left 40 hk
    refine ⟨by omega, by omega, fun j hj => hmem_w _ ?_, fun j hj => hmem_w _ ?_⟩
    · unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; rw [hw_eq]; omega
    · unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]; rw [hw_eq]; omega
  intro rem
  induction rem with
  | zero =>
    intro idx acc s hsum hacc hpo_eq hwo_match hlive hmem hrip hrsp hrdi hrsi hrdx _ hrcx hrax
    have hf5 : cFetch s = some ci5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0x16 ci5
        (hmem ▸ hload0) hrip hm.2.2.2.2.2.1 (by dsimp [ci5]; omega)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci5 s := ⟨_, rfl⟩
    have hst1 := step_test_self .rcx 3 s hlive
    have hs1_raw' := hs1_raw; dsimp only [ci5] at hs1_raw'; rw [← hs1_raw'] at hst1
    rcases hst1 with ⟨hs1_live, hs1_mem, hs1_rip', _, hs1_zf, hs1_oth⟩
    have hs1_rip : s1.rip = calleeBase + 0x19#64 := by rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by rw [hs1_mem, hmem]; exact hload0
    have hzf1 : s1.flags.zf = true := by rw [hs1_zf, hrcx]; decide
    have hf6 : cFetch s1 = some ci6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 0x19 ci6
        hs1_load hs1_rip hm.2.2.2.2.2.2.1 (by dsimp [ci6]; omega)
    have hcan6 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
      have h48 : s1.rip + 2#64 + 0x15#64 = calleeBase + BitVec.ofNat 64 48 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h48]; exact bytesLoaded_canonical_at hload0 48 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci6 s1 := ⟨_, rfl⟩
    have hcc_e : Cc.eval .e s1.flags = true := by rw [cc_e_of_zf, hzf1]
    have hs2 : s2 = { s1 with rip := calleeBase + 0x30#64 } := by
      rw [hs2_raw]; dsimp only [ci6]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan6), hcc_e]
      have h30 : s1.rip + BitVec.ofNat 64 2 + 0x15#64 = calleeBase + 0x30#64 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      simp [h30]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = calleeBase + 0x30#64 := by rw [hs2]
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hs1_mem, hmem]
    have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
    have hf14 : cFetch s2 = some (ci14 ca.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x30 (ci14 ca.preset)
        hs2_load hs2_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci14]; omega)
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (ci14 ca.preset) s2 := ⟨_, rfl⟩
    have hst3 := step_lea_q .r8 { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingPaymentsOffset ca.preset) } 7 s2 hs2_live
    have hs3_raw' := hs3_raw; dsimp only [ci14] at hs3_raw'; rw [← hs3_raw'] at hst3
    rcases hst3 with ⟨hs3_live, hs3_mem, hs3_rip', _, hs3_r8, hs3_oth⟩
    have hs3_rip : s3.rip = calleeBase + 0x37#64 := by rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
    have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hs2_load
    have hf15 : cFetch s3 = some (ci15 ca.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 0x37 (ci15 ca.preset)
        hs3_load hs3_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci15]; omega)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (ci15 ca.preset) s3 := ⟨_, rfl⟩
    have hst4 := c_step_mov_reg_imm_d .rcx (BitVec.ofNat 64 (paymentsCount ca.preset)) 5 s3 hs3_live
    have hs4_raw' := hs4_raw; dsimp only [ci15] at hs4_raw'; rw [← hs4_raw'] at hst4
    rcases hst4 with ⟨hs4_live, hs4_mem, hs4_rip', _, hs4_rcx, hs4_oth⟩
    have hs4_rip : s4.rip = calleeBase + 0x3c#64 := by rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
    have hs4_mem' : s4.mem = mem0 := by rw [hs4_mem, hs3_mem, hs2_mem]
    have hs4_rsp : s4.regs.get .rsp = rsp0 := by
      rw [hs4_oth .rsp (by decide), hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
    have hs4_rdi : s4.regs.get .rdi = addr ca.state := by
      rw [hs4_oth .rdi (by decide), hs3_oth .rdi (by decide), hs2, hs1_oth .rdi, hrdi]
    have hs4_rsi : s4.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs4_oth .rsi (by decide), hs3_oth .rsi (by decide), hs2, hs1_oth .rsi, hrsi]
    have hs4_rdx : s4.regs.get .rdx = addr ca.out := by
      rw [hs4_oth .rdx (by decide), hs3_oth .rdx (by decide), hs2, hs1_oth .rdx, hrdx]
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 acc := by
      rw [hs4_oth .rax (by decide), hs3_oth .rax (by decide), hs2, hs1_oth .rax, hrax]
    have hs4_r8 : s4.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.paymentAddr ca 0) := by
      rw [hs4_oth .r8 (by decide), hs3_r8]
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2, hs1_oth .rdi, hrdi,
        show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      unfold GetPendingBalanceToWithdrawForBuilder.paymentAddr
      rw [← BitVec.ofNat_add]; congr 1
    have hs4_rcx' : s4.regs.get .rcx = BitVec.ofNat 64 ((paymentsCount ca.preset - 1) + 1) := by
      rw [hs4_rcx]
      have hcnt : paymentsCount ca.preset - 1 + 1 = paymentsCount ca.preset := by
        cases ca.preset <;> decide
      rw [hcnt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat]
      cases ca.preset <;> decide
    have hpc_ge : paymentsCount ca.preset - 1 + 1 = GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset := by
      cases ca.preset <;> decide
    have hwo_some : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx 0 = some acc := rfl
    rw [hwo_some] at hpo_eq hwo_match
    cases hwo0 : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
    | none => rw [hwo0] at hwo_match; exact False.elim hwo_match
    | some acc0 =>
      rw [hwo0] at hwo_match; subst hwo_match
      have hpo_eq' : GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc 0
          ((paymentsCount ca.preset - 1) + 1) =
          GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca := by
        rwa [hpc_ge]
      obtain ⟨f, trRest, hrunRest, hclRest, hmapRest, haccRest, hncRest, hrspRest⟩ :=
        c_loop2_trace hfetch hload0 hsz hfit_st hfit_out hdisjOut hdisjStack0 hcanonRet hmem_fixed
          (paymentsCount ca.preset - 1) 0 acc s4 (by omega) hacc hpo_eq' hs4_live hs4_mem' hs4_rip
          hs4_rsp hs4_rdi hs4_rsi hs4_rdx hs4_r8 hs4_rcx' hs4_rax
      let pre : List Instr := [ci5, ci6, ci14 ca.preset, ci15 ca.preset]
      let trPre : List (Val × Instr) := [(s.rip, ci5), (s1.rip, ci6), (s2.rip, ci14 ca.preset), (s3.rip, ci15 ca.preset)]
      have hrunPre : Run cFetch s trPre s4 :=
        .step hlive hf5 (hs1_raw ▸ .step hs1_live hf6 (hs2_raw ▸ .step hs2_live hf14
          (hs3_raw ▸ .step hs3_live hf15 (hs4_raw ▸ .nil s4))))
      have hclAll : closes 0 (trPre ++ trRest) = true := by
        simp only [trPre, List.cons_append, List.nil_append]
        repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci5, ci6, ci14, ci15])
          (by simp [isReturn, ci5, ci6, ci14, ci15])]
        exact hclRest
      have hmid_i : cMidAndLoop2Instrs m ca =
          [ci14 ca.preset, ci15 ca.preset] ++
            cLoop2Instrs m ca acc 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) := by
        simp [cMidAndLoop2Instrs, hwo0]
      have hmid_a : cMidAndLoop2Accesses m ca =
          cLoop2Accesses m ca acc 0 (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1) := by
        simp [cMidAndLoop2Accesses, hwo0]
      have hloop_eq : cLoop1Instrs m ca acc idx 0 = [ci5, ci6] := rfl
      have hacc_eq : cLoop1Accesses m ca acc idx 0 = [] := rfl
      have hfold_s4 : pre.foldl (fun st i => X86.step i st) s = s4 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
      have hobs_pre : observe s pre = [(s, ci5), (s1, ci6), (s2, ci14 ca.preset), (s3, ci15 ca.preset)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
      have hpcnt_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset - 1 = paymentsCount ca.preset - 1 := rfl
      refine ⟨f, trPre ++ trRest, Run.append hrunPre hrunRest, hclAll, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, hmapRest, hloop_eq, hmid_i, hpcnt_eq]
        simp only [trPre, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      · rw [hloop_eq, hmid_i, hmid_a, hacc_eq, List.nil_append, hpcnt_eq]
        have hsp : [ci5, ci6] ++ ([ci14 ca.preset, ci15 ca.preset] ++
            cLoop2Instrs m ca acc 0 (paymentsCount ca.preset - 1)) ++ cTailInstrs m ca =
            pre ++ (cLoop2Instrs m ca acc 0 (paymentsCount ca.preset - 1) ++ cTailInstrs m ca) := by
          simp [pre]
        rw [hsp, observe_append, hfold_s4, accessList_append, haccRest]
        rw [hobs_pre]
        simp [accessList, accessOf, dataAccesses, operandAccess, ci5, ci6, ci14, ci15]
      · rw [hloop_eq, hmid_i, hpcnt_eq]
        have hsp : [ci5, ci6] ++ ([ci14 ca.preset, ci15 ca.preset] ++
            cLoop2Instrs m ca acc 0 (paymentsCount ca.preset - 1)) ++ cTailInstrs m ca =
            pre ++ (cLoop2Instrs m ca acc 0 (paymentsCount ca.preset - 1) ++ cTailInstrs m ca) := by
          simp [pre]
        rw [hsp, observe_append, hfold_s4]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp [isCall, ci5, ci6, ci14, ci15]
        · exact hncRest x hx
      · rw [hloop_eq, hmid_i, hpcnt_eq]
        have hsp : [ci5, ci6] ++ ([ci14 ca.preset, ci15 ca.preset] ++
            cLoop2Instrs m ca acc 0 (paymentsCount ca.preset - 1)) ++ cTailInstrs m ca =
            pre ++ (cLoop2Instrs m ca acc 0 (paymentsCount ca.preset - 1) ++ cTailInstrs m ca) := by
          simp [pre]
        rw [hsp, observe_append, hfold_s4]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_oth .rsp, hrsp]
          · rw [hs2, hs1_oth .rsp, hrsp]
          · rw [hs3_oth .rsp (by decide), hs2, hs1_oth .rsp, hrsp]
        · exact hrspRest x hx
  | succ rem' ih =>
    intro idx acc s hsum hacc hpo_eq hwo_match hlive hmem hrip hrsp hrdi hrsi hrdx hr8 hrcx hrax
    have hwb := hw_bounds idx (by omega)
    have hf5 : cFetch s = some ci5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0x16 ci5
        (hmem ▸ hload0) hrip hm.2.2.2.2.2.1 (by dsimp [ci5]; omega)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci5 s := ⟨_, rfl⟩
    have hst1 := step_test_self .rcx 3 s hlive
    have hs1_raw' := hs1_raw; dsimp only [ci5] at hs1_raw'; rw [← hs1_raw'] at hst1
    rcases hst1 with ⟨hs1_live, hs1_mem, hs1_rip', _, hs1_zf, hs1_oth⟩
    have hs1_rip : s1.rip = calleeBase + 0x19#64 := by rw [hs1_rip', hrip, BitVec.add_assoc]; congr 1
    have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by rw [hs1_mem, hmem]; exact hload0
    have hrcx_lt : rem' + 1 < 2 ^ 64 := by
      have hcnt_lt : GetPendingBalanceToWithdrawForBuilder.partCount m ca < 2 ^ 64 := Mem.u64At_lt m _
      omega
    have hrcx_ne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrcx_lt] at this; simp at this
    have hzf1 : s1.flags.zf = false := by rw [hs1_zf, hrcx]; exact decide_eq_false hrcx_ne0
    have hf6 : cFetch s1 = some ci6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 0x19 ci6
        hs1_load hs1_rip hm.2.2.2.2.2.2.1 (by dsimp [ci6]; omega)
    have hcan6 : canonical (s1.rip + 2#64 + 0x15#64) = true := by
      have h48 : s1.rip + 2#64 + 0x15#64 = calleeBase + BitVec.ofNat 64 48 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h48]; exact bytesLoaded_canonical_at hload0 48 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step ci6 s1 := ⟨_, rfl⟩
    have hcc_e : Cc.eval .e s1.flags = false := by rw [cc_e_of_zf, hzf1]
    have hs2 : s2 = { s1 with rip := calleeBase + 0x1b#64 } := by
      rw [hs2_raw]; dsimp only [ci6]
      rw [step_jcc .e 0x15#64 (by simp [Live, hs1_live]) (fun _ => hcan6), hcc_e]
      have h1b : s1.rip + BitVec.ofNat 64 2 = calleeBase + 0x1b#64 := by
        rw [hs1_rip, BitVec.add_assoc]; congr 1
      simp [h1b]
    have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
    have hs2_rip : s2.rip = calleeBase + 0x1b#64 := by rw [hs2]
    have hs2_mem : s2.mem = mem0 := by rw [hs2, hs1_mem, hmem]
    have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
    have hs2_r8 : s2.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx) := by
      rw [hs2, hs1_oth .r8, hr8]
    have hf7 : cFetch s2 = some ci7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 0x1b ci7
        hs2_load hs2_rip hm.2.2.2.2.2.2.2.1 (by dsimp [ci7]; omega)
    have hEa7 : Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
        addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
          GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2_r8, show (0 : Val) = 0#64 from rfl,
        BitVec.add_zero]
      rw [show (0x20#64 : Val) = BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset from rfl,
        ← BitVec.ofNat_add]
    have hRead7 : s2.mem.readSize .q (Ea.addr { base := some .r8, disp := 0x20#64 } s2 (s2.rip + BitVec.ofNat 64 4)) =
        BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx) := by
      rw [hEa7, hs2_mem]; exact readSize_q_of_agree mem0 m _ hwb.1 hwb.2.2.1
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step ci7 s2 := ⟨_, rfl⟩
    have hst3 := c_step_cmp_reg_mem_q .rsi { base := some .r8, disp := 0x20#64 } 4 s2 hs2_live
    have hs3_raw' := hs3_raw; dsimp only [ci7] at hs3_raw'; rw [← hs3_raw'] at hst3
    rcases hst3 with ⟨hs3_live, hs3_mem, hs3_rip', _, hs3_zf, hs3_oth⟩
    have hs3_rip : s3.rip = calleeBase + 0x1f#64 := by rw [hs3_rip', hs2_rip, BitVec.add_assoc]; congr 1
    have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hs2_load
    have hbi_lt : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx < 2 ^ 64 := Mem.u64At_lt m _
    have hb_lt : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca < 2 ^ 64 := Mem.u64At_lt m _
    have hzf3 : s3.flags.zf = decide (GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
      rw [hs3_zf, hRead7, hs2, hs1_oth .rsi, hrsi]
      simp only [decide_eq_decide]
      exact ⟨fun h => by have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbi_lt] at this; exact this.symm,
             fun h => by rw [h]⟩
    have hf8 : cFetch s3 = some ci8 := by
      rw [hfetch]
      exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 0x1f ci8
        hs3_load hs3_rip hm.2.2.2.2.2.2.2.2.1 (by dsimp [ci8]; omega)
    have hcan8 : canonical (s3.rip + 2#64 + 0x06#64) = true := by
      have h39 : s3.rip + 2#64 + 0x06#64 = calleeBase + BitVec.ofNat 64 39 := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h39]; exact bytesLoaded_canonical_at hload0 39 (by rw [hsz]; decide)
    have hr8_next : addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx) + BitVec.ofNat 64 withdrawalMemBytes =
        addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca (idx + 1)) := by
      unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
      rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by unfold withdrawalMemBytes GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes; omega)
    have hrcx_sub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    by_cases hmatch : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m ca idx =
        GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca
    · obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci8 s3 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s3.flags = false := by rw [cc_ne_of_zf, hzf3, decide_eq_true hmatch]; rfl
      have hs4 : s4 = { s3 with rip := calleeBase + 0x21#64 } := by
        rw [hs4_raw]; dsimp only [ci8]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs3_live]) (fun _ => hcan8), hcc_ne]
        have h21 : s3.rip + BitVec.ofNat 64 2 = calleeBase + 0x21#64 := by
          rw [hs3_rip, BitVec.add_assoc]; congr 1
        simp [h21]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = calleeBase + 0x21#64 := by rw [hs4]
      have hs4_mem : s4.mem = mem0 := by rw [hs4, hs3_mem, hs2_mem]
      have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem]; exact hload0
      have hs4_r8 : s4.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx) := by
        rw [hs4, hs3_oth .r8, hs2_r8]
      have hf9 : cFetch s4 = some ci9 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 0x21 ci9
          hs4_load hs4_rip hm.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci9]; omega)
      have hEa9 : Ea.addr { base := some .r8, disp := 0x18#64 } s4 (s4.rip + BitVec.ofNat 64 4) =
          addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
            GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs4_r8, show (0 : Val) = 0#64 from rfl,
          BitVec.add_zero]
        rw [show (0x18#64 : Val) = BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset from rfl,
          ← BitVec.ofNat_add]
      have hRead9 : s4.mem.readSize .q (Ea.addr { base := some .r8, disp := 0x18#64 } s4 (s4.rip + BitVec.ofNat 64 4)) =
          BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
        rw [hEa9, hs4_mem]; exact readSize_q_of_agree mem0 m _ hwb.2.1 hwb.2.2.2
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci9 s4 := ⟨_, rfl⟩
      have hst5 := c_step_add_reg_mem_q .rax { base := some .r8, disp := 0x18#64 } 4 s4 hs4_live
      have hs5_raw' := hs5_raw; dsimp only [ci9] at hs5_raw'; rw [← hs5_raw'] at hst5
      rcases hst5 with ⟨hs5_live, hs5_mem, hs5_rip', _, hs5_rax, hs5_cf, hs5_oth⟩
      have hs5_rip : s5.rip = calleeBase + 0x25#64 := by rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
      have hs5_load : bytesLoaded (cBytes ca.preset) calleeBase s5.mem := by rw [hs5_mem]; exact hs4_load
      have hamt_lt : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64 := Mem.u64At_lt m _
      have hcf5 : s5.flags.cf = decide (2 ^ 64 ≤ acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
        rw [hs5_cf, hRead9, hs4, hs3_oth .rax, hs2, hs1_oth .rax, hrax,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt]
      have hf10 : cFetch s5 = some ci10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s5 0x25 ci10
          hs5_load hs5_rip hm.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci10]; omega)
      have hcan10 : canonical (s5.rip + 2#64 + 0x30#64) = true := by
        have h87 : s5.rip + 2#64 + 0x30#64 = calleeBase + BitVec.ofNat 64 87 := by
          rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h87]; exact bytesLoaded_canonical_at hload0 87 (by rw [hsz]; decide)
      by_cases hstep : acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx < 2 ^ 64
      · obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step ci10 s5 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s5.flags = false := by rw [cc_b_of_cf, hcf5, decide_eq_false (by omega)]
        have hs6 : s6 = { s5 with rip := calleeBase + 0x27#64 } := by
          rw [hs6_raw]; dsimp only [ci10]
          rw [step_jcc .b 0x30#64 (by simp [Live, hs5_live]) (fun _ => hcan10), hcc_b]
          have h27 : s5.rip + BitVec.ofNat 64 2 = calleeBase + 0x27#64 := by
            rw [hs5_rip, BitVec.add_assoc]; congr 1
          simp [h27]
        have hs6_live : s6.ms = none := by rw [hs6]; exact hs5_live
        have hs6_rip : s6.rip = calleeBase + 0x27#64 := by rw [hs6]
        have hs6_mem : s6.mem = mem0 := by rw [hs6, hs5_mem, hs4_mem]
        have hs6_load : bytesLoaded (cBytes ca.preset) calleeBase s6.mem := by rw [hs6_mem]; exact hload0
        have hf11 : cFetch s6 = some ci11 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s6 0x27 ci11
            hs6_load hs6_rip hm.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci11]; omega)
        obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step ci11 s6 := ⟨_, rfl⟩
        have hst7 := c_step_add_reg_imm_q .r8 (BitVec.ofNat 64 withdrawalMemBytes) 4 s6 hs6_live
        have hs7_raw' := hs7_raw; dsimp only [ci11] at hs7_raw'; rw [← hs7_raw'] at hst7
        rcases hst7 with ⟨hs7_live, hs7_mem, hs7_rip', _, hs7_r8, hs7_oth⟩
        have hs7_rip : s7.rip = calleeBase + 0x2b#64 := by rw [hs7_rip', hs6_rip, BitVec.add_assoc]; congr 1
        have hs7_load : bytesLoaded (cBytes ca.preset) calleeBase s7.mem := by rw [hs7_mem]; exact hs6_load
        have hf12 : cFetch s7 = some ci12 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s7 0x2b ci12
            hs7_load hs7_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci12]; omega)
        obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step ci12 s7 := ⟨_, rfl⟩
        have hst8 := c_step_dec_reg_q .rcx 3 s7 hs7_live
        have hs8_raw' := hs8_raw; dsimp only [ci12] at hs8_raw'; rw [← hs8_raw'] at hst8
        rcases hst8 with ⟨hs8_live, hs8_mem, hs8_rip', _, hs8_rcx, _, hs8_oth⟩
        have hs8_rip : s8.rip = calleeBase + 0x2e#64 := by rw [hs8_rip', hs7_rip, BitVec.add_assoc]; congr 1
        have hs8_load : bytesLoaded (cBytes ca.preset) calleeBase s8.mem := by rw [hs8_mem]; exact hs7_load
        have hf13 : cFetch s8 = some ci13 := by
          rw [hfetch]
          exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s8 0x2e ci13
            hs8_load hs8_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci13]; omega)
        have hcan13 : canonical (s8.rip + 2#64 + 0xffffffffffffffe6#64) = true := by
          have h22 : s8.rip + 2#64 + 0xffffffffffffffe6#64 = calleeBase + BitVec.ofNat 64 22 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h22]; exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
        obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step ci13 s8 := ⟨_, rfl⟩
        have hs9 : s9 = { s8 with rip := calleeBase + 0x16#64 } := by
          rw [hs9_raw]; dsimp only [ci13]
          rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs8_live]) hcan13]
          have h16 : s8.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = calleeBase + 0x16#64 := by
            rw [hs8_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp [h16]
        have hs9_mem : s9.mem = mem0 := by rw [hs9, hs8_mem, hs7_mem, hs6_mem]
        have hs9_rsp : s9.regs.get .rsp = rsp0 := by
          rw [hs9, hs8_oth .rsp (by decide), hs7_oth .rsp (by decide), hs6, hs5_oth .rsp (by decide),
            hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
        have hs9_rdi : s9.regs.get .rdi = addr ca.state := by
          rw [hs9, hs8_oth .rdi (by decide), hs7_oth .rdi (by decide), hs6, hs5_oth .rdi (by decide),
            hs4, hs3_oth .rdi, hs2, hs1_oth .rdi, hrdi]
        have hs9_rsi : s9.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
          rw [hs9, hs8_oth .rsi (by decide), hs7_oth .rsi (by decide), hs6, hs5_oth .rsi (by decide),
            hs4, hs3_oth .rsi, hs2, hs1_oth .rsi, hrsi]
        have hs9_rdx : s9.regs.get .rdx = addr ca.out := by
          rw [hs9, hs8_oth .rdx (by decide), hs7_oth .rdx (by decide), hs6, hs5_oth .rdx (by decide),
            hs4, hs3_oth .rdx, hs2, hs1_oth .rdx, hrdx]
        have hs9_r8 : s9.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca (idx + 1)) := by
          rw [hs9, hs8_oth .r8 (by decide), hs7_r8, hs6, hs5_oth .r8 (by decide), hs4_r8]; exact hr8_next
        have hs9_rcx : s9.regs.get .rcx = BitVec.ofNat 64 rem' := by
          rw [hs9, hs8_rcx, hs7_oth .rcx (by decide), hs6, hs5_oth .rcx (by decide), hs4,
            hs3_oth .rcx, hs2, hs1_oth .rcx, hrcx]; exact hrcx_sub
        have hs9_rax : s9.regs.get .rax = BitVec.ofNat 64 (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) := by
          rw [hs9, hs8_oth .rax (by decide), hs7_oth .rax (by decide), hs6, hs5_rax, hRead9, hs4,
            hs3_oth .rax, hs2, hs1_oth .rax, hrax]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hamt_lt, BitVec.toNat_ofNat]
        have hpo_next : (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca
              (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' with
            | some acc1 => GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
                (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
            | none => none) = GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca := by
          rw [← hpo_eq]; simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch, hstep]
        have hwo_next : (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca
              (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' with
            | some acc1 =>
              (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
                  (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
               | some acc0 => acc1 = acc0
               | none => False)
            | none => GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
                (GetPendingBalanceToWithdrawForBuilder.partCount m ca) = none) := by
          dsimp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome] at hwo_match; simp only [hmatch, ite_true, hstep] at hwo_match; exact hwo_match
        obtain ⟨f, trRest, hrunRest, hclRest, hmapRest, haccRest, hncRest, hrspRest⟩ :=
          ih (idx + 1) (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) s9
            (by omega) hstep hpo_next hwo_next (by rw [hs9]; exact hs8_live) hs9_mem (by rw [hs9])
            hs9_rsp hs9_rdi hs9_rsi hs9_rdx hs9_r8 hs9_rcx hs9_rax
        let pre : List Instr := [ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13]
        let trPre : List (Val × Instr) :=
          [(s.rip, ci5), (s1.rip, ci6), (s2.rip, ci7), (s3.rip, ci8), (s4.rip, ci9),
           (s5.rip, ci10), (s6.rip, ci11), (s7.rip, ci12), (s8.rip, ci13)]
        have hrunPre : Run cFetch s trPre s9 :=
          .step hlive hf5 (hs1_raw ▸ .step hs1_live hf6 (hs2_raw ▸ .step hs2_live hf7
            (hs3_raw ▸ .step hs3_live hf8 (hs4_raw ▸ .step hs4_live hf9
              (hs5_raw ▸ .step hs5_live hf10 (hs6_raw ▸ .step hs6_live hf11
                (hs7_raw ▸ .step hs7_live hf12 (hs8_raw ▸ .step hs8_live hf13 (hs9_raw ▸ .nil s9)))))))))
        have hclAll : closes 0 (trPre ++ trRest) = true := by
          simp only [trPre, List.cons_append, List.nil_append]
          repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13])
            (by simp [isReturn, ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13])]
          exact hclRest
        have hloop_eq : cLoop1Instrs m ca acc idx (rem' + 1) =
            pre ++ cLoop1Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' := by
          simp [cLoop1Instrs, hmatch, hstep, pre]
        have hacc_eq : cLoop1Accesses m ca acc idx (rem' + 1) =
            [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
                GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩,
             ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
                GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset), 8⟩] ++
            cLoop1Accesses m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' := by
          simp [cLoop1Accesses, hmatch, hstep]
        have hfold_s9 : pre.foldl (fun st i => X86.step i st) s = s9 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
        have hobs_pre : observe s pre =
            [(s, ci5), (s1, ci6), (s2, ci7), (s3, ci8), (s4, ci9), (s5, ci10), (s6, ci11), (s7, ci12), (s8, ci13)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw, ← hs8_raw]
        refine ⟨f, trPre ++ trRest, Run.append hrunPre hrunRest, hclAll, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hmapRest, hloop_eq, List.append_assoc, List.append_assoc]; simp [trPre, pre]
        · have hsp : cLoop1Instrs m ca acc idx (rem' + 1) ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca =
              pre ++ (cLoop1Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
            rw [hloop_eq]; simp [List.append_assoc]
          rw [hsp, observe_append, hfold_s9, accessList_append, haccRest, hacc_eq, List.append_assoc, List.append_assoc, hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13, Option.getD, Size.bytes, hEa7, hEa9]
        · have hsp : cLoop1Instrs m ca acc idx (rem' + 1) ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca =
              pre ++ (cLoop1Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
            rw [hloop_eq]; simp [List.append_assoc]
          rw [hsp, observe_append, hfold_s9]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [isCall, ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13]
          · exact hncRest x hx
        · have hsp : cLoop1Instrs m ca acc idx (rem' + 1) ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca =
              pre ++ (cLoop1Instrs m ca (acc + GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m ca idx) (idx + 1) rem' ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
            rw [hloop_eq]; simp [List.append_assoc]
          rw [hsp, observe_append, hfold_s9]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_oth .rsp, hrsp]
            · rw [hs2, hs1_oth .rsp, hrsp]
            · rw [hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs6, hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs7_oth .rsp (by decide), hs6, hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs8_oth .rsp (by decide), hs7_oth .rsp (by decide), hs6, hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
          · exact hrspRest x hx
      · -- Overflow in loop1
        obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step ci10 s5 := ⟨_, rfl⟩
        have hcc_b : Cc.eval .b s5.flags = true := by rw [cc_b_of_cf, hcf5, decide_eq_true (by omega)]
        have hs6 : s6 = { s5 with rip := calleeBase + 0x57#64 } := by
          rw [hs6_raw]; dsimp only [ci10]
          rw [step_jcc .b 0x30#64 (by simp [Live, hs5_live]) (fun _ => hcan10), hcc_b]
          have h57 : s5.rip + BitVec.ofNat 64 2 + 0x30#64 = calleeBase + 0x57#64 := by
            rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          simp [h57]
        have hs6_mem : s6.mem = mem0 := by rw [hs6, hs5_mem, hs4_mem]
        have hs6_rsp : s6.regs.get .rsp = rsp0 := by
          rw [hs6, hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
        have hs6_rdx : s6.regs.get .rdx = addr ca.out := by
          rw [hs6, hs5_oth .rdx (by decide), hs4, hs3_oth .rdx, hs2, hs1_oth .rdx, hrdx]
        have hwo_none : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc idx (rem' + 1) = none := by
          simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch, hstep]
        rw [hwo_none] at hpo_eq hwo_match
        have hpo_none : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca = none := hpo_eq.symm
        obtain ⟨f, trT, hrunT, hclT, hmapT, haccT, hncT, hrspT⟩ :=
          c_tail_trace (s := s6) hfetch (hs6_mem ▸ hload0) hsz hfit_out hdisjOut
            (hs6_rsp ▸ hdisjStack0) (hs6_mem ▸ hs6_rsp ▸ hcanonRet) (by rw [hs6]; exact hs5_live) hs6_rdx
            (by rw [hpo_none]; exact show s6.rip = calleeBase + 0x57#64 by rw [hs6])
        let pre : List Instr := [ci5, ci6, ci7, ci8, ci9, ci10]
        let trPre : List (Val × Instr) :=
          [(s.rip, ci5), (s1.rip, ci6), (s2.rip, ci7), (s3.rip, ci8), (s4.rip, ci9), (s5.rip, ci10)]
        have hrunPre : Run cFetch s trPre s6 :=
          .step hlive hf5 (hs1_raw ▸ .step hs1_live hf6 (hs2_raw ▸ .step hs2_live hf7
            (hs3_raw ▸ .step hs3_live hf8 (hs4_raw ▸ .step hs4_live hf9
              (hs5_raw ▸ .step hs5_live hf10 (hs6_raw ▸ .nil s6))))))
        have hclAll : closes 0 (trPre ++ trT) = true := by
          simp only [trPre, List.cons_append, List.nil_append]
          repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci5, ci6, ci7, ci8, ci9, ci10])
            (by simp [isReturn, ci5, ci6, ci7, ci8, ci9, ci10])]
          exact hclT
        have hmid_i : cMidAndLoop2Instrs m ca = [] := by dsimp only [cMidAndLoop2Instrs]; rw [hwo_match]
        have hmid_a : cMidAndLoop2Accesses m ca = [] := by dsimp only [cMidAndLoop2Accesses]; rw [hwo_match]
        have hloop_eq : cLoop1Instrs m ca acc idx (rem' + 1) = pre := by
          simp [cLoop1Instrs, hmatch, hstep, pre]
        have hacc_eq : cLoop1Accesses m ca acc idx (rem' + 1) =
            [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
                GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩,
             ⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
                GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset), 8⟩] := by
          simp [cLoop1Accesses, hmatch, hstep]
        have hfold_s6 : pre.foldl (fun st i => X86.step i st) s = s6 := by
          simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
        have hobs_pre : observe s pre = [(s, ci5), (s1, ci6), (s2, ci7), (s3, ci8), (s4, ci9), (s5, ci10)] := by
          simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
        refine ⟨f, trPre ++ trT, Run.append hrunPre hrunT, hclAll, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, hmapT, hloop_eq, hmid_i, List.append_nil]; simp [trPre, pre]
        · rw [hloop_eq, hmid_i, hmid_a, hacc_eq, List.append_nil, List.append_nil, observe_append, hfold_s6,
            accessList_append, haccT, hs6_rsp, hobs_pre]
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci5, ci6, ci7, ci8, ci9, ci10, Option.getD, Size.bytes, hEa7, hEa9]
        · rw [hloop_eq, hmid_i, List.append_nil, observe_append, hfold_s6]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [isCall, ci5, ci6, ci7, ci8, ci9, ci10]
          · exact hncT x hx
        · rw [hloop_eq, hmid_i, List.append_nil, observe_append, hfold_s6]
          intro x hx; rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [hobs_pre] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hrsp
            · rw [hs1_oth .rsp, hrsp]
            · rw [hs2, hs1_oth .rsp, hrsp]
            · rw [hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
            · rw [hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
          · exact (hrspT x hx).trans hs6_rsp
    · -- No match in loop1
      obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci8 s3 := ⟨_, rfl⟩
      have hcc_ne : Cc.eval .ne s3.flags = true := by rw [cc_ne_of_zf, hzf3, decide_eq_false hmatch]; rfl
      have hs4 : s4 = { s3 with rip := calleeBase + 0x27#64 } := by
        rw [hs4_raw]; dsimp only [ci8]
        rw [step_jcc .ne 0x06#64 (by simp [Live, hs3_live]) (fun _ => hcan8), hcc_ne]
        have h27 : s3.rip + BitVec.ofNat 64 2 + 0x06#64 = calleeBase + 0x27#64 := by
          rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp [h27]
      have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
      have hs4_rip : s4.rip = calleeBase + 0x27#64 := by rw [hs4]
      have hs4_mem : s4.mem = mem0 := by rw [hs4, hs3_mem, hs2_mem]
      have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem]; exact hload0
      have hf11 : cFetch s4 = some ci11 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 0x27 ci11
          hs4_load hs4_rip hm.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci11]; omega)
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci11 s4 := ⟨_, rfl⟩
      have hst5 := c_step_add_reg_imm_q .r8 (BitVec.ofNat 64 withdrawalMemBytes) 4 s4 hs4_live
      have hs5_raw' := hs5_raw; dsimp only [ci11] at hs5_raw'; rw [← hs5_raw'] at hst5
      rcases hst5 with ⟨hs5_live, hs5_mem, hs5_rip', _, hs5_r8, hs5_oth⟩
      have hs5_rip : s5.rip = calleeBase + 0x2b#64 := by rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
      have hs5_load : bytesLoaded (cBytes ca.preset) calleeBase s5.mem := by rw [hs5_mem]; exact hs4_load
      have hf12 : cFetch s5 = some ci12 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s5 0x2b ci12
          hs5_load hs5_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci12]; omega)
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step ci12 s5 := ⟨_, rfl⟩
      have hst6 := c_step_dec_reg_q .rcx 3 s5 hs5_live
      have hs6_raw' := hs6_raw; dsimp only [ci12] at hs6_raw'; rw [← hs6_raw'] at hst6
      rcases hst6 with ⟨hs6_live, hs6_mem, hs6_rip', _, hs6_rcx, _, hs6_oth⟩
      have hs6_rip : s6.rip = calleeBase + 0x2e#64 := by rw [hs6_rip', hs5_rip, BitVec.add_assoc]; congr 1
      have hs6_load : bytesLoaded (cBytes ca.preset) calleeBase s6.mem := by rw [hs6_mem]; exact hs5_load
      have hf13 : cFetch s6 = some ci13 := by
        rw [hfetch]
        exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s6 0x2e ci13
          hs6_load hs6_rip hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp [ci13]; omega)
      have hcan13 : canonical (s6.rip + 2#64 + 0xffffffffffffffe6#64) = true := by
        have h22 : s6.rip + 2#64 + 0xffffffffffffffe6#64 = calleeBase + BitVec.ofNat 64 22 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        rw [h22]; exact bytesLoaded_canonical_at hload0 22 (by rw [hsz]; decide)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step ci13 s6 := ⟨_, rfl⟩
      have hs7 : s7 = { s6 with rip := calleeBase + 0x16#64 } := by
        rw [hs7_raw]; dsimp only [ci13]
        rw [step_jmp_rel 0xffffffffffffffe6#64 (by simp [Live, hs6_live]) hcan13]
        have h16 : s6.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe6#64 = calleeBase + 0x16#64 := by
          rw [hs6_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
        simp [h16]
      have hs7_mem : s7.mem = mem0 := by rw [hs7, hs6_mem, hs5_mem, hs4_mem]
      have hs7_rsp : s7.regs.get .rsp = rsp0 := by
        rw [hs7, hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
      have hs7_rdi : s7.regs.get .rdi = addr ca.state := by
        rw [hs7, hs6_oth .rdi (by decide), hs5_oth .rdi (by decide), hs4, hs3_oth .rdi, hs2, hs1_oth .rdi, hrdi]
      have hs7_rsi : s7.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
        rw [hs7, hs6_oth .rsi (by decide), hs5_oth .rsi (by decide), hs4, hs3_oth .rsi, hs2, hs1_oth .rsi, hrsi]
      have hs7_rdx : s7.regs.get .rdx = addr ca.out := by
        rw [hs7, hs6_oth .rdx (by decide), hs5_oth .rdx (by decide), hs4, hs3_oth .rdx, hs2, hs1_oth .rdx, hrdx]
      have hs7_r8 : s7.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca (idx + 1)) := by
        rw [hs7, hs6_oth .r8 (by decide), hs5_r8, hs4, hs3_oth .r8, hs2_r8]; exact hr8_next
      have hs7_rcx : s7.regs.get .rcx = BitVec.ofNat 64 rem' := by
        rw [hs7, hs6_rcx, hs5_oth .rcx (by decide), hs4, hs3_oth .rcx, hs2, hs1_oth .rcx, hrcx]; exact hrcx_sub
      have hs7_rax : s7.regs.get .rax = BitVec.ofNat 64 acc := by
        rw [hs7, hs6_oth .rax (by decide), hs5_oth .rax (by decide), hs4, hs3_oth .rax, hs2, hs1_oth .rax, hrax]
      have hpo_next : (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc (idx + 1) rem' with
          | some acc1 => GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
              (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
          | none => none) = GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca := by
        rw [← hpo_eq]; simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch]
      have hwo_next : (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca acc (idx + 1) rem' with
          | some acc1 =>
            (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
                (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
             | some acc0 => acc1 = acc0
             | none => False)
          | none => GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
              (GetPendingBalanceToWithdrawForBuilder.partCount m ca) = none) := by
        simpa [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, hmatch] using hwo_match
      obtain ⟨f, trRest, hrunRest, hclRest, hmapRest, haccRest, hncRest, hrspRest⟩ :=
        ih (idx + 1) acc s7 (by omega) hacc hpo_next hwo_next (by rw [hs7]; exact hs6_live) hs7_mem
          (by rw [hs7]) hs7_rsp hs7_rdi hs7_rsi hs7_rdx hs7_r8 hs7_rcx hs7_rax
      let pre : List Instr := [ci5, ci6, ci7, ci8, ci11, ci12, ci13]
      let trPre : List (Val × Instr) :=
        [(s.rip, ci5), (s1.rip, ci6), (s2.rip, ci7), (s3.rip, ci8), (s4.rip, ci11), (s5.rip, ci12), (s6.rip, ci13)]
      have hrunPre : Run cFetch s trPre s7 :=
        .step hlive hf5 (hs1_raw ▸ .step hs1_live hf6 (hs2_raw ▸ .step hs2_live hf7
          (hs3_raw ▸ .step hs3_live hf8 (hs4_raw ▸ .step hs4_live hf11
            (hs5_raw ▸ .step hs5_live hf12 (hs6_raw ▸ .step hs6_live hf13 (hs7_raw ▸ .nil s7)))))))
      have hclAll : closes 0 (trPre ++ trRest) = true := by
        simp only [trPre, List.cons_append, List.nil_append]
        repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci5, ci6, ci7, ci8, ci11, ci12, ci13])
          (by simp [isReturn, ci5, ci6, ci7, ci8, ci11, ci12, ci13])]
        exact hclRest
      have hloop_eq : cLoop1Instrs m ca acc idx (rem' + 1) =
          pre ++ cLoop1Instrs m ca acc (idx + 1) rem' := by
        simp [cLoop1Instrs, hmatch, pre]
      have hacc_eq : cLoop1Accesses m ca acc idx (rem' + 1) =
          [⟨false, addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca idx +
              GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset), 8⟩] ++
          cLoop1Accesses m ca acc (idx + 1) rem' := by
        simp [cLoop1Accesses, hmatch]
      have hfold_s7 : pre.foldl (fun st i => X86.step i st) s = s7 := by
        simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hobs_pre : observe s pre =
          [(s, ci5), (s1, ci6), (s2, ci7), (s3, ci8), (s4, ci11), (s5, ci12), (s6, ci13)] := by
        simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw]
      refine ⟨f, trPre ++ trRest, Run.append hrunPre hrunRest, hclAll, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, hmapRest, hloop_eq, List.append_assoc, List.append_assoc]; simp [trPre, pre]
      · have hsp : cLoop1Instrs m ca acc idx (rem' + 1) ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca =
            pre ++ (cLoop1Instrs m ca acc (idx + 1) rem' ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
          rw [hloop_eq]; simp [List.append_assoc]
        rw [hsp, observe_append, hfold_s7, accessList_append, haccRest, hacc_eq, List.append_assoc, List.append_assoc, hobs_pre]
        simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.append_assoc, accessOf, dataAccesses, operandAccess, ci5, ci6, ci7, ci8, ci11, ci12, ci13, Option.getD, Size.bytes, hEa7]
      · have hsp : cLoop1Instrs m ca acc idx (rem' + 1) ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca =
            pre ++ (cLoop1Instrs m ca acc (idx + 1) rem' ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
          rw [hloop_eq]; simp [List.append_assoc]
        rw [hsp, observe_append, hfold_s7]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [isCall, ci5, ci6, ci7, ci8, ci11, ci12, ci13]
        · exact hncRest x hx
      · have hsp : cLoop1Instrs m ca acc idx (rem' + 1) ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca =
            pre ++ (cLoop1Instrs m ca acc (idx + 1) rem' ++ cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
          rw [hloop_eq]; simp [List.append_assoc]
        rw [hsp, observe_append, hfold_s7]
        intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hs1_oth .rsp, hrsp]
          · rw [hs2, hs1_oth .rsp, hrsp]
          · rw [hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
          · rw [hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
          · rw [hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
          · rw [hs6_oth .rsp (by decide), hs5_oth .rsp (by decide), hs4, hs3_oth .rsp, hs2, hs1_oth .rsp, hrsp]
        · exact hrspRest x hx

set_option maxHeartbeats 3200000 in
private theorem callee_trace_info {cFetch : Cpu → Option Instr}
    {m : CMemory} {ca : CArgs} {calleeBase : Val} {s f : Cpu} {tr : List (Val × Instr)}
    (hcEnt : GetPendingBalanceToWithdrawForBuilder.entry m ca)
    (hfetch : cFetch = fetchAt (cBytes ca.preset) (cInstrAt ca.preset) calleeBase)
    (hload0 : bytesLoaded (cBytes ca.preset) calleeBase s.mem)
    (hlive : s.ms = none)
    (hrip : s.rip = calleeBase + 0#64)
    (hmem_read : ∀ p, GetPendingBalanceToWithdrawForBuilder.readable m ca p → s.mem.read p = m p)
    (hrdi : s.regs.get .rdi = addr ca.state)
    (hrsi : s.regs.get .rsi = addr ca.builderIndex)
    (hrdx : s.regs.get .rdx = addr ca.out)
    (hdisjOut : ∀ k < 93, ¬Within ca.out 8 (calleeBase + BitVec.ofNat 64 k))
    (hdisjStack : ∀ j < 8, ¬Within ca.out 8 (s.regs.get .rsp + BitVec.ofNat 64 j))
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run cFetch s tr f)
    (hcl : closes 0 tr = true) :
    tr.map Prod.snd = cFullInstrs m ca ∧
    accessList (observe s (cFullInstrs m ca)) = cFullAccesses m ca (s.regs.get .rsp) ∧
    (∀ x ∈ observe s (cFullInstrs m ca), isCall x.2 = false) ∧
    (∀ x ∈ observe s (cFullInstrs m ca), x.1.regs.get .rsp = s.regs.get .rsp) := by
  have hm := cInstrAt_matches ca.preset
  have hsz : (cBytes ca.preset).size = 93 := cBytes_size ca.preset
  obtain ⟨_, hfit_st, _, _, hfit_w, _, hbidx_fit, _, hfit_out, _, _, _⟩ := hcEnt
  have hfit_cnt : Fits (ca.state + builderPendingWithdrawalsCountOffset ca.preset) 8 := by
    have hle : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset + 8 ≤
        GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset := by
      cases ca.preset <;> decide
    unfold Fits at hfit_st ⊢
    dsimp only [builderPendingWithdrawalsCountOffset]
    omega
  have hfit_off : Fits (ca.state + builderPendingWithdrawalsOffset ca.preset) 8 := by
    have hle : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset + 8 ≤
        GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset := by
      cases ca.preset <;> decide
    unfold Fits at hfit_st ⊢
    dsimp only [builderPendingWithdrawalsOffset]
    omega
  have hf0 : cFetch s = some ci0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s 0 ci0
      hload0 hrip hm.1 (by dsimp [ci0]; omega)
  have hEa0 : Ea.addr { base := some .rsi } s (s.rip + BitVec.ofNat 64 3) = addr ca.builderIndex := by
    simp [Ea.addr, Ea.offset, hrsi]
  have hRead0 : s.mem.readSize .q (addr ca.builderIndex) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    apply readSize_q_of_agree s.mem m ca.builderIndex hbidx_fit
    intro j hj; apply hmem_read; right; right
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hbidx_fit; omega)]; omega
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step ci0 s := ⟨_, rfl⟩
  have hs1 : s1 = { s with
      regs := s.regs.set .rsi (BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca)),
      rip := calleeBase + 0x03#64 } := by
    rw [hs1_raw]; dsimp only [ci0]
    rw [c_step_mov_reg_mem_q .rsi { base := some .rsi } 3 s hlive rfl, hEa0, hRead0]
    have h3 : s.rip + BitVec.ofNat 64 3 = calleeBase + 0x03#64 := by rw [hrip, BitVec.add_assoc]; congr 1
    rw [h3]
  have hs1_live : s1.ms = none := by rw [hs1]; exact hlive
  have hs1_rip : s1.rip = calleeBase + 0x03#64 := by rw [hs1]
  have hs1_mem : s1.mem = s.mem := by rw [hs1]
  have hs1_load : bytesLoaded (cBytes ca.preset) calleeBase s1.mem := by rw [hs1_mem]; exact hload0
  have hf1 : cFetch s1 = some (ci1 ca.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s1 3 (ci1 ca.preset)
      hs1_load hs1_rip hm.2.1 (by dsimp [ci1]; omega)
  have hEa1 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsCountOffset ca.preset) }
      s1 (s1.rip + BitVec.ofNat 64 7) = addr (ca.state + builderPendingWithdrawalsCountOffset ca.preset) := by
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs1,
      regs_set_ne _ .rsi .rdi (by decide), hrdi, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
  have hRead1 : s1.mem.readSize .q (addr (ca.state + builderPendingWithdrawalsCountOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) := by
    rw [hs1_mem]
    apply readSize_q_of_agree s.mem m _ hfit_cnt
    intro j hj; apply hmem_read; left
    have hle : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset ca.preset + 8 ≤ GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset := by
      cases ca.preset <;> decide
    dsimp only [builderPendingWithdrawalsCountOffset] at *
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_cnt; omega)]; omega
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step (ci1 ca.preset) s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rcx (BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca)),
      rip := calleeBase + 0x0a#64 } := by
    rw [hs2_raw]; dsimp only [ci1]
    rw [c_step_mov_reg_mem_q .rcx _ 7 s1 hs1_live rfl, hEa1, hRead1]
    have ha : s1.rip + BitVec.ofNat 64 7 = calleeBase + 0x0a#64 := by rw [hs1_rip, BitVec.add_assoc]; congr 1
    rw [ha]
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs1_live
  have hs2_rip : s2.rip = calleeBase + 0x0a#64 := by rw [hs2]
  have hs2_mem : s2.mem = s.mem := by rw [hs2, hs1_mem]
  have hs2_load : bytesLoaded (cBytes ca.preset) calleeBase s2.mem := by rw [hs2_mem]; exact hload0
  have hf2 : cFetch s2 = some (ci2 ca.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s2 10 (ci2 ca.preset)
      hs2_load hs2_rip hm.2.2.1 (by dsimp [ci2]; omega)
  have hEa2 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (builderPendingWithdrawalsOffset ca.preset) }
      s2 (s2.rip + BitVec.ofNat 64 7) = addr (ca.state + builderPendingWithdrawalsOffset ca.preset) := by
    simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hs2,
      regs_set_ne _ .rcx .rdi (by decide), hs1, regs_set_ne _ .rsi .rdi (by decide),
      hrdi, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_add]
  have hRead2 : s2.mem.readSize .q (addr (ca.state + builderPendingWithdrawalsOffset ca.preset)) =
      BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca) := by
    rw [hs2_mem]
    apply readSize_q_of_agree s.mem m _ hfit_off
    intro j hj; apply hmem_read; left
    have hle : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset ca.preset + 8 ≤ GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes ca.preset := by
      cases ca.preset <;> decide
    dsimp only [builderPendingWithdrawalsOffset] at *
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_off; omega)]; omega
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step (ci2 ca.preset) s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      regs := s2.regs.set .r8 (BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partOffset m ca)),
      rip := calleeBase + 0x11#64 } := by
    rw [hs3_raw]; dsimp only [ci2]
    rw [c_step_mov_reg_mem_q .r8 _ 7 s2 hs2_live rfl, hEa2, hRead2]
    have h11 : s2.rip + BitVec.ofNat 64 7 = calleeBase + 0x11#64 := by rw [hs2_rip, BitVec.add_assoc]; congr 1
    rw [h11]
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = calleeBase + 0x11#64 := by rw [hs3]
  have hs3_mem : s3.mem = s.mem := by rw [hs3, hs2_mem]
  have hs3_load : bytesLoaded (cBytes ca.preset) calleeBase s3.mem := by rw [hs3_mem]; exact hload0
  have hf3 : cFetch s3 = some ci3 := by
    rw [hfetch]
    exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s3 17 ci3
      hs3_load hs3_rip hm.2.2.2.1 (by dsimp [ci3]; omega)
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step ci3 s3 := ⟨_, rfl⟩
  have hst4 := step_add_reg_reg_q .r8 .rdi 3 s3 hs3_live
  have hs4_raw' := hs4_raw; dsimp only [ci3] at hs4_raw'; rw [← hs4_raw'] at hst4
  rcases hst4 with ⟨hs4_live, hs4_mem, hs4_rip', _, hs4_r8, hs4_oth⟩
  have hs4_rip : s4.rip = calleeBase + 0x14#64 := by rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_load : bytesLoaded (cBytes ca.preset) calleeBase s4.mem := by rw [hs4_mem, hs3_mem]; exact hload0
  have hf4 : cFetch s4 = some ci4 := by
    rw [hfetch]
    exact fetchAt_of_loaded (cBytes ca.preset) (cInstrAt ca.preset) calleeBase s4 20 ci4
      hs4_load hs4_rip hm.2.2.2.2.1 (by dsimp [ci4]; omega)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step ci4 s4 := ⟨_, rfl⟩
  have hst5 := step_xor_d_self .rax 2 s4 hs4_live
  have hs5_raw' := hs5_raw; dsimp only [ci4] at hs5_raw'; rw [← hs5_raw'] at hst5
  rcases hst5 with ⟨hs5_live, hs5_mem, hs5_rip', _, hs5_rax, hs5_oth⟩
  have hs5_rip : s5.rip = calleeBase + 0x16#64 := by rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
  have hs5_mem' : s5.mem = s.mem := by rw [hs5_mem, hs4_mem, hs3_mem]
  have hs5_rsp : s5.regs.get .rsp = s.regs.get .rsp := by
    rw [hs5_oth .rsp (by decide), hs4_oth .rsp (by decide), hs3, hs2, hs1]
    simp only [regs_set_ne _ .r8 .rsp (by decide), regs_set_ne _ .rcx .rsp (by decide),
      regs_set_ne _ .rsi .rsp (by decide)]
  have hs5_rdi : s5.regs.get .rdi = addr ca.state := by
    rw [hs5_oth .rdi (by decide), hs4_oth .rdi (by decide), hs3, hs2, hs1]
    simp only [regs_set_ne _ .r8 .rdi (by decide), regs_set_ne _ .rcx .rdi (by decide),
      regs_set_ne _ .rsi .rdi (by decide), hrdi]
  have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderIndexVal m ca) := by
    rw [hs5_oth .rsi (by decide), hs4_oth .rsi (by decide), hs3, hs2, hs1]
    simp only [regs_set_ne _ .r8 .rsi (by decide), regs_set_ne _ .rcx .rsi (by decide), regs_set_same]
  have hs5_rdx : s5.regs.get .rdx = addr ca.out := by
    rw [hs5_oth .rdx (by decide), hs4_oth .rdx (by decide), hs3, hs2, hs1]
    simp only [regs_set_ne _ .r8 .rdx (by decide), regs_set_ne _ .rcx .rdx (by decide),
      regs_set_ne _ .rsi .rdx (by decide), hrdx]
  have hs5_r8 : s5.regs.get .r8 = addr (GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m ca 0) := by
    rw [hs5_oth .r8 (by decide), hs4_r8, hs3, hs2, hs1]
    simp only [regs_set_ne _ .r8 .rdi (by decide),
      regs_set_ne _ .rcx .rdi (by decide), regs_set_ne _ .rsi .rdi (by decide),
      regs_set_same, hrdi]
    unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr
      GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes
    dsimp only [addr]
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) := by
    rw [hs5_oth .rcx (by decide), hs4_oth .rcx (by decide), hs3, hs2]
    simp only [regs_set_ne _ .r8 .rcx (by decide), regs_set_same]
  have hpo_eq : (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
      | some acc1 => GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m ca acc1 0
          (GetPendingBalanceToWithdrawForBuilder.paymentsCount ca.preset)
      | none => none) = GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca := rfl
  have hwo_match : (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
        (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
      | some acc1 =>
        (match GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
            (GetPendingBalanceToWithdrawForBuilder.partCount m ca) with
         | some acc0 => acc1 = acc0
         | none => False)
      | none => GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
          (GetPendingBalanceToWithdrawForBuilder.partCount m ca) = none) := by
    cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m ca 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m ca) <;> rfl
  obtain ⟨f0, trL, hrunL, hclL, hmapL, haccL, hncL, hrspL⟩ :=
    c_loop1_trace hfetch hload0 hsz hfit_st hfit_w hfit_out hdisjOut hdisjStack hcanonRet
      (fun p hp => hmem_read p (Or.inl hp)) (fun p hp => hmem_read p (Or.inr (Or.inl hp)))
      (GetPendingBalanceToWithdrawForBuilder.partCount m ca) 0 0 s5 (Nat.zero_add _) (by decide) hpo_eq hwo_match
      hs5_live hs5_mem' hs5_rip hs5_rsp hs5_rdi hs5_rsi hs5_rdx hs5_r8 hs5_rcx hs5_rax
  let pre : List Instr := [ci0, ci1 ca.preset, ci2 ca.preset, ci3, ci4]
  let trPre : List (Val × Instr) :=
    [(s.rip, ci0), (s1.rip, ci1 ca.preset), (s2.rip, ci2 ca.preset), (s3.rip, ci3), (s4.rip, ci4)]
  have hrunPre : Run cFetch s trPre s5 :=
    .step hlive hf0 (hs1_raw ▸ .step hs1_live hf1 (hs2_raw ▸ .step hs2_live hf2
      (hs3_raw ▸ .step hs3_live hf3 (hs4_raw ▸ .step hs4_live hf4 (hs5_raw ▸ .nil s5)))))
  have hrun0 := Run.append hrunPre hrunL
  have hcl0 : closes 0 (trPre ++ trL) = true := by
    simp only [trPre, List.cons_append, List.nil_append]
    repeat' rw [closes_prefix_noncall_nonret (by simp [isCall, ci0, ci1, ci2, ci3, ci4])
      (by simp [isReturn, ci0, ci1, ci2, ci3, ci4])]
    exact hclL
  obtain ⟨htr_eq, _⟩ := closes_unique hrun hcl hrun0 hcl0
  subst htr_eq
  have hmap0 : (trPre ++ trL).map Prod.snd = cFullInstrs m ca := by
    rw [List.map_append, hmapL]
    dsimp only [trPre, cFullInstrs]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
  have hfold_s5 : pre.foldl (fun st i => X86.step i st) s = s5 := by
    simp [pre, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hobs_pre : observe s pre = [(s, ci0), (s1, ci1 ca.preset), (s2, ci2 ca.preset), (s3, ci3), (s4, ci4)] := by
    simp [pre, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
  have hsplit : cFullInstrs m ca = pre ++
      (cLoop1Instrs m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ++
        cMidAndLoop2Instrs m ca ++ cTailInstrs m ca) := by
    dsimp only [cFullInstrs, pre]; rfl
  refine ⟨hmap0, ?_, ?_, ?_⟩
  · have ha0 : accessOf ci0 s = [⟨false, addr ca.builderIndex, 8⟩] := by
      simp only [accessOf, dataAccesses, operandAccess, ci0, Option.getD, Size.bytes, hEa0]
      rfl
    have ha1 : accessOf (ci1 ca.preset) s1 = [⟨false, addr (ca.state + builderPendingWithdrawalsCountOffset ca.preset), 8⟩] := by
      simp only [accessOf, dataAccesses, operandAccess, ci1, Option.getD, Size.bytes, hEa1]
      rfl
    have ha2 : accessOf (ci2 ca.preset) s2 = [⟨false, addr (ca.state + builderPendingWithdrawalsOffset ca.preset), 8⟩] := by
      simp only [accessOf, dataAccesses, operandAccess, ci2, Option.getD, Size.bytes, hEa2]
      rfl
    have ha3 : accessOf ci3 s3 = [] := rfl
    have ha4 : accessOf ci4 s4 = [] := rfl
    rw [hsplit, observe_append, hfold_s5, accessList_append, haccL, hobs_pre]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha0, ha1, ha2, ha3, ha4, List.cons_append, List.nil_append]
    rfl
  · rw [hsplit, observe_append, hfold_s5]
    intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [hobs_pre] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [isCall, ci0, ci1, ci2, ci3, ci4]
    · exact hncL x hx
  · rw [hsplit, observe_append, hfold_s5]
    intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [hobs_pre] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [hs1]; exact regs_set_ne _ .rsi .rsp (by decide) _
      · rw [hs2, hs1]; simp only [regs_set_ne _ .rcx .rsp (by decide), regs_set_ne _ .rsi .rsp (by decide)]
      · rw [hs3, hs2, hs1]; simp only [regs_set_ne _ .r8 .rsp (by decide), regs_set_ne _ .rcx .rsp (by decide), regs_set_ne _ .rsi .rsp (by decide)]
      · rw [hs4_oth .rsp (by decide), hs3, hs2, hs1]; simp only [regs_set_ne _ .r8 .rsp (by decide), regs_set_ne _ .rcx .rsp (by decide), regs_set_ne _ .rsi .rsp (by decide)]
    · exact hrspL x hx

/-! ### Full Caller Evaluation (`eval_fn`) -/

private def cLoop1Accesses_caller (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → List DataAccess
  | _, _, 0 => []
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = a.builderIndex then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩,
         ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩] ++
          cLoop1Accesses_caller m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else
        [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩,
         ⟨false, addr (withdrawalAddr m a idx + withdrawalAmountOffset), 8⟩]
    else
      [⟨false, addr (withdrawalAddr m a idx + withdrawalBuilderIndexOffset), 8⟩] ++
        cLoop1Accesses_caller m a acc (idx + 1) rem

private def cLoop2Accesses_caller (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → List DataAccess
  | _, idx, 0 =>
    let rdIdx : DataAccess :=
      ⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩
    if paymentBuilderIndex m a idx = a.builderIndex then
      [rdIdx, ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩]
    else [rdIdx]
  | acc, idx, rem + 1 =>
    if paymentBuilderIndex m a idx = a.builderIndex then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩,
         ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩] ++
          cLoop2Accesses_caller m a (acc + paymentAmount m a idx) (idx + 1) rem
      else
        [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩,
         ⟨false, addr (paymentAddr a idx + paymentAmountOffset), 8⟩]
    else
      [⟨false, addr (paymentAddr a idx + paymentBuilderIndexOffset), 8⟩] ++
        cLoop2Accesses_caller m a acc (idx + 1) rem

private def cMidAndLoop2Accesses_caller (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let total1 := pendingWithdrawalsSum m a 0 (withdrawalsCount m a)
  if total1 < 2 ^ 64 then
    cLoop2Accesses_caller m a total1 0 (paymentsCount a.preset - 1)
  else []

private def cTailAccesses_caller (m : Lantern.Reference.Memory) (a : Args) (outPtr : Nat) (rsp : Val) : List DataAccess :=
  match pendingOutcome m a with
  | some _ => [⟨true, addr outPtr, 8⟩, ⟨false, rsp, 8⟩]
  | none => [⟨false, rsp, 8⟩]

private def cFullAccesses_caller (m : Lantern.Reference.Memory) (a : Args) (outPtr : Nat) (rsp : Val) : List DataAccess :=
  let idxPtr := (rsp + 8#64).toNat
  [⟨false, addr idxPtr, 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsCountOffset a.preset), 8⟩,
   ⟨false, addr (a.state + builderPendingWithdrawalsOffset a.preset), 8⟩] ++
  cLoop1Accesses_caller m a 0 0 (withdrawalsCount m a) ++
  cMidAndLoop2Accesses_caller m a ++
  cTailAccesses_caller m a outPtr rsp

private def preAccesses (a : Args) (rsp0 : Val) : List DataAccess :=
  [⟨true, addr (rsp0.toNat - 24), 8⟩, ⟨true, addr (rsp0.toNat - 16), 8⟩,
   ⟨false, addr a.builderIndexPtr, 8⟩, ⟨true, rsp0 - 40#64, 8⟩, ⟨true, rsp0 - 48#64, 8⟩]

private def fullAccesses (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  let idxPtr := (rsp0 - 40#64).toNat
  let outPtr := (rsp0 - 32#64).toNat
  preAccesses a rsp0 ++
  cFullAccesses_caller m a outPtr (rsp0 - 48#64) ++
  match pendingOutcome m a with
  | none => [⟨false, rsp0, 8⟩]
  | some _ =>
    [⟨false, addr (rsp0.toNat - 24), 8⟩,
     ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
     ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
     ⟨false, addr idxPtr, 8⟩,
     ⟨false, addr (builderAddr m a a.builderIndex + builderBalanceOffset), 8⟩,
     ⟨false, addr outPtr, 8⟩,
     ⟨false, addr (rsp0.toNat - 16), 8⟩,
     ⟨true, addr a.out, 8⟩, ⟨false, rsp0, 8⟩]

private theorem u64At_eq_of_sameBytes {m m' : Lantern.Reference.Memory} {base len : Nat}
    (hagree : SameBytes m m' base len) {off : Nat} (hoff : off + 8 ≤ len) :
    u64At m' (base + off) = u64At m (base + off) :=
  u64At_eq_of_agree m' m (base + off) (fun j hj => by
    have := hagree (off + j) (by omega)
    simpa [addr_add_nat, Nat.add_assoc] using this)

private theorem cFullAccesses_congr {m m' : Lantern.Reference.Memory} {a : Args}
    {idxPtr outPtr : Nat} {rsp0 : Val}
    (_hrsp_ge : 48 ≤ rsp0.toNat)
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    (hagree_w : SameBytes m m' (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsCount m a))
    (_hfit_w : Fits (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsCount m a))
    (hidx_val : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' (toPendingArgs a idxPtr outPtr) = a.builderIndex)
    (hidx_eq : idxPtr = (rsp0 - 48#64 + 8#64).toNat) :
    cFullAccesses m' (toPendingArgs a idxPtr outPtr) (rsp0 - 48#64) =
      cFullAccesses_caller m a outPtr (rsp0 - 48#64) := by
  let ca := toPendingArgs a idxPtr outPtr
  have hwOff : GetPendingBalanceToWithdrawForBuilder.partOffset m' ca = withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
    dsimp only [ca, toPendingArgs]
    exact u64At_eq_of_sameBytes hagree_fixed (by cases a.preset <;> decide)
  have hwCnt : GetPendingBalanceToWithdrawForBuilder.partCount m' ca = withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsCount
    dsimp only [ca, toPendingArgs]
    exact u64At_eq_of_sameBytes hagree_fixed (by cases a.preset <;> decide)
  have hwa : ∀ i, GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m' ca i = withdrawalAddr m a i := by
    intro i; unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr withdrawalAddr
    rw [hwOff]; rfl
  have hwi : ∀ i < withdrawalsCount m a,
      GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m' ca i = withdrawalBuilderIndex m a i := by
    intro i hi
    unfold GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex withdrawalBuilderIndex
    rw [hwa i]
    unfold withdrawalAddr
    have hi8 : withdrawalMemBytes * i + withdrawalBuilderIndexOffset + 8 ≤ withdrawalMemBytes * withdrawalsCount m a := by
      dsimp only [withdrawalMemBytes, withdrawalBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes, GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset]
      have hmul : 40 * (i + 1) ≤ 40 * withdrawalsCount m a := Nat.mul_le_mul_left 40 hi
      omega
    rw [Nat.add_assoc]
    exact u64At_eq_of_sameBytes hagree_w hi8
  have hwamt : ∀ i < withdrawalsCount m a,
      GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m' ca i = withdrawalAmount m a i := by
    intro i hi
    unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAmount withdrawalAmount
    rw [hwa i]
    unfold withdrawalAddr
    have hi8 : withdrawalMemBytes * i + withdrawalAmountOffset + 8 ≤ withdrawalMemBytes * withdrawalsCount m a := by
      dsimp only [withdrawalMemBytes, withdrawalAmountOffset, GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes, GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset]
      have hmul : 40 * (i + 1) ≤ 40 * withdrawalsCount m a := Nat.mul_le_mul_left 40 hi
      omega
    rw [Nat.add_assoc]
    exact u64At_eq_of_sameBytes hagree_w hi8
  have hpi : ∀ i < paymentsCount a.preset,
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m' ca i = paymentBuilderIndex m a i := by
    intro i hi
    unfold GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex paymentBuilderIndex
      GetPendingBalanceToWithdrawForBuilder.paymentAddr paymentAddr
    dsimp only [ca, toPendingArgs]
    have hi8 : builderPendingPaymentsOffset a.preset + paymentMemBytes * i + paymentBuilderIndexOffset + 8 ≤ beaconStateMinBytes a.preset := by
      have hpay : builderPendingPaymentsOffset a.preset + 0x38 * paymentsCount a.preset ≤ beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      dsimp only [builderPendingPaymentsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, paymentMemBytes, paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset] at *
      have hmul : 0x38 * (i + 1) ≤ 0x38 * paymentsCount a.preset := Nat.mul_le_mul_left 0x38 hi
      omega
    rw [Nat.add_assoc, Nat.add_assoc]
    exact u64At_eq_of_sameBytes hagree_fixed (by cases hpr : a.preset <;> (dsimp only [GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, builderPendingPaymentsOffset, GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, paymentMemBytes, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset, paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset, paymentAmountOffset, beaconStateMinBytes] at hi8 ⊢; simp only [hpr] at hi8 ⊢; omega))
  have hpamt : ∀ i < paymentsCount a.preset,
      GetPendingBalanceToWithdrawForBuilder.paymentAmount m' ca i = paymentAmount m a i := by
    intro i hi
    unfold GetPendingBalanceToWithdrawForBuilder.paymentAmount paymentAmount
      GetPendingBalanceToWithdrawForBuilder.paymentAddr paymentAddr
    dsimp only [ca, toPendingArgs]
    have hi8 : builderPendingPaymentsOffset a.preset + paymentMemBytes * i + paymentAmountOffset + 8 ≤ beaconStateMinBytes a.preset := by
      have hpay : builderPendingPaymentsOffset a.preset + 0x38 * paymentsCount a.preset ≤ beaconStateMinBytes a.preset := by
        cases a.preset <;> decide
      dsimp only [builderPendingPaymentsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, paymentMemBytes, paymentAmountOffset, GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset] at *
      have hmul : 0x38 * (i + 1) ≤ 0x38 * paymentsCount a.preset := Nat.mul_le_mul_left 0x38 hi
      omega
    rw [Nat.add_assoc, Nat.add_assoc]
    exact u64At_eq_of_sameBytes hagree_fixed (by cases hpr : a.preset <;> (dsimp only [GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, builderPendingPaymentsOffset, GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, paymentMemBytes, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset, paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset, paymentAmountOffset, beaconStateMinBytes] at hi8 ⊢; simp only [hpr] at hi8 ⊢; omega))
  have hl1 : ∀ rem acc idx, idx + rem ≤ withdrawalsCount m a →
      cLoop1Accesses m' ca acc idx rem = cLoop1Accesses_caller m a acc idx rem := by
    intro rem; induction rem with
    | zero => intro acc idx _; rfl
    | succ rem ih =>
      intro acc idx hle
      have hi : idx < withdrawalsCount m a := by omega
      dsimp only [cLoop1Accesses, cLoop1Accesses_caller]
      rw [hwi idx hi, hwamt idx hi, hwa idx, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
      simp only [withdrawalBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset,
        withdrawalAmountOffset, GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset]
      by_cases h1 : withdrawalBuilderIndex m a idx = a.builderIndex
      · simp only [h1, ite_true]
        by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
        · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]; rfl
        · simp only [h2, ite_false]
      · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]; rfl
  have hl2 : ∀ rem acc idx, idx + rem < paymentsCount a.preset →
      cLoop2Accesses m' ca acc idx rem = cLoop2Accesses_caller m a acc idx rem := by
    intro rem; induction rem with
    | zero =>
      intro acc idx hlt
      have hi : idx < paymentsCount a.preset := by omega
      dsimp only [cLoop2Accesses, cLoop2Accesses_caller]
      rw [hpi idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
      dsimp only [ca, toPendingArgs, GetPendingBalanceToWithdrawForBuilder.paymentAddr, paymentAddr,
        GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, paymentMemBytes,
        GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, builderPendingPaymentsOffset,
        paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset,
        paymentAmountOffset, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset]
    | succ rem ih =>
      intro acc idx hlt
      have hi : idx < paymentsCount a.preset := by omega
      dsimp only [cLoop2Accesses, cLoop2Accesses_caller]
      rw [hpi idx hi, hpamt idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
      by_cases h1 : paymentBuilderIndex m a idx = a.builderIndex
      · simp only [h1, ite_true]
        by_cases h2 : acc + paymentAmount m a idx < 2 ^ 64
        · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
          dsimp only [ca, toPendingArgs, GetPendingBalanceToWithdrawForBuilder.paymentAddr, paymentAddr,
            GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, paymentMemBytes,
            GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, builderPendingPaymentsOffset,
            paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset,
            paymentAmountOffset, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset]
          rfl
        · simp only [h2, ite_false]
          dsimp only [ca, toPendingArgs, GetPendingBalanceToWithdrawForBuilder.paymentAddr, paymentAddr,
            GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, paymentMemBytes,
            GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, builderPendingPaymentsOffset,
            paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset,
            paymentAmountOffset, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset]
      · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
        dsimp only [ca, toPendingArgs, GetPendingBalanceToWithdrawForBuilder.paymentAddr, paymentAddr,
          GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, paymentMemBytes,
          GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, builderPendingPaymentsOffset,
          paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset,
          paymentAmountOffset, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset]
        rfl
  have hwo : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m' ca 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m' ca) =
      let total1 := pendingWithdrawalsSum m a 0 (withdrawalsCount m a)
      if total1 < 2 ^ 64 then some total1 else none := by
    -- Reuse GetPendingBalanceToWithdrawForBuilder equivalence via twoPhaseOutcome? No, prove by induction on withdrawalsCount!
    rw [hwCnt]
    have hind : ∀ rem acc idx, idx + rem ≤ withdrawalsCount m a → acc < 2 ^ 64 →
        GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m' ca acc idx rem =
          if acc + pendingWithdrawalsSum m a idx rem < 2 ^ 64 then
            some (acc + pendingWithdrawalsSum m a idx rem)
          else none := by
      intro rem; induction rem with
      | zero => intro acc idx _ hacc; simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, pendingWithdrawalsSum, hacc]
      | succ rem ih =>
        intro acc idx hle hacc
        have hi : idx < withdrawalsCount m a := by omega
        simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, pendingWithdrawalsSum,
          hwi idx hi, hwamt idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
        by_cases h1 : withdrawalBuilderIndex m a idx = a.builderIndex
        · simp only [h1, ite_true]
          by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
          · simp only [h2, ite_true, ih (acc + withdrawalAmount m a idx) (idx + 1) (by omega) h2]
            rw [Nat.add_assoc]
          · simp only [h2, ite_false]
            have : ¬(acc + (withdrawalAmount m a idx + pendingWithdrawalsSum m a (idx + 1) rem) < 2 ^ 64) := by omega
            simp [this]
        · simp only [h1, ite_false, ih acc (idx + 1) (by omega) hacc]
          rw [Nat.zero_add]
    simpa [Nat.zero_add] using hind (withdrawalsCount m a) 0 0 (Nat.le_of_eq (Nat.zero_add _)) (by decide)
  have hpo : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m' ca = pendingOutcome m a :=
    twoPhaseOutcome_congr hagree_fixed hagree_w hidx_val
  have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset = paymentsCount a.preset := by cases a.preset <;> rfl
  unfold cFullAccesses cFullAccesses_caller cMidAndLoop2Accesses cMidAndLoop2Accesses_caller
    cTailAccesses cTailAccesses_caller
  dsimp only [ca, toPendingArgs] at hwo hwCnt hl1 hl2 hpo ⊢
  rw [hwo, hwCnt, hl1 (withdrawalsCount m a) 0 0 (Nat.le_of_eq (Nat.zero_add _)), hpo, ← hidx_eq]
  by_cases htot1 : pendingWithdrawalsSum m a 0 (withdrawalsCount m a) < 2 ^ 64
  · simp only [htot1, ite_true, hpc_eq]
    have hsub : 0 + (paymentsCount a.preset - 1) < paymentsCount a.preset := by cases a.preset <;> decide
    rw [hl2 (paymentsCount a.preset - 1) (pendingWithdrawalsSum m a 0 (withdrawalsCount m a)) 0 hsub]
  · simp only [htot1, ite_false]

private def cLoop1Instrs_caller (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → List Instr
  | _, _, 0 => [ci5, ci6]
  | acc, idx, rem + 1 =>
    if withdrawalBuilderIndex m a idx = a.builderIndex then
      if acc + withdrawalAmount m a idx < 2 ^ 64 then
        [ci5, ci6, ci7, ci8, ci9, ci10, ci11, ci12, ci13] ++
          cLoop1Instrs_caller m a (acc + withdrawalAmount m a idx) (idx + 1) rem
      else [ci5, ci6, ci7, ci8, ci9, ci10]
    else [ci5, ci6, ci7, ci8, ci11, ci12, ci13] ++ cLoop1Instrs_caller m a acc (idx + 1) rem

private def cLoop2Instrs_caller (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat → List Instr
  | acc, idx, 0 =>
    if paymentBuilderIndex m a idx = a.builderIndex then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        [ci16, ci17, ci18, ci19, ci20, ci21, ci22]
      else [ci16, ci17, ci18, ci19]
    else [ci16, ci17, ci20, ci21, ci22]
  | acc, idx, rem + 1 =>
    if paymentBuilderIndex m a idx = a.builderIndex then
      if acc + paymentAmount m a idx < 2 ^ 64 then
        [ci16, ci17, ci18, ci19, ci20, ci21, ci22] ++
          cLoop2Instrs_caller m a (acc + paymentAmount m a idx) (idx + 1) rem
      else [ci16, ci17, ci18, ci19]
    else [ci16, ci17, ci20, ci21, ci22] ++ cLoop2Instrs_caller m a acc (idx + 1) rem

private def cMidAndLoop2Instrs_caller (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  let total1 := pendingWithdrawalsSum m a 0 (withdrawalsCount m a)
  if total1 < 2 ^ 64 then
    [ci14 a.preset, ci15 a.preset] ++ cLoop2Instrs_caller m a total1 0 (paymentsCount a.preset - 1)
  else []

private def cFullInstrs_caller (m : Lantern.Reference.Memory) (a : Args) : List Instr :=
  [ci0, ci1 a.preset, ci2 a.preset, ci3, ci4] ++
    cLoop1Instrs_caller m a 0 0 (withdrawalsCount m a) ++
    cMidAndLoop2Instrs_caller m a ++
    match pendingOutcome m a with
    | some _ => [ci23, ci24, ciRet]
    | none => [ci26, ciRet]

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  match pendingOutcome m a with
  | none => 12 + (cFullInstrs_caller m a).length
  | some pending => 25 + (if pending ≤ builderBalance m a then 1 else 2) + (cFullInstrs_caller m a).length

private theorem cFullInstrs_congr {m m' : Lantern.Reference.Memory} {a : Args} {idxPtr outPtr : Nat}
    (hagree_fixed : SameBytes m m' a.state (beaconStateMinBytes a.preset))
    (hagree_w : SameBytes m m' (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsCount m a))
    (hidx_val : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' (toPendingArgs a idxPtr outPtr) = a.builderIndex) :
    cFullInstrs m' (toPendingArgs a idxPtr outPtr) = cFullInstrs_caller m a := by
  let ca := toPendingArgs a idxPtr outPtr
  have hwCnt : GetPendingBalanceToWithdrawForBuilder.partCount m' ca = withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsCount; dsimp only [ca, toPendingArgs]
    exact u64At_eq_of_sameBytes hagree_fixed (by cases a.preset <;> decide)
  have hwa : ∀ i, GetPendingBalanceToWithdrawForBuilder.withdrawalAddr m' ca i = withdrawalAddr m a i := by
    intro i; unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAddr withdrawalAddr
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset; dsimp only [ca, toPendingArgs]
    rw [u64At_eq_of_sameBytes hagree_fixed (by cases a.preset <;> decide)]
  have hwi : ∀ i < withdrawalsCount m a,
      GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m' ca i = withdrawalBuilderIndex m a i := by
    intro i hi; unfold GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex withdrawalBuilderIndex
    rw [hwa i]; unfold withdrawalAddr
    have hmul : 40 * (i + 1) ≤ 40 * withdrawalsCount m a := Nat.mul_le_mul_left 40 hi
    dsimp only [withdrawalMemBytes, withdrawalBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes, GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndexOffset] at *
    rw [Nat.add_assoc]; exact u64At_eq_of_sameBytes hagree_w (by omega)
  have hwamt : ∀ i < withdrawalsCount m a,
      GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m' ca i = withdrawalAmount m a i := by
    intro i hi; unfold GetPendingBalanceToWithdrawForBuilder.withdrawalAmount withdrawalAmount
    rw [hwa i]; unfold withdrawalAddr
    have hmul : 40 * (i + 1) ≤ 40 * withdrawalsCount m a := Nat.mul_le_mul_left 40 hi
    dsimp only [withdrawalMemBytes, withdrawalAmountOffset, GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes, GetPendingBalanceToWithdrawForBuilder.withdrawalAmountOffset] at *
    rw [Nat.add_assoc]; exact u64At_eq_of_sameBytes hagree_w (by omega)
  have hpi : ∀ i < paymentsCount a.preset,
      GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m' ca i = paymentBuilderIndex m a i := by
    intro i hi; unfold GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex paymentBuilderIndex
      GetPendingBalanceToWithdrawForBuilder.paymentAddr paymentAddr; dsimp only [ca, toPendingArgs]
    have hpay : builderPendingPaymentsOffset a.preset + 0x38 * paymentsCount a.preset ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hmul : 0x38 * (i + 1) ≤ 0x38 * paymentsCount a.preset := Nat.mul_le_mul_left 0x38 hi
    dsimp only [builderPendingPaymentsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, paymentMemBytes, paymentBuilderIndexOffset, GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndexOffset] at *
    rw [Nat.add_assoc, Nat.add_assoc]; exact u64At_eq_of_sameBytes hagree_fixed (by omega)
  have hpamt : ∀ i < paymentsCount a.preset,
      GetPendingBalanceToWithdrawForBuilder.paymentAmount m' ca i = paymentAmount m a i := by
    intro i hi; unfold GetPendingBalanceToWithdrawForBuilder.paymentAmount paymentAmount
      GetPendingBalanceToWithdrawForBuilder.paymentAddr paymentAddr; dsimp only [ca, toPendingArgs]
    have hpay : builderPendingPaymentsOffset a.preset + 0x38 * paymentsCount a.preset ≤ beaconStateMinBytes a.preset := by
      cases a.preset <;> decide
    have hmul : 0x38 * (i + 1) ≤ 0x38 * paymentsCount a.preset := Nat.mul_le_mul_left 0x38 hi
    dsimp only [builderPendingPaymentsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset, paymentMemBytes, paymentAmountOffset, GetPendingBalanceToWithdrawForBuilder.paymentMemBytes, GetPendingBalanceToWithdrawForBuilder.paymentAmountOffset] at *
    rw [Nat.add_assoc, Nat.add_assoc]; exact u64At_eq_of_sameBytes hagree_fixed (by omega)
  have hl1 : ∀ rem acc idx, idx + rem ≤ withdrawalsCount m a →
      cLoop1Instrs m' ca acc idx rem = cLoop1Instrs_caller m a acc idx rem := by
    intro rem; induction rem with
    | zero => intro acc idx _; rfl
    | succ rem ih =>
      intro acc idx hle; have hi : idx < withdrawalsCount m a := by omega
      dsimp only [cLoop1Instrs, cLoop1Instrs_caller]
      rw [hwi idx hi, hwamt idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
      by_cases h1 : withdrawalBuilderIndex m a idx = a.builderIndex
      · simp only [h1, ite_true]
        by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
        · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
        · simp only [h2, ite_false]
      · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
  have hl2 : ∀ rem acc idx, idx + rem < paymentsCount a.preset →
      cLoop2Instrs m' ca acc idx rem = cLoop2Instrs_caller m a acc idx rem := by
    intro rem; induction rem with
    | zero =>
      intro acc idx hlt; have hi : idx < paymentsCount a.preset := by omega
      dsimp only [cLoop2Instrs, cLoop2Instrs_caller]
      rw [hpi idx hi, hpamt idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
    | succ rem ih =>
      intro acc idx hlt; have hi : idx < paymentsCount a.preset := by omega
      dsimp only [cLoop2Instrs, cLoop2Instrs_caller]
      rw [hpi idx hi, hpamt idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
      by_cases h1 : paymentBuilderIndex m a idx = a.builderIndex
      · simp only [h1, ite_true]
        by_cases h2 : acc + paymentAmount m a idx < 2 ^ 64
        · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
        · simp only [h2, ite_false]
      · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
  have hwo : GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m' ca 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m' ca) =
      if pendingWithdrawalsSum m a 0 (withdrawalsCount m a) < 2 ^ 64 then
        some (pendingWithdrawalsSum m a 0 (withdrawalsCount m a)) else none := by
    rw [hwCnt]
    have hind : ∀ rem acc idx, idx + rem ≤ withdrawalsCount m a → acc < 2 ^ 64 →
        GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m' ca acc idx rem =
          if acc + pendingWithdrawalsSum m a idx rem < 2 ^ 64 then
            some (acc + pendingWithdrawalsSum m a idx rem) else none := by
      intro rem; induction rem with
      | zero => intro acc idx _ hacc; simp [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, pendingWithdrawalsSum, hacc]
      | succ rem ih =>
        intro acc idx hle hacc; have hi : idx < withdrawalsCount m a := by omega
        simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome, pendingWithdrawalsSum,
          hwi idx hi, hwamt idx hi, show GetPendingBalanceToWithdrawForBuilder.builderIndexVal m' ca = a.builderIndex from hidx_val]
        by_cases h1 : withdrawalBuilderIndex m a idx = a.builderIndex
        · simp only [h1, ite_true]
          by_cases h2 : acc + withdrawalAmount m a idx < 2 ^ 64
          · simp only [h2, ite_true, ih (acc + withdrawalAmount m a idx) (idx + 1) (by omega) h2, Nat.add_assoc]
          · simp only [h2, ite_false]
            have : ¬(acc + (withdrawalAmount m a idx + pendingWithdrawalsSum m a (idx + 1) rem) < 2 ^ 64) := by omega
            simp [this]
        · simp only [h1, ite_false, ih acc (idx + 1) (by omega) hacc, Nat.zero_add]
    simpa [Nat.zero_add] using hind (withdrawalsCount m a) 0 0 (Nat.le_of_eq (Nat.zero_add _)) (by decide)
  have hpo := twoPhaseOutcome_congr hagree_fixed hagree_w hidx_val
  have hpc_eq : GetPendingBalanceToWithdrawForBuilder.paymentsCount a.preset = paymentsCount a.preset := by cases a.preset <;> rfl
  unfold cFullInstrs cFullInstrs_caller cMidAndLoop2Instrs cMidAndLoop2Instrs_caller cTailInstrs
  dsimp only [ca, toPendingArgs] at hwo hwCnt hl1 hl2 hpo ⊢
  rw [hwo, hwCnt, hl1 (withdrawalsCount m a) 0 0 (Nat.le_of_eq (Nat.zero_add _)), hpo]
  by_cases htot1 : pendingWithdrawalsSum m a 0 (withdrawalsCount m a) < 2 ^ 64
  · simp only [htot1, ite_true, hpc_eq]
    have hsub : 0 + (paymentsCount a.preset - 1) < paymentsCount a.preset := by cases a.preset <;> decide
    rw [hl2 (paymentsCount a.preset - 1) (pendingWithdrawalsSum m a 0 (withdrawalsCount m a)) 0 hsub]
  · simp only [htot1, ite_false]

private theorem cFullInstrs_ne (m : CMemory) (ca : CArgs) : cFullInstrs m ca ≠ [] := by
  dsimp only [cFullInstrs]; simp

private theorem cTailInstrs_ne (m : CMemory) (ca : CArgs) : cTailInstrs m ca ≠ [] := by
  unfold cTailInstrs
  cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca <;> simp

set_option maxHeartbeats 800000 in
private theorem cTailInstrs_getLast (m : CMemory) (ca : CArgs) :
    (cTailInstrs m ca).getLast (cTailInstrs_ne m ca) = ciRet := by
  have hgen : ∀ opt : Option Nat,
      ∀ hne : (match opt with | some _ => [ci23, ci24, ciRet] | none => [ci26, ciRet]) ≠ [],
        (match opt with | some _ => [ci23, ci24, ciRet] | none => [ci26, ciRet]).getLast hne = ciRet := by
    intro opt hne; cases opt <;> simp
  exact hgen (GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m ca) (cTailInstrs_ne m ca)

set_option maxHeartbeats 800000 in
private theorem cFullInstrs_getLast (m : CMemory) (ca : CArgs) :
    (cFullInstrs m ca).getLast (cFullInstrs_ne m ca) = ciRet := by
  have hsp : cFullInstrs m ca =
      ([ci0, ci1 ca.preset, ci2 ca.preset, ci3, ci4] ++
        cLoop1Instrs m ca 0 0 (GetPendingBalanceToWithdrawForBuilder.partCount m ca) ++
        cMidAndLoop2Instrs m ca) ++ cTailInstrs m ca := rfl
  exact (list_getLast_congr hsp).trans
    ((list_getLast_append_ne _ _ (cTailInstrs_ne m ca)).trans (cTailInstrs_getLast m ca))

private theorem nonintegerState_halt (s : Cpu) (error : MsErr) :
    nonintegerState (s.halt error) = nonintegerState s := by
  unfold Cpu.halt
  split <;> rfl

private theorem nonintegerState_setRipChecked (s : Cpu) (target : Val) :
    nonintegerState (s.setRipChecked target) = nonintegerState s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · exact nonintegerState_halt _ _

private theorem nonintegerState_div (s : Cpu) (live : Live s) :
    nonintegerState (X86.step i51 s) = nonintegerState s := by
  have stopped := stopped_of_live live
  have heval : X86.step i51 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, stopped, i51, Op.lockIllegal]; rfl
  rw [heval]
  split
  · exact nonintegerState_halt _ _
  · rfl

set_option maxHeartbeats 6000000 in
private theorem callerInstruction_preserves_nonintegerState (p : Preset) (disp : Val) (s : Cpu)
    {offset : Nat} {i : Instr} (decoded : instrAt p disp offset = some i)
    (live : Live s) : nonintegerState (X86.step i s) = nonintegerState s := by
  unfold instrAt at decoded
  split at decoded <;> cases decoded
  all_goals simp only [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15, i1a, i1d,
    i1f, i24, i2b, i32, i35, i3a, i3f, i44, i46, i48, i4f, i51, i54, iWriteLimit, i57, i59, i5d]
  all_goals
    first
    | (rw [step_sub_reg_imm .q _ _ live]; rfl)
    | (rw [step_add_reg_op .q _ false _ live rfl]; rfl)
    | (rw [step_add_reg_reg .q _ _ live]; rfl)
    | (rw [step_mov_reg_reg .q _ _ live]; rfl)
    | (rw [step_mov_reg_mem .q _ _ live rfl]; rfl)
    | (rw [step_mov_mem_reg .q _ _ live rfl]; rfl)
    | (rw [step_mov_reg_imm .q _ _ live]; rfl)
    | (rw [step_test_reg_reg .q _ _ live]; rfl)
    | (rw [step_xor_reg_reg .d _ _ live]; rfl)
    | (rw [step_imulr .q _ _ _ live rfl rfl]; rfl)
    | (rw [step_lea .q _ _ live rfl]; rfl)
    | exact nonintegerState_div s live
    | simp only [X86.step, stopped_of_live live, Op.lockIllegal, Op.anyLocked, Operand.locked,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      first
      | rfl
      | apply nonintegerState_setRipChecked
      | (split <;> first | rfl | apply nonintegerState_setRipChecked | apply nonintegerState_halt)

private theorem callerRun_preserves_nonintegerState (p : Preset) (disp : Val)
    {fetch : Cpu → Option Instr} {s f : Cpu} {trace : List (Val × Instr)}
    (walk : Run fetch s trace f)
    (caller : ∀ x ∈ trace, ∃ offset, instrAt p disp offset = some x.2) :
    nonintegerState f = nonintegerState s := by
  induction walk with
  | nil _ => rfl
  | step live _ _ ih =>
    obtain ⟨_, offset⟩ := caller _ (List.mem_cons_self ..)
    exact (ih fun x hx => caller x (List.mem_cons_of_mem _ hx)).trans
      (callerInstruction_preserves_nonintegerState p disp _ offset live)

private abbrev leaf := Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.machine

private abbrev LeafArgs := GetPendingBalanceToWithdrawForBuilder.Args
private abbrev LeafPublic := GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree

private def calleeArgs (e : Env) (a : Args) : LeafArgs :=
  toPendingArgs a (e.cpu.regs.get .rsp - 40#64).toNat (e.cpu.regs.get .rsp - 32#64).toNat

private def calleeEnv (e : Env) (p : Preset) (base : Val) (s : Cpu) : Env :=
  { base := base
    textSize := (cBytes p).size
    fetch := fetchAt (cBytes p) (cInstrAt p) base
    loaded := bytesLoaded (cBytes p) base
    valid := True
    calleeName := fun _ => ""
    cpu := s
    authority := e.authority
    bound := 8
    entryOffset := 0 }

private def LeafControl (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (base : Val) (pcs : List Val) : Prop :=
  ∃ (s f : Cpu) (trace : List (Val × Instr)),
    let callee := calleeEnv e a.preset base s
    let args := calleeArgs e a
    GetPendingBalanceToWithdrawForBuilder.entry s.mem.read args ∧
    leaf.admissible callee s.mem.read args ∧
    LeafPublic m s.mem.read (toPendingArgs a a.builderIndexPtr a.out) ∧
    GetPendingBalanceToWithdrawForBuilder.builderIndexVal s.mem.read args = a.builderIndex ∧
    Run callee.fetch s trace f ∧ closes 0 trace = true ∧ trace.map Prod.fst = pcs ∧
    s.rip = base ∧ s.regs.get .rsp = e.cpu.regs.get .rsp - 48#64 ∧ s.flags.df = false ∧
    (∀ g, g = .rcx ∨ g = .r8 ∨ g = .r9 → s.regs.get g = e.cpu.regs.get g)

private def bytePCs (base : Val) (offsets : List Nat) :=
  offsets.map (fun n => base + BitVec.ofNat 64 n)

private def prefixPCs (base : Val) := bytePCs base [0, 4, 9, 14, 17, 21, 24, 29]

private def successMidPCs (base : Val) := bytePCs base [34, 37, 39, 44, 51, 58, 61, 66, 71]

private def successTailPCs (base : Val) := bytePCs base [80, 87, 89, 92, 97, 100, 102, 106]

private def saturationPCs (base : Val) (pending balance : Nat) :=
  if pending ≤ balance then bytePCs base [76] else bytePCs base [76, 78]

private def suffixPCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) :=
  match pendingOutcome m a with
  | none => bytePCs base [34, 37, 102, 106]
  | some pending =>
    successMidPCs base ++ saturationPCs base pending (builderBalance m a) ++ successTailPCs base

private def ControlChecked (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (trace : List (Val × Instr)) : Prop :=
  ∃ base pcs, linkedCallInstruction e = some (i15 (base - (e.base + 34#64))) ∧
    LeafControl e m a base pcs ∧ trace.map Prod.fst = prefixPCs e.base ++ pcs ++ suffixPCs e.base m a

private theorem leafWordsAcross {m₁ m₂ u₁ u₂ : Lantern.Reference.Memory} {a : Args} {ca : LeafArgs}
    (sameLayout : ca.state = a.state) (samePreset : ca.preset = a.preset)
    (first : LeafPublic m₁ u₁ (toPendingArgs a a.builderIndexPtr a.out))
    (second : LeafPublic m₂ u₂ (toPendingArgs a a.builderIndexPtr a.out))
    (words : LeafPublic m₁ m₂ (toPendingArgs a a.builderIndexPtr a.out))
    (idx₁ : GetPendingBalanceToWithdrawForBuilder.builderIndexVal u₁ ca = a.builderIndex)
    (idx₂ : GetPendingBalanceToWithdrawForBuilder.builderIndexVal u₂ ca = a.builderIndex) :
    LeafPublic u₁ u₂ ca := by
  obtain ⟨preset, state, idx, out⟩ := ca
  change state = a.state at sameLayout
  change preset = a.preset at samePreset
  subst state
  subst preset
  refine ⟨idx₁.trans idx₂.symm, first.offset.symm.trans (words.offset.trans second.offset),
    first.count.symm.trans (words.count.trans second.count), ?_, ?_⟩
  · intro i hi
    have h₁ : i < GetPendingBalanceToWithdrawForBuilder.partCount m₁
        (toPendingArgs a a.builderIndexPtr a.out) := by rwa [first.count]
    obtain ⟨i₁, a₁⟩ := first.withdrawals i h₁
    obtain ⟨iw, aw⟩ := words.withdrawals i h₁
    obtain ⟨i₂, a₂⟩ := second.withdrawals i (words.count ▸ h₁)
    exact ⟨i₁.symm.trans (iw.trans i₂), a₁.symm.trans (aw.trans a₂)⟩
  · intro i hi
    obtain ⟨i₁, a₁⟩ := first.payments i hi
    obtain ⟨iw, aw⟩ := words.payments i hi
    obtain ⟨i₂, a₂⟩ := second.payments i hi
    exact ⟨i₁.symm.trans (iw.trans i₂), a₁.symm.trans (aw.trans a₂)⟩

set_option maxHeartbeats 12000000 in
private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (habi : ABIEntry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (ABISpec.readable m a) (ABISpec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : HasCalleePreset e a.preset) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      ABISpec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (∀ limit, expectedResult m a = .ok limit → u64At f.mem.read a.out = limit) ∧
      (project e f trace).reads =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        (((fullAccesses m a (e.cpu.regs.get .rsp)).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = ["lantern_get_pending_balance_to_withdraw_for_builder"] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = expectedSteps m a ∧
      nonintegerState f = nonintegerState e.cpu ∧
      ControlChecked e m a trace := by
  have hent := habi.footprint
  have hstack_apart (p) (h : stack e p) : ¬code e p ∧
      ¬spec.readable m a p ∧ ¬ABISpec.writable m a p :=
    ⟨(hadm.stackApart p h).1,
      fun read => (hadm.stackApart p h).2.1 (habi.readable_of_footprint read), (hadm.stackApart p h).2.2⟩
  have hread_perm (p) (h : spec.readable m a p) :=
    hadm.readPerm p (habi.readable_of_footprint h)
  rcases hvm with ⟨htsP, heoP, hvalP, calleeBase, hdisp32, hCName, hCCanon, hCAuth, hCDisj, hFetchP, hLoadP⟩
  let disp := calleeBase - (e.base + 34#64)
  have hszP : (linkedBytes a.preset disp).size = 107 := linkedBytes_size a.preset disp
  have hszC : (cBytes a.preset).size = 93 := cBytes_size a.preset
  have hload0 := hadm.loaded
  rw [hLoadP] at hload0
  rcases hload0 with ⟨hloadP0, hloadC0⟩
  have hAgreeCaller : ∀ s i, fetchAt (linkedBytes a.preset disp) (instrAt a.preset disp) e.base s = some i →
      e.fetch s = some i := fun s i hf => hFetchP ▸ fetchAt_caller_agree a.preset disp e.base calleeBase s i hf
  have hAgreeCallee : ∀ s i, fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase s = some i →
      e.fetch s = some i := by
    intro s i hf
    rw [hFetchP]
    apply fetchAt_callee_agree a.preset disp e.base calleeBase (fun q hq => by
      apply hCDisj q; unfold code; rw [htsP, presetBytes_size]; exact hq) s i hf
  have hlive0 : e.cpu.ms = none := hadm.live
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have hrip0 : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, heoP]
  have hm0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hrsp_fits := hadm.stackFits
  rw [hbound, show spec.stackBound .x86_64 m a = 56 from rfl] at hrsp_fits
  have hrsp0_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by omega
  have hrsp0_le : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hrsp_fits.2
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    exact hadm.argValues 0 (by simp [argsList, GetBuilderBidLimit.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.builderIndexPtr := by
    exact hadm.argValues 1 (by simp [argsList, GetBuilderBidLimit.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    exact hadm.argValues 2 (by simp [argsList, GetBuilderBidLimit.argsList])
  rcases hent with ⟨hs8, hfit_st, hwo8, hwoGe, hfit_w, hbo8, hboGe, hfit_b, hbidx_lt⟩
  let rsp0 := e.cpu.regs.get .rsp
  have hrsp0_ge' : 48 ≤ rsp0.toNat := hrsp0_ge
  have hrsp0_le' : rsp0.toNat + 8 ≤ 2 ^ 64 := hrsp0_le
  have hrsp0_aligned : rsp0.toNat % 16 = 8 := hadm.aligned
  let idxPtr := (rsp0 - 40#64).toNat
  let outPtr := (rsp0 - 32#64).toNat
  let stateSlot := (rsp0 - 24#64).toNat
  let retSlot := (rsp0 - 48#64).toNat
  have hidx_addr : addr idxPtr = rsp0 - 40#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, idxPtr, BitVec.toNat_ofNat]
  have hout_addr : addr outPtr = rsp0 - 32#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, outPtr, BitVec.toNat_ofNat]
  have hstSlot_addr : addr stateSlot = rsp0 - 24#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, stateSlot, BitVec.toNat_ofNat]
  have hretSlot_addr : addr retSlot = rsp0 - 48#64 := by
    apply BitVec.eq_of_toNat_eq; simp [addr, retSlot, BitVec.toNat_ofNat]
  have hidx_val : idxPtr = rsp0.toNat - 40 := val_sub_toNat_lt (by omega) (by decide)
  have hout_val : outPtr = rsp0.toNat - 32 := val_sub_toNat_lt (by omega) (by decide)
  have hstSlot_val : stateSlot = rsp0.toNat - 24 := val_sub_toNat_lt (by omega) (by decide)
  have hretSlot_val : retSlot = rsp0.toNat - 48 := val_sub_toNat_lt (by omega) (by decide)
  have hidx_fit : Fits idxPtr 8 := by unfold Fits; rw [hidx_val]; omega
  have hout_fit : Fits outPtr 8 := by unfold Fits; rw [hout_val]; omega
  have hstSlot_fit : Fits stateSlot 8 := by unfold Fits; rw [hstSlot_val]; omega
  have hretSlot_fit : Fits retSlot 8 := by unfold Fits; rw [hretSlot_val]; omega
  have hidx_stack : ∀ p, Within idxPtr 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack rsp0 hrsp0_ge' 8 (by omega)
    rw [hidx_val] at hp; rw [show rsp0.toNat - 48 + 8 = rsp0.toNat - 40 from by omega]; exact hp
  have hout_stack : ∀ p, Within outPtr 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack rsp0 hrsp0_ge' 16 (by omega)
    rw [hout_val] at hp; rw [show rsp0.toNat - 48 + 16 = rsp0.toNat - 32 from by omega]; exact hp
  have hstSlot_stack : ∀ p, Within stateSlot 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack rsp0 hrsp0_ge' 24 (by omega)
    rw [hstSlot_val] at hp; rw [show rsp0.toNat - 48 + 24 = rsp0.toNat - 24 from by omega]; exact hp
  have hretSlot_stack : ∀ p, Within retSlot 8 p → stack e p := by
    intro p hp; unfold stack stackLow; rw [hbound]
    apply slot_in_caller_stack rsp0 hrsp0_ge' 0 (by omega)
    rw [hretSlot_val] at hp; rw [show rsp0.toNat - 48 + 0 = rsp0.toNat - 48 from by omega]; exact hp
  have word_addr {n : Nat} (h : Fits n 8) : (addr n).toNat = n := by
    unfold Fits at h
    exact Nat.mod_eq_of_lt (by omega)
  let saveOut := rsp0.toNat - 16
  have hsave_fit : Fits saveOut 8 := by unfold Fits saveOut; omega
  have hsave_addr : addr saveOut = rsp0 - 40#64 + 24#64 := by
    have he : (rsp0 - 40#64 + 24#64).toNat = saveOut := by
      have h := val_sub_add_off (a := rsp0) (n := 40) (k := 24) (by omega) (by omega) (by decide)
      unfold saveOut
      omega
    exact BitVec.eq_of_toNat_eq ((word_addr hsave_fit).trans he.symm)
  have hsave_stack (p) (h : Within saveOut 8 p) : stack e p := by
    unfold stack stackLow
    rw [hbound]
    apply slot_in_caller_stack rsp0 hrsp0_ge' 32 (by decide)
    simpa only [saveOut, show rsp0.toNat - 48 + 32 = rsp0.toNat - 16 by omega] using h
  have hsave_preserves (mem : Mem) (p : Val) (h : ¬Within saveOut 8 p) :
      (mem.writeN (addr saveOut) (addr a.out) 8).read p = mem.read p := by
    apply writeN_q_unchanged
    · rw [word_addr hsave_fit]; exact hsave_fit
    · simpa only [word_addr hsave_fit] using h
  -- Step 0 (0x00): sub $40, %rsp
  have hf00 : e.fetch e.cpu = some i00 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base e.cpu 0 i00 hloadP0 hrip0 rfl (by dsimp [i00]; rw [hszP]; decide))
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have hst1 := step_sub_rsp e.cpu hlive0
  rw [← hs1_raw] at hst1
  rcases hst1 with ⟨hs1_live, hs1_mem, hs1_rip', hs1_df, hs1_rsp, hs1_oth⟩
  have hs1_rip : s1.rip = e.base + 0x4#64 := by rw [hs1_rip', hrip0, BitVec.add_assoc]; congr 1
  have hs1_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem := hs1_mem ▸ hloadP0
  -- Step 1 (0x04): mov %rdi, 16(%rsp)
  have hf04 : e.fetch s1 = some i04 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s1 4 i04 hs1_loadP hs1_rip rfl (by dsimp [i04]; rw [hszP]; decide))
  have hs1_rsp_add16 : s1.regs.get .rsp + 16#64 = addr stateSlot := by
    rw [hs1_rsp, hstSlot_addr]; change rsp0 - 40#64 + 16#64 = rsp0 - 24#64; bv_omega
  obtain ⟨s2a, hs2a_raw⟩ : ∃ s2a, s2a = X86.step i04 s1 := ⟨_, rfl⟩
  have hs2a : s2a = { s1 with
      mem := s1.mem.writeN (addr stateSlot) (addr a.state) 8,
      rip := e.base + 0x09#64 } := by
    rw [hs2a_raw]; dsimp only [i04]
    rw [step_mov_mem_reg_q { base := some .rsp, disp := 16#64 } .rdi 5 s1 hs1_live rfl]
    have hea : Ea.addr { base := some .rsp, disp := 16#64 } s1 (s1.rip + BitVec.ofNat 64 5) = addr stateSlot := by
      simp [Ea.addr, Ea.offset, hs1_rsp_add16]
    have hrdi1 : s1.regs.get .rdi = addr a.state := by rw [hs1_oth .rdi (by decide)]; exact hrdi0
    have h9 : s1.rip + BitVec.ofNat 64 5 = e.base + 0x09#64 := by rw [hs1_rip, BitVec.add_assoc]; congr 1
    rw [hea, hrdi1, h9]; rfl
  have hs2a_live : s2a.ms = none := by rw [hs2a]; exact hs1_live
  have hs2a_rip : s2a.rip = e.base + 0x09#64 := by rw [hs2a]
  have hs2a_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s2a.mem := by
    rw [hs2a]; dsimp only
    apply bytesLoaded_of_agree hs1_loadP
    intro k
    apply writeN_q_unchanged s1.mem (addr stateSlot) (addr a.state)
      (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]; exact hstSlot_fit)
    intro hw
    have hk_lt : k.val < 107 := by rw [← hszP]; exact k.isLt
    have hcd : code e (e.base + BitVec.ofNat 64 k.val) := by
      unfold code; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), htsP, presetBytes_size]
      exact hk_lt
    exact (hadm.stackApart _ (hstSlot_stack _ (by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)] at hw; exact hw))).1 hcd
  have hfSave : e.fetch s2a = some iSaveOut :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s2a 9 iSaveOut hs2a_loadP hs2a_rip rfl
      (by dsimp [iSaveOut]; rw [hszP]; decide))
  obtain ⟨s2b, hs2b_raw⟩ : ∃ s, s = X86.step iSaveOut s2a := ⟨_, rfl⟩
  have hs2b : s2b = { s2a with
      mem := s2a.mem.writeN (addr saveOut) (addr a.out) 8,
      rip := e.base + 0x0e#64 } := by
    rw [hs2b_raw]
    dsimp only [iSaveOut]
    rw [step_mov_mem_reg_q _ .rdx 5 s2a hs2a_live]
    have hea : Ea.addr { base := some .rsp, disp := 24#64 } s2a (s2a.rip + BitVec.ofNat 64 5) =
        addr saveOut := by
      have hrsp : s2a.regs.get .rsp = rsp0 - 40#64 := by rw [hs2a, hs1_rsp]
      simp [Ea.addr, Ea.offset, hrsp, hsave_addr]
    have hrdx : s2a.regs.get .rdx = addr a.out := by
      rw [hs2a, hs1_oth .rdx (by decide), hrdx0]
    have hpc : s2a.rip + 5#64 = e.base + 0x0e#64 := by rw [hs2a_rip, BitVec.add_assoc]; rfl
    rw [hea, hrdx, hpc]; rfl
  have hs2b_rip : s2b.rip = e.base + 0x0e#64 := by rw [hs2b]
  have hs2b_live : s2b.ms = none := by rw [hs2b]; exact hs2a_live
  have hs2b_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s2b.mem := by
    rw [hs2b]
    dsimp only
    apply bytesLoaded_of_agree hs2a_loadP
    intro k
    apply hsave_preserves
    intro h
    apply (hadm.stackApart _ (hsave_stack _ h)).1
    unfold code
    have hk : k.val < 107 := by rw [← hszP]; exact k.isLt
    rw [htsP, presetBytes_size, BitVec.add_comm, BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk
  have hfReadIndex : e.fetch s2b = some iReadIndex :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s2b 14 iReadIndex hs2b_loadP hs2b_rip rfl
      (by dsimp [iReadIndex]; rw [hszP]; decide))
  obtain ⟨s2, hs2_raw⟩ : ∃ s, s = X86.step iReadIndex s2b := ⟨_, rfl⟩
  have hreg_index : s2b.regs.get .rsi = addr a.builderIndexPtr := by
    rw [hs2b, hs2a, hs1_oth .rsi (by decide), hrsi0]
  have hindex_read : s2b.mem.readSize .q (addr a.builderIndexPtr) = addr a.builderIndex := by
    have hbytes (j : Nat) (hj : j < 8) :
        s2b.mem.read (addr a.builderIndexPtr + BitVec.ofNat 64 j) =
          e.cpu.mem.read (addr a.builderIndexPtr + BitVec.ofNat 64 j) := by
      have hjw := within_of_add habi.indexFits hj
      have hnst := fun h => (hadm.stackApart _ h).2.1 (Or.inr hjw)
      rw [hs2b, hs2a]
      dsimp only
      rw [hsave_preserves _ _ (fun h => hnst (hsave_stack _ h)),
        writeN_q_unchanged s1.mem (addr stateSlot) (addr a.state)
          (by rw [word_addr hstSlot_fit]; exact hstSlot_fit)
          _ (fun h => hnst (hstSlot_stack _ (by simpa only [word_addr hstSlot_fit] using h))),
        hs1_mem]
    rw [readSize_eq_of_agree hbytes, habi.indexValue]
    exact readSize_q_eq_ofNat_u64At _ m _ hm0 habi.indexFits
  have hs2 : s2 = { s2b with
      regs := s2b.regs.set .rsi (addr a.builderIndex),
      rip := e.base + 0x11#64 } := by
    rw [hs2_raw]
    dsimp only [iReadIndex]
    rw [step_mov_reg_mem .q _ _ (s := s2b) (len := 3) (by simp [Live, hs2b_live]) rfl]
    simp only [Ea.addr, Ea.offset, Value.writeView_q, Bool.false_eq_true, ↓reduceIte, hreg_index]
    have hindexAddr : addr a.builderIndexPtr + (0 : Val) + (0 : Val) = addr a.builderIndexPtr := by bv_omega
    change { s2b with regs := s2b.regs.set .rsi (s2b.mem.readSize .q
      (addr a.builderIndexPtr + (0 : Val) + (0 : Val))), rip := s2b.rip + 3#64 } = _
    rw [hindexAddr, hindex_read, hs2b_rip, BitVec.add_assoc]
    rfl
  have hs2_live : s2.ms = none := by rw [hs2]; exact hs2b_live
  have hs2_rip : s2.rip = e.base + 0x11#64 := by rw [hs2]
  have hs2_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s2.mem := by rw [hs2]; exact hs2b_loadP
  have hs2_savemem : s2.mem = s2a.mem.writeN (addr saveOut) (addr a.out) 8 := by rw [hs2, hs2b]
  have hs2a_stateMem : s2a.mem = s1.mem.writeN (addr stateSlot) (addr a.state) 8 := by rw [hs2a]
  have hs2_other (g) (h : g ≠ .rsi) : s2.regs.get g = s1.regs.get g := by
    rw [hs2]
    change (s2b.regs.set .rsi (addr a.builderIndex)).get g = _
    rw [regs_set_ne _ .rsi g h.symm, hs2b, hs2a]
  -- Step 2 (0x09): mov %rsi, (%rsp)
  have hf09 : e.fetch s2 = some i09 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s2 17 i09 hs2_loadP hs2_rip rfl (by dsimp [i09]; rw [hszP]; decide))
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 40#64 := by rw [hs2_other .rsp (by decide), hs1_rsp]
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i09 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      mem := s2.mem.writeN (addr idxPtr) (BitVec.ofNat 64 a.builderIndex) 8,
      rip := e.base + 0x15#64 } := by
    rw [hs3_raw]; dsimp only [i09]
    rw [step_mov_mem_reg_q { base := some .rsp } .rsi 4 s2 hs2_live rfl]
    have hea : Ea.addr { base := some .rsp } s2 (s2.rip + BitVec.ofNat 64 4) = addr idxPtr := by
      simp [Ea.addr, Ea.offset, hs2_rsp, hidx_addr]
    have hrsi2 : s2.regs.get .rsi = BitVec.ofNat 64 a.builderIndex := by
      rw [hs2]; exact regs_set_same _ .rsi _
    have hd : s2.rip + BitVec.ofNat 64 4 = e.base + 0x15#64 := by rw [hs2_rip, BitVec.add_assoc]; congr 1
    rw [hea, hrsi2, hd]; rfl
  have hs3_live : s3.ms = none := by rw [hs3]; exact hs2_live
  have hs3_rip : s3.rip = e.base + 0x15#64 := by rw [hs3]
  have hs3_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem := by
    rw [hs3]; dsimp only
    apply bytesLoaded_of_agree hs2_loadP
    intro k
    apply writeN_q_unchanged s2.mem (addr idxPtr) (BitVec.ofNat 64 a.builderIndex)
      (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)]; exact hidx_fit)
    intro hw
    have hk_lt : k.val < 107 := by rw [← hszP]; exact k.isLt
    have hcd : code e (e.base + BitVec.ofNat 64 k.val) := by
      unfold code; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), htsP, presetBytes_size]
      exact hk_lt
    exact (hadm.stackApart _ (hidx_stack _ (by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)] at hw; exact hw))).1 hcd
  -- Step 3 (0x0d): mov %rsp, %rsi
  have hf0d : e.fetch s3 = some i0d :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s3 21 i0d hs3_loadP hs3_rip rfl (by dsimp [i0d]; rw [hszP]; decide))
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i0d s3 := ⟨_, rfl⟩
  have hst4 := step_mov_reg_reg_q .rsi .rsp 3 s3 hs3_live
  have hs4_raw' := hs4_raw; dsimp only [i0d] at hs4_raw'; rw [← hs4_raw'] at hst4
  rcases hst4 with ⟨hs4_live, hs4_mem, hs4_rip', hs4_df, hs4_rsi, hs4_oth⟩
  have hs4_rip : s4.rip = e.base + 0x18#64 := by rw [hs4_rip', hs3_rip, BitVec.add_assoc]; congr 1
  have hs4_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem := hs4_mem ▸ hs3_loadP
  -- Step 4 (0x10): lea 8(%rsp), %rdx
  have hf10 : e.fetch s4 = some i10 :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s4 24 i10 hs4_loadP hs4_rip rfl (by dsimp [i10]; rw [hszP]; decide))
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i10 s4 := ⟨_, rfl⟩
  have hst5 := step_lea_q .rdx { base := some .rsp, disp := 8#64 } 5 s4 hs4_live
  have hs5_raw' := hs5_raw; dsimp only [i10] at hs5_raw'; rw [← hs5_raw'] at hst5
  rcases hst5 with ⟨hs5_live, hs5_mem, hs5_rip', hs5_df, hs5_rdx, hs5_oth⟩
  have hs5_rip : s5.rip = e.base + 0x1d#64 := by rw [hs5_rip', hs4_rip, BitVec.add_assoc]; congr 1
  have hs5_loadP : bytesLoaded (linkedBytes a.preset disp) e.base s5.mem := hs5_mem ▸ hs4_loadP
  -- Step 5 (0x15): call rel32
  have hf15 : e.fetch s5 = some (i15 disp) :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base s5 29 (i15 disp) hs5_loadP hs5_rip rfl (by dsimp [i15]; rw [hszP]; decide))
  have hcanon_call : canonical (s5.rip + 5#64 + disp) = true := by
    have hcb : s5.rip + 5#64 + disp = calleeBase := by
      rw [hs5_rip]; dsimp only [disp]; exact bv_add_disp e.base calleeBase
    rw [hcb]; exact hCCanon
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step (i15 disp) s5 := ⟨_, rfl⟩
  have hst6 := step_call_rel_q s5 disp hs5_live hcanon_call
  rw [← hs6_raw] at hst6
  rcases hst6 with ⟨hs6_live, hs6_mem_raw, hs6_rip_raw, hs6_df_raw, hs6_rsp_raw, hs6_oth⟩
  have hs6_rip : s6.rip = calleeBase := by rw [hs6_rip_raw, hs5_rip]; dsimp only [disp]; bv_omega
  have hs6_rsp : s6.regs.get .rsp = addr retSlot := by
    rw [hs6_rsp_raw, hs5_oth .rsp (by decide), hs4_oth .rsp (by decide), hs3, hs2_rsp, hretSlot_addr]
    bv_omega
  have hs6_ret_arg : s5.regs.get .rsp - 8#64 = addr retSlot := by
    rw [hs5_oth .rsp (by decide), hs4_oth .rsp (by decide), hs3, hs2_rsp, hretSlot_addr]
    bv_omega
  have hs6_df : s6.flags.df = false := by
    rw [hs6_df_raw, hs5_df, hs4_df, hs3, hs2, hs2b, hs2a, hs1_df]; exact hadm.direction
  have hs6_rdi : s6.regs.get .rdi = addr a.state := by
    rw [hs6_oth .rdi (by decide), hs5_oth .rdi (by decide), hs4_oth .rdi (by decide), hs3, hs2_other .rdi (by decide), hs1_oth .rdi (by decide), hrdi0]
  have hs6_rsi : s6.regs.get .rsi = addr idxPtr := by
    rw [hs6_oth .rsi (by decide), hs5_oth .rsi (by decide), hs4_rsi, hs3, hs2_rsp, hidx_addr]
  have hs4_rsp_val : s4.regs.get .rsp = rsp0 - 40#64 := by
    rw [hs4_oth .rsp (by decide), hs3, hs2_rsp]
  have hs5_rdx_val : s5.regs.get .rdx = addr outPtr := by
    simp [hs5_rdx, Ea.addr, Ea.offset, hs4_rsp_val, hout_addr, bv_sub40_add8]
  have hs6_rdx : s6.regs.get .rdx = addr outPtr := by
    rw [hs6_oth .rdx (by decide), hs5_rdx_val]
  have hs6_mem_nonstack : ∀ p, ¬stack e p → s6.mem.read p = m p := by
    intro p hnst
    have hnr : ¬Within retSlot 8 p := fun h => hnst (hretSlot_stack p h)
    have hni : ¬Within idxPtr 8 p := fun h => hnst (hidx_stack p h)
    have hns : ¬Within stateSlot 8 p := fun h => hnst (hstSlot_stack p h)
    have hrt_n : (addr retSlot).toNat = retSlot := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega)]
    have hid_n : (addr idxPtr).toNat = idxPtr := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)]
    have hst_n : (addr stateSlot).toNat = stateSlot := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]
    have hs3_mem' : s3.mem = s2.mem.writeN (addr idxPtr) (BitVec.ofNat 64 a.builderIndex) 8 := by rw [hs3]
    have hret_fit' : Fits (addr retSlot).toNat 8 := by rw [hrt_n]; exact hretSlot_fit
    have hnr' : ¬Within (addr retSlot).toNat 8 p := by rw [hrt_n]; exact hnr
    have hidx_fit' : Fits (addr idxPtr).toNat 8 := by rw [hid_n]; exact hidx_fit
    have hni' : ¬Within (addr idxPtr).toNat 8 p := by rw [hid_n]; exact hni
    have hst_fit' : Fits (addr stateSlot).toNat 8 := by rw [hst_n]; exact hstSlot_fit
    have hns' : ¬Within (addr stateSlot).toNat 8 p := by rw [hst_n]; exact hns
    rw [hs6_mem_raw, hs6_ret_arg,
      writeN_q_unchanged s5.mem (addr retSlot) (s5.rip + 5#64) hret_fit' p hnr',
      hs5_mem, hs4_mem, hs3_mem',
      writeN_q_unchanged s2.mem (addr idxPtr) (BitVec.ofNat 64 a.builderIndex) hidx_fit' p hni',
      hs2_savemem, hsave_preserves _ _ (fun h => hnst (hsave_stack _ h)), hs2a_stateMem,
      writeN_q_unchanged s1.mem (addr stateSlot) (addr a.state) hst_fit' p hns',
      hs1_mem, hm0]
  have hs6_mem_fixed : SameBytes m s6.mem.read a.state (beaconStateMinBytes a.preset) := by
    intro i hi
    apply hs6_mem_nonstack
    intro hst; apply (hstack_apart _ hst).2.1; left
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_st; omega)]; omega
  have hs6_mem_w : SameBytes m s6.mem.read (a.state + withdrawalsPartOffset m a)
      (withdrawalMemBytes * withdrawalsCount m a) := by
    intro i hi
    apply hs6_mem_nonstack
    intro hst; apply (hstack_apart _ hst).2.1; right; left
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_w; omega)]; omega
  have hloadC6 : bytesLoaded (cBytes a.preset) calleeBase s6.mem := by
    apply bytesLoaded_of_agree hloadC0
    intro k
    rw [hs6_mem_nonstack, hm0]
    intro hst
    have hk_lt : k.val < 93 := by rw [← cBytes_size a.preset]; exact k.isLt
    have hk' : (calleeBase + BitVec.ofNat 64 k.val - calleeBase).toNat < (cBytes a.preset).size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact k.isLt
    exact (hCAuth _ hk').2.2 (hadm.stackPerm _ hst).2
  let cArgs : CArgs := toPendingArgs a idxPtr outPtr
  have hdisj_slot_of_apart : ∀ p, Within outPtr 8 p → ¬Within a.state (beaconStateMinBytes a.preset) p :=
    fun p hp h2 => (hstack_apart p (hout_stack p hp)).2.1 (Or.inl h2)
  have hap1 : Apart outPtr 8 a.state (beaconStateMinBytes a.preset) := by
    have hpos : 0 < beaconStateMinBytes a.preset := by cases a.preset <;> decide
    exact apart_of_not_both_within hout_fit hfit_st (by decide) hpos hdisj_slot_of_apart
  have hap2 : Apart outPtr 8 (a.state + withdrawalsPartOffset m a) (withdrawalMemBytes * withdrawalsCount m a) := by
    by_cases hwz : withdrawalsCount m a = 0
    · rw [hwz, Nat.mul_zero]; apply apart_zero_of_mod8 (by rw [hout_val]; omega) (by omega)
    · have hpos : 0 < withdrawalMemBytes * withdrawalsCount m a := by
        unfold withdrawalMemBytes GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes; omega
      exact apart_of_not_both_within hout_fit hfit_w (by decide) hpos
        (fun p hp1 hp2 => (hstack_apart p (hout_stack p hp1)).2.1 (Or.inr (Or.inl hp2)))
  have hap3 : Apart outPtr 8 idxPtr 8 := by
    unfold Apart; rw [hout_val, hidx_val]; omega
  have hcEnt : GetPendingBalanceToWithdrawForBuilder.entry s6.mem.read cArgs :=
    entry_to_pending ⟨hs8, hfit_st, hwo8, hwoGe, hfit_w, hbo8, hboGe, hfit_b, hbidx_lt⟩
      hs6_mem_fixed (by rw [hidx_val]; omega) hidx_fit
      (by rw [hout_val]; omega) hout_fit hap1 hap2 hap3
  have hidx_read : s6.mem.readSize .q (addr idxPtr) = BitVec.ofNat 64 a.builderIndex := by
    have hr1 : ∀ j < 8, s6.mem.read (addr idxPtr + BitVec.ofNat 64 j) = s3.mem.read (addr idxPtr + BitVec.ofNat 64 j) := by
      intro j hj
      have hnr : ¬Within retSlot 8 (addr idxPtr + BitVec.ofNat 64 j) := by
        unfold Within addr; rw [BitVec.add_comm, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega), hretSlot_val, hidx_val]; omega
      rw [hs6_mem_raw, hs6_ret_arg,
        writeN_q_unchanged s5.mem (addr retSlot) (s5.rip + 5#64)
          (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega)]; exact hretSlot_fit) _
          (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega)]; exact hnr),
        hs5_mem, hs4_mem]
    rw [readSize_eq_of_agree hr1, hs3]
    exact readSize_q_writeN_self s2.mem (addr idxPtr) (BitVec.ofNat 64 a.builderIndex)
      (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)]; exact hidx_fit)
  have hidx_val_eq : GetPendingBalanceToWithdrawForBuilder.builderIndexVal s6.mem.read cArgs = a.builderIndex := by
    unfold GetPendingBalanceToWithdrawForBuilder.builderIndexVal
    dsimp only [cArgs, toPendingArgs]
    rw [← readSize_q_u64At s6.mem s6.mem.read idxPtr (fun _ => rfl) hidx_fit, hidx_read, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hbidx_lt (buildersCount_lt m a))]
  have hpo_congr : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome s6.mem.read cArgs = pendingOutcome m a :=
    twoPhaseOutcome_congr hs6_mem_fixed hs6_mem_w hidx_val_eq
  let vC : Lantern.Models.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.Variant :=
    ⟨none, a.preset, some .gloas, match a.preset with | .mainnet => 0 | .minimal => 1⟩
  have hvC_mem : vC ∈ Lantern.Models.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.variants := by
    dsimp only [vC]; cases a.preset <;> decide
  have hvC_pre : vC.preset = a.preset := rfl
  have hvC_bytes : Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.variantBytes vC = cBytes a.preset := by
    dsimp only [vC]; cases a.preset <;> rfl
  let eC : Env :=
    { base := calleeBase
      textSize := (cBytes a.preset).size
      fetch := fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase
      loaded := bytesLoaded (cBytes a.preset) calleeBase
      valid := True
      calleeName := fun _ => ""
      cpu := s6
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hret_slot_val : s6.mem.readSize .q (s6.regs.get .rsp) = e.base + 34#64 := by
    rw [hs6_mem_raw, hs6_ret_arg, hs6_rsp,
      readSize_q_writeN_self s5.mem (addr retSlot) (s5.rip + 5#64)
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega)]; exact hretSlot_fit),
      hs5_rip, BitVec.add_assoc]; congr 1
  have hcanon_retC : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
    rw [hret_slot_val]
    exact bytesLoaded_canonical_at hloadP0 34 (by rw [hszP]; decide)
  have hcStack_sub : ∀ p, stack eC p → stack e p := by
    intro p hp; unfold stack stackLow at hp ⊢; rw [hbound]
    dsimp only [eC] at hp; rw [hs6_rsp, hretSlot_addr] at hp
    exact stack_sub_caller rsp0 p hp
  have hcAdm : Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.machine.admissible
      eC s6.mem.read cArgs := by
    refine ⟨⟨⟨vC, hvC_mem, ?_⟩, ?_, rfl⟩, ⟨vC, hvC_mem, hvC_pre, ?_⟩⟩
    · refine ⟨by rw [hvC_bytes], by rw [hvC_bytes, hvC_pre], by rw [hvC_bytes], rfl, rfl⟩
    · refine
        { valid := trivial
          loaded := hloadC6
          live := hs6_live
          pc := by simp [eC, hs6_rip]
          memory := fun _ => rfl
          argCount := by simp [Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.argsList, GetPendingBalanceToWithdrawForBuilder.argsList]
          argFit := fun x hx => by
            simp [Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.argsList,
              GetPendingBalanceToWithdrawForBuilder.argsList, cArgs, toPendingArgs] at hx
            rcases hx with rfl | rfl | rfl
            · have hpos : 0 < beaconStateMinBytes a.preset := by cases a.preset <;> decide
              unfold Fits at hfit_st; omega
            · unfold Fits at hidx_fit; omega
            · unfold Fits at hout_fit; omega
          argValues := fun i hi => by
            have hi3 : i < 3 := by simpa [Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.argsList,
              GetPendingBalanceToWithdrawForBuilder.argsList] using hi
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
            · simpa [eC, cArgs, toPendingArgs, Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.argsList,
                GetPendingBalanceToWithdrawForBuilder.argsList, sysvArgRegs] using hs6_rdi
            · simpa [eC, cArgs, toPendingArgs, Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.argsList,
                GetPendingBalanceToWithdrawForBuilder.argsList, sysvArgRegs] using hs6_rsi
            · simpa [eC, cArgs, toPendingArgs, Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.argsList,
                GetPendingBalanceToWithdrawForBuilder.argsList, sysvArgRegs] using hs6_rdx
          direction := hs6_df
          aligned := by
            dsimp only [eC]; rw [hs6_rsp, hretSlot_addr]
            exact val_sub_48_aligned rsp0 hrsp0_ge hadm.aligned
          stackFits := by
            dsimp only [eC]; rw [hs6_rsp, hretSlot_addr]
            exact val_sub_48_stackFits rsp0 hrsp0_ge hrsp0_le
          returnCanonical := hcanon_retC
          stackApart := fun p hp => by
            have hp_e : stack e p := hcStack_sub p hp
            have hp_ret : Within retSlot 8 p := by
              unfold stack stackLow at hp; dsimp only [eC] at hp
              rw [hs6_rsp, hretSlot_addr, bv_sub48_add8_sub8 rsp0] at hp
              exact within_of_sub_lt8 hretSlot_addr.symm hretSlot_fit hp
            refine ⟨?_, ?_, ?_⟩
            · intro hcd
              exact (hCAuth _ hcd).2.2 (hadm.stackPerm _ hp_e).2
            · intro hr
              rcases readable_to_pending hs6_mem_fixed hr with hr' | hidx'
              · exact (hstack_apart p hp_e).2.1 hr'
              · unfold Within at hp_ret hidx'; rw [hretSlot_val] at hp_ret; rw [hidx_val] at hidx'; omega
            · intro hw
              change Within outPtr 8 p at hw
              unfold Within at hp_ret hw; rw [hretSlot_val] at hp_ret; rw [hout_val] at hw; omega
          dataApart := fun p hw hcd => by
            change Within outPtr 8 p at hw
            exact (hCAuth _ hcd).2.2 (hadm.stackPerm _ (hout_stack _ hw)).2
          codePerm := fun p hc => ⟨(hCAuth _ hc).1, (hCAuth _ hc).2.1⟩
          stackPerm := fun p hp => hadm.stackPerm p (hcStack_sub p hp)
          readPerm := fun p hr => by
            rcases readable_to_pending hs6_mem_fixed hr with hr' | hidx'
            · exact hread_perm p hr'
            · exact (hadm.stackPerm p (hidx_stack p hidx')).1
          writePerm := fun p hw => hadm.stackPerm p (hout_stack p hw) }
    · refine ⟨by rw [hvC_bytes], by rw [hvC_bytes, hvC_pre], by rw [hvC_bytes], rfl, rfl⟩
  -- Invoke callee's equal theorem and callee_trace_info
  obtain ⟨⟨(fc : Cpu), runC, trC, hrunC, hclC, rfl⟩, _⟩ :=
    Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.equal eC s6.mem.read cArgs hcEnt hcAdm
  let fullCA : GetPendingBalanceToWithdrawForBuilder.ABI.Args := ⟨cArgs, a.stateBytes⟩
  have hfullA : ∀ p, Within a.state a.stateBytes p → e.authority.readable p ∧ ¬stack e p := by
    intro p hp
    exact ⟨hadm.readPerm p (Or.inl hp), fun hs => (hadm.stackApart p hs).2.1 (Or.inl hp)⟩
  have hoffC : GetPendingBalanceToWithdrawForBuilder.partOffset s6.mem.read cArgs =
      withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
    exact u64At_eq_of_sameBytes hs6_mem_fixed (by dsimp only [cArgs, toPendingArgs]; cases a.preset <;> decide)
  have hcountC : GetPendingBalanceToWithdrawForBuilder.partCount s6.mem.read cArgs =
      withdrawalsCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsCount
    exact u64At_eq_of_sameBytes hs6_mem_fixed (by dsimp only [cArgs, toPendingArgs]; cases a.preset <;> decide)
  have hLeafEntry : GetPendingBalanceToWithdrawForBuilder.ABI.Entry s6.mem.read fullCA := by
    refine ⟨habi.stateAligned, habi.stateFits, ?_, ?_, ?_, ?_, hidx_fit, ?_, hout_fit, ?_, hap3⟩
    · change GetPendingBalanceToWithdrawForBuilder.partOffset s6.mem.read cArgs % 8 = 0
      rw [hoffC]; exact habi.withdrawalsAligned
    · change GetPendingBalanceToWithdrawForBuilder.ABI.fixedStateBytes a.preset ≤
        GetPendingBalanceToWithdrawForBuilder.partOffset s6.mem.read cArgs
      rw [hoffC]
      exact Nat.le_trans habi.buildersAfterFixed (by have := habi.buildersInside; omega)
    · change GetPendingBalanceToWithdrawForBuilder.partOffset s6.mem.read cArgs +
        withdrawalMemBytes * GetPendingBalanceToWithdrawForBuilder.partCount s6.mem.read cArgs ≤ a.stateBytes
      rw [hoffC, hcountC]
      exact Nat.le_trans habi.withdrawalsInside habi.logicalInside
    · change idxPtr % 8 = 0
      rw [hidx_val]; omega
    · change outPtr % 8 = 0
      rw [hout_val]; omega
    · apply apart_of_not_both_within hout_fit habi.stateFits (by decide)
      · have hb := habi.buildersAfterFixed
        have hi := habi.buildersInside
        have hw := habi.withdrawalsInside
        have hl := habi.logicalInside
        have hf : 0 < GetBuilderBidLimit.ABI.fixedStateBytes a.preset := by cases a.preset <;> decide
        omega
      · intro p ho hs
        exact (hfullA p hs).2 (hout_stack p ho)
  have hLeafAdmission :
      Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine.admissible
        eC s6.mem.read fullCA :=
    ⟨hcAdm, fun p hp => ⟨(hfullA p hp).1, fun hs => (hfullA p hp).2 (hcStack_sub p hs)⟩⟩
  obtain ⟨_, hLeafPost⟩ :=
    Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal
      eC s6.mem.read fullCA hLeafEntry hLeafAdmission
  obtain ⟨hGC, hRetFullC⟩ := hLeafPost fc (project eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  have hRetC : Returned eC fc := hRetFullC.1
  have hdisjOutC : ∀ k < 93, ¬Within outPtr 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hk' : (calleeBase + BitVec.ofNat 64 k - calleeBase).toNat < (cBytes a.preset).size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), hszC]; exact hk
    exact (hCAuth _ hk').2.2 (hadm.stackPerm _ (hout_stack _ hw)).2
  have hdisjStackC : ∀ j < 8, ¬Within outPtr 8 (s6.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    rw [hs6_rsp, hretSlot_addr] at hw
    unfold Within at hw
    rw [val_sub_add_off hrsp0_ge' hrsp0_le' (by omega), hout_val] at hw; dsimp only [rsp0] at hw; omega
  have hmem_read_c : ∀ p, GetPendingBalanceToWithdrawForBuilder.readable s6.mem.read cArgs p →
      s6.mem.read p = s6.mem.read p := fun _ _ => rfl
  obtain ⟨hC_map, hC_acc, hC_nc, hC_rsp⟩ :=
    callee_trace_info hcEnt rfl hloadC6 hs6_live (hs6_rip.trans (BitVec.add_zero calleeBase).symm) hmem_read_c hs6_rdi hs6_rsi hs6_rdx
      hdisjOutC hdisjStackC hcanon_retC hrunC hclC
  have hfc_df : fc.flags.df = false := hRetC.2.2.2
  have hfc_rip : fc.rip = e.base + 34#64 := by
    have h1 := hRetC.1; change fc.rip = s6.mem.readSize .q (s6.regs.get .rsp) at h1
    rw [h1, hret_slot_val]
  have hfc_rsp : fc.regs.get .rsp = rsp0 - 40#64 := by
    have h1 := hRetC.2.1
    dsimp only [Lantern.Proofs.X86_64.Contract.Returned, eC, calleeEnv] at h1
    rw [h1, hs6_rsp, hretSlot_addr]; exact bv_sub48_add8 rsp0
  have hfc_live : fc.ms = none := by
    have hne : trC ≠ [] := by
      intro he; rw [he] at hC_map
      have hlen := congrArg List.length hC_map
      simp [cFullInstrs] at hlen
    have hsplit : trC = trC.dropLast ++ [trC.getLast hne] := list_split_last trC hne
    have hrunC' : Run eC.fetch eC.cpu (trC.dropLast ++ [trC.getLast hne]) fc := hsplit ▸ hrunC
    obtain ⟨sLast, hsL_live, hsL_fetch, hsL_rip, hfc_eq⟩ := run_last_step hrunC'
    have hlast_instr : (trC.getLast hne).2 = ciRet := by
      have hgl : (trC.map Prod.snd).getLast (by simp [hne]) = (trC.getLast hne).2 :=
        List.getLast_map (f := Prod.snd) (by simp [hne])
      rw [← hgl]
      exact (list_getLast_congr hC_map).trans (cFullInstrs_getLast s6.mem.read cArgs)
    have hsL_lt : (sLast.rip - calleeBase).toNat < (cBytes a.preset).size :=
      fetchAt_some_lt (cBytes a.preset) (cInstrAt a.preset) calleeBase sLast ciRet (by decide) (hlast_instr ▸ hsL_fetch)
    have hne_rip : fc.rip ≠ sLast.rip := by
      intro heq
      apply hCDisj (e.base + 34#64)
      · unfold code; rw [htsP, presetBytes_size]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; decide
      · rw [← hfc_rip, heq]; exact hsL_lt
    rw [hfc_eq, hlast_instr]
    rcases step_ret_live_or_rip sLast hsL_live with h1 | h2
    · exact h1
    · exfalso; rw [hfc_eq, hlast_instr] at hne_rip; exact hne_rip h2
  -- Extract callee post-state guarantees
  have hC_acc_caller : accessList (observe s6 (cFullInstrs s6.mem.read cArgs)) =
      cFullAccesses_caller m a outPtr (rsp0 - 48#64) := by
    rw [hC_acc, hs6_rsp, hretSlot_addr]
    exact cFullAccesses_congr hrsp0_ge hs6_mem_fixed hs6_mem_w hfit_w hidx_val_eq
      (by apply Eq.symm; simp [idxPtr, bv_sub48_add8])
  have hfc_unch : ∀ p, ¬Within outPtr 8 p → ¬stack eC p → fc.mem.read p = s6.mem.read p :=
    fun p hnw hnst => hGC.unchanged p hnw (fun h => h) hnst
  have hfc_mem_nonstack : ∀ p, ¬stack e p → fc.mem.read p = m p := by
    intro p hnst
    have hnw : ¬Within outPtr 8 p := fun h => hnst (hout_stack p h)
    have hnc : ¬stack eC p := fun h => hnst (hcStack_sub p h)
    rw [hfc_unch p hnw hnc, hs6_mem_nonstack p hnst]
  have hfc_loadP : bytesLoaded (linkedBytes a.preset disp) e.base fc.mem := by
    refine bytesLoaded_of_agree hloadP0 (fun k => ?_)
    have hnst : ¬stack e (e.base + BitVec.ofNat 64 k.val) := by
      intro hst; apply (hadm.stackApart _ hst).1
      unfold code; rw [htsP, presetBytes_size]
      have hk_lt : k.val < 107 := by rw [← hszP]; exact k.isLt
      have hsub : (e.base + BitVec.ofNat 64 k.val - e.base).toNat = k.val := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64)]
      change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < 107; rw [hsub]; exact hk_lt
    rw [hfc_mem_nonstack _ hnst, hm0]
  have hfc_cs : ∀ g ∈ sysvCalleeSaved, fc.regs.get g = s6.regs.get g := hRetC.2.2.1
  have hresC := (GetPendingBalanceToWithdrawForBuilder.result_eq_twoPhaseOutcome
    s6.mem.read cArgs (project eC fc trC).status fc.mem.read).mp hGC.result.1
  rw [hpo_congr] at hresC
  have hfc_stateSlot : fc.mem.readSize .q (addr stateSlot) = addr a.state := by
    apply readSize_eq_of_agree (m₂ := s6.mem) _ |>.trans ?_
    · intro j hj
      have hadd : (addr stateSlot + BitVec.ofNat 64 j).toNat = stateSlot + j := by
        rw [addr_add_nat _ j (by unfold Fits at hstSlot_fit; omega), addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]
      apply hfc_unch
      · unfold Within; rw [hadd, hstSlot_val, hout_val]; omega
      · dsimp only [stack, stackLow, eC, calleeEnv]; rw [hs6_rsp, hretSlot_addr, bv_sub48_add8_sub8]
        have h48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := val_sub_toNat_lt hrsp0_ge (by omega)
        rw [BitVec.toNat_sub, h48, hadd, hstSlot_val]; omega
    · apply readSize_eq_of_agree (m₂ := s2.mem) _ |>.trans ?_
      · intro j hj
        have hadd : (addr stateSlot + BitVec.ofNat 64 j).toNat = stateSlot + j := by
          rw [addr_add_nat _ j (by unfold Fits at hstSlot_fit; omega), addr, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]
        rw [hs6_mem_raw, hs6_ret_arg,
          writeN_q_unchanged s5.mem (addr retSlot) (s5.rip + 5#64)
            (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega)]; exact hretSlot_fit) _
            (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega),
                  hadd, hstSlot_val, hretSlot_val]; omega),
          hs5_mem, hs4_mem, hs3]
        exact writeN_q_unchanged s2.mem (addr idxPtr) (BitVec.ofNat 64 a.builderIndex)
          (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)]; exact hidx_fit) _
          (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega),
                hadd, hstSlot_val, hidx_val]; omega)
      · rw [hs2_savemem, hs2a_stateMem]
        have same : ∀ j < 8,
            ((s1.mem.writeN (addr stateSlot) (addr a.state) 8).writeN
              (addr saveOut) (addr a.out) 8).read (addr stateSlot + BitVec.ofNat 64 j) =
            (s1.mem.writeN (addr stateSlot) (addr a.state) 8).read (addr stateSlot + BitVec.ofNat 64 j) := by
          intro j hj
          apply hsave_preserves
          unfold Within saveOut
          have hadd : (addr stateSlot + BitVec.ofNat 64 j).toNat = stateSlot + j := by
            rw [addr_add_nat _ j (by unfold Fits at hstSlot_fit; omega), addr,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]
          rw [hadd, hstSlot_val]
          omega
        rw [readSize_eq_of_agree same]
        exact readSize_q_writeN_self s1.mem (addr stateSlot) (addr a.state)
          (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]; exact hstSlot_fit)
  have hfc_idxSlot : fc.mem.readSize .q (addr idxPtr) = BitVec.ofNat 64 a.builderIndex := by
    apply (readSize_eq_of_agree (m₂ := s6.mem) fun j hj => ?_).trans hidx_read
    have hadd : (addr idxPtr + BitVec.ofNat 64 j).toNat = idxPtr + j := by
      rw [addr_add_nat _ j (by unfold Fits at hidx_fit; omega), addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)]
    apply hfc_unch
    · unfold Within; rw [hadd, hidx_val, hout_val]; omega
    · dsimp only [stack, stackLow, eC, calleeEnv]; rw [hs6_rsp, hretSlot_addr, bv_sub48_add8_sub8]
      have h48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := val_sub_toNat_lt hrsp0_ge (by omega)
      rw [BitVec.toNat_sub, h48, hadd, hidx_val]; omega
  have hfc_ret_agree : ∀ j < 8, fc.mem.read (rsp0 + BitVec.ofNat 64 j) = e.cpu.mem.read (rsp0 + BitVec.ofNat 64 j) := by
    intro j hj
    have hadd : (rsp0 + BitVec.ofNat 64 j).toNat = rsp0.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnw_out : ¬Within outPtr 8 (rsp0 + BitVec.ofNat 64 j) := by
      unfold Within; rw [hadd, hout_val]; omega
    have hnc_eC : ¬stack eC (rsp0 + BitVec.ofNat 64 j) := by
      dsimp only [stack, stackLow, eC, calleeEnv]; rw [hs6_rsp, hretSlot_addr, bv_sub48_add8_sub8]
      have h48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := val_sub_toNat_lt hrsp0_ge (by omega)
      rw [BitVec.toNat_sub, h48, hadd]; omega
    rw [hfc_unch _ hnw_out hnc_eC, hs6_mem_raw, hs6_ret_arg]
    rw [writeN_q_unchanged s5.mem (addr retSlot) (s5.rip + 5#64)
      (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega)]; exact hretSlot_fit) _
      (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hretSlot_fit; omega),
            hadd, hretSlot_val]; omega),
      hs5_mem, hs4_mem, hs3,
      writeN_q_unchanged s2.mem (addr idxPtr) (BitVec.ofNat 64 a.builderIndex)
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega)]; exact hidx_fit) _
        (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega),
              hadd, hidx_val]; omega),
      hs2_savemem, hsave_preserves _ _ (by unfold Within saveOut; rw [hadd]; omega), hs2a_stateMem,
      writeN_q_unchanged s1.mem (addr stateSlot) (addr a.state)
        (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega)]; exact hstSlot_fit) _
        (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hstSlot_fit; omega),
              hadd, hstSlot_val]; omega),
      hs1_mem]
  -- Pre-call trace and properties
  let tPre : List (Val × Instr) :=
    [(e.cpu.rip, i00), (s1.rip, i04), (s2a.rip, iSaveOut), (s2b.rip, iReadIndex), (s2.rip, i09), (s3.rip, i0d), (s4.rip, i10)]
  let pCall : Val × Instr := (s5.rip, i15 disp)
  have hrunPre : Run e.fetch e.cpu tPre s5 :=
    .step hadm.live hf00 (hs1_raw ▸ .step hs1_live hf04 (hs2a_raw ▸ .step hs2a_live hfSave
      (hs2b_raw ▸ .step hs2b_live hfReadIndex (hs2_raw ▸ .step hs2_live hf09
        (hs3_raw ▸ .step hs3_live hf0d (hs4_raw ▸ .step hs4_live hf10 (hs5_raw ▸ .nil s5)))))))
  have hFPPre : nonintegerState s6 = nonintegerState e.cpu := by
    have hwalk : Run e.fetch e.cpu (tPre ++ [pCall]) s6 :=
      Run.append hrunPre (.step hs5_live hf15 (hs6_raw ▸ .nil s6))
    apply callerRun_preserves_nonintegerState a.preset disp hwalk
    intro x hx
    simp only [tPre, pCall, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨14, rfl⟩
    · exact ⟨17, rfl⟩
    · exact ⟨21, rfl⟩
    · exact ⟨24, rfl⟩
    · exact ⟨29, rfl⟩
  have hFPC : nonintegerState fc = nonintegerState s6 := hRetFullC.2
  have hCallInstruction : linkedCallInstruction e = some (i15 disp) := by
    unfold linkedCallInstruction
    exact hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base _ 29 (i15 disp) hloadP0 rfl rfl
      (by dsimp [i15]; rw [hszP]; decide))
  have hLeafControl : LeafControl e m a calleeBase (trC.map Prod.fst) := by
    have hwords := GetBuilderBidLimit.ABI.publicInputsAgree habi (fun p hp =>
      (hs6_mem_nonstack p (fun hs => (hadm.stackApart p hs).2.1 (habi.public_readable hp))).symm)
    refine ⟨s6, fc, trC, hcEnt, hcAdm, hwords.pending, hidx_val_eq, hrunC, hclC, rfl, hs6_rip, ?_, hs6_df, ?_⟩
    · change s6.regs.get .rsp = rsp0 - 48#64
      rw [hs6_rsp, hretSlot_addr]
    · intro g hg
      rcases hg with rfl | rfl | rfl <;>
        rw [hs6_oth _ (by decide), hs5_oth _ (by decide), hs4_oth _ (by decide), hs3,
          hs2_other _ (by decide), hs1_oth _ (by decide)]
  have hPrePCs : (tPre ++ [pCall]).map Prod.fst = prefixPCs e.base := by
    simp only [tPre, pCall, prefixPCs, bytePCs, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, hrip0, hs1_rip, hs2a_rip, hs2b_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip] <;> rfl
  have hrunC_e : Run e.fetch s6 trC fc := run_mono hAgreeCallee hrunC
  have hrun_foldl : ∀ {f : Cpu → Option Instr} {x y : Cpu} {tr : List (Val × Instr)},
      Run f x tr y → (tr.map Prod.snd).foldl (fun st i => X86.step i st) x = y := by
    intro f x y tr hr
    induction hr with
    | nil _ => rfl
    | step _ _ _ ih => exact ih
  have hfold_pre : ([i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp] : List Instr).foldl (fun st i => X86.step i st) e.cpu = s6 := by
    simp only [List.foldl_cons, List.foldl_nil, ← hs1_raw, ← hs2a_raw, ← hs2b_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
    exact hs6_raw.symm
  have hfold_C : (cFullInstrs s6.mem.read cArgs).foldl (fun st i => X86.step i st) s6 = fc := by
    rw [← hC_map]; exact hrun_foldl hrunC
  have hobs_pre : observe e.cpu [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp] =
      [(e.cpu, i00), (s1, i04), (s2a, iSaveOut), (s2b, iReadIndex), (s2, i09), (s3, i0d), (s4, i10), (s5, i15 disp)] := by
    simp only [observe, ← hs1_raw, ← hs2a_raw, ← hs2b_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hacc_pre : accessList (observe e.cpu [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp]) =
      preAccesses a rsp0 := by
    rw [hobs_pre]
    have h2a_rsp : s2a.regs.get .rsp = rsp0 - 40#64 := by rw [hs2a, hs1_rsp]
    have h5_rsp : s5.regs.get .rsp = rsp0 - 40#64 := by
      rw [hs5_oth .rsp (by decide), hs4_oth .rsp (by decide), hs3, hs2_rsp]
    simp [preAccesses, accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
      i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15,
      h2a_rsp, ← hsave_addr, saveOut, hs1_rsp_add16, hstSlot_val, hreg_index, hs2_rsp, h5_rsp,
      bv_sub40_sub8]
  have hpre_writes_stack (da : DataAccess) (hda : da ∈ (preAccesses a rsp0).filter (·.write == true))
      (p : Val) (hp : p ∈ da.addresses) : stack e p := by
    simp only [List.mem_filter, preAccesses, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with ⟨rfl | rfl | rfl | rfl | rfl, hw⟩
    · rw [← hstSlot_val] at hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      exact hstSlot_stack _ (within_of_add hstSlot_fit (List.mem_range.mp hj))
    · change p ∈ (DataAccess.mk true (addr saveOut) 8).addresses at hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      exact hsave_stack _ (within_of_add hsave_fit (List.mem_range.mp hj))
    · simp at hw
    · rw [← hidx_addr] at hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      exact hidx_stack _ (within_of_add hidx_fit (List.mem_range.mp hj))
    · rw [← hretSlot_addr] at hp
      rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
      exact hretSlot_stack _ (within_of_add hretSlot_fit (List.mem_range.mp hj))
  have hpre_reads (da : DataAccess) (hda : da ∈ (preAccesses a rsp0).filter (·.write == false))
      (p : Val) (hp : p ∈ da.addresses) : ABISpec.readable m a p := by
    simp only [List.mem_filter, preAccesses, List.mem_cons, List.not_mem_nil, or_false] at hda
    rcases hda with ⟨rfl | rfl | rfl | rfl | rfl, hw⟩ <;> try simp at hw
    rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
    exact Or.inr (within_of_add habi.indexFits (List.mem_range.mp hj))
  have withinAddr {base len j : Nat} (fit : Fits base len) (less : j < len) :
      Within base len (addr (base + j)) := by
    rw [← addr_add_nat _ _ (by unfold Fits at fit; omega)]
    exact within_of_add fit less
  have hsameInput (f : Cpu)
      (hframe : ∀ p, ¬stack e p → ¬ABISpec.writable m a p → f.mem.read p = m p) :
      SameBytes m f.mem.read a.state a.stateBytes ∧ SameBytes m f.mem.read a.builderIndexPtr 8 := by
    have keep (p) (hp : ABISpec.readable m a p) : f.mem.read p = m p :=
      hframe p (fun hs => (hadm.stackApart p hs).2.1 hp) (habi.readable_apart hp)
    exact ⟨fun j hj => keep _ (Or.inl (withinAddr habi.stateFits hj)),
      fun j hj => keep _ (Or.inr (withinAddr habi.indexFits hj))⟩
  have hc_writes_stack : ∀ da ∈ (cFullAccesses_caller m a outPtr (rsp0 - 48#64)).filter (·.write == true),
      ∀ p ∈ da.addresses, stack e p := by
    intro da hda p hp
    simp only [List.mem_filter] at hda
    rcases hda with ⟨hda_mem, hda_w⟩
    have hl1 : ∀ acc idx rem, ∀ x ∈ cLoop1Accesses_caller m a acc idx rem, x.write = false := by
      intro acc idx rem; induction rem generalizing acc idx with
      | zero => intro x hx; cases hx
      | succ rem ih =>
        intro x hx; dsimp only [cLoop1Accesses_caller] at hx
        by_cases hwb : withdrawalBuilderIndex m a idx = a.builderIndex
        · simp only [hwb, ite_true] at hx
          by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
          · simp only [hov, ite_true] at hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> rfl
            · exact ih _ _ x hx
          · simp only [hov, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl
        · simp only [hwb, ite_false] at hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl
          · exact ih _ _ x hx
    have hl2 : ∀ acc idx rem, ∀ x ∈ cLoop2Accesses_caller m a acc idx rem, x.write = false := by
      intro acc idx rem; induction rem generalizing acc idx with
      | zero =>
        intro x hx; dsimp only [cLoop2Accesses_caller] at hx
        by_cases hpb : paymentBuilderIndex m a idx = a.builderIndex
        · simp only [hpb, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
        · simp only [hpb, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; rfl
      | succ rem ih =>
        intro x hx; dsimp only [cLoop2Accesses_caller] at hx
        by_cases hpb : paymentBuilderIndex m a idx = a.builderIndex
        · simp only [hpb, ite_true] at hx
          by_cases hov : acc + paymentAmount m a idx < 2 ^ 64
          · simp only [hov, ite_true] at hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> rfl
            · exact ih _ _ x hx
          · simp only [hov, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl
        · simp only [hpb, ite_false] at hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl
          · exact ih _ _ x hx
    unfold cFullAccesses_caller at hda_mem
    simp only [List.mem_append] at hda_mem
    rcases hda_mem with (((hda_mem | hda_mem) | hda_mem) | hda_mem)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_mem
      rcases hda_mem with rfl | rfl | rfl <;> simp at hda_w
    · have := hl1 _ _ _ _ hda_mem; simp [this] at hda_w
    · dsimp only [cMidAndLoop2Accesses_caller] at hda_mem
      by_cases htot : pendingWithdrawalsSum m a 0 (withdrawalsCount m a) < 2 ^ 64
      · simp only [htot, ite_true] at hda_mem
        have := hl2 _ _ _ _ hda_mem; simp [this] at hda_w
      · simp only [htot, ite_false] at hda_mem; cases hda_mem
    · dsimp only [cTailAccesses_caller] at hda_mem
      cases htp : pendingOutcome m a with
      | none =>
        rw [htp] at hda_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_mem
        subst hda_mem; simp at hda_w
      | some tot =>
        rw [htp] at hda_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_mem
        rcases hda_mem with rfl | rfl
        · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨k, hk, rfl⟩
          exact hout_stack _ (within_of_add hout_fit hk)
        · simp at hda_w
  have hc_reads_readable : ∀ da ∈ (cFullAccesses_caller m a outPtr (rsp0 - 48#64)).filter (·.write == false),
      ∀ p ∈ da.addresses, ¬stack e p → spec.readable m a p := by
    intro da hda p hp hnst
    simp only [List.mem_filter] at hda
    rcases hda with ⟨hda_mem, hda_r⟩
    have hin_st : ∀ {off : Nat}, off + 8 ≤ beaconStateMinBytes a.preset →
        ∀ q ∈ DataAccess.addresses ⟨false, addr (a.state + off), 8⟩, spec.readable m a q := by
      intro off hoff q hq
      left
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨k, hk, rfl⟩
      unfold Fits at hfit_st
      rw [addr_add_nat (a.state + off) k (by omega)]
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hidx_stk : ∀ q ∈ DataAccess.addresses ⟨false, addr ((rsp0 - 48#64 + 8#64).toNat), 8⟩, stack e q := by
      intro q hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨k, hk, rfl⟩
      have heq : (rsp0 - 48#64 + 8#64).toNat = idxPtr := by simp [idxPtr, bv_sub48_add8]
      rw [heq]
      exact hidx_stack _ (within_of_add hidx_fit hk)
    have hret_stk : ∀ q ∈ DataAccess.addresses ⟨false, rsp0 - 48#64, 8⟩, stack e q := by
      refine hstack_addr_lt rsp0 hrsp0_ge' hrsp0_le' false _ ?_ ?_ e (by rw [hbound]; rfl) rfl
      · rw [val_sub_toNat_lt hrsp0_ge' (by omega)]; omega
      · rw [val_sub_toNat_lt hrsp0_ge' (by omega)]; omega
    unfold cFullAccesses_caller at hda_mem
    simp only [List.mem_append] at hda_mem
    rcases hda_mem with (((hda_mem | hda_mem) | hda_mem) | hda_mem)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_mem
      rcases hda_mem with rfl | rfl | rfl
      · exact absurd (hidx_stk p hp) hnst
      · exact hin_st (by cases a.preset <;> decide) p hp
      · exact hin_st (by cases a.preset <;> decide) p hp
    · have hl1 : ∀ rem idx acc, idx + rem ≤ withdrawalsCount m a →
          da ∈ cLoop1Accesses_caller m a acc idx rem →
          ∀ q ∈ da.addresses, spec.readable m a q := by
        intro rem; induction rem with
        | zero => intro idx acc _ hx; cases hx
        | succ rem ih =>
          intro idx acc hle hx q hq
          have hi : idx < withdrawalsCount m a := by omega
          have hmem_w : ∀ off, off + 8 ≤ withdrawalMemBytes →
              da = ⟨false, addr (withdrawalAddr m a idx + off), 8⟩ →
              spec.readable m a q := by
            intro off hoff hdeq; subst hdeq
            right; left
            simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
            rcases hq with ⟨k, hk, rfl⟩
            unfold Fits at hfit_w
            unfold withdrawalAddr at ⊢
            unfold withdrawalMemBytes GetPendingBalanceToWithdrawForBuilder.withdrawalMemBytes at hfit_w hoff ⊢
            have hmul : 40 * (idx + 1) ≤ 40 * withdrawalsCount m a := Nat.mul_le_mul_left 40 hi
            rw [addr_add_nat _ k (by omega)]
            unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only [cLoop1Accesses_caller] at hx
          by_cases hwb : withdrawalBuilderIndex m a idx = a.builderIndex
          · simp only [hwb, ite_true] at hx
            by_cases hov : acc + withdrawalAmount m a idx < 2 ^ 64
            · simp only [hov, ite_true] at hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hmem_w _ (by decide) rfl
                · exact hmem_w _ (by decide) rfl
              · exact ih (idx + 1) _ (by omega) hx q hq
            · simp only [hov, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hmem_w _ (by decide) rfl
              · exact hmem_w _ (by decide) rfl
          · simp only [hwb, ite_false] at hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
              exact hmem_w _ (by decide) rfl
            · exact ih (idx + 1) acc (by omega) hx q hq
      exact hl1 (withdrawalsCount m a) 0 0 (Nat.le_of_eq (Nat.zero_add _)) hda_mem p hp
    · dsimp only [cMidAndLoop2Accesses_caller] at hda_mem
      by_cases htot : pendingWithdrawalsSum m a 0 (withdrawalsCount m a) < 2 ^ 64
      · simp only [htot, ite_true] at hda_mem
        have hmem_p : ∀ idx, idx < paymentsCount a.preset → ∀ off, off + 8 ≤ paymentMemBytes →
            da = ⟨false, addr (paymentAddr a idx + off), 8⟩ →
            ∀ q ∈ da.addresses, spec.readable m a q := by
          intro idx hi off hoff hdeq q hq; subst hdeq
          left
          simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
          rcases hq with ⟨k, hk, rfl⟩
          unfold Fits at hfit_st
          unfold paymentAddr paymentMemBytes GetPendingBalanceToWithdrawForBuilder.paymentMemBytes at hoff ⊢
          have hpay_le : builderPendingPaymentsOffset a.preset + 0x38 * paymentsCount a.preset ≤ beaconStateMinBytes a.preset := by
            cases a.preset <;> decide
          have hmul : 0x38 * (idx + 1) ≤ 0x38 * paymentsCount a.preset := Nat.mul_le_mul_left 0x38 hi
          rw [addr_add_nat (a.state + builderPendingPaymentsOffset a.preset + 0x38 * idx + off) k (by omega)]
          unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hl2 : ∀ rem acc idx, idx + rem < paymentsCount a.preset →
            da ∈ cLoop2Accesses_caller m a acc idx rem →
            ∀ q ∈ da.addresses, spec.readable m a q := by
          intro rem; induction rem with
          | zero =>
            intro acc idx hlt hx q hq
            have hi : idx < paymentsCount a.preset := by omega
            dsimp only [cLoop2Accesses_caller] at hx
            by_cases hpb : paymentBuilderIndex m a idx = a.builderIndex
            · simp only [hpb, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hmem_p idx hi _ (by decide) rfl q hq
              · exact hmem_p idx hi _ (by decide) rfl q hq
            · simp only [hpb, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
              subst hx; exact hmem_p idx hi _ (by decide) rfl q hq
          | succ rem ih =>
            intro acc idx hlt hx q hq
            have hi : idx < paymentsCount a.preset := by omega
            dsimp only [cLoop2Accesses_caller] at hx
            by_cases hpb : paymentBuilderIndex m a idx = a.builderIndex
            · simp only [hpb, ite_true] at hx
              by_cases hov : acc + paymentAmount m a idx < 2 ^ 64
              · simp only [hov, ite_true] at hx
                rw [List.mem_append] at hx
                rcases hx with hx | hx
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl
                  · exact hmem_p idx hi _ (by decide) rfl q hq
                  · exact hmem_p idx hi _ (by decide) rfl q hq
                · exact ih _ (idx + 1) (by omega) hx q hq
              · simp only [hov, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact hmem_p idx hi _ (by decide) rfl q hq
                · exact hmem_p idx hi _ (by decide) rfl q hq
            · simp only [hpb, ite_false] at hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
                exact hmem_p idx hi _ (by decide) rfl q hq
              · exact ih acc (idx + 1) (by omega) hx q hq
        have hsub_lt : 0 + (paymentsCount a.preset - 1) < paymentsCount a.preset := by
          cases a.preset <;> decide
        exact hl2 (paymentsCount a.preset - 1) (pendingWithdrawalsSum m a 0 (withdrawalsCount m a)) 0 hsub_lt hda_mem p hp
      · simp only [htot, ite_false] at hda_mem; cases hda_mem
    · dsimp only [cTailAccesses_caller] at hda_mem
      cases htp : pendingOutcome m a with
      | none =>
        rw [htp] at hda_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_mem
        subst hda_mem; exact absurd (hret_stk p hp) hnst
      | some tot =>
        rw [htp] at hda_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hda_mem
        rcases hda_mem with rfl | rfl
        · simp at hda_r
        · exact absurd (hret_stk p hp) hnst
  -- +0x1a: test %rax, %rax
  have hf1a : e.fetch fc = some i1a :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base fc 34 i1a hfc_loadP hfc_rip rfl (by dsimp [i1a]; rw [hszP]; decide))
  obtain ⟨p1, hp1_raw⟩ : ∃ p1, p1 = X86.step i1a fc := ⟨_, rfl⟩
  have hp1_st := step_test_self .rax 3 fc hfc_live
  have hp1_eq' : X86.step i1a fc = p1 := hp1_raw.symm
  dsimp only [i1a] at hp1_eq'; rw [hp1_eq'] at hp1_st
  obtain ⟨hp1_live, hp1_mem_raw, hp1_rip_raw, hp1_df_raw, hp1_zf_raw, hp1_reg⟩ := hp1_st
  have hp1_rip : p1.rip = e.base + 37#64 := by rw [hp1_rip_raw, hfc_rip, BitVec.add_assoc]; congr 1
  have hp1_rsp : p1.regs.get .rsp = rsp0 - 40#64 := by rw [hp1_reg .rsp, hfc_rsp]
  have hp1_df : p1.flags.df = false := by rw [hp1_df_raw, hfc_df]
  have hp1_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p1.mem := hp1_mem_raw ▸ hfc_loadP
  have hf1d : e.fetch p1 = some i1d :=
    hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p1 37 i1d hp1_loadP hp1_rip rfl (by dsimp [i1d]; rw [hszP]; decide))
  cases hpo : pendingOutcome m a with
  | none =>
    rw [hpo] at hresC
    rcases hresC with ⟨hstatC, _⟩
    have hfc_rax : fc.regs.get .rax = 4#64 := by
      apply BitVec.eq_of_toNat_eq
      change (project eC fc trC).status = 4 at hstatC
      simpa [project] using hstatC
    have hp1_zf : p1.flags.zf = false := by rw [hp1_zf_raw, hfc_rax]; decide
    have hp1_rax : p1.regs.get .rax = 4#64 := by rw [hp1_reg .rax, hfc_rax]
    -- +0x1d: jnz 0x3a -> +0x59 (89)
    have hcan_j : canonical (p1.rip + 2#64 + 0x3f#64) = true := by
      have h89 : p1.rip + 2#64 + 0x3f#64 = e.base + 102#64 := by rw [hp1_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
      rw [h89]
      exact bytesLoaded_canonical_at hloadP0 (k := 102) (by rw [hszP]; decide)
    obtain ⟨p2, hp2_raw⟩ : ∃ p2, p2 = X86.step i1d p1 := ⟨_, rfl⟩
    have hp2_st := step_jcc_q p1 .ne 0x3f#64 2 hp1_live (by simp [cc_ne_of_zf, hp1_zf, hcan_j])
    have hp2_eq' : X86.step i1d p1 = p2 := hp2_raw.symm
    dsimp only [i1d] at hp2_eq'; rw [hp2_eq'] at hp2_st
    obtain ⟨hp2_live, hp2_mem_raw, hp2_rip_raw, hp2_df_raw, hp2_regs⟩ := hp2_st
    have hp2_rip : p2.rip = e.base + 102#64 := by
      have hcc : Cc.eval .ne p1.flags = true := by simp [cc_ne_of_zf, hp1_zf]
      rw [hp2_rip_raw]; simp only [hcc, ite_true, hp1_rip, BitVec.add_assoc]; congr 1
    have hp2_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p2.mem := hp2_mem_raw ▸ hp1_loadP
    -- +0x59: add $40, %rsp -> +0x5d (93)
    have hf59 : e.fetch p2 = some i59 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p2 102 i59 hp2_loadP hp2_rip rfl (by dsimp [i59]; rw [hszP]; decide))
    obtain ⟨p3, hp3_raw⟩ : ∃ p3, p3 = X86.step i59 p2 := ⟨_, rfl⟩
    have hp3_st := step_add_rsp p2 hp2_live
    have hp3_eq' : X86.step i59 p2 = p3 := hp3_raw.symm
    rw [hp3_eq'] at hp3_st
    obtain ⟨hp3_live, hp3_mem_raw, hp3_rip_raw, hp3_df_raw, hp3_rsp_raw, hp3_reg⟩ := hp3_st
    have hp3_rip : p3.rip = e.base + 106#64 := by rw [hp3_rip_raw, hp2_rip, BitVec.add_assoc]; congr 1
    have hp3_rsp : p3.regs.get .rsp = rsp0 := by
      rw [hp3_rsp_raw, hp2_regs, hp1_rsp, bv_sub_40_add_40]
    have hp3_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p3.mem := hp3_mem_raw ▸ hp2_loadP
    have hp3_ret_val : p3.mem.readSize .q (p3.regs.get .rsp) = e.cpu.mem.readSize .q rsp0 := by
      rw [hp3_rsp]
      exact readSize_eq_of_agree (fun j hj => by rw [hp3_mem_raw, hp2_mem_raw, hp1_mem_raw]; exact hfc_ret_agree j hj)
    have hcanon3 : canonical (p3.mem.readSize .q (p3.regs.get .rsp)) = true := by
      rw [hp3_ret_val]; exact hadm.returnCanonical
    -- +0x5d: ret
    have hf5d : e.fetch p3 = some i5d :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p3 106 i5d hp3_loadP hp3_rip rfl (by dsimp [i5d]; rw [hszP]; decide))
    obtain ⟨p4, hp4_raw⟩ : ∃ p4, p4 = X86.step i5d p3 := ⟨_, rfl⟩
    have hp4_st := step_ret_q p3 hp3_live hcanon3
    have hp4_eq' : X86.step i5d p3 = p4 := hp4_raw.symm
    rw [hp4_eq'] at hp4_st
    obtain ⟨hp4_live, hp4_mem_raw, hp4_rip_raw, hp4_df_raw, hp4_rsp_raw, hp4_reg⟩ := hp4_st
    have hp4_rip : p4.rip = e.cpu.mem.readSize .q rsp0 := hp4_rip_raw.trans hp3_ret_val
    have hp4_rsp : p4.regs.get .rsp = rsp0 + 8#64 := by rw [hp4_rsp_raw, hp3_rsp]
    have hp4_df : p4.flags.df = false := by rw [hp4_df_raw, hp3_df_raw, hp2_df_raw, hp1_df]
    have hp4_rax : p4.regs.get .rax = 4#64 := by
      rw [hp4_reg .rax (by decide), hp3_reg .rax (by decide), hp2_regs, hp1_rax]
    have hp4_cs : ∀ g ∈ sysvCalleeSaved, p4.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rsi ∧ g ≠ .rdx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, by decide, by decide⟩
      rw [hp4_reg g hne.1, hp3_reg g hne.1, hp2_regs, hp1_reg g, hfc_cs g hg,
        hs6_oth g hne.1, hs5_oth g hne.2.2.2, hs4_oth g hne.2.2.1, hs3, hs2_other g (by exact callee_saved_ne_rsi hg), hs1_oth g hne.1]
    have hret : Returned e p4 := ⟨hp4_rip, hp4_rsp, hp4_cs, hp4_df⟩
    have hp4_mem_nonstack : ∀ p, ¬stack e p → p4.mem.read p = m p := by
      intro p hnst
      rw [hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw]
      exact hfc_mem_nonstack p hnst
    let tPost : List (Val × Instr) := [(fc.rip, i1a), (p1.rip, i1d), (p2.rip, i59), (p3.rip, i5d)]
    let trace : List (Val × Instr) := tPre ++ pCall :: (trC ++ tPost)
    have hrunPost : Run e.fetch fc tPost p4 :=
      .step hfc_live hf1a (hp1_raw ▸ .step hp1_live hf1d (hp2_raw ▸ .step hp2_live hf59
        (hp3_raw ▸ .step hp3_live hf5d (hp4_raw ▸ .nil p4))))
    have hrun : Run e.fetch e.cpu trace p4 :=
      Run.append hrunPre (.step hs5_live hf15 (hs6_raw ▸ Run.append hrunC_e hrunPost))
    have hclPost : closes 0 tPost = true := by simp [tPost, closes, isReturn, isCall, i1a, i1d, i59, i5d]
    have hcl : closes 0 trace = true := by
      apply closes_call_compose _ (by simp [isCall, pCall, i15]) (by simp [isReturn, pCall, i15]) hclC hclPost
      intro x hx
      simp only [tPre, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isCall, isReturn, i00, i04, iSaveOut, iReadIndex, i09, i0d, i10]
    have hobs_post : observe fc [i1a, i1d, i59, i5d] = [(fc, i1a), (p1, i1d), (p2, i59), (p3, i5d)] := by
      simp only [observe, ← hp1_raw, ← hp2_raw, ← hp3_raw]
    have hmap_full : trace.map Prod.snd =
        ([i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp] ++ cFullInstrs s6.mem.read cArgs) ++ [i1a, i1d, i59, i5d] := by
      simp only [trace, tPre, pCall, tPost, List.map_append, List.map_cons, List.map_nil, hC_map,
        List.cons_append, List.nil_append]
    have hobs_full : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp] ++
        observe s6 (cFullInstrs s6.mem.read cArgs) ++
        observe fc [i1a, i1d, i59, i5d] := by
      rw [hmap_full, observe_append, observe_append, List.foldl_append, hfold_pre, hfold_C]
    have hacc_post : accessList (observe fc [i1a, i1d, i59, i5d]) = [⟨false, p3.regs.get .rsp, 8⟩] := by
      rw [hobs_post]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        accessOf, dataAccesses, operandAccess]
      simp [i1a, i1d, i59, i5d]
    have hacc_full : accessList (observe e.cpu (trace.map Prod.snd)) =
        accessList (observe e.cpu [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp]) ++
        cFullAccesses_caller m a outPtr (rsp0 - 48#64) ++
        [⟨false, rsp0, 8⟩] := by
      rw [hobs_full]; simp only [accessList, List.flatMap_append]
      rw [show (observe s6 (cFullInstrs s6.mem.read cArgs)).flatMap (fun x => accessOf x.2 x.1) =
          cFullAccesses_caller m a outPtr (rsp0 - 48#64) from hC_acc_caller]
      rw [show (observe fc [i1a, i1d, i59, i5d]).flatMap (fun x => accessOf x.2 x.1) =
          [⟨false, p3.regs.get .rsp, 8⟩] from hacc_post, hp3_rsp]
    have hpost_stk_ret : ∀ p ∈ DataAccess.addresses ⟨false, rsp0, 8⟩, stack e p :=
      hstack_addr_lt rsp0 hrsp0_ge hrsp0_le false _ (by omega) (by omega) e (by rw [hbound]; rfl) rfl
    have hreads : (project e p4 trace).reads =
        (((fullAccesses m a rsp0).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      dsimp only [project, dataBytes]
      rw [hacc_full, hacc_pre]
      simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append]
      rfl
    have hwrites : (project e p4 trace).writes =
        (((fullAccesses m a rsp0).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      dsimp only [project, dataBytes]
      rw [hacc_full, hacc_pre]
      simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append]
      rfl
    have hcalls_eq : (project e p4 trace).calls = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
      dsimp only [project, calls]
      rw [hobs_full, List.filterMap_append, List.filterMap_append, hobs_pre, hobs_post]
      have hcal_pre : ([(e.cpu, i00), (s1, i04), (s2a, iSaveOut), (s2b, iReadIndex), (s2, i09), (s3, i0d), (s4, i10), (s5, i15 disp)].filterMap
          (fun x => callName e x.1 x.2)) = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
        have hc5 : callName e s5 (i15 disp) = some "lantern_get_pending_balance_to_withdraw_for_builder" := by
          dsimp only [callName, i15, isCall]
          have htgt : s5.rip + BitVec.ofNat 64 5 + disp = calleeBase := by
            rw [hs5_rip]; dsimp only [disp]; exact bv_add_disp e.base calleeBase
          simp [htgt, hCName]
        simp only [List.filterMap_cons, List.filterMap_nil, hc5,
          callName_none_of_not_call e e.cpu i00 (by simp [isCall, i00]),
          callName_none_of_not_call e s1 i04 (by simp [isCall, i04]),
          callName_none_of_not_call e s2a iSaveOut (by simp [isCall, iSaveOut]),
          callName_none_of_not_call e s2b iReadIndex (by simp [isCall, iReadIndex]),
          callName_none_of_not_call e s2 i09 (by simp [isCall, i09]),
          callName_none_of_not_call e s3 i0d (by simp [isCall, i0d]),
          callName_none_of_not_call e s4 i10 (by simp [isCall, i10])]
      have hcal_C : ((observe s6 (cFullInstrs s6.mem.read cArgs)).filterMap (fun x => callName e x.1 x.2)) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx; exact callName_none_of_not_call e x.1 x.2 (hC_nc x hx)
      have hcal_post : ([(fc, i1a), (p1, i1d), (p2, i59), (p3, i5d)].filterMap (fun x => callName e x.1 x.2)) = [] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          callName_none_of_not_call e fc i1a (by simp [isCall, i1a]),
          callName_none_of_not_call e p1 i1d (by simp [isCall, i1d]),
          callName_none_of_not_call e p2 i59 (by simp [isCall, i59]),
          callName_none_of_not_call e p3 i5d (by simp [isCall, i5d])]
      rw [hcal_pre, hcal_C, hcal_post]; rfl
    have heff_eq : (project e p4 trace).effects = [] := rfl
    have hsteps_eq : (project e p4 trace).steps = trace.length := rfl
    have hlen_tr : trace.length = 12 + trC.length := by
      simp [trace, tPre, pCall, tPost, List.length_append]; omega
    have hsteps_le : (project e p4 trace).steps ≤ stepBound m a := by
      rw [hsteps_eq]
      have hlenC : trC.length ≤ Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0) := by
        have h1 : trC.length = (project eC fc trC).steps := rfl
        have h2 := hGC.steps
        change (project eC fc trC).steps ≤
          Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound s6.mem.read cArgs at h2
        have h3 : Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound s6.mem.read cArgs =
            Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0) := by
          unfold Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound
          have hw : GetPendingBalanceToWithdrawForBuilder.partCount s6.mem.read cArgs =
              GetPendingBalanceToWithdrawForBuilder.partCount m (toPendingArgs a 0 0) := by
            unfold GetPendingBalanceToWithdrawForBuilder.partCount
            exact u64At_eq_of_sameBytes hs6_mem_fixed
              (by dsimp only [cArgs, toPendingArgs, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset, beaconStateMinBytes]; cases a.preset <;> decide)
          rw [hw]; simp [cArgs, toPendingArgs]
        omega
      rw [hlen_tr]; unfold stepBound; omega
    have hguar : ABISpec.Guarantees .x86_64 stepBound (stack e) m a (project e p4 trace) := by
      refine
        { result := ?_
          writes := fun p hp => by
            rw [hwrites] at hp
            simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append,
              List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, hns, _⟩
              exact absurd (hpre_writes_stack da (List.mem_filter.mpr hda) p hmem) (by simpa using hns)
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, hns, _⟩
              exact absurd (hc_writes_stack da (List.mem_filter.mpr hda) p hmem) (by simpa using hns)
            · simp at hp
          reads := fun p hp => by
            rw [hreads] at hp
            simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append,
              List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, _, _⟩
              left; exact hpre_reads da (List.mem_filter.mpr hda) p hmem
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, hns, _⟩
              left; exact habi.readable_of_footprint
                (hc_reads_readable da (List.mem_filter.mpr hda) p hmem (by simpa using hns))
            · simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
                Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, ⟨rfl, _⟩, hmem⟩, hns, _⟩
              exact absurd (hpost_stk_ret p hmem) (by simpa using hns)
          unchanged := fun p _ _ hnst => hp4_mem_nonstack p hnst
          rollback := fun _ p hp => hp4_mem_nonstack p
            (fun hs => (hadm.stackApart p hs).2.1 (Or.inl hp))
          noFailedEffects := fun _ => heff_eq
          calls := fun c hc => by
            rw [hcalls_eq] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            subst hc; decide
          effects := rfl
          stack := by
            dsimp only [project, stackUse]
            rw [hobs_full]
            have hbd56 : ABISpec.stackBound .x86_64 m a = 56 := rfl
            rw [hbd56]
            apply foldl_max_le _ _ 0 56 (by omega)
            intro x hx
            simp only [List.mem_append, hobs_pre, hobs_post, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hxC) | (rfl | rfl | rfl | rfl)
            · rw [bv_add8_sub_self]; decide
            · rw [hs1_rsp, bv_add8_sub40]; decide
            · rw [hs2a, hs1_rsp, bv_add8_sub40]; decide
            · rw [hs2b, hs2a, hs1_rsp, bv_add8_sub40]; decide
            · rw [hs2_rsp, bv_add8_sub40]; decide
            · rw [hs3, hs2_rsp, bv_add8_sub40]; decide
            · rw [hs4_oth .rsp (by decide), hs3, hs2_rsp, bv_add8_sub40]; decide
            · rw [hs5_oth .rsp (by decide), hs4_oth .rsp (by decide), hs3, hs2_rsp, bv_add8_sub40]; decide
            · rw [hC_rsp x hxC, hs6_rsp, hretSlot_addr, bv_add8_sub48]; decide
            · rw [hfc_rsp, bv_add8_sub40]; decide
            · rw [hp1_rsp, bv_add8_sub40]; decide
            · rw [hp2_regs, hp1_rsp, bv_add8_sub40]; decide
            · rw [hp3_rsp, bv_add8_sub_self]; decide
          steps := hsteps_le }
      · change GetBuilderBidLimit.ABI.result m a (p4.regs.get .rax).toNat p4.mem.read
        unfold GetBuilderBidLimit.ABI.result expectedResult; rw [hpo, hp4_rax]
        refine ⟨⟨rfl, fun j hj => ?_⟩, hsameInput p4 (fun p hs _ => hp4_mem_nonstack p hs)⟩
        exact hp4_mem_nonstack _ (fun hs =>
          (hadm.stackApart _ hs).2.2 (withinAddr habi.outFits hj))
    have hsteps_exact : (project e p4 trace).steps = expectedSteps m a := by
      have htr_len : trC.length = (cFullInstrs_caller m a).length := by
        have h1 : trC.length = (trC.map Prod.snd).length := (List.length_map _).symm
        rw [h1, hC_map, cFullInstrs_congr hs6_mem_fixed hs6_mem_w hidx_val_eq]
      rw [hsteps_eq, hlen_tr, htr_len]
      unfold expectedSteps; rw [hpo]
    have hFPPost : nonintegerState p4 = nonintegerState fc := by
      apply callerRun_preserves_nonintegerState a.preset disp hrunPost
      intro x hx
      simp only [tPost, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨34, rfl⟩
      · exact ⟨37, rfl⟩
      · exact ⟨102, rfl⟩
      · exact ⟨106, rfl⟩
    refine ⟨p4, trace, hrun, hcl, hguar, hret, ?_, hreads, hwrites, hcalls_eq, heff_eq,
      hsteps_exact, hFPPost.trans (hFPC.trans hFPPre), ?_⟩
    · intro limit hok
      unfold expectedResult at hok; rw [hpo] at hok; cases hok
    · refine ⟨calleeBase, trC.map Prod.fst, hCallInstruction, hLeafControl, ?_⟩
      have hPostPCs : tPost.map Prod.fst = suffixPCs e.base m a := by
        simp only [tPost, suffixPCs, hpo, bytePCs, List.map_cons, List.map_nil, hfc_rip, hp1_rip, hp2_rip, hp3_rip] <;> rfl
      calc
        trace.map Prod.fst = (tPre ++ [pCall]).map Prod.fst ++ (trC.map Prod.fst ++ tPost.map Prod.fst) := by
          simp [trace, List.append_assoc]
        _ = _ := by rw [hPrePCs, hPostPCs, List.append_assoc]
  | some pending =>
    rw [hpo] at hresC
    rcases hresC with ⟨hstatC, hout_hold⟩
    have hfc_rax : fc.regs.get .rax = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      change (project eC fc trC).status = 0 at hstatC
      simpa [project] using hstatC
    have hp1_zf : p1.flags.zf = true := by rw [hp1_zf_raw, hfc_rax]; decide
    -- +0x1d: jnz 0x3a (not taken -> +0x1f (31))
    obtain ⟨p2, hp2_raw⟩ : ∃ p2, p2 = X86.step i1d p1 := ⟨_, rfl⟩
    have hp2_can : canonical (p1.rip + 2#64) = true := by
      have h31 : p1.rip + 2#64 = e.base + 39#64 := by rw [hp1_rip, BitVec.add_assoc]; congr 1
      rw [h31]; exact bytesLoaded_canonical_at hloadP0 (k := 39) (by rw [hszP]; decide)
    have hp2_st := step_jcc_q p1 .ne 0x3f#64 2 hp1_live (by simp [cc_ne_of_zf, hp1_zf, hp2_can])
    have hp2_eq' : X86.step i1d p1 = p2 := hp2_raw.symm
    dsimp only [i1d] at hp2_eq'; rw [hp2_eq'] at hp2_st
    obtain ⟨hp2_live, hp2_mem_raw, hp2_rip_raw, hp2_df_raw, hp2_regs⟩ := hp2_st
    have hp2_rip : p2.rip = e.base + 39#64 := by
      have hcc : Cc.eval .ne p1.flags = false := by simp [cc_ne_of_zf, hp1_zf]
      rw [hp2_rip_raw]; simp only [hcc, Bool.false_eq_true, ↓reduceIte, hp1_rip, BitVec.add_assoc]; congr 1
    have hp2_rsp : p2.regs.get .rsp = rsp0 - 40#64 := by rw [hp2_regs, hp1_rsp]
    have hp2_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p2.mem := hp2_mem_raw ▸ hp1_loadP
    -- +0x1f (31): mov 16(%rsp), %rdi -> +0x24 (36)
    have hf1f : e.fetch p2 = some i1f :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p2 39 i1f hp2_loadP hp2_rip rfl (by dsimp [i1f]; rw [hszP]; decide))
    obtain ⟨p3, hp3_raw⟩ : ∃ p3, p3 = X86.step i1f p2 := ⟨_, rfl⟩
    have hp3_st := step_mov_reg_mem_q .rdi { base := some .rsp, disp := 16#64 } 5 p2 hp2_live
    have hp3_eq' : X86.step i1f p2 = p3 := hp3_raw.symm
    dsimp only [i1f] at hp3_eq'; rw [hp3_eq'] at hp3_st
    obtain ⟨hp3_live, hp3_mem_raw, hp3_rip_raw, hp3_df_raw, hp3_rdi_raw, hp3_reg⟩ := hp3_st
    have hp3_rip : p3.rip = e.base + 44#64 := by rw [hp3_rip_raw, hp2_rip, BitVec.add_assoc]; congr 1
    have hp3_rsp : p3.regs.get .rsp = rsp0 - 40#64 := by rw [hp3_reg .rsp (by decide), hp2_rsp]
    have hp3_rsp_add16 : p2.regs.get .rsp + 16#64 = addr stateSlot := by
      rw [hp2_rsp, hstSlot_addr]; exact bv_sub40_add16 rsp0
    have hp3_rdi : p3.regs.get .rdi = addr a.state := by
      rw [hp3_rdi_raw]; simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte]
      rw [show p2.regs.get .rsp + 0 + 16#64 = p2.regs.get .rsp + 16#64 from by
        change p2.regs.get .rsp + 0#64 + 16#64 = _; rw [BitVec.add_zero]]
      rw [hp3_rsp_add16, hp2_mem_raw, hp1_mem_raw, hfc_stateSlot]
    have hp3_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p3.mem := hp3_mem_raw ▸ hp2_loadP
    -- +0x24 (36): mov buildersCountOffset(%rdi), %rdx -> +0x2b (43)
    have hf24 : e.fetch p3 = some (i24 a.preset) :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p3 44 (i24 a.preset) hp3_loadP hp3_rip rfl (by dsimp [i24]; rw [hszP]; decide))
    obtain ⟨p4, hp4_raw⟩ : ∃ p4, p4 = X86.step (i24 a.preset) p3 := ⟨_, rfl⟩
    have hp4_st := step_mov_reg_mem_q .rdx { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } 7 p3 hp3_live
    have hp4_eq' : X86.step (i24 a.preset) p3 = p4 := hp4_raw.symm
    dsimp only [i24] at hp4_eq'; rw [hp4_eq'] at hp4_st
    obtain ⟨hp4_live, hp4_mem_raw, hp4_rip_raw, hp4_df_raw, _, hp4_reg⟩ := hp4_st
    have hp4_rip : p4.rip = e.base + 51#64 := by rw [hp4_rip_raw, hp3_rip, BitVec.add_assoc]; congr 1
    have hp4_rsp : p4.regs.get .rsp = rsp0 - 40#64 := by rw [hp4_reg .rsp (by decide), hp3_rsp]
    have hp4_rdi : p4.regs.get .rdi = addr a.state := by rw [hp4_reg .rdi (by decide), hp3_rdi]
    have hp4_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p4.mem := hp4_mem_raw ▸ hp3_loadP
    -- +0x2b (43): mov buildersOffset(%rdi), %rcx -> +0x32 (50)
    have hf2b : e.fetch p4 = some (i2b a.preset) :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p4 51 (i2b a.preset) hp4_loadP hp4_rip rfl (by dsimp [i2b]; rw [hszP]; decide))
    obtain ⟨p5, hp5_raw⟩ : ∃ p5, p5 = X86.step (i2b a.preset) p4 := ⟨_, rfl⟩
    have hp5_st := step_mov_reg_mem_q .rcx { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } 7 p4 hp4_live
    have hp5_eq' : X86.step (i2b a.preset) p4 = p5 := hp5_raw.symm
    dsimp only [i2b] at hp5_eq'; rw [hp5_eq'] at hp5_st
    obtain ⟨hp5_live, hp5_mem_raw, hp5_rip_raw, hp5_df_raw, hp5_rcx_raw, hp5_reg⟩ := hp5_st
    have hp5_rip : p5.rip = e.base + 58#64 := by rw [hp5_rip_raw, hp4_rip, BitVec.add_assoc]; congr 1
    have hp5_rsp : p5.regs.get .rsp = rsp0 - 40#64 := by rw [hp5_reg .rsp (by decide), hp4_rsp]
    have hp5_rdi : p5.regs.get .rdi = addr a.state := by rw [hp5_reg .rdi (by decide), hp4_rdi]
    have hp5_rcx : p5.regs.get .rcx = BitVec.ofNat 64 (buildersPartOffset m a) := by
      rw [hp5_rcx_raw]; simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte,
        show (0 : Val) = 0#64 from rfl, BitVec.add_zero, hp4_rdi]
      have hadd : addr a.state + BitVec.ofNat 64 (buildersOffset a.preset) =
          addr (a.state + buildersOffset a.preset) := by simp [addr, ← BitVec.ofNat_add]
      rw [hadd]
      have hfit_off : Fits (a.state + buildersOffset a.preset) 8 := by
        have hle : buildersOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
        unfold Fits at hfit_st ⊢; omega
      apply readSize_q_of_agree p4.mem m _ hfit_off
      intro j hj
      rw [hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw]
      apply hfc_mem_nonstack
      intro hst; apply (hstack_apart _ hst).2.1
      left; unfold Fits at hfit_st
      have hle : buildersOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
      unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hp5_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p5.mem := hp5_mem_raw ▸ hp4_loadP
    -- +0x32 (50): add %rdi, %rcx -> +0x35 (53)
    have hf32 : e.fetch p5 = some i32 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p5 58 i32 hp5_loadP hp5_rip rfl (by dsimp [i32]; rw [hszP]; decide))
    obtain ⟨p6, hp6_raw⟩ : ∃ p6, p6 = X86.step i32 p5 := ⟨_, rfl⟩
    have hp6_st := step_add_reg_reg_q .rcx .rdi 3 p5 hp5_live
    have hp6_eq' : X86.step i32 p5 = p6 := hp6_raw.symm
    dsimp only [i32] at hp6_eq'; rw [hp6_eq'] at hp6_st
    obtain ⟨hp6_live, hp6_mem_raw, hp6_rip_raw, hp6_df_raw, hp6_rcx_raw, hp6_reg⟩ := hp6_st
    have hp6_rip : p6.rip = e.base + 61#64 := by rw [hp6_rip_raw, hp5_rip, BitVec.add_assoc]; congr 1
    have hp6_rsp : p6.regs.get .rsp = rsp0 - 40#64 := by rw [hp6_reg .rsp (by decide), hp5_rsp]
    have hp6_rcx : p6.regs.get .rcx = addr (a.state + buildersPartOffset m a) := by
      rw [hp6_rcx_raw, hp5_rcx, hp5_rdi, addr, BitVec.add_comm, ← BitVec.ofNat_add]
    have hp6_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p6.mem := hp6_mem_raw ▸ hp5_loadP
    -- +0x35 (53): imul $0x60, (%rsp), %rdx -> +0x3a (58)
    have hf35 : e.fetch p6 = some i35 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p6 61 i35 hp6_loadP hp6_rip rfl (by dsimp [i35]; rw [hszP]; decide))
    obtain ⟨p7, hp7_raw⟩ : ∃ p7, p7 = X86.step i35 p6 := ⟨_, rfl⟩
    have hp7_st := step_imulr_mem_rsp p6 hp6_live
    have hp7_eq' : X86.step i35 p6 = p7 := hp7_raw.symm
    rw [hp7_eq'] at hp7_st
    obtain ⟨hp7_live, hp7_mem_raw, hp7_rip_raw, hp7_df_raw, hp7_rdx_raw, hp7_reg⟩ := hp7_st
    have hp7_rip : p7.rip = e.base + 66#64 := by rw [hp7_rip_raw, hp6_rip, BitVec.add_assoc]; congr 1
    have hp7_rsp : p7.regs.get .rsp = rsp0 - 40#64 := by rw [hp7_reg .rsp (by decide), hp6_rsp]
    have hp7_rcx : p7.regs.get .rcx = addr (a.state + buildersPartOffset m a) := by
      rw [hp7_reg .rcx (by decide), hp6_rcx]
    have hbidx_lt63 : a.builderIndex < 2 ^ 63 := by
      unfold Fits builderMemBytes at hfit_b
      have hmul : 0x60 * a.builderIndex < 0x60 * buildersCount m a := Nat.mul_lt_mul_of_pos_left hbidx_lt (by decide)
      omega
    have hp7_rdx : p7.regs.get .rdx = BitVec.ofNat 64 (a.builderIndex * 0x60) := by
      have hr : p6.mem.readSize .q (p6.regs.get .rsp) = BitVec.ofNat 64 a.builderIndex := by
        rw [hp6_rsp, ← hidx_addr, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw, hfc_idxSlot]
      rw [hp7_rdx_raw, hr]
      exact imulPair_q_of_small a.builderIndex 0x60 hbidx_lt63 (by decide)
    have hp7_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p7.mem := hp7_mem_raw ▸ hp6_loadP
    -- +0x3a (58): mov 0x48(%rcx,%rdx), %rax -> +0x3f (63)
    have hf3a : e.fetch p7 = some i3a :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p7 66 i3a hp7_loadP hp7_rip rfl (by dsimp [i3a]; rw [hszP]; decide))
    obtain ⟨p8, hp8_raw⟩ : ∃ p8, p8 = X86.step i3a p7 := ⟨_, rfl⟩
    have hp8_st := step_mov_reg_mem_q .rax { base := some .rcx, index := some .rdx, scale := .s1, disp := 0x48#64 } 5 p7 hp7_live
    have hp8_eq' : X86.step i3a p7 = p8 := hp8_raw.symm
    dsimp only [i3a] at hp8_eq'; rw [hp8_eq'] at hp8_st
    obtain ⟨hp8_live, hp8_mem_raw, hp8_rip_raw, hp8_df_raw, hp8_rax_raw, hp8_reg⟩ := hp8_st
    have hp8_rip : p8.rip = e.base + 71#64 := by rw [hp8_rip_raw, hp7_rip, BitVec.add_assoc]; congr 1
    have hp8_rsp : p8.regs.get .rsp = rsp0 - 40#64 := by rw [hp8_reg .rsp (by decide), hp7_rsp]
    have hp8_ea : Ea.addr { base := some .rcx, index := some .rdx, scale := .s1, disp := 0x48#64 } p7 (p7.rip + 5#64) =
        addr (builderAddr m a a.builderIndex + builderBalanceOffset) := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hp7_rcx, hp7_rdx]
      change BitVec.ofNat 64 (a.state + buildersPartOffset m a) +
          BitVec.ofNat 64 (a.builderIndex * 0x60) * 1#64 + 0x48#64 = _
      unfold builderAddr builderMemBytes builderBalanceOffset addr
      rw [show BitVec.ofNat 64 (a.builderIndex * 0x60) * 1#64 = BitVec.ofNat 64 (0x60 * a.builderIndex) from by
        rw [BitVec.mul_one, Nat.mul_comm]]
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hp8_rax : p8.regs.get .rax = BitVec.ofNat 64 (builderBalance m a) := by
      rw [hp8_rax_raw, hp8_ea]
      have hfit_bal : Fits (builderAddr m a a.builderIndex + builderBalanceOffset) 8 := by
        unfold Fits at hfit_b ⊢
        unfold builderAddr builderMemBytes builderBalanceOffset at ⊢
        unfold builderMemBytes at hfit_b
        have hmul : 0x60 * (a.builderIndex + 1) ≤ 0x60 * buildersCount m a := Nat.mul_le_mul_left 0x60 hbidx_lt
        omega
      apply readSize_q_of_agree p7.mem m _ hfit_bal
      intro j hj
      rw [hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw]
      apply hfc_mem_nonstack
      intro hst; apply (hstack_apart _ hst).2.1
      right; right
      unfold Fits at hfit_b
      unfold builderMemBytes at hfit_b
      have hmul : 0x60 * (a.builderIndex + 1) ≤ 0x60 * buildersCount m a := Nat.mul_le_mul_left 0x60 hbidx_lt
      unfold Within builderAddr builderMemBytes builderBalanceOffset
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hp8_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p8.mem := hp8_mem_raw ▸ hp7_loadP
    -- +0x3f (63): sub 8(%rsp), %rax -> +0x44 (68)
    have hf3f : e.fetch p8 = some i3f :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p8 71 i3f hp8_loadP hp8_rip rfl (by dsimp [i3f]; rw [hszP]; decide))
    obtain ⟨p9, hp9_raw⟩ : ∃ p9, p9 = X86.step i3f p8 := ⟨_, rfl⟩
    have hp9_st := step_sub_reg_mem_q .rax { base := some .rsp, disp := 8#64 } 5 p8 hp8_live
    have hp9_eq' : X86.step i3f p8 = p9 := hp9_raw.symm
    dsimp only [i3f] at hp9_eq'; rw [hp9_eq'] at hp9_st
    obtain ⟨hp9_live, hp9_mem_raw, hp9_rip_raw, hp9_df_raw, hp9_cf_raw, hp9_rax_raw, hp9_reg⟩ := hp9_st
    have hp9_rip : p9.rip = e.base + 76#64 := by rw [hp9_rip_raw, hp8_rip, BitVec.add_assoc]; congr 1
    have hp9_rsp : p9.regs.get .rsp = rsp0 - 40#64 := by rw [hp9_reg .rsp (by decide), hp8_rsp]
    have hp9_ea : Ea.addr { base := some .rsp, disp := 8#64 } p8 (p8.rip + 5#64) = addr outPtr := by
      simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, hp8_rsp, hout_addr]
      change rsp0 - 40#64 + 0#64 + 8#64 = _
      rw [BitVec.add_zero, bv_sub40_add8]
    have hp8_out_val : p8.mem.readSize .q (addr outPtr) = BitVec.ofNat 64 pending := by
      have h1 : ∀ j < 8, p8.mem.read (addr outPtr + BitVec.ofNat 64 j) = fc.mem.read (addr outPtr + BitVec.ofNat 64 j) := by
        intro j _; rw [hp8_mem_raw, hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw]
      rw [readSize_eq_of_agree h1]
      dsimp only [HoldsU64, cArgs, toPendingArgs] at hout_hold
      rw [readSize_q_eq_ofNat_u64At fc.mem fc.mem.read outPtr (fun _ => rfl) hout_fit, hout_hold.2]
    have hpend_lt : pending < 2 ^ 64 := hout_hold.1
    have hbal_lt : builderBalance m a < 2 ^ 64 := builderBalance_lt m a
    have hp9_cf : p9.flags.cf = decide (builderBalance m a < pending) := by
      rw [hp9_cf_raw, hp9_ea, hp8_out_val, hp8_rax, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hpend_lt]
    have hp9_rax : p9.regs.get .rax = BitVec.ofNat 64 (builderBalance m a) - BitVec.ofNat 64 pending := by
      rw [hp9_rax_raw, hp9_ea, hp8_out_val, hp8_rax]
    have hp9_loadP : bytesLoaded (linkedBytes a.preset disp) e.base p9.mem := hp9_mem_raw ▸ hp8_loadP
    -- +0x44 (68): jae +2 -> +0x48 (72), with optional +0x46 (70) xor %eax, %eax
    have hf44 : e.fetch p9 = some i44 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base p9 76 i44 hp9_loadP hp9_rip rfl (by dsimp [i44]; rw [hszP]; decide))
    have hbranch : ∃ (q8 : Cpu) (tBranch : List (Val × Instr)),
        Run e.fetch p9 tBranch q8 ∧
        q8.ms = none ∧
        q8.rip = e.base + 80#64 ∧
        q8.mem = p9.mem ∧
        q8.flags.df = p9.flags.df ∧
        q8.regs.get .rax = BitVec.ofNat 64 (builderBalance m a - pending) ∧
        q8.regs.get .rsp = rsp0 - 40#64 ∧
        (∀ g ∈ sysvCalleeSaved, q8.regs.get g = p9.regs.get g) ∧
        (∀ x ∈ tBranch, isCall x.2 = false ∧ isReturn x.2 = false) ∧
        accessList (observe p9 (tBranch.map Prod.snd)) = [] ∧
        (∀ x ∈ observe p9 (tBranch.map Prod.snd), x.1.regs.get .rsp = rsp0 - 40#64) ∧
        tBranch.length = (if pending ≤ builderBalance m a then 1 else 2) ∧
        (∀ x ∈ tBranch, ∃ offset, instrAt a.preset disp offset = some x.2) ∧
        tBranch.map Prod.fst = saturationPCs e.base pending (builderBalance m a) := by
      by_cases hle : pending ≤ builderBalance m a
      · have hcf_f : p9.flags.cf = false := by rw [hp9_cf]; exact decide_eq_false (by omega)
        have hae_t : Cc.eval .ae p9.flags = true := by simp [cc_ae_of_cf, hcf_f]
        have hcan_j : canonical (p9.rip + 2#64 + 2#64) = true := by
          have h72 : p9.rip + 2#64 + 2#64 = e.base + 80#64 := by rw [hp9_rip, BitVec.add_assoc, BitVec.add_assoc]; congr 1
          rw [h72]; exact bytesLoaded_canonical_at hloadP0 (k := 80) (by rw [hszP]; decide)
        obtain ⟨q8, hq8_raw⟩ : ∃ q8, q8 = X86.step i44 p9 := ⟨_, rfl⟩
        have hst := step_jcc_q p9 .ae 2#64 2 hp9_live (by simp [hae_t, hcan_j])
        have hq8_eq' : X86.step i44 p9 = q8 := hq8_raw.symm
        dsimp only [i44] at hq8_eq'; rw [hq8_eq'] at hst
        rcases hst with ⟨hq8_live, hq8_mem, hq8_rip', hq8_df, hq8_regs⟩
        refine ⟨q8, [(p9.rip, i44)], .step hp9_live hf44 (hq8_raw ▸ .nil q8), hq8_live,
          by rw [hq8_rip']; simp only [hae_t, ite_true, hp9_rip, BitVec.add_assoc]; congr 1,
          hq8_mem, hq8_df, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hle], ?_, ?_⟩
        · rw [hq8_regs, hp9_rax]; exact bv_ofNat_sub_of_le hle hbal_lt
        · rw [hq8_regs, hp9_rsp]
        · intro g _; rw [hq8_regs]
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; simp [isCall, isReturn, i44]
        · simp [observe, accessList, accessOf, dataAccesses, operandAccess, i44]
        · intro x hx; simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact hp9_rsp
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx
          exact ⟨76, rfl⟩
        · simp only [List.map_cons, List.map_nil, hp9_rip, saturationPCs, hle, ↓reduceIte, bytePCs] <;> rfl
      · have hcf_t : p9.flags.cf = true := by rw [hp9_cf]; exact decide_eq_true (by omega)
        have hae_f : Cc.eval .ae p9.flags = false := by simp [cc_ae_of_cf, hcf_t]
        have hcan_f : canonical (p9.rip + 2#64) = true := by
          have h70 : p9.rip + 2#64 = e.base + 78#64 := by rw [hp9_rip, BitVec.add_assoc]; congr 1
          rw [h70]; exact bytesLoaded_canonical_at hloadP0 (k := 78) (by rw [hszP]; decide)
        obtain ⟨q7, hq7_raw⟩ : ∃ q7, q7 = X86.step i44 p9 := ⟨_, rfl⟩
        have hst7 := step_jcc_q p9 .ae 2#64 2 hp9_live (by simp [hae_f, hcan_f])
        have hq7_eq' : X86.step i44 p9 = q7 := hq7_raw.symm
        dsimp only [i44] at hq7_eq'; rw [hq7_eq'] at hst7
        rcases hst7 with ⟨hq7_live, hq7_mem, hq7_rip', hq7_df, hq7_regs⟩
        have hq7_rip : q7.rip = e.base + 78#64 := by
          rw [hq7_rip']; simp only [hae_f, Bool.false_eq_true, ↓reduceIte, hp9_rip, BitVec.add_assoc]; congr 1
        have hq7_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q7.mem := hq7_mem ▸ hp9_loadP
        have hf46 : e.fetch q7 = some i46 :=
          hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q7 78 i46 hq7_loadP hq7_rip rfl (by dsimp [i46]; rw [hszP]; decide))
        obtain ⟨q8, hq8_raw⟩ : ∃ q8, q8 = X86.step i46 q7 := ⟨_, rfl⟩
        have hst8 := step_xor_d_self .rax 2 q7 hq7_live
        have hq8_eq' : X86.step i46 q7 = q8 := hq8_raw.symm
        dsimp only [i46] at hq8_eq'; rw [hq8_eq'] at hst8
        rcases hst8 with ⟨hq8_live, hq8_mem, hq8_rip', hq8_df, hq8_rax, hq8_oth⟩
        have hq7_rsp : q7.regs.get .rsp = rsp0 - 40#64 := by rw [hq7_regs, hp9_rsp]
        refine ⟨q8, [(p9.rip, i44), (q7.rip, i46)],
          .step hp9_live hf44 (hq7_raw ▸ .step hq7_live hf46 (hq8_raw ▸ .nil q8)),
          hq8_live, by rw [hq8_rip', hq7_rip, BitVec.add_assoc]; congr 1,
          by rw [hq8_mem, hq7_mem], by rw [hq8_df, hq7_df],
          by rw [hq8_rax, show builderBalance m a - pending = 0 from by omega],
          by rw [hq8_oth .rsp (by decide), hq7_rsp],
          fun g hg => by rw [hq8_oth g (callee_saved_ne_rax hg), hq7_regs],
          fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp [isCall, isReturn, i44, i46],
          by simp [observe, accessList, accessOf, dataAccesses, operandAccess, i44, i46],
          fun x hx => by
            simp only [List.map_cons, List.map_nil, observe, ← hq7_raw, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hp9_rsp
            · exact hq7_rsp,
          by simp [hle], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨76, rfl⟩
          · exact ⟨78, rfl⟩
        · simp only [List.map_cons, List.map_nil, hp9_rip, hq7_rip, saturationPCs, hle, ↓reduceIte, bytePCs] <;> rfl
    rcases hbranch with ⟨q8, tBranch, hrunBr, hq8_live, hq8_rip, hq8_mem, hq8_df, hq8_rax, hq8_rsp,
      hq8_cs, hbr_ncnr, hbr_acc, hbr_rsp, hbr_len, hbr_caller, hbr_pcs⟩
    have hq8_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q8.mem := hq8_mem ▸ hp9_loadP
    -- +0x48 (72): mov $ethToGwei, %rcx -> +0x4f (79)
    have hf48 : e.fetch q8 = some i48 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q8 80 i48 hq8_loadP hq8_rip rfl (by dsimp [i48]; rw [hszP]; decide))
    obtain ⟨q9, hq9_raw⟩ : ∃ q9, q9 = X86.step i48 q8 := ⟨_, rfl⟩
    have hq9_st := step_mov_reg_imm_q .rcx (BitVec.ofNat 64 ethToGwei) 7 q8 hq8_live
    have hq9_eq' : X86.step i48 q8 = q9 := hq9_raw.symm
    dsimp only [i48] at hq9_eq'; rw [hq9_eq'] at hq9_st
    obtain ⟨hq9_live, hq9_mem_raw, hq9_rip_raw, hq9_df_raw, hq9_rcx, hq9_reg⟩ := hq9_st
    have hq9_rip : q9.rip = e.base + 87#64 := by rw [hq9_rip_raw, hq8_rip, BitVec.add_assoc]; congr 1
    have hq9_rsp : q9.regs.get .rsp = rsp0 - 40#64 := by rw [hq9_reg .rsp (by decide), hq8_rsp]
    have hq9_rax : q9.regs.get .rax = BitVec.ofNat 64 (builderBalance m a - pending) := by
      rw [hq9_reg .rax (by decide), hq8_rax]
    have hq9_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q9.mem := hq9_mem_raw ▸ hq8_loadP
    -- +0x4f (79): xor %edx, %edx -> +0x51 (81)
    have hf4f : e.fetch q9 = some i4f :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q9 87 i4f hq9_loadP hq9_rip rfl (by dsimp [i4f]; rw [hszP]; decide))
    obtain ⟨q10, hq10_raw⟩ : ∃ q10, q10 = X86.step i4f q9 := ⟨_, rfl⟩
    have hq10_st := step_xor_d_self .rdx 2 q9 hq9_live
    have hq10_eq' : X86.step i4f q9 = q10 := hq10_raw.symm
    dsimp only [i4f] at hq10_eq'; rw [hq10_eq'] at hq10_st
    obtain ⟨hq10_live, hq10_mem_raw, hq10_rip_raw, hq10_df_raw, hq10_rdx, hq10_reg⟩ := hq10_st
    have hq10_rip : q10.rip = e.base + 89#64 := by rw [hq10_rip_raw, hq9_rip, BitVec.add_assoc]; congr 1
    have hq10_rsp : q10.regs.get .rsp = rsp0 - 40#64 := by rw [hq10_reg .rsp (by decide), hq9_rsp]
    have hq10_rax : q10.regs.get .rax = BitVec.ofNat 64 (builderBalance m a - pending) := by
      rw [hq10_reg .rax (by decide), hq9_rax]
    have hq10_rcx : q10.regs.get .rcx = BitVec.ofNat 64 ethToGwei := by
      rw [hq10_reg .rcx (by decide), hq9_rcx]
    have hq10_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q10.mem := hq10_mem_raw ▸ hq9_loadP
    -- +0x51 (81): div %rcx -> +0x54 (84)
    have hf51 : e.fetch q10 = some i51 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q10 89 i51 hq10_loadP hq10_rip rfl (by dsimp [i51]; rw [hszP]; decide))
    obtain ⟨q11, hq11_raw⟩ : ∃ q11, q11 = X86.step i51 q10 := ⟨_, rfl⟩
    have hq11_st := step_div_rcx q10 hq10_live hq10_rdx (by rw [hq10_rcx]; unfold ethToGwei; decide)
    have hq11_eq' : X86.step i51 q10 = q11 := hq11_raw.symm
    rw [hq11_eq'] at hq11_st
    obtain ⟨hq11_live, hq11_mem_raw, hq11_rip_raw, hq11_df_raw, hq11_rax_raw, hq11_reg⟩ := hq11_st
    have hq11_rip : q11.rip = e.base + 92#64 := by rw [hq11_rip_raw, hq10_rip, BitVec.add_assoc]; congr 1
    have hq11_rsp : q11.regs.get .rsp = rsp0 - 40#64 := by rw [hq11_reg .rsp (by decide) (by decide), hq10_rsp]
    have hq11_rax : q11.regs.get .rax = BitVec.ofNat 64 ((builderBalance m a - pending) / ethToGwei) := by
      rw [hq11_rax_raw, hq10_rax, hq10_rcx, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold ethToGwei; decide)]
    have hq11_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q11.mem := hq11_mem_raw ▸ hq10_loadP
    -- +0x54 (84): mov %rax, %rdx -> +0x57 (87)
    have hf54 : e.fetch q11 = some i54 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q11 92 i54 hq11_loadP hq11_rip rfl
        (by dsimp [i54]; rw [hszP]; decide))
    have hq11_mem_eq_fc : q11.mem = fc.mem := by
      rw [hq11_mem_raw, hq10_mem_raw, hq9_mem_raw, hq8_mem, hp9_mem_raw, hp8_mem_raw,
        hp7_mem_raw, hp6_mem_raw, hp5_mem_raw, hp4_mem_raw, hp3_mem_raw, hp2_mem_raw, hp1_mem_raw]
    have hfc_save : fc.mem.readSize .q (addr saveOut) = addr a.out := by
      have addSave (j) (hj : j < 8) : (addr saveOut + BitVec.ofNat 64 j).toNat = saveOut + j := by
        rw [addr_add_nat _ j (by unfold Fits at hsave_fit; omega), addr, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hsave_fit; omega)]
      have h48 : (rsp0 - 48#64).toNat = rsp0.toNat - 48 := val_sub_toNat_lt hrsp0_ge (by omega)
      refine (readSize_eq_of_agree (m₂ := s2.mem) fun j hj => ?_).trans ?_
      · have hadd := addSave j hj
        rw [hfc_unch _ (by unfold Within; rw [hadd, hout_val]; unfold saveOut; omega)
          (by dsimp only [stack, stackLow, eC, calleeEnv]; rw [hs6_rsp, hretSlot_addr, bv_sub48_add8_sub8]
              rw [BitVec.toNat_sub, h48, hadd]; unfold saveOut; omega),
          hs6_mem_raw, hs6_ret_arg,
          writeN_q_unchanged s5.mem (addr retSlot) (s5.rip + 5#64)
            (by rw [word_addr hretSlot_fit]; exact hretSlot_fit) _
            (by unfold Within; rw [word_addr hretSlot_fit, hadd, hretSlot_val]; unfold saveOut; omega),
          hs5_mem, hs4_mem, hs3]
        exact writeN_q_unchanged s2.mem (addr idxPtr) (BitVec.ofNat 64 a.builderIndex)
          (by rw [word_addr hidx_fit]; exact hidx_fit) _
          (by unfold Within; rw [word_addr hidx_fit, hadd, hidx_val]; unfold saveOut; omega)
      · rw [hs2_savemem]
        exact readSize_q_writeN_self s2a.mem (addr saveOut) (addr a.out)
          (by rw [word_addr hsave_fit]; exact hsave_fit)
    obtain ⟨q12, hq12_raw⟩ : ∃ q12, q12 = X86.step i54 q11 := ⟨_, rfl⟩
    have hq12_st := step_mov_reg_mem_q .rdx {base := some .rsp, disp := 24#64} 5 q11 hq11_live
    have hq12_eq' : X86.step i54 q11 = q12 := hq12_raw.symm
    dsimp only [i54] at hq12_eq'; rw [hq12_eq'] at hq12_st
    obtain ⟨hq12_live, hq12_mem_raw, hq12_rip_raw, hq12_df_raw, hq12_rdx_raw, hq12_reg⟩ := hq12_st
    have hq12_ea : Ea.addr {base := some .rsp, disp := 24#64} q11 (q11.rip + 5#64) = addr saveOut := by
      simp [Ea.addr, Ea.offset, hq11_rsp, hsave_addr]
    have hq12_rip : q12.rip = e.base + 97#64 := by rw [hq12_rip_raw, hq11_rip, BitVec.add_assoc]; congr 1
    have hq12_rsp : q12.regs.get .rsp = rsp0 - 40#64 := by rw [hq12_reg .rsp (by decide), hq11_rsp]
    have hq12_rdx : q12.regs.get .rdx = addr a.out := by
      rw [hq12_rdx_raw, hq12_ea, hq11_mem_eq_fc, hfc_save]
    have hq12_rax : q12.regs.get .rax = BitVec.ofNat 64 ((builderBalance m a - pending) / ethToGwei) := by
      rw [hq12_reg .rax (by decide), hq11_rax]
    have hq12_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q12.mem := hq12_mem_raw ▸ hq11_loadP
    have hfWrite : e.fetch q12 = some iWriteLimit :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q12 97 iWriteLimit hq12_loadP hq12_rip rfl
        (by dsimp [iWriteLimit]; rw [hszP]; decide))
    obtain ⟨q12w, hq12w_raw⟩ : ∃ q12w, q12w = X86.step iWriteLimit q12 := ⟨_, rfl⟩
    let limit := (builderBalance m a - pending) / ethToGwei
    have hq12w_state : q12w = {q12 with
      mem := q12.mem.writeN (addr a.out) (addr limit) 8, rip := e.base + 100#64} := by
      rw [hq12w_raw]; dsimp only [iWriteLimit]
      rw [step_mov_mem_reg_q _ .rax 3 q12 hq12_live rfl]
      simp [Ea.addr, Ea.offset, Cpu.writeMem, Cpu.setRip, hq12_rdx, hq12_rax, hq12_rip,
        limit, addr, BitVec.add_assoc, Mem.writeSize, Size.bytes]
    have hq12w_ea : Ea.addr {base := some .rdx} q12 (q12.rip + 3#64) = addr a.out := by
      simp [Ea.addr, Ea.offset, hq12_rdx]
    have hq12w_live : q12w.ms = none := by rw [hq12w_state]; exact hq12_live
    have hq12w_rip : q12w.rip = e.base + 100#64 := by rw [hq12w_state]
    have hq12w_rsp : q12w.regs.get .rsp = rsp0 - 40#64 := by rw [hq12w_state, hq12_rsp]
    have hq12w_preserves p (hp : ¬ABISpec.writable m a p) : q12w.mem.read p = q12.mem.read p := by
      rw [hq12w_state]
      exact writeN_q_unchanged _ _ _ (by rw [word_addr habi.outFits]; exact habi.outFits)
        p (by rw [word_addr habi.outFits]; exact hp)
    have hq12w_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q12w.mem := by
      refine bytesLoaded_of_agree hq12_loadP fun k => hq12w_preserves _ ?_
      have hk : k.val < 107 := by rw [← hszP]; exact k.isLt
      exact fun hw => (hadm.dataApart _ hw) (by
        unfold code; rw [htsP, presetBytes_size, BitVec.add_comm, BitVec.add_sub_cancel,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hk)
    -- +0x57 (87): xor %eax, %eax -> +0x59 (89)
    have hf57 : e.fetch q12w = some i57 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q12w 100 i57 hq12w_loadP hq12w_rip rfl (by dsimp [i57]; rw [hszP]; decide))
    obtain ⟨q13, hq13_raw⟩ : ∃ q13, q13 = X86.step i57 q12w := ⟨_, rfl⟩
    have hq13_st := step_xor_d_self .rax 2 q12w hq12w_live
    have hq13_eq' : X86.step i57 q12w = q13 := hq13_raw.symm
    dsimp only [i57] at hq13_eq'; rw [hq13_eq'] at hq13_st
    obtain ⟨hq13_live, hq13_mem_raw, hq13_rip_raw, hq13_df_raw, hq13_rax, hq13_reg⟩ := hq13_st
    have hq13_rip : q13.rip = e.base + 102#64 := by rw [hq13_rip_raw, hq12w_rip, BitVec.add_assoc]; congr 1
    have hq13_rsp : q13.regs.get .rsp = rsp0 - 40#64 := by rw [hq13_reg .rsp (by decide), hq12w_rsp]
    have hq13_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q13.mem := hq13_mem_raw ▸ hq12w_loadP
    -- +0x59 (89): add $40, %rsp -> +0x5d (93)
    have hf59 : e.fetch q13 = some i59 :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q13 102 i59 hq13_loadP hq13_rip rfl (by dsimp [i59]; rw [hszP]; decide))
    obtain ⟨q14, hq14_raw⟩ : ∃ q14, q14 = X86.step i59 q13 := ⟨_, rfl⟩
    have hq14_st := step_add_rsp q13 hq13_live
    have hq14_eq' : X86.step i59 q13 = q14 := hq14_raw.symm
    rw [hq14_eq'] at hq14_st
    obtain ⟨hq14_live, hq14_mem_raw, hq14_rip_raw, hq14_df_raw, hq14_rsp_raw, hq14_reg⟩ := hq14_st
    have hq14_rip : q14.rip = e.base + 106#64 := by rw [hq14_rip_raw, hq13_rip, BitVec.add_assoc]; congr 1
    have hq14_rsp : q14.regs.get .rsp = rsp0 := by rw [hq14_rsp_raw, hq13_rsp, bv_sub_40_add_40]
    have hq14_loadP : bytesLoaded (linkedBytes a.preset disp) e.base q14.mem := hq14_mem_raw ▸ hq13_loadP
    have hq14_mem_eq : q14.mem = q12w.mem := by rw [hq14_mem_raw, hq13_mem_raw]
    have hq12_mem_eq_fc : q12.mem = fc.mem := hq12_mem_raw.trans hq11_mem_eq_fc
    have hq14_ret_val : q14.mem.readSize .q (q14.regs.get .rsp) = e.cpu.mem.readSize .q rsp0 := by
      rw [hq14_rsp, hq14_mem_eq]
      apply readSize_eq_of_agree; intro j hj
      have hstk : stack e (rsp0 + BitVec.ofNat 64 j) := by
        apply hstack_addr_lt rsp0 hrsp0_ge hrsp0_le false rsp0 (by omega) (by omega)
          e (by rw [hbound]; rfl) rfl
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      rw [hq12w_preserves _ ((hadm.stackApart _ hstk).2.2), hq12_mem_eq_fc]
      exact hfc_ret_agree j hj
    have hcanon14 : canonical (q14.mem.readSize .q (q14.regs.get .rsp)) = true := by
      rw [hq14_ret_val]; exact hadm.returnCanonical
    -- +0x5d (93): ret
    have hf5d : e.fetch q14 = some i5d :=
      hAgreeCaller _ _ (fetchAt_of_loaded _ _ e.base q14 106 i5d hq14_loadP hq14_rip rfl (by dsimp [i5d]; rw [hszP]; decide))
    obtain ⟨q15, hq15_raw⟩ : ∃ q15, q15 = X86.step i5d q14 := ⟨_, rfl⟩
    have hq15_st := step_ret_q q14 hq14_live hcanon14
    have hq15_eq' : X86.step i5d q14 = q15 := hq15_raw.symm
    rw [hq15_eq'] at hq15_st
    obtain ⟨hq15_live, hq15_mem_raw, hq15_rip_raw, hq15_df_raw, hq15_rsp_raw, hq15_reg⟩ := hq15_st
    have hq15_rip : q15.rip = e.cpu.mem.readSize .q rsp0 := hq15_rip_raw.trans hq14_ret_val
    have hq15_rsp : q15.regs.get .rsp = rsp0 + 8#64 := by rw [hq15_rsp_raw, hq14_rsp]
    have hq15_df : q15.flags.df = false := by
      rw [hq15_df_raw, hq14_df_raw, hq13_df_raw, hq12w_state, hq12_df_raw, hq11_df_raw, hq10_df_raw, hq9_df_raw,
        hq8_df, hp9_df_raw, hp8_df_raw, hp7_df_raw, hp6_df_raw, hp5_df_raw, hp4_df_raw, hp3_df_raw,
        hp2_df_raw, hp1_df]
    have hq15_rax : q15.regs.get .rax = 0#64 := by
      rw [hq15_reg .rax (by decide), hq14_reg .rax (by decide), hq13_rax]
    have hq15_cs : ∀ g ∈ sysvCalleeSaved, q15.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : g ≠ .rsp ∧ g ≠ .rax ∧ g ≠ .rdx ∧ g ≠ .rcx ∧ g ≠ .rdi ∧ g ≠ .rsi := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      rw [hq15_reg g hne.1, hq14_reg g hne.1, hq13_reg g hne.2.1, hq12w_state, hq12_reg g hne.2.2.1,
        hq11_reg g hne.2.1 hne.2.2.1, hq10_reg g hne.2.2.1, hq9_reg g hne.2.2.2.1, hq8_cs g hg,
        hp9_reg g hne.2.1, hp8_reg g hne.2.1, hp7_reg g hne.2.2.1, hp6_reg g hne.2.2.2.1,
        hp5_reg g hne.2.2.2.1, hp4_reg g hne.2.2.1, hp3_reg g hne.2.2.2.2.1, hp2_regs, hp1_reg g,
        hfc_cs g hg, hs6_oth g hne.1, hs5_oth g hne.2.2.1, hs4_oth g hne.2.2.2.2.2, hs3, hs2_other g (by exact callee_saved_ne_rsi hg), hs1_oth g hne.1]
    have hret : Returned e q15 := ⟨hq15_rip, hq15_rsp, hq15_cs, hq15_df⟩
    have hq15_mem : q15.mem = q12.mem.writeN (addr a.out) (addr limit) 8 := by
      rw [hq15_mem_raw, hq14_mem_eq, hq12w_state]
    have hq15_frame p (hnst : ¬stack e p) (hnw : ¬ABISpec.writable m a p) :
        q15.mem.read p = m p := by
      rw [hq15_mem_raw, hq14_mem_eq, hq12w_preserves _ hnw, hq12_mem_eq_fc]
      exact hfc_mem_nonstack p hnst
    have hlimit : u64At q15.mem.read a.out = limit := by
      have heq := readSize_q_eq_ofNat_u64At q15.mem q15.mem.read a.out (fun _ => rfl) habi.outFits
      have hread : q15.mem.readSize .q (addr a.out) = addr limit := by
        rw [hq15_mem, readSize_q_writeN_self _ _ _
          (by rw [word_addr habi.outFits]; exact habi.outFits)]
      rw [hread] at heq
      have hlt : limit < 2 ^ 64 := by
        have hbal : builderBalance m a < 2 ^ 64 := GetBuilderBidLimit.u64At_lt m _
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      simpa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (GetBuilderBidLimit.u64At_lt q15.mem.read a.out)]
        using congrArg BitVec.toNat heq.symm
    let tMid : List (Val × Instr) :=
      [(fc.rip, i1a), (p1.rip, i1d), (p2.rip, i1f), (p3.rip, i24 a.preset), (p4.rip, i2b a.preset),
       (p5.rip, i32), (p6.rip, i35), (p7.rip, i3a), (p8.rip, i3f)]
    let tTail : List (Val × Instr) :=
      [(q8.rip, i48), (q9.rip, i4f), (q10.rip, i51), (q11.rip, i54), (q12.rip, iWriteLimit), (q12w.rip, i57), (q13.rip, i59), (q14.rip, i5d)]
    let tPost : List (Val × Instr) := tMid ++ tBranch ++ tTail
    let trace : List (Val × Instr) := tPre ++ pCall :: (trC ++ tPost)
    have hrunMid : Run e.fetch fc tMid p9 :=
      .step hfc_live hf1a (hp1_raw ▸ .step hp1_live hf1d (hp2_raw ▸ .step hp2_live hf1f
        (hp3_raw ▸ .step hp3_live hf24 (hp4_raw ▸ .step hp4_live hf2b
          (hp5_raw ▸ .step hp5_live hf32 (hp6_raw ▸ .step hp6_live hf35
            (hp7_raw ▸ .step hp7_live hf3a (hp8_raw ▸ .step hp8_live hf3f (hp9_raw ▸ .nil p9)))))))))
    have hrunTail : Run e.fetch q8 tTail q15 :=
      .step hq8_live hf48 (hq9_raw ▸ .step hq9_live hf4f (hq10_raw ▸ .step hq10_live hf51
        (hq11_raw ▸ .step hq11_live hf54 (hq12_raw ▸ .step hq12_live hfWrite (hq12w_raw ▸ .step hq12w_live hf57
          (hq13_raw ▸ .step hq13_live hf59 (hq14_raw ▸ .step hq14_live hf5d (hq15_raw ▸ .nil q15))))))))
    have hrunPost : Run e.fetch fc tPost q15 := Run.append (Run.append hrunMid hrunBr) hrunTail
    have hrun : Run e.fetch e.cpu trace q15 :=
      Run.append hrunPre (.step hs5_live hf15 (hs6_raw ▸ Run.append hrunC_e hrunPost))
    have hclPost : closes 0 tPost = true := by
      dsimp only [tPost]
      have hmid_ncr : ∀ x ∈ tMid, isCall x.2 = false ∧ isReturn x.2 = false := by
        intro x hx
        simp only [tMid, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isCall, isReturn, i1a, i1d, i1f, i24, i2b, i32, i35, i3a, i3f]
      have htail_cl : closes 0 tTail = true := by
        simp [tTail, closes, isReturn, isCall, i48, i4f, i51, i54, iWriteLimit, i57, i59, i5d]
      have hcl_ncnr_app : ∀ (xs ys : List (Val × Instr)),
          (∀ y ∈ xs, isCall y.2 = false ∧ isReturn y.2 = false) →
          closes 0 ys = true → closes 0 (xs ++ ys) = true := by
        intro xs ys hxs hys
        induction xs with
        | nil => exact hys
        | cons x xs ih =>
          have hx := hxs x (by simp)
          simp [closes, hx.1, hx.2, ih (fun y hy => hxs y (by simp [hy]))]
      exact hcl_ncnr_app tMid (tBranch ++ tTail) hmid_ncr (hcl_ncnr_app tBranch tTail hbr_ncnr htail_cl)
    have hcl : closes 0 trace = true := by
      apply closes_call_compose _ (by simp [isCall, pCall, i15]) (by simp [isReturn, pCall, i15]) hclC hclPost
      intro x hx
      simp only [tPre, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isCall, isReturn, i00, i04, iSaveOut, iReadIndex, i09, i0d, i10]
    have hfold_mid : (tMid.map Prod.snd).foldl (fun st i => X86.step i st) fc = p9 := hrun_foldl hrunMid
    have hfold_br : (tBranch.map Prod.snd).foldl (fun st i => X86.step i st) p9 = q8 := hrun_foldl hrunBr
    have hmap_full : trace.map Prod.snd =
        ((([i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp] ++ cFullInstrs s6.mem.read cArgs) ++
          tMid.map Prod.snd) ++ tBranch.map Prod.snd) ++ tTail.map Prod.snd := by
      simp only [trace, tPre, pCall, tPost, List.map_append, List.map_cons, hC_map,
        List.cons_append, List.nil_append, List.append_assoc]
    have hobs_full : observe e.cpu (trace.map Prod.snd) =
        observe e.cpu [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp] ++
        observe s6 (cFullInstrs s6.mem.read cArgs) ++
        observe fc (tMid.map Prod.snd) ++
        observe p9 (tBranch.map Prod.snd) ++
        observe q8 (tTail.map Prod.snd) := by
      rw [hmap_full]; repeat' rw [observe_append]
      simp only [List.foldl_append, hfold_pre, hfold_C, hfold_mid, hfold_br]
    have hobs_mid : observe fc (tMid.map Prod.snd) =
        [(fc, i1a), (p1, i1d), (p2, i1f), (p3, i24 a.preset), (p4, i2b a.preset),
         (p5, i32), (p6, i35), (p7, i3a), (p8, i3f)] := by
      simp only [tMid, List.map_cons, List.map_nil, observe, ← hp1_raw, ← hp2_raw, ← hp3_raw, ← hp4_raw,
        ← hp5_raw, ← hp6_raw, ← hp7_raw, ← hp8_raw]
    have hobs_tail : observe q8 (tTail.map Prod.snd) =
        [(q8, i48), (q9, i4f), (q10, i51), (q11, i54), (q12, iWriteLimit), (q12w, i57), (q13, i59), (q14, i5d)] := by
      simp only [tTail, List.map_cons, List.map_nil, observe, ← hq9_raw, ← hq10_raw, ← hq11_raw,
        ← hq12_raw, ← hq12w_raw, ← hq13_raw, ← hq14_raw]
    have hacc_mid : accessList (observe fc (tMid.map Prod.snd)) =
        [⟨false, addr (rsp0.toNat - 24), 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
         ⟨false, addr idxPtr, 8⟩,
         ⟨false, addr (builderAddr m a a.builderIndex + builderBalanceOffset), 8⟩,
         ⟨false, addr outPtr, 8⟩] := by
      rw [hobs_mid]
      have ha2 : Ea.addr { base := some .rsp, disp := 16#64 } p2 (p2.rip + 5#64) = addr (rsp0.toNat - 24) := by
        simp only [Ea.addr, Ea.offset, Bool.false_eq_true, ↓reduceIte, show (0 : Val) = 0#64 from rfl, BitVec.add_zero,
          hp2_rsp, bv_sub40_add16, ← hstSlot_addr, hstSlot_val]
      have ha3 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } p3 (p3.rip + 7#64) =
          addr (a.state + buildersCountOffset a.preset) := by
        simp [Ea.addr, Ea.offset, hp3_rdi, addr, ← BitVec.ofNat_add]
      have ha4 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } p4 (p4.rip + 7#64) =
          addr (a.state + buildersOffset a.preset) := by
        simp [Ea.addr, Ea.offset, hp4_rdi, addr, ← BitVec.ofNat_add]
      have ha6 : Ea.addr { base := some .rsp } p6 (p6.rip + 5#64) = addr idxPtr := by
        simp [Ea.addr, Ea.offset, hp6_rsp, hidx_addr]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
        accessOf, dataAccesses, operandAccess, Option.getD, Size.bytes,
        i1a, i1d, i1f, i24, i2b, i32, i35, i3a, i3f, ha2, ha3, ha4, ha6, hp8_ea, hp9_ea]
    have hacc_tail : accessList (observe q8 (tTail.map Prod.snd)) =
        [⟨false, addr saveOut, 8⟩, ⟨true, addr a.out, 8⟩, ⟨false, rsp0, 8⟩] := by
      rw [hobs_tail]
      simp [accessList, accessOf, dataAccesses, operandAccess, i48, i4f, i51, i54, iWriteLimit,
        i57, i59, i5d, hq14_rsp]
      exact ⟨hq12_ea, hq12w_ea⟩
    have hacc_full : accessList (observe e.cpu (trace.map Prod.snd)) =
        accessList (observe e.cpu [i00, i04, iSaveOut, iReadIndex, i09, i0d, i10, i15 disp]) ++
        cFullAccesses_caller m a outPtr (rsp0 - 48#64) ++
        [⟨false, addr (rsp0.toNat - 24), 8⟩,
         ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
         ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
         ⟨false, addr idxPtr, 8⟩,
         ⟨false, addr (builderAddr m a a.builderIndex + builderBalanceOffset), 8⟩,
         ⟨false, addr outPtr, 8⟩, ⟨false, addr saveOut, 8⟩, ⟨true, addr a.out, 8⟩,
         ⟨false, rsp0, 8⟩] := by
      rw [hobs_full]
      simp only [accessList, List.flatMap_append]
      rw [show (observe s6 (cFullInstrs s6.mem.read cArgs)).flatMap (fun x => accessOf x.2 x.1) =
          cFullAccesses_caller m a outPtr (rsp0 - 48#64) from hC_acc_caller,
        show (observe fc (tMid.map Prod.snd)).flatMap (fun x => accessOf x.2 x.1) =
          accessList (observe fc (tMid.map Prod.snd)) from rfl,
        show (observe p9 (tBranch.map Prod.snd)).flatMap (fun x => accessOf x.2 x.1) =
          accessList (observe p9 (tBranch.map Prod.snd)) from rfl,
        show (observe q8 (tTail.map Prod.snd)).flatMap (fun x => accessOf x.2 x.1) =
          accessList (observe q8 (tTail.map Prod.snd)) from rfl,
        hacc_mid, hbr_acc, hacc_tail]
      simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
    have hreads : (project e q15 trace).reads =
        (((fullAccesses m a rsp0).filter (fun x => x.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      dsimp only [project, dataBytes]
      rw [hacc_full, hacc_pre]
      simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append]
      rfl
    have hwrites : (project e q15 trace).writes =
        (((fullAccesses m a rsp0).filter (fun x => x.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      dsimp only [project, dataBytes]
      rw [hacc_full, hacc_pre]
      simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append]
      rfl
    have hcalls_eq : (project e q15 trace).calls = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
      dsimp only [project, calls]
      rw [hobs_full, List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append,
        hobs_pre, hobs_mid, hobs_tail]
      have hcal_pre : ([(e.cpu, i00), (s1, i04), (s2a, iSaveOut), (s2b, iReadIndex), (s2, i09), (s3, i0d), (s4, i10), (s5, i15 disp)].filterMap
          (fun x => callName e x.1 x.2)) = ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
        have hc5 : callName e s5 (i15 disp) = some "lantern_get_pending_balance_to_withdraw_for_builder" := by
          dsimp only [callName, i15, isCall]
          have htgt : s5.rip + BitVec.ofNat 64 5 + disp = calleeBase := by
            rw [hs5_rip]; dsimp only [disp]; exact bv_add_disp e.base calleeBase
          simp [htgt, hCName]
        simp only [List.filterMap_cons, List.filterMap_nil, hc5,
          callName_none_of_not_call e e.cpu i00 (by simp [isCall, i00]),
          callName_none_of_not_call e s1 i04 (by simp [isCall, i04]),
          callName_none_of_not_call e s2a iSaveOut (by simp [isCall, iSaveOut]),
          callName_none_of_not_call e s2b iReadIndex (by simp [isCall, iReadIndex]),
          callName_none_of_not_call e s2 i09 (by simp [isCall, i09]),
          callName_none_of_not_call e s3 i0d (by simp [isCall, i0d]),
          callName_none_of_not_call e s4 i10 (by simp [isCall, i10])]
      have hcal_C : ((observe s6 (cFullInstrs s6.mem.read cArgs)).filterMap (fun x => callName e x.1 x.2)) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx; exact callName_none_of_not_call e x.1 x.2 (hC_nc x hx)
      have hcal_mid : ([(fc, i1a), (p1, i1d), (p2, i1f), (p3, i24 a.preset), (p4, i2b a.preset),
          (p5, i32), (p6, i35), (p7, i3a), (p8, i3f)].filterMap (fun x => callName e x.1 x.2)) = [] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          callName_none_of_not_call e fc i1a (by simp [isCall, i1a]),
          callName_none_of_not_call e p1 i1d (by simp [isCall, i1d]),
          callName_none_of_not_call e p2 i1f (by simp [isCall, i1f]),
          callName_none_of_not_call e p3 (i24 a.preset) (by simp [isCall, i24]),
          callName_none_of_not_call e p4 (i2b a.preset) (by simp [isCall, i2b]),
          callName_none_of_not_call e p5 i32 (by simp [isCall, i32]),
          callName_none_of_not_call e p6 i35 (by simp [isCall, i35]),
          callName_none_of_not_call e p7 i3a (by simp [isCall, i3a]),
          callName_none_of_not_call e p8 i3f (by simp [isCall, i3f])]
      have hcal_br : ((observe p9 (tBranch.map Prod.snd)).filterMap (fun x => callName e x.1 x.2)) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        have hmem : x.2 ∈ tBranch.map Prod.snd := observe_mem_snd hx
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨y, hy, heq⟩
        rw [← heq]
        exact callName_none_of_not_call e x.1 y.2 (hbr_ncnr y hy).1
      have hcal_tail : ([(q8, i48), (q9, i4f), (q10, i51), (q11, i54), (q12, iWriteLimit), (q12w, i57), (q13, i59), (q14, i5d)].filterMap
          (fun x => callName e x.1 x.2)) = [] := by
        simp only [List.filterMap_cons, List.filterMap_nil,
          callName_none_of_not_call e q8 i48 (by simp [isCall, i48]),
          callName_none_of_not_call e q9 i4f (by simp [isCall, i4f]),
          callName_none_of_not_call e q10 i51 (by simp [isCall, i51]),
          callName_none_of_not_call e q11 i54 (by simp [isCall, i54]),
          callName_none_of_not_call e q12 iWriteLimit (by simp [isCall, iWriteLimit]),
          callName_none_of_not_call e q12w i57 (by simp [isCall, i57]),
          callName_none_of_not_call e q13 i59 (by simp [isCall, i59]),
          callName_none_of_not_call e q14 i5d (by simp [isCall, i5d])]
      rw [hcal_pre, hcal_C, hcal_mid, hcal_br, hcal_tail]; rfl
    have heff_eq : (project e q15 trace).effects = [] := rfl
    have hsteps_eq : (project e q15 trace).steps = trace.length := rfl
    have hlen_tr : trace.length = 8 + trC.length + (9 + tBranch.length + 8) := by
      simp [trace, tPre, pCall, tPost, tMid, tTail, List.length_append]; omega
    have hsteps_le : (project e q15 trace).steps ≤ stepBound m a := by
      rw [hsteps_eq]
      have hlenC : trC.length ≤ Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0) := by
        have h1 : trC.length = (project eC fc trC).steps := rfl
        have h2 := hGC.steps
        change (project eC fc trC).steps ≤
          Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound s6.mem.read cArgs at h2
        have h3 : Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound s6.mem.read cArgs =
            Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toPendingArgs a 0 0) := by
          unfold Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound
          have hw : GetPendingBalanceToWithdrawForBuilder.partCount s6.mem.read cArgs =
              GetPendingBalanceToWithdrawForBuilder.partCount m (toPendingArgs a 0 0) := by
            unfold GetPendingBalanceToWithdrawForBuilder.partCount
            exact u64At_eq_of_sameBytes hs6_mem_fixed
              (by dsimp only [cArgs, toPendingArgs, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset, beaconStateMinBytes]; cases a.preset <;> decide)
          rw [hw]; simp [cArgs, toPendingArgs]
        omega
      rw [hlen_tr, hbr_len]; unfold stepBound; split <;> omega
    have hguar : ABISpec.Guarantees .x86_64 stepBound (stack e) m a (project e q15 trace) := by
      refine
        { result := ?_
          writes := fun p hp => by
            rw [hwrites] at hp
            simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append,
              List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, hns, _⟩
              exact absurd (hpre_writes_stack da (List.mem_filter.mpr hda) p hmem) (by simpa using hns)
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, hns, _⟩
              exact absurd (hc_writes_stack da (List.mem_filter.mpr hda) p hmem) (by simpa using hns)
            · simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
                Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hd⟩, hmem⟩, _, _⟩ <;>
                try simp at hd
              rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
              exact Or.inl (within_of_add habi.outFits (List.mem_range.mp hj))
          reads := fun p hp => by
            rw [hreads] at hp
            simp only [fullAccesses, hpo, List.filter_append, List.flatMap_append, List.filter_append,
              List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, _, _⟩
              left; exact hpre_reads da (List.mem_filter.mpr hda) p hmem
            · simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, hda, hmem⟩, hns, _⟩
              left; exact habi.readable_of_footprint
                (hc_reads_readable da (List.mem_filter.mpr hda) p hmem (by simpa using hns))
            · simp only [List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
                Bool.and_eq_true] at hp
              rcases hp with ⟨⟨da, ⟨hda, hdn⟩, hmem⟩, hns, _⟩
              rcases hda with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try simp at hdn
              · exact absurd (hstack_addr_lt rsp0 hrsp0_ge' hrsp0_le' false _
                  (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                  (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                  e (by rw [hbound]; rfl) rfl p hmem) (by simpa using hns)
              · left; apply habi.readable_of_footprint; left
                simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
                rcases hmem with ⟨k, hk, rfl⟩
                unfold Fits at hfit_st
                have hle : buildersCountOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
                rw [addr_add_nat (a.state + buildersCountOffset a.preset) k (by omega)]
                unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              · left; apply habi.readable_of_footprint; left
                simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
                rcases hmem with ⟨k, hk, rfl⟩
                unfold Fits at hfit_st
                have hle : buildersOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by cases a.preset <;> decide
                rw [addr_add_nat (a.state + buildersOffset a.preset) k (by omega)]
                unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              · exact absurd (hstack_addr_lt rsp0 hrsp0_ge' hrsp0_le' false _
                  (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega), val_sub_toNat_lt (n := 40) (by omega) (by omega)]; omega)
                  (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hidx_fit; omega), val_sub_toNat_lt (n := 40) (by omega) (by omega)]; omega)
                  e (by rw [hbound]; rfl) rfl p hmem) (by simpa using hns)
              · left; apply habi.readable_of_footprint; right; right
                simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hmem
                rcases hmem with ⟨k, hk, rfl⟩
                unfold Fits at hfit_b
                unfold builderAddr builderMemBytes builderBalanceOffset at ⊢
                unfold builderMemBytes at hfit_b
                have hmul : 0x60 * (a.builderIndex + 1) ≤ 0x60 * buildersCount m a := Nat.mul_le_mul_left 0x60 hbidx_lt
                rw [addr_add_nat _ k (by omega)]
                unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              · exact absurd (hstack_addr_lt rsp0 hrsp0_ge' hrsp0_le' false _
                  (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega), val_sub_toNat_lt (n := 32) (by omega) (by omega)]; omega)
                  (by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega), val_sub_toNat_lt (n := 32) (by omega) (by omega)]; omega)
                  e (by rw [hbound]; rfl) rfl p hmem) (by simpa using hns)
              · rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
                exact absurd (hsave_stack _ (within_of_add hsave_fit (List.mem_range.mp hj))) (by simpa using hns)
              · exact absurd (hstack_addr_lt rsp0 hrsp0_ge hrsp0_le false _ (by omega) (by omega)
                  e (by rw [hbound]; rfl) rfl p hmem) (by simpa using hns)
          unchanged := fun p hnw _ hnst => hq15_frame p hnst hnw
          rollback := fun hne => absurd (by change (q15.regs.get .rax).toNat = 0; rw [hq15_rax]; rfl) hne
          noFailedEffects := fun _ => heff_eq
          calls := fun c hc => by
            rw [hcalls_eq] at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            subst hc; simp [ABISpec, GetBuilderBidLimit.ABI.spec, GetBuilderBidLimit.spec]
          effects := rfl
          stack := by
            dsimp only [project, stackUse]
            rw [hobs_full]
            have hbd56 : ABISpec.stackBound .x86_64 m a = 56 := rfl
            rw [hbd56]
            apply foldl_max_le _ _ 0 56 (by omega)
            intro x hx
            simp only [List.mem_append, hobs_pre, hobs_mid, hobs_tail, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hxC) |
                (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | hxBr) |
                (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
            · rw [bv_add8_sub_self]; decide
            · rw [hs1_rsp, bv_add8_sub40]; decide
            · rw [hs2a, hs1_rsp, bv_add8_sub40]; decide
            · rw [hs2b, hs2a, hs1_rsp, bv_add8_sub40]; decide
            · rw [hs2_rsp, bv_add8_sub40]; decide
            · rw [hs3, hs2_rsp, bv_add8_sub40]; decide
            · rw [hs4_oth .rsp (by decide), hs3, hs2_rsp, bv_add8_sub40]; decide
            · rw [hs5_oth .rsp (by decide), hs4_oth .rsp (by decide), hs3, hs2_rsp, bv_add8_sub40]; decide
            · rw [hC_rsp x hxC, hs6_rsp, hretSlot_addr, bv_add8_sub48]; decide
            · rw [hfc_rsp, bv_add8_sub40]; decide
            · rw [hp1_rsp, bv_add8_sub40]; decide
            · rw [hp2_rsp, bv_add8_sub40]; decide
            · rw [hp3_rsp, bv_add8_sub40]; decide
            · rw [hp4_rsp, bv_add8_sub40]; decide
            · rw [hp5_rsp, bv_add8_sub40]; decide
            · rw [hp6_rsp, bv_add8_sub40]; decide
            · rw [hp7_rsp, bv_add8_sub40]; decide
            · rw [hp8_rsp, bv_add8_sub40]; decide
            · rw [hbr_rsp x hxBr, bv_add8_sub40]; decide
            · rw [hq8_rsp, bv_add8_sub40]; decide
            · rw [hq9_rsp, bv_add8_sub40]; decide
            · rw [hq10_rsp, bv_add8_sub40]; decide
            · rw [hq11_rsp, bv_add8_sub40]; decide
            · rw [hq12_rsp, bv_add8_sub40]; decide
            · rw [hq12w_rsp, bv_add8_sub40]; decide
            · rw [hq13_rsp, bv_add8_sub40]; decide
            · rw [hq14_rsp, bv_add8_sub_self]; decide
          steps := hsteps_le }
      · change GetBuilderBidLimit.ABI.result m a (q15.regs.get .rax).toNat q15.mem.read
        unfold GetBuilderBidLimit.ABI.result expectedResult; rw [hpo, hq15_rax]
        exact ⟨⟨rfl, hlimit⟩, hsameInput q15 hq15_frame⟩
    have hsteps_exact : (project e q15 trace).steps = expectedSteps m a := by
      have htr_len : trC.length = (cFullInstrs_caller m a).length := by
        have h1 : trC.length = (trC.map Prod.snd).length := (List.length_map _).symm
        rw [h1, hC_map, cFullInstrs_congr hs6_mem_fixed hs6_mem_w hidx_val_eq]
      rw [hsteps_eq, hlen_tr, htr_len, hbr_len]
      unfold expectedSteps; rw [hpo]
      by_cases hle : pending ≤ builderBalance m a <;> simp [hle] <;> omega
    have hFPMid : nonintegerState p9 = nonintegerState fc := by
      apply callerRun_preserves_nonintegerState a.preset disp hrunMid
      intro x hx
      simp only [tMid, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨34, rfl⟩
      · exact ⟨37, rfl⟩
      · exact ⟨39, rfl⟩
      · exact ⟨44, rfl⟩
      · exact ⟨51, rfl⟩
      · exact ⟨58, rfl⟩
      · exact ⟨61, rfl⟩
      · exact ⟨66, rfl⟩
      · exact ⟨71, rfl⟩
    have hFPBr : nonintegerState q8 = nonintegerState p9 :=
      callerRun_preserves_nonintegerState a.preset disp hrunBr hbr_caller
    have hFPTail : nonintegerState q15 = nonintegerState q8 := by
      apply callerRun_preserves_nonintegerState a.preset disp hrunTail
      intro x hx
      simp only [tTail, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨80, rfl⟩
      · exact ⟨87, rfl⟩
      · exact ⟨89, rfl⟩
      · exact ⟨92, rfl⟩
      · exact ⟨97, rfl⟩
      · exact ⟨100, rfl⟩
      · exact ⟨102, rfl⟩
      · exact ⟨106, rfl⟩
    refine ⟨q15, trace, hrun, hcl, hguar, hret, ?_, hreads, hwrites, hcalls_eq, heff_eq, hsteps_exact,
      hFPTail.trans (hFPBr.trans (hFPMid.trans (hFPC.trans hFPPre))), ?_⟩
    · intro other hother
      have he : expectedResult m a = .ok limit := by unfold expectedResult; rw [hpo]
      exact (Except.ok.inj (he.symm.trans hother)) ▸ hlimit
    · refine ⟨calleeBase, trC.map Prod.fst, hCallInstruction, hLeafControl, ?_⟩
      have hMidPCs : tMid.map Prod.fst = successMidPCs e.base := by
        simp only [tMid, successMidPCs, bytePCs, List.map_cons, List.map_nil,
          hfc_rip, hp1_rip, hp2_rip, hp3_rip, hp4_rip, hp5_rip, hp6_rip, hp7_rip, hp8_rip] <;> rfl
      have hTailPCs : tTail.map Prod.fst = successTailPCs e.base := by
        simp only [tTail, successTailPCs, bytePCs, List.map_cons, List.map_nil,
          hq8_rip, hq9_rip, hq10_rip, hq11_rip, hq12_rip, hq12w_rip, hq13_rip, hq14_rip] <;> rfl
      have hPostPCs : tPost.map Prod.fst = suffixPCs e.base m a := by
        simp only [tPost, suffixPCs, hpo, List.map_append, hMidPCs, hbr_pcs, hTailPCs,
          List.append_assoc]
      calc
        trace.map Prod.fst = (tPre ++ [pCall]).map Prod.fst ++ (trC.map Prod.fst ++ tPost.map Prod.fst) := by
          simp [trace, List.append_assoc]
        _ = _ := by rw [hPrePCs, hPostPCs, List.append_assoc]


/-! ### Top-Level Contract Theorems -/

/-- The two wrapper spans and the actual pending leaf preserve every modeled noninteger register. -/
theorem exec_preserves_nonintegerState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : ABIEntry m a) (admitted : machine.admissible e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (execution : machine.exec e f run) :
    nonintegerState f = nonintegerState e.cpu := by
  obtain ⟨⟨fixed, core, bound⟩, linked⟩ := admitted
  obtain ⟨_, _, walked, closed, _, _, _, _, _, _, _, _, preserved, _⟩ :=
    eval_fn e m a entry fixed core bound linked
  obtain ⟨_, actual, returned, _⟩ := execution
  exact (closes_unique actual returned walked closed).2 ▸ preserved

theorem return_limit :
    ∀ e m a f run limit, ABISpec.entry m a → machine.admissible e m a →
      machine.exec e f run → expectedResult m a = .ok limit →
      u64At f.mem.read a.out = limit := by
  intro e m a f run limit hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩ hexec hok
  obtain ⟨f0, tr0, hrun0, hcl0, _, _, hlim0, _⟩ :=
    eval_fn e m a hent hfix hadm hbound hvm
  rcases hexec with ⟨tr', hrun', hcl', _⟩
  obtain ⟨_, hf⟩ := closes_unique hrun' hcl' hrun0 hcl0
  rw [hf]
  exact hlim0 limit hok

theorem equal : ABISpec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f0, tr0, hrun0, hcl0, hguar0, hret0, _, _, _, _, _, _, hfp, _⟩ :=
    eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f0, project e f0 tr0, tr0, hrun0, hcl0, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hrun', hcl', hproj'⟩
  obtain ⟨htr, hf⟩ := closes_unique hrun' hcl' hrun0 hcl0
  rw [hproj', htr, hf]
  exact ⟨hguar0, hret0, hfp⟩

theorem publicTrace : ABISpec.PublicTrace machine := by
  intro (e₁ : Env) (e₂ : Env) m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun1', hcl1', _, _, _, hrds1, hwrs1, hcls1, heff1, hstp1, _, _⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f₂', tr₂', hrun2', hcl2', _, _, _, hrds2, hwrs2, hcls2, heff2, hstp2, _, _⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr2 hc2
  have hpr := GetBuilderBidLimit.ABI.publicInputsAgree hent1 (fun p hp =>
    hnonsec p (hent1.public_readable hp) (fun h => h hp))
  have hwo_eq : withdrawalsPartOffset m₁ a = withdrawalsPartOffset m₂ a :=
    hpr.pending.offset
  have hwc_eq : withdrawalsCount m₁ a = withdrawalsCount m₂ a :=
    hpr.pending.count
  have hba_eq : builderAddr m₁ a a.builderIndex = builderAddr m₂ a a.builderIndex := by
    unfold builderAddr
    rw [hpr.buildersOffset]
  have hwi_eq : ∀ i < withdrawalsCount m₁ a,
      withdrawalBuilderIndex m₁ a i = withdrawalBuilderIndex m₂ a i :=
    fun i hi => (hpr.pending.withdrawals i hi).1
  have hwa_eq : ∀ i < withdrawalsCount m₁ a,
      withdrawalAmount m₁ a i = withdrawalAmount m₂ a i :=
    fun i hi => (hpr.pending.withdrawals i hi).2
  have hpi_eq : ∀ i < paymentsCount a.preset,
      paymentBuilderIndex m₁ a i = paymentBuilderIndex m₂ a i :=
    fun i hi => (hpr.pending.payments i hi).1
  have hpa_eq : ∀ i < paymentsCount a.preset,
      paymentAmount m₁ a i = paymentAmount m₂ a i :=
    fun i hi => (hpr.pending.payments i hi).2
  have hws_eq : ∀ rem idx, idx + rem ≤ withdrawalsCount m₁ a →
      pendingWithdrawalsSum m₁ a idx rem = pendingWithdrawalsSum m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      simp only [pendingWithdrawalsSum, hwi_eq idx (by omega), hwa_eq idx (by omega), ih (idx + 1) (by omega)]
  have hps_eq : ∀ rem idx, idx + rem ≤ paymentsCount a.preset →
      pendingPaymentsSum m₁ a idx rem = pendingPaymentsSum m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      simp only [pendingPaymentsSum, hpi_eq idx (by omega), hpa_eq idx (by omega), ih (idx + 1) (by omega)]
  have hpo_eq : pendingOutcome m₁ a = pendingOutcome m₂ a := by
    unfold pendingOutcome
    rw [hws_eq (withdrawalsCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _)), hwc_eq,
      hps_eq (paymentsCount a.preset) 0 (Nat.le_of_eq (Nat.zero_add _))]
  have hl1_eq : ∀ rem acc idx, idx + rem ≤ withdrawalsCount m₁ a →
      cLoop1Accesses_caller m₁ a acc idx rem = cLoop1Accesses_caller m₂ a acc idx rem := by
    intro rem; induction rem with
    | zero => intro acc idx _; rfl
    | succ rem ih =>
      intro acc idx hle
      have hi : idx < withdrawalsCount m₁ a := by omega
      have hwa' : withdrawalAddr m₁ a idx = withdrawalAddr m₂ a idx := by unfold withdrawalAddr; rw [hwo_eq]
      simp only [cLoop1Accesses_caller, hwi_eq idx hi, hwa_eq idx hi, hwa']
      by_cases h1 : withdrawalBuilderIndex m₂ a idx = a.builderIndex
      · simp only [h1, ite_true]
        by_cases h2 : acc + withdrawalAmount m₂ a idx < 2 ^ 64
        · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
        · simp only [h2, ite_false]
      · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
  have hl2_eq : ∀ rem acc idx, idx + rem < paymentsCount a.preset →
      cLoop2Accesses_caller m₁ a acc idx rem = cLoop2Accesses_caller m₂ a acc idx rem := by
    intro rem; induction rem with
    | zero =>
      intro acc idx hlt
      have hi : idx < paymentsCount a.preset := by omega
      simp only [cLoop2Accesses_caller, hpi_eq idx hi]
    | succ rem ih =>
      intro acc idx hlt
      have hi : idx < paymentsCount a.preset := by omega
      simp only [cLoop2Accesses_caller, hpi_eq idx hi, hpa_eq idx hi]
      by_cases h1 : paymentBuilderIndex m₂ a idx = a.builderIndex
      · simp only [h1, ite_true]
        by_cases h2 : acc + paymentAmount m₂ a idx < 2 ^ 64
        · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
        · simp only [h2, ite_false]
      · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
  rcases hpub.1 with ⟨hbase, hts, _, hbd, _, hrsp, _⟩
  have hfa_eq : fullAccesses m₁ a (e₁.cpu.regs.get .rsp) = fullAccesses m₂ a (e₂.cpu.regs.get .rsp) := by
    unfold fullAccesses cFullAccesses_caller cMidAndLoop2Accesses_caller cTailAccesses_caller
    rw [hws_eq (withdrawalsCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _)),
      hl1_eq (withdrawalsCount m₁ a) 0 0 (Nat.le_of_eq (Nat.zero_add _)), hwc_eq,
      hpo_eq, hba_eq, ← hrsp]
    by_cases htot1 : pendingWithdrawalsSum m₂ a 0 (withdrawalsCount m₂ a) < 2 ^ 64
    · simp only [htot1, ite_true]
      have hsub : 0 + (paymentsCount a.preset - 1) < paymentsCount a.preset := by cases a.preset <;> decide
      rw [hl2_eq (paymentsCount a.preset - 1) (pendingWithdrawalsSum m₂ a 0 (withdrawalsCount m₂ a)) 0 hsub]
    · simp only [htot1, ite_false]
  have hstk_eq : ∀ p, stack e₁ p = stack e₂ p := by
    intro p; unfold stack stackLow; rw [hrsp, hbd]
  have hcd_eq : ∀ p, code e₁ p = code e₂ p := by
    intro p; unfold code; rw [hbase, hts]
  have hfilt_eq : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p; simp only [hstk_eq p, hcd_eq p]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj1, hproj2, hrds1, hrds2, hfa_eq, hfilt_eq]
  · rw [hproj1, hproj2, hwrs1, hwrs2, hfa_eq, hfilt_eq]
  · rw [hproj1, hproj2, hcls1, hcls2]
  · rw [hproj1, hproj2, heff1, heff2]
  · have hbal_eq := hpr.balance
    have hl1_i_eq : ∀ rem acc idx, idx + rem ≤ withdrawalsCount m₁ a →
        cLoop1Instrs_caller m₁ a acc idx rem = cLoop1Instrs_caller m₂ a acc idx rem := by
      intro rem; induction rem with
      | zero => intro acc idx _; rfl
      | succ rem ih =>
        intro acc idx hle; have hi : idx < withdrawalsCount m₁ a := by omega
        simp only [cLoop1Instrs_caller, hwi_eq idx hi, hwa_eq idx hi]
        by_cases h1 : withdrawalBuilderIndex m₂ a idx = a.builderIndex
        · simp only [h1, ite_true]
          by_cases h2 : acc + withdrawalAmount m₂ a idx < 2 ^ 64
          · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
          · simp only [h2, ite_false]
        · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
    have hl2_i_eq : ∀ rem acc idx, idx + rem < paymentsCount a.preset →
        cLoop2Instrs_caller m₁ a acc idx rem = cLoop2Instrs_caller m₂ a acc idx rem := by
      intro rem; induction rem with
      | zero =>
        intro acc idx hlt; have hi : idx < paymentsCount a.preset := by omega
        simp only [cLoop2Instrs_caller, hpi_eq idx hi, hpa_eq idx hi]
      | succ rem ih =>
        intro acc idx hlt; have hi : idx < paymentsCount a.preset := by omega
        simp only [cLoop2Instrs_caller, hpi_eq idx hi, hpa_eq idx hi]
        by_cases h1 : paymentBuilderIndex m₂ a idx = a.builderIndex
        · simp only [h1, ite_true]
          by_cases h2 : acc + paymentAmount m₂ a idx < 2 ^ 64
          · simp only [h2, ite_true, ih _ (idx + 1) (by omega)]
          · simp only [h2, ite_false]
        · simp only [h1, ite_false, ih _ (idx + 1) (by omega)]
    have hci_eq : cFullInstrs_caller m₁ a = cFullInstrs_caller m₂ a := by
      unfold cFullInstrs_caller cMidAndLoop2Instrs_caller
      rw [hl1_i_eq (withdrawalsCount m₁ a) 0 0 (Nat.le_of_eq (Nat.zero_add _)),
        hws_eq (withdrawalsCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _)), hwc_eq, hpo_eq]
      by_cases htot1 : pendingWithdrawalsSum m₂ a 0 (withdrawalsCount m₂ a) < 2 ^ 64
      · simp only [htot1, ite_true]
        have hsub : 0 + (paymentsCount a.preset - 1) < paymentsCount a.preset := by cases a.preset <;> decide
        rw [hl2_i_eq (paymentsCount a.preset - 1) (pendingWithdrawalsSum m₂ a 0 (withdrawalsCount m₂ a)) 0 hsub]
      · simp only [htot1, ite_false]
    have hes_eq : expectedSteps m₁ a = expectedSteps m₂ a := by
      unfold expectedSteps; rw [hpo_eq, hbal_eq, hci_eq]
    rw [hproj1, hproj2, hstp1, hstp2, hes_eq]

private theorem pendingOutcome_public {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (inputs : GetBuilderBidLimit.ABI.PublicInputsAgree m₁ m₂ a) :
    pendingOutcome m₁ a = pendingOutcome m₂ a := by
  have hwc_eq : withdrawalsCount m₁ a = withdrawalsCount m₂ a := inputs.pending.count
  have hwi_eq : ∀ i < withdrawalsCount m₁ a,
      withdrawalBuilderIndex m₁ a i = withdrawalBuilderIndex m₂ a i :=
    fun i hi => (inputs.pending.withdrawals i hi).1
  have hwa_eq : ∀ i < withdrawalsCount m₁ a,
      withdrawalAmount m₁ a i = withdrawalAmount m₂ a i :=
    fun i hi => (inputs.pending.withdrawals i hi).2
  have hpi_eq : ∀ i < paymentsCount a.preset,
      paymentBuilderIndex m₁ a i = paymentBuilderIndex m₂ a i :=
    fun i hi => (inputs.pending.payments i hi).1
  have hpa_eq : ∀ i < paymentsCount a.preset,
      paymentAmount m₁ a i = paymentAmount m₂ a i :=
    fun i hi => (inputs.pending.payments i hi).2
  have hws_eq : ∀ rem idx, idx + rem ≤ withdrawalsCount m₁ a →
      pendingWithdrawalsSum m₁ a idx rem = pendingWithdrawalsSum m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      simp only [pendingWithdrawalsSum, hwi_eq idx (by omega), hwa_eq idx (by omega), ih (idx + 1) (by omega)]
  have hps_eq : ∀ rem idx, idx + rem ≤ paymentsCount a.preset →
      pendingPaymentsSum m₁ a idx rem = pendingPaymentsSum m₂ a idx rem := by
    intro rem; induction rem with
    | zero => intro idx _; rfl
    | succ rem ih =>
      intro idx hle
      simp only [pendingPaymentsSum, hpi_eq idx (by omega), hpa_eq idx (by omega), ih (idx + 1) (by omega)]
  unfold pendingOutcome
  rw [hws_eq (withdrawalsCount m₁ a) 0 (Nat.le_of_eq (Nat.zero_add _)), hwc_eq,
      hps_eq (paymentsCount a.preset) 0 (Nat.le_of_eq (Nat.zero_add _))]

private theorem LeafControl.public {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {base : Val} {pcs₁ pcs₂ : List Val} (same : SamePublic e₁ e₂)
    (words : GetBuilderBidLimit.ABI.PublicInputsAgree m₁ m₂ a)
    (left : LeafControl e₁ m₁ a base pcs₁) (right : LeafControl e₂ m₂ a base pcs₂) :
    pcs₁ = pcs₂ := by
  rcases same with ⟨_, _, _, _, _, rsp, _, regs⟩
  rcases left with ⟨s₁, f₁, tr₁, entry₁, adm₁, words₁, idx₁, walk₁, close₁, rfl, pc₁, sp₁, df₁, more₁⟩
  rcases right with ⟨s₂, f₂, tr₂, entry₂, adm₂, words₂, idx₂, walk₂, close₂, rfl, pc₂, sp₂, df₂, more₂⟩
  let leaf₁ := calleeEnv e₁ a.preset base s₁
  let leaf₂ := calleeEnv e₂ a.preset base s₂
  have ca : calleeArgs e₁ a = calleeArgs e₂ a := by unfold calleeArgs; rw [rsp]
  have entry₂' : GetPendingBalanceToWithdrawForBuilder.entry s₂.mem.read (calleeArgs e₁ a) := ca.symm ▸ entry₂
  have adm₂' : leaf.admissible leaf₂ s₂.mem.read (calleeArgs e₁ a) := ca.symm ▸ adm₂
  have idx₂' : GetPendingBalanceToWithdrawForBuilder.builderIndexVal s₂.mem.read (calleeArgs e₁ a) =
      a.builderIndex := ca.symm ▸ idx₂
  have sameLeaf : SamePublic leaf₁ leaf₂ := by
    refine ⟨rfl, rfl, rfl, rfl, pc₁.trans pc₂.symm, ?_, df₁.trans df₂.symm, ?_⟩
    · change s₁.regs.get .rsp = s₂.regs.get .rsp
      rw [sp₁, sp₂, rsp]
    · intro g hg
      change s₁.regs.get g = s₂.regs.get g
      simp only [sysvArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (adm₁.1.2.1.argValues 0 (by change 0 < 3; decide)).trans (adm₂'.1.2.1.argValues 0 (by change 0 < 3; decide)).symm
      · exact (adm₁.1.2.1.argValues 1 (by change 1 < 3; decide)).trans (adm₂'.1.2.1.argValues 1 (by change 1 < 3; decide)).symm
      · exact (adm₁.1.2.1.argValues 2 (by change 2 < 3; decide)).trans (adm₂'.1.2.1.argValues 2 (by change 2 < 3; decide)).symm
      · rw [more₁ _ (Or.inl rfl), more₂ _ (Or.inl rfl), regs _ (by simp [sysvArgRegs])]
      · rw [more₁ _ (Or.inr (Or.inl rfl)), more₂ _ (Or.inr (Or.inl rfl)), regs _ (by simp [sysvArgRegs])]
      · rw [more₁ _ (Or.inr (Or.inr rfl)), more₂ _ (Or.inr (Or.inr rfl)), regs _ (by simp [sysvArgRegs])]
  exact Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.pcTrace_eq
    leaf₁ leaf₂ s₁.mem.read s₂.mem.read (calleeArgs e₁ a) entry₁ entry₂' adm₁ adm₂' sameLeaf
    (leafWordsAcross rfl rfl words₁ words₂ words.pending idx₁ idx₂') walk₁ walk₂ close₁ close₂

/-- The complete list of retired instruction addresses of the actual loaded caller and leaf. -/
def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Val × Instr), Run e.fetch e.cpu trace f ∧
    closes 0 trace = true ∧ pcs = trace.map Prod.fst

theorem controlTrace :
    ∀ e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂, ABISpec.entry m₁ a → ABISpec.entry m₂ a →
      machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
      (∀ p, ABISpec.readable m₁ a p → ¬ABISpec.secret m₁ a p → m₁ p = m₂ p) →
      controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ adm₁ adm₂ same agrees
    ⟨trace₁, exec₁, closed₁, hpcs₁⟩ ⟨trace₂, exec₂, closed₂, hpcs₂⟩
  obtain ⟨⟨fixed₁, core₁, bound₁⟩, variant₁⟩ := adm₁
  obtain ⟨⟨fixed₂, core₂, bound₂⟩, variant₂⟩ := adm₂
  obtain ⟨_, tr₁, walk₁, ret₁, _, _, _, _, _, _, _, _, _, base₁, leaf₁, call₁, ctrl₁, pcsFull₁⟩ :=
    eval_fn e₁ m₁ a he₁ fixed₁ core₁ bound₁ variant₁
  obtain ⟨_, tr₂, walk₂, ret₂, _, _, _, _, _, _, _, _, _, base₂, leaf₂, call₂, ctrl₂, pcsFull₂⟩ :=
    eval_fn e₂ m₂ a he₂ fixed₂ core₂ bound₂ variant₂
  obtain ⟨rfl, _⟩ := closes_unique exec₁ closed₁ walk₁ ret₁
  obtain ⟨rfl, _⟩ := closes_unique exec₂ closed₂ walk₂ ret₂
  have words := GetBuilderBidLimit.ABI.publicInputsAgree he₁ (fun p hp =>
    agrees p (he₁.public_readable hp) (fun h => h hp))
  have base : e₁.base = e₂.base := same.1.1
  have call := same.2
  rw [call₁, call₂, base] at call
  have displacement : base₁ - (e₂.base + 34#64) = base₂ - (e₂.base + 34#64) := by
    simpa only [i15, Instr.mk.injEq, Op.call.injEq, JmpTarget.rel.injEq, and_true] using Option.some.inj call
  have placement : base₁ = base₂ := by bv_omega
  rw [← placement] at ctrl₂
  have leaves := LeafControl.public same.1 words ctrl₁ ctrl₂
  rw [hpcs₁, hpcs₂, pcsFull₁, pcsFull₂, base, leaves, suffixPCs, suffixPCs,
    pendingOutcome_public words, words.balance]

section Witness

private def wBase : Val := 0x10000#64
private def wCalleeBase : Val := 0x12000#64
private def wDisp : Val := wCalleeBase - (wBase + 34#64)
private def wBytesP : ByteArray := linkedBytes .minimal wDisp
private def wBytesC : ByteArray := cBytes .minimal
private def wArgs : Args := ⟨.minimal, 0x300000, 0, 0x500000, 0x600000, 0x5000⟩
private def wRsp : Val := 0x200008#64
private def wMemP : Mem := mkCodeMem wBase wBytesP
private def wMemC : Mem := mkCodeMem wCalleeBase wBytesC
private def wMem0 : Mem := ⟨wMemP.bytes ++ wMemC.bytes⟩
private def wMem1 : Mem := wMem0.writeSize .q (addr (wArgs.state + builderPendingWithdrawalsOffset .minimal)) 0x4080#64
private def wMem2 : Mem := wMem1.writeSize .q (addr (wArgs.state + buildersOffset .minimal)) 0x4000#64
private def wMem3 : Mem := wMem2.writeSize .q (addr (wArgs.state + buildersCountOffset .minimal)) 1#64
private def wMem : Mem := wMem3.writeSize .q (addr wArgs.state) 0x4100#64
private def wM : Lantern.Reference.Memory := wMem.read
private def wRegs : Regs := (((({} : Regs).set .rsp wRsp).set .rdi (addr wArgs.state)).set
    .rsi (addr wArgs.builderIndexPtr)).set .rdx (addr wArgs.out)
private def wCpu : Cpu := { regs := wRegs, rip := wBase, flags := {}, mem := wMem, ms := none }
private def wEnv : Env :=
  { base := wBase
    textSize := 107
    fetch := combinedFetch .minimal wDisp wBase wCalleeBase
    loaded := fun mem => bytesLoaded wBytesP wBase mem ∧ bytesLoaded wBytesC wCalleeBase mem
    valid := True
    calleeName := fun q => if q == wCalleeBase then "lantern_get_pending_balance_to_withdraw_for_builder" else ""
    cpu := wCpu
    authority := { readable := fun _ => True, executable := fun _ => True, writable := fun p => (p - (wRsp + 8#64 - 56#64)).toNat < 56 ∨ Within wArgs.out 8 p }
    bound := 56
    entryOffset := 0 }

private theorem wLoadP_sub : bytesLoaded wBytesP wBase wMemP := mkCodeMem_bytesLoaded wBase wBytesP (by decide) (by decide)
private theorem wLoadC_sub : bytesLoaded wBytesC wCalleeBase wMemC := mkCodeMem_bytesLoaded wCalleeBase wBytesC (by decide) (by decide)

private theorem wFind_append (l1 l2 : List (Val × BitVec 8)) (p : (Val × BitVec 8) → Bool) :
    (l1 ++ l2).find? p = match l1.find? p with | some v => some v | none => l2.find? p := by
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

private theorem wMemP_range : ∀ x ∈ wMemP.bytes, 0x10000 ≤ x.1.toNat ∧ x.1.toNat < 0x1006b := by
  intro x hx
  simp only [wMemP, mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  have hlt : k.val < 107 := (linkedBytes_size .minimal wDisp) ▸ k.isLt
  have h1 : (wBase + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
    change (0x10000#64 + BitVec.ofNat 64 k.val).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x10000 + k.val < 2 ^ 64)]
  rw [h1]; omega

private theorem wMemC_range : ∀ x ∈ wMemC.bytes, 0x12000 ≤ x.1.toNat ∧ x.1.toNat < 0x1205d := by
  intro x hx
  simp only [wMemC, mkCodeMem, List.mem_map, List.mem_finRange] at hx
  rcases hx with ⟨k, _, rfl⟩
  have hlt : k.val < 93 := (cBytes_size .minimal) ▸ k.isLt
  have h1 : (wCalleeBase + BitVec.ofNat 64 k.val).toNat = 0x12000 + k.val := by
    change (0x12000#64 + BitVec.ofNat 64 k.val).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 0x12000 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 0x12000 + k.val < 2 ^ 64)]
  rw [h1]; omega

private theorem wMem0_outside (q : Val) (h1 : ¬(0x10000 ≤ q.toNat ∧ q.toNat < 0x1006b))
    (h2 : ¬(0x12000 ≤ q.toNat ∧ q.toNat < 0x1205d)) : wMem0.read q = 0#8 := by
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
    have hlt : k.val < 93 := (cBytes_size .minimal) ▸ k.isLt
    have h1 : (wCalleeBase + BitVec.ofNat 64 k.val).toNat = 0x12000 + k.val := by
      change (0x12000#64 + BitVec.ofNat 64 k.val).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x12000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x12000 + k.val < 2 ^ 64)]
    rw [heq, h1] at hpr; omega
  rw [hnone_p]; exact hsub

private theorem wDisj (a0 : Nat) (h1 : 0x300000 ≤ a0) (h2 : a0 + 8 ≤ 0x304000) :
    (∀ k : Fin wBytesP.size, ¬Within a0 8 (wBase + BitVec.ofNat 64 k.val)) ∧
    (∀ k : Fin wBytesC.size, ¬Within a0 8 (wCalleeBase + BitVec.ofNat 64 k.val)) := by
  constructor
  · intro k hw
    have hlt : k.val < 107 := (linkedBytes_size .minimal wDisp) ▸ k.isLt
    have hk : (wBase + BitVec.ofNat 64 k.val).toNat = 0x10000 + k.val := by
      change (0x10000#64 + BitVec.ofNat 64 k.val).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x10000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x10000 + k.val < 2 ^ 64)]
    unfold Within at hw; omega
  · intro k hw
    have hlt : k.val < 93 := (cBytes_size .minimal) ▸ k.isLt
    have hk : (wCalleeBase + BitVec.ofNat 64 k.val).toNat = 0x12000 + k.val := by
      change (0x12000#64 + BitVec.ofNat 64 k.val).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x12000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k.val < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x12000 + k.val < 2 ^ 64)]
    unfold Within at hw; omega

private theorem wMem_nonwrite (q : Val)
    (h1 : ¬Within (wArgs.state + builderPendingWithdrawalsOffset .minimal) 8 q)
    (h2 : ¬Within (wArgs.state + buildersOffset .minimal) 8 q)
    (h3 : ¬Within (wArgs.state + buildersCountOffset .minimal) 8 q)
    (h4 : ¬Within wArgs.state 8 q) :
    wMem.read q = wMem0.read q := by
  dsimp only [wMem]
  rw [writeSize_q_unchanged wMem3 _ _ (by unfold Fits; decide) _ h4]
  dsimp only [wMem3]
  rw [writeSize_q_unchanged wMem2 _ _ (by unfold Fits; decide) _ h3]
  dsimp only [wMem2]
  rw [writeSize_q_unchanged wMem1 _ _ (by unfold Fits; decide) _ h2]
  dsimp only [wMem1]
  exact writeSize_q_unchanged wMem0 _ _ (by unfold Fits; decide) _ h1

private theorem wLoadP : bytesLoaded wBytesP wBase wMem := by
  have h1 := wDisj (wArgs.state + builderPendingWithdrawalsOffset .minimal) (by decide) (by decide)
  have h2 := wDisj (wArgs.state + buildersOffset .minimal) (by decide) (by decide)
  have h3 := wDisj (wArgs.state + buildersCountOffset .minimal) (by decide) (by decide)
  have h4 := wDisj wArgs.state (by decide) (by decide)
  exact bytesLoaded_of_agree wLoadP0 (fun k => wMem_nonwrite _ (h1.1 k) (h2.1 k) (h3.1 k) (h4.1 k))

private theorem wLoadC : bytesLoaded wBytesC wCalleeBase wMem := by
  have h1 := wDisj (wArgs.state + builderPendingWithdrawalsOffset .minimal) (by decide) (by decide)
  have h2 := wDisj (wArgs.state + buildersOffset .minimal) (by decide) (by decide)
  have h3 := wDisj (wArgs.state + buildersCountOffset .minimal) (by decide) (by decide)
  have h4 := wDisj wArgs.state (by decide) (by decide)
  exact bytesLoaded_of_agree wLoadC0 (fun k => wMem_nonwrite _ (h1.2 k) (h2.2 k) (h3.2 k) (h4.2 k))

private theorem wWOff : withdrawalsPartOffset wM wArgs = 0x4080 := by
  have hread : wMem.readSize .q (addr (wArgs.state + builderPendingWithdrawalsOffset .minimal)) = 0x4080#64 := by
    have heq1 : wMem.readSize .q (addr (wArgs.state + builderPendingWithdrawalsOffset .minimal)) =
        wMem1.readSize .q (addr (wArgs.state + builderPendingWithdrawalsOffset .minimal)) := by
      apply readSize_eq_of_agree; intro j hj
      have ha : (addr (wArgs.state + builderPendingWithdrawalsOffset .minimal) + BitVec.ofNat 64 j).toNat =
          0x300000 + 0x2d18 + j := by
        change (addr (0x300000 + 0x2d18) + BitVec.ofNat 64 j).toNat = _
        rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [wMem]
      rw [writeSize_q_unchanged wMem3 _ _ (by unfold Fits; decide) _
        (by unfold Within; rw [ha]; dsimp only [wArgs]; omega)]
      dsimp only [wMem3]
      rw [writeSize_q_unchanged wMem2 _ _ (by unfold Fits; decide) _
        (by dsimp only [Within]; rw [ha]; dsimp only [wArgs, buildersCountOffset, buildersOffset]; omega)]
      dsimp only [wMem2]
      exact writeSize_q_unchanged wMem1 _ _ (by unfold Fits; decide) _
        (by dsimp only [Within]; rw [ha]; dsimp only [wArgs, buildersOffset]; omega)
    rw [heq1]; dsimp only [wMem1, Mem.writeSize]
    exact readSize_q_writeN_self wMem0 _ _ (by unfold Fits; decide)
  have h1 := readSize_q_u64At wMem wM (wArgs.state + builderPendingWithdrawalsOffset .minimal) (fun _ => rfl) (by unfold Fits; decide)
  unfold withdrawalsPartOffset; dsimp only [wArgs] at h1 hread ⊢; rw [← h1, hread]; decide

private theorem wWCnt : withdrawalsCount wM wArgs = 0 := by
  have hread : wMem.readSize .q (addr (wArgs.state + builderPendingWithdrawalsCountOffset .minimal)) = 0#64 := by
    refine (readSize_eq_of_agree (m₂ := ({ bytes := [] } : Mem)) fun j hj => ?_).trans (by decide)
    have ha : (addr (wArgs.state + builderPendingWithdrawalsCountOffset .minimal) + BitVec.ofNat 64 j).toNat =
        0x300000 + 0x2d20 + j := by
      change (addr (0x300000 + 0x2d20) + BitVec.ofNat 64 j).toNat = _
      rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [wMem_nonwrite _
      (fun hw => by dsimp only [Within] at hw; rw [ha] at hw; dsimp only [wArgs, builderPendingWithdrawalsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hw; omega)
      (fun hw => by dsimp only [Within] at hw; rw [ha] at hw; dsimp only [wArgs, buildersOffset] at hw; omega)
      (fun hw => by dsimp only [Within] at hw; rw [ha] at hw; dsimp only [wArgs, buildersCountOffset, buildersOffset] at hw; omega)
      (fun hw => by dsimp only [Within] at hw; rw [ha] at hw; dsimp only [wArgs] at hw; omega)]
    exact wMem0_outside _ (by omega) (by omega)
  have h1 := readSize_q_u64At wMem wM (wArgs.state + builderPendingWithdrawalsCountOffset .minimal) (fun _ => rfl) (by unfold Fits; decide)
  unfold withdrawalsCount; dsimp only [wArgs] at h1 hread ⊢; rw [← h1, hread]; decide

private theorem wBOff : buildersPartOffset wM wArgs = 0x4000 := by
  have hread : wMem.readSize .q (addr (wArgs.state + buildersOffset .minimal)) = 0x4000#64 := by
    have heq1 : wMem.readSize .q (addr (wArgs.state + buildersOffset .minimal)) =
        wMem2.readSize .q (addr (wArgs.state + buildersOffset .minimal)) := by
      apply readSize_eq_of_agree; intro j hj
      have ha : (addr (wArgs.state + buildersOffset .minimal) + BitVec.ofNat 64 j).toNat = 0x300000 + 0x2978 + j := by
        change (addr (0x300000 + 0x2978) + BitVec.ofNat 64 j).toNat = _
        rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      dsimp only [wMem]
      rw [writeSize_q_unchanged wMem3 _ _ (by unfold Fits; decide) _
        (by unfold Within; rw [ha]; dsimp only [wArgs]; omega)]
      dsimp only [wMem3]
      exact writeSize_q_unchanged wMem2 _ _ (by unfold Fits; decide) _
        (by dsimp only [Within]; rw [ha]; dsimp only [wArgs, buildersCountOffset, buildersOffset]; omega)
    rw [heq1]; dsimp only [wMem2, Mem.writeSize]
    exact readSize_q_writeN_self wMem1 _ _ (by unfold Fits; decide)
  have h1 := readSize_q_u64At wMem wM (wArgs.state + buildersOffset .minimal) (fun _ => rfl) (by unfold Fits; decide)
  unfold buildersPartOffset; dsimp only [wArgs] at h1 hread ⊢; rw [← h1, hread]; decide

private theorem wBCnt : buildersCount wM wArgs = 1 := by
  have hread : wMem.readSize .q (addr (wArgs.state + buildersCountOffset .minimal)) = 1#64 := by
    have heq : wMem.readSize .q (addr (wArgs.state + buildersCountOffset .minimal)) =
        wMem3.readSize .q (addr (wArgs.state + buildersCountOffset .minimal)) := by
      apply readSize_eq_of_agree
      intro j hj
      apply writeSize_q_unchanged wMem3 _ _ (by unfold Fits; decide)
      unfold Within
      change ¬(0x300000 ≤ (addr (0x300000 + 0x2980) + BitVec.ofNat 64 j).toNat ∧
        (addr (0x300000 + 0x2980) + BitVec.ofNat 64 j).toNat < 0x300000 + 8)
      rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [heq]
    dsimp only [wMem3, Mem.writeSize]
    exact readSize_q_writeN_self wMem2 _ _ (by unfold Fits; decide)
  have h1 := readSize_q_u64At wMem wM (wArgs.state + buildersCountOffset .minimal) (fun _ => rfl) (by unfold Fits; decide)
  unfold buildersCount; dsimp only [wArgs] at h1 hread ⊢; rw [← h1, hread]; decide

private theorem wCodeP_range : ∀ p : Val, code wEnv p → 0x10000 ≤ p.toNat ∧ p.toNat < 0x1006b := by
  intro p hc
  have hc' : (p - 0x10000#64).toNat < 107 := by simpa [code, wEnv, wBase] using hc
  have hsum : (0x10000#64 : Val).toNat + (p - 0x10000#64).toNat < 2 ^ 64 := by
    change 0x10000 + (p - 0x10000#64).toNat < 2 ^ 64; omega
  have heq : p = 0x10000#64 + (p - 0x10000#64) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto
  change p.toNat = 0x10000 + (p - 0x10000#64).toNat at hto
  omega

private theorem wCodeC_range : ∀ p : Val, (p - wCalleeBase).toNat < (cBytes .minimal).size → 0x12000 ≤ p.toNat ∧ p.toNat < 0x1205d := by
  intro p hc
  have hszC : (cBytes .minimal).size = 93 := cBytes_size .minimal
  have hc' : (p - 0x12000#64).toNat < 93 := by simpa [wCalleeBase, hszC] using hc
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

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wCalleeBase, by decide, by decide, by decide, ?_, ?_, rfl, rfl⟩
  · intro q hq
    have hcr := wCodeC_range q hq
    refine ⟨trivial, trivial, fun hw => ?_⟩
    change ((q - (wRsp + 8#64 - 56#64)).toNat < 56 ∨ Within wArgs.out 8 q) at hw
    rcases hw with hw | hw
    · have hsr : 0x1fffd8 ≤ q.toNat ∧ q.toNat < 0x200010 := by
        have h1 : (q - (wRsp + 8#64 - 56#64)).toNat < 56 := hw
        have hsub : wRsp + 8#64 - 56#64 = 0x1fffd8#64 := by decide
        rw [hsub] at h1
        have hsum : (0x1fffd8#64 : Val).toNat + (q - 0x1fffd8#64).toNat < 2 ^ 64 := by change 0x1fffd8 + _ < 2 ^ 64; omega
        have heq : q = 0x1fffd8#64 + (q - 0x1fffd8#64) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
        have hto := congrArg BitVec.toNat heq
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum] at hto; change q.toNat = 0x1fffd8 + _ at hto; omega
      omega
    · dsimp only [Within, wArgs] at hw
      omega
  · intro q hq hqc
    have h1 := wCodeP_range q hq
    have h2 := wCodeC_range q hqc
    omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem wLogicalSize : u64At wM wArgs.state = 0x4100 := by
  have hread : wMem.readSize .q (addr wArgs.state) = 0x4100#64 := by
    change (wMem3.writeN (addr wArgs.state) 0x4100#64 8).readSize .q (addr wArgs.state) = _
    exact readSize_q_writeN_self wMem3 (addr wArgs.state) 0x4100#64 (by unfold Fits; decide)
  rw [← readSize_q_u64At wMem wM wArgs.state (fun _ => rfl) (by unfold Fits; decide), hread]
  decide

private theorem wIndex : u64At wM wArgs.builderIndexPtr = 0 := by
  have hread : wMem.readSize .q (addr wArgs.builderIndexPtr) = 0#64 := by
    refine (readSize_eq_of_agree (m₂ := ({ bytes := [] } : Mem)) fun j hj => ?_).trans (by decide)
    have ha : (addr 0x500000 + BitVec.ofNat 64 j).toNat = 0x500000 + j := by
      change (addr 0x500000 + BitVec.ofNat 64 j).toNat = _
      rw [addr_add_nat _ j (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [wMem_nonwrite _
      (by dsimp only [Within, wArgs, builderPendingWithdrawalsOffset,
        GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset]; rw [ha]; omega)
      (by dsimp only [Within, wArgs, buildersOffset]; rw [ha]; omega)
      (by dsimp only [Within, wArgs, buildersCountOffset, buildersOffset]; rw [ha]; omega)
      (by dsimp only [Within, wArgs]; rw [ha]; omega)]
    exact wMem0_outside _
      (by
        change ¬(0x10000 ≤ (addr 0x500000 + BitVec.ofNat 64 j).toNat ∧
          (addr 0x500000 + BitVec.ofNat 64 j).toNat < 0x1006b)
        rw [ha]; omega)
      (by
        change ¬(0x12000 ≤ (addr 0x500000 + BitVec.ofNat 64 j).toNat ∧
          (addr 0x500000 + BitVec.ofNat 64 j).toNat < 0x1205d)
        rw [ha]; omega)
  rw [← readSize_q_u64At wMem wM wArgs.builderIndexPtr (fun _ => rfl) (by unfold Fits; decide), hread]
  decide

theorem nonVacuity : ∃ e m a, ABISpec.entry m a ∧ machine.admissible e m a := by
  have hent : ABIEntry wM wArgs := by
    refine ⟨by decide, by unfold Fits; decide, by rw [wBOff], ?_, ?_, by rw [wWOff],
      ?_, ?_, by decide, by unfold Fits; decide, wIndex.symm, ?_, by decide, by unfold Fits; decide,
      by unfold Apart; decide, by unfold Apart; decide⟩
    · rw [wBOff]; decide
    · rw [wBOff, wBCnt, wWOff]; decide
    · rw [wWOff, wWCnt, wLogicalSize]; decide
    · rw [wLogicalSize]; decide
    · rw [wBCnt]; decide
  have hadm : Admissible (argsList wArgs) (ABISpec.readable wM wArgs) (ABISpec.writable wM wArgs) wEnv wM :=
    { valid := trivial
      loaded := ⟨wLoadP, wLoadC⟩
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        dsimp only [argsList, GetBuilderBidLimit.argsList, wArgs] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        have hi2 : i < 3 := by dsimp [argsList, GetBuilderBidLimit.argsList] at hi; exact hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          (dsimp only [wEnv, wCpu, wRegs, argsList, GetBuilderBidLimit.argsList, wArgs, sysvArgRegs, addr]
           simp [Regs.get_set_same, Regs.get_set_ne]; rfl)
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by
        have hr : wMem.readSize .q wRsp = ({ bytes := [] } : Mem).readSize .q wRsp := by
          apply readSize_eq_of_agree; intro j hj
          have ha : (wRsp + BitVec.ofNat 64 j).toNat = 0x200008 + j := by
            change (0x200008#64 + BitVec.ofNat 64 j).toNat = _
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x200008 + j < 2 ^ 64)]
          rw [wMem_nonwrite _
            (fun hw => by dsimp only [Within, wArgs, builderPendingWithdrawalsOffset, GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset] at hw; rw [ha] at hw; omega)
            (fun hw => by dsimp only [Within, wArgs, buildersOffset] at hw; rw [ha] at hw; omega)
            (fun hw => by dsimp only [Within, wArgs, buildersCountOffset, buildersOffset] at hw; rw [ha] at hw; omega)
            (by unfold Within; rw [ha]; dsimp only [wArgs]; omega)]
          exact wMem0_outside _ (by omega) (by omega)
        change canonical (wMem.readSize .q wRsp) = true
        rw [hr]; decide
      stackApart := fun p hp => by
        have hsr := wStk_range p hp
        refine ⟨?_, ?_, ?_⟩
        · intro hc; have hcr := wCodeP_range p hc; omega
        · intro hr
          change Within wArgs.state wArgs.stateBytes p ∨ Within wArgs.builderIndexPtr 8 p at hr
          dsimp only [Within, wArgs] at hr
          omega
        · intro hw
          change Within wArgs.out 8 p at hw
          dsimp only [Within, wArgs] at hw
          omega
      dataApart := fun p hw hc => by
        have hcr := wCodeP_range p hc
        change Within wArgs.out 8 p at hw
        dsimp only [Within, wArgs] at hw
        omega
      codePerm := fun _ _ => ⟨trivial, trivial⟩
      stackPerm := fun _ hs => ⟨trivial, Or.inl hs⟩
      readPerm := fun _ _ => trivial
      writePerm := fun _ hw => ⟨trivial, Or.inr hw⟩ }
  exact ⟨wEnv, wM, wArgs, hent, ⟨⟨⟨.minimal, wCalleePreset⟩, hadm, rfl⟩, wCalleePreset⟩⟩

end Witness

end Lantern.X86_64.lantern_get_builder_bid_limit
