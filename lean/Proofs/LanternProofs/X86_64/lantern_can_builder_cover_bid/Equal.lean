import LanternReference.GetPendingBalanceToWithdrawForBuilder
import LanternReference.CanBuilderCoverBid
import LanternModels.X86_64.lantern_get_pending_balance_to_withdraw_for_builderImage
import LanternModels.X86_64.lantern_can_builder_cover_bidImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.Equal
import LanternProofs.X86_64.lantern_can_builder_cover_bid.CalleeTrace
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_can_builder_cover_bid` (`fork` object, 212 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`),
composing `Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.equal`
across the `call` at `+0x4c`.
-/
namespace Lantern.Proofs.X86_64.lantern_can_builder_cover_bid

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_can_builder_cover_bid
open Lantern.Reference
open Lantern.Reference.CanBuilderCoverBid
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.CanBuilderCoverBid.spec
abbrev argsList := Lantern.Reference.CanBuilderCoverBid.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  51 + Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound m (toCalleeArgs a 0)

private abbrev cBytes (p : Preset) : ByteArray :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.presetBytes p

private abbrev cInstrAt (p : Preset) : Nat → Option Instr :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.instrAt p

private theorem cBytes_size (p : Preset) : (cBytes p).size = 93 :=
  CalleeTrace.presetBytes_size p

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 212 := by
  cases p <;> rfl

def linkedBytes (p : Preset) (disp : Val) : ByteArray :=
  let bs := presetBytes p
  ByteArray.mk (Array.ofFn fun i : Fin 212 =>
    if i.val = 0x4d then UInt8.ofNat disp.toNat
    else if i.val = 0x4e then UInt8.ofNat (disp.toNat >>> 8)
    else if i.val = 0x4f then UInt8.ofNat (disp.toNat >>> 16)
    else if i.val = 0x50 then UInt8.ofNat (disp.toNat >>> 24)
    else bs[i.val]!)

private theorem linkedBytes_size (p : Preset) (disp : Val) :
    (linkedBytes p disp).size = 212 := by
  unfold linkedBytes; simp only [ByteArray.size, Array.size_ofFn]

/-! ### Decoded Instructions -/

private abbrev iPushRbx : Instr := ⟨.push .q (.reg .rbx), 1⟩
private abbrev iPushRbp : Instr := ⟨.push .q (.reg .rbp), 1⟩
private abbrev iPushR12 : Instr := ⟨.push .q (.reg .r12), 2⟩
private abbrev iPushR13 : Instr := ⟨.push .q (.reg .r13), 2⟩
private abbrev iPushR14 : Instr := ⟨.push .q (.reg .r14), 2⟩
private abbrev iPushR15 : Instr := ⟨.push .q (.reg .r15), 2⟩
private abbrev iSubRsp : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 0x38#64), 4⟩
private abbrev iMovRbxRdi : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
private abbrev iMovRbpRsi : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
private abbrev iMovR12Rdx : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
private abbrev iMovR13Rcx : Instr := ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩
private abbrev iZeroOut : Instr := ⟨.mov .q (.mem { base := some .r13 }) (.imm 0#64), 8⟩
private abbrev iLdIdx : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rbp }), 4⟩
private abbrev iCmpCnt (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private abbrev iJae1 : Instr := ⟨.jcc .ae 0x8d#64, 6⟩
private abbrev iImul : Instr := ⟨.imulr .q .r9 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes)), 4⟩
private abbrev iAddOff (p : Preset) : Instr :=
  ⟨.bin .add .q (.reg .r9) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset p) }), 7⟩
private abbrev iAddRdiR9 : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private abbrev iMovRdiRbx : Instr := ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
private abbrev iMovRsiRbp : Instr := ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
private abbrev iLeaRdx : Instr := ⟨.lea .q .rdx { base := some .rsp, disp := 0x20#64 }, 5⟩
private abbrev iCall (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩
private abbrev iTestRax : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private abbrev iJneErr : Instr := ⟨.jcc .ne 0x47#64, 2⟩
private abbrev iJae2 : Instr := ⟨.jcc .ae 0x5a#64, 2⟩
private abbrev iLdBal : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .r9, disp := 0x48#64 }), 4⟩
private abbrev iMovMin : Instr := ⟨.mov .q (.reg .rax) (.imm (BitVec.ofNat 64 minDepositAmount)), 7⟩
private abbrev iAddPend : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rsp, disp := 0x20#64 }), 5⟩
private abbrev iJbOv : Instr := ⟨.jcc .b 0x26#64, 2⟩
private abbrev iCmpBalMin : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev iJbFalse : Instr := ⟨.jcc .b 0x10#64, 2⟩
private abbrev iSubBalMin : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
private abbrev iXorEax : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev iCmpBid : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .r12 }), 4⟩
private abbrev iSetae : Instr := ⟨.setcc .ae (.reg .rax), 3⟩
private abbrev iStoreOut : Instr := ⟨.mov .q (.mem { base := some .r13 }) (.reg .rax), 4⟩
private abbrev iMovOv : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private abbrev iMovInv : Instr := ⟨.mov .d (.reg .rax) (.imm 0x1f#64), 5⟩
private abbrev iAddRsp : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x38#64), 4⟩
private abbrev iPopR15 : Instr := ⟨.pop .q (.reg .r15), 2⟩
private abbrev iPopR14 : Instr := ⟨.pop .q (.reg .r14), 2⟩
private abbrev iPopR13 : Instr := ⟨.pop .q (.reg .r13), 2⟩
private abbrev iPopR12 : Instr := ⟨.pop .q (.reg .r12), 2⟩
private abbrev iPopRbp : Instr := ⟨.pop .q (.reg .rbp), 1⟩
private abbrev iPopRbx : Instr := ⟨.pop .q (.reg .rbx), 1⟩
private abbrev iRet : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (disp : Val) : Nat → Option Instr
  | 0x00 => some iPushRbx
  | 0x01 => some iPushRbp
  | 0x02 => some iPushR12
  | 0x04 => some iPushR13
  | 0x06 => some iPushR14
  | 0x08 => some iPushR15
  | 0x0a => some iSubRsp
  | 0x0e => some iMovRbxRdi
  | 0x11 => some iMovRbpRsi
  | 0x14 => some iMovR12Rdx
  | 0x17 => some iMovR13Rcx
  | 0x1a => some iZeroOut
  | 0x22 => some iLdIdx
  | 0x26 => some (iCmpCnt p)
  | 0x2d => some iJae1
  | 0x33 => some iImul
  | 0x37 => some (iAddOff p)
  | 0x3e => some iAddRdiR9
  | 0x41 => some iMovRdiRbx
  | 0x44 => some iMovRsiRbp
  | 0x47 => some iLeaRdx
  | 0x4c => some (iCall disp)
  | 0x51 => some iTestRax
  | 0x54 => some iJneErr
  | 0x56 => some iMovRdiRbx
  | 0x59 => some iLdIdx
  | 0x5d => some (iCmpCnt p)
  | 0x64 => some iJae2
  | 0x66 => some iImul
  | 0x6a => some (iAddOff p)
  | 0x71 => some iAddRdiR9
  | 0x74 => some iLdBal
  | 0x78 => some iMovMin
  | 0x7f => some iAddPend
  | 0x84 => some iJbOv
  | 0x86 => some iCmpBalMin
  | 0x89 => some iJbFalse
  | 0x8b => some iSubBalMin
  | 0x8e => some iXorEax
  | 0x90 => some iCmpBid
  | 0x94 => some iSetae
  | 0x97 => some iStoreOut
  | 0x9b => some iXorEax
  | 0x9d => some iAddRsp
  | 0xa1 => some iPopR15
  | 0xa3 => some iPopR14
  | 0xa5 => some iPopR13
  | 0xa7 => some iPopR12
  | 0xa9 => some iPopRbp
  | 0xaa => some iPopRbx
  | 0xab => some iRet
  | 0xac => some iMovOv
  | 0xb1 => some iAddRsp
  | 0xb5 => some iPopR15
  | 0xb7 => some iPopR14
  | 0xb9 => some iPopR13
  | 0xbb => some iPopR12
  | 0xbd => some iPopRbp
  | 0xbe => some iPopRbx
  | 0xbf => some iRet
  | 0xc0 => some iMovInv
  | 0xc5 => some iAddRsp
  | 0xc9 => some iPopR15
  | 0xcb => some iPopR14
  | 0xcd => some iPopR13
  | 0xcf => some iPopR12
  | 0xd1 => some iPopRbp
  | 0xd2 => some iPopRbx
  | 0xd3 => some iRet
  | _ => none

def combinedFetch (p : Preset) (disp callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes p disp) (instrAt p disp) callerBase s with
  | some i => some i
  | none => fetchAt (cBytes p) (cInstrAt p) calleeBase s

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 0x51#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    canonical calleeBase = true ∧
    calleeBase.toNat + (cBytes p).size ≤ 2 ^ 64 ∧
    e.calleeName calleeBase = "lantern_get_pending_balance_to_withdraw_for_builder" ∧
    (∀ q, (q - calleeBase).toNat < (cBytes p).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q) ∧
    (∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes p).size)) ∧
    e.fetch = combinedFetch p disp e.base calleeBase ∧
    e.loaded = (fun mem =>
      bytesLoaded (linkedBytes p disp) e.base mem ∧
      bytesLoaded (cBytes p) calleeBase mem)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

/-! ### Trace, Fetch, Arithmetic & Step Helpers -/

private theorem run_step_opaque {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hf : fetch s = some i)
    (hs1 : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((s.rip, i) :: tr) f := by
  subst hs1; exact .step hlive hf hrest

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {p : Preset} {disp : Val} {n : Nat} {i : Instr}
    (h : instrAt p disp n = some i) : n < (linkedBytes p disp).size := by
  by_cases hlt : n < 212
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem cInstrAt_lt {p : Preset} {n : Nat} {i : Instr}
    (h : cInstrAt p n = some i) : n < (cBytes p).size := by
  by_cases hlt : n < 93
  · rw [cBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [cInstrAt, Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.instrAt] at h

private theorem fetch_caller_lift {p : Preset} {disp base calleeBase : Val}
    (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded (linkedBytes p disp) base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hinstr : instrAt p disp off = some i)
    (hfit : off + i.len ≤ 212) :
    combinedFetch p disp base calleeBase s = some i := by
  unfold combinedFetch
  rw [fetchAt_of_loaded (linkedBytes p disp) (instrAt p disp) base s off i hload hrip hinstr
    (by rw [linkedBytes_size]; exact hfit)]

private theorem fetch_callee_lift {p : Preset} {disp base calleeBase : Val}
    (hdisj : ∀ q, (q - base).toNat < 212 → ¬((q - calleeBase).toNat < (cBytes p).size)) :
    ∀ s i, fetchAt (cBytes p) (cInstrAt p) calleeBase s = some i →
      combinedFetch p disp base calleeBase s = some i := by
  intro s i hf
  have hmemC : (s.rip - calleeBase).toNat < (cBytes p).size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : cInstrAt p (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; simp at hf
    | some ins => exact cInstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes p disp).size) := by
    rw [linkedBytes_size]
    exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes p disp) (instrAt p disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt p disp (s.rip - base).toNat with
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
          simpa [Nat.add_assoc, Nat.add_right_comm, Nat.add_left_comm] using ih h1' h2'
        · have hcf : isCall ins' = false := Bool.eq_false_iff.mpr hc
          simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcf] at h1'
          simp only [List.cons_append, closes, hretf, Bool.false_eq_true, ↓reduceIte, hcf]
          exact ih h1' h2'
  simp only [closes, hnr, Bool.false_eq_true, ↓reduceIte, hcall]
  simpa using h_app h1 h2

private theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hnr, hnc]

private theorem closes_append_nonret {t1 t2 : List (Val × Instr)}
    (h1 : ∀ p ∈ t1, isReturn p.2 = false ∧ isCall p.2 = false) (h2 : closes 0 t2 = true) :
    closes 0 (t1 ++ t2) = true := by
  induction t1 with
  | nil => exact h2
  | cons p rest ih =>
    have hmem := h1 p (by simp)
    rw [List.cons_append, closes_prefix_noncall_nonret hmem.2 hmem.1]
    exact ih (fun q hq => h1 q (by simp [hq]))

private theorem observe_mem_snd {s : Cpu} {l : List Instr} {x : Cpu × Instr}
    (hx : x ∈ observe s l) : x.2 ∈ l := by
  induction l generalizing s with
  | nil => simp [observe] at hx
  | cons i rest ih =>
    simp only [observe, List.mem_cons] at hx
    rcases hx with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

private theorem builders_offset_fits (p : Preset) :
    buildersOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem fits_builders_off (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := builders_offset_fits a.preset; omega

private theorem fits_builders_cnt (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := builders_count_offset_fits a.preset; omega

private theorem fits_builder_balance (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {i : Nat} (hi : i < buildersCount m a) :
    Fits (builderAddr m a i + builderBalanceOffset) 8 := by
  unfold Fits at hpart ⊢
  unfold builderAddr builderBalanceOffset builderMemBytes at *
  omega

private theorem within_state_field_add (a : Args)
    (hfit : Fits a.state (beaconStateMinBytes a.preset))
    {off : Nat} (_hoff : off + 8 ≤ beaconStateMinBytes a.preset)
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset) (addr (a.state + off + j)) := by
  unfold Fits at hfit
  have hlt : a.state + off + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_builder_balance_add (m : Lantern.Reference.Memory) (a : Args)
    (hpart : Fits (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a))
    {i : Nat} (hi : i < buildersCount m a) (j : Nat) (hj : j < 8) :
    Within (a.state + buildersPartOffset m a) (builderMemBytes * buildersCount m a)
      (addr (builderAddr m a i + builderBalanceOffset + j)) := by
  unfold Fits at hpart
  unfold builderAddr builderBalanceOffset builderMemBytes at *
  have hlt : a.state + buildersPartOffset m a + 0x60 * i + 0x48 + j < 2 ^ 64 := by omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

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
  simp only [Value.imulPair, Value.sval, uval_q, hmk, hmc, hklt, hclt, Size.bits,
    Bool.false_eq_true, ↓reduceIte]
  have hmul : (k : Int) * (c : Int) = ((k * c : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hmul, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem readSize_q_eq_of_pointwise (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have hN : ∀ n, n ≤ 8 → ∀ p : Val,
      (∀ j < n, m1.read (p + BitVec.ofNat 64 j) = m2.read (p + BitVec.ofNat 64 j)) →
      m1.readN p n = m2.readN p n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn p hp
      simp only [Mem.readN]
      have h0 := hp 0 (by omega)
      rw [show p + BitVec.ofNat 64 0 = p from by bv_omega] at h0
      have hr := ih (by omega) (p + 1) fun j hj => by
        rw [show p + 1 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (j + 1) from by bv_omega]
        exact hp (j + 1) (by omega)
      rw [h0, hr]
  exact hN 8 (Nat.le_refl _) a h

private theorem readSize_q_of_holdsU64_val (mem : Mem) (q : Val) (v : Nat)
    (hfit : Fits q.toNat 8) (hv : HoldsU64 mem.read q.toNat v) :
    mem.readSize .q q = BitVec.ofNat 64 v := by
  have hq : q = addr q.toNat := BitVec.eq_of_toNat_eq (by simp [addr])
  have hNat := readSize_q_u64At mem mem.read q.toNat (fun _ => rfl) hfit
  rw [hq]
  apply BitVec.eq_of_toNat_eq
  rw [hNat, hv.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1]

private theorem readSize_q_of_agree (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hfit : Fits a 8) (h : ∀ j < 8, mem.read (addr (a + j)) = m (addr (a + j))) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  have h8 : ∀ j < 8, mem.read (addr a + BitVec.ofNat 64 j) = m (addr a + BitVec.ofNat 64 j) := by
    intro j hj
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
    exact h j hj
  have hr : mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At mem.read a) := by
    have hNat := readSize_q_u64At mem mem.read a (fun _ => rfl) hfit
    apply BitVec.eq_of_toNat_eq
    rw [hNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Helpers.Mem.u64At_lt mem.read a)]
  have hu : u64At mem.read a = u64At m a := by
    unfold u64At
    have hle : ∀ k, k ≤ 8 → ∀ b, (∀ j < k, mem.read (addr (b + j)) = m (addr (b + j))) →
        readLE mem.read b k = readLE m b k := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro hk b hb
        unfold readLE byteAt
        have h0 := hb 0 (by omega)
        rw [Nat.add_zero] at h0
        have hrest := ih (by omega) (b + 1) fun j hj => by
          rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hb (j + 1) (by omega)
        rw [h0, hrest]
    exact hle 8 (Nat.le_refl _) a fun j hj => by
      rw [← addr_add_nat a j (by unfold Fits at hfit; omega)]; exact h8 j hj
  rw [hr, hu]

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  unfold u64At
  have hle : ∀ k, k ≤ 8 → ∀ b, (∀ j < k, m1 (addr (b + j)) = m2 (addr (b + j))) →
      readLE m1 b k = readLE m2 b k := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk b hb
      unfold readLE byteAt
      have h0 := hb 0 (by omega)
      rw [Nat.add_zero] at h0
      have hrest := ih (by omega) (b + 1) fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hb (j + 1) (by omega)
      rw [h0, hrest]
  exact hle 8 (Nat.le_refl _) a h

private theorem readSize_eq_of_agree (m1 m2 : Mem) (p : Val)
    (h : ∀ j < 8, m1.read (p + BitVec.ofNat 64 j) = m2.read (p + BitVec.ofNat 64 j)) :
    m1.readSize .q p = m2.readSize .q p :=
  readSize_q_eq_of_pointwise m1 m2 p h

private theorem bytesLoaded_of_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hload : bytesLoaded bytes base mem)
    (hfit : Fits a 8) (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw; apply hdisj _ hw
    have hk64 : k.val < 2 ^ 64 := by have := hload.1; have := k.isLt; omega
    have hsub1 : base + BitVec.ofNat 64 k.val - base = BitVec.ofNat 64 k.val := by bv_omega
    rw [hsub1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    exact k.isLt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]; exact (hload.2 k).2

private theorem stack_slot_within_stack (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    {off : Nat} (hoff1 : off ≤ 112) (_hoff2 : 8 ≤ off + 8)
    {j : Nat} (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  unfold stack stackLow
  rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
  bv_omega

private theorem fits_stack_slot (rsp0 : Val)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    {off : Nat} (hoff : off ≤ 112) :
    Fits (rsp0 - BitVec.ofNat 64 off).toNat 8 ∧
    (rsp0 - BitVec.ofNat 64 off) = addr (rsp0 - BitVec.ofNat 64 off).toNat ∧
    (rsp0 - BitVec.ofNat 64 off).toNat = rsp0.toNat - off := by
  have hsub : (rsp0 - BitVec.ofNat 64 off).toNat = rsp0.toNat - off := by bv_omega
  refine ⟨?_, ?_, hsub⟩
  · unfold Fits; omega
  · apply BitVec.eq_of_toNat_eq; simp [addr]

/-! ### Instruction Step & Flag Lemmas -/

private theorem step_push_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.push .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r) ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_push_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Size.bytes, getReg_q]
  · simp [Size.bytes]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_pop_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) (hr : r ≠ .rsp) :
    let s' := X86.step ⟨.pop .q (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags = s.flags ∧
    s'.regs.get r = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ r → g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_pop_reg .q r (s := s) (len := len) (by simp [Live, hlive]) hr.symm
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Value.writeView_q]
  · simp [Size.bytes, regs_set_ne _ _ _ hr]
  · intro g hgr hgrsp
    simp [regs_set_ne _ _ _ hgr.symm, regs_set_ne _ _ _ hgrsp.symm]

private theorem step_sub_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_sub_reg_imm .q r v (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [Value.writeView_q, Flags.subResult, getReg_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_add_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q r false (.imm v) (s := s) (len := len) (by simp [Live, hlive]) rfl
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.add, Flags.fromResult]
  · simp [Cpu.getReg, Cpu.readOperand, Value.writeView_q, Flags.addResult]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_add_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.mem ea), len⟩ s
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags = Flags.add .q (s.regs.get r) rhs s.flags ∧
    s'.regs.get r = s.regs.get r + rhs ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_op .q r false (.mem ea) (s := s) (len := len) (by simp [Live, hlive]) hlock
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Flags.add, Flags.fromResult]
  · simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem]
  · simp [Cpu.getReg, Cpu.readOperand, Cpu.readMem, Value.writeView_q, Flags.addResult]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_add_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_add_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.add, Flags.fromResult]
  · simp [getReg_q, Value.writeView_q, Flags.addResult]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_sub_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_sub_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [getReg_q, Value.writeView_q, Flags.subResult]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_mov_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_mov_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.reg r) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_mov_mem_reg_q (s : Cpu) (ea : Ea) (r : GPR) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.mem ea) (.reg r), len⟩ s
    s'.ms = none ∧ s'.regs = s.regs ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.mem = s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.regs.get r) := by
  have h := step_mov_mem_reg .q ea r (s := s) (len := len) (by simp [Live, hlive]) hlock
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, by simp [getReg_q]⟩

private theorem step_mov_mem_imm_q (s : Cpu) (ea : Ea) (v : Val) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.mov .q (.mem ea) (.imm v), len⟩ s
    s'.ms = none ∧ s'.regs = s.regs ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.mem = s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) v := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.mov .q (.mem ea) (.imm v), len⟩ s =
      (s.writeMem .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) (Value.trunc .q v)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Cpu.readOperand, Cpu.writeOperand, Operand.isMem, wellFormed2, hlock]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, by simp [Cpu.setRip, Cpu.writeMem]⟩

private theorem step_mov_reg_imm_q (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = v ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .q r v (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_mov_reg_imm_d (s : Cpu) (r : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = Value.writeView .d (s.regs.get r) (Value.trunc .d v) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d r v (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_cmp_reg_mem_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.regs.get r) rhs s.flags := by
  have hwf : wellFormed2 (Operand.reg r) (Operand.mem ea) = true := rfl
  have heq : X86.step ⟨.bin .cmp .q (.reg r) (.mem ea), len⟩ s =
      { s with
        flags := Flags.sub .q (s.getReg .q r) (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
    simp [X86.step, Live, hlive, hlock, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, hwf]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [getReg_q]

private theorem step_cmp_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags = Flags.sub .q (s.regs.get r) (s.regs.get r') s.flags := by
  have h := step_cmp_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [getReg_q]

private theorem step_test_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .test .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags = Flags.logic .q (Value.trunc .q (s.regs.get r &&& s.regs.get r'))
      (s.oracle.bits s.oracle.cursor) s.flags := by
  have h := step_test_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.logic, Flags.fromResult]
  · simp [getReg_q]

private theorem step_xor_d_self (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  have hres : Value.writeView .d (s.regs.get r) (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)) = 0#64 := by
    rw [BitVec.xor_self]; simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.logic, Flags.fromResult]
  · change ((s.setFlags _).regs.set r (Value.writeView .d (s.regs.get r) _)).get r = 0#64
    rw [regs_set_same]; exact hres
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_imul_r9_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step iImul s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = (Value.imulPair .q (s.regs.get .rsi) (BitVec.ofNat 64 builderMemBytes)).1 ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .r9 (.reg .rsi) (some (BitVec.ofNat 64 builderMemBytes))
    (s := s) (len := 4) (by simp [Live, hlive]) (by decide) rfl
  dsimp [iImul]
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.mulFlags]
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_lea_q (s : Cpu) (r : GPR) (ea : Ea) (len : Nat)
    (hlive : s.ms = none) (hlock : ea.lock = false) (hseg : ea.seg = none) :
    let s' := X86.step ⟨.lea .q r ea, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧
    s'.regs.get r = ea.addr s (s.rip + BitVec.ofNat 64 len) ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_lea .q r ea (s := s) (len := len) (by simp [Live, hlive]) hlock
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Ea.addr, hseg]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_setae_rax (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step iSetae s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (if Cc.eval .ae s.flags then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_setcc_reg .ae .rax (s := s) (len := 3) (by simp [Live, hlive])
  dsimp [iSetae]
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [regs_set_same, hrax]
    cases Cc.eval .ae s.flags <;> decide
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have h := step_jcc c d (s := s) (len := len) (by simp [Live, hlive]) (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have h := step_jcc c d (s := s) (len := len) (by simp [Live, hlive]) (fun h => by simp [hev] at h)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_call_rel_q (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.call (.rel d), len⟩ s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 len) ∧
    s'.rip = (s.rip + BitVec.ofNat 64 len) + d ∧
    s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_call_rel d (s := s) (len := len) (by simp [Live, hlive]) hcan
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

private theorem step_ret_q (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step iRet s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags = s.flags ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step iRet s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setReg]
  · intro g hg; simp [Cpu.setReg, regs_set_ne _ _ _ (Ne.symm hg)]

private theorem cc_ne_test_self_q (v : Val) (b : Bool) (f : Flags) :
    Cc.eval .ne (Flags.logic .q (Value.trunc .q (v &&& v)) b f) = decide (v.toNat ≠ 0) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; simpa using h0
  · intro h h0; apply h; rw [h0]; rfl

private theorem cc_ae_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  have ha := a.isLt
  have hb := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem cc_b_of_sub_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]

private theorem cc_b_of_add_q (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q a b f) = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  simp [Cc.eval, Flags.add, Flags.addCF, uval_q]

/-! ### Fast BitVec & Stack-Slot Helpers (Zero-Context `bv_omega`) -/

private theorem bv_add_ofNat (b : Val) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by bv_omega

private theorem bv_add_ofNat_2 (b : Val) (x y z : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y + BitVec.ofNat 64 z = b + BitVec.ofNat 64 (x + y + z) := by bv_omega

private theorem bv_sub_sub_ofNat (r : Val) (x y : Nat) :
    (r - BitVec.ofNat 64 x) - BitVec.ofNat 64 y = r - BitVec.ofNat 64 (x + y) := by bv_omega

private theorem bv_sub_add_ofNat (r : Val) (x y : Nat) (h : y ≤ x) :
    (r - BitVec.ofNat 64 x) + BitVec.ofNat 64 y = r - BitVec.ofNat 64 (x - y) := by bv_omega

private theorem bv_sub_add_cancel_ofNat (r : Val) (x : Nat) :
    (r - BitVec.ofNat 64 x) + BitVec.ofNat 64 x = r := by bv_omega

private theorem bv_add_sub_cancel (r : Val) (x : Nat) :
    (r + BitVec.ofNat 64 x) - BitVec.ofNat 64 x = r := by bv_omega

private theorem bv_sub72_add_j (rsp0 : Val) (_h1 : 120 ≤ rsp0.toNat + 8) (_h2 : rsp0.toNat + 8 ≤ 2 ^ 64)
    (j : Nat) (hj : j < 8) :
    (rsp0 - 72#64 + BitVec.ofNat 64 j).toNat = (rsp0 - 72#64).toNat + j := by bv_omega

private theorem bv_rsp_sub_k_diff (rsp0 : Val) (_h1 : 120 ≤ rsp0.toNat + 8) (_h2 : rsp0.toNat + 8 ≤ 2 ^ 64)
    (k : Nat) (hk : k ≤ 112) :
    (rsp0 + 8 - (rsp0 - BitVec.ofNat 64 k)).toNat ≤ 120 := by bv_omega

private theorem writeView_d_trunc (old v : Val) :
    Value.writeView Size.d old (Value.trunc Size.d v) = Value.trunc Size.d v := by
  simp [Value.writeView, Value.trunc, Size.mask]; rw [BitVec.and_assoc, BitVec.and_self]

private theorem bv_add_sub_left_lt (b : Val) (k : Nat) (hk : k < 2 ^ 64) :
    ((b + BitVec.ofNat 64 k) - b).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem run_last_ret_ms_none {fetch : Cpu → Option Instr} {calleeBase : Val}
    (hfetch_bound : ∀ s i, fetch s = some i → (s.rip - calleeBase).toNat < 93) :
    ∀ {s f : Cpu} {tr : List (Val × Instr)},
      Run fetch s tr f → (hne : tr ≠ []) →
      (tr.map Prod.snd).getLast (by simp [hne]) = iRet →
      ¬((f.rip - calleeBase).toNat < 93) → f.ms = none
  | _, _, _, .nil _, hne, _, _ => absurd rfl hne
  | s, f, _, .step hlive hf hrest, _, hlast, hfrip => by
    cases hrest with
    | nil f =>
      simp only [List.map_cons, List.map_nil, List.getLast_singleton] at hlast
      subst hlast
      have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
      by_cases hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      · exact (step_ret_q s hlive hcan).1
      · exfalso
        have hf_eq : X86.step iRet s = s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)") := by
          simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan]
        have hrip_eq : (X86.step iRet s).rip = s.rip := by rw [hf_eq]; simp [Cpu.halt, hlive]
        rw [hrip_eq] at hfrip
        exact hfrip (hfetch_bound s iRet hf)
    | step hlive2 hf2 hrest2 =>
      exact run_last_ret_ms_none hfetch_bound (.step hlive2 hf2 hrest2) (by simp)
        (by simpa using hlast) hfrip

private theorem bv_sub_zero (r : Val) : r - BitVec.ofNat 64 0 = r := by bv_omega

private theorem stack_of_within_sub (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {off : Nat} (hoff1 : off ≤ 112) (_hoff2 : 8 ≤ off + 8)
    {p : Val} (hp : Within ((e.cpu.regs.get .rsp - BitVec.ofNat 64 off).toNat) 8 p) :
    stack e p := by
  unfold Within at hp
  have hsub : (e.cpu.regs.get .rsp - BitVec.ofNat 64 off).toNat = (e.cpu.regs.get .rsp).toNat - off := by
    have := hstackFits.1; have := hstackFits.2; bv_omega
  rw [hsub] at hp
  unfold stack stackLow
  rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
  have h1 : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 := hstackFits.1
  have h2 : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hstackFits.2
  bv_omega

private theorem stack_slot_read_eq (mem : Mem) (rsp0 : Val)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    (off : Nat) (hoff : off ≤ 112) (v : Val) :
    (mem.writeSize .q (rsp0 - BitVec.ofNat 64 off) v).readSize .q (rsp0 - BitVec.ofNat 64 off) = v := by
  have ⟨hf, ha, _⟩ := fits_stack_slot rsp0 hstackFits hoff
  rw [ha]
  change (mem.writeN (addr (rsp0 - BitVec.ofNat 64 off).toNat) v 8).readSize .q
    (addr (rsp0 - BitVec.ofNat 64 off).toNat) = v
  have hread := readSize_q_eq_ofNat_u64At
    (mem.writeN (addr (rsp0 - BitVec.ofNat 64 off).toNat) v 8)
    (mem.writeN (addr (rsp0 - BitVec.ofNat 64 off).toNat) v 8).read
    (rsp0 - BitVec.ofNat 64 off).toNat (fun _ => rfl) hf
  rw [hread]
  have hle := readLE_writeN mem (rsp0 - BitVec.ofNat 64 off).toNat 8 v hf (by omega)
  have hu : u64At (mem.writeN (addr (rsp0 - BitVec.ofNat 64 off).toNat) v 8).read
      (rsp0 - BitVec.ofNat 64 off).toNat = v.toNat := by
    unfold u64At
    rw [hle, show (256 : Nat) ^ 8 = 2 ^ 64 from by decide, Nat.mod_eq_of_lt v.isLt]
  rw [hu]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem stack_slot_read_unwritten (mem : Mem) (rsp0 : Val)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    (off1 off2 : Nat) (h1 : off1 ≤ 112) (h2 : off2 ≤ 112)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (v : Val) :
    (mem.writeSize .q (rsp0 - BitVec.ofNat 64 off2) v).readSize .q (rsp0 - BitVec.ofNat 64 off1) =
      mem.readSize .q (rsp0 - BitVec.ofNat 64 off1) := by
  apply readSize_eq_of_agree
  intro j hj
  have ⟨hf2, ha2, hsub2⟩ := fits_stack_slot rsp0 hstackFits h2
  have ⟨_, _, hsub1⟩ := fits_stack_slot rsp0 hstackFits h1
  rw [ha2]
  apply writeSize_q_unchanged _ _ _ hf2
  unfold Within
  have hsum : (rsp0 - BitVec.ofNat 64 off1 + BitVec.ofNat 64 j).toNat = rsp0.toNat - off1 + j := by
    have := hstackFits.1; have := hstackFits.2; bv_omega
  rw [hsum, hsub2]; omega

private theorem stack_slot_read_nonout (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hout_fit : Fits a.out 8) (mem : Mem) (v : Val)
    (off : Nat) (h1 : off ≤ 112) (h2 : 8 ≤ off + 8) :
    (mem.writeSize .q (addr a.out) v).readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) =
      mem.readSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) := by
  apply readSize_eq_of_agree
  intro j hj
  apply writeSize_q_unchanged _ _ _ hout_fit
  intro hw
  exact (hadm.stackApart _ (stack_slot_within_stack e m a hbound h1 h2 hj)).2.2 hw

private theorem stack_slot_write_agree (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (mem : Mem) (off : Nat) (hoff1 : off ≤ 112) (_hoff2 : 8 ≤ off + 8) (v q : Val)
    (hnstk : ¬stack e q) :
    (mem.writeSize .q (e.cpu.regs.get .rsp - BitVec.ofNat 64 off) v).read q = mem.read q := by
  have ⟨hf, ha, _⟩ := fits_stack_slot (e.cpu.regs.get .rsp) hstackFits hoff1
  rw [ha]; apply writeSize_q_unchanged _ _ _ hf
  intro hw; apply hnstk
  exact stack_of_within_sub e m a hbound hstackFits hoff1 _hoff2 hw

private theorem stack_slot_add_toNat_eq (rsp0 : Val)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64) :
    (rsp0 - 104#64 + 32#64 = rsp0 - 72#64) ∧
    ((rsp0 - 72#64).toNat % 8 = rsp0.toNat % 8) ∧
    ((rsp0 - 112#64).toNat % 16 = (rsp0.toNat % 16)) := by
  have h1 := hstackFits.1; have h2 := hstackFits.2
  refine ⟨by bv_omega, by bv_omega, by bv_omega⟩

/-! ### Epilogue Execution (Shared Across All Three Exit Blocks: `0x9d`, `0xb1`, `0xc5`) -/

private def epilogueInstrs : List Instr :=
  [iAddRsp, iPopR15, iPopR14, iPopR13, iPopR12, iPopRbp, iPopRbx, iRet]

private theorem epilogueInstrs_instrAt (p : Preset) (disp : Val) (off : Nat)
    (hoff : off = 0x9d ∨ off = 0xb1 ∨ off = 0xc5) :
    instrAt p disp off = some iAddRsp ∧
    instrAt p disp (off + 4) = some iPopR15 ∧
    instrAt p disp (off + 6) = some iPopR14 ∧
    instrAt p disp (off + 8) = some iPopR13 ∧
    instrAt p disp (off + 10) = some iPopR12 ∧
    instrAt p disp (off + 12) = some iPopRbp ∧
    instrAt p disp (off + 13) = some iPopRbx ∧
    instrAt p disp (off + 14) = some iRet ∧
    off + 15 ≤ 212 := by
  rcases hoff with rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

private def bytePCs (base : Val) (offsets : List Nat) : List Val :=
  offsets.map fun off => base + BitVec.ofNat 64 off

private def epiloguePCs (base : Val) (off : Nat) : List Val :=
  bytePCs base [off, off + 4, off + 6, off + 8, off + 10, off + 12, off + 13, off + 14]

private theorem epilogue_run
    (e : Contract.Env) (p : Preset) (disp calleeBase : Val)
    (hfetch : e.fetch = combinedFetch p disp e.base calleeBase)
    (s : Cpu) (off : Nat) (hoff : off = 0x9d ∨ off = 0xb1 ∨ off = 0xc5)
    (rsp0 : Val)
    (hload : bytesLoaded (linkedBytes p disp) e.base s.mem)
    (hlive : s.ms = none)
    (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hrsp : s.regs.get .rsp = rsp0 - 104#64)
    (hdf : s.flags.df = false)
    (hcanRet : canonical (s.mem.readSize .q rsp0) = true) :
    ∃ (f : Cpu) (tr : List (Val × Instr)),
      Run e.fetch s tr f ∧
      closes 0 tr = true ∧
      tr.map Prod.snd = epilogueInstrs ∧
      tr.length = 8 ∧
      f.ms = none ∧
      f.mem = s.mem ∧
      f.rip = s.mem.readSize .q rsp0 ∧
      f.regs.get .rsp = rsp0 + 8#64 ∧
      f.flags.df = false ∧
      f.regs.get .rax = s.regs.get .rax ∧
      f.regs.get .r15 = s.mem.readSize .q (rsp0 - 48#64) ∧
      f.regs.get .r14 = s.mem.readSize .q (rsp0 - 40#64) ∧
      f.regs.get .r13 = s.mem.readSize .q (rsp0 - 32#64) ∧
      f.regs.get .r12 = s.mem.readSize .q (rsp0 - 24#64) ∧
      f.regs.get .rbp = s.mem.readSize .q (rsp0 - 16#64) ∧
      f.regs.get .rbx = s.mem.readSize .q (rsp0 - 8#64) ∧
      (∀ g, g ∈ sysvCalleeSaved → g ≠ .r15 → g ≠ .r14 → g ≠ .r13 → g ≠ .r12 → g ≠ .rbp → g ≠ .rbx →
        f.regs.get g = s.regs.get g) ∧
      (∀ x ∈ observe s epilogueInstrs, isCall x.2 = false) ∧
      (∀ x ∈ observe s epilogueInstrs, ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k) ∧
      tr.map Prod.fst = epiloguePCs e.base off := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hfit⟩ := epilogueInstrs_instrAt p disp off hoff
  have hf0 : e.fetch s = some iAddRsp := by
    rw [hfetch]; exact fetch_caller_lift s off iAddRsp hload hrip hi0 (by dsimp; omega)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step iAddRsp s := ⟨_, rfl⟩
  have hst1 := step_add_reg_imm_q s .rsp 0x38#64 4 hlive; rw [← hs1_def] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df', hs1_rsp', hs1_other⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 (off + 4) := by
    rw [hs1_rip', hrip]; exact bv_add_ofNat e.base off 4
  have hs1_rsp : s1.regs.get .rsp = rsp0 - 48#64 := by
    rw [hs1_rsp', hrsp]; exact bv_sub_add_ofNat rsp0 104 0x38 (by decide)
  have hs1_load : bytesLoaded (linkedBytes p disp) e.base s1.mem := hs1_mem ▸ hload
  have hf1 : e.fetch s1 = some iPopR15 := by
    rw [hfetch]; exact fetch_caller_lift s1 (off + 4) iPopR15 hs1_load hs1_rip hi1 (by dsimp; omega)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step iPopR15 s1 := ⟨_, rfl⟩
  have hst2 := step_pop_reg_q s1 .r15 2 hs1_live (by decide); rw [← hs2_def] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip', hs2_flags, hs2_r15', hs2_rsp', hs2_other⟩ := hst2
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 (off + 6) := by
    rw [hs2_rip', hs1_rip]; exact bv_add_ofNat e.base (off + 4) 2
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 40#64 := by
    rw [hs2_rsp', hs1_rsp]; exact bv_sub_add_ofNat rsp0 48 8 (by decide)
  have hs2_load : bytesLoaded (linkedBytes p disp) e.base s2.mem := hs2_mem ▸ hs1_load
  have hf2 : e.fetch s2 = some iPopR14 := by
    rw [hfetch]; exact fetch_caller_lift s2 (off + 6) iPopR14 hs2_load hs2_rip hi2 (by dsimp; omega)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step iPopR14 s2 := ⟨_, rfl⟩
  have hst3 := step_pop_reg_q s2 .r14 2 hs2_live (by decide); rw [← hs3_def] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_flags, hs3_r14', hs3_rsp', hs3_other⟩ := hst3
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 (off + 8) := by
    rw [hs3_rip', hs2_rip]; exact bv_add_ofNat e.base (off + 6) 2
  have hs3_rsp : s3.regs.get .rsp = rsp0 - 32#64 := by
    rw [hs3_rsp', hs2_rsp]; exact bv_sub_add_ofNat rsp0 40 8 (by decide)
  have hs3_load : bytesLoaded (linkedBytes p disp) e.base s3.mem := hs3_mem ▸ hs2_load
  have hf3 : e.fetch s3 = some iPopR13 := by
    rw [hfetch]; exact fetch_caller_lift s3 (off + 8) iPopR13 hs3_load hs3_rip hi3 (by dsimp; omega)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step iPopR13 s3 := ⟨_, rfl⟩
  have hst4 := step_pop_reg_q s3 .r13 2 hs3_live (by decide); rw [← hs4_def] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_flags, hs4_r13', hs4_rsp', hs4_other⟩ := hst4
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 (off + 10) := by
    rw [hs4_rip', hs3_rip]; exact bv_add_ofNat e.base (off + 8) 2
  have hs4_rsp : s4.regs.get .rsp = rsp0 - 24#64 := by
    rw [hs4_rsp', hs3_rsp]; exact bv_sub_add_ofNat rsp0 32 8 (by decide)
  have hs4_load : bytesLoaded (linkedBytes p disp) e.base s4.mem := hs4_mem ▸ hs3_load
  have hf4 : e.fetch s4 = some iPopR12 := by
    rw [hfetch]; exact fetch_caller_lift s4 (off + 10) iPopR12 hs4_load hs4_rip hi4 (by dsimp; omega)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step iPopR12 s4 := ⟨_, rfl⟩
  have hst5 := step_pop_reg_q s4 .r12 2 hs4_live (by decide); rw [← hs5_def] at hst5
  obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_flags, hs5_r12', hs5_rsp', hs5_other⟩ := hst5
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 (off + 12) := by
    rw [hs5_rip', hs4_rip]; exact bv_add_ofNat e.base (off + 10) 2
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 16#64 := by
    rw [hs5_rsp', hs4_rsp]; exact bv_sub_add_ofNat rsp0 24 8 (by decide)
  have hs5_load : bytesLoaded (linkedBytes p disp) e.base s5.mem := hs5_mem ▸ hs4_load
  have hf5 : e.fetch s5 = some iPopRbp := by
    rw [hfetch]; exact fetch_caller_lift s5 (off + 12) iPopRbp hs5_load hs5_rip hi5 (by dsimp; omega)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step iPopRbp s5 := ⟨_, rfl⟩
  have hst6 := step_pop_reg_q s5 .rbp 1 hs5_live (by decide); rw [← hs6_def] at hst6
  obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_flags, hs6_rbp', hs6_rsp', hs6_other⟩ := hst6
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 (off + 13) := by
    rw [hs6_rip', hs5_rip]; exact bv_add_ofNat e.base (off + 12) 1
  have hs6_rsp : s6.regs.get .rsp = rsp0 - 8#64 := by
    rw [hs6_rsp', hs5_rsp]; exact bv_sub_add_ofNat rsp0 16 8 (by decide)
  have hs6_load : bytesLoaded (linkedBytes p disp) e.base s6.mem := hs6_mem ▸ hs5_load
  have hf6 : e.fetch s6 = some iPopRbx := by
    rw [hfetch]; exact fetch_caller_lift s6 (off + 13) iPopRbx hs6_load hs6_rip hi6 (by dsimp; omega)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = X86.step iPopRbx s6 := ⟨_, rfl⟩
  have hst7 := step_pop_reg_q s6 .rbx 1 hs6_live (by decide); rw [← hs7_def] at hst7
  obtain ⟨hs7_live, hs7_mem, hs7_rip', hs7_flags, hs7_rbx', hs7_rsp', hs7_other⟩ := hst7
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 (off + 14) := by
    rw [hs7_rip', hs6_rip]; exact bv_add_ofNat e.base (off + 13) 1
  have hs7_rsp : s7.regs.get .rsp = rsp0 := by
    rw [hs7_rsp', hs6_rsp]; exact bv_sub_add_cancel_ofNat rsp0 8
  have hs7_load : bytesLoaded (linkedBytes p disp) e.base s7.mem := hs7_mem ▸ hs6_load
  have hs7_mem_eq : s7.mem = s.mem := by rw [hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
  have hs7_can : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
    rw [hs7_mem_eq, hs7_rsp]; exact hcanRet
  have hf7 : e.fetch s7 = some iRet := by
    rw [hfetch]; exact fetch_caller_lift s7 (off + 14) iRet hs7_load hs7_rip hi7 (by dsimp; omega)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = X86.step iRet s7 := ⟨_, rfl⟩
  have hst8 := step_ret_q s7 hs7_live hs7_can; rw [← hs8_def] at hst8
  obtain ⟨hs8_live, hs8_mem, hs8_rip', hs8_flags, hs8_rsp', hs8_other⟩ := hst8
  let tr : List (Val × Instr) :=
    [(s.rip, iAddRsp), (s1.rip, iPopR15), (s2.rip, iPopR14), (s3.rip, iPopR13),
     (s4.rip, iPopR12), (s5.rip, iPopRbp), (s6.rip, iPopRbx), (s7.rip, iRet)]
  have hrun : Run e.fetch s tr s8 :=
    run_step_opaque hlive hf0 hs1_def (run_step_opaque hs1_live hf1 hs2_def
      (run_step_opaque hs2_live hf2 hs3_def (run_step_opaque hs3_live hf3 hs4_def
        (run_step_opaque hs4_live hf4 hs5_def (run_step_opaque hs5_live hf5 hs6_def
          (run_step_opaque hs6_live hf6 hs7_def (run_step_opaque hs7_live hf7 hs8_def (.nil s8))))))))
  have hcl : closes 0 tr = true := by simp [tr, closes, isReturn, isCall]
  have hobs_epi : observe s epilogueInstrs =
      [(s, iAddRsp), (s1, iPopR15), (s2, iPopR14), (s3, iPopR13),
       (s4, iPopR12), (s5, iPopRbp), (s6, iPopRbx), (s7, iRet)] := by
    simp [epilogueInstrs, observe, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, ← hs5_def, ← hs6_def, ← hs7_def]
  refine ⟨s8, tr, hrun, hcl, rfl, rfl, hs8_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs8_mem, hs7_mem_eq]
  · rw [hs8_rip', hs7_mem_eq, hs7_rsp]
  · rw [hs8_rsp', hs7_rsp]
  · rw [hs8_flags, hs7_flags, hs6_flags, hs5_flags, hs4_flags, hs3_flags, hs2_flags, hs1_df', hdf]
  · rw [hs8_other .rax (by decide), hs7_other .rax (by decide) (by decide),
        hs6_other .rax (by decide) (by decide), hs5_other .rax (by decide) (by decide),
        hs4_other .rax (by decide) (by decide), hs3_other .rax (by decide) (by decide),
        hs2_other .rax (by decide) (by decide), hs1_other .rax (by decide)]
  · rw [hs8_other .r15 (by decide), hs7_other .r15 (by decide) (by decide),
        hs6_other .r15 (by decide) (by decide), hs5_other .r15 (by decide) (by decide),
        hs4_other .r15 (by decide) (by decide), hs3_other .r15 (by decide) (by decide),
        hs2_r15', hs1_mem, hs1_rsp]
  · rw [hs8_other .r14 (by decide), hs7_other .r14 (by decide) (by decide),
        hs6_other .r14 (by decide) (by decide), hs5_other .r14 (by decide) (by decide),
        hs4_other .r14 (by decide) (by decide), hs3_r14', hs2_mem, hs1_mem, hs2_rsp]
  · rw [hs8_other .r13 (by decide), hs7_other .r13 (by decide) (by decide),
        hs6_other .r13 (by decide) (by decide), hs5_other .r13 (by decide) (by decide),
        hs4_r13', hs3_mem, hs2_mem, hs1_mem, hs3_rsp]
  · rw [hs8_other .r12 (by decide), hs7_other .r12 (by decide) (by decide),
        hs6_other .r12 (by decide) (by decide), hs5_r12', hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs4_rsp]
  · rw [hs8_other .rbp (by decide), hs7_other .rbp (by decide) (by decide),
        hs6_rbp', hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs5_rsp]
  · rw [hs8_other .rbx (by decide), hs7_rbx', hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs6_rsp]
  · intro g hgs hr15 hr14 hr13 hr12 hrbp hrbx
    have hgrsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hgs
    rw [hs8_other g hgrsp, hs7_other g hrbx hgrsp, hs6_other g hrbp hgrsp,
        hs5_other g hr12 hgrsp, hs4_other g hr13 hgrsp, hs3_other g hr14 hgrsp,
        hs2_other g hr15 hgrsp, hs1_other g hgrsp]
  · intro x hx
    have hmem : x.2 ∈ epilogueInstrs := observe_mem_snd hx
    simp only [epilogueInstrs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> (rw [h]; rfl)
  · intro x hx
    rw [hobs_epi] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨104, by decide, hrsp⟩
    · exact ⟨48, by decide, hs1_rsp⟩
    · exact ⟨40, by decide, hs2_rsp⟩
    · exact ⟨32, by decide, hs3_rsp⟩
    · exact ⟨24, by decide, hs4_rsp⟩
    · exact ⟨16, by decide, hs5_rsp⟩
    · exact ⟨8, by decide, hs6_rsp⟩
    · exact ⟨0, by decide, by rw [hs7_rsp, bv_sub_zero]⟩
  · simp only [tr, List.map_cons, List.map_nil, hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip,
      hs5_rip, hs6_rip, hs7_rip, epiloguePCs, bytePCs]

private theorem addr_eq_of_within_range {base n : Nat} (hfit : Fits base n)
    {j : Nat} (hj : j < n) :
    addr (base + j) = addr base + BitVec.ofNat 64 j := by
  have hlt : base + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simpa [addr] using (addr_add_nat base j hlt).symm

private theorem dataBytes_eq_nil_of_stack (e : Contract.Env) (b : Bool) (obs : List (Cpu × Instr))
    (hstack : ∀ x ∈ obs, ∀ da ∈ accessOf x.2 x.1, ∀ q ∈ da.addresses, stack e q) :
    dataBytes e b obs = [] := by
  unfold dataBytes accessList
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hq
  rcases hq with ⟨da, ⟨⟨x, hx, hda⟩, _⟩, hq_addr⟩
  have hst : stack e q := hstack x hx da hda q hq_addr
  simp [hst]

private theorem dataBytes_filter_accessList (e : Contract.Env) (b : Bool) (obs : List (Cpu × Instr)) :
    dataBytes e b obs =
      (((accessList obs).filter (·.write == b)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := rfl

private theorem epilogue_dataBytes_nil (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hbound : e.bound = spec.stackBound .x86_64 m a) (s : Cpu) (rsp0 : Val)
    (hobs : ∀ x ∈ observe s epilogueInstrs, ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k)
    (hrsp0 : rsp0 = e.cpu.regs.get .rsp) (b : Bool) :
    dataBytes e b (observe s epilogueInstrs) = [] := by
  apply dataBytes_eq_nil_of_stack
  intro x hx da hda q hq
  obtain ⟨k, hk, hxrsp⟩ := hobs x hx
  have hmem : x.2 ∈ epilogueInstrs := observe_mem_snd hx
  simp only [epilogueInstrs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hd : da.addresses = (List.range da.bytes).map fun j => da.address + BitVec.ofNat 64 j := rfl
  rw [hd, List.mem_map] at hq
  rcases hq with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj
  rcases hmem with hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm] at hda
  · simp [accessOf, dataAccesses, operandAccess] at hda
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj
  · simp [accessOf, dataAccesses] at hda
    subst hda; rw [hxrsp, hrsp0]
    exact stack_slot_within_stack e m a hbound (by omega) (by omega) hj

private theorem bytesLoaded_caller_of_agree
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textSize = (presetBytes a.preset).size)
    (disp : Val) (hload0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem)
    (mem : Mem) (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → mem.read q = m q) :
    bytesLoaded (linkedBytes a.preset disp) e.base mem := by
  refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
  have hcd : code e (e.base + BitVec.ofNat 64 k.val) := by
    unfold code; rw [htext, presetBytes_size]
    have hk : k.val < 212 := by simpa [linkedBytes_size] using k.isLt
    have hk64 : k.val < 2 ^ 64 := by omega
    have hsub : e.base + BitVec.ofNat 64 k.val - e.base = BitVec.ofNat 64 k.val := by bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hk
  have hns : ¬stack e (e.base + BitVec.ofNat 64 k.val) := fun hst =>
    (hadm.stackApart _ hst).1 hcd
  have hno : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := fun hwo =>
    (hadm.dataApart _ hwo) hcd
  rw [hagree _ hns hno, ← hadm.memory _]
  exact (hload0.2 k).2

private theorem bytesLoaded_callee_of_agree
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (calleeBase : Val)
    (hcauth : ∀ q, (q - calleeBase).toNat < (cBytes a.preset).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hload0 : bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem)
    (mem : Mem) (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → mem.read q = m q) :
    bytesLoaded (cBytes a.preset) calleeBase mem := by
  refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
  have hsub : (calleeBase + BitVec.ofNat 64 k.val - calleeBase).toNat < (cBytes a.preset).size := by
    have hklt := k.isLt
    have hk64 : k.val < 2 ^ 64 := by have := hload0.1; omega
    have hsub1 : calleeBase + BitVec.ofNat 64 k.val - calleeBase = BitVec.ofNat 64 k.val := by bv_omega
    rw [hsub1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hklt
  have hnw := (hcauth _ hsub).2.2
  have hns : ¬stack e (calleeBase + BitVec.ofNat 64 k.val) := fun hst =>
    hnw (hadm.stackPerm _ hst).2
  have hno : ¬Within a.out 8 (calleeBase + BitVec.ofNat 64 k.val) := fun hwo =>
    hnw (hadm.writePerm _ hwo).2
  rw [hagree _ hns hno, ← hadm.memory _]
  exact (hload0.2 k).2


private theorem apart_not_both {a n b m : Nat} (hap : Apart a n b m) {p : Val}
    (ha : Within a n p) (hb : Within b m p) : False := by
  unfold Apart at hap; unfold Within at ha hb; omega

private theorem within_out_of_within_range {a : Nat} (hfit : Fits a 8) {j : Nat} (hj : j < 8) :
    Within a 8 (addr (a + j)) := by
  rw [addr_eq_of_within_range hfit hj]; exact within_of_add hfit hj

private theorem pushed6_agree_and_slots
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hout_fit : Fits a.out 8)
    (m0 m1 m2 m3 m4 m5 m6 m12 : Mem)
    (v8 v16 v24 v32 v40 v48 : Val)
    (hm1 : m1 = m0.writeSize .q (e.cpu.regs.get .rsp - 8#64) v8)
    (hm2 : m2 = m1.writeSize .q (e.cpu.regs.get .rsp - 16#64) v16)
    (hm3 : m3 = m2.writeSize .q (e.cpu.regs.get .rsp - 24#64) v24)
    (hm4 : m4 = m3.writeSize .q (e.cpu.regs.get .rsp - 32#64) v32)
    (hm5 : m5 = m4.writeSize .q (e.cpu.regs.get .rsp - 40#64) v40)
    (hm6 : m6 = m5.writeSize .q (e.cpu.regs.get .rsp - 48#64) v48)
    (hm12 : m12 = m6.writeSize .q (addr a.out) 0#64)
    (hm0 : ∀ q, m0.read q = m q) :
    (∀ q, ¬stack e q → ¬Within a.out 8 q → m12.read q = m q) ∧
    m12.readSize .q (e.cpu.regs.get .rsp) = m0.readSize .q (e.cpu.regs.get .rsp) ∧
    m12.readSize .q (e.cpu.regs.get .rsp - 8#64) = v8 ∧
    m12.readSize .q (e.cpu.regs.get .rsp - 16#64) = v16 ∧
    m12.readSize .q (e.cpu.regs.get .rsp - 24#64) = v24 ∧
    m12.readSize .q (e.cpu.regs.get .rsp - 32#64) = v32 ∧
    m12.readSize .q (e.cpu.regs.get .rsp - 40#64) = v40 ∧
    m12.readSize .q (e.cpu.regs.get .rsp - 48#64) = v48 := by
  let rsp0 := e.cpu.regs.get .rsp
  have hnw := stack_slot_write_agree e m a hbound hstackFits
  have hnonout := stack_slot_read_nonout e m a hadm hbound hout_fit
  have hread_eq := fun mem off hoff v => stack_slot_read_eq mem rsp0 hstackFits off hoff v
  have hunw := fun mem off1 off2 h1 h2 hd v => stack_slot_read_unwritten mem rsp0 hstackFits off1 off2 h1 h2 hd v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hns hno
    rw [hm12, writeSize_q_unchanged _ _ _ hout_fit _ hno,
        hm6, hnw m5 48 (by decide) (by decide) v48 q hns,
        hm5, hnw m4 40 (by decide) (by decide) v40 q hns,
        hm4, hnw m3 32 (by decide) (by decide) v32 q hns,
        hm3, hnw m2 24 (by decide) (by decide) v24 q hns,
        hm2, hnw m1 16 (by decide) (by decide) v16 q hns,
        hm1, hnw m0 8 (by decide) (by decide) v8 q hns, hm0 q]
  · rw [hm12, ← bv_sub_zero (e.cpu.regs.get .rsp), hnonout m6 0#64 0 (by decide) (by decide),
        hm6, hunw m5 0 48 (by decide) (by decide) (Or.inl (by decide)) v48,
        hm5, hunw m4 0 40 (by decide) (by decide) (Or.inl (by decide)) v40,
        hm4, hunw m3 0 32 (by decide) (by decide) (Or.inl (by decide)) v32,
        hm3, hunw m2 0 24 (by decide) (by decide) (Or.inl (by decide)) v24,
        hm2, hunw m1 0 16 (by decide) (by decide) (Or.inl (by decide)) v16,
        hm1, hunw m0 0 8 (by decide) (by decide) (Or.inl (by decide)) v8, bv_sub_zero]
  · rw [hm12, hnonout m6 0#64 8 (by decide) (by decide),
        hm6, hunw m5 8 48 (by decide) (by decide) (Or.inl (by decide)) v48,
        hm5, hunw m4 8 40 (by decide) (by decide) (Or.inl (by decide)) v40,
        hm4, hunw m3 8 32 (by decide) (by decide) (Or.inl (by decide)) v32,
        hm3, hunw m2 8 24 (by decide) (by decide) (Or.inl (by decide)) v24,
        hm2, hunw m1 8 16 (by decide) (by decide) (Or.inl (by decide)) v16,
        hm1, hread_eq m0 8 (by decide) v8]
  · rw [hm12, hnonout m6 0#64 16 (by decide) (by decide),
        hm6, hunw m5 16 48 (by decide) (by decide) (Or.inl (by decide)) v48,
        hm5, hunw m4 16 40 (by decide) (by decide) (Or.inl (by decide)) v40,
        hm4, hunw m3 16 32 (by decide) (by decide) (Or.inl (by decide)) v32,
        hm3, hunw m2 16 24 (by decide) (by decide) (Or.inl (by decide)) v24,
        hm2, hread_eq m1 16 (by decide) v16]
  · rw [hm12, hnonout m6 0#64 24 (by decide) (by decide),
        hm6, hunw m5 24 48 (by decide) (by decide) (Or.inl (by decide)) v48,
        hm5, hunw m4 24 40 (by decide) (by decide) (Or.inl (by decide)) v40,
        hm4, hunw m3 24 32 (by decide) (by decide) (Or.inl (by decide)) v32,
        hm3, hread_eq m2 24 (by decide) v24]
  · rw [hm12, hnonout m6 0#64 32 (by decide) (by decide),
        hm6, hunw m5 32 48 (by decide) (by decide) (Or.inl (by decide)) v48,
        hm5, hunw m4 32 40 (by decide) (by decide) (Or.inl (by decide)) v40,
        hm4, hread_eq m3 32 (by decide) v32]
  · rw [hm12, hnonout m6 0#64 40 (by decide) (by decide),
        hm6, hunw m5 40 48 (by decide) (by decide) (Or.inl (by decide)) v48,
        hm5, hread_eq m4 40 (by decide) v40]
  · rw [hm12, hnonout m6 0#64 48 (by decide) (by decide),
        hm6, hread_eq m5 48 (by decide) v48]

private theorem holdsU64_zero_of_zero_bytes (mem : Lantern.Reference.Memory) (a : Nat)
    (hb : ∀ j < 8, mem (addr (a + j)) = 0#8) :
    HoldsU64 mem a 0 := by
  refine ⟨by decide, ?_⟩
  unfold u64At
  have hzero : ∀ k, k ≤ 8 → ∀ b,
      (∀ j < k, mem (addr (b + j)) = 0#8) →
      readLE mem b k = 0 := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk b hkb
      unfold readLE byteAt
      have h0 := hkb 0 (by omega); rw [Nat.add_zero] at h0
      have hr := ih (by omega) (b + 1) fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hkb (j + 1) (by omega)
      rw [h0, hr]; rfl
  exact hzero 8 (Nat.le_refl _) a hb

private theorem holdsU64_zero_of_write_zero (mem : Mem) (a : Nat) (hfit : Fits a 8) :
    (∀ j < 8, (mem.writeSize .q (addr a) 0#64).read (addr (a + j)) = 0#8) ∧
    HoldsU64 (mem.writeSize .q (addr a) 0#64).read a 0 := by
  have hb : ∀ j < 8, (mem.writeSize .q (addr a) 0#64).read (addr (a + j)) = 0#8 := by
    intro j hj
    change (mem.writeN (addr a) 0#64 8).read (addr (a + j)) = 0#8
    rw [writeN_read_inside mem 0#64 8 a (by unfold Fits at hfit; omega) j hj]
    simp
  exact ⟨hb, holdsU64_zero_of_zero_bytes _ a hb⟩

/-! ### Prologue (`0x00 .. 0x2d`) -/

private def prologuePrefixInstrs (p : Preset) : List Instr :=
  [iPushRbx, iPushRbp, iPushR12, iPushR13, iPushR14, iPushR15, iSubRsp,
   iMovRbxRdi, iMovRbpRsi, iMovR12Rdx, iMovR13Rcx, iZeroOut, iLdIdx, iCmpCnt p, iJae1]

private def prologuePCs (base : Val) : List Val :=
  bytePCs base [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 34, 38, 45]

private def ExtraArgRegs (before after : Cpu) : Prop :=
  ∀ r : GPR, r = .rcx ∨ r = .r8 → after.regs.get r = before.regs.get r

private theorem ExtraArgRegs.trans {before mid after : Cpu}
    (left : ExtraArgRegs before mid) (right : ExtraArgRegs mid after) : ExtraArgRegs before after :=
  fun r hr => (right r hr).trans (left r hr)

private theorem prologue_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hcp : HasCalleePreset e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ (sPost : Cpu) (trPre : List (Val × Instr)),
      Run e.fetch e.cpu trPre sPost ∧
      trPre.map Prod.snd = prologuePrefixInstrs a.preset ∧
      trPre.length = 15 ∧
      (∀ p ∈ trPre, isReturn p.2 = false ∧ isCall p.2 = false) ∧
      sPost.ms = none ∧
      sPost.flags.df = false ∧
      sPost.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      sPost.regs.get .rdi = addr a.state ∧
      sPost.regs.get .rbx = addr a.state ∧
      sPost.regs.get .rbp = addr a.builderIndex ∧
      sPost.regs.get .r12 = addr a.bidAmount ∧
      sPost.regs.get .r13 = addr a.out ∧
      sPost.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      sPost.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q) ∧
      (∀ j < 8, sPost.mem.read (addr (a.out + j)) = 0#8) ∧
      HoldsU64 sPost.mem.read a.out 0 ∧
      dataBytes e false (observe e.cpu (prologuePrefixInstrs a.preset)) =
        ((([⟨false, addr a.builderIndex, 8⟩,
            ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩].filter
              (·.write == false)).flatMap DataAccess.addresses).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe e.cpu (prologuePrefixInstrs a.preset)) =
        ((([⟨true, addr a.out, 8⟩].filter (·.write == true)).flatMap DataAccess.addresses).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      calls e (observe e.cpu (prologuePrefixInstrs a.preset)) = [] ∧
      (∀ x ∈ observe e.cpu (prologuePrefixInstrs a.preset),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      (buildersCount m a ≤ builderIndexVal m a → sPost.rip = e.base + 0xc0#64) ∧
      (builderIndexVal m a < buildersCount m a → sPost.rip = e.base + 0x33#64) ∧
      trPre.map Prod.fst = prologuePCs e.base ∧ ExtraArgRegs e.cpu sPost := by
  rcases hent with ⟨_hsa, hsfit, _hboff_al, _hboff_ge, _hbpart, _hwoff_al, _hwoff_ge, _hwpart,
    _hbidx_al, hbidx_fit, _hbid_al, _hbid_fit, _hout_al, hout_fit, hout_state, _hout_bpart, _hout_wpart,
    hout_bidx, _hout_bid⟩
  rcases hcp with ⟨htext, hentry, _hvalid, calleeBase, _hdisp_se, _hcan_cb, _hfit_cb,
    _hcname, _hcauth, _hdisjCode, hfetch, hloaded⟩
  let disp := calleeBase - (e.base + 0x51#64)
  have hloadPair : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hload0 := hloadPair.1
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by simpa [hentry] using hadm.pc
  have hrdi0 : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, CanBuilderCoverBid.argsList, sysvArgRegs, addr] using
      hadm.argValues 0 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.builderIndex := by
    simpa [argsList, CanBuilderCoverBid.argsList, sysvArgRegs, addr] using
      hadm.argValues 1 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.bidAmount := by
    simpa [argsList, CanBuilderCoverBid.argsList, sysvArgRegs, addr] using
      hadm.argValues 2 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hrcx0 : e.cpu.regs.get .rcx = addr a.out := by
    simpa [argsList, CanBuilderCoverBid.argsList, sysvArgRegs, addr] using
      hadm.argValues 3 (by simp [argsList, CanBuilderCoverBid.argsList])
  have hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  let rsp0 := e.cpu.regs.get .rsp
  have hpush_load : ∀ (mem : Mem) (off : Nat) (v : Val), off ≤ 112 → 8 ≤ off + 8 →
      bytesLoaded (linkedBytes a.preset disp) e.base mem →
      bytesLoaded (linkedBytes a.preset disp) e.base (mem.writeSize .q (rsp0 - BitVec.ofNat 64 off) v) := by
    intro mem off v hoff1 hoff2 hlm
    have ⟨hfit_s, haddr_s, _⟩ := fits_stack_slot rsp0 hstackFits hoff1
    rw [haddr_s]
    refine bytesLoaded_of_writeSize_q hlm hfit_s fun p hp hc => ?_
    have hst : stack e p := stack_of_within_sub e m a hbound hstackFits hoff1 hoff2 hp
    have hcd : code e p := by
      unfold code; rw [htext, presetBytes_size]
      have hk : (p - e.base).toNat < 212 := by simpa [linkedBytes_size] using hc
      exact hk
    exact (hadm.stackApart p hst).1 hcd
  have hf0 : e.fetch e.cpu = some iPushRbx := by
    rw [hfetch]; exact fetch_caller_lift e.cpu 0 iPushRbx hload0 hrip0 rfl (by decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step iPushRbx e.cpu := ⟨_, rfl⟩
  have hst1 := step_push_reg_q e.cpu .rbx 1 hadm.live; rw [← hs1_def] at hst1
  obtain ⟨hs1_live, hs1_rip', hs1_flags, hs1_mem', hs1_rsp', hs1_other⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 1 := by rw [hs1_rip', hrip0]; exact bv_add_ofNat e.base 0 1
  have hs1_rsp : s1.regs.get .rsp = rsp0 - 8#64 := hs1_rsp'
  have hs1_load : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem := by
    rw [hs1_mem']; exact hpush_load e.cpu.mem 8 _ (by decide) (by decide) hload0
  have hf1 : e.fetch s1 = some iPushRbp := by
    rw [hfetch]; exact fetch_caller_lift s1 1 iPushRbp hs1_load hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step iPushRbp s1 := ⟨_, rfl⟩
  have hst2 := step_push_reg_q s1 .rbp 1 hs1_live; rw [← hs2_def] at hst2
  obtain ⟨hs2_live, hs2_rip', hs2_flags, hs2_mem', hs2_rsp', hs2_other⟩ := hst2
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 2 := by rw [hs2_rip', hs1_rip]; exact bv_add_ofNat e.base 1 1
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 16#64 := by
    rw [hs2_rsp', hs1_rsp]; exact bv_sub_sub_ofNat rsp0 8 8
  have hs2_mem_eq : s2.mem = s1.mem.writeSize .q (rsp0 - 16#64) (s1.regs.get .rbp) := by
    rw [hs2_mem', hs1_rsp, bv_sub_sub_ofNat rsp0 8 8]
  have hs2_load : bytesLoaded (linkedBytes a.preset disp) e.base s2.mem := by
    rw [hs2_mem_eq]; exact hpush_load s1.mem 16 _ (by decide) (by decide) hs1_load
  have hf2 : e.fetch s2 = some iPushR12 := by
    rw [hfetch]; exact fetch_caller_lift s2 2 iPushR12 hs2_load hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step iPushR12 s2 := ⟨_, rfl⟩
  have hst3 := step_push_reg_q s2 .r12 2 hs2_live; rw [← hs3_def] at hst3
  obtain ⟨hs3_live, hs3_rip', hs3_flags, hs3_mem', hs3_rsp', hs3_other⟩ := hst3
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 4 := by rw [hs3_rip', hs2_rip]; exact bv_add_ofNat e.base 2 2
  have hs3_rsp : s3.regs.get .rsp = rsp0 - 24#64 := by
    rw [hs3_rsp', hs2_rsp]; exact bv_sub_sub_ofNat rsp0 16 8
  have hs3_mem_eq : s3.mem = s2.mem.writeSize .q (rsp0 - 24#64) (s2.regs.get .r12) := by
    rw [hs3_mem', hs2_rsp, bv_sub_sub_ofNat rsp0 16 8]
  have hs3_load : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem := by
    rw [hs3_mem_eq]; exact hpush_load s2.mem 24 _ (by decide) (by decide) hs2_load
  have hf3 : e.fetch s3 = some iPushR13 := by
    rw [hfetch]; exact fetch_caller_lift s3 4 iPushR13 hs3_load hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step iPushR13 s3 := ⟨_, rfl⟩
  have hst4 := step_push_reg_q s3 .r13 2 hs3_live; rw [← hs4_def] at hst4
  obtain ⟨hs4_live, hs4_rip', hs4_flags, hs4_mem', hs4_rsp', hs4_other⟩ := hst4
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 6 := by rw [hs4_rip', hs3_rip]; exact bv_add_ofNat e.base 4 2
  have hs4_rsp : s4.regs.get .rsp = rsp0 - 32#64 := by
    rw [hs4_rsp', hs3_rsp]; exact bv_sub_sub_ofNat rsp0 24 8
  have hs4_mem_eq : s4.mem = s3.mem.writeSize .q (rsp0 - 32#64) (s3.regs.get .r13) := by
    rw [hs4_mem', hs3_rsp, bv_sub_sub_ofNat rsp0 24 8]
  have hs4_load : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem := by
    rw [hs4_mem_eq]; exact hpush_load s3.mem 32 _ (by decide) (by decide) hs3_load
  have hf4 : e.fetch s4 = some iPushR14 := by
    rw [hfetch]; exact fetch_caller_lift s4 6 iPushR14 hs4_load hs4_rip rfl (by decide)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step iPushR14 s4 := ⟨_, rfl⟩
  have hst5 := step_push_reg_q s4 .r14 2 hs4_live; rw [← hs5_def] at hst5
  obtain ⟨hs5_live, hs5_rip', hs5_flags, hs5_mem', hs5_rsp', hs5_other⟩ := hst5
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 8 := by rw [hs5_rip', hs4_rip]; exact bv_add_ofNat e.base 6 2
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 40#64 := by
    rw [hs5_rsp', hs4_rsp]; exact bv_sub_sub_ofNat rsp0 32 8
  have hs5_mem_eq : s5.mem = s4.mem.writeSize .q (rsp0 - 40#64) (s4.regs.get .r14) := by
    rw [hs5_mem', hs4_rsp, bv_sub_sub_ofNat rsp0 32 8]
  have hs5_load : bytesLoaded (linkedBytes a.preset disp) e.base s5.mem := by
    rw [hs5_mem_eq]; exact hpush_load s4.mem 40 _ (by decide) (by decide) hs4_load
  have hf5 : e.fetch s5 = some iPushR15 := by
    rw [hfetch]; exact fetch_caller_lift s5 8 iPushR15 hs5_load hs5_rip rfl (by decide)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step iPushR15 s5 := ⟨_, rfl⟩
  have hst6 := step_push_reg_q s5 .r15 2 hs5_live; rw [← hs6_def] at hst6
  obtain ⟨hs6_live, hs6_rip', hs6_flags, hs6_mem', hs6_rsp', hs6_other⟩ := hst6
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 10 := by rw [hs6_rip', hs5_rip]; exact bv_add_ofNat e.base 8 2
  have hs6_rsp : s6.regs.get .rsp = rsp0 - 48#64 := by
    rw [hs6_rsp', hs5_rsp]; exact bv_sub_sub_ofNat rsp0 40 8
  have hs6_mem_eq : s6.mem = s5.mem.writeSize .q (rsp0 - 48#64) (s5.regs.get .r15) := by
    rw [hs6_mem', hs5_rsp, bv_sub_sub_ofNat rsp0 40 8]
  have hs6_load : bytesLoaded (linkedBytes a.preset disp) e.base s6.mem := by
    rw [hs6_mem_eq]; exact hpush_load s5.mem 48 _ (by decide) (by decide) hs5_load
  have hf6 : e.fetch s6 = some iSubRsp := by
    rw [hfetch]; exact fetch_caller_lift s6 10 iSubRsp hs6_load hs6_rip rfl (by decide)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = X86.step iSubRsp s6 := ⟨_, rfl⟩
  have hst7 := step_sub_reg_imm_q s6 .rsp 0x38#64 4 hs6_live; rw [← hs7_def] at hst7
  obtain ⟨hs7_live, hs7_mem, hs7_rip', hs7_df', hs7_rsp', hs7_other⟩ := hst7
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 14 := by rw [hs7_rip', hs6_rip]; exact bv_add_ofNat e.base 10 4
  have hs7_rsp : s7.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs7_rsp', hs6_rsp]; exact bv_sub_sub_ofNat rsp0 48 0x38
  have hs7_load : bytesLoaded (linkedBytes a.preset disp) e.base s7.mem := hs7_mem ▸ hs6_load
  have hs7_df : s7.flags.df = false := by
    rw [hs7_df', hs6_flags, hs5_flags, hs4_flags, hs3_flags, hs2_flags, hs1_flags, hadm.direction]
  have hs7_regs_arg : ∀ g, g ≠ .rsp → s7.regs.get g = e.cpu.regs.get g := by
    intro g hg
    rw [hs7_other g hg, hs6_other g hg, hs5_other g hg, hs4_other g hg,
        hs3_other g hg, hs2_other g hg, hs1_other g hg]
  have hf7 : e.fetch s7 = some iMovRbxRdi := by
    rw [hfetch]; exact fetch_caller_lift s7 14 iMovRbxRdi hs7_load hs7_rip rfl (by decide)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = X86.step iMovRbxRdi s7 := ⟨_, rfl⟩
  have hst8 := step_mov_reg_reg_q s7 .rbx .rdi 3 hs7_live; rw [← hs8_def] at hst8
  obtain ⟨hs8_live, hs8_mem, hs8_rip', hs8_flags, hs8_rbx', hs8_other⟩ := hst8
  have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 17 := by rw [hs8_rip', hs7_rip]; exact bv_add_ofNat e.base 14 3
  have hs8_rbx : s8.regs.get .rbx = addr a.state := by rw [hs8_rbx', hs7_regs_arg .rdi (by decide), hrdi0]
  have hs8_load : bytesLoaded (linkedBytes a.preset disp) e.base s8.mem := hs8_mem ▸ hs7_load
  have hf8 : e.fetch s8 = some iMovRbpRsi := by
    rw [hfetch]; exact fetch_caller_lift s8 17 iMovRbpRsi hs8_load hs8_rip rfl (by decide)
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = X86.step iMovRbpRsi s8 := ⟨_, rfl⟩
  have hst9 := step_mov_reg_reg_q s8 .rbp .rsi 3 hs8_live; rw [← hs9_def] at hst9
  obtain ⟨hs9_live, hs9_mem, hs9_rip', hs9_flags, hs9_rbp', hs9_other⟩ := hst9
  have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 20 := by rw [hs9_rip', hs8_rip]; exact bv_add_ofNat e.base 17 3
  have hs9_rbp : s9.regs.get .rbp = addr a.builderIndex := by
    rw [hs9_rbp', hs8_other .rsi (by decide), hs7_regs_arg .rsi (by decide), hrsi0]
  have hs9_load : bytesLoaded (linkedBytes a.preset disp) e.base s9.mem := hs9_mem ▸ hs8_load
  have hf9 : e.fetch s9 = some iMovR12Rdx := by
    rw [hfetch]; exact fetch_caller_lift s9 20 iMovR12Rdx hs9_load hs9_rip rfl (by decide)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = X86.step iMovR12Rdx s9 := ⟨_, rfl⟩
  have hst10 := step_mov_reg_reg_q s9 .r12 .rdx 3 hs9_live; rw [← hs10_def] at hst10
  obtain ⟨hs10_live, hs10_mem, hs10_rip', hs10_flags, hs10_r12', hs10_other⟩ := hst10
  have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 23 := by rw [hs10_rip', hs9_rip]; exact bv_add_ofNat e.base 20 3
  have hs10_r12 : s10.regs.get .r12 = addr a.bidAmount := by
    rw [hs10_r12', hs9_other .rdx (by decide), hs8_other .rdx (by decide), hs7_regs_arg .rdx (by decide), hrdx0]
  have hs10_load : bytesLoaded (linkedBytes a.preset disp) e.base s10.mem := hs10_mem ▸ hs9_load
  have hf10 : e.fetch s10 = some iMovR13Rcx := by
    rw [hfetch]; exact fetch_caller_lift s10 23 iMovR13Rcx hs10_load hs10_rip rfl (by decide)
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = X86.step iMovR13Rcx s10 := ⟨_, rfl⟩
  have hst11 := step_mov_reg_reg_q s10 .r13 .rcx 3 hs10_live; rw [← hs11_def] at hst11
  obtain ⟨hs11_live, hs11_mem, hs11_rip', hs11_flags, hs11_r13', hs11_other⟩ := hst11
  have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 26 := by rw [hs11_rip', hs10_rip]; exact bv_add_ofNat e.base 23 3
  have hs11_r13 : s11.regs.get .r13 = addr a.out := by
    rw [hs11_r13', hs10_other .rcx (by decide), hs9_other .rcx (by decide), hs8_other .rcx (by decide),
        hs7_regs_arg .rcx (by decide), hrcx0]
  have hs11_load : bytesLoaded (linkedBytes a.preset disp) e.base s11.mem := hs11_mem ▸ hs10_load
  have hs11_rsp : s11.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs11_other .rsp (by decide), hs10_other .rsp (by decide), hs9_other .rsp (by decide),
        hs8_other .rsp (by decide), hs7_rsp]
  have hs11_rbx : s11.regs.get .rbx = addr a.state := by
    rw [hs11_other .rbx (by decide), hs10_other .rbx (by decide), hs9_other .rbx (by decide), hs8_rbx]
  have hs11_rbp : s11.regs.get .rbp = addr a.builderIndex := by
    rw [hs11_other .rbp (by decide), hs10_other .rbp (by decide), hs9_rbp]
  have hs11_r12 : s11.regs.get .r12 = addr a.bidAmount := by
    rw [hs11_other .r12 (by decide), hs10_r12]
  have hs11_mem_eq : s11.mem = s6.mem := by rw [hs11_mem, hs10_mem, hs9_mem, hs8_mem, hs7_mem]
  have hs11_df : s11.flags.df = false := by
    rw [hs11_flags, hs10_flags, hs9_flags, hs8_flags, hs7_df]
  have hf11 : e.fetch s11 = some iZeroOut := by
    rw [hfetch]; exact fetch_caller_lift s11 26 iZeroOut hs11_load hs11_rip rfl (by decide)
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = X86.step iZeroOut s11 := ⟨_, rfl⟩
  have hst12 := step_mov_mem_imm_q s11 { base := some .r13 } 0#64 8 hs11_live rfl; rw [← hs12_def] at hst12
  obtain ⟨hs12_live, hs12_regs, hs12_rip', hs12_flags, hs12_mem'⟩ := hst12
  have hs12_rip : s12.rip = e.base + BitVec.ofNat 64 34 := by rw [hs12_rip', hs11_rip]; exact bv_add_ofNat e.base 26 8
  have hea11 : ({ base := some .r13 } : Ea).addr s11 (s11.rip + 8#64) = addr a.out := by
    unfold Ea.addr Ea.offset; simp [hs11_r13]
  have hs12_mem_eq : s12.mem = s11.mem.writeSize .q (addr a.out) 0#64 := by rw [hs12_mem', hea11]
  have hs12_load : bytesLoaded (linkedBytes a.preset disp) e.base s12.mem := by
    rw [hs12_mem_eq]
    refine bytesLoaded_of_writeSize_q hs11_load hout_fit fun q hq hc => ?_
    have hcd : code e q := by
      unfold code; rw [htext, presetBytes_size]
      have hk : (q - e.base).toNat < 212 := by simpa [linkedBytes_size] using hc
      exact hk
    exact (hadm.dataApart q hq) hcd
  have h6slots := pushed6_agree_and_slots e m a hadm hbound hstackFits hout_fit
    e.cpu.mem s1.mem s2.mem s3.mem s4.mem s5.mem s6.mem s12.mem
    (e.cpu.regs.get .rbx) (s1.regs.get .rbp) (s2.regs.get .r12)
    (s3.regs.get .r13) (s4.regs.get .r14) (s5.regs.get .r15)
    hs1_mem' hs2_mem_eq hs3_mem_eq hs4_mem_eq hs5_mem_eq hs6_mem_eq
    (by rw [hs12_mem_eq, hs11_mem_eq]) hadm.memory
  obtain ⟨hs12_agree, hs12_ret, hs12_rbx_slot, hs12_rbp_slot', hs12_r12_slot',
    hs12_r13_slot', hs12_r14_slot', hs12_r15_slot'⟩ := h6slots
  have hs12_rbp_slot : s12.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hs12_rbp_slot', hs1_other .rbp (by decide)]
  have hs12_r12_slot : s12.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hs12_r12_slot', hs2_other .r12 (by decide), hs1_other .r12 (by decide)]
  have hs12_r13_slot : s12.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hs12_r13_slot', hs3_other .r13 (by decide), hs2_other .r13 (by decide), hs1_other .r13 (by decide)]
  have hs12_r14_slot : s12.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hs12_r14_slot', hs4_other .r14 (by decide), hs3_other .r14 (by decide),
        hs2_other .r14 (by decide), hs1_other .r14 (by decide)]
  have hs12_r15_slot : s12.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15 := by
    rw [hs12_r15_slot', hs5_other .r15 (by decide), hs4_other .r15 (by decide),
        hs3_other .r15 (by decide), hs2_other .r15 (by decide), hs1_other .r15 (by decide)]
  have ⟨hs12_out0_bytes, hs12_out0⟩ :
      (∀ j < 8, s12.mem.read (addr (a.out + j)) = 0#8) ∧ HoldsU64 s12.mem.read a.out 0 := by
    have h0 := holdsU64_zero_of_write_zero s11.mem a.out hout_fit
    rwa [← hs12_mem_eq] at h0
  have hf12 : e.fetch s12 = some iLdIdx := by
    rw [hfetch]; exact fetch_caller_lift s12 34 iLdIdx hs12_load hs12_rip rfl (by decide)
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = X86.step iLdIdx s12 := ⟨_, rfl⟩
  have hst13 := step_mov_reg_mem_q s12 .rsi { base := some .rbp } 4 hs12_live rfl; rw [← hs13_def] at hst13
  obtain ⟨hs13_live, hs13_mem, hs13_rip', hs13_flags, hs13_rsi', hs13_other⟩ := hst13
  have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 38 := by rw [hs13_rip', hs12_rip]; exact bv_add_ofNat e.base 34 4
  have hea12 : ({ base := some .rbp } : Ea).addr s12 (s12.rip + 4#64) = addr a.builderIndex := by
    unfold Ea.addr Ea.offset; simp [hs12_regs, hs11_rbp]
  have hs13_rsi : s13.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs13_rsi', hea12]
    exact readSize_q_of_agree s12.mem m a.builderIndex hbidx_fit fun j hj => by
      have hw := within_out_of_within_range hbidx_fit hj
      exact hs12_agree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
        (fun hwo => apart_not_both hout_bidx hwo hw)
  have hs13_load : bytesLoaded (linkedBytes a.preset disp) e.base s13.mem := hs13_mem ▸ hs12_load
  have hf13 : e.fetch s13 = some (iCmpCnt a.preset) := by
    rw [hfetch]; exact fetch_caller_lift s13 38 (iCmpCnt a.preset) hs13_load hs13_rip rfl (by dsimp [iCmpCnt]; decide)
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = X86.step (iCmpCnt a.preset) s13 := ⟨_, rfl⟩
  have hst14 := step_cmp_reg_mem_q s13 .rsi { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) }
      7 hs13_live rfl
  rw [← hs14_def] at hst14
  obtain ⟨hs14_live, hs14_mem, hs14_regs, hs14_rip', hs14_df', hs14_flags⟩ := hst14
  have hs14_rip : s14.rip = e.base + BitVec.ofNat 64 45 := by rw [hs14_rip', hs13_rip]; exact bv_add_ofNat e.base 38 7
  have hs13_rdi : s13.regs.get .rdi = addr a.state := by
    rw [hs13_other .rdi (by decide), hs12_regs, hs11_other .rdi (by decide),
        hs10_other .rdi (by decide), hs9_other .rdi (by decide),
        hs8_other .rdi (by decide), hs7_regs_arg .rdi (by decide), hrdi0]
  have hea13 : ({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr
      s13 (s13.rip + 7#64) = addr (a.state + buildersCountOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hs13_rdi]
    have hlt : a.state + buildersCountOffset a.preset < 2 ^ 64 := by
      unfold Fits at hsfit; have := builders_count_offset_fits a.preset; omega
    simpa [addr] using addr_add_nat a.state (buildersCountOffset a.preset) hlt
  have hread_cnt : s13.mem.readSize .q (({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr
      s13 (s13.rip + 7#64)) = BitVec.ofNat 64 (buildersCount m a) := by
    rw [hea13]
    exact readSize_q_of_agree s13.mem m (a.state + buildersCountOffset a.preset)
      (fits_builders_cnt a hsfit) fun j hj => by
        rw [hs13_mem]
        have hw := within_state_field_add a hsfit (builders_count_offset_fits a.preset) j hj
        exact hs12_agree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inl hw))
          (fun hwo => apart_not_both hout_state hwo hw)
  have hs14_load : bytesLoaded (linkedBytes a.preset disp) e.base s14.mem := hs14_mem ▸ hs13_load
  have hf14 : e.fetch s14 = some iJae1 := by
    rw [hfetch]; exact fetch_caller_lift s14 45 iJae1 hs14_load hs14_rip rfl (by decide)
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = X86.step iJae1 s14 := ⟨_, rfl⟩
  have hcc_jae1 : Cc.eval .ae s14.flags = decide (buildersCount m a ≤ builderIndexVal m a) := by
    rw [hs14_flags, cc_ae_of_sub_q, hs13_rsi, hread_cnt]
    have h1 : builderIndexVal m a < 2 ^ 64 := Helpers.Mem.u64At_lt m _
    have h2 : buildersCount m a < 2 ^ 64 := Helpers.Mem.u64At_lt m _
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hcan_c0 : canonical (s14.rip + 6#64 + 0x8d#64) = true := by
    have hrip_c0 : s14.rip + 6#64 + 0x8d#64 = e.base + BitVec.ofNat 64 0xc0 := by
      rw [hs14_rip]; exact bv_add_ofNat_2 e.base 45 6 0x8d
    rw [hrip_c0]
    exact bytesLoaded_canonical_at hs14_load 0xc0 (by rw [linkedBytes_size]; decide)
  have hs15_branch : s15.ms = none ∧ s15.mem = s14.mem ∧ s15.regs = s14.regs ∧ s15.flags = s14.flags ∧
      (buildersCount m a ≤ builderIndexVal m a → s15.rip = e.base + 0xc0#64) ∧
      (builderIndexVal m a < buildersCount m a → s15.rip = e.base + 0x33#64) := by
    by_cases hge : buildersCount m a ≤ builderIndexVal m a
    · have hev : Cc.eval .ae s14.flags = true := by simp [hcc_jae1, hge]
      have hst15 := step_jcc_taken .ae 0x8d#64 6 s14 hs14_live hev hcan_c0
      rw [← hs15_def] at hst15
      obtain ⟨hl, hm, hr, hfl, hrg⟩ := hst15
      refine ⟨hl, hm, hrg, hfl, fun _ => ?_, fun hlt => by omega⟩
      rw [hr, hs14_rip]; exact bv_add_ofNat_2 e.base 45 6 0x8d
    · have hev : Cc.eval .ae s14.flags = false := by simp [hcc_jae1, hge]
      have hst15 := step_jcc_fall .ae 0x8d#64 6 s14 hs14_live hev
      rw [← hs15_def] at hst15
      obtain ⟨hl, hm, hr, hfl, hrg⟩ := hst15
      refine ⟨hl, hm, hrg, hfl, fun hge' => by omega, fun _ => ?_⟩
      rw [hr, hs14_rip]; exact bv_add_ofNat e.base 45 6
  let tr : List (Val × Instr) :=
    [(e.cpu.rip, iPushRbx), (s1.rip, iPushRbp), (s2.rip, iPushR12), (s3.rip, iPushR13),
     (s4.rip, iPushR14), (s5.rip, iPushR15), (s6.rip, iSubRsp),
     (s7.rip, iMovRbxRdi), (s8.rip, iMovRbpRsi), (s9.rip, iMovR12Rdx), (s10.rip, iMovR13Rcx),
     (s11.rip, iZeroOut), (s12.rip, iLdIdx), (s13.rip, iCmpCnt a.preset), (s14.rip, iJae1)]
  have hrun : Run e.fetch e.cpu tr s15 :=
    run_step_opaque hadm.live hf0 hs1_def (run_step_opaque hs1_live hf1 hs2_def
      (run_step_opaque hs2_live hf2 hs3_def (run_step_opaque hs3_live hf3 hs4_def
        (run_step_opaque hs4_live hf4 hs5_def (run_step_opaque hs5_live hf5 hs6_def
          (run_step_opaque hs6_live hf6 hs7_def (run_step_opaque hs7_live hf7 hs8_def
            (run_step_opaque hs8_live hf8 hs9_def (run_step_opaque hs9_live hf9 hs10_def
              (run_step_opaque hs10_live hf10 hs11_def (run_step_opaque hs11_live hf11 hs12_def
                (run_step_opaque hs12_live hf12 hs13_def (run_step_opaque hs13_live hf13 hs14_def
                  (run_step_opaque hs14_live hf14 hs15_def (.nil s15)))))))))))))))
  have hnon_rc : ∀ p ∈ tr, isReturn p.2 = false ∧ isCall p.2 = false := by
    intro p hp
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      (rw [hm]; exact ⟨rfl, rfl⟩)
  have hs15_mem_eq : s15.mem = s12.mem := by rw [hs15_branch.2.1, hs14_mem, hs13_mem]
  have hs15_regs_eq : s15.regs = s13.regs := by rw [hs15_branch.2.2.1, hs14_regs]
  have hobs_pre :
      observe e.cpu (prologuePrefixInstrs a.preset) =
        [(e.cpu, iPushRbx), (s1, iPushRbp), (s2, iPushR12), (s3, iPushR13),
         (s4, iPushR14), (s5, iPushR15), (s6, iSubRsp),
         (s7, iMovRbxRdi), (s8, iMovRbpRsi), (s9, iMovR12Rdx), (s10, iMovR13Rcx),
         (s11, iZeroOut), (s12, iLdIdx), (s13, iCmpCnt a.preset), (s14, iJae1)] := by
    simp [prologuePrefixInstrs, observe, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def,
      ← hs5_def, ← hs6_def, ← hs7_def, ← hs8_def, ← hs9_def, ← hs10_def, ← hs11_def,
      ← hs12_def, ← hs13_def, ← hs14_def]
  have hacc11 : accessOf iZeroOut s11 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess]; exact hea11
  have hacc12 : accessOf iLdIdx s12 = [⟨false, addr a.builderIndex, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess]; exact hea12
  have hacc13 : accessOf (iCmpCnt a.preset) s13 = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess]; exact hea13
  have hpushes_nil : ∀ b, dataBytes e b [(e.cpu, iPushRbx), (s1, iPushRbp), (s2, iPushR12),
      (s3, iPushR13), (s4, iPushR14), (s5, iPushR15), (s6, iSubRsp),
      (s7, iMovRbxRdi), (s8, iMovRbpRsi), (s9, iMovR12Rdx), (s10, iMovR13Rcx)] = [] := by
    intro b
    apply dataBytes_eq_nil_of_stack
    intro x hx da hda q hq
    have hd : da.addresses = (List.range da.bytes).map fun j => da.address + BitVec.ofNat 64 j := rfl
    rw [hd, List.mem_map] at hq
    rcases hq with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [accessOf, dataAccesses] at hda; subst hda
      exact stack_slot_within_stack e m a hbound (by decide) (by decide) hj
    · simp [accessOf, dataAccesses] at hda; subst hda
      rw [hs1_rsp, bv_sub_sub_ofNat rsp0 8 8]
      exact stack_slot_within_stack e m a hbound (by decide) (by decide) hj
    · simp [accessOf, dataAccesses] at hda; subst hda
      rw [hs2_rsp, bv_sub_sub_ofNat rsp0 16 8]
      exact stack_slot_within_stack e m a hbound (by decide) (by decide) hj
    · simp [accessOf, dataAccesses] at hda; subst hda
      rw [hs3_rsp, bv_sub_sub_ofNat rsp0 24 8]
      exact stack_slot_within_stack e m a hbound (by decide) (by decide) hj
    · simp [accessOf, dataAccesses] at hda; subst hda
      rw [hs4_rsp, bv_sub_sub_ofNat rsp0 32 8]
      exact stack_slot_within_stack e m a hbound (by decide) (by decide) hj
    · simp [accessOf, dataAccesses] at hda; subst hda
      rw [hs5_rsp, bv_sub_sub_ofNat rsp0 40 8]
      exact stack_slot_within_stack e m a hbound (by decide) (by decide) hj
    · simp [accessOf, dataAccesses, operandAccess] at hda
    · simp [accessOf, dataAccesses, operandAccess] at hda
    · simp [accessOf, dataAccesses, operandAccess] at hda
    · simp [accessOf, dataAccesses, operandAccess] at hda
    · simp [accessOf, dataAccesses, operandAccess] at hda
  have hsplit : [(e.cpu, iPushRbx), (s1, iPushRbp), (s2, iPushR12), (s3, iPushR13),
      (s4, iPushR14), (s5, iPushR15), (s6, iSubRsp), (s7, iMovRbxRdi), (s8, iMovRbpRsi),
      (s9, iMovR12Rdx), (s10, iMovR13Rcx), (s11, iZeroOut), (s12, iLdIdx),
      (s13, iCmpCnt a.preset), (s14, iJae1)] =
    [(e.cpu, iPushRbx), (s1, iPushRbp), (s2, iPushR12), (s3, iPushR13),
     (s4, iPushR14), (s5, iPushR15), (s6, iSubRsp), (s7, iMovRbxRdi), (s8, iMovRbpRsi),
     (s9, iMovR12Rdx), (s10, iMovR13Rcx)] ++
    [(s11, iZeroOut), (s12, iLdIdx), (s13, iCmpCnt a.preset), (s14, iJae1)] := rfl
  have hacc_tail : accessList [(s11, iZeroOut), (s12, iLdIdx), (s13, iCmpCnt a.preset), (s14, iJae1)] =
      [⟨true, addr a.out, 8⟩, ⟨false, addr a.builderIndex, 8⟩,
       ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc11, hacc12, hacc13, show accessOf iJae1 s14 = [] from by simp [accessOf, dataAccesses]]
    rfl
  have hreads_pre : dataBytes e false (observe e.cpu (prologuePrefixInstrs a.preset)) =
      ((([⟨false, addr a.builderIndex, 8⟩,
          ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩].filter
            (·.write == false)).flatMap DataAccess.addresses).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [hobs_pre, hsplit, dataBytes_append, hpushes_nil false, List.nil_append,
        dataBytes_filter_accessList, hacc_tail]
    rfl
  have hwrites_pre : dataBytes e true (observe e.cpu (prologuePrefixInstrs a.preset)) =
      ((([⟨true, addr a.out, 8⟩].filter (·.write == true)).flatMap DataAccess.addresses).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [hobs_pre, hsplit, dataBytes_append, hpushes_nil true, List.nil_append,
        dataBytes_filter_accessList, hacc_tail]
    rfl
  have hcalls_pre : calls e (observe e.cpu (prologuePrefixInstrs a.preset)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    have hmem : x.2 ∈ prologuePrefixInstrs a.preset := observe_mem_snd hx
    simp only [prologuePrefixInstrs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      (rw [hm]; rfl)
  have hobs_rsp : ∀ x ∈ observe e.cpu (prologuePrefixInstrs a.preset),
      ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k := by
    intro x hx
    rw [hobs_pre] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by rw [bv_sub_zero]⟩
    · exact ⟨8, by decide, hs1_rsp⟩
    · exact ⟨16, by decide, hs2_rsp⟩
    · exact ⟨24, by decide, hs3_rsp⟩
    · exact ⟨32, by decide, hs4_rsp⟩
    · exact ⟨40, by decide, hs5_rsp⟩
    · exact ⟨48, by decide, hs6_rsp⟩
    · exact ⟨104, by decide, hs7_rsp⟩
    · exact ⟨104, by decide, by rw [hs8_other .rsp (by decide), hs7_rsp]⟩
    · exact ⟨104, by decide, by rw [hs9_other .rsp (by decide), hs8_other .rsp (by decide), hs7_rsp]⟩
    · exact ⟨104, by decide, by rw [hs10_other .rsp (by decide), hs9_other .rsp (by decide), hs8_other .rsp (by decide), hs7_rsp]⟩
    · exact ⟨104, by decide, hs11_rsp⟩
    · exact ⟨104, by decide, by rw [hs12_regs, hs11_rsp]⟩
    · exact ⟨104, by decide, by rw [hs13_other .rsp (by decide), hs12_regs, hs11_rsp]⟩
    · exact ⟨104, by decide, by rw [hs14_regs, hs13_other .rsp (by decide), hs12_regs, hs11_rsp]⟩
  refine ⟨s15, tr, hrun, rfl, rfl, hnon_rc, hs15_branch.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hreads_pre, hwrites_pre, hcalls_pre, hobs_rsp,
    hs15_branch.2.2.2.2.1, hs15_branch.2.2.2.2.2, ?_, ?_⟩
  · rw [hs15_branch.2.2.2.1, hs14_df', hs13_flags, hs12_flags, hs11_df]
  · rw [hs15_regs_eq, hs13_other .rsp (by decide), hs12_regs, hs11_rsp]
  · rw [hs15_regs_eq, hs13_rdi]
  · rw [hs15_regs_eq, hs13_other .rbx (by decide), hs12_regs, hs11_rbx]
  · rw [hs15_regs_eq, hs13_other .rbp (by decide), hs12_regs, hs11_rbp]
  · rw [hs15_regs_eq, hs13_other .r12 (by decide), hs12_regs, hs11_r12]
  · rw [hs15_regs_eq, hs13_other .r13 (by decide), hs12_regs, hs11_r13]
  · rw [hs15_regs_eq, hs13_rsi]
  · rw [hs15_mem_eq]; exact hs12_ret
  · rw [hs15_mem_eq]; exact hs12_rbx_slot
  · rw [hs15_mem_eq]; exact hs12_rbp_slot
  · rw [hs15_mem_eq]; exact hs12_r12_slot
  · rw [hs15_mem_eq]; exact hs12_r13_slot
  · rw [hs15_mem_eq]; exact hs12_r14_slot
  · rw [hs15_mem_eq]; exact hs12_r15_slot
  · intro q hns hno; rw [hs15_mem_eq]; exact hs12_agree q hns hno
  · intro j hj; rw [hs15_mem_eq]; exact hs12_out0_bytes j hj
  · rw [hs15_mem_eq]; exact hs12_out0
  · simp only [tr, List.map_cons, List.map_nil, prologuePCs, bytePCs, hrip0,
      hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip, hs8_rip,
      hs9_rip, hs10_rip, hs11_rip, hs12_rip, hs13_rip, hs14_rip]

  · intro r hr
    rcases hr with rfl | rfl <;> rw [hs15_regs_eq, hs13_other _ (by decide), hs12_regs,
      hs11_other _ (by decide), hs10_other _ (by decide), hs9_other _ (by decide),
      hs8_other _ (by decide), hs7_regs_arg _ (by decide)]

/-! ### Precall & Callee Invocation (`0x33 .. 0x51`) -/

private theorem callee_variant_match (e : Contract.Env) (p : Preset)
    (htext : e.textSize = (cBytes p).size)
    (hfetch : e.fetch = fetchAt (cBytes p) (cInstrAt p) e.base)
    (hload : e.loaded = bytesLoaded (cBytes p) e.base)
    (hentry : e.entryOffset = 0)
    (hvalid : e.valid = True) :
    Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.VariantMatch e p := by
  cases p
  · refine ⟨⟨none, .mainnet, some .gloas, 0⟩, by decide, rfl, ?_⟩
    exact ⟨htext, hfetch, hload, hentry, hvalid⟩
  · refine ⟨⟨none, .minimal, some .gloas, 1⟩, by decide, rfl, ?_⟩
    exact ⟨htext, hfetch, hload, hentry, hvalid⟩

private theorem callee_fix_env (e : Contract.Env) (p : Preset)
    (htext : e.textSize = (cBytes p).size)
    (hfetch : e.fetch = fetchAt (cBytes p) (cInstrAt p) e.base)
    (hload : e.loaded = bytesLoaded (cBytes p) e.base)
    (hentry : e.entryOffset = 0)
    (hvalid : e.valid = True) :
    Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.fixEnv e := by
  obtain ⟨v, hv, _, himg⟩ := callee_variant_match e p htext hfetch hload hentry hvalid
  exact ⟨v, hv, himg⟩

private theorem callee_stack_helpers (rsp0 : Val)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64) :
    ((rsp0 - 104#64) - 8#64 = rsp0 - 112#64) ∧
    ((rsp0 - 104#64) + 32#64 = rsp0 - 72#64) ∧
    ((rsp0 - 112#64) + 8#64 = rsp0 - 104#64) ∧
    (8 ≤ (rsp0 - 112#64).toNat + 8 ∧ (rsp0 - 112#64).toNat + 8 ≤ 2 ^ 64) ∧
    (rsp0.toNat % 16 = 8 → (rsp0 - 112#64).toNat % 16 = 8) ∧
    (rsp0.toNat % 16 = 8 → (rsp0 - 72#64).toNat % 8 = 0) ∧
    (∀ j < 8, ¬Within (rsp0 - 72#64).toNat 8 ((rsp0 - 112#64) + BitVec.ofNat 64 j)) ∧
    (∀ q, (q - (rsp0 - 112#64 + 8#64 - 8#64)).toNat < 8 →
      (q - (rsp0 + 8#64 - 120#64)).toNat < 120) ∧
    (∀ q, Within (rsp0 - 72#64).toNat 8 q → (q - (rsp0 + 8#64 - 120#64)).toNat < 120) ∧
    (∀ j < 8, ((rsp0 - 112#64 + BitVec.ofNat 64 j) - (rsp0 + 8#64 - 120#64)).toNat < 120) := by
  have h1 := hstackFits.1; have h2 := hstackFits.2
  refine ⟨by bv_omega, by bv_omega, by bv_omega, ⟨by bv_omega, by bv_omega⟩,
    fun h => by bv_omega, fun h => by bv_omega, fun j hj hw => by unfold Within at hw; bv_omega,
    fun q hq => by bv_omega, fun q hq => by unfold Within at hq; bv_omega, fun j hj => by bv_omega⟩

private theorem bv_disp_target (base disp cb : Val) (hdisp : disp = cb - (base + 0x51#64)) :
    (base + 0x4c#64) + 5#64 + disp = cb ∧ (base + 0x4c#64) + 5#64 = base + 0x51#64 := by
  subst hdisp; exact ⟨by bv_omega, by bv_omega⟩

private theorem bv_reconstruct_add {p b : Val} {n : Nat} (_hn : n < 2 ^ 64)
    (_hlt : (p - b).toNat < n) :
    p = b + BitVec.ofNat 64 (p - b).toNat := by
  have h1 : BitVec.ofNat 64 (p - b).toNat = p - b := BitVec.eq_of_toNat_eq (by simp)
  rw [h1, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem saved_slots_preserved_after_callee
    (rsp0 : Val)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    (fcMem sCMem : Mem)
    (hunch : ∀ p, ¬Within (rsp0 - 72#64).toNat 8 p →
      ¬((p - (rsp0 - 112#64 + 8#64 - 8#64)).toNat < 8) → fcMem.read p = sCMem.read p) :
    fcMem.readSize .q rsp0 = sCMem.readSize .q rsp0 ∧
    fcMem.readSize .q (rsp0 - 8#64) = sCMem.readSize .q (rsp0 - 8#64) ∧
    fcMem.readSize .q (rsp0 - 16#64) = sCMem.readSize .q (rsp0 - 16#64) ∧
    fcMem.readSize .q (rsp0 - 24#64) = sCMem.readSize .q (rsp0 - 24#64) ∧
    fcMem.readSize .q (rsp0 - 32#64) = sCMem.readSize .q (rsp0 - 32#64) ∧
    fcMem.readSize .q (rsp0 - 40#64) = sCMem.readSize .q (rsp0 - 40#64) ∧
    fcMem.readSize .q (rsp0 - 48#64) = sCMem.readSize .q (rsp0 - 48#64) := by
  have h1 := hstackFits.1; have h2 := hstackFits.2
  have hslot : ∀ off : Nat, off ≤ 48 →
      fcMem.readSize .q (rsp0 - BitVec.ofNat 64 off) =
      sCMem.readSize .q (rsp0 - BitVec.ofNat 64 off) := by
    intro off hoff
    apply readSize_eq_of_agree
    intro j hj
    apply hunch
    · intro hw; unfold Within at hw; bv_omega
    · intro hstk; bv_omega
  refine ⟨?_, hslot 8 (by decide), hslot 16 (by decide), hslot 24 (by decide),
    hslot 32 (by decide), hslot 40 (by decide), hslot 48 (by decide)⟩
  have h0 := hslot 0 (by decide); rwa [bv_sub_zero] at h0

private theorem fullAccesses_writes_within
    (m : Lantern.Reference.Memory) (cArgs : GetPendingBalanceToWithdrawForBuilder.Args)
    (rsp0 : Val) (hfit : Fits cArgs.out 8) :
    ∀ da ∈ CalleeTrace.fullAccesses m cArgs rsp0, da.write = true →
      ∀ q ∈ da.addresses, Within cArgs.out 8 q := by
  intro da hda hwr q hq
  rw [CalleeTrace.fullAccesses_writes_eq m cArgs rsp0 da hda hwr] at hq
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨j, hj, rfl⟩
  rw [← addr_eq_of_within_range hfit hj]
  exact within_out_of_within_range hfit hj

private theorem twoPhaseOutcome_out_irrel
    (m : Lantern.Reference.Memory) (a : Args) (o1 o2 : Nat) :
    GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a o1) =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a o2) := by
  have hw : ∀ rem idx acc,
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o1) acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o2) acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc; rfl
    | succ rem ih =>
      intro idx acc
      simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome]
      have hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o1) =
          GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o2) := rfl
      have hwi : GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.withdrawalBuilderIndex m (toCalleeArgs a o2) idx := rfl
      have hwa : GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.withdrawalAmount m (toCalleeArgs a o2) idx := rfl
      rw [hbi, hwi, hwa]
      split
      · split
        · exact ih _ _
        · rfl
      · exact ih _ _
  have hp : ∀ rem idx acc,
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m (toCalleeArgs a o1) acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m (toCalleeArgs a o2) acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc; rfl
    | succ rem ih =>
      intro idx acc
      simp only [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome]
      have hbi : GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o1) =
          GetPendingBalanceToWithdrawForBuilder.builderIndexVal m (toCalleeArgs a o2) := rfl
      have hpi : GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.paymentBuilderIndex m (toCalleeArgs a o2) idx := rfl
      have hpa : GetPendingBalanceToWithdrawForBuilder.paymentAmount m (toCalleeArgs a o1) idx =
          GetPendingBalanceToWithdrawForBuilder.paymentAmount m (toCalleeArgs a o2) idx := rfl
      rw [hbi, hpi, hpa]
      split
      · split
        · exact ih _ _
        · rfl
      · exact ih _ _
  simp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
  have hpc : GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o1) =
      GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o2) := rfl
  rw [hpc, hw]
  cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m (toCalleeArgs a o2) 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m (toCalleeArgs a o2)) with
  | none => rfl
  | some acc => exact hp _ _ _

private theorem twoPhaseOutcome_eq_of_agree
    {m1 m2 : Lantern.Reference.Memory} {cArgs : GetPendingBalanceToWithdrawForBuilder.Args}
    (hent : GetPendingBalanceToWithdrawForBuilder.entry m1 cArgs)
    (hagree : ∀ p, GetPendingBalanceToWithdrawForBuilder.readable m1 cArgs p → m1 p = m2 p) :
    GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m1 cArgs =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m2 cArgs := by
  obtain ⟨hbi, _hpo, hpc, hwitems, hpitems⟩ :=
    CalleeTrace.pub_readable_eq hent (fun p hp _ => hagree p hp)
  have hw : ∀ rem idx acc, idx + rem ≤ GetPendingBalanceToWithdrawForBuilder.partCount m1 cArgs →
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m1 cArgs acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m2 cArgs acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc _; rfl
    | succ rem ih =>
      intro idx acc hle
      simp only [GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome]
      have hitem := hwitems idx (by omega)
      rw [hbi, hitem.1, hitem.2]
      split
      · split
        · exact ih _ _ (by omega)
        · rfl
      · exact ih _ _ (by omega)
  have hp : ∀ rem idx acc, idx + rem ≤ GetPendingBalanceToWithdrawForBuilder.paymentsCount cArgs.preset →
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m1 cArgs acc idx rem =
      GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome m2 cArgs acc idx rem := by
    intro rem
    induction rem with
    | zero => intro idx acc _; rfl
    | succ rem ih =>
      intro idx acc hle
      simp only [GetPendingBalanceToWithdrawForBuilder.paymentsLoopOutcome]
      have hitem := hpitems idx (by omega)
      rw [hbi, hitem.1, hitem.2]
      split
      · split
        · exact ih _ _ (by omega)
        · rfl
      · exact ih _ _ (by omega)
  simp only [GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome]
  rw [← hpc, hw _ 0 0 (by omega)]
  cases GetPendingBalanceToWithdrawForBuilder.withdrawalsLoopOutcome m2 cArgs 0 0
      (GetPendingBalanceToWithdrawForBuilder.partCount m1 cArgs) with
  | none => rfl
  | some acc => exact hp _ 0 acc (by omega)

private theorem apart_of_stack_disjoint_pos {x y len : Nat}
    (hx : Fits x 8) (hy : Fits y len) (hlen : 0 < len)
    (hdisj : ∀ p, Within x 8 p → ¬Within y len p) :
    Apart x 8 y len := by
  refine Classical.byContradiction fun h => ?_
  unfold Apart at h
  have h1 : y < x + 8 := by omega
  have h2 : x < y + len := by omega
  have hmax_lt : max x y < 2 ^ 64 := by unfold Fits at hx hy; omega
  have hwin1 : Within x 8 (addr (max x y)) := by
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax_lt]; omega
  have hwin2 : Within y len (addr (max x y)) := by
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax_lt]; omega
  exact hdisj _ hwin1 hwin2

private theorem apart_of_stack_disjoint_aligned8 {x y len : Nat}
    (hx : Fits x 8) (hy : Fits y len) (hx8 : x % 8 = 0) (hy8 : y % 8 = 0)
    (hdisj : ∀ p, Within x 8 p → ¬Within y len p) :
    Apart x 8 y len := by
  by_cases hlen : len = 0
  · subst hlen; unfold Apart; omega
  · exact apart_of_stack_disjoint_pos hx hy (Nat.pos_of_ne_zero hlen) hdisj

private def callPCs (base : Val) : List Val :=
  bytePCs base [0x33, 0x37, 0x3e, 0x41, 0x44, 0x47, 0x4c]

private theorem pre6_run
    (e : Contract.Env) (a : Args)
    (hsfit : Fits a.state (beaconStateMinBytes a.preset))
    (_htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val) (hcan_cb : canonical calleeBase = true)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (sPre : Cpu) (rsp0 : Val) (index part : Val)
    (indexReg : sPre.regs.get .rsi = index)
    (partWord : sPre.mem.readSize .q (addr (a.state + buildersOffset a.preset)) = part)
    (hloadCaller : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base sPre.mem)
    (hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64)
    (hlive : sPre.ms = none) (hrip : sPre.rip = e.base + 0x33#64) (hdf : sPre.flags.df = false)
    (hrsp : sPre.regs.get .rsp = rsp0 - 104#64)
    (hrdi : sPre.regs.get .rdi = addr a.state) (hrbx : sPre.regs.get .rbx = addr a.state)
    (hrbp : sPre.regs.get .rbp = addr a.builderIndex) (hr12 : sPre.regs.get .r12 = addr a.bidAmount)
    (hr13 : sPre.regs.get .r13 = addr a.out)
    (hcname : e.calleeName calleeBase = "lantern_get_pending_balance_to_withdraw_for_builder") :
    ∃ (sC : Cpu) (trPre6 : List (Val × Instr)),
      trPre6.length = 7 ∧
      (∀ trC trPost, closes 0 trC = true → closes 0 trPost = true → closes 0 ((trPre6 ++ trC) ++ trPost) = true) ∧
      (∀ fC trC, Run e.fetch sC trC fC → Run e.fetch sPre (trPre6 ++ trC) fC) ∧
      (∀ trC, observe sPre ((trPre6 ++ trC).map Prod.snd) =
        observe sPre (trPre6.map Prod.snd) ++ observe sC (trC.map Prod.snd)) ∧
      sC.ms = none ∧ sC.rip = calleeBase ∧
      sC.regs.get .rsp = rsp0 - 112#64 ∧
      sC.flags.df = false ∧
      sC.regs.get .rdi = addr a.state ∧ sC.regs.get .rsi = addr a.builderIndex ∧
      sC.regs.get .rdx = rsp0 - 72#64 ∧
      sC.regs.get .rbx = addr a.state ∧ sC.regs.get .rbp = addr a.builderIndex ∧
      sC.regs.get .r12 = addr a.bidAmount ∧ sC.regs.get .r13 = addr a.out ∧
      (∀ g, g ∈ sysvCalleeSaved → sC.regs.get g = sPre.regs.get g) ∧
      sC.mem = sPre.mem.writeSize .q (rsp0 - 112#64) (e.base + 0x51#64) ∧
      (∀ x ∈ observe sPre (trPre6.map Prod.snd),
        ∃ k : Nat, k ≤ 112 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k) ∧
      calls e (observe sPre (trPre6.map Prod.snd)) = ["lantern_get_pending_balance_to_withdraw_for_builder"] ∧
      accessList (observe sPre (trPre6.map Prod.snd)) =
        [⟨false, addr (a.state + buildersOffset a.preset), 8⟩, ⟨true, rsp0 - 112#64, 8⟩] ∧
      trPre6.map Prod.fst = callPCs e.base ∧
      ExtraArgRegs sPre sC ∧
      sC.regs.get .r9 = (Value.imulPair .q index (BitVec.ofNat 64 builderMemBytes)).1 + part + addr a.state := by
  let disp := calleeBase - (e.base + 0x51#64)
  obtain ⟨hsub104_8, hadd104_32, _hadd112_8, _hcstkFits, _hcalign, _htmpalign,
    _hdisjOutStack, _hstk_sub, _htmp_sub, _h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  -- 0x33..0x4c
  have hf33 : e.fetch sPre = some iImul := by
    rw [hfetch]; exact fetch_caller_lift sPre 0x33 iImul hloadCaller hrip rfl (by decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step iImul sPre := ⟨_, rfl⟩
  have hst1 := step_imul_r9_rsi sPre hlive; rw [← hs1_def] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df', _hs1_r9', hs1_other⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 0x37 := by rw [hs1_rip', hrip]; exact bv_add_ofNat e.base 0x33 4
  have hs1_load : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem := hs1_mem ▸ hloadCaller
  have hf37 : e.fetch s1 = some (iAddOff a.preset) := by
    rw [hfetch]; exact fetch_caller_lift s1 0x37 (iAddOff a.preset) hs1_load hs1_rip rfl (by dsimp [iAddOff]; decide)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step (iAddOff a.preset) s1 := ⟨_, rfl⟩
  have hst2 := step_add_reg_mem_q s1 .r9 { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) }
      7 hs1_live rfl
  rw [← hs2_def] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip', hs2_df', _hs2_fl, _hs2_r9', hs2_other⟩ := hst2
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 0x3e := by rw [hs2_rip', hs1_rip]; exact bv_add_ofNat e.base 0x37 7
  have hs2_load : bytesLoaded (linkedBytes a.preset disp) e.base s2.mem := hs2_mem ▸ hs1_load
  have hs1_rdi : s1.regs.get .rdi = addr a.state := by rw [hs1_other .rdi (by decide), hrdi]
  have hea37 : ({ base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } : Ea).addr
      s1 (s1.rip + 7#64) = addr (a.state + buildersOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hs1_rdi]
    have hlt : a.state + buildersOffset a.preset < 2 ^ 64 := by
      unfold Fits at hsfit; have := builders_offset_fits a.preset; omega
    simpa [addr] using addr_add_nat a.state (buildersOffset a.preset) hlt
  have hf3e : e.fetch s2 = some iAddRdiR9 := by
    rw [hfetch]; exact fetch_caller_lift s2 0x3e iAddRdiR9 hs2_load hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step iAddRdiR9 s2 := ⟨_, rfl⟩
  have hst3 := step_add_reg_reg_q s2 .r9 .rdi 3 hs2_live; rw [← hs3_def] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_df', _hs3_r9', hs3_other⟩ := hst3
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 0x41 := by rw [hs3_rip', hs2_rip]; exact bv_add_ofNat e.base 0x3e 3
  have hs3_load : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem := hs3_mem ▸ hs2_load
  have hf41 : e.fetch s3 = some iMovRdiRbx := by
    rw [hfetch]; exact fetch_caller_lift s3 0x41 iMovRdiRbx hs3_load hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step iMovRdiRbx s3 := ⟨_, rfl⟩
  have hst4 := step_mov_reg_reg_q s3 .rdi .rbx 3 hs3_live; rw [← hs4_def] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_flags, hs4_rdi', hs4_other⟩ := hst4
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 0x44 := by rw [hs4_rip', hs3_rip]; exact bv_add_ofNat e.base 0x41 3
  have hs4_load : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem := hs4_mem ▸ hs3_load
  have hs4_rdi : s4.regs.get .rdi = addr a.state := by
    rw [hs4_rdi', hs3_other .rbx (by decide), hs2_other .rbx (by decide), hs1_other .rbx (by decide), hrbx]
  have hf44 : e.fetch s4 = some iMovRsiRbp := by
    rw [hfetch]; exact fetch_caller_lift s4 0x44 iMovRsiRbp hs4_load hs4_rip rfl (by decide)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step iMovRsiRbp s4 := ⟨_, rfl⟩
  have hst5 := step_mov_reg_reg_q s4 .rsi .rbp 3 hs4_live; rw [← hs5_def] at hst5
  obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_flags, hs5_rsi', hs5_other⟩ := hst5
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 0x47 := by rw [hs5_rip', hs4_rip]; exact bv_add_ofNat e.base 0x44 3
  have hs5_load : bytesLoaded (linkedBytes a.preset disp) e.base s5.mem := hs5_mem ▸ hs4_load
  have hs5_rsi : s5.regs.get .rsi = addr a.builderIndex := by
    rw [hs5_rsi', hs4_other .rbp (by decide), hs3_other .rbp (by decide),
        hs2_other .rbp (by decide), hs1_other .rbp (by decide), hrbp]
  have hf47 : e.fetch s5 = some iLeaRdx := by
    rw [hfetch]; exact fetch_caller_lift s5 0x47 iLeaRdx hs5_load hs5_rip rfl (by decide)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step iLeaRdx s5 := ⟨_, rfl⟩
  have hst6 := step_lea_q s5 .rdx { base := some .rsp, disp := 0x20#64 } 5 hs5_live rfl rfl
  rw [← hs6_def] at hst6
  obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_flags, hs6_rdx', hs6_other⟩ := hst6
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 0x4c := by rw [hs6_rip', hs5_rip]; exact bv_add_ofNat e.base 0x47 5
  have hs5_rsp : s5.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs5_other .rsp (by decide), hs4_other .rsp (by decide), hs3_other .rsp (by decide),
        hs2_other .rsp (by decide), hs1_other .rsp (by decide), hrsp]
  have hs6_rsp : s6.regs.get .rsp = rsp0 - 104#64 := by rw [hs6_other .rsp (by decide), hs5_rsp]
  have hs6_rdx : s6.regs.get .rdx = rsp0 - 72#64 := by
    rw [hs6_rdx']; simp only [Ea.addr, Ea.offset, hs5_rsp]; dsimp; rw [BitVec.add_zero]; exact hadd104_32
  have hs6_rdi : s6.regs.get .rdi = addr a.state := by
    rw [hs6_other .rdi (by decide), hs5_other .rdi (by decide), hs4_rdi]
  have hs6_rsi : s6.regs.get .rsi = addr a.builderIndex := by
    rw [hs6_other .rsi (by decide), hs5_rsi]
  have hs6_rbx : s6.regs.get .rbx = addr a.state := by
    rw [hs6_other .rbx (by decide), hs5_other .rbx (by decide), hs4_other .rbx (by decide),
        hs3_other .rbx (by decide), hs2_other .rbx (by decide), hs1_other .rbx (by decide), hrbx]
  have hs6_rbp : s6.regs.get .rbp = addr a.builderIndex := by
    rw [hs6_other .rbp (by decide), hs5_other .rbp (by decide), hs4_other .rbp (by decide),
        hs3_other .rbp (by decide), hs2_other .rbp (by decide), hs1_other .rbp (by decide), hrbp]
  have hs6_r12 : s6.regs.get .r12 = addr a.bidAmount := by
    rw [hs6_other .r12 (by decide), hs5_other .r12 (by decide), hs4_other .r12 (by decide),
        hs3_other .r12 (by decide), hs2_other .r12 (by decide), hs1_other .r12 (by decide), hr12]
  have hs6_r13 : s6.regs.get .r13 = addr a.out := by
    rw [hs6_other .r13 (by decide), hs5_other .r13 (by decide), hs4_other .r13 (by decide),
        hs3_other .r13 (by decide), hs2_other .r13 (by decide), hs1_other .r13 (by decide), hr13]
  have hs6_mem_eq : s6.mem = sPre.mem := by rw [hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
  have hs6_df : s6.flags.df = false := by rw [hs6_flags, hs5_flags, hs4_flags, hs3_df', hs2_df', hs1_df', hdf]
  have hs6_load : bytesLoaded (linkedBytes a.preset disp) e.base s6.mem := hs6_mem_eq ▸ hloadCaller
  -- 0x4c: call disp
  have hf4c : e.fetch s6 = some (iCall disp) := by
    rw [hfetch]; exact fetch_caller_lift s6 0x4c (iCall disp) hs6_load hs6_rip rfl (by dsimp [iCall]; decide)
  obtain ⟨hdt, hret_off⟩ := bv_disp_target e.base disp calleeBase rfl
  have hcan_target : canonical (s6.rip + 5#64 + disp) = true := by
    rw [hs6_rip, hdt]; exact hcan_cb
  obtain ⟨sC, hsC_def⟩ : ∃ sC, sC = X86.step (iCall disp) s6 := ⟨_, rfl⟩
  have hstC := step_call_rel_q disp 5 s6 hs6_live hcan_target; rw [← hsC_def] at hstC
  obtain ⟨hsC_live, hsC_mem', hsC_rip', hsC_flags, hsC_rsp', hsC_other⟩ := hstC
  have hsC_rip : sC.rip = calleeBase := by rw [hsC_rip', hs6_rip, hdt]
  have hsC_rsp : sC.regs.get .rsp = rsp0 - 112#64 := by rw [hsC_rsp', hs6_rsp, hsub104_8]
  have hsC_mem_eq : sC.mem = sPre.mem.writeSize .q (rsp0 - 112#64) (e.base + 0x51#64) := by
    rw [hsC_mem', hs6_rsp, hsub104_8, hs6_rip, hret_off, hs6_mem_eq]
  have hsC_df : sC.flags.df = false := by rw [hsC_flags, hs6_df]
  have hsC_rdi : sC.regs.get .rdi = addr a.state := by rw [hsC_other .rdi (by decide), hs6_rdi]
  have hsC_rsi : sC.regs.get .rsi = addr a.builderIndex := by rw [hsC_other .rsi (by decide), hs6_rsi]
  have hsC_rdx : sC.regs.get .rdx = rsp0 - 72#64 := by rw [hsC_other .rdx (by decide), hs6_rdx]
  have hsC_rbx : sC.regs.get .rbx = addr a.state := by
    rw [hsC_other .rbx (by decide), hs6_rbx]
  have hsC_rbp : sC.regs.get .rbp = addr a.builderIndex := by
    rw [hsC_other .rbp (by decide), hs6_rbp]
  have hsC_r12 : sC.regs.get .r12 = addr a.bidAmount := by
    rw [hsC_other .r12 (by decide), hs6_r12]
  have hsC_r13 : sC.regs.get .r13 = addr a.out := by
    rw [hsC_other .r13 (by decide), hs6_r13]
  have hsC_cs : ∀ g, g ∈ sysvCalleeSaved → sC.regs.get g = sPre.regs.get g := by
    intro g hg
    have hg_rsp : g ≠ .rsp := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hg_rdi : g ≠ .rdi := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hg_rsi : g ≠ .rsi := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hg_rdx : g ≠ .rdx := fun h => by subst h; simp [sysvCalleeSaved] at hg
    have hg_r9  : g ≠ .r9  := fun h => by subst h; simp [sysvCalleeSaved] at hg
    rw [hsC_other g hg_rsp, hs6_other g hg_rdx, hs5_other g hg_rsi, hs4_other g hg_rdi,
        hs3_other g hg_r9, hs2_other g hg_r9, hs1_other g hg_r9]
  let trPre6 : List (Val × Instr) :=
    [(sPre.rip, iImul), (s1.rip, iAddOff a.preset), (s2.rip, iAddRdiR9),
     (s3.rip, iMovRdiRbx), (s4.rip, iMovRsiRbp), (s5.rip, iLeaRdx), (s6.rip, iCall disp)]
  have hrunPre6 : ∀ fC trC, Run e.fetch sC trC fC → Run e.fetch sPre (trPre6 ++ trC) fC := fun _ _ h =>
    run_step_opaque hlive hf33 hs1_def <|
    run_step_opaque hs1_live hf37 hs2_def <|
    run_step_opaque hs2_live hf3e hs3_def <|
    run_step_opaque hs3_live hf41 hs4_def <|
    run_step_opaque hs4_live hf44 hs5_def <|
    run_step_opaque hs5_live hf47 hs6_def <|
    run_step_opaque hs6_live hf4c hsC_def h
  have hclPre6 : ∀ trC trPost, closes 0 trC = true → closes 0 trPost = true →
      closes 0 ((trPre6 ++ trC) ++ trPost) = true := fun trC trPost hc htp => by
    simp only [trPre6, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl,
        closes_prefix_noncall_nonret rfl rfl]
    exact closes_call_append rfl rfl hc htp
  have hobsEq : observe sPre (trPre6.map Prod.snd) =
      [(sPre, iImul), (s1, iAddOff a.preset), (s2, iAddRdiR9),
       (s3, iMovRdiRbx), (s4, iMovRsiRbp), (s5, iLeaRdx), (s6, iCall disp)] := by
    change observe sPre [iImul, iAddOff a.preset, iAddRdiR9, iMovRdiRbx, iMovRsiRbp, iLeaRdx, iCall disp] = _
    simp only [observe, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, ← hs5_def, ← hs6_def]
  have hobsPre6 : ∀ trC, observe sPre ((trPre6 ++ trC).map Prod.snd) =
      observe sPre (trPre6.map Prod.snd) ++ observe sC (trC.map Prod.snd) := by
    intro trC
    have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest := fun _ _ _ => rfl
    change observe sPre ([iImul, iAddOff a.preset, iAddRdiR9, iMovRdiRbx, iMovRsiRbp, iLeaRdx, iCall disp] ++
      trC.map Prod.snd) = _
    rw [List.cons_append, hobs_cons, ← hs1_def,
        List.cons_append, hobs_cons, ← hs2_def,
        List.cons_append, hobs_cons, ← hs3_def,
        List.cons_append, hobs_cons, ← hs4_def,
        List.cons_append, hobs_cons, ← hs5_def,
        List.cons_append, hobs_cons, ← hs6_def,
        List.cons_append, List.nil_append, hobs_cons, ← hsC_def, hobsEq]
    rfl
  have hobs_rsp : ∀ x ∈ observe sPre (trPre6.map Prod.snd),
      ∃ k : Nat, k ≤ 112 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k := by
    intro x hx; rw [hobsEq] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨104, by decide, hrsp⟩
    · exact ⟨104, by decide, by rw [hs1_other .rsp (by decide), hrsp]⟩
    · exact ⟨104, by decide, by rw [hs2_other .rsp (by decide), hs1_other .rsp (by decide), hrsp]⟩
    · exact ⟨104, by decide, by rw [hs3_other .rsp (by decide), hs2_other .rsp (by decide), hs1_other .rsp (by decide), hrsp]⟩
    · exact ⟨104, by decide, by rw [hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_other .rsp (by decide), hs1_other .rsp (by decide), hrsp]⟩
    · exact ⟨104, by decide, hs5_rsp⟩
    · exact ⟨104, by decide, hs6_rsp⟩
  have hcallsPre6 : calls e (observe sPre (trPre6.map Prod.snd)) =
      ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
    rw [hobsEq]; simp only [calls, List.filterMap_cons, List.filterMap_nil, callName, hs6_rip, hdt, hcname]
  have hacc1 : accessOf (iAddOff a.preset) s1 = [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess]; exact hea37
  have hacc6 : accessOf (iCall disp) s6 = [⟨true, rsp0 - 112#64, 8⟩] := by
    simp [accessOf, dataAccesses, hs6_rsp, hsub104_8]
  have haccPre6 : accessList (observe sPre (trPre6.map Prod.snd)) =
      [⟨false, addr (a.state + buildersOffset a.preset), 8⟩, ⟨true, rsp0 - 112#64, 8⟩] := by
    rw [hobsEq]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc1, hacc6,
      show accessOf iImul sPre = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iAddRdiR9 s2 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iMovRdiRbx s3 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iMovRsiRbp s4 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iLeaRdx s5 = [] from by simp [accessOf, dataAccesses]]
    rfl
  refine ⟨sC, trPre6, rfl, hclPre6, hrunPre6, hobsPre6, hsC_live, hsC_rip, hsC_rsp, hsC_df,
    hsC_rdi, hsC_rsi, hsC_rdx, hsC_rbx, hsC_rbp, hsC_r12, hsC_r13, hsC_cs, hsC_mem_eq,
    hobs_rsp, hcallsPre6, haccPre6, ?_, ?_, ?_⟩
  · simp only [trPre6, List.map_cons, List.map_nil, callPCs, bytePCs,
      hrip, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip]
  · intro r hr
    rcases hr with rfl | rfl <;> rw [hsC_other _ (by decide), hs6_other _ (by decide),
      hs5_other _ (by decide), hs4_other _ (by decide), hs3_other _ (by decide),
      hs2_other _ (by decide), hs1_other _ (by decide)]
  · rw [hsC_other _ (by decide), hs6_other _ (by decide), hs5_other _ (by decide), hs4_other _ (by decide),
      _hs3_r9', _hs2_r9', _hs1_r9', hea37, hs1_mem, partWord, indexReg, hs2_other .rdi (by decide), hs1_rdi]

private def mkCalleeEnv (e : Contract.Env) (p : Preset) (calleeBase : Val) (sC : Cpu) : Contract.Env :=
  { base := calleeBase
    textSize := (cBytes p).size
    fetch := fetchAt (cBytes p) (cInstrAt p) calleeBase
    loaded := bytesLoaded (cBytes p) calleeBase
    valid := True
    calleeName := fun _ => ""
    cpu := sC
    authority := e.authority
    bound := 8
    entryOffset := 0 }

private abbrev leafABIMachine := Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.machine
private abbrev leafABISpec := GetPendingBalanceToWithdrawForBuilder.ABI.spec
private abbrev leafABISteps := Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.stepBound

def FullLeafChecked (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (sC fC : Cpu) (trC : List (Val × Instr)) (calleeBase : Val) : Prop :=
  ∀ full : AbiArgs, full.toArgs = a → abiEntry m full →
    (∀ q, Within full.state full.stateBytes q → e.authority.readable q ∧ ¬stack e q) →
    let leaf := mkCalleeEnv e a.preset calleeBase sC
    let ca := leafAbiArgs full (e.cpu.regs.get .rsp - 72#64).toNat
    let leafMem := sC.mem.read
    leafABISpec.entry leafMem ca ∧ leafABIMachine.admissible leaf leafMem ca ∧
    Run leaf.fetch sC trC fC ∧ closes 0 trC = true ∧
    leafABISpec.Guarantees .x86_64 leafABISteps (leafABIMachine.stack leaf) leafMem ca (project leaf fC trC) ∧
    leafABIMachine.returned leaf fC

private abbrev leafLegacyMachine := Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.machine
private abbrev leafLegacySpec := GetPendingBalanceToWithdrawForBuilder.spec

private def LeafControlAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (calleeBase : Val)
    (sC fC : Cpu) (trC : List (Val × Instr)) : Prop :=
  let ca := toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat
  let leaf := mkCalleeEnv e a.preset calleeBase sC
  leafLegacySpec.entry sC.mem.read ca ∧ leafLegacyMachine.admissible leaf sC.mem.read ca ∧
  GetPendingBalanceToWithdrawForBuilder.ABI.PublicInputsAgree m sC.mem.read ca ∧
  Run leaf.fetch sC trC fC ∧ closes 0 trC = true

private def LeafControl (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (calleeBase : Val) (pcs : List Val) : Prop :=
  ∃ sC fC trC,
    LeafControlAt e m a calleeBase sC fC trC ∧ trC.map Prod.fst = pcs ∧
    sC.rip = calleeBase ∧ sC.regs.get .rsp = e.cpu.regs.get .rsp - 112#64 ∧
    sC.flags.df = false ∧ ExtraArgRegs e.cpu sC ∧
    sC.regs.get .r9 = (Value.imulPair .q (addr (builderIndexVal m a)) (BitVec.ofNat 64 builderMemBytes)).1 +
      addr (buildersPartOffset m a) + addr a.state

private theorem callee_adm_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hcauth : ∀ q, (q - calleeBase).toNat < (cBytes a.preset).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hdisjCode : ∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes a.preset).size))
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPre sC : Cpu)
    (_hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPre.mem.read q = m q)
    (hsC_live : sC.ms = none) (hsC_rip : sC.rip = calleeBase)
    (hsC_rsp : sC.regs.get .rsp = e.cpu.regs.get .rsp - 112#64) (hsC_df : sC.flags.df = false)
    (hsC_rdi : sC.regs.get .rdi = addr a.state) (hsC_rsi : sC.regs.get .rsi = addr a.builderIndex)
    (hsC_rdx : sC.regs.get .rdx = e.cpu.regs.get .rsp - 72#64)
    (hsC_mem_eq : sC.mem = sPre.mem.writeSize .q (e.cpu.regs.get .rsp - 112#64) (e.base + 0x51#64))
    (hsC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sC.mem.read q = m q)
    (hsC_loadCallee : bytesLoaded (cBytes a.preset) calleeBase sC.mem)
    (hsC_loadCaller : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base sC.mem) :
    GetPendingBalanceToWithdrawForBuilder.spec.entry sC.mem.read (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) ∧
    ∃ (fC : Cpu) (trC : List (Val × Instr)),
      Run (mkCalleeEnv e a.preset calleeBase sC).fetch sC trC fC ∧
      Run e.fetch sC trC fC ∧
      closes 0 trC = true ∧
      fC.rip = sC.mem.readSize .q (sC.regs.get .rsp) ∧
      fC.regs.get .rsp = sC.regs.get .rsp + 8 ∧
      (∀ g, g ∈ sysvCalleeSaved → fC.regs.get g = sC.regs.get g) ∧
      fC.flags.df = false ∧
      (∀ q, ¬Within (e.cpu.regs.get .rsp - 72#64).toNat 8 q →
        ¬stack (mkCalleeEnv e a.preset calleeBase sC) q → fC.mem.read q = sC.mem.read q) ∧
      GetPendingBalanceToWithdrawForBuilder.result sC.mem.read
        (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) (fC.regs.get .rax).toNat fC.mem.read ∧
      FullLeafChecked e m a sC fC trC calleeBase ∧
      LeafControlAt e m a calleeBase sC fC trC := by
  let disp := calleeBase - (e.base + 0x51#64)
  rcases hent with ⟨hsa, hsfit, _hboff_al, _hboff_ge, _hbpart, hwoff_al, hwoff_ge, hwpart,
    hbidx_al, hbidx_fit, _hbid_al, _hbid_fit, _hout_al, hout_fit, hout_state, hout_bpart, hout_wpart,
    hout_bidx, hout_bid⟩
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨_hsub104_8, _hadd104_32, hadd112_8, hcstkFits, hcalign, htmpalign,
    hdisjOutStack, hstk_sub, htmp_sub, h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  -- Build calleeEnv & prove entry + admissible
  let tmpOut := (rsp0 - 72#64).toNat
  let cArgs : GetPendingBalanceToWithdrawForBuilder.Args := toCalleeArgs a tmpOut
  have htmpOut_addr : addr tmpOut = rsp0 - 72#64 := by
    apply BitVec.eq_of_toNat_eq; simp [tmpOut, addr]
  have htmpOut_fit : Fits tmpOut 8 := (fits_stack_slot rsp0 hstackFits (by decide : 72 ≤ 112)).1
  have hsC_ret_val : sC.mem.readSize .q (sC.regs.get .rsp) = e.base + 0x51#64 := by
    rw [hsC_rsp, hsC_mem_eq]
    exact stack_slot_read_eq sPre.mem rsp0 hstackFits 112 (by decide) (e.base + 0x51#64)
  have hcan_ret_c : canonical (sC.mem.readSize .q (sC.regs.get .rsp)) = true := by
    rw [hsC_ret_val]
    exact bytesLoaded_canonical_at hsC_loadCaller 0x51 (by rw [linkedBytes_size]; decide)
  have hsC_state_agree : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → sC.mem.read p = m p := fun p hp =>
    hsC_agree p (fun hst => (hadm.stackApart p hst).2.1 (Or.inl hp)) (fun hwo => apart_not_both hout_state hwo hp)
  have hsC_w_off_fits : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset + 8 ≤
      beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hsC_w_cnt_fits : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset a.preset + 8 ≤
      beaconStateMinBytes a.preset := by cases a.preset <;> decide
  have hsC_woff : GetPendingBalanceToWithdrawForBuilder.partOffset sC.mem.read cArgs = withdrawalsPartOffset m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
    apply u64At_eq_of_agree; intro j hj
    exact hsC_state_agree _ (within_state_field_add a hsfit hsC_w_off_fits j hj)
  have hsC_wcnt : GetPendingBalanceToWithdrawForBuilder.partCount sC.mem.read cArgs = withdrawalsPartCount m a := by
    unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsPartCount
    apply u64At_eq_of_agree; intro j hj
    exact hsC_state_agree _ (within_state_field_add a hsfit hsC_w_cnt_fits j hj)
  have htmp_in_stack : ∀ q, Within tmpOut 8 q → stack e q := by
    intro q hq; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
    exact htmp_sub q hq
  have hcEntry : GetPendingBalanceToWithdrawForBuilder.spec.entry sC.mem.read cArgs := by
    dsimp only [GetPendingBalanceToWithdrawForBuilder.spec, GetPendingBalanceToWithdrawForBuilder.entry]
    have htmp8 : tmpOut % 8 = 0 := htmpalign hadm.aligned
    refine ⟨hsa, hsfit, ?_, ?_, ?_, hbidx_al, hbidx_fit, htmp8, htmpOut_fit, ?_, ?_, ?_⟩
    · rw [hsC_woff]; exact hwoff_al
    · rw [hsC_woff]; exact hwoff_ge
    · rw [hsC_woff, hsC_wcnt]; exact hwpart
    · exact apart_of_stack_disjoint_aligned8 htmpOut_fit hsfit htmp8 hsa fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_in_stack p hp1)).2.1 (Or.inl hp2)
    · rw [hsC_woff, hsC_wcnt]
      have hwo8 : (a.state + withdrawalsPartOffset m a) % 8 = 0 := by omega
      exact apart_of_stack_disjoint_aligned8 htmpOut_fit hwpart htmp8 hwo8 fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_in_stack p hp1)).2.1 (Or.inr (Or.inr (Or.inl hp2)))
    · exact apart_of_stack_disjoint_aligned8 htmpOut_fit hbidx_fit htmp8 hbidx_al fun p hp1 hp2 =>
        (hadm.stackApart p (htmp_in_stack p hp1)).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hp2))))
  let calleeEnv : Contract.Env := mkCalleeEnv e a.preset calleeBase sC
  have hcReadable_sub : ∀ q, GetPendingBalanceToWithdrawForBuilder.spec.readable sC.mem.read cArgs q →
      spec.readable m a q := by
    intro q hq
    rcases hq with hq | hq | hq
    · exact Or.inl hq
    · rw [hsC_woff, hsC_wcnt] at hq; exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
  have hcStack_in_stack : ∀ q, stack calleeEnv q → stack e q := by
    intro q hq
    have hq' : (q - (sC.regs.get .rsp + 8#64 - 8#64)).toNat < 8 := hq
    rw [hsC_rsp] at hq'
    unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
    exact hstk_sub q hq'
  have hcAdm : Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.machine.admissible
      calleeEnv sC.mem.read cArgs := by
    refine ⟨⟨callee_fix_env calleeEnv a.preset rfl rfl rfl rfl rfl, ?_, rfl⟩,
      callee_variant_match calleeEnv a.preset rfl rfl rfl rfl rfl⟩
    refine
      { valid := trivial
        loaded := hsC_loadCallee
        live := hsC_live
        pc := by simp [calleeEnv, mkCalleeEnv, hsC_rip]
        memory := fun _ => rfl
        argCount := by simp [GetPendingBalanceToWithdrawForBuilder.argsList]
        argFit := fun x hx => by
          simp only [GetPendingBalanceToWithdrawForBuilder.argsList, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          dsimp [cArgs, toCalleeArgs] at hx
          rcases hx with rfl | rfl | rfl
          · unfold Fits at hsfit; omega
          · unfold Fits at hbidx_fit; omega
          · unfold Fits at htmpOut_fit; omega
        argValues := fun i hi => by
          have hi3 : i < 3 := by simpa [GetPendingBalanceToWithdrawForBuilder.argsList] using hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
          · simp [calleeEnv, mkCalleeEnv, cArgs, toCalleeArgs, GetPendingBalanceToWithdrawForBuilder.argsList, sysvArgRegs, hsC_rdi]
          · simp [calleeEnv, mkCalleeEnv, cArgs, toCalleeArgs, GetPendingBalanceToWithdrawForBuilder.argsList, sysvArgRegs, hsC_rsi]
          · have hreg2 : sysvArgRegs[2]! = GPR.rdx := rfl
            have hval2 : (GetPendingBalanceToWithdrawForBuilder.argsList cArgs)[2]! = tmpOut := rfl
            change calleeEnv.cpu.regs.get (sysvArgRegs[2]!) =
              BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.argsList cArgs)[2]!
            rw [hreg2, hval2]
            change sC.regs.get .rdx = addr tmpOut
            rw [hsC_rdx, htmpOut_addr]
        direction := hsC_df
        aligned := by change (sC.regs.get .rsp).toNat % 16 = 8; rw [hsC_rsp]; exact hcalign hadm.aligned
        stackFits := by
          change 8 ≤ (sC.regs.get .rsp).toNat + 8 ∧ (sC.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
          rw [hsC_rsp]; exact hcstkFits
        returnCanonical := hcan_ret_c
        stackApart := fun q hq => by
          have hq' : (q - (rsp0 - 112#64 + 8#64 - 8#64)).toNat < 8 := by
            change (q - (sC.regs.get .rsp + 8#64 - 8#64)).toNat < 8 at hq; rwa [hsC_rsp] at hq
          have hst : stack e q := hcStack_in_stack q hq
          refine ⟨?_, fun hr => (hadm.stackApart q hst).2.1 (hcReadable_sub q hr), ?_⟩
          · intro hc
            have hcb : (q - calleeBase).toNat < (cBytes a.preset).size := hc
            exact (hcauth q hcb).2.2 (hadm.stackPerm q hst).2
          · intro hw
            have hq2 : (q - (rsp0 - 112#64)).toNat < 8 := by rwa [bv_add_sub_cancel] at hq'
            have hw' : Within (rsp0 - 72#64).toNat 8 q := hw
            rw [bv_reconstruct_add (by decide : 8 < 2 ^ 64) hq2] at hw'
            exact hdisjOutStack _ hq2 hw'
        dataApart := fun q hq hc => by
          have hcb : (q - calleeBase).toNat < (cBytes a.preset).size := hc
          exact (hcauth q hcb).2.2 (hadm.stackPerm q (htmp_in_stack q hq)).2
        codePerm := fun q hq => ⟨(hcauth q hq).1, (hcauth q hq).2.1⟩
        stackPerm := fun q hq => hadm.stackPerm q (hcStack_in_stack q hq)
        readPerm := fun q hq => hadm.readPerm q (hcReadable_sub q hq)
        writePerm := fun q hq => hadm.stackPerm q (htmp_in_stack q hq) }
  obtain ⟨⟨fC, runC, trC, hrunC_callee, hclC, rfl⟩, hpostC⟩ :=
    Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.equal
      calleeEnv sC.mem.read cArgs hcEntry hcAdm
  obtain ⟨hguarsC, hretC⟩ := hpostC fC _ ⟨trC, hrunC_callee, hclC, rfl⟩
  have hrunC_e : Run e.fetch sC trC fC := by
    rw [hfetch]
    exact run_mono (fetch_callee_lift fun q hq => hdisjCode q (by unfold code; rwa [htext, presetBytes_size])) hrunC_callee
  have fullLeaf : FullLeafChecked e m a sC fC trC calleeBase := by
    intro full same layout grant
    cases same
    have entry := leafAbiEntryOfScratch layout (htmpalign hadm.aligned) htmpOut_fit
      (fun q hq hs => (grant q hs).2 (htmp_in_stack q hq))
      (fun q hq hi => (hadm.stackApart q (htmp_in_stack q hq)).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
    have entry' := leafAbiEntry_transfer entry hsC_woff hsC_wcnt
    have admission : leafABIMachine.admissible calleeEnv sC.mem.read (leafAbiArgs full tmpOut) :=
      ⟨hcAdm, fun q hq => ⟨(grant q hq).1, fun hstk => (grant q hq).2 (hcStack_in_stack q hstk)⟩⟩
    have checked := (Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.ABI.equal
      calleeEnv sC.mem.read (leafAbiArgs full tmpOut) entry' admission).2 fC (project calleeEnv fC trC)
        ⟨trC, hrunC_callee, hclC, rfl⟩
    exact ⟨entry', admission, hrunC_callee, hclC, checked⟩
  have leafControl : LeafControlAt e m a calleeBase sC fC trC := by
    refine ⟨hcEntry, hcAdm, ?_, hrunC_callee, hclC⟩
    have initial : GetPendingBalanceToWithdrawForBuilder.entry m cArgs := by
      have hinit := hcEntry
      unfold GetPendingBalanceToWithdrawForBuilder.spec at hinit
      change GetPendingBalanceToWithdrawForBuilder.entry sC.mem.read cArgs at hinit
      unfold GetPendingBalanceToWithdrawForBuilder.entry at hinit ⊢
      rwa [hsC_woff, hsC_wcnt] at hinit
    apply GetPendingBalanceToWithdrawForBuilder.ABI.publicInputsAgree initial
    intro q hq
    have readable := hq.inFootprint
    have hread : spec.readable m a q := by
      rcases readable with hp | hp | hp
      · exact Or.inl hp
      · exact Or.inr (Or.inr (Or.inl hp))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
    have hns : ¬stack e q := fun hs => (hadm.stackApart _ hs).2.1 hread
    have hno : ¬Within a.out 8 q := by
      intro hwo
      rcases readable with hp | hp | hp
      · exact apart_not_both hout_state hwo hp
      · exact apart_not_both hout_wpart hwo hp
      · exact apart_not_both hout_bidx hwo hp
    exact (hsC_agree q hns hno).symm
  refine ⟨hcEntry, fC, trC, hrunC_callee, hrunC_e, hclC, hretC.1, hretC.2.1, ?_, hretC.2.2.2,
    (fun q hnw hnst => hguarsC.unchanged q hnw not_false hnst), hguarsC.result, fullLeaf, leafControl⟩
  intro g hg
  have h1 := hretC.2.2.1 g hg
  dsimp only [calleeEnv, mkCalleeEnv] at h1
  exact h1

private theorem list_getLast_eq_of_eq {α : Type} {xs ys : List α} (h : xs = ys)
    (hxs : xs ≠ []) (hys : ys ≠ []) : xs.getLast hxs = ys.getLast hys := by
  subst h; rfl

private theorem callee_ms_none (e : Contract.Env) (a : Args)
    (htext : e.textSize = (presetBytes a.preset).size) (calleeBase : Val)
    (hdisjCode : ∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes a.preset).size))
    (sC fC : Cpu) (trC : List (Val × Instr)) (cArgs : GetPendingBalanceToWithdrawForBuilder.Args)
    (htrC_map : trC.map Prod.snd = CalleeTrace.fullInstrs sC.mem.read cArgs)
    (hrunC_callee : Run (mkCalleeEnv e a.preset calleeBase sC).fetch sC trC fC)
    (hfC_rip : fC.rip = e.base + 0x51#64) :
    fC.ms = none := by
  obtain ⟨hne_full, hlast_full⟩ := CalleeTrace.fullInstrs_nonempty_last sC.mem.read cArgs
  have hne : trC ≠ [] := by
    intro he
    have hm := congrArg List.length htrC_map
    simp only [he, List.map_nil, List.length_nil] at hm
    exact hne_full (List.eq_nil_of_length_eq_zero hm.symm)
  have hlast : (trC.map Prod.snd).getLast (by simp [hne]) = iRet :=
    (list_getLast_eq_of_eq htrC_map (by simp [hne]) hne_full).trans hlast_full
  have hfbound : ∀ s i, (mkCalleeEnv e a.preset calleeBase sC).fetch s = some i → (s.rip - calleeBase).toNat < 93 := by
    intro s i hf
    dsimp only [mkCalleeEnv] at hf; unfold fetchAt at hf; dsimp only at hf
    cases hi : cInstrAt a.preset (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; simp at hf
    | some ins => have hlt := cInstrAt_lt hi; rwa [cBytes_size] at hlt
  have hnotc : ¬((fC.rip - calleeBase).toNat < 93) := by
    rw [hfC_rip]
    intro hc
    exact hdisjCode (e.base + 0x51#64) (by
      unfold code; rw [htext, presetBytes_size, bv_add_sub_left_lt e.base 0x51 (by decide)]; decide)
      (by rwa [cBytes_size])
  exact run_last_ret_ms_none hfbound hrunC_callee hne hlast hnotc

private theorem callee_outcome_of_res
    (m : Lantern.Reference.Memory) (a : Args) (tmpOut : Nat)
    (hcEntry : GetPendingBalanceToWithdrawForBuilder.spec.entry memC (toCalleeArgs a tmpOut))
    (hsC_agree_read_c : ∀ p, GetPendingBalanceToWithdrawForBuilder.readable memC (toCalleeArgs a tmpOut) p →
      memC p = m p)
    (raxVal : Val) (memF : Lantern.Reference.Memory)
    (hresC : GetPendingBalanceToWithdrawForBuilder.result memC (toCalleeArgs a tmpOut) raxVal.toNat memF) :
    (GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none → raxVal = 4#64) ∧
    (∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
      raxVal = 0#64 ∧ HoldsU64 memF tmpOut pending) := by
  have htwo_eq : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome memC (toCalleeArgs a tmpOut) =
      GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) := by
    rw [twoPhaseOutcome_eq_of_agree hcEntry hsC_agree_read_c,
        twoPhaseOutcome_out_irrel m a tmpOut 0]
  rw [GetPendingBalanceToWithdrawForBuilder.result_eq_twoPhaseOutcome, htwo_eq] at hresC
  refine ⟨fun h => ?_, fun pending h => ?_⟩
  · rw [h] at hresC
    have hst : raxVal.toNat = 4 := hresC.1
    apply BitVec.eq_of_toNat_eq; simp [hst]
  · rw [h] at hresC
    have hst : raxVal.toNat = 0 := hresC.1
    refine ⟨BitVec.eq_of_toNat_eq (by simp [hst]), hresC.2⟩

private theorem callee_trace_facts
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hcauth : ∀ q, (q - calleeBase).toNat < (cBytes a.preset).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hdisjCode : ∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes a.preset).size))
    (sPre sC fC : Cpu) (trC : List (Val × Instr))
    (hsC_live : sC.ms = none) (hsC_rip : sC.rip = calleeBase)
    (hsC_rsp : sC.regs.get .rsp = e.cpu.regs.get .rsp - 112#64) (hsC_df : sC.flags.df = false)
    (hsC_rdi : sC.regs.get .rdi = addr a.state) (hsC_rsi : sC.regs.get .rsi = addr a.builderIndex)
    (hsC_rdx : sC.regs.get .rdx = e.cpu.regs.get .rsp - 72#64)
    (hsC_mem_eq : sC.mem = sPre.mem.writeSize .q (e.cpu.regs.get .rsp - 112#64) (e.base + 0x51#64))
    (hsC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sC.mem.read q = m q)
    (hsC_loadCallee : bytesLoaded (cBytes a.preset) calleeBase sC.mem)
    (hsC_loadCaller : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base sC.mem)
    (hcEntry : GetPendingBalanceToWithdrawForBuilder.spec.entry sC.mem.read (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat))
    (hrunC_callee : Run (mkCalleeEnv e a.preset calleeBase sC).fetch sC trC fC)
    (hclC : closes 0 trC = true)
    (hfC_rip : fC.rip = e.base + 0x51#64) :
    (∀ p, GetPendingBalanceToWithdrawForBuilder.readable sC.mem.read
      (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) p → sC.mem.read p = m p) ∧
    trC.length = (CalleeTrace.fullInstrs m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat)).length ∧
    fC.ms = none ∧
    (∀ x ∈ observe sC (trC.map Prod.snd), x.1.regs.get .rsp = sC.regs.get .rsp) ∧
    (∀ x ∈ observe sC (trC.map Prod.snd), isCall x.2 = false) ∧
    accessList (observe sC (trC.map Prod.snd)) =
      CalleeTrace.fullAccesses m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) (sC.regs.get .rsp) := by
  have hent' := hent
  rcases hent' with ⟨_hsa, hsfit, _hboff_al, _hboff_ge, _hbpart, _hwoff_al, _hwoff_ge, _hwpart,
    _hbidx_al, _hbidx_fit, _hbid_al, _hbid_fit, _hout_al, _hout_fit, hout_state, hout_bpart, hout_wpart,
    hout_bidx, hout_bid⟩
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨_hsub104_8, _hadd104_32, _hadd112_8, hcstkFits, hcalign, _htmpalign,
    hdisjOutStack, _hstk_sub, htmp_sub, h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  let tmpOut := (rsp0 - 72#64).toNat
  let cArgs : GetPendingBalanceToWithdrawForBuilder.Args := toCalleeArgs a tmpOut
  have htmpOut_addr : addr tmpOut = rsp0 - 72#64 := by
    apply BitVec.eq_of_toNat_eq; simp [tmpOut, addr]
  have hsC_ret_val : sC.mem.readSize .q (sC.regs.get .rsp) = e.base + 0x51#64 := by
    rw [hsC_rsp, hsC_mem_eq]
    exact stack_slot_read_eq sPre.mem rsp0 hstackFits 112 (by decide) (e.base + 0x51#64)
  have hcan_ret_c : canonical (sC.mem.readSize .q (sC.regs.get .rsp)) = true := by
    rw [hsC_ret_val]
    exact bytesLoaded_canonical_at hsC_loadCaller 0x51 (by rw [linkedBytes_size]; decide)
  have htmp_in_stack : ∀ q, Within tmpOut 8 q → stack e q := by
    intro q hq; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
    exact htmp_sub q hq
  have hcReadable_sub : ∀ q, GetPendingBalanceToWithdrawForBuilder.readable sC.mem.read cArgs q →
      spec.readable m a q := by
    intro q hq
    have hsC_w_off_fits : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset + 8 ≤
        beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hsC_w_cnt_fits : GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset a.preset + 8 ≤
        beaconStateMinBytes a.preset := by cases a.preset <;> decide
    have hsC_state_agree : ∀ p, Within a.state (beaconStateMinBytes a.preset) p → sC.mem.read p = m p := fun p hp =>
      hsC_agree p (fun hst => (hadm.stackApart p hst).2.1 (Or.inl hp)) (fun hwo => apart_not_both hout_state hwo hp)
    have hsC_woff : GetPendingBalanceToWithdrawForBuilder.partOffset sC.mem.read cArgs = withdrawalsPartOffset m a := by
      unfold GetPendingBalanceToWithdrawForBuilder.partOffset withdrawalsPartOffset
      apply u64At_eq_of_agree; intro j hj
      exact hsC_state_agree _ (within_state_field_add a hsfit hsC_w_off_fits j hj)
    have hsC_wcnt : GetPendingBalanceToWithdrawForBuilder.partCount sC.mem.read cArgs = withdrawalsPartCount m a := by
      unfold GetPendingBalanceToWithdrawForBuilder.partCount withdrawalsPartCount
      apply u64At_eq_of_agree; intro j hj
      exact hsC_state_agree _ (within_state_field_add a hsfit hsC_w_cnt_fits j hj)
    rcases hq with h1 | h2 | h3
    · exact Or.inl h1
    · rw [hsC_woff, hsC_wcnt] at h2; exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  have hdisjOutCode_c : ∀ k < 93, ¬Within cArgs.out 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hc : (calleeBase + BitVec.ofNat 64 k - calleeBase).toNat < (cBytes a.preset).size := by
      rw [cBytes_size, bv_add_sub_left_lt calleeBase k (by omega)]; exact hk
    exact (hcauth _ hc).2.2 (hadm.stackPerm _ (htmp_in_stack _ hw)).2
  have hdisjStackCode_c : ∀ j < 8, ¬((sC.regs.get .rsp + BitVec.ofNat 64 j - calleeBase).toNat < 93) := by
    intro j hj hc
    rw [hsC_rsp] at hc
    have hst : stack e (rsp0 - 112#64 + BitVec.ofNat 64 j) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
      exact h112j_sub j hj
    exact (hcauth _ (by rwa [cBytes_size])).2.2 (hadm.stackPerm _ hst).2
  have hdisjStackRead_c : ∀ j < 8, ¬GetPendingBalanceToWithdrawForBuilder.readable sC.mem.read cArgs
      (sC.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hr
    rw [hsC_rsp] at hr
    have hst : stack e (rsp0 - 112#64 + BitVec.ofNat 64 j) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
      exact h112j_sub j hj
    exact (hadm.stackApart _ hst).2.1 (hcReadable_sub _ hr)
  have hrunC_fetch : Run (fetchAt (cBytes a.preset) (cInstrAt a.preset) calleeBase) sC trC fC := hrunC_callee
  obtain ⟨htrC_map, htrC_acc, htrC_nocall, htrC_rsp⟩ :=
    CalleeTrace.callee_trace_info hcEntry hsC_loadCallee hsC_live hsC_rip hsC_df
      hsC_rdi hsC_rsi (hsC_rdx.trans htmpOut_addr.symm) (by rw [hsC_rsp]; exact hcalign hadm.aligned)
      (by rw [hsC_rsp]; exact hcstkFits)
      (by intro j hj; rw [hsC_rsp]; exact hdisjOutStack j hj)
      hdisjOutCode_c hdisjStackCode_c hdisjStackRead_c hcan_ret_c hrunC_fetch hclC
  have hsC_agree_read_c : ∀ p, GetPendingBalanceToWithdrawForBuilder.readable sC.mem.read cArgs p →
      sC.mem.read p = m p := by
    intro p hp
    have hcr := hcReadable_sub p hp
    have hns : ¬stack e p := fun hst => (hadm.stackApart p hst).2.1 hcr
    have hno : ¬Within a.out 8 p := by
      intro hwo
      rcases hcr with h1 | h2 | h3 | h4
      · exact apart_not_both hout_state hwo h1
      · exact apart_not_both hout_bpart hwo h2
      · exact apart_not_both hout_wpart hwo h3
      · rcases h4 with h4 | h4
        · exact apart_not_both hout_bidx hwo h4
        · exact apart_not_both hout_bid hwo h4
    exact hsC_agree p hns hno
  obtain ⟨hfull_i_eq, hfull_a_eq⟩ := CalleeTrace.full_pub_eq hcEntry hsC_agree_read_c (rsp0 - 112#64)
  have hfC_ms : fC.ms = none := callee_ms_none e a htext calleeBase hdisjCode sC fC trC cArgs htrC_map hrunC_callee hfC_rip
  have hlenC : trC.length = (CalleeTrace.fullInstrs m cArgs).length := by
    have hm := congrArg List.length htrC_map
    simp only [List.length_map] at hm
    rw [hm, hfull_i_eq]
  rw [hsC_rsp, hfull_a_eq] at htrC_acc
  rw [← hsC_rsp] at htrC_acc
  exact ⟨hsC_agree_read_c, hlenC, hfC_ms, htrC_rsp, htrC_nocall, htrC_acc⟩

private theorem callee_trace_step
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hcauth : ∀ q, (q - calleeBase).toNat < (cBytes a.preset).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hdisjCode : ∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes a.preset).size))
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPre sC : Cpu)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPre.mem.read q = m q)
    (hsC_live : sC.ms = none) (hsC_rip : sC.rip = calleeBase)
    (hsC_rsp : sC.regs.get .rsp = e.cpu.regs.get .rsp - 112#64) (hsC_df : sC.flags.df = false)
    (hsC_rdi : sC.regs.get .rdi = addr a.state) (hsC_rsi : sC.regs.get .rsi = addr a.builderIndex)
    (hsC_rdx : sC.regs.get .rdx = e.cpu.regs.get .rsp - 72#64)
    (hsC_mem_eq : sC.mem = sPre.mem.writeSize .q (e.cpu.regs.get .rsp - 112#64) (e.base + 0x51#64))
    (hsC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sC.mem.read q = m q)
    (hsC_loadCallee : bytesLoaded (cBytes a.preset) calleeBase sC.mem)
    (hsC_loadCaller : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base sC.mem) :
    ∃ (fC : Cpu) (trC : List (Val × Instr)),
      Run e.fetch sC trC fC ∧
      closes 0 trC = true ∧
      trC.length = (CalleeTrace.fullInstrs m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat)).length ∧
      fC.ms = none ∧
      fC.rip = e.base + 0x51#64 ∧
      fC.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      fC.flags.df = false ∧
      (∀ g, g ∈ sysvCalleeSaved → fC.regs.get g = sC.regs.get g) ∧
      (∀ q, ¬Within (e.cpu.regs.get .rsp - 72#64).toNat 8 q →
        ¬stack (mkCalleeEnv e a.preset calleeBase sC) q → fC.mem.read q = sC.mem.read q) ∧
      ((GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
          fC.regs.get .rax = 4#64) ∧
       (∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
          fC.regs.get .rax = 0#64 ∧ HoldsU64 fC.mem.read (e.cpu.regs.get .rsp - 72#64).toNat pending)) ∧
      (∀ x ∈ observe sC (trC.map Prod.snd), x.1.regs.get .rsp = sC.regs.get .rsp) ∧
      (∀ x ∈ observe sC (trC.map Prod.snd), isCall x.2 = false) ∧
      accessList (observe sC (trC.map Prod.snd)) =
        CalleeTrace.fullAccesses m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) (sC.regs.get .rsp) ∧
      FullLeafChecked e m a sC fC trC calleeBase ∧
      LeafControlAt e m a calleeBase sC fC trC := by
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨_hsub104_8, _hadd104_32, hadd112_8, _hcstkFits, _hcalign, _htmpalign,
    _hdisjOutStack, _hstk_sub, _htmp_sub, _h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  have hsC_ret_val : sC.mem.readSize .q (sC.regs.get .rsp) = e.base + 0x51#64 := by
    rw [hsC_rsp, hsC_mem_eq]
    exact stack_slot_read_eq sPre.mem rsp0 hstackFits 112 (by decide) (e.base + 0x51#64)
  obtain ⟨hcEntry, fC, trC, hrunC_callee, hrunC_e, hclC, hfC_rip0, hfC_rsp0, hfC_cs, hfC_df, hfC_unch, hresC, fullLeaf, leafControl⟩ :=
    callee_adm_run e m a hent hadm hbound htext calleeBase hcauth hdisjCode hfetch hloaded
      sPre sC hagree hsC_live hsC_rip hsC_rsp hsC_df hsC_rdi hsC_rsi hsC_rdx hsC_mem_eq
      hsC_agree hsC_loadCallee hsC_loadCaller
  have hfC_rip : fC.rip = e.base + 0x51#64 := hfC_rip0.trans hsC_ret_val
  have hfC_rsp : fC.regs.get .rsp = rsp0 - 104#64 := by
    rw [hfC_rsp0, hsC_rsp, show (8 : Val) = 8#64 from rfl, hadd112_8]
  obtain ⟨hsC_agree_read_c, hlenC, hfC_ms, htrC_rsp, htrC_nocall, htrC_acc⟩ :=
    callee_trace_facts e m a hent hadm hbound htext calleeBase hcauth hdisjCode
      sPre sC fC trC hsC_live hsC_rip hsC_rsp hsC_df hsC_rdi hsC_rsi hsC_rdx hsC_mem_eq
      hsC_agree hsC_loadCallee hsC_loadCaller hcEntry hrunC_callee hclC hfC_rip
  have hfC_outcome := callee_outcome_of_res m a (e.cpu.regs.get .rsp - 72#64).toNat hcEntry hsC_agree_read_c
    (fC.regs.get .rax) fC.mem.read hresC
  exact ⟨fC, trC, hrunC_e, hclC, hlenC, hfC_ms, hfC_rip, hfC_rsp, hfC_df, hfC_cs,
    hfC_unch, hfC_outcome, htrC_rsp, htrC_nocall, htrC_acc, fullLeaf, leafControl⟩

private theorem callee_saved_and_out
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (calleeBase : Val)
    (sPre sC fC : Cpu)
    (hsaved_ret : sPre.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hout0 : ∀ j < 8, sPre.mem.read (addr (a.out + j)) = 0#8)
    (hsC_rsp : sC.regs.get .rsp = e.cpu.regs.get .rsp - 112#64)
    (hsC_mem_eq : sC.mem = sPre.mem.writeSize .q (e.cpu.regs.get .rsp - 112#64) (e.base + 0x51#64))
    (hsC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sC.mem.read q = m q)
    (hfC_unch : ∀ q, ¬Within (e.cpu.regs.get .rsp - 72#64).toNat 8 q →
      ¬stack (mkCalleeEnv e a.preset calleeBase sC) q → fC.mem.read q = sC.mem.read q) :
    fC.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
    fC.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
    fC.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
    fC.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
    fC.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
    fC.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
    fC.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
    (∀ q, ¬stack e q → ¬Within a.out 8 q → fC.mem.read q = m q) ∧
    (∀ j < 8, fC.mem.read (addr (a.out + j)) = 0#8) ∧
    HoldsU64 fC.mem.read a.out 0 := by
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨_hsub104_8, _hadd104_32, _hadd112_8, _hcstkFits, _hcalign, _htmpalign,
    _hdisjOutStack, hstk_sub, htmp_sub, _h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  rcases hent with ⟨_hsa, _hsfit, _hboff_al, _hboff_ge, _hbpart, _hwoff_al, _hwoff_ge, _hwpart,
    _hbidx_al, _hbidx_fit, _hbid_al, _hbid_fit, _hout_al, hout_fit, _⟩
  let tmpOut := (rsp0 - 72#64).toNat
  let calleeEnv := mkCalleeEnv e a.preset calleeBase sC
  have htmp_in_stack : ∀ q, Within tmpOut 8 q → stack e q := by
    intro q hq; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
    exact htmp_sub q hq
  have hcStack_in_stack : ∀ q, stack calleeEnv q → stack e q := by
    intro q hq
    have hq' : (q - (rsp0 - 112#64 + 8#64 - 8#64)).toNat < 8 := by
      change (q - (sC.regs.get .rsp + 8#64 - 8#64)).toNat < 8 at hq; rwa [hsC_rsp] at hq
    unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
    exact hstk_sub q hq'
  have hfC_saved := saved_slots_preserved_after_callee rsp0 hstackFits fC.mem sC.mem (fun p hnw hns => by
    apply hfC_unch p hnw
    intro hstC
    apply hns
    change (p - (sC.regs.get .rsp + 8#64 - 8#64)).toNat < 8 at hstC
    rwa [hsC_rsp] at hstC)
  have hsC_saved0 : sC.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    rw [hsC_mem_eq]
    have h0 := stack_slot_read_unwritten sPre.mem rsp0 hstackFits 0 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)
    rw [bv_sub_zero] at h0; rw [h0]; exact hsaved_ret
  have hsC_saved8 : sC.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx := by
    rw [hsC_mem_eq, stack_slot_read_unwritten sPre.mem rsp0 hstackFits 8 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)]
    exact hsaved_rbx
  have hsC_saved16 : sC.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp := by
    rw [hsC_mem_eq, stack_slot_read_unwritten sPre.mem rsp0 hstackFits 16 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)]
    exact hsaved_rbp
  have hsC_saved24 : sC.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12 := by
    rw [hsC_mem_eq, stack_slot_read_unwritten sPre.mem rsp0 hstackFits 24 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)]
    exact hsaved_r12
  have hsC_saved32 : sC.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13 := by
    rw [hsC_mem_eq, stack_slot_read_unwritten sPre.mem rsp0 hstackFits 32 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)]
    exact hsaved_r13
  have hsC_saved40 : sC.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14 := by
    rw [hsC_mem_eq, stack_slot_read_unwritten sPre.mem rsp0 hstackFits 40 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)]
    exact hsaved_r14
  have hsC_saved48 : sC.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15 := by
    rw [hsC_mem_eq, stack_slot_read_unwritten sPre.mem rsp0 hstackFits 48 112 (by decide) (by decide) (by decide) (e.base + 0x51#64)]
    exact hsaved_r15
  have hfC_unch_mem : ∀ q, ¬Within tmpOut 8 q → ¬stack calleeEnv q → fC.mem.read q = sC.mem.read q := by
    intro q hnw hnst
    exact hfC_unch q hnw hnst
  have hfC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → fC.mem.read q = m q := by
    intro q hns hno
    rw [hfC_unch_mem q (fun hw => hns (htmp_in_stack q hw)) (fun hstC => hns (hcStack_in_stack q hstC))]
    exact hsC_agree q hns hno
  have hfC_out0_bytes : ∀ j < 8, fC.mem.read (addr (a.out + j)) = 0#8 := by
    intro j hj
    have hwo := within_out_of_within_range hout_fit hj
    rw [hfC_unch_mem _ (fun hw => (hadm.stackApart _ (htmp_in_stack _ hw)).2.2 hwo)
          (fun hstC => (hadm.stackApart _ (hcStack_in_stack _ hstC)).2.2 hwo)]
    rw [hsC_mem_eq, stack_slot_write_agree e m a hbound hstackFits sPre.mem 112 (by decide) (by decide) _ _
          (fun hst => (hadm.stackApart _ hst).2.2 hwo)]
    exact hout0 j hj
  have hfC_out0 : HoldsU64 fC.mem.read a.out 0 :=
    holdsU64_zero_of_zero_bytes fC.mem.read a.out hfC_out0_bytes
  exact ⟨hfC_saved.1.trans hsC_saved0, hfC_saved.2.1.trans hsC_saved8,
    hfC_saved.2.2.1.trans hsC_saved16, hfC_saved.2.2.2.1.trans hsC_saved24,
    hfC_saved.2.2.2.2.1.trans hsC_saved32, hfC_saved.2.2.2.2.2.1.trans hsC_saved40,
    hfC_saved.2.2.2.2.2.2.trans hsC_saved48, hfC_agree, hfC_out0_bytes, hfC_out0⟩

private theorem callee_part_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hcauth : ∀ q, (q - calleeBase).toNat < (cBytes a.preset).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hdisjCode : ∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes a.preset).size))
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPre sC : Cpu)
    (hsaved_ret : sPre.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPre.mem.read q = m q)
    (hout0 : ∀ j < 8, sPre.mem.read (addr (a.out + j)) = 0#8)
    (hrbx : sPre.regs.get .rbx = addr a.state)
    (hrbp : sPre.regs.get .rbp = addr a.builderIndex)
    (hr12 : sPre.regs.get .r12 = addr a.bidAmount)
    (hr13 : sPre.regs.get .r13 = addr a.out)
    (hsC_live : sC.ms = none) (hsC_rip : sC.rip = calleeBase)
    (hsC_rsp : sC.regs.get .rsp = e.cpu.regs.get .rsp - 112#64) (hsC_df : sC.flags.df = false)
    (hsC_rdi : sC.regs.get .rdi = addr a.state) (hsC_rsi : sC.regs.get .rsi = addr a.builderIndex)
    (hsC_rdx : sC.regs.get .rdx = e.cpu.regs.get .rsp - 72#64)
    (hsC_cs : ∀ g, g ∈ sysvCalleeSaved → sC.regs.get g = sPre.regs.get g)
    (hsC_mem_eq : sC.mem = sPre.mem.writeSize .q (e.cpu.regs.get .rsp - 112#64) (e.base + 0x51#64))
    (hsC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sC.mem.read q = m q)
    (hsC_loadCallee : bytesLoaded (cBytes a.preset) calleeBase sC.mem)
    (hsC_loadCaller : bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base sC.mem) :
    ∃ (fC : Cpu) (trC : List (Val × Instr)),
      Run e.fetch sC trC fC ∧
      closes 0 trC = true ∧
      trC.length = (CalleeTrace.fullInstrs m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat)).length ∧
      fC.ms = none ∧
      fC.flags.df = false ∧
      fC.rip = e.base + 0x51#64 ∧
      fC.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      fC.regs.get .rbx = addr a.state ∧
      fC.regs.get .rbp = addr a.builderIndex ∧
      fC.regs.get .r12 = addr a.bidAmount ∧
      fC.regs.get .r13 = addr a.out ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      fC.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → fC.mem.read q = m q) ∧
      (∀ j < 8, fC.mem.read (addr (a.out + j)) = 0#8) ∧
      HoldsU64 fC.mem.read a.out 0 ∧
      ((GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
          fC.regs.get .rax = 4#64) ∧
       (∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
          fC.regs.get .rax = 0#64 ∧ HoldsU64 fC.mem.read (e.cpu.regs.get .rsp - 72#64).toNat pending)) ∧
      (∀ x ∈ observe sC (trC.map Prod.snd), x.1.regs.get .rsp = sC.regs.get .rsp) ∧
      (∀ x ∈ observe sC (trC.map Prod.snd), isCall x.2 = false) ∧
      accessList (observe sC (trC.map Prod.snd)) =
        CalleeTrace.fullAccesses m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) (sC.regs.get .rsp) ∧
      FullLeafChecked e m a sC fC trC calleeBase ∧
      LeafControlAt e m a calleeBase sC fC trC := by
  obtain ⟨fC, trC, hrunC_e, hclC, hlenC, hfC_ms, hfC_rip, hfC_rsp, hfC_df, hfC_cs,
      hfC_unch, hfC_outcome, htrC_rsp, htrC_nocall, htrC_acc, fullLeaf, leafControl⟩ :=
    callee_trace_step e m a hent hadm hbound htext calleeBase hcauth hdisjCode hfetch hloaded
      sPre sC hagree hsC_live hsC_rip hsC_rsp hsC_df hsC_rdi hsC_rsi hsC_rdx hsC_mem_eq
      hsC_agree hsC_loadCallee hsC_loadCaller
  obtain ⟨hfC_s0, hfC_s8, hfC_s16, hfC_s24, hfC_s32, hfC_s40, hfC_s48,
      hfC_agree, hfC_out0_bytes, hfC_out0⟩ :=
    callee_saved_and_out e m a hent hadm hbound calleeBase sPre sC fC
      hsaved_ret hsaved_rbx hsaved_rbp hsaved_r12 hsaved_r13 hsaved_r14 hsaved_r15
      hout0 hsC_rsp hsC_mem_eq hsC_agree hfC_unch
  have hfC_rbx : fC.regs.get .rbx = addr a.state := by
    rw [hfC_cs .rbx (by simp [sysvCalleeSaved]), hsC_cs .rbx (by simp [sysvCalleeSaved]), hrbx]
  have hfC_rbp : fC.regs.get .rbp = addr a.builderIndex := by
    rw [hfC_cs .rbp (by simp [sysvCalleeSaved]), hsC_cs .rbp (by simp [sysvCalleeSaved]), hrbp]
  have hfC_r12 : fC.regs.get .r12 = addr a.bidAmount := by
    rw [hfC_cs .r12 (by simp [sysvCalleeSaved]), hsC_cs .r12 (by simp [sysvCalleeSaved]), hr12]
  have hfC_r13 : fC.regs.get .r13 = addr a.out := by
    rw [hfC_cs .r13 (by simp [sysvCalleeSaved]), hsC_cs .r13 (by simp [sysvCalleeSaved]), hr13]
  exact ⟨fC, trC, hrunC_e, hclC, hlenC, hfC_ms, hfC_df, hfC_rip, hfC_rsp,
    hfC_rbx, hfC_rbp, hfC_r12, hfC_r13,
    hfC_s0, hfC_s8, hfC_s16, hfC_s24, hfC_s32, hfC_s40, hfC_s48,
    hfC_agree, hfC_out0_bytes, hfC_out0, hfC_outcome, htrC_rsp, htrC_nocall, htrC_acc, fullLeaf, leafControl⟩

private theorem preCall_and_callee_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hcan_cb : canonical calleeBase = true)
    (hcname : e.calleeName calleeBase = "lantern_get_pending_balance_to_withdraw_for_builder")
    (hcauth : ∀ q, (q - calleeBase).toNat < (cBytes a.preset).size →
      e.authority.readable q ∧ e.authority.executable q ∧ ¬e.authority.writable q)
    (hdisjCode : ∀ q, code e q → ¬((q - calleeBase).toNat < (cBytes a.preset).size))
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPre : Cpu)
    (_hlt : builderIndexVal m a < buildersCount m a)
    (hlive : sPre.ms = none) (hrip : sPre.rip = e.base + 0x33#64)
    (hdf : sPre.flags.df = false)
    (hrsp : sPre.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hrdi : sPre.regs.get .rdi = addr a.state)
    (hrbx : sPre.regs.get .rbx = addr a.state)
    (hrbp : sPre.regs.get .rbp = addr a.builderIndex)
    (hr12 : sPre.regs.get .r12 = addr a.bidAmount)
    (hr13 : sPre.regs.get .r13 = addr a.out)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPre.mem.read q = m q)
    (hsaved_ret : sPre.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPre.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hout0 : ∀ j < 8, sPre.mem.read (addr (a.out + j)) = 0#8)
    (indexReg : sPre.regs.get .rsi = addr (builderIndexVal m a))
    (extra : ExtraArgRegs e.cpu sPre) :
    ∃ (fc : Cpu) (trMid : List (Val × Instr)),
      Run e.fetch sPre trMid fc ∧
      (∀ trPost, closes 0 trPost = true → closes 0 (trMid ++ trPost) = true) ∧
      trMid.length = 7 + (CalleeTrace.fullInstrs m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat)).length ∧
      fc.ms = none ∧
      fc.flags.df = false ∧
      fc.rip = e.base + 0x51#64 ∧
      fc.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      fc.regs.get .rbx = addr a.state ∧
      fc.regs.get .rbp = addr a.builderIndex ∧
      fc.regs.get .r12 = addr a.bidAmount ∧
      fc.regs.get .r13 = addr a.out ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12 ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13 ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14 ∧
      fc.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15 ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → fc.mem.read q = m q) ∧
      (∀ j < 8, fc.mem.read (addr (a.out + j)) = 0#8) ∧
      HoldsU64 fc.mem.read a.out 0 ∧
      ((GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
          fc.regs.get .rax = 4#64) ∧
       (∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
          fc.regs.get .rax = 0#64 ∧ HoldsU64 fc.mem.read (e.cpu.regs.get .rsp - 72#64).toNat pending)) ∧
      (∀ x ∈ observe sPre (trMid.map Prod.snd),
        ∃ k : Nat, k ≤ 112 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe sPre (trMid.map Prod.snd)) = ["lantern_get_pending_balance_to_withdraw_for_builder"] ∧
      dataBytes e false (observe sPre (trMid.map Prod.snd)) =
        (((⟨false, addr (a.state + buildersOffset a.preset), 8⟩ ::
          CalleeTrace.fullAccesses m (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat)
            (e.cpu.regs.get .rsp - 112#64)).filter (·.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe sPre (trMid.map Prod.snd)) = [] ∧
      (∃ beforeLeaf trC sC, trMid = beforeLeaf ++ trC ∧ FullLeafChecked e m a sC fc trC calleeBase ∧
        beforeLeaf.map Prod.fst = callPCs e.base ∧ LeafControl e m a calleeBase (trC.map Prod.fst)) := by
  let disp := calleeBase - (e.base + 0x51#64)
  have hent' := hent
  rcases hent' with ⟨hsa, hsfit, _hboff_al, _hboff_ge, _hbpart, hwoff_al, hwoff_ge, hwpart,
    hbidx_al, hbidx_fit, _hbid_al, _hbid_fit, _hout_al, hout_fit, hout_state, hout_bpart, hout_wpart,
    hout_bidx, hout_bid⟩
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPre.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPre.mem hagree
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨hsub104_8, hadd104_32, hadd112_8, hcstkFits, hcalign, htmpalign,
    hdisjOutStack, hstk_sub, htmp_sub, h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  have offsetWord : sPre.mem.readSize .q (addr (a.state + buildersOffset a.preset)) = addr (buildersPartOffset m a) := by
    apply readSize_q_of_agree sPre.mem m (a.state + buildersOffset a.preset)
      (fits_builders_off a hsfit)
    intro j hj
    have hw := within_state_field_add a hsfit (builders_offset_fits a.preset) j hj
    exact hagree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inl hw))
      (fun hwo => apart_not_both hout_state hwo hw)
  obtain ⟨sC, trPre6, hlenPre6, hclPre6, hrunPre6_app, hobsPre6_app,
      hsC_live, hsC_rip, hsC_rsp, hsC_df, hsC_rdi, hsC_rsi, hsC_rdx,
      hsC_rbx, hsC_rbp, hsC_r12, hsC_r13, hsC_cs, hsC_mem_eq, hobs_rsp6, hcallsPre6, haccPre6, callPCsExact, callExtra, r9⟩ :=
    pre6_run e a hsfit htext calleeBase hcan_cb hfetch sPre rsp0 _ _ indexReg offsetWord hloadCaller hstackFits
      hlive hrip hdf hrsp hrdi hrbx hrbp hr12 hr13 hcname
  have hsC_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sC.mem.read q = m q := by
    intro q hns hno
    rw [hsC_mem_eq, stack_slot_write_agree e m a hbound hstackFits sPre.mem 112 (by decide) (by decide) _ q hns]
    exact hagree q hns hno
  have hsC_loadCallee : bytesLoaded (cBytes a.preset) calleeBase sC.mem :=
    bytesLoaded_callee_of_agree e m a hadm calleeBase hcauth hloadPair0.2 sC.mem hsC_agree
  have hsC_loadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sC.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sC.mem hsC_agree
  obtain ⟨fC, trC, hrunC_e, hclC, hlenC, hfC_ms, hfC_df, hfC_rip, hfC_rsp,
      hfC_rbx, hfC_rbp, hfC_r12, hfC_r13, hfC_s0, hfC_s8, hfC_s16, hfC_s24, hfC_s32, hfC_s40, hfC_s48,
      hfC_agree, hfC_out0_bytes, hfC_out0, hfC_outcome, htrC_rsp, htrC_nocall, htrC_acc, fullLeaf, leafControl⟩ :=
    callee_part_run e m a hent hadm hbound htext calleeBase hcauth hdisjCode hfetch hloaded
      sPre sC hsaved_ret hsaved_rbx hsaved_rbp hsaved_r12 hsaved_r13 hsaved_r14 hsaved_r15
      hagree hout0 hrbx hrbp hr12 hr13 hsC_live hsC_rip hsC_rsp hsC_df hsC_rdi hsC_rsi hsC_rdx
      hsC_cs hsC_mem_eq hsC_agree hsC_loadCallee hsC_loadCaller
  let tmpOut := (rsp0 - 72#64).toNat
  let cArgs : GetPendingBalanceToWithdrawForBuilder.Args := toCalleeArgs a tmpOut
  have htmp_in_stack : ∀ q, Within tmpOut 8 q → stack e q := by
    intro q hq; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
    exact htmp_sub q hq
  have htmpOut_fit : Fits tmpOut 8 := (fits_stack_slot rsp0 hstackFits (by decide : 72 ≤ 112)).1
  have hrunMid : Run e.fetch sPre (trPre6 ++ trC) fC := hrunPre6_app fC trC hrunC_e
  have hclMid : ∀ trPost, closes 0 trPost = true → closes 0 ((trPre6 ++ trC) ++ trPost) = true :=
    fun trPost htp => hclPre6 trC trPost hclC htp
  have hobsMid : observe sPre ((trPre6 ++ trC).map Prod.snd) =
      observe sPre (trPre6.map Prod.snd) ++ observe sC (trC.map Prod.snd) := hobsPre6_app trC
  have hobs_rsp : ∀ x ∈ observe sPre ((trPre6 ++ trC).map Prod.snd),
      ∃ k : Nat, k ≤ 112 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k := by
    intro x hx
    rw [hobsMid, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hobs_rsp6 x hx
    · exact ⟨112, by decide, by rw [htrC_rsp x hx, hsC_rsp]⟩
  have hcallsMid : calls e (observe sPre ((trPre6 ++ trC).map Prod.snd)) =
      ["lantern_get_pending_balance_to_withdraw_for_builder"] := by
    rw [hobsMid, calls_append, hcallsPre6]
    have hc_c : calls e (observe sC (trC.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx; exact htrC_nocall x hx
    rw [hc_c, List.append_nil]
  have hreadsMid : dataBytes e false (observe sPre ((trPre6 ++ trC).map Prod.snd)) =
      (((⟨false, addr (a.state + buildersOffset a.preset), 8⟩ ::
        CalleeTrace.fullAccesses m cArgs (rsp0 - 112#64)).filter (·.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    have hfilt_keep : ∀ (da : DataAccess) (xs : List DataAccess), da.write = false →
        (da :: xs).filter (·.write == false) = da :: xs.filter (·.write == false) := by
      intro da xs hw; simp [hw]
    have hfilt_drop : ∀ (da : DataAccess) (xs : List DataAccess), da.write = true →
        (da :: xs).filter (·.write == false) = xs.filter (·.write == false) := by
      intro da xs hw; simp [hw]
    have hrsp0_eq : rsp0 = e.cpu.regs.get .rsp := rfl
    rw [hobsMid, dataBytes_filter_accessList, show ∀ l1 l2, accessList (l1 ++ l2) = accessList l1 ++ accessList l2 from
        fun _ _ => List.flatMap_append, haccPre6, htrC_acc, hsC_rsp,
        List.cons_append, List.cons_append, List.nil_append,
        hfilt_keep _ _ rfl, hfilt_drop _ _ rfl, ← hfilt_keep _ _ rfl, hrsp0_eq]
  have hwritesMid : dataBytes e true (observe sPre ((trPre6 ++ trC).map Prod.snd)) = [] := by
    rw [hobsMid, dataBytes_append]
    have hwPre : dataBytes e true (observe sPre (trPre6.map Prod.snd)) = [] := by
      rw [dataBytes_filter_accessList, haccPre6, List.filter_eq_nil_iff]
      intro q hq
      change q ∈ ((([⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
        ⟨true, rsp0 - 112#64, 8⟩].filter (·.write == true)).flatMap DataAccess.addresses)) at hq
      have hq' : q ∈ ({ write := true, address := rsp0 - 112#64, bytes := 8 } : DataAccess).addresses := by
        simpa using hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq'
      rcases hq' with ⟨j, hj, rfl⟩
      have hst : stack e (rsp0 - 112#64 + BitVec.ofNat 64 j) := by
        unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
        exact h112j_sub j hj
      simp [hst]
    have hwC : dataBytes e true (observe sC (trC.map Prod.snd)) = [] := by
      rw [dataBytes_filter_accessList, htrC_acc, hsC_rsp, List.filter_eq_nil_iff]
      intro q hq
      simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hq
      rcases hq with ⟨da, ⟨hda, hwr⟩, hqa⟩
      have hwin : Within tmpOut 8 q := fullAccesses_writes_within m cArgs (rsp0 - 112#64) htmpOut_fit da hda hwr q hqa
      simp [htmp_in_stack q hwin]
    rw [hwPre, hwC]; rfl
  refine ⟨fC, trPre6 ++ trC, hrunMid, hclMid, ?_, hfC_ms, hfC_df, hfC_rip, hfC_rsp,
    hfC_rbx, hfC_rbp, hfC_r12, hfC_r13,
    hfC_s0, hfC_s8, hfC_s16, hfC_s24, hfC_s32, hfC_s40, hfC_s48,
    hfC_agree, hfC_out0_bytes, hfC_out0, hfC_outcome, hobs_rsp, hcallsMid, hreadsMid, hwritesMid, ⟨trPre6, trC, sC, rfl, fullLeaf, callPCsExact,
      sC, fC, trC, leafControl, rfl, hsC_rip, hsC_rsp, hsC_df, extra.trans callExtra, r9⟩⟩
  simp only [hlenPre6, List.length_append, hlenC]


/-! ### Postcall Execution (`0x51 .. 0xd3`) -/

private theorem returned_of_epilogue
    (e : Contract.Env) (f : Cpu) (s : Cpu) (rsp0 : Val)
    (hrsp0 : rsp0 = e.cpu.regs.get .rsp)
    (_hs_mem : f.mem = s.mem)
    (hf_rip : f.rip = s.mem.readSize .q rsp0)
    (hf_rsp : f.regs.get .rsp = rsp0 + 8#64)
    (hf_df : f.flags.df = false)
    (hf_r15 : f.regs.get .r15 = s.mem.readSize .q (rsp0 - 48#64))
    (hf_r14 : f.regs.get .r14 = s.mem.readSize .q (rsp0 - 40#64))
    (hf_r13 : f.regs.get .r13 = s.mem.readSize .q (rsp0 - 32#64))
    (hf_r12 : f.regs.get .r12 = s.mem.readSize .q (rsp0 - 24#64))
    (hf_rbp : f.regs.get .rbp = s.mem.readSize .q (rsp0 - 16#64))
    (hf_rbx : f.regs.get .rbx = s.mem.readSize .q (rsp0 - 8#64))
    (_hf_other : ∀ g, g ∈ sysvCalleeSaved → g ≠ .r15 → g ≠ .r14 → g ≠ .r13 → g ≠ .r12 → g ≠ .rbp → g ≠ .rbx →
      f.regs.get g = s.regs.get g)
    (hret : s.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0)
    (hrbx : s.mem.readSize .q (rsp0 - 8#64) = e.cpu.regs.get .rbx)
    (hrbp : s.mem.readSize .q (rsp0 - 16#64) = e.cpu.regs.get .rbp)
    (hr12 : s.mem.readSize .q (rsp0 - 24#64) = e.cpu.regs.get .r12)
    (hr13 : s.mem.readSize .q (rsp0 - 32#64) = e.cpu.regs.get .r13)
    (hr14 : s.mem.readSize .q (rsp0 - 40#64) = e.cpu.regs.get .r14)
    (hr15 : s.mem.readSize .q (rsp0 - 48#64) = e.cpu.regs.get .r15) :
    Returned e f := by
  subst hrsp0
  refine ⟨by rw [hf_rip, hret], hf_rsp, ?_, hf_df⟩
  intro g hg
  simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hf_rbx, hrbx]
  · rw [hf_rbp, hrbp]
  · rw [hf_r12, hr12]
  · rw [hf_r13, hr13]
  · rw [hf_r14, hr14]
  · rw [hf_r15, hr15]

private def postReads (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => []
  | some pending =>
    let hdr : List DataAccess :=
      [⟨false, addr a.builderIndex, 8⟩,
       ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
       ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩]
    if 2 ^ 64 ≤ minDepositAmount + pending then hdr
    else if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then hdr
    else hdr ++ [⟨false, addr a.bidAmount, 8⟩]

private def postWrites (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => []
  | some pending =>
    if 2 ^ 64 ≤ minDepositAmount + pending then []
    else if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then []
    else [⟨true, addr a.out, 8⟩]

private def postSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => 10
  | some pending =>
    if 2 ^ 64 ≤ minDepositAmount + pending then 22
    else if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then 24
    else 29

private theorem postSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    postSteps m a ≤ 29 := by
  unfold postSteps
  cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => simp
  | some pending =>
    by_cases h1 : 2 ^ 64 ≤ minDepositAmount + pending
    · simp [h1]
    · by_cases h2 : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
      · simp [h1, h2]
      · simp [h1, h2]

private theorem holdsU64_of_write_val (mem : Mem) (a : Nat) (hfit : Fits a 8)
    (v : Nat) (hv : v < 2 ^ 64) :
    HoldsU64 (mem.writeSize .q (addr a) (BitVec.ofNat 64 v)).read a v := by
  refine ⟨hv, ?_⟩
  unfold u64At
  have hle := readLE_writeN mem a 8 (BitVec.ofNat 64 v) hfit (by decide)
  change readLE (mem.writeN (addr a) (BitVec.ofNat 64 v) 8).read a 8 = v
  rw [hle]
  simp [BitVec.toNat_ofNat, show (256 : Nat) ^ 8 = 2 ^ 64 from by decide, Nat.mod_eq_of_lt hv]

private def afterCallPCs (base : Val) : List Val :=
  bytePCs base [0x51, 0x54, 0x56, 0x59, 0x5d, 0x64, 0x66, 0x6a, 0x71, 0x74, 0x78, 0x7f]

private def overflowPCs (base : Val) : List Val :=
  bytePCs base [0x84, 0xac] ++ epiloguePCs base 0xb1

private def nonOverflowPCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) (pending : Nat) : List Val :=
  bytePCs base [0x84, 0x86] ++
    (if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then bytePCs base [0x89, 0x9b]
      else bytePCs base [0x89, 0x8b, 0x8e, 0x90, 0x94, 0x97, 0x9b]) ++ epiloguePCs base 0x9d

private def postPCs (base : Val) (m : Lantern.Reference.Memory) (a : Args) : List Val :=
  match GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none => bytePCs base [0x51, 0x54] ++ epiloguePCs base 0x9d
  | some pending => afterCallPCs base ++
      if 2 ^ 64 ≤ minDepositAmount + pending then overflowPCs base
      else nonOverflowPCs base m a pending

private theorem postcall_prefix12_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost : Cpu)
    (hlt : builderIndexVal m a < buildersCount m a)
    (hlive : sPost.ms = none) (hrip : sPost.rip = e.base + 0x51#64)
    (hdf : sPost.flags.df = false)
    (hrsp : sPost.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hrbx : sPost.regs.get .rbx = addr a.state)
    (hrbp : sPost.regs.get .rbp = addr a.builderIndex)
    (hr12 : sPost.regs.get .r12 = addr a.bidAmount)
    (hr13 : sPost.regs.get .r13 = addr a.out)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (pending : Nat)
    (hrax0 : sPost.regs.get .rax = 0#64)
    (htmp_hold : HoldsU64 sPost.mem.read (e.cpu.regs.get .rsp - 72#64).toNat pending) :
    ∃ (s12 : Cpu) (tr12 : List (Val × Instr)),
      (∀ f trTail, Run e.fetch s12 trTail f → Run e.fetch sPost (tr12 ++ trTail) f) ∧
      (∀ trTail, closes 0 trTail = true → closes 0 (tr12 ++ trTail) = true) ∧
      tr12.length = 12 ∧
      (∀ trTail, observe sPost ((tr12 ++ trTail).map Prod.snd) =
        observe sPost (tr12.map Prod.snd) ++ observe s12 (trTail.map Prod.snd)) ∧
      s12.ms = none ∧
      s12.rip = e.base + BitVec.ofNat 64 0x84 ∧
      s12.mem = sPost.mem ∧
      s12.flags.df = false ∧
      s12.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      s12.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending) ∧
      s12.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) ∧
      s12.regs.get .r12 = addr a.bidAmount ∧
      s12.regs.get .r13 = addr a.out ∧
      Cc.eval .b s12.flags = decide (2 ^ 64 ≤ minDepositAmount + pending) ∧
      (∀ x ∈ observe sPost (tr12.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe sPost (tr12.map Prod.snd)) = [] ∧
      dataBytes e false (observe sPost (tr12.map Prod.snd)) =
        ((([⟨false, addr a.builderIndex, 8⟩,
            ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
            ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
            ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩].filter
              (·.write == false)).flatMap DataAccess.addresses).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe sPost (tr12.map Prod.snd)) = [] ∧
      tr12.map Prod.fst = afterCallPCs e.base := by
  let disp := calleeBase - (e.base + 0x51#64)
  rcases hent with ⟨_hsa, hsfit, _hboff_al, _hboff_ge, hbpart, _hwoff_al, _hwoff_ge, _hwpart,
    _hbidx_al, hbidx_fit, _hbid_al, _hbid_fit, _hout_al, _hout_fit, hout_state, hout_bpart, _hout_wpart,
    hout_bidx, _hout_bid⟩
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPost.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPost.mem hagree
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨_hsub104_8, hadd104_32, _hadd112_8, _hcstkFits, _hcalign, _htmpalign,
    _hdisjOutStack, _hstk_sub, htmp_sub, _h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest :=
    fun _ _ _ => rfl
  -- 0x51: test %rax, %rax
  have hf51 : e.fetch sPost = some iTestRax := by
    rw [hfetch]; exact fetch_caller_lift sPost 0x51 iTestRax hloadCaller hrip rfl (by decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step iTestRax sPost := ⟨_, rfl⟩
  have hst1 := step_test_reg_reg_q sPost .rax .rax 3 hlive; rw [← hs1_def] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_regs, hs1_rip', hs1_df', hs1_fl⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 0x54 := by
    rw [hs1_rip', hrip]; exact bv_add_ofNat e.base 0x51 3
  have hs1_load : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem := hs1_mem ▸ hloadCaller
  have hs1_df : s1.flags.df = false := by rw [hs1_df', hdf]
  have hs1_rsp : s1.regs.get .rsp = rsp0 - 104#64 := by rw [hs1_regs, hrsp]
  have hf54 : e.fetch s1 = some iJneErr := by
    rw [hfetch]; exact fetch_caller_lift s1 0x54 iJneErr hs1_load hs1_rip rfl (by decide)
  have hev54 : Cc.eval .ne s1.flags = false := by
    rw [hs1_fl, cc_ne_test_self_q, hrax0]; decide
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step iJneErr s1 := ⟨_, rfl⟩
  have hst2 := step_jcc_fall .ne 0x47#64 2 s1 hs1_live hev54; rw [← hs2_def] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip', hs2_df', hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 0x56 := by
    rw [hs2_rip', hs1_rip]; exact bv_add_ofNat e.base 0x54 2
  have hs2_mem_eq : s2.mem = sPost.mem := by rw [hs2_mem, hs1_mem]
  have hs2_load : bytesLoaded (linkedBytes a.preset disp) e.base s2.mem := hs2_mem_eq ▸ hloadCaller
  have hs2_df : s2.flags.df = false := by rw [hs2_df', hs1_df]
  have hs2_rsp : s2.regs.get .rsp = rsp0 - 104#64 := by rw [hs2_regs, hs1_rsp]
  have hs2_rbx : s2.regs.get .rbx = addr a.state := by rw [hs2_regs, hs1_regs, hrbx]
  have hs2_rbp : s2.regs.get .rbp = addr a.builderIndex := by rw [hs2_regs, hs1_regs, hrbp]
  have hs2_r12 : s2.regs.get .r12 = addr a.bidAmount := by rw [hs2_regs, hs1_regs, hr12]
  have hs2_r13 : s2.regs.get .r13 = addr a.out := by rw [hs2_regs, hs1_regs, hr13]
  -- 0x56: mov rdi, rbx
  have hf56 : e.fetch s2 = some iMovRdiRbx := by
    rw [hfetch]; exact fetch_caller_lift s2 0x56 iMovRdiRbx hs2_load hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step iMovRdiRbx s2 := ⟨_, rfl⟩
  have hst3 := step_mov_reg_reg_q s2 .rdi .rbx 3 hs2_live; rw [← hs3_def] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_df', hs3_rdi', hs3_other⟩ := hst3
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 0x59 := by
    rw [hs3_rip', hs2_rip]; exact bv_add_ofNat e.base 0x56 3
  have hs3_mem_eq : s3.mem = sPost.mem := by rw [hs3_mem, hs2_mem_eq]
  have hs3_load : bytesLoaded (linkedBytes a.preset disp) e.base s3.mem := hs3_mem_eq ▸ hloadCaller
  have hs3_rdi : s3.regs.get .rdi = addr a.state := by rw [hs3_rdi', hs2_rbx]
  have hs3_rbp : s3.regs.get .rbp = addr a.builderIndex := by rw [hs3_other .rbp (by decide), hs2_rbp]
  -- 0x59: mov (%rbp), %rsi
  have hf59 : e.fetch s3 = some iLdIdx := by
    rw [hfetch]; exact fetch_caller_lift s3 0x59 iLdIdx hs3_load hs3_rip rfl (by decide)
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step iLdIdx s3 := ⟨_, rfl⟩
  have hst4 := step_mov_reg_mem_q s3 .rsi { base := some .rbp } 4 hs3_live rfl; rw [← hs4_def] at hst4
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df', hs4_rsi', hs4_other⟩ := hst4
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 0x5d := by
    rw [hs4_rip', hs3_rip]; exact bv_add_ofNat e.base 0x59 4
  have hs4_mem_eq : s4.mem = sPost.mem := by rw [hs4_mem, hs3_mem_eq]
  have hs4_load : bytesLoaded (linkedBytes a.preset disp) e.base s4.mem := hs4_mem_eq ▸ hloadCaller
  have hea59 : ({ base := some .rbp } : Ea).addr s3 (s3.rip + 4#64) = addr a.builderIndex := by
    simp [Ea.addr, Ea.offset, hs3_rbp]
  have hs4_rsi : s4.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by
    rw [hs4_rsi', hea59]
    exact readSize_q_of_agree s3.mem m a.builderIndex hbidx_fit fun j hj => by
      rw [hs3_mem_eq]
      have hw := within_out_of_within_range hbidx_fit hj
      exact hagree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
        (fun hwo => apart_not_both hout_bidx hwo hw)
  have hs4_rdi : s4.regs.get .rdi = addr a.state := by rw [hs4_other .rdi (by decide), hs3_rdi]
  -- 0x5d: cmp buildersCount(%rdi), %rsi
  have hf5d : e.fetch s4 = some (iCmpCnt a.preset) := by
    rw [hfetch]; exact fetch_caller_lift s4 0x5d (iCmpCnt a.preset) hs4_load hs4_rip rfl (by dsimp [iCmpCnt]; decide)
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step (iCmpCnt a.preset) s4 := ⟨_, rfl⟩
  have hst5 := step_cmp_reg_mem_q s4 .rsi
    { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } 7 hs4_live rfl
  rw [← hs5_def] at hst5
  obtain ⟨hs5_live, hs5_mem, hs5_regs, hs5_rip', hs5_df', hs5_flags⟩ := hst5
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 0x64 := by
    rw [hs5_rip', hs4_rip]; exact bv_add_ofNat e.base 0x5d 7
  have hs5_mem_eq : s5.mem = sPost.mem := by rw [hs5_mem, hs4_mem_eq]
  have hs5_load : bytesLoaded (linkedBytes a.preset disp) e.base s5.mem := hs5_mem_eq ▸ hloadCaller
  have hea5d : ({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr
      s4 (s4.rip + 7#64) = addr (a.state + buildersCountOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hs4_rdi]
    have hlt_off : a.state + buildersCountOffset a.preset < 2 ^ 64 := by
      unfold Fits at hsfit; have := builders_count_offset_fits a.preset; omega
    simpa [addr] using addr_add_nat a.state (buildersCountOffset a.preset) hlt_off
  have hread_cnt : s4.mem.readSize .q (({ base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) } : Ea).addr
      s4 (s4.rip + 7#64)) = BitVec.ofNat 64 (buildersCount m a) := by
    rw [hea5d]
    exact readSize_q_of_agree s4.mem m (a.state + buildersCountOffset a.preset)
      (fits_builders_cnt a hsfit) fun j hj => by
        rw [hs4_mem_eq]
        have hw := within_state_field_add a hsfit (builders_count_offset_fits a.preset) j hj
        exact hagree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inl hw))
          (fun hwo => apart_not_both hout_state hwo hw)
  have hcc64 : Cc.eval .ae s5.flags = false := by
    rw [hs5_flags, cc_ae_of_sub_q, hs4_rsi, hread_cnt]
    have h1 : builderIndexVal m a < 2 ^ 64 := Helpers.Mem.u64At_lt m _
    have h2 : buildersCount m a < 2 ^ 64 := Helpers.Mem.u64At_lt m _
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    apply decide_eq_false; omega
  -- 0x64: jae (fall through)
  have hf64 : e.fetch s5 = some iJae2 := by
    rw [hfetch]; exact fetch_caller_lift s5 0x64 iJae2 hs5_load hs5_rip rfl (by decide)
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = X86.step iJae2 s5 := ⟨_, rfl⟩
  have hst6 := step_jcc_fall .ae 0x5a#64 2 s5 hs5_live hcc64; rw [← hs6_def] at hst6
  obtain ⟨hs6_live, hs6_mem, hs6_rip', hs6_df', hs6_regs⟩ := hst6
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 0x66 := by
    rw [hs6_rip', hs5_rip]; exact bv_add_ofNat e.base 0x64 2
  have hs6_mem_eq : s6.mem = sPost.mem := by rw [hs6_mem, hs5_mem_eq]
  have hs6_load : bytesLoaded (linkedBytes a.preset disp) e.base s6.mem := hs6_mem_eq ▸ hloadCaller
  have hs6_rsi : s6.regs.get .rsi = BitVec.ofNat 64 (builderIndexVal m a) := by rw [hs6_regs, hs5_regs, hs4_rsi]
  have hs6_rdi : s6.regs.get .rdi = addr a.state := by rw [hs6_regs, hs5_regs, hs4_rdi]
  -- 0x66: imul $0x60, %rsi, %r9
  have hf66 : e.fetch s6 = some iImul := by
    rw [hfetch]; exact fetch_caller_lift s6 0x66 iImul hs6_load hs6_rip rfl (by decide)
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = X86.step iImul s6 := ⟨_, rfl⟩
  have hst7 := step_imul_r9_rsi s6 hs6_live; rw [← hs7_def] at hst7
  obtain ⟨hs7_live, hs7_mem, hs7_rip', hs7_df', hs7_r9', hs7_other⟩ := hst7
  have hs7_rip : s7.rip = e.base + BitVec.ofNat 64 0x6a := by
    rw [hs7_rip', hs6_rip]; exact bv_add_ofNat e.base 0x66 4
  have hs7_mem_eq : s7.mem = sPost.mem := by rw [hs7_mem, hs6_mem_eq]
  have hs7_load : bytesLoaded (linkedBytes a.preset disp) e.base s7.mem := hs7_mem_eq ▸ hloadCaller
  have hmul_le : builderMemBytes * builderIndexVal m a + builderMemBytes ≤ builderMemBytes * buildersCount m a := by
    calc builderMemBytes * builderIndexVal m a + builderMemBytes
        = builderMemBytes * builderIndexVal m a + builderMemBytes * 1 := by rw [Nat.mul_one]
      _ = builderMemBytes * (builderIndexVal m a + 1) := by rw [← Nat.mul_add]
      _ ≤ builderMemBytes * buildersCount m a := Nat.mul_le_mul_left _ hlt
  have hmul_fit : builderIndexVal m a * builderMemBytes < 2 ^ 64 := by
    unfold Fits at hbpart
    have hcomm : builderIndexVal m a * builderMemBytes = builderMemBytes * builderIndexVal m a := Nat.mul_comm _ _
    have hbm : 0 < builderMemBytes := by unfold builderMemBytes; decide
    omega
  have hidx_small : builderIndexVal m a < 2 ^ 63 := by
    unfold builderMemBytes at hmul_fit; omega
  have hs7_r9 : s7.regs.get .r9 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a) := by
    rw [hs7_r9', hs6_rsi, imulPair_q_of_small _ _ hidx_small (by unfold builderMemBytes; decide), Nat.mul_comm]
  have hs7_rdi : s7.regs.get .rdi = addr a.state := by rw [hs7_other .rdi (by decide), hs6_rdi]
  -- 0x6a: add buildersOffset(%rdi), %r9
  have hf6a : e.fetch s7 = some (iAddOff a.preset) := by
    rw [hfetch]; exact fetch_caller_lift s7 0x6a (iAddOff a.preset) hs7_load hs7_rip rfl (by dsimp [iAddOff]; decide)
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = X86.step (iAddOff a.preset) s7 := ⟨_, rfl⟩
  have hst8 := step_add_reg_mem_q s7 .r9
    { base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } 7 hs7_live rfl
  rw [← hs8_def] at hst8
  obtain ⟨hs8_live, hs8_mem, hs8_rip', hs8_df', _hs8_fl, hs8_r9', hs8_other⟩ := hst8
  have hs8_rip : s8.rip = e.base + BitVec.ofNat 64 0x71 := by
    rw [hs8_rip', hs7_rip]; exact bv_add_ofNat e.base 0x6a 7
  have hs8_mem_eq : s8.mem = sPost.mem := by rw [hs8_mem, hs7_mem_eq]
  have hs8_load : bytesLoaded (linkedBytes a.preset disp) e.base s8.mem := hs8_mem_eq ▸ hloadCaller
  have hea6a : ({ base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } : Ea).addr
      s7 (s7.rip + 7#64) = addr (a.state + buildersOffset a.preset) := by
    simp only [Ea.addr, Ea.offset, hs7_rdi]
    have hlt_off : a.state + buildersOffset a.preset < 2 ^ 64 := by
      unfold Fits at hsfit; have := builders_offset_fits a.preset; omega
    simpa [addr] using addr_add_nat a.state (buildersOffset a.preset) hlt_off
  have hread_off : s7.mem.readSize .q (({ base := some .rdi, disp := BitVec.ofNat 64 (buildersOffset a.preset) } : Ea).addr
      s7 (s7.rip + 7#64)) = BitVec.ofNat 64 (buildersPartOffset m a) := by
    rw [hea6a]
    exact readSize_q_of_agree s7.mem m (a.state + buildersOffset a.preset)
      (fits_builders_off a hsfit) fun j hj => by
        rw [hs7_mem_eq]
        have hw := within_state_field_add a hsfit (builders_offset_fits a.preset) j hj
        exact hagree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inl hw))
          (fun hwo => apart_not_both hout_state hwo hw)
  have hs8_r9 : s8.regs.get .r9 = BitVec.ofNat 64 (builderMemBytes * builderIndexVal m a + buildersPartOffset m a) := by
    rw [hs8_r9', hs7_r9, hread_off]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hs8_rdi : s8.regs.get .rdi = addr a.state := by rw [hs8_other .rdi (by decide), hs7_rdi]
  -- 0x71: add %rdi, %r9
  have hf71 : e.fetch s8 = some iAddRdiR9 := by
    rw [hfetch]; exact fetch_caller_lift s8 0x71 iAddRdiR9 hs8_load hs8_rip rfl (by decide)
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = X86.step iAddRdiR9 s8 := ⟨_, rfl⟩
  have hst9 := step_add_reg_reg_q s8 .r9 .rdi 3 hs8_live; rw [← hs9_def] at hst9
  obtain ⟨hs9_live, hs9_mem, hs9_rip', hs9_df', hs9_r9', hs9_other⟩ := hst9
  have hs9_rip : s9.rip = e.base + BitVec.ofNat 64 0x74 := by
    rw [hs9_rip', hs8_rip]; exact bv_add_ofNat e.base 0x71 3
  have hs9_mem_eq : s9.mem = sPost.mem := by rw [hs9_mem, hs8_mem_eq]
  have hs9_load : bytesLoaded (linkedBytes a.preset disp) e.base s9.mem := hs9_mem_eq ▸ hloadCaller
  have hba_lt : a.state + buildersPartOffset m a + builderMemBytes * builderIndexVal m a < 2 ^ 64 := by
    unfold Fits at hbpart; have hbm : 0 < builderMemBytes := by unfold builderMemBytes; decide
    omega
  have hs9_r9 : s9.regs.get .r9 = addr (builderAddr m a (builderIndexVal m a)) := by
    rw [hs9_r9', hs8_r9, hs8_rdi]
    unfold builderAddr addr
    have hbv_add : ∀ x y z : Nat, x + y + z < 2 ^ 64 →
        BitVec.ofNat 64 (z + y) + BitVec.ofNat 64 x = BitVec.ofNat 64 (x + y + z) := by
      intro x y z hlt_xyz
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt_xyz]
      omega
    exact hbv_add a.state (buildersPartOffset m a) (builderMemBytes * builderIndexVal m a) hba_lt
  -- 0x74: mov 0x48(%r9), %rcx
  have hf74 : e.fetch s9 = some iLdBal := by
    rw [hfetch]; exact fetch_caller_lift s9 0x74 iLdBal hs9_load hs9_rip rfl (by decide)
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = X86.step iLdBal s9 := ⟨_, rfl⟩
  have hst10 := step_mov_reg_mem_q s9 .rcx { base := some .r9, disp := 0x48#64 } 4 hs9_live rfl
  rw [← hs10_def] at hst10
  obtain ⟨hs10_live, hs10_mem, hs10_rip', hs10_df', hs10_rcx', hs10_other⟩ := hst10
  have hs10_rip : s10.rip = e.base + BitVec.ofNat 64 0x78 := by
    rw [hs10_rip', hs9_rip]; exact bv_add_ofNat e.base 0x74 4
  have hs10_mem_eq : s10.mem = sPost.mem := by rw [hs10_mem, hs9_mem_eq]
  have hs10_load : bytesLoaded (linkedBytes a.preset disp) e.base s10.mem := hs10_mem_eq ▸ hloadCaller
  have hea74 : ({ base := some .r9, disp := 0x48#64 } : Ea).addr s9 (s9.rip + 4#64) =
      addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset) := by
    simp only [Ea.addr, Ea.offset, hs9_r9]
    have hbfit := fits_builder_balance m a hbpart hlt
    have hlt_b : builderAddr m a (builderIndexVal m a) + builderBalanceOffset < 2 ^ 64 := by
      unfold Fits at hbfit; omega
    simpa [addr, builderBalanceOffset] using addr_add_nat (builderAddr m a (builderIndexVal m a)) 0x48 hlt_b
  have hs10_rcx : s10.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hs10_rcx', hea74]
    exact readSize_q_of_agree s9.mem m (builderAddr m a (builderIndexVal m a) + builderBalanceOffset)
      (fits_builder_balance m a hbpart hlt) fun j hj => by
        rw [hs9_mem_eq]
        have hw := within_builder_balance_add m a hbpart hlt j hj
        exact hagree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inr (Or.inl hw)))
          (fun hwo => apart_not_both hout_bpart hwo hw)
  -- 0x78: mov $minDepositAmount, %rax
  have hf78 : e.fetch s10 = some iMovMin := by
    rw [hfetch]; exact fetch_caller_lift s10 0x78 iMovMin hs10_load hs10_rip rfl (by decide)
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = X86.step iMovMin s10 := ⟨_, rfl⟩
  have hst11 := step_mov_reg_imm_q s10 .rax (BitVec.ofNat 64 minDepositAmount) 7 hs10_live
  rw [← hs11_def] at hst11
  obtain ⟨hs11_live, hs11_mem, hs11_rip', hs11_df', hs11_rax, hs11_other⟩ := hst11
  have hs11_rip : s11.rip = e.base + BitVec.ofNat 64 0x7f := by
    rw [hs11_rip', hs10_rip]; exact bv_add_ofNat e.base 0x78 7
  have hs11_mem_eq : s11.mem = sPost.mem := by rw [hs11_mem, hs10_mem_eq]
  have hs11_load : bytesLoaded (linkedBytes a.preset disp) e.base s11.mem := hs11_mem_eq ▸ hloadCaller
  have hs11_rcx : s11.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hs11_other .rcx (by decide), hs10_rcx]
  have hs11_rsp : s11.regs.get .rsp = rsp0 - 104#64 := by
    rw [hs11_other .rsp (by decide), hs10_other .rsp (by decide), hs9_other .rsp (by decide),
        hs8_other .rsp (by decide), hs7_other .rsp (by decide), hs6_regs, hs5_regs,
        hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]
  -- 0x7f: add 0x20(%rsp), %rax
  have hf7f : e.fetch s11 = some iAddPend := by
    rw [hfetch]; exact fetch_caller_lift s11 0x7f iAddPend hs11_load hs11_rip rfl (by decide)
  obtain ⟨s12, hs12_def⟩ : ∃ s12, s12 = X86.step iAddPend s11 := ⟨_, rfl⟩
  have hst12 := step_add_reg_mem_q s11 .rax { base := some .rsp, disp := 0x20#64 } 5 hs11_live rfl
  rw [← hs12_def] at hst12
  obtain ⟨hs12_live, hs12_mem, hs12_rip', hs12_df', hs12_fl, hs12_rax', hs12_other⟩ := hst12
  have hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x84 := by
    rw [hs12_rip', hs11_rip]; exact bv_add_ofNat e.base 0x7f 5
  have hs12_mem_eq : s12.mem = sPost.mem := by rw [hs12_mem, hs11_mem_eq]
  have hs12_load : bytesLoaded (linkedBytes a.preset disp) e.base s12.mem := hs12_mem_eq ▸ hloadCaller
  have hea7f : ({ base := some .rsp, disp := 0x20#64 } : Ea).addr s11 (s11.rip + 5#64) = rsp0 - 72#64 := by
    simp only [Ea.addr, Ea.offset, hs11_rsp]; dsimp; rw [BitVec.add_zero]; exact hadd104_32
  have htmp_fit : Fits (rsp0 - 72#64).toNat 8 := (fits_stack_slot rsp0 hstackFits (by decide : 72 ≤ 112)).1
  have hread_pend : s11.mem.readSize .q (({ base := some .rsp, disp := 0x20#64 } : Ea).addr s11 (s11.rip + 5#64)) =
      BitVec.ofNat 64 pending := by
    rw [hea7f, hs11_mem_eq]
    exact readSize_q_of_holdsU64_val sPost.mem (rsp0 - 72#64) pending htmp_fit htmp_hold
  have hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending) := by
    rw [hs12_rax', hs11_rax, hread_pend]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.add_mod _ _ _).symm
  have hs12_rcx : s12.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by
    rw [hs12_other .rcx (by decide), hs11_rcx]
  have hs12_rsp : s12.regs.get .rsp = rsp0 - 104#64 := by rw [hs12_other .rsp (by decide), hs11_rsp]
  have hs12_df : s12.flags.df = false := by
    rw [hs12_df', hs11_df', hs10_df', hs9_df', hs8_df', hs7_df', hs6_df', hs5_df',
        hs4_df', hs3_df', hs2_df]
  have hcc84 : Cc.eval .b s12.flags = decide (2 ^ 64 ≤ minDepositAmount + pending) := by
    rw [hs12_fl, cc_b_of_add_q, hs11_rax, hread_pend]
    have hmin_lt : minDepositAmount < 2 ^ 64 := by unfold minDepositAmount; decide
    have hpend_lt : pending < 2 ^ 64 := htmp_hold.1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin_lt, Nat.mod_eq_of_lt hpend_lt]
  have hf84 : e.fetch s12 = some iJbOv := by
    rw [hfetch]; exact fetch_caller_lift s12 0x84 iJbOv hs12_load hs12_rip rfl (by decide)
  -- Shared helper for non-stack register / memory preservation up to s12
  have hpre12_df : hs12_df = hs12_df := rfl
  have hpre12_r12 : s12.regs.get .r12 = addr a.bidAmount := by
    rw [hs12_other .r12 (by decide), hs11_other .r12 (by decide), hs10_other .r12 (by decide),
        hs9_other .r12 (by decide), hs8_other .r12 (by decide), hs7_other .r12 (by decide),
        hs6_regs, hs5_regs, hs4_other .r12 (by decide), hs3_other .r12 (by decide), hs2_r12]
  have hpre12_r13 : s12.regs.get .r13 = addr a.out := by
    rw [hs12_other .r13 (by decide), hs11_other .r13 (by decide), hs10_other .r13 (by decide),
        hs9_other .r13 (by decide), hs8_other .r13 (by decide), hs7_other .r13 (by decide),
        hs6_regs, hs5_regs, hs4_other .r13 (by decide), hs3_other .r13 (by decide), hs2_r13]
  -- Observe list for sPost .. s11 (11 instructions, identical up to 0x84)
  let obs12 : List (Cpu × Instr) :=
    [(sPost, iTestRax), (s1, iJneErr), (s2, iMovRdiRbx), (s3, iLdIdx), (s4, iCmpCnt a.preset),
     (s5, iJae2), (s6, iImul), (s7, iAddOff a.preset), (s8, iAddRdiR9), (s9, iLdBal),
     (s10, iMovMin), (s11, iAddPend)]
  have hobs12_rsp : ∀ x ∈ obs12, ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k := by
    intro x hx
    simp only [obs12, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨104, by decide, hrsp⟩
    · exact ⟨104, by decide, hs1_rsp⟩
    · exact ⟨104, by decide, hs2_rsp⟩
    · exact ⟨104, by decide, by rw [hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs6_regs, hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs7_other .rsp (by decide), hs6_regs, hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs8_other .rsp (by decide), hs7_other .rsp (by decide), hs6_regs, hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs9_other .rsp (by decide), hs8_other .rsp (by decide), hs7_other .rsp (by decide), hs6_regs, hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, by rw [hs10_other .rsp (by decide), hs9_other .rsp (by decide), hs8_other .rsp (by decide), hs7_other .rsp (by decide), hs6_regs, hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]⟩
    · exact ⟨104, by decide, hs11_rsp⟩
  have hcalls12 : calls e obs12 = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [obs12, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hacc12 : accessList obs12 =
      [⟨false, addr a.builderIndex, 8⟩,
       ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
       ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
       ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩,
       ⟨false, rsp0 - 72#64, 8⟩] := by
    have ha3 : accessOf iLdIdx s3 = [⟨false, addr a.builderIndex, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea59
    have ha4 : accessOf (iCmpCnt a.preset) s4 = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea5d
    have ha7 : accessOf (iAddOff a.preset) s7 = [⟨false, addr (a.state + buildersOffset a.preset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea6a
    have ha9 : accessOf iLdBal s9 = [⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea74
    have ha11 : accessOf iAddPend s11 = [⟨false, rsp0 - 72#64, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea7f
    simp only [obs12, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ha3, ha4, ha7, ha9, ha11,
      show accessOf iTestRax sPost = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iJneErr s1 = [] from by simp [accessOf, dataAccesses],
      show accessOf iMovRdiRbx s2 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iJae2 s5 = [] from by simp [accessOf, dataAccesses],
      show accessOf iImul s6 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iAddRdiR9 s8 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iMovMin s10 = [] from by simp [accessOf, dataAccesses, operandAccess]]
    rfl
  have hreads12 : dataBytes e false obs12 =
      ((([⟨false, addr a.builderIndex, 8⟩,
          ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
          ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
          ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩].filter
            (·.write == false)).flatMap DataAccess.addresses).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [dataBytes_filter_accessList, hacc12]
    have hpend_nil :
        ((([⟨false, rsp0 - 72#64, 8⟩].filter (·.write == false)).flatMap DataAccess.addresses).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      have hq' : q ∈ ({ write := false, address := rsp0 - 72#64, bytes := 8 } : DataAccess).addresses := by
        simpa using hq
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq'
      rcases hq' with ⟨j, hj, rfl⟩
      have hwin : Within (rsp0 - 72#64).toNat 8 (rsp0 - 72#64 + BitVec.ofNat 64 j) := by
        have hsub72 := bv_sub72_add_j rsp0 hstackFits.1 hstackFits.2 j hj
        unfold Within; rw [hsub72]; omega
      have hst : stack e (rsp0 - 72#64 + BitVec.ofNat 64 j) := by
        unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
        exact htmp_sub _ hwin
      simp [hst]
    simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    have hpend_nil' : List.filter (fun p => !decide (stack e p) && !decide (code e p))
        ({ write := false, address := rsp0 - 72#64, bytes := 8 } : DataAccess).addresses = [] := by
      simpa using hpend_nil
    rw [hpend_nil', List.append_nil]
  have hwrites12 : dataBytes e true obs12 = [] := by
    rw [dataBytes_filter_accessList, hacc12]; rfl
  let tr12 : List (Val × Instr) :=
    [(sPost.rip, iTestRax), (s1.rip, iJneErr), (s2.rip, iMovRdiRbx), (s3.rip, iLdIdx),
     (s4.rip, iCmpCnt a.preset), (s5.rip, iJae2), (s6.rip, iImul), (s7.rip, iAddOff a.preset),
     (s8.rip, iAddRdiR9), (s9.rip, iLdBal), (s10.rip, iMovMin), (s11.rip, iAddPend)]
  have hrun12 : ∀ f trTail, Run e.fetch s12 trTail f → Run e.fetch sPost (tr12 ++ trTail) f := fun _ _ hr =>
    run_step_opaque hlive hf51 hs1_def <|
    run_step_opaque hs1_live hf54 hs2_def <|
    run_step_opaque hs2_live hf56 hs3_def <|
    run_step_opaque hs3_live hf59 hs4_def <|
    run_step_opaque hs4_live hf5d hs5_def <|
    run_step_opaque hs5_live hf64 hs6_def <|
    run_step_opaque hs6_live hf66 hs7_def <|
    run_step_opaque hs7_live hf6a hs8_def <|
    run_step_opaque hs8_live hf71 hs9_def <|
    run_step_opaque hs9_live hf74 hs10_def <|
    run_step_opaque hs10_live hf78 hs11_def <|
    run_step_opaque hs11_live hf7f hs12_def hr
  have hcl12 : ∀ trTail, closes 0 trTail = true → closes 0 (tr12 ++ trTail) = true := by
    intro trTail htr
    apply closes_append_nonret _ htr
    intro q hq
    simp only [tr12, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl⟩
  have hobsEq12 : observe sPost (tr12.map Prod.snd) = obs12 := by
    change observe sPost [iTestRax, iJneErr, iMovRdiRbx, iLdIdx, iCmpCnt a.preset, iJae2,
      iImul, iAddOff a.preset, iAddRdiR9, iLdBal, iMovMin, iAddPend] = _
    dsimp only [obs12]
    simp only [observe, ← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, ← hs5_def, ← hs6_def,
      ← hs7_def, ← hs8_def, ← hs9_def, ← hs10_def, ← hs11_def]
  have hobs12_app : ∀ trTail, observe sPost ((tr12 ++ trTail).map Prod.snd) =
      observe sPost (tr12.map Prod.snd) ++ observe s12 (trTail.map Prod.snd) := by
    intro trTail
    change observe sPost ([iTestRax, iJneErr, iMovRdiRbx, iLdIdx, iCmpCnt a.preset, iJae2,
      iImul, iAddOff a.preset, iAddRdiR9, iLdBal, iMovMin, iAddPend] ++ trTail.map Prod.snd) = _
    rw [List.cons_append, hobs_cons, ← hs1_def,
        List.cons_append, hobs_cons, ← hs2_def,
        List.cons_append, hobs_cons, ← hs3_def,
        List.cons_append, hobs_cons, ← hs4_def,
        List.cons_append, hobs_cons, ← hs5_def,
        List.cons_append, hobs_cons, ← hs6_def,
        List.cons_append, hobs_cons, ← hs7_def,
        List.cons_append, hobs_cons, ← hs8_def,
        List.cons_append, hobs_cons, ← hs9_def,
        List.cons_append, hobs_cons, ← hs10_def,
        List.cons_append, hobs_cons, ← hs11_def,
        List.cons_append, List.nil_append, hobs_cons, ← hs12_def, hobsEq12]
    rfl
  rw [← hobsEq12] at hobs12_rsp hcalls12 hreads12 hwrites12
  refine ⟨s12, tr12, hrun12, hcl12, rfl, hobs12_app, hs12_live, hs12_rip, hs12_mem_eq,
    hs12_df, hs12_rsp, hs12_rax, hs12_rcx, hpre12_r12, hpre12_r13, hcc84,
    hobs12_rsp, hcalls12, hreads12, hwrites12, ?_⟩
  simp only [tr12, List.map_cons, List.map_nil, afterCallPCs, bytePCs, hrip, hs1_rip, hs2_rip,
    hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip, hs8_rip, hs9_rip, hs10_rip, hs11_rip]

private theorem postcall_ov_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost s12 : Cpu)
    (hlt : builderIndexVal m a < buildersCount m a)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (hsaved_ret : sPost.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hout0_u64 : HoldsU64 sPost.mem.read a.out 0)
    (pending : Nat) (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (hov : 2 ^ 64 ≤ minDepositAmount + pending)
    (hs12_live : s12.ms = none) (hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x84)
    (hs12_mem_eq : s12.mem = sPost.mem) (hs12_df : s12.flags.df = false)
    (hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hcc84 : Cc.eval .b s12.flags = decide (2 ^ 64 ≤ minDepositAmount + pending)) :
    ∃ (f : Cpu) (trTail : List (Val × Instr)),
      Run e.fetch s12 trTail f ∧
      closes 0 trTail = true ∧
      trTail.length = 10 ∧
      Returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read q = m q) ∧
      (∀ x ∈ observe s12 (trTail.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe s12 (trTail.map Prod.snd)) = [] ∧
      dataBytes e false (observe s12 (trTail.map Prod.snd)) = [] ∧
      dataBytes e true (observe s12 (trTail.map Prod.snd)) = [] ∧
      trTail.map Prod.fst = overflowPCs e.base := by
  let disp := calleeBase - (e.base + 0x51#64)
  let rsp0 := e.cpu.regs.get .rsp
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPost.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPost.mem hagree
  have hs12_load : bytesLoaded (linkedBytes a.preset disp) e.base s12.mem := hs12_mem_eq ▸ hloadCaller
  have hf84 : e.fetch s12 = some iJbOv := by
    rw [hfetch]; exact fetch_caller_lift s12 0x84 iJbOv hs12_load hs12_rip rfl (by decide)
  have hcan_ret_post : canonical (sPost.mem.readSize .q rsp0) = true := by
    rw [hsaved_ret]; exact hadm.returnCanonical
  have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest :=
    fun _ _ _ => rfl
  have hev84 : Cc.eval .b s12.flags = true := by rw [hcc84]; simp [hov]
  have hcan_ac : canonical (s12.rip + 2#64 + 0x26#64) = true := by
    rw [hs12_rip, bv_add_ofNat_2 e.base 0x84 2 0x26]
    exact bytesLoaded_canonical_at hs12_load 0xac (by rw [linkedBytes_size]; decide)
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = X86.step iJbOv s12 := ⟨_, rfl⟩
  have hst13 := step_jcc_taken .b 0x26#64 2 s12 hs12_live hev84 hcan_ac; rw [← hs13_def] at hst13
  obtain ⟨hs13_live, hs13_mem, hs13_rip', hs13_df', hs13_regs⟩ := hst13
  have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 0xac := by
    rw [hs13_rip', hs12_rip, bv_add_ofNat_2 e.base 0x84 2 0x26]
  have hs13_mem_eq : s13.mem = sPost.mem := by rw [hs13_mem, hs12_mem_eq]
  have hs13_load : bytesLoaded (linkedBytes a.preset disp) e.base s13.mem := hs13_mem_eq ▸ hloadCaller
  have hs13_df : s13.flags.df = false := by rw [hs13_df', hs12_df]
  have hs13_rsp : s13.regs.get .rsp = rsp0 - 104#64 := by rw [hs13_regs, hs12_rsp]
  have hf_ac : e.fetch s13 = some iMovOv := by
    rw [hfetch]; exact fetch_caller_lift s13 0xac iMovOv hs13_load hs13_rip rfl (by decide)
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = X86.step iMovOv s13 := ⟨_, rfl⟩
  have hst14 := step_mov_reg_imm_d s13 .rax 4#64 5 hs13_live; rw [← hs14_def] at hst14
  obtain ⟨hs14_live, hs14_mem, hs14_rip', hs14_df', hs14_rax', hs14_other⟩ := hst14
  have hs14_rip : s14.rip = e.base + BitVec.ofNat 64 0xb1 := by
    rw [hs14_rip', hs13_rip]; exact bv_add_ofNat e.base 0xac 5
  have hs14_mem_eq : s14.mem = sPost.mem := by rw [hs14_mem, hs13_mem_eq]
  have hs14_df : s14.flags.df = false := by rw [hs14_df', hs13_df]
  have hs14_rsp : s14.regs.get .rsp = rsp0 - 104#64 := by rw [hs14_other .rsp (by decide), hs13_rsp]
  have hs14_rax : s14.regs.get .rax = 4#64 := by rw [hs14_rax', writeView_d_trunc]; rfl
  obtain ⟨f, trEp, hrunEp, hclEp, hmapEp, hlenEp, _hf_ms, hf_mem, hf_rip, hf_rsp, hf_df,
      hf_rax, hf_r15, hf_r14, hf_r13, hf_r12, hf_rbp, hf_rbx, hf_other, hnocallEp, hobsEp_rsp, pcsEp⟩ :=
    epilogue_run e a.preset disp calleeBase hfetch s14 0xb1 (Or.inr (Or.inl rfl)) rsp0
      (hs14_mem_eq ▸ hloadCaller) hs14_live hs14_rip hs14_rsp hs14_df (by rw [hs14_mem_eq]; exact hcan_ret_post)
  let trTail : List (Val × Instr) := (s12.rip, iJbOv) :: (s13.rip, iMovOv) :: trEp
  have hrun : Run e.fetch s12 trTail f :=
    run_step_opaque hs12_live hf84 hs13_def <|
    run_step_opaque hs13_live hf_ac hs14_def hrunEp
  have hcl : closes 0 trTail = true := by
    have hnr : ∀ q ∈ [(s12.rip, iJbOv), (s13.rip, iMovOv)], isReturn q.snd = false ∧ isCall q.snd = false := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨rfl, rfl⟩
    exact closes_append_nonret hnr hclEp
  have hret : Returned e f :=
    returned_of_epilogue e f s14 rsp0 rfl hf_mem hf_rip hf_rsp hf_df
      hf_r15 hf_r14 hf_r13 hf_r12 hf_rbp hf_rbx hf_other
      (by rw [hs14_mem_eq]; exact hsaved_ret) (by rw [hs14_mem_eq]; exact hsaved_rbx)
      (by rw [hs14_mem_eq]; exact hsaved_rbp) (by rw [hs14_mem_eq]; exact hsaved_r12)
      (by rw [hs14_mem_eq]; exact hsaved_r13) (by rw [hs14_mem_eq]; exact hsaved_r14)
      (by rw [hs14_mem_eq]; exact hsaved_r15)
  have hres : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
    dsimp only [spec]; rw [spec_result_eq_expectedOutcome]
    have hexp : expectedOutcome m a = .overflow := by
      unfold expectedOutcome; simp [Nat.not_le.mpr hlt, htp, hov]
    rw [hexp]
    refine ⟨by rw [hf_rax, hs14_rax]; rfl, ?_⟩
    rw [hf_mem, hs14_mem_eq]; exact hout0_u64
  have hobs : observe s12 (trTail.map Prod.snd) = [(s12, iJbOv), (s13, iMovOv)] ++ observe s14 epilogueInstrs := by
    change observe s12 (iJbOv :: iMovOv :: trEp.map Prod.snd) = _
    rw [hobs_cons, ← hs13_def, hobs_cons, ← hs14_def, hmapEp]; rfl
  have hmid2_nil : ∀ b, dataBytes e b [(s12, iJbOv), (s13, iMovOv)] = [] := fun b => by
    apply dataBytes_eq_nil_of_stack; intro x hx da hda _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [accessOf, dataAccesses, operandAccess] at hda
  refine ⟨f, trTail, hrun, hcl, by simp [trTail, hlenEp], hret, hres, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hns hno; rw [hf_mem, hs14_mem_eq]; exact hagree q hns hno
  · intro x hx
    rw [hobs, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨104, by decide, hs12_rsp⟩
      · exact ⟨104, by decide, hs13_rsp⟩
    · exact hobsEp_rsp x hx
  · rw [hobs, calls_append]
    have hc2 : calls e [(s12, iJbOv), (s13, iMovOv)] = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hc3 : calls e (observe s14 epilogueInstrs) = [] := by
      apply calls_eq_nil_of_no_call; exact hnocallEp
    rw [hc2, hc3]; rfl
  · rw [hobs, dataBytes_append, hmid2_nil false,
        epilogue_dataBytes_nil e m a hbound s14 rsp0 hobsEp_rsp rfl false]; rfl
  · rw [hobs, dataBytes_append, hmid2_nil true,
        epilogue_dataBytes_nil e m a hbound s14 rsp0 hobsEp_rsp rfl true]; rfl
  · simp only [trTail, List.map_cons, hs12_rip, hs13_rip, pcsEp, overflowPCs, bytePCs,
      List.map_nil, List.cons_append, List.nil_append]

private theorem postcall_cmp_nonov_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost s12 : Cpu)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (pending : Nat)
    (hov : ¬(2 ^ 64 ≤ minDepositAmount + pending))
    (hs12_live : s12.ms = none) (hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x84)
    (hs12_mem_eq : s12.mem = sPost.mem) (hs12_df : s12.flags.df = false)
    (hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending))
    (hs12_rcx : s12.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)))
    (hs12_r12 : s12.regs.get .r12 = addr a.bidAmount)
    (hs12_r13 : s12.regs.get .r13 = addr a.out)
    (hcc84 : Cc.eval .b s12.flags = decide (2 ^ 64 ≤ minDepositAmount + pending)) :
    ∃ (s14 : Cpu) (tr2 : List (Val × Instr)),
      (∀ f trRest, Run e.fetch s14 trRest f → Run e.fetch s12 (tr2 ++ trRest) f) ∧
      (∀ trRest, closes 0 trRest = true → closes 0 (tr2 ++ trRest) = true) ∧
      tr2.length = 2 ∧
      (∀ trRest, observe s12 ((tr2 ++ trRest).map Prod.snd) =
        observe s12 (tr2.map Prod.snd) ++ observe s14 (trRest.map Prod.snd)) ∧
      s14.ms = none ∧ s14.rip = e.base + BitVec.ofNat 64 0x89 ∧
      s14.mem = sPost.mem ∧ s14.flags.df = false ∧
      s14.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 ∧
      s14.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending) ∧
      s14.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) ∧
      s14.regs.get .r12 = addr a.bidAmount ∧ s14.regs.get .r13 = addr a.out ∧
      Cc.eval .b s14.flags = decide (builderBalance m a (builderIndexVal m a) < minDepositAmount + pending) ∧
      (∀ x ∈ observe s12 (tr2.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe s12 (tr2.map Prod.snd)) = [] ∧
      dataBytes e false (observe s12 (tr2.map Prod.snd)) = [] ∧
      dataBytes e true (observe s12 (tr2.map Prod.snd)) = [] ∧
      tr2.map Prod.fst = bytePCs e.base [0x84, 0x86] := by
  let disp := calleeBase - (e.base + 0x51#64)
  let rsp0 := e.cpu.regs.get .rsp
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPost.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPost.mem hagree
  have hs12_load : bytesLoaded (linkedBytes a.preset disp) e.base s12.mem := hs12_mem_eq ▸ hloadCaller
  have hf84 : e.fetch s12 = some iJbOv := by
    rw [hfetch]; exact fetch_caller_lift s12 0x84 iJbOv hs12_load hs12_rip rfl (by decide)
  have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest :=
    fun _ _ _ => rfl
  have hev84 : Cc.eval .b s12.flags = false := by rw [hcc84]; simp [hov]
  obtain ⟨s13, hs13_def⟩ : ∃ s13, s13 = X86.step iJbOv s12 := ⟨_, rfl⟩
  have hst13 := step_jcc_fall .b 0x26#64 2 s12 hs12_live hev84; rw [← hs13_def] at hst13
  obtain ⟨hs13_live, hs13_mem, hs13_rip', hs13_df', hs13_regs⟩ := hst13
  have hs13_rip : s13.rip = e.base + BitVec.ofNat 64 0x86 := by
    rw [hs13_rip', hs12_rip]; exact bv_add_ofNat e.base 0x84 2
  have hs13_mem_eq : s13.mem = sPost.mem := by rw [hs13_mem, hs12_mem_eq]
  have hs13_load : bytesLoaded (linkedBytes a.preset disp) e.base s13.mem := hs13_mem_eq ▸ hloadCaller
  have hs13_df : s13.flags.df = false := by rw [hs13_df', hs12_df]
  have hs13_rsp : s13.regs.get .rsp = rsp0 - 104#64 := by rw [hs13_regs, hs12_rsp]
  have hs13_rax : s13.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending) := by rw [hs13_regs, hs12_rax]
  have hs13_rcx : s13.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by rw [hs13_regs, hs12_rcx]
  have hs13_r12 : s13.regs.get .r12 = addr a.bidAmount := by rw [hs13_regs, hs12_r12]
  have hs13_r13 : s13.regs.get .r13 = addr a.out := by rw [hs13_regs, hs12_r13]
  have hf86 : e.fetch s13 = some iCmpBalMin := by
    rw [hfetch]; exact fetch_caller_lift s13 0x86 iCmpBalMin hs13_load hs13_rip rfl (by decide)
  obtain ⟨s14, hs14_def⟩ : ∃ s14, s14 = X86.step iCmpBalMin s13 := ⟨_, rfl⟩
  have hst14 := step_cmp_reg_reg_q s13 .rcx .rax 3 hs13_live; rw [← hs14_def] at hst14
  obtain ⟨hs14_live, hs14_mem, hs14_regs, hs14_rip', hs14_df', hs14_fl⟩ := hst14
  have hs14_rip : s14.rip = e.base + BitVec.ofNat 64 0x89 := by
    rw [hs14_rip', hs13_rip]; exact bv_add_ofNat e.base 0x86 3
  have hs14_mem_eq : s14.mem = sPost.mem := by rw [hs14_mem, hs13_mem_eq]
  have hs14_df : s14.flags.df = false := by rw [hs14_df', hs13_df]
  have hs14_rsp : s14.regs.get .rsp = rsp0 - 104#64 := by rw [hs14_regs, hs13_rsp]
  have hs14_rax : s14.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending) := by rw [hs14_regs, hs13_rax]
  have hs14_rcx : s14.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by rw [hs14_regs, hs13_rcx]
  have hs14_r12 : s14.regs.get .r12 = addr a.bidAmount := by rw [hs14_regs, hs13_r12]
  have hs14_r13 : s14.regs.get .r13 = addr a.out := by rw [hs14_regs, hs13_r13]
  have hsum_lt : minDepositAmount + pending < 2 ^ 64 := by omega
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := Helpers.Mem.u64At_lt m _
  have hcc89 : Cc.eval .b s14.flags = decide (builderBalance m a (builderIndexVal m a) < minDepositAmount + pending) := by
    rw [hs14_fl, cc_b_of_sub_q, hs13_rcx, hs13_rax]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hsum_lt]
  let tr2 : List (Val × Instr) := [(s12.rip, iJbOv), (s13.rip, iCmpBalMin)]
  have hrun2 : ∀ f trRest, Run e.fetch s14 trRest f → Run e.fetch s12 (tr2 ++ trRest) f := fun _ _ hr =>
    run_step_opaque hs12_live hf84 hs13_def <|
    run_step_opaque hs13_live hf86 hs14_def hr
  have hcl2 : ∀ trRest, closes 0 trRest = true → closes 0 (tr2 ++ trRest) = true := fun _ htr =>
    closes_append_nonret (fun q hq => by
      simp only [tr2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨rfl, rfl⟩) htr
  have hobsEq2 : observe s12 (tr2.map Prod.snd) = [(s12, iJbOv), (s13, iCmpBalMin)] := by
    change observe s12 [iJbOv, iCmpBalMin] = _; simp only [observe, ← hs13_def]
  have hobs2_app : ∀ trRest, observe s12 ((tr2 ++ trRest).map Prod.snd) =
      observe s12 (tr2.map Prod.snd) ++ observe s14 (trRest.map Prod.snd) := by
    intro trRest; change observe s12 ([iJbOv, iCmpBalMin] ++ trRest.map Prod.snd) = _
    rw [List.cons_append, hobs_cons, ← hs13_def, List.cons_append, List.nil_append, hobs_cons, ← hs14_def, hobsEq2]; rfl
  have hobs2_rsp : ∀ x ∈ observe s12 (tr2.map Prod.snd),
      ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = rsp0 - BitVec.ofNat 64 k := by
    intro x hx; rw [hobsEq2] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨104, by decide, hs12_rsp⟩
    · exact ⟨104, by decide, hs13_rsp⟩
  have hcalls2 : calls e (observe s12 (tr2.map Prod.snd)) = [] := by
    rw [hobsEq2]; apply calls_eq_nil_of_no_call; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl
  have hdb2 : ∀ b, dataBytes e b (observe s12 (tr2.map Prod.snd)) = [] := fun b => by
    rw [hobsEq2]; apply dataBytes_eq_nil_of_stack; intro x hx da hda _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [accessOf, dataAccesses, operandAccess] at hda
  refine ⟨s14, tr2, hrun2, hcl2, rfl, hobs2_app, hs14_live, hs14_rip, hs14_mem_eq,
    hs14_df, hs14_rsp, hs14_rax, hs14_rcx, hs14_r12, hs14_r13, hcc89,
    hobs2_rsp, hcalls2, hdb2 false, hdb2 true, ?_⟩
  simp only [tr2, List.map_cons, List.map_nil, hs12_rip, hs13_rip, bytePCs]

private theorem postcall_false_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost s14 : Cpu)
    (hlt : builderIndexVal m a < buildersCount m a)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (hsaved_ret : sPost.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hout0_u64 : HoldsU64 sPost.mem.read a.out 0)
    (pending : Nat) (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (hov : ¬(2 ^ 64 ≤ minDepositAmount + pending))
    (hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending)
    (hs14_live : s14.ms = none) (hs14_rip : s14.rip = e.base + BitVec.ofNat 64 0x89)
    (hs14_mem_eq : s14.mem = sPost.mem) (hs14_df : s14.flags.df = false)
    (hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hcc89 : Cc.eval .b s14.flags = decide (builderBalance m a (builderIndexVal m a) < minDepositAmount + pending)) :
    ∃ (f : Cpu) (trTail : List (Val × Instr)),
      Run e.fetch s14 trTail f ∧
      closes 0 trTail = true ∧
      trTail.length = 10 ∧
      Returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read q = m q) ∧
      (∀ x ∈ observe s14 (trTail.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe s14 (trTail.map Prod.snd)) = [] ∧
      dataBytes e false (observe s14 (trTail.map Prod.snd)) = [] ∧
      dataBytes e true (observe s14 (trTail.map Prod.snd)) = [] ∧
      trTail.map Prod.fst = bytePCs e.base [0x89, 0x9b] ++ epiloguePCs e.base 0x9d := by
  let disp := calleeBase - (e.base + 0x51#64)
  let rsp0 := e.cpu.regs.get .rsp
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPost.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPost.mem hagree
  have hs14_load : bytesLoaded (linkedBytes a.preset disp) e.base s14.mem := hs14_mem_eq ▸ hloadCaller
  have hf89 : e.fetch s14 = some iJbFalse := by
    rw [hfetch]; exact fetch_caller_lift s14 0x89 iJbFalse hs14_load hs14_rip rfl (by decide)
  have hcan_ret_post : canonical (sPost.mem.readSize .q rsp0) = true := by
    rw [hsaved_ret]; exact hadm.returnCanonical
  have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest :=
    fun _ _ _ => rfl
  have hev89 : Cc.eval .b s14.flags = true := by rw [hcc89]; simp [hblt]
  have hcan9b : canonical (s14.rip + 2#64 + 0x10#64) = true := by
    rw [hs14_rip, bv_add_ofNat_2 e.base 0x89 2 0x10]
    exact bytesLoaded_canonical_at hs14_load 0x9b (by rw [linkedBytes_size]; decide)
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = X86.step iJbFalse s14 := ⟨_, rfl⟩
  have hst15 := step_jcc_taken .b 0x10#64 2 s14 hs14_live hev89 hcan9b; rw [← hs15_def] at hst15
  obtain ⟨hs15_live, hs15_mem, hs15_rip', hs15_df', hs15_regs⟩ := hst15
  have hs15_rip : s15.rip = e.base + BitVec.ofNat 64 0x9b := by
    rw [hs15_rip', hs14_rip, bv_add_ofNat_2 e.base 0x89 2 0x10]
  have hs15_mem_eq : s15.mem = sPost.mem := by rw [hs15_mem, hs14_mem_eq]
  have hs15_load : bytesLoaded (linkedBytes a.preset disp) e.base s15.mem := hs15_mem_eq ▸ hloadCaller
  have hs15_df : s15.flags.df = false := by rw [hs15_df', hs14_df]
  have hs15_rsp : s15.regs.get .rsp = rsp0 - 104#64 := by rw [hs15_regs, hs14_rsp]
  have hf9b : e.fetch s15 = some iXorEax := by
    rw [hfetch]; exact fetch_caller_lift s15 0x9b iXorEax hs15_load hs15_rip rfl (by decide)
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = X86.step iXorEax s15 := ⟨_, rfl⟩
  have hst16 := step_xor_d_self s15 .rax 2 hs15_live; rw [← hs16_def] at hst16
  obtain ⟨hs16_live, hs16_mem, hs16_rip', hs16_df', hs16_rax, hs16_other⟩ := hst16
  have hs16_rip : s16.rip = e.base + BitVec.ofNat 64 0x9d := by
    rw [hs16_rip', hs15_rip]; exact bv_add_ofNat e.base 0x9b 2
  have hs16_mem_eq : s16.mem = sPost.mem := by rw [hs16_mem, hs15_mem_eq]
  have hs16_df : s16.flags.df = false := by rw [hs16_df', hs15_df]
  have hs16_rsp : s16.regs.get .rsp = rsp0 - 104#64 := by rw [hs16_other .rsp (by decide), hs15_rsp]
  obtain ⟨f, trEp, hrunEp, hclEp, hmapEp, hlenEp, _hf_ms, hf_mem, hf_rip, hf_rsp, hf_df,
      hf_rax, hf_r15, hf_r14, hf_r13, hf_r12, hf_rbp, hf_rbx, hf_other, hnocallEp, hobsEp_rsp, pcsEp⟩ :=
    epilogue_run e a.preset disp calleeBase hfetch s16 0x9d (Or.inl rfl) rsp0
      (hs16_mem_eq ▸ hloadCaller) hs16_live hs16_rip hs16_rsp hs16_df (by rw [hs16_mem_eq]; exact hcan_ret_post)
  let trTail : List (Val × Instr) := (s14.rip, iJbFalse) :: (s15.rip, iXorEax) :: trEp
  have hrun : Run e.fetch s14 trTail f :=
    run_step_opaque hs14_live hf89 hs15_def <|
    run_step_opaque hs15_live hf9b hs16_def hrunEp
  have hcl : closes 0 trTail = true := by
    have hnr : ∀ q ∈ [(s14.rip, iJbFalse), (s15.rip, iXorEax)], isReturn q.snd = false ∧ isCall q.snd = false := by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨rfl, rfl⟩
    exact closes_append_nonret hnr hclEp
  have hret : Returned e f :=
    returned_of_epilogue e f s16 rsp0 rfl hf_mem hf_rip hf_rsp hf_df
      hf_r15 hf_r14 hf_r13 hf_r12 hf_rbp hf_rbx hf_other
      (by rw [hs16_mem_eq]; exact hsaved_ret) (by rw [hs16_mem_eq]; exact hsaved_rbx)
      (by rw [hs16_mem_eq]; exact hsaved_rbp) (by rw [hs16_mem_eq]; exact hsaved_r12)
      (by rw [hs16_mem_eq]; exact hsaved_r13) (by rw [hs16_mem_eq]; exact hsaved_r14)
      (by rw [hs16_mem_eq]; exact hsaved_r15)
  have hres : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
    dsimp only [spec]; rw [spec_result_eq_expectedOutcome]
    have hexp : expectedOutcome m a = .ok false := by
      unfold expectedOutcome; simp [Nat.not_le.mpr hlt, htp, hov, hblt]
    rw [hexp]
    refine ⟨by rw [hf_rax, hs16_rax]; rfl, ?_⟩
    rw [hf_mem, hs16_mem_eq]; exact hout0_u64
  have hobs : observe s14 (trTail.map Prod.snd) =
      [(s14, iJbFalse), (s15, iXorEax)] ++ observe s16 epilogueInstrs := by
    change observe s14 (iJbFalse :: iXorEax :: trEp.map Prod.snd) = _
    rw [hobs_cons, ← hs15_def, hobs_cons, ← hs16_def, hmapEp]; rfl
  have hmid2_nil : ∀ b, dataBytes e b [(s14, iJbFalse), (s15, iXorEax)] = [] := fun b => by
    apply dataBytes_eq_nil_of_stack; intro x hx da hda _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [accessOf, dataAccesses, operandAccess] at hda
  refine ⟨f, trTail, hrun, hcl, by simp [trTail, hlenEp], hret, hres, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hns hno; rw [hf_mem, hs16_mem_eq]; exact hagree q hns hno
  · intro x hx
    rw [hobs, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨104, by decide, hs14_rsp⟩
      · exact ⟨104, by decide, hs15_rsp⟩
    · exact hobsEp_rsp x hx
  · rw [hobs, calls_append]
    have hc2 : calls e [(s14, iJbFalse), (s15, iXorEax)] = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hc3 : calls e (observe s16 epilogueInstrs) = [] := by
      apply calls_eq_nil_of_no_call; exact hnocallEp
    rw [hc2, hc3]; rfl
  · rw [hobs, dataBytes_append, hmid2_nil false,
        epilogue_dataBytes_nil e m a hbound s16 rsp0 hobsEp_rsp rfl false]; rfl
  · rw [hobs, dataBytes_append, hmid2_nil true,
        epilogue_dataBytes_nil e m a hbound s16 rsp0 hobsEp_rsp rfl true]; rfl
  · simp only [trTail, List.map_cons, hs14_rip, hs15_rip, pcsEp, bytePCs, List.map_nil,
      List.cons_append, List.nil_append]

private theorem postcall_cover_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost s14 : Cpu)
    (hlt : builderIndexVal m a < buildersCount m a)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (hsaved_ret : sPost.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (pending : Nat) (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (hov : ¬(2 ^ 64 ≤ minDepositAmount + pending))
    (hblt : ¬(builderBalance m a (builderIndexVal m a) < minDepositAmount + pending))
    (hs14_live : s14.ms = none) (hs14_rip : s14.rip = e.base + BitVec.ofNat 64 0x89)
    (hs14_mem_eq : s14.mem = sPost.mem) (hs14_df : s14.flags.df = false)
    (hs14_rsp : s14.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs14_rax : s14.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending))
    (hs14_rcx : s14.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)))
    (hs14_r12 : s14.regs.get .r12 = addr a.bidAmount)
    (hs14_r13 : s14.regs.get .r13 = addr a.out)
    (hcc89 : Cc.eval .b s14.flags = decide (builderBalance m a (builderIndexVal m a) < minDepositAmount + pending)) :
    ∃ (f : Cpu) (trTail : List (Val × Instr)),
      Run e.fetch s14 trTail f ∧
      closes 0 trTail = true ∧
      trTail.length = 15 ∧
      Returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read q = m q) ∧
      (∀ x ∈ observe s14 (trTail.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe s14 (trTail.map Prod.snd)) = [] ∧
      dataBytes e false (observe s14 (trTail.map Prod.snd)) =
        (([⟨false, addr a.bidAmount, 8⟩].filter (·.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe s14 (trTail.map Prod.snd)) =
        (([⟨true, addr a.out, 8⟩].filter (·.write == true)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      trTail.map Prod.fst = bytePCs e.base [0x89, 0x8b, 0x8e, 0x90, 0x94, 0x97, 0x9b] ++ epiloguePCs e.base 0x9d := by
  let disp := calleeBase - (e.base + 0x51#64)
  let rsp0 := e.cpu.regs.get .rsp
  rcases hent with ⟨_hsa, _hsfit, _hboff_al, _hboff_ge, _hbpart, _hwoff_al, _hwoff_ge, _hwpart,
    _hbidx_al, _hbidx_fit, _hbid_al, hbid_fit, _hout_al, hout_fit, _hout_state, _hout_bpart, _hout_wpart,
    _hout_bidx, hout_bid⟩
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPost.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPost.mem hagree
  have hs14_load : bytesLoaded (linkedBytes a.preset disp) e.base s14.mem := hs14_mem_eq ▸ hloadCaller
  have hf89 : e.fetch s14 = some iJbFalse := by
    rw [hfetch]; exact fetch_caller_lift s14 0x89 iJbFalse hs14_load hs14_rip rfl (by decide)
  have hcan_ret_post : canonical (sPost.mem.readSize .q rsp0) = true := by
    rw [hsaved_ret]; exact hadm.returnCanonical
  have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest :=
    fun _ _ _ => rfl
  have hsum_lt : minDepositAmount + pending < 2 ^ 64 := by omega
  have hbal_lt : builderBalance m a (builderIndexVal m a) < 2 ^ 64 := Helpers.Mem.u64At_lt m _
  have hev89 : Cc.eval .b s14.flags = false := by rw [hcc89]; simp [hblt]
  obtain ⟨s15, hs15_def⟩ : ∃ s15, s15 = X86.step iJbFalse s14 := ⟨_, rfl⟩
  have hst15 := step_jcc_fall .b 0x10#64 2 s14 hs14_live hev89; rw [← hs15_def] at hst15
  obtain ⟨hs15_live, hs15_mem, hs15_rip', hs15_df', hs15_regs⟩ := hst15
  have hs15_rip : s15.rip = e.base + BitVec.ofNat 64 0x8b := by
    rw [hs15_rip', hs14_rip]; exact bv_add_ofNat e.base 0x89 2
  have hs15_mem_eq : s15.mem = sPost.mem := by rw [hs15_mem, hs14_mem_eq]
  have hs15_load : bytesLoaded (linkedBytes a.preset disp) e.base s15.mem := hs15_mem_eq ▸ hloadCaller
  have hs15_df : s15.flags.df = false := by rw [hs15_df', hs14_df]
  have hs15_rsp : s15.regs.get .rsp = rsp0 - 104#64 := by rw [hs15_regs, hs14_rsp]
  have hs15_rax : s15.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending) := by rw [hs15_regs, hs14_rax]
  have hs15_rcx : s15.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)) := by rw [hs15_regs, hs14_rcx]
  have hs15_r12 : s15.regs.get .r12 = addr a.bidAmount := by rw [hs15_regs, hs14_r12]
  have hs15_r13 : s15.regs.get .r13 = addr a.out := by rw [hs15_regs, hs14_r13]
  -- 0x8b: sub %rax, %rcx
  have hf8b : e.fetch s15 = some iSubBalMin := by
    rw [hfetch]; exact fetch_caller_lift s15 0x8b iSubBalMin hs15_load hs15_rip rfl (by decide)
  obtain ⟨s16, hs16_def⟩ : ∃ s16, s16 = X86.step iSubBalMin s15 := ⟨_, rfl⟩
  have hst16 := step_sub_reg_reg_q s15 .rcx .rax 3 hs15_live; rw [← hs16_def] at hst16
  obtain ⟨hs16_live, hs16_mem, hs16_rip', hs16_df', hs16_rcx', hs16_other⟩ := hst16
  have hs16_rip : s16.rip = e.base + BitVec.ofNat 64 0x8e := by
    rw [hs16_rip', hs15_rip]; exact bv_add_ofNat e.base 0x8b 3
  have hs16_mem_eq : s16.mem = sPost.mem := by rw [hs16_mem, hs15_mem_eq]
  have hs16_load : bytesLoaded (linkedBytes a.preset disp) e.base s16.mem := hs16_mem_eq ▸ hloadCaller
  have hs16_df : s16.flags.df = false := by rw [hs16_df', hs15_df]
  have hs16_rsp : s16.regs.get .rsp = rsp0 - 104#64 := by rw [hs16_other .rsp (by decide), hs15_rsp]
  have hs16_r12 : s16.regs.get .r12 = addr a.bidAmount := by rw [hs16_other .r12 (by decide), hs15_r12]
  have hs16_r13 : s16.regs.get .r13 = addr a.out := by rw [hs16_other .r13 (by decide), hs15_r13]
  have hs16_rcx : s16.regs.get .rcx =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending)) := by
    rw [hs16_rcx', hs15_rcx, hs15_rax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbal_lt, Nat.mod_eq_of_lt hsum_lt]
    have hle : minDepositAmount + pending ≤ builderBalance m a (builderIndexVal m a) := by omega
    have hsub_lt : builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]; omega
  -- 0x8e: xor %eax, %eax
  have hf8e : e.fetch s16 = some iXorEax := by
    rw [hfetch]; exact fetch_caller_lift s16 0x8e iXorEax hs16_load hs16_rip rfl (by decide)
  obtain ⟨s17, hs17_def⟩ : ∃ s17, s17 = X86.step iXorEax s16 := ⟨_, rfl⟩
  have hst17 := step_xor_d_self s16 .rax 2 hs16_live; rw [← hs17_def] at hst17
  obtain ⟨hs17_live, hs17_mem, hs17_rip', hs17_df', hs17_rax, hs17_other⟩ := hst17
  have hs17_rip : s17.rip = e.base + BitVec.ofNat 64 0x90 := by
    rw [hs17_rip', hs16_rip]; exact bv_add_ofNat e.base 0x8e 2
  have hs17_mem_eq : s17.mem = sPost.mem := by rw [hs17_mem, hs16_mem_eq]
  have hs17_load : bytesLoaded (linkedBytes a.preset disp) e.base s17.mem := hs17_mem_eq ▸ hloadCaller
  have hs17_df : s17.flags.df = false := by rw [hs17_df', hs16_df]
  have hs17_rsp : s17.regs.get .rsp = rsp0 - 104#64 := by rw [hs17_other .rsp (by decide), hs16_rsp]
  have hs17_rcx : s17.regs.get .rcx =
      BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending)) := by
    rw [hs17_other .rcx (by decide), hs16_rcx]
  have hs17_r12 : s17.regs.get .r12 = addr a.bidAmount := by rw [hs17_other .r12 (by decide), hs16_r12]
  have hs17_r13 : s17.regs.get .r13 = addr a.out := by rw [hs17_other .r13 (by decide), hs16_r13]
  -- 0x90: cmp (%r12), %rcx
  have hf90 : e.fetch s17 = some iCmpBid := by
    rw [hfetch]; exact fetch_caller_lift s17 0x90 iCmpBid hs17_load hs17_rip rfl (by decide)
  obtain ⟨s18, hs18_def⟩ : ∃ s18, s18 = X86.step iCmpBid s17 := ⟨_, rfl⟩
  have hst18 := step_cmp_reg_mem_q s17 .rcx { base := some .r12 } 4 hs17_live rfl
  rw [← hs18_def] at hst18
  obtain ⟨hs18_live, hs18_mem, hs18_regs, hs18_rip', hs18_df', hs18_fl⟩ := hst18
  have hs18_rip : s18.rip = e.base + BitVec.ofNat 64 0x94 := by
    rw [hs18_rip', hs17_rip]; exact bv_add_ofNat e.base 0x90 4
  have hs18_mem_eq : s18.mem = sPost.mem := by rw [hs18_mem, hs17_mem_eq]
  have hs18_load : bytesLoaded (linkedBytes a.preset disp) e.base s18.mem := hs18_mem_eq ▸ hloadCaller
  have hs18_df : s18.flags.df = false := by rw [hs18_df', hs17_df]
  have hs18_rsp : s18.regs.get .rsp = rsp0 - 104#64 := by rw [hs18_regs, hs17_rsp]
  have hs18_rax : s18.regs.get .rax = 0#64 := by rw [hs18_regs, hs17_rax]
  have hs18_r13 : s18.regs.get .r13 = addr a.out := by rw [hs18_regs, hs17_r13]
  have hea90 : ({ base := some .r12 } : Ea).addr s17 (s17.rip + 4#64) = addr a.bidAmount := by
    simp [Ea.addr, Ea.offset, hs17_r12]
  have hread_bid : s17.mem.readSize .q (({ base := some .r12 } : Ea).addr s17 (s17.rip + 4#64)) =
      BitVec.ofNat 64 (bidAmountVal m a) := by
    rw [hea90]
    exact readSize_q_of_agree s17.mem m a.bidAmount hbid_fit fun j hj => by
      rw [hs17_mem_eq]
      have hw := within_out_of_within_range hbid_fit hj
      exact hagree _ (fun hst => (hadm.stackApart _ hst).2.1 (Or.inr (Or.inr (Or.inr (Or.inr hw)))))
        (fun hwo => apart_not_both hout_bid hwo hw)
  let cover := decide (bidAmountVal m a ≤ builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending))
  have hcc94 : Cc.eval .ae s18.flags = cover := by
    rw [hs18_fl, cc_ae_of_sub_q, hs17_rcx, hread_bid]
    have hsub_lt : builderBalance m a (builderIndexVal m a) - (minDepositAmount + pending) < 2 ^ 64 := by omega
    have hbid_lt : bidAmountVal m a < 2 ^ 64 := Helpers.Mem.u64At_lt m _
    simp only [cover, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt hbid_lt]
  -- 0x94: setae %al
  have hf94 : e.fetch s18 = some iSetae := by
    rw [hfetch]; exact fetch_caller_lift s18 0x94 iSetae hs18_load hs18_rip rfl (by decide)
  obtain ⟨s19, hs19_def⟩ : ∃ s19, s19 = X86.step iSetae s18 := ⟨_, rfl⟩
  have hst19 := step_setae_rax s18 hs18_live hs18_rax; rw [← hs19_def] at hst19
  obtain ⟨hs19_live, hs19_mem, hs19_rip', hs19_df', hs19_rax', hs19_other⟩ := hst19
  have hs19_rip : s19.rip = e.base + BitVec.ofNat 64 0x97 := by
    rw [hs19_rip', hs18_rip]; exact bv_add_ofNat e.base 0x94 3
  have hs19_mem_eq : s19.mem = sPost.mem := by rw [hs19_mem, hs18_mem_eq]
  have hs19_load : bytesLoaded (linkedBytes a.preset disp) e.base s19.mem := hs19_mem_eq ▸ hloadCaller
  have hs19_df : s19.flags.df = false := by rw [hs19_df', hs18_df]
  have hs19_rsp : s19.regs.get .rsp = rsp0 - 104#64 := by rw [hs19_other .rsp (by decide), hs18_rsp]
  have hs19_r13 : s19.regs.get .r13 = addr a.out := by rw [hs19_other .r13 (by decide), hs18_r13]
  have hs19_rax : s19.regs.get .rax = BitVec.ofNat 64 (if cover then 1 else 0) := by
    rw [hs19_rax', hcc94]; cases cover <;> rfl
  -- 0x97: mov %rax, (%r13)
  have hf97 : e.fetch s19 = some iStoreOut := by
    rw [hfetch]; exact fetch_caller_lift s19 0x97 iStoreOut hs19_load hs19_rip rfl (by decide)
  obtain ⟨s20, hs20_def⟩ : ∃ s20, s20 = X86.step iStoreOut s19 := ⟨_, rfl⟩
  have hst20 := step_mov_mem_reg_q s19 { base := some .r13 } .rax 4 hs19_live rfl; rw [← hs20_def] at hst20
  obtain ⟨hs20_live, hs20_regs, hs20_rip', hs20_df', hs20_mem⟩ := hst20
  have hs20_rip : s20.rip = e.base + BitVec.ofNat 64 0x9b := by
    rw [hs20_rip', hs19_rip]; exact bv_add_ofNat e.base 0x97 4
  have hea97 : ({ base := some .r13 } : Ea).addr s19 (s19.rip + 4#64) = addr a.out := by
    simp [Ea.addr, Ea.offset, hs19_r13]
  have hs20_mem_eq : s20.mem = sPost.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (if cover then 1 else 0)) := by
    rw [hs20_mem, hea97, hs19_rax, hs19_mem_eq]
  have hs20_agree : ∀ q, ¬stack e q → ¬Within a.out 8 q → s20.mem.read q = m q := by
    intro q hns hno
    rw [hs20_mem_eq, writeSize_q_unchanged sPost.mem a.out _ hout_fit q hno]
    exact hagree q hns hno
  have hs20_load : bytesLoaded (linkedBytes a.preset disp) e.base s20.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 s20.mem hs20_agree
  have hs20_df : s20.flags.df = false := by rw [hs20_df', hs19_df]
  have hs20_rsp : s20.regs.get .rsp = rsp0 - 104#64 := by rw [hs20_regs, hs19_rsp]
  have hs20_out_u64 : HoldsU64 s20.mem.read a.out (if cover then 1 else 0) := by
    rw [hs20_mem_eq]
    exact holdsU64_of_write_val sPost.mem a.out hout_fit (if cover then 1 else 0) (by cases cover <;> decide)
  -- 0x9b: xor %eax, %eax
  have hf9b : e.fetch s20 = some iXorEax := by
    rw [hfetch]; exact fetch_caller_lift s20 0x9b iXorEax hs20_load hs20_rip rfl (by decide)
  obtain ⟨s21, hs21_def⟩ : ∃ s21, s21 = X86.step iXorEax s20 := ⟨_, rfl⟩
  have hst21 := step_xor_d_self s20 .rax 2 hs20_live; rw [← hs21_def] at hst21
  obtain ⟨hs21_live, hs21_mem, hs21_rip', hs21_df', hs21_rax, hs21_other⟩ := hst21
  have hs21_rip : s21.rip = e.base + BitVec.ofNat 64 0x9d := by
    rw [hs21_rip', hs20_rip]; exact bv_add_ofNat e.base 0x9b 2
  have hs21_mem_eq : s21.mem = s20.mem := hs21_mem
  have hs21_df : s21.flags.df = false := by rw [hs21_df', hs20_df]
  have hs21_rsp : s21.regs.get .rsp = rsp0 - 104#64 := by rw [hs21_other .rsp (by decide), hs20_rsp]
  have hs21_slot : ∀ off, off ≤ 48 → 8 ≤ off + 8 →
      s21.mem.readSize .q (rsp0 - BitVec.ofNat 64 off) =
        sPost.mem.readSize .q (rsp0 - BitVec.ofNat 64 off) := by
    intro off h1 h2
    rw [hs21_mem_eq, hs20_mem_eq]
    exact stack_slot_read_nonout e m a hadm hbound hout_fit sPost.mem _ off (by omega) h2
  have hs21_ret : s21.mem.readSize .q rsp0 = e.cpu.mem.readSize .q rsp0 := by
    have h0 := hs21_slot 0 (by decide) (by decide)
    rw [bv_sub_zero] at h0; rw [h0, hsaved_ret]
  have hs21_can_ret : canonical (s21.mem.readSize .q rsp0) = true := by
    rw [hs21_ret]; exact hadm.returnCanonical
  obtain ⟨f, trEp, hrunEp, hclEp, hmapEp, hlenEp, _hf_ms, hf_mem, hf_rip, hf_rsp, hf_df,
      hf_rax, hf_r15, hf_r14, hf_r13, hf_r12, hf_rbp, hf_rbx, hf_other, hnocallEp, hobsEp_rsp, pcsEp⟩ :=
    epilogue_run e a.preset disp calleeBase hfetch s21 0x9d (Or.inl rfl) rsp0
      (hs21_mem_eq ▸ hs20_load) hs21_live hs21_rip hs21_rsp hs21_df hs21_can_ret
  let trMid7 : List (Val × Instr) :=
    [(s14.rip, iJbFalse), (s15.rip, iSubBalMin), (s16.rip, iXorEax), (s17.rip, iCmpBid),
     (s18.rip, iSetae), (s19.rip, iStoreOut), (s20.rip, iXorEax)]
  have hrun : Run e.fetch s14 (trMid7 ++ trEp) f :=
    run_step_opaque hs14_live hf89 hs15_def <|
    run_step_opaque hs15_live hf8b hs16_def <|
    run_step_opaque hs16_live hf8e hs17_def <|
    run_step_opaque hs17_live hf90 hs18_def <|
    run_step_opaque hs18_live hf94 hs19_def <|
    run_step_opaque hs19_live hf97 hs20_def <|
    run_step_opaque hs20_live hf9b hs21_def hrunEp
  have hcl : closes 0 (trMid7 ++ trEp) = true := by
    apply closes_append_nonret _ hclEp
    intro q hq
    simp only [trMid7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have hret : Returned e f :=
    returned_of_epilogue e f s21 rsp0 rfl hf_mem hf_rip hf_rsp hf_df
      hf_r15 hf_r14 hf_r13 hf_r12 hf_rbp hf_rbx hf_other
      hs21_ret
      (by rw [hs21_slot 8 (by decide) (by decide), hsaved_rbx])
      (by rw [hs21_slot 16 (by decide) (by decide), hsaved_rbp])
      (by rw [hs21_slot 24 (by decide) (by decide), hsaved_r12])
      (by rw [hs21_slot 32 (by decide) (by decide), hsaved_r13])
      (by rw [hs21_slot 40 (by decide) (by decide), hsaved_r14])
      (by rw [hs21_slot 48 (by decide) (by decide), hsaved_r15])
  have hres : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
    dsimp only [spec]; rw [spec_result_eq_expectedOutcome]
    have hexp : expectedOutcome m a = .ok cover := by
      unfold expectedOutcome; simp [Nat.not_le.mpr hlt, htp, hov, hblt, cover]
    rw [hexp]
    refine ⟨by rw [hf_rax, hs21_rax]; rfl, ?_⟩
    rw [hf_mem, hs21_mem_eq]; exact hs20_out_u64
  let obsMid7 : List (Cpu × Instr) :=
    [(s14, iJbFalse), (s15, iSubBalMin), (s16, iXorEax), (s17, iCmpBid),
     (s18, iSetae), (s19, iStoreOut), (s20, iXorEax)]
  have hobs : observe s14 ((trMid7 ++ trEp).map Prod.snd) = obsMid7 ++ observe s21 epilogueInstrs := by
    change observe s14 (iJbFalse :: iSubBalMin :: iXorEax :: iCmpBid ::
      iSetae :: iStoreOut :: iXorEax :: trEp.map Prod.snd) = _
    rw [hobs_cons, ← hs15_def, hobs_cons, ← hs16_def, hobs_cons, ← hs17_def, hobs_cons, ← hs18_def,
        hobs_cons, ← hs19_def, hobs_cons, ← hs20_def, hobs_cons, ← hs21_def, hmapEp]
    rfl
  have haccMid7 : accessList obsMid7 = [⟨false, addr a.bidAmount, 8⟩, ⟨true, addr a.out, 8⟩] := by
    have ha17 : accessOf iCmpBid s17 = [⟨false, addr a.bidAmount, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea90
    have ha19 : accessOf iStoreOut s19 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess]; exact hea97
    simp only [obsMid7, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, ha17, ha19,
      show accessOf iJbFalse s14 = [] from by simp [accessOf, dataAccesses],
      show accessOf iSubBalMin s15 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iXorEax s16 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iSetae s18 = [] from by simp [accessOf, dataAccesses, operandAccess],
      show accessOf iXorEax s20 = [] from by simp [accessOf, dataAccesses, operandAccess]]
    rfl
  have hmid7_reads : dataBytes e false obsMid7 =
      (([⟨false, addr a.bidAmount, 8⟩].filter (·.write == false)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [dataBytes_filter_accessList, haccMid7]; rfl
  have hmid7_writes : dataBytes e true obsMid7 =
      (([⟨true, addr a.out, 8⟩].filter (·.write == true)).flatMap DataAccess.addresses).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    rw [dataBytes_filter_accessList, haccMid7]; rfl
  refine ⟨f, trMid7 ++ trEp, hrun, hcl, by simp [trMid7, hlenEp], hret, hres, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hns hno; rw [hf_mem, hs21_mem_eq]; exact hs20_agree q hns hno
  · intro x hx
    rw [hobs, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [obsMid7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨104, by decide, hs14_rsp⟩
      · exact ⟨104, by decide, hs15_rsp⟩
      · exact ⟨104, by decide, hs16_rsp⟩
      · exact ⟨104, by decide, hs17_rsp⟩
      · exact ⟨104, by decide, hs18_rsp⟩
      · exact ⟨104, by decide, hs19_rsp⟩
      · exact ⟨104, by decide, hs20_rsp⟩
    · exact hobsEp_rsp x hx
  · rw [hobs, calls_append]
    have hc2 : calls e obsMid7 = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [obsMid7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hc3 : calls e (observe s21 epilogueInstrs) = [] := by
      apply calls_eq_nil_of_no_call; exact hnocallEp
    rw [hc2, hc3]; rfl
  · rw [hobs, dataBytes_append, hmid7_reads,
        epilogue_dataBytes_nil e m a hbound s21 rsp0 hobsEp_rsp rfl false, List.append_nil]
  · rw [hobs, dataBytes_append, hmid7_writes,
        epilogue_dataBytes_nil e m a hbound s21 rsp0 hobsEp_rsp rfl true, List.append_nil]
  · simp only [trMid7, List.map_append, List.map_cons, List.map_nil, hs14_rip, hs15_rip,
      hs16_rip, hs17_rip, hs18_rip, hs19_rip, hs20_rip, pcsEp, bytePCs]

private theorem postcall_nonov_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost s12 : Cpu)
    (hlt : builderIndexVal m a < buildersCount m a)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (hsaved_ret : sPost.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hout0_u64 : HoldsU64 sPost.mem.read a.out 0)
    (pending : Nat) (htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending)
    (hov : ¬(2 ^ 64 ≤ minDepositAmount + pending))
    (hs12_live : s12.ms = none) (hs12_rip : s12.rip = e.base + BitVec.ofNat 64 0x84)
    (hs12_mem_eq : s12.mem = sPost.mem) (hs12_df : s12.flags.df = false)
    (hs12_rsp : s12.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hs12_rax : s12.regs.get .rax = BitVec.ofNat 64 (minDepositAmount + pending))
    (hs12_rcx : s12.regs.get .rcx = BitVec.ofNat 64 (builderBalance m a (builderIndexVal m a)))
    (hs12_r12 : s12.regs.get .r12 = addr a.bidAmount)
    (hs12_r13 : s12.regs.get .r13 = addr a.out)
    (hcc84 : Cc.eval .b s12.flags = decide (2 ^ 64 ≤ minDepositAmount + pending)) :
    ∃ (f : Cpu) (trTail : List (Val × Instr)),
      Run e.fetch s12 trTail f ∧
      closes 0 trTail = true ∧
      trTail.length = (if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then 12 else 17) ∧
      Returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read q = m q) ∧
      (∀ x ∈ observe s12 (trTail.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe s12 (trTail.map Prod.snd)) = [] ∧
      dataBytes e false (observe s12 (trTail.map Prod.snd)) =
        (if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then []
         else (([⟨false, addr a.bidAmount, 8⟩].filter (·.write == false)).flatMap DataAccess.addresses).filter
           (fun p => !(decide (stack e p)) && !(decide (code e p)))) ∧
      dataBytes e true (observe s12 (trTail.map Prod.snd)) =
        (if builderBalance m a (builderIndexVal m a) < minDepositAmount + pending then []
         else (([⟨true, addr a.out, 8⟩].filter (·.write == true)).flatMap DataAccess.addresses).filter
           (fun p => !(decide (stack e p)) && !(decide (code e p)))) ∧
      trTail.map Prod.fst = nonOverflowPCs e.base m a pending := by
  obtain ⟨s14, tr2, hrun2, hcl2, hlen2, hobs2_app, hs14_live, hs14_rip, hs14_mem_eq,
      hs14_df, hs14_rsp, hs14_rax, hs14_rcx, hs14_r12, hs14_r13, hcc89,
      hobs2_rsp, hcalls2, hreads2, hwrites2, pcs2⟩ :=
    postcall_cmp_nonov_run e m a hadm htext calleeBase hfetch hloaded sPost s12
      hagree pending hov hs12_live hs12_rip hs12_mem_eq hs12_df hs12_rsp
      hs12_rax hs12_rcx hs12_r12 hs12_r13 hcc84
  by_cases hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
  · obtain ⟨f, trTail, hrunTail, hclTail, hlenTail, hret, hres, hf_agree,
        hobsTail_rsp, hcallsTail, hreadsTail, hwritesTail, pcsTail⟩ :=
      postcall_false_run e m a hadm hbound htext calleeBase hfetch hloaded sPost s14 hlt hagree
        hsaved_ret hsaved_rbx hsaved_rbp hsaved_r12 hsaved_r13 hsaved_r14 hsaved_r15 hout0_u64
        pending htp hov hblt hs14_live hs14_rip hs14_mem_eq hs14_df hs14_rsp hcc89
    refine ⟨f, tr2 ++ trTail, hrun2 f trTail hrunTail, hcl2 trTail hclTail, ?_, hret, hres, hf_agree, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen2, hlenTail, hblt]
    · intro x hx; rw [hobs2_app, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hobs2_rsp x hx
      · exact hobsTail_rsp x hx
    · rw [hobs2_app, calls_append, hcalls2, hcallsTail]; rfl
    · rw [hobs2_app, dataBytes_append, hreads2, hreadsTail]; simp [hblt]
    · rw [hobs2_app, dataBytes_append, hwrites2, hwritesTail]; simp [hblt]
    · simp only [List.map_append, pcs2, pcsTail, nonOverflowPCs, hblt, List.append_assoc, ite_true]
  · obtain ⟨f, trTail, hrunTail, hclTail, hlenTail, hret, hres, hf_agree,
        hobsTail_rsp, hcallsTail, hreadsTail, hwritesTail, pcsTail⟩ :=
      postcall_cover_run e m a hent hadm hbound htext calleeBase hfetch hloaded sPost s14 hlt hagree
        hsaved_ret hsaved_rbx hsaved_rbp hsaved_r12 hsaved_r13 hsaved_r14 hsaved_r15
        pending htp hov hblt hs14_live hs14_rip hs14_mem_eq hs14_df hs14_rsp
        hs14_rax hs14_rcx hs14_r12 hs14_r13 hcc89
    refine ⟨f, tr2 ++ trTail, hrun2 f trTail hrunTail, hcl2 trTail hclTail, ?_, hret, hres, hf_agree, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen2, hlenTail, hblt]
    · intro x hx; rw [hobs2_app, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hobs2_rsp x hx
      · exact hobsTail_rsp x hx
    · rw [hobs2_app, calls_append, hcalls2, hcallsTail]; rfl
    · rw [hobs2_app, dataBytes_append, hreads2, hreadsTail]; simp [hblt]
    · rw [hobs2_app, dataBytes_append, hwrites2, hwritesTail]; simp [hblt]
    · simp only [List.map_append, pcs2, pcsTail, nonOverflowPCs, hblt, List.append_assoc, ite_false]

private theorem postcall_run
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (htext : e.textSize = (presetBytes a.preset).size)
    (calleeBase : Val)
    (hfetch : e.fetch = combinedFetch a.preset (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (hloaded : e.loaded = (fun mem =>
      bytesLoaded (linkedBytes a.preset (calleeBase - (e.base + 0x51#64))) e.base mem ∧
      bytesLoaded (cBytes a.preset) calleeBase mem))
    (sPost : Cpu)
    (hlt : builderIndexVal m a < buildersCount m a)
    (hlive : sPost.ms = none) (hrip : sPost.rip = e.base + 0x51#64)
    (hdf : sPost.flags.df = false)
    (hrsp : sPost.regs.get .rsp = e.cpu.regs.get .rsp - 104#64)
    (hrbx : sPost.regs.get .rbx = addr a.state)
    (hrbp : sPost.regs.get .rbp = addr a.builderIndex)
    (hr12 : sPost.regs.get .r12 = addr a.bidAmount)
    (hr13 : sPost.regs.get .r13 = addr a.out)
    (hsaved_ret : sPost.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp))
    (hsaved_rbx : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 8#64) = e.cpu.regs.get .rbx)
    (hsaved_rbp : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 16#64) = e.cpu.regs.get .rbp)
    (hsaved_r12 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 24#64) = e.cpu.regs.get .r12)
    (hsaved_r13 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 32#64) = e.cpu.regs.get .r13)
    (hsaved_r14 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 40#64) = e.cpu.regs.get .r14)
    (hsaved_r15 : sPost.mem.readSize .q (e.cpu.regs.get .rsp - 48#64) = e.cpu.regs.get .r15)
    (hagree : ∀ q, ¬stack e q → ¬Within a.out 8 q → sPost.mem.read q = m q)
    (_hout0 : ∀ j < 8, sPost.mem.read (addr (a.out + j)) = 0#8)
    (hout0_u64 : HoldsU64 sPost.mem.read a.out 0)
    (hcal_none : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = none →
        sPost.regs.get .rax = 4#64)
    (hcal_some : ∀ pending, GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) = some pending →
        sPost.regs.get .rax = 0#64 ∧
        HoldsU64 sPost.mem.read (e.cpu.regs.get .rsp - 72#64).toNat pending) :
    ∃ (f : Cpu) (trPost : List (Val × Instr)),
      Run e.fetch sPost trPost f ∧
      closes 0 trPost = true ∧
      trPost.length = postSteps m a ∧
      Returned e f ∧
      spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
      (∀ q, ¬stack e q → ¬Within a.out 8 q → f.mem.read q = m q) ∧
      (∀ x ∈ observe sPost (trPost.map Prod.snd),
        ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) ∧
      calls e (observe sPost (trPost.map Prod.snd)) = [] ∧
      dataBytes e false (observe sPost (trPost.map Prod.snd)) =
        (((postReads m a).filter (·.write == false)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      dataBytes e true (observe sPost (trPost.map Prod.snd)) =
        (((postWrites m a).filter (·.write == true)).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      trPost.map Prod.fst = postPCs e.base m a := by
  let disp := calleeBase - (e.base + 0x51#64)
  have hent' := hent
  rcases hent' with ⟨_hsa, hsfit, _hboff_al, _hboff_ge, hbpart, _hwoff_al, _hwoff_ge, _hwpart,
    _hbidx_al, hbidx_fit, _hbid_al, hbid_fit, _hout_al, hout_fit, hout_state, hout_bpart, _hout_wpart,
    hout_bidx, hout_bid⟩
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadCaller : bytesLoaded (linkedBytes a.preset disp) e.base sPost.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPost.mem hagree
  let rsp0 := e.cpu.regs.get .rsp
  have hstackFits : 120 ≤ rsp0.toNat + 8 ∧ rsp0.toNat + 8 ≤ 2 ^ 64 := by
    simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
  obtain ⟨_hsub104_8, hadd104_32, _hadd112_8, _hcstkFits, _hcalign, _htmpalign,
    _hdisjOutStack, _hstk_sub, htmp_sub, _h112j_sub⟩ := callee_stack_helpers rsp0 hstackFits
  have hcan_ret_post : canonical (sPost.mem.readSize .q rsp0) = true := by
    rw [hsaved_ret]; exact hadm.returnCanonical
  have hobs_cons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest :=
    fun _ _ _ => rfl
  -- 0x51: test %rax, %rax
  have hf51 : e.fetch sPost = some iTestRax := by
    rw [hfetch]; exact fetch_caller_lift sPost 0x51 iTestRax hloadCaller hrip rfl (by decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step iTestRax sPost := ⟨_, rfl⟩
  have hst1 := step_test_reg_reg_q sPost .rax .rax 3 hlive; rw [← hs1_def] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_regs, hs1_rip', hs1_df', hs1_fl⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 0x54 := by
    rw [hs1_rip', hrip]; exact bv_add_ofNat e.base 0x51 3
  have hs1_load : bytesLoaded (linkedBytes a.preset disp) e.base s1.mem := hs1_mem ▸ hloadCaller
  have hs1_df : s1.flags.df = false := by rw [hs1_df', hdf]
  have hs1_rsp : s1.regs.get .rsp = rsp0 - 104#64 := by rw [hs1_regs, hrsp]
  have hf54 : e.fetch s1 = some iJneErr := by
    rw [hfetch]; exact fetch_caller_lift s1 0x54 iJneErr hs1_load hs1_rip rfl (by decide)
  have hcan9d : canonical (s1.rip + 2#64 + 0x47#64) = true := by
    rw [hs1_rip, bv_add_ofNat_2 e.base 0x54 2 0x47]
    exact bytesLoaded_canonical_at hs1_load 0x9d (by rw [linkedBytes_size]; decide)
  cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
  | none =>
    have hcal := hcal_none htp
    have hev54 : Cc.eval .ne s1.flags = true := by
      rw [hs1_fl, cc_ne_test_self_q, hcal]; decide
    obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step iJneErr s1 := ⟨_, rfl⟩
    have hst2 := step_jcc_taken .ne 0x47#64 2 s1 hs1_live hev54 hcan9d; rw [← hs2_def] at hst2
    obtain ⟨hs2_live, hs2_mem, hs2_rip', hs2_df', hs2_regs⟩ := hst2
    have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 0x9d := by
      rw [hs2_rip', hs1_rip, bv_add_ofNat_2 e.base 0x54 2 0x47]
    have hs2_mem_eq : s2.mem = sPost.mem := by rw [hs2_mem, hs1_mem]
    have hs2_df : s2.flags.df = false := by rw [hs2_df', hs1_df]
    have hs2_rsp : s2.regs.get .rsp = rsp0 - 104#64 := by rw [hs2_regs, hs1_rsp]
    have hs2_rax : s2.regs.get .rax = 4#64 := by rw [hs2_regs, hs1_regs, hcal]
    obtain ⟨f, trEp, hrunEp, hclEp, hmapEp, hlenEp, _hf_ms, hf_mem, hf_rip, hf_rsp, hf_df,
        hf_rax, hf_r15, hf_r14, hf_r13, hf_r12, hf_rbp, hf_rbx, hf_other, hnocallEp, hobsEp_rsp, pcsEp⟩ :=
      epilogue_run e a.preset disp calleeBase hfetch s2 0x9d (Or.inl rfl) rsp0
        (hs2_mem_eq ▸ hloadCaller) hs2_live hs2_rip hs2_rsp hs2_df (by rw [hs2_mem_eq]; exact hcan_ret_post)
    let tr := (sPost.rip, iTestRax) :: (s1.rip, iJneErr) :: trEp
    have hrun : Run e.fetch sPost tr f :=
      run_step_opaque hlive hf51 hs1_def <|
      run_step_opaque hs1_live hf54 hs2_def hrunEp
    have hcl : closes 0 tr = true := by
      simp only [tr]
      rw [closes_prefix_noncall_nonret rfl rfl, closes_prefix_noncall_nonret rfl rfl]
      exact hclEp
    have hret : Returned e f :=
      returned_of_epilogue e f s2 rsp0 rfl hf_mem hf_rip hf_rsp hf_df
        hf_r15 hf_r14 hf_r13 hf_r12 hf_rbp hf_rbx hf_other
        (by rw [hs2_mem_eq]; exact hsaved_ret) (by rw [hs2_mem_eq]; exact hsaved_rbx)
        (by rw [hs2_mem_eq]; exact hsaved_rbp) (by rw [hs2_mem_eq]; exact hsaved_r12)
        (by rw [hs2_mem_eq]; exact hsaved_r13) (by rw [hs2_mem_eq]; exact hsaved_r14)
        (by rw [hs2_mem_eq]; exact hsaved_r15)
    have hres : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
      dsimp only [spec]; rw [spec_result_eq_expectedOutcome]
      have hexp : expectedOutcome m a = .overflow := by
        unfold expectedOutcome
        simp only [Nat.not_le.mpr hlt, ↓reduceIte, htp]
      rw [hexp]
      refine ⟨?_, ?_⟩
      · rw [hf_rax, hs2_rax]; rfl
      · rw [hf_mem, hs2_mem_eq]; exact hout0_u64
    have hobs : observe sPost (tr.map Prod.snd) =
        [(sPost, iTestRax), (s1, iJneErr)] ++ observe s2 epilogueInstrs := by
      change observe sPost (iTestRax :: iJneErr :: trEp.map Prod.snd) = _
      rw [hobs_cons, ← hs1_def, hobs_cons, ← hs2_def, hmapEp]; rfl
    have hepi_nil : ∀ b, dataBytes e b (observe s2 epilogueInstrs) = [] := fun b =>
      epilogue_dataBytes_nil e m a hbound s2 rsp0 hobsEp_rsp rfl b
    have hpre_nil : ∀ b, dataBytes e b [(sPost, iTestRax), (s1, iJneErr)] = [] := fun b => by
      apply dataBytes_eq_nil_of_stack
      intro x hx da hda _ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [accessOf, dataAccesses, operandAccess] at hda
    refine ⟨f, tr, hrun, hcl, ?_, hret, hres, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [tr, List.length_cons, hlenEp, postSteps, htp]
    · intro q hns hno; rw [hf_mem, hs2_mem_eq]; exact hagree q hns hno
    · intro x hx
      rw [hobs, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨104, by decide, hrsp⟩
        · exact ⟨104, by decide, hs1_rsp⟩
      · exact hobsEp_rsp x hx
    · rw [hobs, calls_append]
      have hc1 : calls e [(sPost, iTestRax), (s1, iJneErr)] = [] := by
        apply calls_eq_nil_of_no_call
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl
      have hc2 : calls e (observe s2 epilogueInstrs) = [] := by
        apply calls_eq_nil_of_no_call; exact hnocallEp
      rw [hc1, hc2]; rfl
    · rw [hobs, dataBytes_append, hpre_nil false, hepi_nil false]
      simp [postReads, htp]
    · rw [hobs, dataBytes_append, hpre_nil true, hepi_nil true]
      simp [postWrites, htp]
    · simp only [tr, List.map_cons, hrip, hs1_rip, pcsEp, postPCs, htp, bytePCs, List.map_nil,
        List.cons_append, List.nil_append]
  | some pending =>
    obtain ⟨hrax0, htmp_hold⟩ := hcal_some pending htp
    obtain ⟨s12, tr12, hrun12, hcl12, hlen12, hobs12_app, hs12_live, hs12_rip, hs12_mem_eq,
        hs12_df, hs12_rsp, hs12_rax, hs12_rcx, hs12_r12, hs12_r13, hcc84,
        hobs12_rsp, hcalls12, hreads12, hwrites12, pcs12⟩ :=
      postcall_prefix12_run e m a hent hadm hbound htext calleeBase hfetch hloaded sPost hlt
        hlive hrip hdf hrsp hrbx hrbp hr12 hr13 hagree pending hrax0 htmp_hold
    by_cases hov : 2 ^ 64 ≤ minDepositAmount + pending
    · obtain ⟨f, trTail, hrunTail, hclTail, hlenTail, hret, hres, hf_agree,
          hobsTail_rsp, hcallsTail, hreadsTail, hwritesTail, pcsTail⟩ :=
        postcall_ov_run e m a hadm hbound htext calleeBase hfetch hloaded sPost s12 hlt hagree
          hsaved_ret hsaved_rbx hsaved_rbp hsaved_r12 hsaved_r13 hsaved_r14 hsaved_r15 hout0_u64
          pending htp hov hs12_live hs12_rip hs12_mem_eq hs12_df hs12_rsp hcc84
      refine ⟨f, tr12 ++ trTail, hrun12 f trTail hrunTail, hcl12 trTail hclTail, ?_, hret, hres, hf_agree, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen12, hlenTail, postSteps, htp, hov]
      · intro x hx; rw [hobs12_app, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hobs12_rsp x hx
        · exact hobsTail_rsp x hx
      · rw [hobs12_app, calls_append, hcalls12, hcallsTail]; rfl
      · rw [hobs12_app, dataBytes_append, hreads12, hreadsTail, List.append_nil]; simp [postReads, htp, hov]
      · rw [hobs12_app, dataBytes_append, hwrites12, hwritesTail]; simp [postWrites, htp, hov]
      · simp only [List.map_append, pcs12, pcsTail, postPCs, htp, hov, ite_true]
    · obtain ⟨f, trTail, hrunTail, hclTail, hlenTail, hret, hres, hf_agree,
          hobsTail_rsp, hcallsTail, hreadsTail, hwritesTail, pcsTail⟩ :=
        postcall_nonov_run e m a hent hadm hbound htext calleeBase hfetch hloaded sPost s12 hlt hagree
          hsaved_ret hsaved_rbx hsaved_rbp hsaved_r12 hsaved_r13 hsaved_r14 hsaved_r15 hout0_u64
          pending htp hov hs12_live hs12_rip hs12_mem_eq hs12_df hs12_rsp hs12_rax hs12_rcx
          hs12_r12 hs12_r13 hcc84
      refine ⟨f, tr12 ++ trTail, hrun12 f trTail hrunTail, hcl12 trTail hclTail, ?_, hret, hres, hf_agree, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, hlen12, hlenTail, postSteps, htp, hov, ↓reduceIte]
        split <;> omega
      · intro x hx; rw [hobs12_app, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hobs12_rsp x hx
        · exact hobsTail_rsp x hx
      · rw [hobs12_app, calls_append, hcalls12, hcallsTail]; rfl
      · rw [hobs12_app, dataBytes_append, hreads12, hreadsTail]
        by_cases hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
        · simp [postReads, htp, hov, hblt]
        · simp [postReads, htp, hov, hblt, List.filter_append, List.append_assoc]
      · rw [hobs12_app, dataBytes_append, hwrites12, hwritesTail]
        by_cases hblt : builderBalance m a (builderIndexVal m a) < minDepositAmount + pending
        · simp [postWrites, htp, hov, hblt]
        · simp [postWrites, htp, hov, hblt]
      · simp only [List.map_append, pcs12, pcsTail, postPCs, htp, hov, ite_false]

/-! ### Top-Level Evaluation, `equal`, `publicTrace`, `nonVacuity` -/

private def fullReads (m : Lantern.Reference.Memory) (a : Args) (rsp0 : Val) : List DataAccess :=
  let pre : List DataAccess :=
    [⟨false, addr a.builderIndex, 8⟩, ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩]
  if buildersCount m a ≤ builderIndexVal m a then pre
  else
    pre ++
    (⟨false, addr (a.state + buildersOffset a.preset), 8⟩ ::
      CalleeTrace.fullAccesses m (toCalleeArgs a (rsp0 - 72#64).toNat) (rsp0 - 112#64)) ++
    postReads m a

private def fullWrites (m : Lantern.Reference.Memory) (a : Args) : List DataAccess :=
  let pre : List DataAccess := [⟨true, addr a.out, 8⟩]
  if buildersCount m a ≤ builderIndexVal m a then pre
  else pre ++ postWrites m a

private def fullCalls (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if buildersCount m a ≤ builderIndexVal m a then []
  else ["lantern_get_pending_balance_to_withdraw_for_builder"]

private def fullSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if buildersCount m a ≤ builderIndexVal m a then 24
  else 15 + 7 + (CalleeTrace.fullInstrs m (toCalleeArgs a 0)).length + postSteps m a

private theorem fullSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    fullSteps m a ≤ stepBound m a := by
  unfold fullSteps stepBound
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · simp [hge]; omega
  · simp only [hge, ↓reduceIte]
    have h1 := CalleeTrace.fullInstrs_length_le m (toCalleeArgs a 0)
    have h2 := postSteps_le m a
    unfold CalleeTrace.stepBound at h1
    unfold Lantern.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound
      Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.stepBound
    omega

private theorem observe_append_eq {s1 s2 : Cpu} {l1 l2 : List Instr}
    (hs2 : s2 = l1.foldl (fun st i => X86.step i st) s1) :
    observe s1 (l1 ++ l2) = observe s1 l1 ++ observe s2 l2 := by
  induction l1 generalizing s1 with
  | nil => simp only [List.nil_append, List.foldl_nil] at hs2 ⊢; subst hs2; rfl
  | cons i rest ih =>
    simp only [List.cons_append, observe, List.cons.injEq, true_and]
    exact ih (by simpa [List.foldl_cons] using hs2)

private theorem fullInstrs_out_irrel (m : Lantern.Reference.Memory) (a : Args) (o1 o2 : Nat) :
    CalleeTrace.fullInstrs m (toCalleeArgs a o1) = CalleeTrace.fullInstrs m (toCalleeArgs a o2) :=
  CalleeTrace.fullInstrs_out_irrel m a.preset a.state a.builderIndex o1 o2

/-- The relocated call instruction is part of the public executable configuration. -/
def linkedCallInstruction (e : Env) : Option Instr :=
  e.fetch { e.cpu with rip := e.base + 0x4c#64 }

private theorem linkedCallInstruction_eq {e : Env} {p : Preset} {calleeBase : Val}
    (fetch : e.fetch = combinedFetch p (calleeBase - (e.base + 0x51#64)) e.base calleeBase)
    (loaded : bytesLoaded (linkedBytes p (calleeBase - (e.base + 0x51#64))) e.base e.cpu.mem) :
    linkedCallInstruction e = some (iCall (calleeBase - (e.base + 0x51#64))) := by
  rw [linkedCallInstruction, fetch]
  exact fetch_caller_lift { e.cpu with rip := e.base + 0x4c#64 } 0x4c _ loaded rfl rfl (by change 76 + 5 ≤ 212; decide)

private def expectedPCs (base : Val) (m : Lantern.Reference.Memory) (a : Args)
    (leaf : List Val) : List Val :=
  prologuePCs base ++
    if buildersCount m a ≤ builderIndexVal m a then
      bytePCs base [0xc0] ++ epiloguePCs base 0xc5
    else callPCs base ++ leaf ++ postPCs base m a

private def ControlChecked (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (trace : List (Val × Instr)) : Prop :=
  ∃ calleeBase leaf,
    linkedCallInstruction e = some (iCall (calleeBase - (e.base + 0x51#64))) ∧
    (builderIndexVal m a < buildersCount m a → LeafControl e m a calleeBase leaf) ∧
    trace.map Prod.fst = expectedPCs e.base m a leaf

private theorem eval_fn_invalid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hhas : HasCalleePreset e a.preset)
    (hge : buildersCount m a ≤ builderIndexVal m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((fullReads m a (e.cpu.regs.get .rsp)).filter (·.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        (((fullWrites m a).filter (·.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = fullCalls m a ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = fullSteps m a ∧
      (builderIndexVal m a < buildersCount m a →
        ∃ beforeLeaf leafTrace afterLeaf sC fC calleeBase, trace = beforeLeaf ++ leafTrace ++ afterLeaf ∧
          FullLeafChecked e m a sC fC leafTrace calleeBase) ∧
      ControlChecked e m a trace := by
  have hhas' := hhas
  obtain ⟨htext, _heo, _hval, calleeBase, _hsig, hcan_cb, _hcb_fit, hcname, hcauth, hdisjCode, hfetch, hloaded⟩ := hhas'
  obtain ⟨sPre, trPre, hrunPre, hobsPre_len, hlenPre, hnonrcPre, hsPre_live, hsPre_df,
      hsPre_rsp, _hsPre_rdi, hsPre_rbx, hsPre_rbp, hsPre_r12, hsPre_r13, _hsPre_rsi,
      hsPre_ret, hsPre_rbx_slot, hsPre_rbp_slot, hsPre_r12_slot, hsPre_r13_slot,
      hsPre_r14_slot, hsPre_r15_slot, hsPre_agree, hsPre_out0_bytes, hsPre_out0,
      hreadsPre, hwritesPre, hcallsPre, hobsPre_rsp, hsPre_inv, hsPre_val, prePCs, preExtra⟩ :=
    prologue_run e m a hent hhas hadm hbound
  have hrun_split : ∀ {s1 s2 s3 : Cpu} {t1 t2 : List (Val × Instr)},
      Run e.fetch s1 t1 s2 → Run e.fetch s2 t2 s3 → Run e.fetch s1 (t1 ++ t2) s3 := by
    intro s1 s2 s3 t1 t2 hr1 hr2
    induction hr1 with
    | nil _ => exact hr2
    | step hlv hf _ ih => exact .step hlv hf (ih hr2)
  have hfold_of_run : ∀ {s1 s2 : Cpu} {t : List (Val × Instr)},
      Run e.fetch s1 t s2 → s2 = (t.map Prod.snd).foldl (fun st i => X86.step i st) s1 := by
    intro s1 s2 t hr
    induction hr with
    | nil _ => rfl
    | step _ _ _ ih => simp only [List.map_cons, List.foldl_cons]; exact ih
  have sInv_rip := hsPre_inv hge
  let disp := calleeBase - (e.base + 0x51#64)
  have hloadPair0 : bytesLoaded (linkedBytes a.preset disp) e.base e.cpu.mem ∧
      bytesLoaded (cBytes a.preset) calleeBase e.cpu.mem := by
    have hl := hadm.loaded; rw [hloaded] at hl; exact hl
  have hloadPre : bytesLoaded (linkedBytes a.preset disp) e.base sPre.mem :=
    bytesLoaded_caller_of_agree e m a hadm htext disp hloadPair0.1 sPre.mem hsPre_agree
  have hf_c0 : e.fetch sPre = some iMovInv := by
    rw [hfetch]; exact fetch_caller_lift sPre 0xc0 iMovInv hloadPre sInv_rip rfl (by decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step iMovInv sPre := ⟨_, rfl⟩
  have hst1 := step_mov_reg_imm_d sPre .rax 0x1f#64 5 hsPre_live; rw [← hs1_def] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip', hs1_df', hs1_rax', hs1_other⟩ := hst1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 0xc5 := by
    rw [hs1_rip', sInv_rip]; exact bv_add_ofNat e.base 0xc0 5
  have hs1_mem_eq : s1.mem = sPre.mem := hs1_mem
  have hs1_df : s1.flags.df = false := by rw [hs1_df', hsPre_df]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp - 104#64 := by rw [hs1_other .rsp (by decide), hsPre_rsp]
  have hs1_rax : s1.regs.get .rax = 0x1f#64 := by
    rw [hs1_rax']; simp [Value.writeView, Value.trunc, Size.mask]
  have hcan_ret_s1 : canonical (s1.mem.readSize .q (e.cpu.regs.get .rsp)) = true := by
    rw [hs1_mem_eq, hsPre_ret]; exact hadm.returnCanonical
  obtain ⟨f, trEp, hrunEp, hclEp, hmapEp, hlenEp, _hf_ms, hf_mem, hf_rip, hf_rsp, hf_df,
      hf_rax, hf_r15, hf_r14, hf_r13, hf_r12, hf_rbp, hf_rbx, hf_other, hnocallEp, hobsEp_rsp, pcsEp⟩ :=
    epilogue_run e a.preset disp calleeBase hfetch s1 0xc5 (Or.inr (Or.inr rfl)) (e.cpu.regs.get .rsp)
      (hs1_mem_eq ▸ hloadPre) hs1_live hs1_rip hs1_rsp hs1_df hcan_ret_s1
  let trTail : List (Val × Instr) := (sPre.rip, iMovInv) :: trEp
  have hrunTail : Run e.fetch sPre trTail f := run_step_opaque hsPre_live hf_c0 hs1_def hrunEp
  have hclTail : closes 0 trTail = true := by
    simp only [trTail]; rw [closes_prefix_noncall_nonret rfl rfl]; exact hclEp
  have hrun : Run e.fetch e.cpu (trPre ++ trTail) f := hrun_split hrunPre hrunTail
  have hcl : closes 0 (trPre ++ trTail) = true := closes_append_nonret hnonrcPre hclTail
  have hret : Returned e f :=
    returned_of_epilogue e f s1 (e.cpu.regs.get .rsp) rfl hf_mem hf_rip hf_rsp hf_df
      hf_r15 hf_r14 hf_r13 hf_r12 hf_rbp hf_rbx hf_other
      (by rw [hs1_mem_eq]; exact hsPre_ret) (by rw [hs1_mem_eq]; exact hsPre_rbx_slot)
      (by rw [hs1_mem_eq]; exact hsPre_rbp_slot) (by rw [hs1_mem_eq]; exact hsPre_r12_slot)
      (by rw [hs1_mem_eq]; exact hsPre_r13_slot) (by rw [hs1_mem_eq]; exact hsPre_r14_slot)
      (by rw [hs1_mem_eq]; exact hsPre_r15_slot)
  have hobs : observe e.cpu ((trPre ++ trTail).map Prod.snd) =
      observe e.cpu (prologuePrefixInstrs a.preset) ++ [(sPre, iMovInv)] ++ observe s1 epilogueInstrs := by
    rw [List.map_append, observe_append_eq (hfold_of_run hrunPre), hobsPre_len]
    have hobsT : observe sPre (trTail.map Prod.snd) = [(sPre, iMovInv)] ++ observe s1 epilogueInstrs := by
      change observe sPre (iMovInv :: trEp.map Prod.snd) = _
      have hcons : ∀ st i rest, observe st (i :: rest) = (st, i) :: observe (X86.step i st) rest := fun _ _ _ => rfl
      rw [hcons, ← hs1_def, hmapEp]; rfl
    rw [hobsT, ← List.append_assoc]
  have hm1_nil : ∀ b, dataBytes e b [(sPre, iMovInv)] = [] := fun b => by
    apply dataBytes_eq_nil_of_stack; intro x hx da hda _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; simp [accessOf, dataAccesses, operandAccess] at hda
  have hreads : (project e f (trPre ++ trTail)).reads =
      (((fullReads m a (e.cpu.regs.get .rsp)).filter (·.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change dataBytes e false (observe e.cpu ((trPre ++ trTail).map Prod.snd)) = _
    rw [hobs, dataBytes_append, dataBytes_append, hreadsPre, hm1_nil false,
        epilogue_dataBytes_nil e m a hbound s1 (e.cpu.regs.get .rsp) hobsEp_rsp rfl false]
    simp [fullReads, hge]
  have hwrites : (project e f (trPre ++ trTail)).writes =
      (((fullWrites m a).filter (·.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change dataBytes e true (observe e.cpu ((trPre ++ trTail).map Prod.snd)) = _
    rw [hobs, dataBytes_append, dataBytes_append, hwritesPre, hm1_nil true,
        epilogue_dataBytes_nil e m a hbound s1 (e.cpu.regs.get .rsp) hobsEp_rsp rfl true]
    simp [fullWrites, hge]
  have hcalls : (project e f (trPre ++ trTail)).calls = fullCalls m a := by
    change calls e (observe e.cpu ((trPre ++ trTail).map Prod.snd)) = _
    rw [hobs, calls_append, calls_append, hcallsPre]
    have hc1 : calls e [(sPre, iMovInv)] = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; rfl
    have hc2 : calls e (observe s1 epilogueInstrs) = [] := by
      apply calls_eq_nil_of_no_call; exact hnocallEp
    rw [hc1, hc2]; simp [fullCalls, hge]
  have hsteps : (project e f (trPre ++ trTail)).steps = fullSteps m a := by
    change (trPre ++ trTail).length = fullSteps m a
    simp only [List.length_append, hlenPre, trTail, List.length_cons, hlenEp, fullSteps, hge, ↓reduceIte]
  have hres : spec.result m a (project e f (trPre ++ trTail)).status (project e f (trPre ++ trTail)).after := by
    dsimp only [spec, project]; rw [spec_result_eq_expectedOutcome]
    have hexp : expectedOutcome m a = .invalidIndex := by unfold expectedOutcome; simp [hge]
    rw [hexp]
    refine ⟨by rw [hf_rax, hs1_rax]; rfl, ?_⟩
    rw [hf_mem, hs1_mem_eq]; exact hsPre_out0
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f (trPre ++ trTail)) := by
    refine
      { result := hres
        writes := fun p hp => by
          rw [hwrites] at hp
          simp only [fullWrites, hge, ↓reduceIte, List.filter_cons, List.filter_nil, beq_self_eq_true,
            ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filter,
            Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, DataAccess.addresses,
            List.mem_map, List.mem_range] at hp
          rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
          have hout_fit : Fits a.out 8 := by rcases hent with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩; exact hf
          rw [← addr_eq_of_within_range hout_fit hj]
          exact Or.inl (within_out_of_within_range hout_fit hj)
        reads := fun p hp => by
          rw [hreads] at hp
          simp only [fullReads, hge, ↓reduceIte, List.filter_cons, List.filter_nil, beq_self_eq_true,
            ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_filter,
            Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append,
            DataAccess.addresses, List.mem_map, List.mem_range] at hp
          rcases hent with ⟨_, hsfit, _, _, _, _, _, _, _, hbidx_fit, _⟩
          rcases hp with ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, _⟩
          · left; right; right; right; left
            exact within_of_add hbidx_fit hj
          · left; left
            have hlt_c : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by
              unfold Fits at hsfit; have := builders_count_offset_fits a.preset; omega
            rw [addr_add_nat _ _ hlt_c]
            exact within_state_field_add a hsfit (builders_count_offset_fits a.preset) j hj
        unchanged := fun p hnw _ hns => by
          dsimp only [project]; rw [hf_mem, hs1_mem_eq]
          exact hsPre_agree p hns hnw
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; unfold fullCalls at hc; simp [hge] at hc
        stack := by
          dsimp only [project, stackUse]
          change _ ≤ 120
          have hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
            simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
          have h1 := hstackFits.1; have h2 := hstackFits.2
          have hfold : ∀ (l : List (Cpu × Instr)) (acc : Nat), acc ≤ 120 →
              (∀ x ∈ l, ∃ k : Nat, k ≤ 104 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) →
              l.foldl (fun ac x => max ac (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc ≤ 120 := by
            intro l; induction l with
            | nil => intro acc ha _; exact ha
            | cons x xs ih =>
              intro acc ha hmem
              obtain ⟨k, hk, hxrsp⟩ := hmem x (by simp)
              have hdiff : (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120 := by
                rw [hxrsp]; exact bv_rsp_sub_k_diff _ h1 h2 k (by omega)
              exact ih (max acc _) (Nat.max_le.mpr ⟨ha, hdiff⟩) (fun y hy => hmem y (by simp [hy]))
          apply hfold _ 0 (by decide)
          intro x hx
          rw [hobs, List.mem_append, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · exact hobsPre_rsp x hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
            exact ⟨104, by decide, hsPre_rsp⟩
          · exact hobsEp_rsp x hx
        steps := by rw [hsteps]; exact fullSteps_le m a
        effects := rfl }
  refine ⟨f, trPre ++ trTail, hrun, hcl, hguar, hret, hreads, hwrites, hcalls, rfl, hsteps,
    fun hi => False.elim (Nat.not_lt_of_ge hge hi), calleeBase, [], linkedCallInstruction_eq hfetch hloadPair0.1,
    fun hi => False.elim (Nat.not_lt_of_ge hge hi), ?_⟩
  rw [List.map_append, prePCs, expectedPCs, ite_eq_left hge]
  change prologuePCs e.base ++ (sPre.rip :: trEp.map Prod.fst) = _
  rw [sInv_rip, pcsEp]
  rfl

private theorem valid_writes_subset (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hge : ¬(buildersCount m a ≤ builderIndexVal m a))
    (p : Val)
    (hp : p ∈ (((fullWrites m a).filter (·.write == true)).flatMap DataAccess.addresses).filter
      (fun p => !(decide (stack e p)) && !(decide (code e p)))) :
    spec.writable m a p := by
  simp only [fullWrites, hge, ↓reduceIte, List.filter_append, List.flatMap_append,
    List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_filter, List.mem_append,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
  rcases hent with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hout_fit, _⟩
  rcases hp with ⟨h1, _⟩ | ⟨h2, _⟩
  · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at h1
    rcases h1 with ⟨j, hj, rfl⟩
    exact within_of_add hout_fit hj
  · simp only [postWrites] at h2
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => simp only [htp] at h2; simp at h2
    | some pending =>
      simp only [htp] at h2
      split at h2
      · simp at h2
      · split at h2
        · simp at h2
        · simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
            List.flatMap_cons, List.flatMap_nil, List.append_nil,
            DataAccess.addresses, List.mem_map, List.mem_range] at h2
          rcases h2 with ⟨j, hj, rfl⟩
          exact within_of_add hout_fit hj

private theorem valid_reads_subset (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hge : ¬(buildersCount m a ≤ builderIndexVal m a))
    (p : Val)
    (hp : p ∈ (((fullReads m a (e.cpu.regs.get .rsp)).filter (·.write == false)).flatMap
      DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p)))) :
    spec.readable m a p := by
  have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
  simp only [fullReads, hge, ↓reduceIte, List.filter_append, List.flatMap_append,
    List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_filter, List.mem_append,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
  have hent' := hent
  rcases hent' with ⟨_, hsfit, _, _, hbpart, _, _, hwpart, _, hbidx_fit, _, hbid_fit, _⟩
  rcases hp with ((⟨hbi, _⟩ | ⟨hbc, _⟩) | (⟨hboff, _⟩ | ⟨hcal, hnsnc⟩)) | ⟨hpost, _⟩
  · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hbi
    rcases hbi with ⟨j, hj, rfl⟩
    right; right; right; left
    exact within_of_add hbidx_fit hj
  · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hbc
    rcases hbc with ⟨j, hj, rfl⟩
    have hlt_c : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by
      unfold Fits at hsfit; have := builders_count_offset_fits a.preset; omega
    left; rw [addr_add_nat _ _ hlt_c]
    exact within_state_field_add a hsfit (builders_count_offset_fits a.preset) j hj
  · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hboff
    rcases hboff with ⟨j, hj, rfl⟩
    have hlt_o : a.state + buildersOffset a.preset + j < 2 ^ 64 := by
      unfold Fits at hsfit; have := builders_offset_fits a.preset; omega
    left; rw [addr_add_nat _ _ hlt_o]
    exact within_state_field_add a hsfit (builders_offset_fits a.preset) j hj
  · simp only [List.mem_flatMap, List.mem_filter] at hcal
    rcases hcal with ⟨da, ⟨hda, hwr⟩, hqa⟩
    have hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
      simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
    obtain ⟨_, _, _, _, _, htmpalign, _, _, htmp_sub, h112j_sub⟩ :=
      callee_stack_helpers (e.cpu.regs.get .rsp) hstackFits
    have hcEntry : GetPendingBalanceToWithdrawForBuilder.entry m
        (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat) := by
      rcases hent with ⟨hsa, hsfit', _, _, _, hwoff_al, hwoff_ge, hwpart', hbidx_al, hbidx_fit', _⟩
      have htmp_fit : Fits (e.cpu.regs.get .rsp - 72#64).toNat 8 :=
        (fits_stack_slot (e.cpu.regs.get .rsp) hstackFits (by decide : 72 ≤ 112)).1
      have htmp8 : (e.cpu.regs.get .rsp - 72#64).toNat % 8 = 0 := htmpalign hadm.aligned
      have htmp_st : ∀ q, Within (e.cpu.regs.get .rsp - 72#64).toNat 8 q → stack e q := fun q hq => by
        unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]; exact htmp_sub q hq
      refine ⟨hsa, hsfit', hwoff_al, hwoff_ge, hwpart', hbidx_al, hbidx_fit', htmp8, htmp_fit, ?_, ?_, ?_⟩
      · exact apart_of_stack_disjoint_aligned8 htmp_fit hsfit' htmp8 hsa fun q hq1 hq2 =>
          (hadm.stackApart q (htmp_st q hq1)).2.1 (Or.inl hq2)
      · have hwo8 : (a.state + withdrawalsPartOffset m a) % 8 = 0 := by omega
        exact apart_of_stack_disjoint_aligned8 htmp_fit hwpart' htmp8 hwo8 fun q hq1 hq2 =>
          (hadm.stackApart q (htmp_st q hq1)).2.1 (Or.inr (Or.inr (Or.inl hq2)))
      · exact apart_of_stack_disjoint_aligned8 htmp_fit hbidx_fit' htmp8 hbidx_al fun q hq1 hq2 =>
          (hadm.stackApart q (htmp_st q hq1)).2.1 (Or.inr (Or.inr (Or.inr (Or.inl hq2))))
    have hda_read : da.write = false := by
      cases hw : da.write
      · rfl
      · simp [hw] at hwr
    rcases CalleeTrace.fullAccesses_reads_readable m
        (toCalleeArgs a (e.cpu.regs.get .rsp - 72#64).toNat)
        (e.cpu.regs.get .rsp - 112#64) hcEntry da hda hda_read p hqa with hcr | ⟨j, hj, rfl⟩
    · rcases hcr with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · have hst : stack e (e.cpu.regs.get .rsp - 112#64 + BitVec.ofNat 64 j) := by
        unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 120 from rfl]
        exact h112j_sub j hj
      simp [hst] at hnsnc
  · simp only [postReads] at hpost
    cases htp : GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m (toCalleeArgs a 0) with
    | none => simp only [htp] at hpost; simp at hpost
    | some pending =>
      simp only [htp] at hpost
      have h_hdr : ∀ q, q ∈ ((([⟨false, addr a.builderIndex, 8⟩,
          ⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩,
          ⟨false, addr (a.state + buildersOffset a.preset), 8⟩,
          ⟨false, addr (builderAddr m a (builderIndexVal m a) + builderBalanceOffset), 8⟩].filter
            (·.write == false)).flatMap DataAccess.addresses)) →
          spec.readable m a q := by
        intro q hq
        simp only [List.filter_cons, List.filter_nil, beq_self_eq_true,
          ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · right; right; right; left
          exact within_of_add hbidx_fit hj
        · left
          have hlt_c : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by
            unfold Fits at hsfit; have := builders_count_offset_fits a.preset; omega
          rw [addr_add_nat _ _ hlt_c]
          exact within_state_field_add a hsfit (builders_count_offset_fits a.preset) j hj
        · left
          have hlt_o : a.state + buildersOffset a.preset + j < 2 ^ 64 := by
            unfold Fits at hsfit; have := builders_offset_fits a.preset; omega
          rw [addr_add_nat _ _ hlt_o]
          exact within_state_field_add a hsfit (builders_offset_fits a.preset) j hj
        · right; left
          have hbf := fits_builder_balance m a hbpart hlt
          have hlt_b : builderAddr m a (builderIndexVal m a) + builderBalanceOffset + j < 2 ^ 64 := by
            unfold Fits at hbf; omega
          rw [addr_add_nat _ _ hlt_b]
          exact within_builder_balance_add m a hbpart hlt j hj
      split at hpost
      · exact h_hdr p hpost
      · split at hpost
        · exact h_hdr p hpost
        · simp only [List.filter_append, List.flatMap_append, List.mem_append] at hpost
          rcases hpost with hpost | hpost
          · exact h_hdr p hpost
          · simp only [List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
              List.mem_map, List.mem_range] at hpost
            rcases hpost with ⟨j, hj, rfl⟩
            right; right; right; right
            exact within_of_add hbid_fit hj

private theorem eval_fn_valid (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hhas : HasCalleePreset e a.preset)
    (hge : ¬(buildersCount m a ≤ builderIndexVal m a)) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((fullReads m a (e.cpu.regs.get .rsp)).filter (·.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        (((fullWrites m a).filter (·.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = fullCalls m a ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = fullSteps m a ∧
      (builderIndexVal m a < buildersCount m a →
        ∃ beforeLeaf leafTrace afterLeaf sC fC calleeBase, trace = beforeLeaf ++ leafTrace ++ afterLeaf ∧
          FullLeafChecked e m a sC fC leafTrace calleeBase) ∧
      ControlChecked e m a trace := by
  have hhas' := hhas
  obtain ⟨htext, _heo, _hval, calleeBase, _hsig, hcan_cb, _hcb_fit, hcname, hcauth, hdisjCode, hfetch, hloaded⟩ := hhas'
  obtain ⟨sPre, trPre, hrunPre, hobsPre_len, hlenPre, hnonrcPre, hsPre_live, hsPre_df,
      hsPre_rsp, _hsPre_rdi, hsPre_rbx, hsPre_rbp, hsPre_r12, hsPre_r13, _hsPre_rsi,
      hsPre_ret, hsPre_rbx_slot, hsPre_rbp_slot, hsPre_r12_slot, hsPre_r13_slot,
      hsPre_r14_slot, hsPre_r15_slot, hsPre_agree, hsPre_out0_bytes, hsPre_out0,
      hreadsPre, hwritesPre, hcallsPre, hobsPre_rsp, hsPre_inv, hsPre_val, prePCs, preExtra⟩ :=
    prologue_run e m a hent hhas hadm hbound
  have hrun_split : ∀ {s1 s2 s3 : Cpu} {t1 t2 : List (Val × Instr)},
      Run e.fetch s1 t1 s2 → Run e.fetch s2 t2 s3 → Run e.fetch s1 (t1 ++ t2) s3 := by
    intro s1 s2 s3 t1 t2 hr1 hr2
    induction hr1 with
    | nil _ => exact hr2
    | step hlv hf _ ih => exact .step hlv hf (ih hr2)
  have hfold_of_run : ∀ {s1 s2 : Cpu} {t : List (Val × Instr)},
      Run e.fetch s1 t s2 → s2 = (t.map Prod.snd).foldl (fun st i => X86.step i st) s1 := by
    intro s1 s2 t hr
    induction hr with
    | nil _ => rfl
    | step _ _ _ ih => simp only [List.map_cons, List.foldl_cons]; exact ih
  have hlt : builderIndexVal m a < buildersCount m a := Nat.lt_of_not_le hge
  have hsVal_rip := hsPre_val hlt
  obtain ⟨fc, trMid, hrunMid, hclMid, hlenMid, hfc_live, hfc_df, hfc_rip, hfc_rsp,
      hfc_rbx, hfc_rbp, hfc_r12, hfc_r13, hfc_ret, hfc_rbx_slot, hfc_rbp_slot,
      hfc_r12_slot, hfc_r13_slot, hfc_r14_slot, hfc_r15_slot, hfc_agree, hfc_out0_bytes,
      hfc_out0, ⟨hfc_none, hfc_some⟩, hobsMid_rsp, hcallsMid, hreadsMid, hwritesMid, fullLeaf⟩ :=
    preCall_and_callee_run e m a hent hadm hbound htext calleeBase hcan_cb hcname hcauth hdisjCode
      hfetch hloaded sPre hlt hsPre_live hsVal_rip hsPre_df hsPre_rsp
      _hsPre_rdi hsPre_rbx hsPre_rbp hsPre_r12 hsPre_r13 hsPre_agree
      hsPre_ret hsPre_rbx_slot hsPre_rbp_slot hsPre_r12_slot hsPre_r13_slot
      hsPre_r14_slot hsPre_r15_slot hsPre_out0_bytes _hsPre_rsi preExtra
  obtain ⟨f, trPost, hrunPost, hclPost, hlenPost, hret, hresPost, hf_agree,
      hobsPost_rsp, hcallsPost, hreadsPost, hwritesPost, postPCsExact⟩ :=
    postcall_run e m a hent hadm hbound htext calleeBase hfetch hloaded fc hlt
      hfc_live hfc_rip hfc_df hfc_rsp hfc_rbx hfc_rbp hfc_r12 hfc_r13
      hfc_ret hfc_rbx_slot hfc_rbp_slot hfc_r12_slot hfc_r13_slot
      hfc_r14_slot hfc_r15_slot hfc_agree hfc_out0_bytes hfc_out0 hfc_none hfc_some
  let tr := trPre ++ trMid ++ trPost
  have hrun : Run e.fetch e.cpu tr f := by
    simpa [tr, List.append_assoc] using hrun_split hrunPre (hrun_split hrunMid hrunPost)
  have hcl : closes 0 tr = true := by
    simpa [tr, List.append_assoc] using closes_append_nonret hnonrcPre (hclMid trPost hclPost)
  have hobs1 : observe e.cpu ((trPre ++ (trMid ++ trPost)).map Prod.snd) =
      observe e.cpu (prologuePrefixInstrs a.preset) ++
      observe sPre (trMid.map Prod.snd) ++
      observe fc (trPost.map Prod.snd) := by
    rw [List.map_append, List.map_append,
        observe_append_eq (hfold_of_run hrunPre),
        observe_append_eq (hfold_of_run hrunMid), hobsPre_len, List.append_assoc]
  have hobs : observe e.cpu (tr.map Prod.snd) =
      observe e.cpu (prologuePrefixInstrs a.preset) ++
      observe sPre (trMid.map Prod.snd) ++
      observe fc (trPost.map Prod.snd) := by
    simpa [tr, List.append_assoc] using hobs1
  have hreads : (project e f tr).reads =
      (((fullReads m a (e.cpu.regs.get .rsp)).filter (·.write == false)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change dataBytes e false (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs, dataBytes_append, dataBytes_append, hreadsPre, hreadsMid, hreadsPost]
    simp only [fullReads, hge, ↓reduceIte, List.filter_append, List.flatMap_append, List.append_assoc]
  have hwrites : (project e f tr).writes =
      (((fullWrites m a).filter (·.write == true)).flatMap
        DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    change dataBytes e true (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs, dataBytes_append, dataBytes_append, hwritesPre, hwritesMid, hwritesPost, List.append_nil]
    simp only [fullWrites, hge, ↓reduceIte, List.filter_append, List.flatMap_append]
  have hcalls : (project e f tr).calls = fullCalls m a := by
    change calls e (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs, calls_append, calls_append, hcallsPre, hcallsMid, hcallsPost]
    simp [fullCalls, hge]
  have hsteps : (project e f tr).steps = fullSteps m a := by
    change tr.length = fullSteps m a
    simp only [tr, List.length_append, hlenPre, hlenMid, hlenPost, fullSteps, hge, ↓reduceIte]
    rw [fullInstrs_out_irrel m a _ 0]; omega
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
    refine
      { result := hresPost
        writes := fun p hp => Or.inl (valid_writes_subset e m a hent hge p (hwrites ▸ hp))
        reads := fun p hp => Or.inl (valid_reads_subset e m a hent hadm hbound hge p (hreads ▸ hp))
        unchanged := fun p hnw _ hns => by
          dsimp only [project]; exact hf_agree p hns hnw
        rollback := fun _ _ hst => False.elim hst
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          rw [hcalls] at hc
          simp only [fullCalls, hge, ↓reduceIte, List.mem_singleton] at hc
          rw [hc]; decide
        stack := by
          dsimp only [project, stackUse]
          change _ ≤ 120
          have hstackFits : 120 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
            simpa [hbound, show spec.stackBound .x86_64 m a = 120 from rfl] using hadm.stackFits
          have h1 := hstackFits.1; have h2 := hstackFits.2
          have hfold : ∀ (l : List (Cpu × Instr)) (acc : Nat), acc ≤ 120 →
              (∀ x ∈ l, ∃ k : Nat, k ≤ 112 ∧ x.1.regs.get .rsp = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) →
              l.foldl (fun ac x => max ac (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc ≤ 120 := by
            intro l; induction l with
            | nil => intro acc ha _; exact ha
            | cons x xs ih =>
              intro acc ha hmem
              obtain ⟨k, hk, hxrsp⟩ := hmem x (by simp)
              have hdiff : (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 120 := by
                rw [hxrsp]; exact bv_rsp_sub_k_diff _ h1 h2 k hk
              exact ih (max acc _) (Nat.max_le.mpr ⟨ha, hdiff⟩) (fun y hy => hmem y (by simp [hy]))
          apply hfold _ 0 (by decide)
          intro x hx
          rw [hobs, List.mem_append, List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · obtain ⟨k, hk, hxrsp⟩ := hobsPre_rsp x hx; exact ⟨k, by omega, hxrsp⟩
          · exact hobsMid_rsp x hx
          · obtain ⟨k, hk, hxrsp⟩ := hobsPost_rsp x hx; exact ⟨k, by omega, hxrsp⟩
        steps := by rw [hsteps]; exact fullSteps_le m a
        effects := rfl }
  obtain ⟨beforeLeaf, leafTrace, sC, shape, checked, callPCsExact, control⟩ := fullLeaf
  have pairs := hadm.loaded
  rw [hloaded] at pairs
  refine ⟨f, tr, hrun, hcl, hguar, hret, hreads, hwrites, hcalls, rfl, hsteps, ?_,
    calleeBase, leafTrace.map Prod.fst, linkedCallInstruction_eq hfetch pairs.1, fun _ => control, ?_⟩
  · intro _
    refine ⟨trPre ++ beforeLeaf, leafTrace, trPost, sC, fc, calleeBase, ?_, checked⟩
    simp only [tr, shape, List.append_assoc]
  · rw [expectedPCs, ite_eq_right hge]
    simp only [tr, shape, List.map_append, prePCs, callPCsExact, postPCsExact, List.append_assoc]


private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hhas : HasCalleePreset e a.preset) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (((fullReads m a (e.cpu.regs.get .rsp)).filter (·.write == false)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        (((fullWrites m a).filter (·.write == true)).flatMap
          DataAccess.addresses).filter (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = fullCalls m a ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = fullSteps m a ∧
      (builderIndexVal m a < buildersCount m a →
        ∃ beforeLeaf leafTrace afterLeaf sC fC calleeBase, trace = beforeLeaf ++ leafTrace ++ afterLeaf ∧
          FullLeafChecked e m a sC fC leafTrace calleeBase) ∧
      ControlChecked e m a trace := by
  by_cases hge : buildersCount m a ≤ builderIndexVal m a
  · exact eval_fn_invalid e m a hent hadm hbound hhas hge
  · exact eval_fn_valid e m a hent hadm hbound hhas hge

/-- The stack scratch used by the concrete call satisfies the full pending-balance ABI. -/
theorem exec_checked_leaf (e : Env) (m : Lantern.Reference.Memory) (a : AbiArgs)
    (entry : abiEntry m a) (admitted : machine.admissible e m a.toArgs)
    (valid : builderIndexVal m a.toArgs < buildersCount m a.toArgs)
    {f : Cpu} {trace : List (Val × Instr)} (run : Run e.fetch e.cpu trace f)
    (closed : closes 0 trace = true) :
    ∃ beforeLeaf leafTrace afterLeaf sC fC calleeBase,
      trace = beforeLeaf ++ leafTrace ++ afterLeaf ∧ FullLeafChecked e m a.toArgs sC fC leafTrace calleeBase := by
  obtain ⟨⟨_, hadm, bound⟩, c⟩ := admitted
  obtain ⟨_, chosen, hrun, hclose, _, _, _, _, _, _, _, checked, _⟩ :=
    eval_fn e m a.toArgs (abiEntry_footprint entry) hadm bound c
  obtain ⟨same, _⟩ := closes_unique hrun hclose run closed
  exact same ▸ checked valid

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨_hfix, hadm, hbound⟩, hhas⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hadm hbound hhas
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem LeafControl.public {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    {base : Val} {pcs₁ pcs₂ : List Val}
    (same : SamePublic e₁ e₂) (inputs : PublicInputsAgree m₁ m₂ a)
    (left : LeafControl e₁ m₁ a base pcs₁) (right : LeafControl e₂ m₂ a base pcs₂) : pcs₁ = pcs₂ := by
  rcases same with ⟨_, _, _, _, _, outerSp, _, outerRegs⟩
  rcases left with ⟨s₁, f₁, tr₁, left, rfl, pc₁, sp₁, df₁, extra₁, calc₁⟩
  rcases right with ⟨s₂, f₂, tr₂, right, rfl, pc₂, sp₂, df₂, extra₂, calc₂⟩
  rcases left with ⟨ent₁, adm₁, words₁, run₁, close₁⟩
  rcases right with ⟨ent₂, adm₂, words₂, run₂, close₂⟩
  let l₁ := mkCalleeEnv e₁ a.preset base s₁
  let l₂ := mkCalleeEnv e₂ a.preset base s₂
  rw [← outerSp] at ent₂ adm₂ words₂
  have index : builderIndexVal m₁ a = builderIndexVal m₂ a := (inputs.leaf 0).index
  have leafSame : SamePublic l₁ l₂ := by
    refine ⟨rfl, rfl, rfl, rfl, pc₁.trans pc₂.symm, by change s₁.regs.get .rsp = s₂.regs.get .rsp; rw [sp₁, sp₂, outerSp],
      df₁.trans df₂.symm, ?_⟩
    intro g hg
    change s₁.regs.get g = s₂.regs.get g
    simp only [sysvArgRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (adm₁.1.2.1.argValues 0 (by change 0 < 3; decide)).trans (adm₂.1.2.1.argValues 0 (by change 0 < 3; decide)).symm
    · exact (adm₁.1.2.1.argValues 1 (by change 1 < 3; decide)).trans (adm₂.1.2.1.argValues 1 (by change 1 < 3; decide)).symm
    · exact (adm₁.1.2.1.argValues 2 (by change 2 < 3; decide)).trans (adm₂.1.2.1.argValues 2 (by change 2 < 3; decide)).symm
    · rw [extra₁ _ (Or.inl rfl), extra₂ _ (Or.inl rfl), outerRegs _ (by simp [sysvArgRegs])]
    · rw [extra₁ _ (Or.inr rfl), extra₂ _ (Or.inr rfl), outerRegs _ (by simp [sysvArgRegs])]
    · rw [calc₁, calc₂, index, inputs.offset]
  exact Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.pcTrace_eq
    l₁ l₂ s₁.mem.read s₂.mem.read _ ent₁ ent₂ adm₁ adm₂ leafSame
    (leafPublicAcross words₁ words₂ (inputs.leaf _)) run₁ run₂ close₁ close₂

/-- Equal public inputs yield equal retired PCs in the two real, linked executions. -/
theorem pcTrace_eq (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (same : SamePublic e₁ e₂) (sameCall : linkedCallInstruction e₁ = linkedCallInstruction e₂)
    (inputs : PublicInputsAgree m₁ m₂ a)
    {f₁ f₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)}
    (run₁ : Run e₁.fetch e₁.cpu tr₁ f₁) (run₂ : Run e₂.fetch e₂.cpu tr₂ f₂)
    (close₁ : closes 0 tr₁ = true) (close₂ : closes 0 tr₂ = true) :
    tr₁.map Prod.fst = tr₂.map Prod.fst := by
  obtain ⟨⟨_, core₁, bound₁⟩, variant₁⟩ := adm₁
  obtain ⟨⟨_, core₂, bound₂⟩, variant₂⟩ := adm₂
  obtain ⟨_, _, w₁, ret₁, _, _, _, _, _, _, _, _, c₁, leaf₁, call₁, ctrl₁, pcs₁⟩ :=
    eval_fn e₁ m₁ a entry₁ core₁ bound₁ variant₁
  obtain ⟨_, _, w₂, ret₂, _, _, _, _, _, _, _, _, c₂, leaf₂, call₂, ctrl₂, pcs₂⟩ :=
    eval_fn e₂ m₂ a entry₂ core₂ bound₂ variant₂
  obtain ⟨rfl, _⟩ := closes_unique run₁ close₁ w₁ ret₁
  obtain ⟨rfl, _⟩ := closes_unique run₂ close₂ w₂ ret₂
  rw [call₁, call₂] at sameCall
  have displacement : c₁ - (e₁.base + 0x51#64) = c₂ - (e₂.base + 0x51#64) := by
    simpa only [iCall, Instr.mk.injEq, Op.call.injEq, JmpTarget.rel.injEq, and_true] using Option.some.inj sameCall
  rw [same.1] at displacement
  have place : c₁ = c₂ := by bv_omega
  have index : builderIndexVal m₁ a = builderIndexVal m₂ a := (inputs.leaf 0).index
  have count := inputs.count
  rw [pcs₁, pcs₂, same.1]
  unfold expectedPCs
  by_cases invalid : buildersCount m₁ a ≤ builderIndexVal m₁ a
  · have invalid₂ : buildersCount m₂ a ≤ builderIndexVal m₂ a := by rwa [← index, ← count]
    rw [ite_eq_left invalid, ite_eq_left invalid₂]
  · have invalid₂ : ¬(buildersCount m₂ a ≤ builderIndexVal m₂ a) := by rwa [← index, ← count]
    have valid := Nat.lt_of_not_ge invalid
    have valid₂ := Nat.lt_of_not_ge invalid₂
    have right := ctrl₂ valid₂
    rw [← place] at right
    rw [ite_eq_right invalid, ite_eq_right invalid₂, LeafControl.public same inputs (ctrl₁ valid) right]
    have post : postPCs e₂.base m₁ a = postPCs e₂.base m₂ a := by
      unfold postPCs
      rw [pendingOutcome_public (inputs.leaf 0)]
      cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₂ (toCalleeArgs a 0) with
      | none => rfl
      | some pending =>
        simp only [nonOverflowPCs, ← index, inputs.balance valid]
    rw [post]

/-! ### Modeled noninteger state preservation -/

abbrev nonintegerState :=
  Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.nonintegerState

private theorem nonintegerState_halt (s : Cpu) (err : MsErr) :
    nonintegerState (s.halt err) = nonintegerState s := by
  unfold Cpu.halt
  split <;> rfl

private theorem nonintegerState_setRipChecked (s : Cpu) (target : Val) :
    nonintegerState (s.setRipChecked target) = nonintegerState s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · exact nonintegerState_halt _ _

set_option maxHeartbeats 4000000 in
private theorem callerInstruction_preserves_nonintegerState (p : Preset) (disp : Val) (s : Cpu)
    {offset : Nat} {instruction : Instr} (decoded : instrAt p disp offset = some instruction)
    (live : Live s) : nonintegerState (X86.step instruction s) = nonintegerState s := by
  unfold instrAt at decoded
  split at decoded <;> cases decoded
  all_goals simp only [iPushRbx, iPushRbp, iPushR12, iPushR13, iPushR14, iPushR15, iSubRsp,
    iMovRbxRdi, iMovRbpRsi, iMovR12Rdx, iMovR13Rcx, iZeroOut, iLdIdx, iCmpCnt, iJae1,
    iImul, iAddOff, iAddRdiR9, iMovRdiRbx, iMovRsiRbp, iLeaRdx, iCall, iTestRax,
    iJneErr, iJae2, iLdBal, iMovMin, iAddPend, iJbOv, iCmpBalMin, iJbFalse, iSubBalMin,
    iXorEax, iCmpBid, iSetae, iStoreOut, iMovOv, iMovInv, iAddRsp,
    iPopR15, iPopR14, iPopR13, iPopR12, iPopRbp, iPopRbx, iRet]
  all_goals
    first
    | (rw [step_push_reg .q _ live] <;> rfl)
    | (rw [step_pop_reg .q _ live (by decide)] <;> rfl)
    | (rw [step_sub_reg_imm .q _ _ live] <;> rfl)
    | (rw [step_add_reg_op .q _ false _ live rfl] <;> rfl)
    | (rw [step_add_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_sub_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_mov_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_mov_reg_mem .q _ _ live rfl] <;> rfl)
    | (rw [step_mov_mem_reg .q _ _ live rfl] <;> rfl)
    | (rw [step_mov_reg_imm .q _ _ live] <;> rfl)
    | (rw [step_mov_reg_imm .d _ _ live] <;> rfl)
    | (rw [step_cmp_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_test_reg_reg .q _ _ live] <;> rfl)
    | (rw [step_xor_reg_reg .d _ _ live] <;> rfl)
    | (rw [step_imulr .q _ _ _ live rfl] <;> rfl)
    | (rw [step_lea .q _ _ live rfl] <;> rfl)
    | (rw [step_setcc_reg .ae .rax live] <;> rfl)
    | simp only [X86.step, stopped_of_live live, Op.lockIllegal, Op.anyLocked,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      first
      | rfl
      | apply nonintegerState_setRipChecked
      | (split <;> first | rfl | apply nonintegerState_setRipChecked | apply nonintegerState_halt)

private abbrev pendingI0 : Instr := ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
private abbrev pendingI1 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset p) }), 7⟩
private abbrev pendingI2 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8)
    (.mem { base := some .rdi, disp := BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset p) }), 7⟩
private abbrev pendingI3 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private abbrev pendingI4 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev pendingI5 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private abbrev pendingI6 : Instr := ⟨.jcc .e 0x15#64, 2⟩
private abbrev pendingI7 : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x20#64 }), 4⟩
private abbrev pendingI8 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private abbrev pendingI9 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 0x18#64 }), 4⟩
private abbrev pendingI10 : Instr := ⟨.jcc .b 0x30#64, 2⟩
private abbrev pendingI11 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 withdrawalMemBytes)), 4⟩
private abbrev pendingI12 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private abbrev pendingI13 : Instr := ⟨.jmp (.rel 0xffffffffffffffe6#64), 2⟩
private abbrev pendingI14 (p : Preset) : Instr :=
  ⟨.lea .q .r8 { base := some .rdi, disp := BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.builderPendingPaymentsOffset p) }, 7⟩
private abbrev pendingI15 (p : Preset) : Instr :=
  ⟨.mov .d (.reg .rcx) (.imm (BitVec.ofNat 64 (GetPendingBalanceToWithdrawForBuilder.paymentsCount p))), 5⟩
private abbrev pendingI16 : Instr :=
  ⟨.bin .cmp .q (.reg .rsi) (.mem { base := some .r8, disp := 0x28#64 }), 4⟩
private abbrev pendingI17 : Instr := ⟨.jcc .ne 0x06#64, 2⟩
private abbrev pendingI18 : Instr :=
  ⟨.bin .add .q (.reg .rax) (.mem { base := some .r8, disp := 0x20#64 }), 4⟩
private abbrev pendingI19 : Instr := ⟨.jcc .b 0x0f#64, 2⟩
private abbrev pendingI20 : Instr :=
  ⟨.bin .add .q (.reg .r8) (.imm (BitVec.ofNat 64 GetPendingBalanceToWithdrawForBuilder.paymentMemBytes)), 4⟩
private abbrev pendingI21 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private abbrev pendingI22 : Instr := ⟨.jcc .ne 0xffffffffffffffeb#64, 2⟩
private abbrev pendingI23 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private abbrev pendingI24 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev pendingIRet : Instr := ⟨.ret, 1⟩
private abbrev pendingI26 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩

local macro "solve_pending_scalar " live:ident : tactic =>
  `(tactic| first
    | (rw [step_mov_reg_mem .q _ _ $live rfl] <;> rfl)
    | (rw [step_mov_mem_reg .q _ _ $live rfl] <;> rfl)
    | (rw [step_mov_reg_imm .d _ _ $live] <;> rfl)
    | (rw [step_lea .q _ _ $live rfl] <;> rfl)
    | (rw [step_add_reg_op .q _ false _ $live rfl] <;> rfl)
    | (rw [step_add_reg_reg .q _ _ $live] <;> rfl)
    | (rw [step_xor_reg_reg .d _ _ $live] <;> rfl)
    | (rw [step_test_reg_reg .q _ _ $live] <;> rfl)
    | (rw [step_dec_reg .q _ $live] <;> rfl)
    | simp only [X86.step, stopped_of_live $live, Op.lockIllegal, Op.anyLocked,
        Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      first
      | rfl
      | apply nonintegerState_setRipChecked
      | (split <;> first | rfl | apply nonintegerState_setRipChecked | apply nonintegerState_halt)
      | simp [Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setFlags, wellFormed2, Operand.isMem])

set_option maxHeartbeats 4000000 in
private theorem calleeInstruction_preserves_nonintegerState (p : Preset) (s : Cpu)
    {offset : Nat} {instruction : Instr} (decoded : cInstrAt p offset = some instruction)
    (live : Live s) : nonintegerState (X86.step instruction s) = nonintegerState s := by
  unfold cInstrAt Lantern.Proofs.X86_64.lantern_get_pending_balance_to_withdraw_for_builder.instrAt at decoded
  split at decoded <;> cases decoded
  · change nonintegerState (X86.step (pendingI0) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI1 p) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI2 p) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI3) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI4) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI5) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI6) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI7) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI8) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI9) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI10) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI11) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI12) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI13) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI14 p) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI15 p) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI16) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI17) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI18) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI19) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI20) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI21) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI22) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI23) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI24) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingIRet) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingI26) s) = nonintegerState s
    solve_pending_scalar live
  · change nonintegerState (X86.step (pendingIRet) s) = nonintegerState s
    solve_pending_scalar live

private theorem fetchedInstruction_preserves_nonintegerState {p : Preset}
    {disp caller callee : Val} {s : Cpu} {instruction : Instr}
    (hit : combinedFetch p disp caller callee s = some instruction) (live : Live s) :
    nonintegerState (X86.step instruction s) = nonintegerState s := by
  unfold combinedFetch at hit
  split at hit
  · rename_i fetched hf
    cases hit
    unfold fetchAt at hf
    dsimp only at hf
    split at hf
    · rename_i offset decoded
      split at hf
      · cases hf
        exact callerInstruction_preserves_nonintegerState p disp s decoded live
      · contradiction
    · contradiction
  · unfold fetchAt at hit
    dsimp only at hit
    split at hit
    · rename_i offset decoded
      split at hit
      · cases hit
        exact calleeInstruction_preserves_nonintegerState p s decoded live
      · contradiction
    · contradiction

private theorem walk_preserves_nonintegerState {p : Preset} {disp caller callee : Val}
    {s f : Cpu} {trace : List (Val × Instr)}
    (execution : Run (combinedFetch p disp caller callee) s trace f) :
    nonintegerState f = nonintegerState s := by
  induction execution with
  | nil _ => rfl
  | step live hit _ ih =>
    exact ih.trans (fetchedInstruction_preserves_nonintegerState hit live)

/-- The real caller and pending-balance instruction stream preserves modeled noninteger state. -/
theorem exec_preserves_nonintegerState (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (admitted : machine.admissible e m a) {f : Cpu} {run : Lantern.Contract.Run}
    (execution : machine.exec e f run) : nonintegerState f = nonintegerState e.cpu := by
  obtain ⟨_, _, _, callee, _, _, _, _, _, _, fetch, _⟩ := admitted.2
  obtain ⟨_, walked, _, _⟩ := execution
  rw [fetch] at walked
  exact walk_preserves_nonintegerState walked

/-! ### PublicTrace & NonVacuity -/

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨_hfix1, hadm1, hb1⟩, hhas1⟩ ⟨⟨_hfix2, hadm2, hb2⟩, hhas2⟩ hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  obtain ⟨f1', tr1', hrun1', hcl1', _, _, hrds1, hwrs1, hcls1, heff1, hstp1, _, _⟩ :=
    eval_fn e₁ m₁ a hent1 hadm1 hb1 hhas1
  obtain ⟨f2', tr2', hrun2', hcl2', _, _, hrds2, hwrs2, hcls2, heff2, hstp2, _, _⟩ :=
    eval_fn e₂ m₂ a hent2 hadm2 hb2 hhas2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hr₂ hc₂
  have inputs := publicInputsAgree hent1 (fun p hp => hnonsec p hp.inFootprint (fun h => h hp))
  have hbi : builderIndexVal m₁ a = builderIndexVal m₂ a := (inputs.leaf 0).index
  have hbo := inputs.offset
  have hbc := inputs.count
  have hbal := inputs.balance
  have htwo := pendingOutcome_public (inputs.leaf 0)
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hst : stack e₁ p ↔ stack e₂ p := by simp only [stack, stackLow, hpub.2.2, hb2]
    have hcd : code e₁ p ↔ code e₂ p := by simp only [code, hpub.1, hpub.2.1]
    simp [hst, hcd]
  rw [hproj₁, hproj₂, hrds1, hrds2, hwrs1, hwrs2, hcls1, hcls2, heff1, heff2, hstp1, hstp2]
  by_cases hge : buildersCount m₁ a ≤ builderIndexVal m₁ a
  · have hge2 : buildersCount m₂ a ≤ builderIndexVal m₂ a := by rw [← hbc, ← hbi]; exact hge
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [fullReads, fullWrites, fullCalls, fullSteps, hge, hge2, ↓reduceIte, hfilt]
  · have hlt : builderIndexVal m₁ a < buildersCount m₁ a := Nat.lt_of_not_le hge
    have hge2 : ¬(buildersCount m₂ a ≤ builderIndexVal m₂ a) := by rw [← hbc, ← hbi]; exact hge
    have leafWords := inputs.leaf (e₁.cpu.regs.get .rsp - 72#64).toNat
    obtain ⟨_, hfa⟩ := CalleeTrace.full_publicInputs_eq leafWords (e₁.cpu.regs.get .rsp - 112#64)
    have hfi0 : CalleeTrace.fullInstrs m₁ (toCalleeArgs a 0) =
        CalleeTrace.fullInstrs m₂ (toCalleeArgs a 0) := by
      rw [← fullInstrs_out_irrel m₁ a (e₁.cpu.regs.get .rsp - 72#64).toNat 0,
          ← fullInstrs_out_irrel m₂ a (e₁.cpu.regs.get .rsp - 72#64).toNat 0]
      exact (CalleeTrace.full_publicInputs_eq leafWords (e₁.cpu.regs.get .rsp - 112#64)).1
    have hba : builderAddr m₁ a (builderIndexVal m₁ a) = builderAddr m₂ a (builderIndexVal m₂ a) := by
      simp only [builderAddr, hbo, hbi]
    have hbal' := hbal hlt
    have hpr : postReads m₁ a = postReads m₂ a := by
      unfold postReads
      rw [htwo]
      cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₂ (toCalleeArgs a 0) with
      | none => rfl
      | some pending => dsimp only; rw [hba, hbal']
    have hpw : postWrites m₁ a = postWrites m₂ a := by
      unfold postWrites
      rw [htwo]
      cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₂ (toCalleeArgs a 0) with
      | none => rfl
      | some pending => dsimp only; rw [hbal']
    have hps : postSteps m₁ a = postSteps m₂ a := by
      unfold postSteps
      rw [htwo]
      cases GetPendingBalanceToWithdrawForBuilder.twoPhaseOutcome m₂ (toCalleeArgs a 0) with
      | none => rfl
      | some pending => dsimp only; rw [hbal']
    have hfr_eq : fullReads m₁ a (e₁.cpu.regs.get .rsp) = fullReads m₂ a (e₂.cpu.regs.get .rsp) := by
      unfold fullReads
      simp only [hge, hge2, ↓reduceIte]
      rw [hfa, hrsp_eq, hpr]
    have hfw_eq : fullWrites m₁ a = fullWrites m₂ a := by
      unfold fullWrites
      simp only [hge, hge2, ↓reduceIte]
      rw [hpw]
    have hfc_eq : fullCalls m₁ a = fullCalls m₂ a := by
      unfold fullCalls
      simp only [hge, hge2, ↓reduceIte]
    have hfs_eq : fullSteps m₁ a = fullSteps m₂ a := by
      unfold fullSteps
      simp only [hge, hge2, ↓reduceIte]
      rw [hfi0, hps]
    rw [hfr_eq, hfw_eq, hfc_eq, hfs_eq, hfilt]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem find?_append_left_some {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α) (x : α), l1.find? p = some x → (l1 ++ l2).find? p = some x
  | [], _, _, h => by simp at h
  | a :: as, l2, x, h => by
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpa : p a with
    | true => simp only [hpa] at h ⊢; exact h
    | false => simp only [hpa] at h ⊢; exact find?_append_left_some p as l2 x h

private theorem find?_append_right_of_none {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), l1.find? p = none → (l1 ++ l2).find? p = l2.find? p
  | [], _, _ => rfl
  | a :: as, l2, h => by
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hpa : p a with
    | true => simp [hpa] at h
    | false => simp only [hpa] at h ⊢; exact find?_append_right_of_none p as l2 h

theorem fullWitness : ∃ (e : Env) (m : Lantern.Reference.Memory) (a : AbiArgs), abiEntry m a ∧ machine.admissible e m a.toArgs ∧
    (∀ p, Within a.state a.stateBytes p → e.authority.readable p ∧ ¬stack e p) := by
  let a : Args := ⟨.minimal, 0x100000, 0x200000, 0x200100, 0x300000⟩
  let base : Val := 0x10000#64
  let calleeBase : Val := 0x11000#64
  let disp : Val := calleeBase - (base + 0x51#64)
  let rsp : Val := 0x20008#64
  let b1 := linkedBytes .minimal disp
  let b2 := cBytes .minimal
  let m1 : Mem := mkCodeMem base b1
  let m2 : Mem := mkCodeMem calleeBase b2
  let mem0 : Mem := { bytes := m1.bytes ++ m2.bytes }
  let memSize : Mem := mem0.writeSize .q (addr a.state) 0x4100#64
  let memBid : Mem := memSize.writeSize .q (addr (a.state + beaconStateMinBytes .minimal)) 0x4000#64
  let mem1 : Mem := memBid.writeSize .q (addr (a.state + buildersOffset .minimal)) 0x4000#64
  let mem : Mem := mem1.writeSize .q
    (addr (a.state + GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset .minimal))
    0x4000#64
  let regs : Regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set
    .rsi (addr a.builderIndex)).set .rdx (addr a.bidAmount) |>.set .rcx (addr a.out)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120
      executable := fun p => (p - base).toNat < b1.size ∨ (p - calleeBase).toNat < b2.size }
  let e : Env :=
    { base := base
      textSize := (presetBytes .minimal).size
      fetch := combinedFetch .minimal disp base calleeBase
      loaded := fun m => bytesLoaded b1 base m ∧ bytesLoaded b2 calleeBase m
      valid := True
      calleeName := fun q => if q == calleeBase then "lantern_get_pending_balance_to_withdraw_for_builder" else ""
      cpu := cpu
      authority := auth
      bound := 120
      entryOffset := 0 }
  have hb1_sz : b1.size = 212 := linkedBytes_size .minimal disp
  have hb2_sz : b2.size = 93 := cBytes_size .minimal
  have hl1 : bytesLoaded b1 base m1 :=
    mkCodeMem_bytesLoaded base b1 (by simp [base, hb1_sz]) (by simp [base, hb1_sz])
  have hl2 : bytesLoaded b2 calleeBase m2 :=
    mkCodeMem_bytesLoaded calleeBase b2 (by simp [calleeBase, hb2_sz]) (by simp [calleeBase, hb2_sz])
  have hm1_disj : ∀ k : Fin b2.size,
      m1.bytes.find? (fun q => q.1 == calleeBase + BitVec.ofNat 64 k.val) = none := by
    intro k
    rw [List.find?_eq_none]; intro q hq
    simp only [m1, mkCodeMem, List.mem_map] at hq
    rcases hq with ⟨j, _, rfl⟩
    simp only [beq_iff_eq]; intro h
    have h1 := congrArg BitVec.toNat h
    have hj : j.val < 212 := by simpa [hb1_sz] using j.isLt
    have hk : k.val < 93 := by simpa [hb2_sz] using k.isLt
    dsimp only [base, calleeBase] at h1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  have hm2_disj : ∀ k : Fin b1.size,
      m2.bytes.find? (fun q => q.1 == base + BitVec.ofNat 64 k.val) = none := by
    intro k
    rw [List.find?_eq_none]; intro q hq
    simp only [m2, mkCodeMem, List.mem_map] at hq
    rcases hq with ⟨j, _, rfl⟩
    simp only [beq_iff_eq]; intro h
    have h1 := congrArg BitVec.toNat h
    have hj : j.val < 93 := by simpa [hb2_sz] using j.isLt
    have hk : k.val < 212 := by simpa [hb1_sz] using k.isLt
    dsimp only [base, calleeBase] at h1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  have hload0 : bytesLoaded b1 base mem0 ∧ bytesLoaded b2 calleeBase mem0 := by
    refine ⟨⟨hl1.1, fun k => ⟨(hl1.2 k).1, ?_⟩⟩, ⟨hl2.1, fun k => ⟨(hl2.2 k).1, ?_⟩⟩⟩
    · simp only [mem0, Mem.read]
      have hf := (hl1.2 k).2; simp only [m1, Mem.read] at hf
      cases h : m1.bytes.find? (fun p => p.1 == base + BitVec.ofNat 64 k.val) with
      | none =>
        rw [h] at hf
        rw [find?_append_right_of_none _ _ _ h, hm2_disj k]
        exact hf
      | some v => rw [find?_append_left_some _ _ _ _ h]; rw [h] at hf; exact hf
    · simp only [mem0, Mem.read]
      rw [find?_append_right_of_none _ _ _ (hm1_disj k)]
      exact (hl2.2 k).2
  have hcode_ne : ∀ q : Val, (q - base).toNat < b1.size ∨ (q - calleeBase).toNat < b2.size →
      (∀ off ∈ ([0, 0x2d28, 0x2978, 0x2d18] : List Nat), ¬Within (a.state + off) 8 q) := by
    intro q hq off hoff hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rw [hb1_sz] at hq; rw [hb2_sz] at hq
    rcases hoff with rfl | rfl | rfl | rfl <;>
      rcases hq with hq | hq <;>
      (dsimp only [a, rsp, base, calleeBase] at *; unfold Within at hw; bv_omega)
  have hmem_code : ∀ q : Val, (q - base).toNat < b1.size ∨ (q - calleeBase).toNat < b2.size →
      mem.read q = mem0.read q := by
    intro q hq
    have hf : ∀ off ∈ ([0, 0x2d28, 0x2978, 0x2d18] : List Nat), Fits (a.state + off) 8 := by
      intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl <;> unfold Fits <;> decide
    have h1 := writeSize_q_unchanged mem1 _ 0x4000#64 (hf 0x2d18 (by decide)) q
      (hcode_ne q hq 0x2d18 (by decide))
    have h2 := writeSize_q_unchanged memBid _ 0x4000#64 (hf 0x2978 (by decide)) q
      (hcode_ne q hq 0x2978 (by decide))
    have h3 := writeSize_q_unchanged memSize _ 0x4000#64 (hf 0x2d28 (by decide)) q
      (hcode_ne q hq 0x2d28 (by decide))
    have h4 := writeSize_q_unchanged mem0 _ 0x4100#64 (hf 0 (by decide)) q
      (hcode_ne q hq 0 (by decide))
    exact h1.trans (h2.trans (h3.trans h4))
  have hload : bytesLoaded b1 base mem ∧ bytesLoaded b2 calleeBase mem := by
    refine ⟨⟨hload0.1.1, fun k => ⟨(hload0.1.2 k).1, ?_⟩⟩, ⟨hload0.2.1, fun k => ⟨(hload0.2.2 k).1, ?_⟩⟩⟩
    · have hk : (base + BitVec.ofNat 64 k.val - base).toNat < b1.size := by
        rw [bv_add_sub_left_lt base k.val (by omega)]; exact k.isLt
      exact (hmem_code _ (Or.inl hk)).trans (hload0.1.2 k).2
    · have hk : (calleeBase + BitVec.ofNat 64 k.val - calleeBase).toNat < b2.size := by
        rw [bv_add_sub_left_lt calleeBase k.val (by omega)]; exact k.isLt
      exact (hmem_code _ (Or.inr hk)).trans (hload0.2.2 k).2
  have hboff : buildersPartOffset mem.read a = 0x4000 := by decide +kernel
  have hwoff : withdrawalsPartOffset mem.read a = 0x4000 := by decide +kernel
  have hbcnt : buildersCount mem.read a = 0 := by decide +kernel
  have hwcnt : withdrawalsPartCount mem.read a = 0 := by decide +kernel
  let abiArgs : AbiArgs := ⟨a, 0x4100⟩
  have hEntry : abiEntry mem.read abiArgs := by
    unfold abiEntry StateLayout Fits Apart
    decide +kernel
  have hhas : HasCalleePreset e .minimal := by
    refine ⟨rfl, rfl, rfl, calleeBase, by decide, by decide, by rw [hb2_sz]; decide,
      by simp [e], ?_, ?_, rfl, rfl⟩
    · intro q hq
      have hcb : (q - calleeBase).toNat < 93 := by rwa [hb2_sz] at hq
      refine ⟨trivial, Or.inr hq, ?_⟩
      change ¬(Within a.out 8 q ∨ (q - (rsp + 8 - BitVec.ofNat 64 120)).toNat < 120)
      dsimp only [a, rsp, calleeBase] at *; unfold Within; bv_omega
    · intro q hqc hcb
      unfold code at hqc; dsimp only [e] at hqc; rw [presetBytes_size] at hqc
      rw [hb2_sz] at hcb
      dsimp only [base, calleeBase] at hqc hcb
      bv_omega
  refine ⟨e, mem.read, abiArgs, hEntry, ⟨⟨⟨.minimal, hhas⟩, ?_, rfl⟩, hhas⟩, ?_⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp [argsList, CanBuilderCoverBid.argsList, a] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi4 : i < 4 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, CanBuilderCoverBid.argsList, abiArgs, a, addr,
              sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          change canonical (mem.readSize .q rsp) = true
          decide +kernel
        stackApart := fun p hp => by
          have hp' : (p - 0x1ff98#64).toNat < 120 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - base).toNat < (presetBytes .minimal).size
            rw [presetBytes_size]; dsimp only [base]; bv_omega
          · change ¬readable mem.read a p
            unfold readable
            rw [hboff, hbcnt, hwoff, hwcnt]
            dsimp only [a]
            unfold Within beaconStateMinBytes GetPendingBalanceToWithdrawForBuilder.beaconStateMinBytes
              GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsCountOffset
              GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset
            bv_omega
          · change ¬Within a.out 8 p
            dsimp only [a]; unfold Within; bv_omega
        dataApart := fun p hp => by
          change Within a.out 8 p at hp
          change ¬(p - base).toNat < (presetBytes .minimal).size
          rw [presetBytes_size]; dsimp only [a] at hp; dsimp only [base]; unfold Within at hp; bv_omega
        codePerm := fun _ hc => ⟨trivial, by
          unfold code at hc; dsimp only [e] at hc; rw [presetBytes_size, ← hb1_sz] at hc; exact Or.inl hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr (by
          simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow, e, cpu, regs] using hs)⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

  · intro p hp
    refine ⟨trivial, fun hs => ?_⟩
    have hs' : (p - 0x1ff98#64).toNat < 120 := by
      simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
        e, cpu, regs, rsp] using hs
    unfold Within at hp
    dsimp only [abiArgs, a] at hp
    bv_omega

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, _⟩ := fullWitness
  exact ⟨e, m, a.toArgs, abiEntry_footprint h, ha⟩

end Lantern.Proofs.X86_64.lantern_can_builder_cover_bid
