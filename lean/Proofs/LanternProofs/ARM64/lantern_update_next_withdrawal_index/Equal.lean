import LanternReference.UpdateNextWithdrawalIndex
import LanternModels.ARM64.lantern_update_next_withdrawal_indexImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_next_withdrawal_index` (`fork` object, 12/10 words, presets `mainnet` and
`minimal`, forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_update_next_withdrawal_index

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_update_next_withdrawal_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalIndex
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalIndex.spec
abbrev argsList := Lantern.Reference.UpdateNextWithdrawalIndex.argsList

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def cbzOffset : Preset → BitVec 64
  | .mainnet => 0x24#64
  | .minimal => 0x1c#64

def retIdx : Preset → Nat
  | .mainnet => 10
  | .minimal => 8

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 1#5) 0x10#64)
private def i1 (p : Preset) : Arm64.Instr := .cbz .W64 false (.gpr 2#5) (cbzOffset p)
private def i2 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x1#12 false
private def i3 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 3#5) 0x30#16 0
private def i4 : Arm64.Instr := .dataProc3 .W64 .MADD (.gpr 3#5) (.gpr 2#5) (.gpr 3#5) (.gpr 1#5)
private def i5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 3#5) 0x18#64)
private def i6 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x1#12 false

private def im7 (fk : Fork) : Arm64.Instr :=
  .moveWide .W64 .MOVZ (.gpr 16#5) (match fk with | .gloas => 0xc278#16 | _ => 0xc268#16) 0
private def im8 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16
private def im9 : Arm64.Instr :=
  .str .X64 (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

private def minSlotOff : Fork → BitVec 64
  | .gloas => 0x2878#64
  | _ => 0x2868#64

private def in7 (fk : Fork) : Arm64.Instr :=
  .str .X64 (.gpr 3#5) (.Offset (.gpr 0#5) (minSlotOff fk))

private def iRet0 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def iRet1 : Arm64.Instr := .ret (.gpr 30#5)

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .capella, _⟩ => words0
  | ⟨none, .mainnet, some .deneb, _⟩ => words0
  | ⟨none, .mainnet, some .electra, _⟩ => words0
  | ⟨none, .mainnet, some .fulu, _⟩ => words0
  | ⟨none, .mainnet, some .gloas, _⟩ => words1
  | ⟨none, .minimal, some .capella, _⟩ => words2
  | ⟨none, .minimal, some .deneb, _⟩ => words2
  | ⟨none, .minimal, some .electra, _⟩ => words2
  | ⟨none, .minimal, some .fulu, _⟩ => words2
  | ⟨none, .minimal, some .gloas, _⟩ => words3
  | _ => words0

def forkPresetWords : Preset → Fork → Array (BitVec 32)
  | .mainnet, .gloas => words1
  | .mainnet, _ => words0
  | .minimal, .gloas => words3
  | .minimal, _ => words2

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 4 * (variantWords v).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 12

private theorem variantWords_eq_forkPreset {v : Variant} (hv : v ∈ variants)
    {p : Preset} {fk : Fork} (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantWords v = forkPresetWords p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hp <;> cases hfk <;> rfl

private theorem forkPresetWords_size (p : Preset) (fk : Fork) :
    (forkPresetWords p fk).size = retIdx p + 2 := by
  cases p <;> cases fk <;> decide

private theorem dec_word0 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[0]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some i0 := by
  cases p <;> cases fk <;> decide

private theorem dec_word1 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[1]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some (i1 p) := by
  cases p <;> cases fk <;> decide

private theorem dec_word2 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[2]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some i2 := by
  cases p <;> cases fk <;> decide

private theorem dec_word3 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[3]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some i3 := by
  cases p <;> cases fk <;> decide

private theorem dec_word4 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[4]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some i4 := by
  cases p <;> cases fk <;> decide

private theorem dec_word5 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[5]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some i5 := by
  cases p <;> cases fk <;> decide

private theorem dec_word6 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[6]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some i6 := by
  cases p <;> cases fk <;> decide

private theorem dec_m7 (fk : Fork) :
    Arm64.decode ((forkPresetWords .mainnet fk)[7]'(by rw [forkPresetWords_size]; decide)) = some (im7 fk) := by
  cases fk <;> decide

private theorem dec_m8 (fk : Fork) :
    Arm64.decode ((forkPresetWords .mainnet fk)[8]'(by rw [forkPresetWords_size]; decide)) = some im8 := by
  cases fk <;> decide

private theorem dec_m9 (fk : Fork) :
    Arm64.decode ((forkPresetWords .mainnet fk)[9]'(by rw [forkPresetWords_size]; decide)) = some im9 := by
  cases fk <;> decide

private theorem dec_n7 (fk : Fork) :
    Arm64.decode ((forkPresetWords .minimal fk)[7]'(by rw [forkPresetWords_size]; decide)) = some (in7 fk) := by
  cases fk <;> decide

private theorem dec_ret0 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[retIdx p]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some iRet0 := by
  cases p <;> cases fk <;> decide

private theorem dec_ret1 (p : Preset) (fk : Fork) :
    Arm64.decode ((forkPresetWords p fk)[retIdx p + 1]'(by rw [forkPresetWords_size]; unfold retIdx; cases p <;> decide)) = some iRet1 := by
  cases p <;> cases fk <;> decide

private theorem offset_fits (p : Preset) (fk : Fork) :
    nextWithdrawalIndexOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  unfold beaconStateMinBytes; omega

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m a)]

private theorem u64At_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat)
    (h : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    u64At m1 a = u64At m2 a := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m1 (addr (a + off + j)) = m2 (addr (a + off + j))) →
      readLE m1 (a + off) n = readLE m2 (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        rwa [show a + (off + 1) + j = a + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show a + off + 1 = a + (off + 1) from by omega, hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem addWithCarry64_sub_one (x : BitVec 64) (hx : 0 < x.toNat) :
    (AddWithCarry64 x (~~~1#64) true).1 = BitVec.ofNat 64 (x.toNat - 1) := by
  unfold AddWithCarry64
  dsimp only
  apply BitVec.eq_of_toNat_eq
  change (1#65 + ((~~~1#64).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 = (BitVec.ofNat 64 (x.toNat - 1)).toNat
  have hxLt := x.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hc65 : ((~~~1#64).setWidth 65).toNat = 2 ^ 64 - 2 := by decide
  have h1_65 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hsum1 : ((~~~1#64).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 2 + x.toNat := by
    rw [BitVec.toNat_add, hc65, hx65, Nat.mod_eq_of_lt (by omega)]
  have hsum2 : (1#65 + ((~~~1#64).setWidth 65 + x.setWidth 65)).toNat = 1 + (2 ^ 64 - 2 + x.toNat) := by
    rw [BitVec.toNat_add, h1_65, hsum1, Nat.mod_eq_of_lt (by omega)]
  rw [hsum2]
  have hmod : (1 + (2 ^ 64 - 2 + x.toNat)) % 2 ^ 64 = x.toNat - 1 := by omega
  rw [hmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x.toNat - 1 < 2 ^ 64)]

private theorem evalAddSub_W64_SUB (x y : BitVec 64) :
    evalAddSub .W64 .SUB x y none = ((AddWithCarry64 x (~~~y) true).1, none) := rfl

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y none = ((AddWithCarry64 x y false).1, none) := rfl

private theorem fits_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem fits_last_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) :
    Fits (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) 8 := by
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem fits_state_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢
  have := offset_fits a.preset a.fork
  omega

private theorem within_state_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) := by
  have hfit' := fits_state_slot a hfit
  have hadd : addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j =
      addr (a.state + nextWithdrawalIndexOffset a.preset a.fork + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalIndexOffset a.preset a.fork + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := offset_fits a.preset a.fork
  omega

private theorem within_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  have hfit' := fits_count a m hfit
  have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 16 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalsBytes; omega

private theorem within_last_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
        BitVec.ofNat 64 j) := by
  have hfit' := fits_last_index a m hfit hpos
  have hadd : addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
      BitVec.ofNat 64 j =
      addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit hfit' ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

private theorem dwalk_last_eq (prog : Arm64.Program)
    (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (hrun : s.status = .Running)
    (hfetch : prog.fetchMem s.mem s.pc = some i)
    (hret : isReturn i = true)
    (halive : (prog.evalInst i s).status = .Running)
    (hs' : s' = prog.evalInst i s) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'
  exact DWalk.last hrun hfetch hret halive

private theorem codeLoaded_after_write64 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hProg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hText : e.textBytes = 4 * (forkPresetWords a.preset a.fork).size)
    (hLoaded : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded e.state.mem)
    (hApart : ∀ p, spec.writable m a p → ¬image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (val : BitVec 64) :
    (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded
      (e.state.mem.write64 (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) val) := by
  unfold Arm64.Program.CodeLoaded at hLoaded ⊢
  obtain ⟨hal, hfit, hcells⟩ := hLoaded
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have hFitSlot := fits_state_slot a hSFit
  have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8
      ((Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).base + BitVec.ofNat 64 i) := by
    intro hw
    have hSlotW : spec.writable m a
        ((Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).base + BitVec.ofNat 64 i) := by
      show Within a.state (beaconStateMinBytes a.preset a.fork) _
      unfold Within at hw ⊢
      have := offset_fits a.preset a.fork
      omega
    apply hApart _ hSlotW
    change Within e.base.toNat e.textBytes _
    have hlen : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).code.length =
        4 * (forkPresetWords a.preset a.fork).size := by
      rw [ofWords_code_length, Array.length_toList]
    have hb : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).base = e.base := rfl
    rw [hb] at hfit ⊢
    have hlt : e.base.toNat + i < 2 ^ 64 := by omega
    have hi64 : i < 2 ^ 64 := by omega
    have hnat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt hlt]
    refine ⟨by rw [hnat]; omega, ?_⟩
    rw [hnat, hText, ← hlen]; exact Nat.add_lt_add_left hi _
  exact ⟨by rw [read8_write64_outside _ _ hFitSlot val _ hnotW]; exact (hcells i hi).1,
    by rw [perm_write64]; exact (hcells i hi).2.1,
    isLazyFree_write64_false _ _ _ _ (hcells i hi).2.2⟩

private theorem ret_tail_exec (e : Env) (a : Args)
    (hProg : e.prog = Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList)
    (hMkEv : e.mkEvent = mkEv)
    (sMid : Arm64.State)
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * retIdx a.preset))
    (hMidSp : sMid.sp = e.state.sp)
    (hMidX30 : sMid.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hMidOther : ∀ k, 18 ≤ k → k ≤ 29 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hLoadedMid : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded sMid.mem) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 sMid f evs ∧
      evs.length = 2 ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      f.mem = sMid.mem ∧
      Returned e f ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) ∧
      dataBytes e false evs = [] ∧
      dataBytes e true evs = [] ∧
      calls e evs = [] := by
  have f0 : e.prog.fetchMem sMid.mem sMid.pc = some iRet0 := by
    rw [hMidPc, hProg, fetch_word_at e.base (forkPresetWords a.preset a.fork) sMid.mem hLoadedMid
      ⟨retIdx a.preset, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
    exact dec_ret0 a.preset a.fork
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst iRet0 sMid := ⟨_, rfl⟩
  have s1_eq : s1 = { sMid with
      regs := sMid.regs.write 0#5 0#64
      pc := e.base + BitVec.ofNat 64 (4 * (retIdx a.preset + 1)) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [iRet0, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, hMidPc]
    congr 1; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some iRet1 := by
    rw [show s1.mem = sMid.mem by rw [s1_eq],
      show s1.pc = e.base + BitVec.ofNat 64 (4 * (retIdx a.preset + 1)) by rw [s1_eq],
      hProg, fetch_word_at e.base (forkPresetWords a.preset a.fork) sMid.mem hLoadedMid
        ⟨retIdx a.preset + 1, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
    exact dec_ret1 a.preset a.fork
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRet1 s1 := ⟨_, rfl⟩
  have s1_x30 : s1.readReg64 (.gpr 30#5) = ret e := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 0#5)]
    exact hMidX30
  have s2_eq : s2 = { s1 with pc := ret e } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [iRet1, s1_x30, Arm64.State.setPC]
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hMidRun
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hWalk : DWalk e.prog e.mkEvent 0 sMid s2 [e.mkEvent iRet0 sMid, e.mkEvent iRet1 s1] := by
    refine dwalk_flat_step hMidRun f0 (by decide) (by decide) ?_
    rw [← hs1]
    exact dwalk_last_eq e.prog e.mkEvent hs1_run f1 rfl (by rw [← hs2]; exact hs2_run) hs2
  let ev0 := e.mkEvent iRet0 sMid
  let ev1 := e.mkEvent iRet1 s1
  have hev0 : ev0 = ⟨sMid.pc, e.state.sp, [], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, iRet0, callTarget, hMidSp]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, iRet1, callTarget, s1_eq, hMidSp]
  refine ⟨[ev0, ev1], s2, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s2_eq, s1_eq]; dsimp only [argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 0#5 0#64
  · rw [s2_eq, s1_eq]
  · refine ⟨by rw [s2_eq], by rw [s2_eq, s1_eq, hMidSp], ?_, ?_⟩
    · intro k hk1 hk2
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (0#5 : BitVec 5).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s2_eq, s1_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk0]
      have hm := hMidOther k (by omega) hk2
      dsimp only [argReg, Arm64.State.readReg64] at hm
      simp only [beq_iff_eq, hk31, ite_false] at hm
      exact hm
    · rw [s2_eq, s1_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (18#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (18#5 : BitVec 5) ≠ 0#5)]
      exact hMidOther 18 (by omega) (by omega)
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hev0, BitVec.sub_self]; rfl
    · rw [hev1, BitVec.sub_self]; rfl
  · simp [dataBytes, hev0, hev1]
  · simp [dataBytes, hev0, hev1]
  · exact calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · rw [hev0]
      · rw [hev1]

private theorem addr_minimal_slot (state : Nat) (fk : Fork)
    (h : state + nextWithdrawalIndexOffset .minimal fk < 2 ^ 64) :
    addr state + minSlotOff fk =
      addr (state + nextWithdrawalIndexOffset .minimal fk) := by
  cases fk <;> exact addr_add_nat state _ h

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset a.fork) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (if listCount m a.withdrawals = 0 then
          ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j).filter (pubFilter e)
        else
          (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
               BitVec.ofNat 64 j)).filter (pubFilter e)) ∧
      (project e f evs).writes =
        (if listCount m a.withdrawals = 0 then []
        else
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e)) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if listCount m a.withdrawals = 0 then 4
        else match a.preset with | .mainnet => 12 | .minimal => 10) := by
  have hEntCopy := hent
  rcases hent with ⟨hForkSup, _hSal, hSFit, _hWal, hWmax, hWFit, _hApart, hNoOv⟩
  rcases hvMatch with ⟨v, hv, hpv, hfkv, hProg, hText, hMkEv, hOff⟩
  have hVW : variantWords v = forkPresetWords a.preset a.fork :=
    variantWords_eq_forkPreset hv hpv hfkv
  rw [hVW] at hProg hText
  have hLoaded : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hadm.argRegs 0 (by simp [argsList, UpdateNextWithdrawalIndex.argsList])
    simpa [argsList, UpdateNextWithdrawalIndex.argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.withdrawals := by
    have h := hadm.argRegs 1 (by simp [argsList, UpdateNextWithdrawalIndex.argsList])
    simpa [argsList, UpdateNextWithdrawalIndex.argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hOff]
  have hRun0 : e.state.status = .Running := hadm.running
  have hCntRead : ∀ j < 8,
      spec.readable m a (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) :=
    fun j hj => within_count a m hWFit j hj
  have hCanR_cnt : e.state.mem.canRead (addr (a.withdrawals + 16)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.withdrawals + 16))
      fun j hj => hadm.readPerm _ (hCntRead j hj)
  let cntVal : BitVec 64 := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hcnt_read64 : e.state.mem.read64 (addr (a.withdrawals + 16)) = cntVal := by
    change e.state.mem.read64 (addr (a.withdrawals + 16)) = BitVec.ofNat 64 (u64At m (a.withdrawals + 16))
    exact read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.withdrawals + 16)
  -- Step 0: ldr x2, [x1, #0x10]
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProg,
      fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
        ⟨0, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
    exact dec_word0 a.preset a.fork
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.Offset (.gpr 1#5) 0x10#64) = (addr (a.withdrawals + 16), none) := by
    simp only [evalAddrMode, hX1]
    congr 1
    exact addr_add_nat a.withdrawals 16 (by have := fits_count a m hWFit; unfold Fits at this; omega)
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 2#5 cntVal
      pc := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanR_cnt, Bool.not_true, Bool.false_eq_true, ite_false,
      show (2#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hcnt_read64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hRun0
  have hs1_mem : s1.mem = e.state.mem := by rw [s1_eq]
  have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = cntVal := by
    rw [s1_eq, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 2#5 cntVal
  -- Step 1: cbz x2, cbzOffset
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some (i1 a.preset) := by
    rw [hs1_mem, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProg,
      fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
        ⟨1, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
    exact dec_word1 a.preset a.fork
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst (i1 a.preset) s1 := ⟨_, rfl⟩
  let ev0 := e.mkEvent i0 e.state
  let ev1 := e.mkEvent (i1 a.preset) s1
  have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr (a.withdrawals + 16), 8⟩], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, i0, hEa0, callTarget]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, i1, callTarget, hs1_sp]
  by_cases hZero : listCount m a.withdrawals = 0
  · -- Branch 1: count = 0 -> cbz taken to retIdx
    have hcnt0 : cntVal = 0#64 := by simp [cntVal, hZero]
    have hPcCbz : s1.pc + cbzOffset a.preset = e.base + BitVec.ofNat 64 (4 * retIdx a.preset) := by
      rw [s1_eq]; cases a.preset <;> (rw [cbzOffset, retIdx, BitVec.add_assoc]; rfl)
    have s2_eq : s2 = { s1 with pc := e.base + BitVec.ofNat 64 (4 * retIdx a.preset) } := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i1, Arm64.State.readReg, hs1_x2, hcnt0, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Arm64.State.setPC, hPcCbz]
    have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
    have hs2_mem : s2.mem = e.state.mem := by rw [s2_eq, hs1_mem]
    have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
    have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [s2_eq, s1_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 2#5)
    have hs2_oth : ∀ k, 18 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (2#5 : BitVec 5).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s2_eq, s1_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      exact regFile_read_write_ne _ _ hk2'
    obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
        hTailRd, hTailWr, hTailCalls⟩ :=
      ret_tail_exec e a hProg hMkEv s2 hs2_run (by rw [s2_eq]) hs2_sp hs2_x30 hs2_oth
        (by rw [hs2_mem]; exact hLoaded)
    have hWalk : DWalk e.prog e.mkEvent 0 e.state f (ev0 :: ev1 :: tailEvs) := by
      refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_
      rw [← hs1]
      refine dwalk_flat_step hs1_run hf1 (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_
      rw [← hs2]
      exact hTailWalk
    have hRds : (project e f (ev0 :: ev1 :: tailEvs)).reads =
        ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e false ([ev0, ev1] ++ tailEvs) = _
      rw [dataBytes_append, hTailRd, List.append_nil]
      simp [dataBytes, hev0, hev1]; rfl
    have hWrs : (project e f (ev0 :: ev1 :: tailEvs)).writes = [] := by
      change dataBytes e true ([ev0, ev1] ++ tailEvs) = []
      rw [dataBytes_append, hTailWr]
      simp [dataBytes, hev0, hev1]
    have hCls : (project e f (ev0 :: ev1 :: tailEvs)).calls = [] := by
      change calls e ([ev0, ev1] ++ tailEvs) = []
      rw [calls_append, hTailCalls, List.append_nil]
      simp [calls, hev0, hev1]
    refine ⟨f, ev0 :: ev1 :: tailEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
    · refine
        { result := ?_
          writes := fun p hp => by rw [hWrs] at hp; cases hp
          reads := fun p hp => by
            change p ∈ (project e f (ev0 :: ev1 :: tailEvs)).reads at hp
            rw [hRds] at hp
            simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
            rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
            exact Or.inl (hCntRead j hj)
          unchanged := fun p _ _ _ => by
            change f.mem.read8 p = m p
            rw [hTailMem, hs2_mem, hadm.memory]
          rollback := fun hst _ => absurd (by simp [project, hTailX0] : (project e f _).status = 0) hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by rw [hCls] at hc; simp at hc
          stack := stackUse_le_of_all e _ 0 fun ev hev => by
            simp only [List.mem_cons] at hev
            rcases hev with rfl | rfl | hev
            · rw [hev0, BitVec.sub_self]; decide
            · rw [hev1, BitVec.sub_self]; decide
            · rw [hTailSp ev hev]; decide
          steps := by change (ev0 :: ev1 :: tailEvs).length ≤ stepBound m a; simp [hTailLen, stepBound]
          effects := rfl }
      · refine ⟨by simp [project, hTailX0]; rfl, ?_, ?_⟩
        · refine ⟨u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork),
            expectedNextWithdrawalIndex_zero hZero,
            Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m _, ?_⟩
          change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalIndexOffset a.preset a.fork) =
            u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork)
          rw [hTailMem, hs2_mem]
          exact u64At_eq_of_agree _ m _ (fun j _ => hadm.memory _)
        · intro i _ _
          change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
          rw [hTailMem, hs2_mem, hadm.memory]
    · simp [hZero, hRds]
    · simp [hZero, hWrs]
    · simp [hZero, project, hTailLen]
  · -- Branch 2: 0 < listCount m a.withdrawals -> cbz not taken
    have hPos : 0 < listCount m a.withdrawals := Nat.pos_of_ne_zero hZero
    have hltCnt : listCount m a.withdrawals < 2 ^ 64 :=
      Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m (a.withdrawals + 16)
    have hcnt_ne0 : (cntVal == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt] at ht
      exact hZero ht
    have s2_eq : s2 = { s1 with pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
      rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i1, Arm64.State.readReg, hs1_x2, hcnt_ne0, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC]
      rw [s1_eq, BitVec.add_assoc]; rfl
    have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
    have hs2_mem : s2.mem = e.state.mem := by rw [s2_eq, hs1_mem]
    have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
    -- Step 2: sub x2, x2, #1
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
      rw [hs2_mem, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProg,
        fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
          ⟨2, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
      exact dec_word2 a.preset a.fork
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = cntVal := by
      rw [s2_eq]; exact hs1_x2
    have hcnt1 : listCount m a.withdrawals - 1 < 2 ^ 64 := by omega
    have hsub_val : (AddWithCarry64 cntVal (~~~(0x1#12 : BitVec 12).zeroExtend 64) true).1 =
        BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
      rw [show (0x1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl]
      have hcntNat : cntVal.toNat = listCount m a.withdrawals := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt]
      rw [addWithCarry64_sub_one cntVal (by rw [hcntNat]; exact hPos), hcntNat]
    have s3_eq : s3 = { s2 with
        regs := s2.regs.write 2#5 (BitVec.ofNat 64 (listCount m a.withdrawals - 1))
        pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
      rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i2, execAddSubImm, Arm64.State.readReg, hs2_x2, Bool.false_eq_true, ite_false,
        evalAddSub_W64_SUB, hsub_val, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [s2_eq, BitVec.add_assoc]; rfl
    have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
    have hs3_mem : s3.mem = e.state.mem := by rw [s3_eq, hs2_mem]
    have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
    -- Step 3: movz x3, #0x30
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
      rw [hs3_mem, show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], hProg,
        fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
          ⟨3, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
      exact dec_word3 a.preset a.fork
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
    have s4_eq : s4 = { s3 with
        regs := s3.regs.write 3#5 0x30#64
        pc := e.base + BitVec.ofNat 64 (4 * 4) } := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i3, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        Arm64.State.advancePC, s3_eq, BitVec.add_assoc]
      rfl
    have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
    have hs4_mem : s4.mem = e.state.mem := by rw [s4_eq, hs3_mem]
    have hs4_sp : s4.sp = e.state.sp := by rw [s4_eq, hs3_sp]
    -- Step 4: madd x3, x2, x3, x1 -> addr (a.withdrawals + (listCount - 1) * 48)
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
      rw [hs4_mem, show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], hProg,
        fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
          ⟨4, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
      exact dec_word4 a.preset a.fork
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.withdrawals := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5), s2_eq, s1_eq,
        regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]
      exact hX1
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5), s3_eq]
      exact regFile_read_write_same _ 2#5 _
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = 0x30#64 := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hmadd_val : addr a.withdrawals + BitVec.ofNat 64 (listCount m a.withdrawals - 1) * 0x30#64 =
        addr (a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride) := by
      have hfitL := fits_last_index a m hWFit hPos
      unfold Fits withdrawalStride at hfitL
      apply BitVec.eq_of_toNat_eq
      simp only [addr, withdrawalStride, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have h1 : a.withdrawals < 2 ^ 64 := by omega
      have h2 : listCount m a.withdrawals - 1 < 2 ^ 64 := by omega
      have h3 : (listCount m a.withdrawals - 1) * 48 < 2 ^ 64 := by omega
      have h4 : a.withdrawals + (listCount m a.withdrawals - 1) * 48 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by decide : 48 < 2 ^ 64),
        Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4]
    have s5_eq : s5 = { s4 with
        regs := s4.regs.write 3#5 (addr (a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride))
        pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i4, execDataProc3, hs4_x1, hs4_x2, hs4_x3, hmadd_val,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [s4_eq, BitVec.add_assoc]; rfl
    have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
    have hs5_mem : s5.mem = e.state.mem := by rw [s5_eq, hs4_mem]
    have hs5_sp : s5.sp = e.state.sp := by rw [s5_eq, hs4_sp]
    -- Step 5: ldr x3, [x3, #0x18]
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
      rw [hs5_mem, show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], hProg,
        fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
          ⟨5, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
      exact dec_word5 a.preset a.fork
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
    have hs5_x3 : s5.readReg64 (.gpr 3#5) =
        addr (a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride) := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hEa5 : evalAddrMode s5 (.Offset (.gpr 3#5) 0x18#64) =
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride), none) := by
      have hfitL := fits_last_index a m hWFit hPos
      unfold Fits withdrawalStride at hfitL
      have hadd5 : addr (a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride) + 0x18#64 =
          addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) := by
        apply BitVec.eq_of_toNat_eq
        simp only [addr, withdrawalStride, BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * 48 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * 48 + 24 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * 48 < 2 ^ 64)]
        omega
      simp only [evalAddrMode, hs5_x3, hadd5]
    have hLastRead : ∀ j < 8, spec.readable m a
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + BitVec.ofNat 64 j) :=
      fun j hj => within_last_index a m hWFit hPos j hj
    have hCanR_last : s5.mem.canRead
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)) 8 = true := by
      rw [hs5_mem]
      exact canRead8_of_canRead1 e.state.mem
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride))
        fun j hj => hadm.readPerm
          (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) + BitVec.ofNat 64 j)
          (hLastRead j hj)
    let lastIdxNat := u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)
    let lastIdx := BitVec.ofNat 64 lastIdxNat
    have hlast_read64 : s5.mem.read64
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)) = lastIdx := by
      rw [hs5_mem]
      exact read64_eq_ofNat_u64At e.state.mem m hadm.memory _
    have s6_eq : s6 = { s5 with
        regs := s5.regs.write 3#5 lastIdx
        pc := e.base + BitVec.ofNat 64 (4 * 6) } := by
      rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i5, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa5, MemWidth.bytes, hCanR_last, Bool.not_true, Bool.false_eq_true, ite_false,
        show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hlast_read64,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [s5_eq, BitVec.add_assoc]; rfl
    have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
    have hs6_mem : s6.mem = e.state.mem := by rw [s6_eq, hs5_mem]
    have hs6_sp : s6.sp = e.state.sp := by rw [s6_eq, hs5_sp]
    -- Step 6: add x3, x3, #1
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
      rw [hs6_mem, show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq], hProg,
        fetch_word_at e.base (forkPresetWords a.preset a.fork) e.state.mem hLoaded
          ⟨6, by rw [forkPresetWords_size]; unfold retIdx; cases a.preset <;> decide⟩]
      exact dec_word6 a.preset a.fork
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
    have hs6_x3 : s6.readReg64 (.gpr 3#5) = lastIdx := by
      rw [s6_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hNoOvPos : lastIdxNat + 1 < 2 ^ 64 := hNoOv hPos
    let nextIdx := BitVec.ofNat 64 (lastIdxNat + 1)
    have hadd_val : (AddWithCarry64 lastIdx ((0x1#12 : BitVec 12).zeroExtend 64) false).1 = nextIdx := by
      rw [addWithCarry64_false_res, show (0x1#12 : BitVec 12).zeroExtend 64 = 1#64 from rfl]
      apply BitVec.eq_of_toNat_eq
      have hltL := Lantern.Reference.UpdateNextWithdrawalIndex.u64At_lt m
        (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltL,
        show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hNoOvPos]
    have s7_eq : s7 = { s6 with
        regs := s6.regs.write 3#5 nextIdx
        pc := e.base + BitVec.ofNat 64 (4 * 7) } := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [i6, execAddSubImm, Arm64.State.readReg, hs6_x3, Bool.false_eq_true, ↓reduceIte,
        evalAddSub_W64_ADD, hadd_val, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
      rw [s6_eq, BitVec.add_assoc]; rfl
    have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
    have hs7_mem : s7.mem = e.state.mem := by rw [s7_eq, hs6_mem]
    have hs7_sp : s7.sp = e.state.sp := by rw [s7_eq, hs6_sp]
    have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s7_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 2#5), s2_eq, s1_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]
      exact hX0
    have hs7_x3 : s7.readReg64 (.gpr 3#5) = nextIdx := by
      rw [s7_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 3#5 _
    have hs7_x30 : s7.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      rw [s7_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 3#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 2#5), s2_eq, s1_eq,
        regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 2#5)]
    have hs7_oth : ∀ k, 18 ≤ k → k ≤ 29 → s7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (2#5 : BitVec 5).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl,
          Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      rw [s7_eq]; dsimp only [argReg, Arm64.State.readReg64]
      simp only [beq_iff_eq, hk31, ite_false]
      rw [regFile_read_write_ne _ _ hk3, s6_eq, regFile_read_write_ne _ _ hk3, s5_eq,
        regFile_read_write_ne _ _ hk3, s4_eq, regFile_read_write_ne _ _ hk3, s3_eq,
        regFile_read_write_ne _ _ hk2', s2_eq, s1_eq, regFile_read_write_ne _ _ hk2']
    let ev2 := e.mkEvent i2 s2
    let ev3 := e.mkEvent i3 s3
    let ev4 := e.mkEvent i4 s4
    let ev5 := e.mkEvent i5 s5
    let ev6 := e.mkEvent i6 s6
    have hev2 : ev2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
      simp [ev2, hMkEv, mkEv, dataAccesses, i2, callTarget, hs2_sp]
    have hev3 : ev3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
      simp [ev3, hMkEv, mkEv, dataAccesses, i3, callTarget, hs3_sp]
    have hev4 : ev4 = ⟨s4.pc, e.state.sp, [], none⟩ := by
      simp [ev4, hMkEv, mkEv, dataAccesses, i4, callTarget, hs4_sp]
    have hev5 : ev5 = ⟨s5.pc, e.state.sp,
        [⟨false, addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride), 8⟩], none⟩ := by
      simp [ev5, hMkEv, mkEv, dataAccesses, i5, hEa5, callTarget, hs5_sp]
    have hev6 : ev6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
      simp [ev6, hMkEv, mkEv, dataAccesses, i6, callTarget, hs6_sp]
    have hSlotW : ∀ j < 8, spec.writable m a
        (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) :=
      fun j hj => within_state_slot a hSFit j hj
    have hCanW_slot : e.state.mem.canWrite (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) 8 = true :=
      canWrite8_of_canWrite1 e.state.mem _ fun j hj => (hadm.writePerm _ (hSlotW j hj)).2
    -- Split by preset for the store sequence
    cases hPre : a.preset
    · -- Mainnet: steps 7 (movz x16), 8 (movk x16), 9 (str x3, [x0, x16]), then ret_tail
      have hLoadedM : (Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList).CodeLoaded e.state.mem := by
        rw [← hPre]; exact hLoaded
      have hProgM : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .mainnet a.fork).toList := by
        rw [← hPre]; exact hProg
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some (im7 a.fork) := by
        rw [hs7_mem, show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨7, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m7 a.fork
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst (im7 a.fork) s7 := ⟨_, rfl⟩
      have s8_eq : s8 = { s7 with
          regs := s7.regs.write 16#5 (match a.fork with | .gloas => 0xc278#64 | _ => 0xc268#64)
          pc := e.base + BitVec.ofNat 64 (4 * 8) } := by
        rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        cases a.fork <;> (
          simp only [im7, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
            Arm64.State.advancePC]; rw [s7_eq, BitVec.add_assoc]; rfl)
      have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
      have hs8_mem : s8.mem = e.state.mem := by rw [s8_eq, hs7_mem]
      have hs8_sp : s8.sp = e.state.sp := by rw [s8_eq, hs7_sp]
      have hs8_x16 : s8.readReg64 (.gpr 16#5) =
          (match a.fork with | .gloas => 0xc278#64 | _ => 0xc268#64) := by
        rw [s8_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 16#5 _
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some im8 := by
        rw [hs8_mem, show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨8, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m8 a.fork
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst im8 s8 := ⟨_, rfl⟩
      have s9_eq : s9 = { s8 with
          regs := s8.regs.write 16#5 (BitVec.ofNat 64 (nextWithdrawalIndexOffset .mainnet a.fork))
          pc := e.base + BitVec.ofNat 64 (4 * 9) } := by
        rw [hs9]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [im8, execMoveWide, Arm64.State.readReg, hs8_x16,
          Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
        rw [s8_eq, BitVec.add_assoc]
        cases a.fork <;> (simp only [nextWithdrawalIndexOffset]; rfl)
      have hs9_run : s9.status = .Running := by rw [s9_eq]; exact hs8_run
      have hs9_mem : s9.mem = e.state.mem := by rw [s9_eq, hs8_mem]
      have hs9_sp : s9.sp = e.state.sp := by rw [s9_eq, hs8_sp]
      have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.state := by
        rw [s9_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s8_eq,
          regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]
        exact hs7_x0
      have hs9_x3 : s9.readReg64 (.gpr 3#5) = nextIdx := by
        rw [s9_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s8_eq,
          regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5)]
        exact hs7_x3
      have hs9_x16 : s9.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (nextWithdrawalIndexOffset .mainnet a.fork) := by
        rw [s9_eq, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        exact regFile_read_write_same _ 16#5 _
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some im9 := by
        rw [hs9_mem, show s9.pc = e.base + BitVec.ofNat 64 (4 * 9) by rw [s9_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .mainnet a.fork) e.state.mem hLoadedM
            ⟨9, by rw [forkPresetWords_size]; decide⟩]
        exact dec_m9 a.fork
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst im9 s9 := ⟨_, rfl⟩
      have hEa9 : evalAddrMode s9 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
          (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork), none) := by
        have hfs := fits_state_slot a hSFit; rw [hPre] at hfs; unfold Fits at hfs
        have hadd9 : addr a.state + BitVec.ofNat 64 (nextWithdrawalIndexOffset .mainnet a.fork) =
            addr (a.state + nextWithdrawalIndexOffset .mainnet a.fork) :=
          addr_add_nat a.state (nextWithdrawalIndexOffset .mainnet a.fork) (by omega)
        dsimp only [evalAddrMode, extendVal]
        rw [hs9_x0, hs9_x16, BitVec.shiftLeft_zero, hadd9, hPre]
      have s10_eq : s10 = { s9 with
          mem := e.state.mem.write64 (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx
          pc := e.base + BitVec.ofNat 64 (4 * retIdx a.preset) } := by
        rw [hs10]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [im9, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          hEa9, MemWidth.bytes, hs9_mem, hCanW_slot, Bool.not_true, Bool.false_eq_true, ite_false,
          hs9_x3, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
        rw [s9_eq, BitVec.add_assoc, hPre, retIdx]; rfl
      have hs10_run : s10.status = .Running := by rw [s10_eq]; exact hs9_run
      have hs10_sp : s10.sp = e.state.sp := by rw [s10_eq, hs9_sp]
      have hs10_mem : s10.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx := by
        rw [s10_eq]
      have hs10_x30 : s10.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s10_eq, s9_eq]; dsimp only [argReg, Arm64.State.readReg64]
        simp only [beq_iff_eq, show (30#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
        rw [regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5), s8_eq,
          regFile_read_write_ne _ _ (by decide : (30#5 : BitVec 5) ≠ 16#5)]
        exact hs7_x30
      have hs10_oth : ∀ k, 18 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl,
            Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk31 : BitVec.ofNat 5 k ≠ 31#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (31#5 : BitVec 5).toNat = 31 from rfl,
            Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        rw [s10_eq, s9_eq]; dsimp only [argReg, Arm64.State.readReg64]
        simp only [beq_iff_eq, hk31, ite_false]
        rw [regFile_read_write_ne _ _ hk16, s8_eq, regFile_read_write_ne _ _ hk16]
        have hm := hs7_oth k hk1 hk2
        dsimp only [argReg, Arm64.State.readReg64] at hm
        simp only [beq_iff_eq, hk31, ite_false] at hm
        exact hm
      have hLoaded10 : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded s10.mem := by
        rw [hs10_mem]
        exact codeLoaded_after_write64 e m a hProg hText hLoaded hadm.dataApart hSFit nextIdx
      obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
          hTailRd, hTailWr, hTailCalls⟩ :=
        ret_tail_exec e a hProg hMkEv s10 hs10_run (by rw [s10_eq]) hs10_sp hs10_x30 hs10_oth hLoaded10
      let ev7 := e.mkEvent (im7 a.fork) s7
      let ev8 := e.mkEvent im8 s8
      let ev9 := e.mkEvent im9 s9
      have hev7 : ev7 = ⟨s7.pc, e.state.sp, [], none⟩ := by
        simp [ev7, hMkEv, mkEv, dataAccesses, im7, callTarget, hs7_sp]
      have hev8 : ev8 = ⟨s8.pc, e.state.sp, [], none⟩ := by
        simp [ev8, hMkEv, mkEv, dataAccesses, im8, callTarget, hs8_sp]
      have hev9 : ev9 = ⟨s9.pc, e.state.sp,
          [⟨true, addr (a.state + nextWithdrawalIndexOffset a.preset a.fork), 8⟩], none⟩ := by
        simp [ev9, hMkEv, mkEv, dataAccesses, im9, hEa9, callTarget, hs9_sp]
      let allEvs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9] ++ tailEvs
      have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
        refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
        refine dwalk_flat_step hs1_run hf1 (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_; rw [← hs2]
        refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
        refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
        refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
        refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
        refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7]
        refine dwalk_flat_step hs7_run hf7 (by cases a.fork <;> decide) (by cases a.fork <;> decide) ?_; rw [← hs8]
        refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_; rw [← hs9]
        refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_; rw [← hs10]
        exact hTailWalk
      have hRds : (project e f allEvs).reads =
          (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
               BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false allEvs = _
        rw [dataBytes_append, hTailRd, List.append_nil]
        simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
          List.filter_append]
        rfl
      have hWrs : (project e f allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true allEvs = _
        rw [dataBytes_append, hTailWr, List.append_nil]
        simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
        rfl
      have hCls : (project e f allEvs).calls = [] := by
        change calls e allEvs = []
        rw [calls_append, hTailCalls, List.append_nil]
        simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]
      have hStkLe : (project e f allEvs).stack ≤ spec.stackBound .arm64 m a := by
        dsimp only [project, spec, UpdateNextWithdrawalIndex.spec]
        exact stackUse_le_of_all e allEvs 0 fun ev hev => by
          have hsp0 : (e.state.sp - e.state.sp).toNat ≤ 0 := by rw [BitVec.sub_self]; decide
          simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
          · rw [hev0]; exact hsp0
          · rw [hev1]; exact hsp0
          · rw [hev2]; exact hsp0
          · rw [hev3]; exact hsp0
          · rw [hev4]; exact hsp0
          · rw [hev5]; exact hsp0
          · rw [hev6]; exact hsp0
          · rw [hev7]; exact hsp0
          · rw [hev8]; exact hsp0
          · rw [hev9]; exact hsp0
          · exact Nat.le_of_eq (hTailSp ev hev)
      refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
      · refine
          { result := ?_
            writes := fun p hp => by
              change p ∈ (project e f allEvs).writes at hp
              rw [hWrs] at hp
              simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
              exact Or.inl (hSlotW j hj)
            reads := fun p hp => by
              change p ∈ (project e f allEvs).reads at hp
              rw [hRds] at hp
              simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
              rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl (hCntRead j hj)
              · exact Or.inl (hLastRead j hj)
            unchanged := fun p hnw _ _ => by
              change f.mem.read8 p = m p
              rw [hTailMem, hs10_mem]
              have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 p := by
                intro hw; apply hnw
                show Within a.state (beaconStateMinBytes a.preset a.fork) p
                unfold Within at hw ⊢
                have := offset_fits a.preset a.fork; omega
              rw [read8_write64_outside _ _ (fits_state_slot a hSFit) nextIdx p hnotW, hadm.memory]
            rollback := fun hst _ => absurd (by simp [project, hTailX0] : (project e f _).status = 0) hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCls] at hc; simp at hc
            stack := hStkLe
            steps := by change allEvs.length ≤ stepBound m a; simp [allEvs, hTailLen, stepBound]
            effects := rfl }
        · refine ⟨by simp [project, hTailX0]; rfl, ?_, ?_⟩
          · refine ⟨lastIdxNat + 1, expectedNextWithdrawalIndex_pos hPos hNoOvPos, hNoOvPos, ?_⟩
            change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalIndexOffset a.preset a.fork) = lastIdxNat + 1
            rw [hTailMem, hs10_mem, readLE_write64 _ _ nextIdx (fits_state_slot a hSFit)]
            simp only [nextIdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOvPos]
          · intro i hi hnot
            change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
            rw [hTailMem, hs10_mem]
            have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 (addr (a.state + i)) := by
              intro hw
              unfold Within at hw
              have hfitS := fits_state_slot a hSFit; unfold Fits at hfitS
              have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
              simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw
              omega
            rw [read8_write64_outside _ _ (fits_state_slot a hSFit) nextIdx _ hnotW, hadm.memory]
      · simp [hZero, hRds]
      · simp [hZero, hWrs, hPre]
      · simp [hZero, project, allEvs, hTailLen]
    · -- Minimal: step 7 (str x3, [x0, #0x2868/0x2878]), then ret_tail
      have hLoadedM : (Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList).CodeLoaded e.state.mem := by
        rw [← hPre]; exact hLoaded
      have hProgM : e.prog = Arm64.Program.ofWords e.base (forkPresetWords .minimal a.fork).toList := by
        rw [← hPre]; exact hProg
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some (in7 a.fork) := by
        rw [hs7_mem, show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq], hProgM,
          fetch_word_at e.base (forkPresetWords .minimal a.fork) e.state.mem hLoadedM
            ⟨7, by rw [forkPresetWords_size]; decide⟩]
        exact dec_n7 a.fork
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst (in7 a.fork) s7 := ⟨_, rfl⟩
      have hEa7 : evalAddrMode s7 (.Offset (.gpr 0#5) (minSlotOff a.fork)) =
          (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork), none) := by
        have hfitS := fits_state_slot a hSFit; rw [hPre] at hfitS; unfold Fits at hfitS
        have hadd7 : addr a.state + minSlotOff a.fork =
            addr (a.state + nextWithdrawalIndexOffset .minimal a.fork) :=
          addr_minimal_slot a.state a.fork (by omega)
        dsimp only [evalAddrMode]
        rw [hs7_x0, hadd7, hPre]
      have s8_eq : s8 = { s7 with
          mem := e.state.mem.write64 (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx
          pc := e.base + BitVec.ofNat 64 (4 * retIdx a.preset) } := by
        rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
        simp only [in7, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
          hEa7, MemWidth.bytes, hs7_mem, hCanW_slot, Bool.not_true, Bool.false_eq_true, ite_false,
          hs7_x3, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
        rw [s7_eq, BitVec.add_assoc, hPre, retIdx]; rfl
      have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
      have hs8_sp : s8.sp = e.state.sp := by rw [s8_eq, hs7_sp]
      have hs8_mem : s8.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx := by
        rw [s8_eq]
      have hs8_x30 : s8.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        rw [s8_eq]; exact hs7_x30
      have hs8_oth : ∀ k, 18 ≤ k → k ≤ 29 → s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2; rw [s8_eq]; exact hs7_oth k hk1 hk2
      have hLoaded8 : (Arm64.Program.ofWords e.base (forkPresetWords a.preset a.fork).toList).CodeLoaded s8.mem := by
        rw [hs8_mem]
        exact codeLoaded_after_write64 e m a hProg hText hLoaded hadm.dataApart hSFit nextIdx
      obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
          hTailRd, hTailWr, hTailCalls⟩ :=
        ret_tail_exec e a hProg hMkEv s8 hs8_run (by rw [s8_eq]) hs8_sp hs8_x30 hs8_oth hLoaded8
      let ev7 := e.mkEvent (in7 a.fork) s7
      have hev7 : ev7 = ⟨s7.pc, e.state.sp,
          [⟨true, addr (a.state + nextWithdrawalIndexOffset a.preset a.fork), 8⟩], none⟩ := by
        simp [ev7, hMkEv, mkEv, dataAccesses, in7, hEa7, callTarget, hs7_sp]
      let allEvs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7] ++ tailEvs
      have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
        refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
        refine dwalk_flat_step hs1_run hf1 (by cases a.preset <;> decide) (by cases a.preset <;> decide) ?_; rw [← hs2]
        refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
        refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
        refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
        refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
        refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7]
        refine dwalk_flat_step hs7_run hf7 (by cases a.fork <;> decide) (by cases a.fork <;> decide) ?_; rw [← hs8]
        exact hTailWalk
      have hRds : (project e f allEvs).reads =
          (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
               BitVec.ofNat 64 j)).filter (pubFilter e) := by
        change dataBytes e false allEvs = _
        rw [dataBytes_append, hTailRd, List.append_nil]
        simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, List.filter_append]
        rfl
      have hWrs : (project e f allEvs).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e) := by
        change dataBytes e true allEvs = _
        rw [dataBytes_append, hTailWr, List.append_nil]
        simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
        rfl
      have hCls : (project e f allEvs).calls = [] := by
        change calls e allEvs = []
        rw [calls_append, hTailCalls, List.append_nil]
        simp [calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
      have hStkLe : (project e f allEvs).stack ≤ spec.stackBound .arm64 m a := by
        dsimp only [project, spec, UpdateNextWithdrawalIndex.spec]
        exact stackUse_le_of_all e allEvs 0 fun ev hev => by
          have hsp0 : (e.state.sp - e.state.sp).toNat ≤ 0 := by rw [BitVec.sub_self]; decide
          simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
          · rw [hev0]; exact hsp0
          · rw [hev1]; exact hsp0
          · rw [hev2]; exact hsp0
          · rw [hev3]; exact hsp0
          · rw [hev4]; exact hsp0
          · rw [hev5]; exact hsp0
          · rw [hev6]; exact hsp0
          · rw [hev7]; exact hsp0
          · exact Nat.le_of_eq (hTailSp ev hev)
      refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hCls, rfl, ?_⟩
      · refine
          { result := ?_
            writes := fun p hp => by
              change p ∈ (project e f allEvs).writes at hp
              rw [hWrs] at hp
              simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
              rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
              exact Or.inl (hSlotW j hj)
            reads := fun p hp => by
              change p ∈ (project e f allEvs).reads at hp
              rw [hRds] at hp
              simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
              rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl (hCntRead j hj)
              · exact Or.inl (hLastRead j hj)
            unchanged := fun p hnw _ _ => by
              change f.mem.read8 p = m p
              rw [hTailMem, hs8_mem]
              have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 p := by
                intro hw; apply hnw
                show Within a.state (beaconStateMinBytes a.preset a.fork) p
                unfold Within at hw ⊢
                have := offset_fits a.preset a.fork; omega
              rw [read8_write64_outside _ _ (fits_state_slot a hSFit) nextIdx p hnotW, hadm.memory]
            rollback := fun hst _ => absurd (by simp [project, hTailX0] : (project e f _).status = 0) hst
            noFailedEffects := fun _ => rfl
            calls := fun c hc => by rw [hCls] at hc; simp at hc
            stack := hStkLe
            steps := by change allEvs.length ≤ stepBound m a; simp [allEvs, hTailLen, stepBound]
            effects := rfl }
        · refine ⟨by simp [project, hTailX0]; rfl, ?_, ?_⟩
          · refine ⟨lastIdxNat + 1, expectedNextWithdrawalIndex_pos hPos hNoOvPos, hNoOvPos, ?_⟩
            change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalIndexOffset a.preset a.fork) = lastIdxNat + 1
            rw [hTailMem, hs8_mem, readLE_write64 _ _ nextIdx (fits_state_slot a hSFit)]
            simp only [nextIdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOvPos]
          · intro i hi hnot
            change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
            rw [hTailMem, hs8_mem]
            have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 (addr (a.state + i)) := by
              intro hw
              unfold Within at hw
              have hfitS := fits_state_slot a hSFit; unfold Fits at hfitS
              have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
              simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw
              omega
            rw [read8_write64_outside _ _ (fits_state_slot a hSFit) nextIdx _ hnotW, hadm.memory]
      · simp [hZero, hRds]
      · simp [hZero, hWrs, hPre]
      · simp [hZero, project, allEvs, hTailLen]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvMatch⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hvMatch
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hv1⟩
    ⟨⟨hfix2, hadm2⟩, hv2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', evs₁', hwalk₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hv1
  obtain ⟨f₂', evs₂', hwalk₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hv2
  rcases hex1 with ⟨evs₁, hw₁, hproj₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk₂' hw₂
  have hcnt_eq : listCount m₁ a.withdrawals = listCount m₂ a.withdrawals := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_count a m₁ hent1.2.2.2.2.2.1 j hj
    have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
      addr_add_nat _ j (by have := fits_count a m₁ hent1.2.2.2.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ hw not_false
  rw [hproj₁, hproj₂]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, ?_⟩
  · rw [hrds₁, hrds₂, hcnt_eq, hpf]
  · rw [hwrs₁, hwrs₂, hcnt_eq, hpf]
  · rw [hstp₁, hstp₂, hcnt_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, .capella, 0x100000, 0x400000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words2.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal .capella then
          some (some Perm.rw, 0#8)
        else if 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 24 then
          some (some Perm.ro, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    ((Arm64.RegFile.empty.write 0#5 0x100000#64).write 1#5 0x400000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words2.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 40 := by decide
  have hloaded : prog.CodeLoaded mem := by
    rw [Arm64.Program.CodeLoaded]
    refine ⟨by decide, by rw [hlen]; decide, fun i hi => ?_⟩
    have hi40 : i < 40 := by rw [← hlen]; exact hi
    have hsub : (prog.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
      change (base + BitVec.ofNat 64 i).toNat = 0x1000 + i
      have hb : base.toNat = 0x1000 := rfl
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x1000 + i < 2 ^ 64)]
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hsub]; change 0x1000 ≤ 0x1000 + i ∧ 0x1000 + i < 0x1000 + prog.code.length; omega
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [hsub]; change 0x1000 + i - 0x1000 = i; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      simp only [hcond, and_self, ↓reduceDIte, hidx]
      rfl
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have hcnt0 : listCount (fun p => mem.read8 p) a.withdrawals = 0 := by
    have hb : ∀ j < 8, mem.read8 (addr (a.withdrawals + 16 + j)) = 0#8 := fun j hj => by
      have hnat : (addr (a.withdrawals + 16 + j)).toNat = 0x400000 + 16 + j := by
        change (BitVec.ofNat 64 (0x400000 + 16 + j)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h1 : ¬(base.toNat ≤ (addr (a.withdrawals + 16 + j)).toNat ∧
          (addr (a.withdrawals + 16 + j)).toNat < base.toNat + prog.code.length) := by
        rw [hlen, hnat, show base.toNat = 4096 from rfl]; omega
      have h2 : ¬(0x100000 ≤ (addr (a.withdrawals + 16 + j)).toNat ∧
          (addr (a.withdrawals + 16 + j)).toNat < 0x100000 + beaconStateMinBytes .minimal .capella) := by
        rw [hnat, show beaconStateMinBytes .minimal .capella = 10352 from by decide]; omega
      have h3 : 0x400000 ≤ (addr (a.withdrawals + 16 + j)).toNat ∧
          (addr (a.withdrawals + 16 + j)).toNat < 0x400000 + 24 := by
        rw [hnat]; omega
      have hcell : mem.cells (addr (a.withdrawals + 16 + j)) = some (some Perm.ro, 0#8) := by
        have h1' : ¬(base.toNat ≤ 0x400000 + 16 + j ∧ 0x400000 + 16 + j < base.toNat + prog.code.length) := by
          rw [← hnat]; exact h1
        have h2' : ¬(0x100000 ≤ 0x400000 + 16 + j ∧ 0x400000 + 16 + j < 0x100000 + beaconStateMinBytes .minimal .capella) := by
          rw [← hnat]; exact h2
        have h3' : 0x400000 ≤ 0x400000 + 16 + j ∧ 0x400000 + 16 + j < 0x400000 + 24 := by omega
        dsimp only [mem]
        have heq : (addr (a.withdrawals + 16 + j)).toNat = 0x400000 + 16 + j := hnat
        simp only [heq, h1', h2', h3', ↓reduceDIte, ↓reduceIte, and_self]
      dsimp only [Arm64.Memory.read8]
      rw [hcell]
    have hread_zero : ∀ n off, (∀ j < n, mem.read8 (addr (off + j)) = 0#8) →
        readLE (fun p => mem.read8 p) off n = 0 := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro off hsub
        have h0 := hsub 0 (by omega)
        simp only [Nat.add_zero] at h0
        have hrest := ih (off + 1) (fun j hj => by
          have h' := hsub (j + 1) (by omega)
          rwa [show off + 1 + j = off + (j + 1) from by omega])
        simp only [readLE, byteAt, h0, hrest]
        decide
    exact hread_zero 8 (a.withdrawals + 16) hb
  have hv : ⟨none, .minimal, some .capella, 2⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .capella, 2⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨rfl, by decide, by unfold Fits a beaconStateMinBytes nextWithdrawalIndexOffset; decide,
     by decide, by rw [hcnt0]; decide,
     by unfold Fits withdrawalsBytes a; rw [hcnt0]; decide,
     Or.inl (by unfold a beaconStateMinBytes nextWithdrawalIndexOffset; decide),
     fun h => by rw [hcnt0] at h; omega⟩,
    ⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, rfl, himg⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 40 from by decide]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := by simpa [argsList, UpdateNextWithdrawalIndex.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, UpdateNextWithdrawalIndex.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, UpdateNextWithdrawalIndex.argsList, a,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      dataApart := fun p hp hw => by
        change Within a.state (beaconStateMinBytes .minimal .capella) p at hp
        change Within 0x1000 40 p at hw
        dsimp only [a] at hp
        unfold Within at hp hw
        rw [show beaconStateMinBytes .minimal .capella = 10352 from by decide] at hp
        omega
      stackPerm := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      readPerm := fun p hw => by
        change Within 0x400000 (withdrawalsBytes (fun p => mem.read8 p) 0x400000) p at hw
        rw [withdrawalsBytes, hcnt0] at hw
        unfold Within withdrawalStride at hw
        have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 40); omega
        have h2 : ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal .capella) := by
          rw [show beaconStateMinBytes .minimal .capella = 10352 from by decide]; omega
        have h3 : 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 24 := by omega
        have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
          dsimp only [mem]; simp [h1, h2, h3]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide
      writePerm := fun p hp => by
        change Within 0x100000 (beaconStateMinBytes .minimal .capella) p at hp
        unfold Within at hp
        have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 40); omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [h1, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_update_next_withdrawal_index
