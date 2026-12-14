import LanternReference.UpdateNextWithdrawalBuilderIndex
import LanternModels.ARM64.lantern_update_next_withdrawal_builder_indexImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_update_next_withdrawal_builder_index` (`fork` object, 19/13 words, presets `mainnet`
and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_update_next_withdrawal_builder_index

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_update_next_withdrawal_builder_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalBuilderIndex
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.spec
abbrev argsList := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 17

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

-- Mainnet instructions (`words0`, 19 words)
@[reducible] private def im0  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc500#16 0
@[reducible] private def im1  : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16
@[reducible] private def im2  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def im3  : Arm64.Instr := .cbz .W64 false (.gpr 4#5) 0x30#64
@[reducible] private def im4  : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0xc508#16 0
@[reducible] private def im5  : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x29#16 16
@[reducible] private def im6  : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
@[reducible] private def im9  : Arm64.Instr := .bCond .CS 0x20#64
@[reducible] private def im14 : Arm64.Instr := .str .X64 (.gpr 3#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

-- Minimal instructions (`words1`, 13 words)
@[reducible] private def in0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x2980#64)
@[reducible] private def in1 : Arm64.Instr := .cbz .W64 false (.gpr 4#5) 0x20#64
@[reducible] private def in2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0x2988#64)
@[reducible] private def in5 : Arm64.Instr := .bCond .CS 0x18#64
@[reducible] private def in8 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 0#5) 0x2988#64)

-- Shared instructions
@[reducible] private def iLdrSweep : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 1#5) 0#64)
@[reducible] private def iAdds     : Arm64.Instr := .addSubShift .W64 .ADDS (.gpr 3#5) (.gpr 3#5) (.gpr 5#5) .LSL 0
@[reducible] private def iUdiv     : Arm64.Instr := .dataProc2 .W64 .UDIV (.gpr 5#5) (.gpr 3#5) (.gpr 4#5)
@[reducible] private def iMsub     : Arm64.Instr := .dataProc3 .W64 .MSUB (.gpr 3#5) (.gpr 5#5) (.gpr 4#5) (.gpr 3#5)
@[reducible] private def iRetMov (status : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) status 0
@[reducible] private def iRet      : Arm64.Instr := .ret (.gpr 30#5)

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .gloas, _⟩ => words0
  | ⟨none, .minimal, some .gloas, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 4 * (variantWords v).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private theorem variantWords_eq_presetWords {v : Variant} (hv : v ∈ variants)
    {p : Preset} (hp : v.preset = p) : variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

-- Mainnet decodes
private theorem dec_m0  : Arm64.decode words0[0]  = some im0 := by decide
private theorem dec_m1  : Arm64.decode words0[1]  = some im1 := by decide
private theorem dec_m2  : Arm64.decode words0[2]  = some im2 := by decide
private theorem dec_m3  : Arm64.decode words0[3]  = some im3 := by decide
private theorem dec_m4  : Arm64.decode words0[4]  = some im4 := by decide
private theorem dec_m5  : Arm64.decode words0[5]  = some im5 := by decide
private theorem dec_m6  : Arm64.decode words0[6]  = some im6 := by decide
private theorem dec_m7  : Arm64.decode words0[7]  = some iLdrSweep := by decide
private theorem dec_m8  : Arm64.decode words0[8]  = some iAdds := by decide
private theorem dec_m9  : Arm64.decode words0[9]  = some im9 := by decide
private theorem dec_m10 : Arm64.decode words0[10] = some iUdiv := by decide
private theorem dec_m11 : Arm64.decode words0[11] = some iMsub := by decide
private theorem dec_m12 : Arm64.decode words0[12] = some im4 := by decide
private theorem dec_m13 : Arm64.decode words0[13] = some im5 := by decide
private theorem dec_m14 : Arm64.decode words0[14] = some im14 := by decide
private theorem dec_m15 : Arm64.decode words0[15] = some (iRetMov 0#16) := by decide
private theorem dec_m16 : Arm64.decode words0[16] = some iRet := by decide
private theorem dec_m17 : Arm64.decode words0[17] = some (iRetMov 4#16) := by decide
private theorem dec_m18 : Arm64.decode words0[18] = some iRet := by decide

-- Minimal decodes
private theorem dec_n0  : Arm64.decode words1[0]  = some in0 := by decide
private theorem dec_n1  : Arm64.decode words1[1]  = some in1 := by decide
private theorem dec_n2  : Arm64.decode words1[2]  = some in2 := by decide
private theorem dec_n3  : Arm64.decode words1[3]  = some iLdrSweep := by decide
private theorem dec_n4  : Arm64.decode words1[4]  = some iAdds := by decide
private theorem dec_n5  : Arm64.decode words1[5]  = some in5 := by decide
private theorem dec_n6  : Arm64.decode words1[6]  = some iUdiv := by decide
private theorem dec_n7  : Arm64.decode words1[7]  = some iMsub := by decide
private theorem dec_n8  : Arm64.decode words1[8]  = some in8 := by decide
private theorem dec_n9  : Arm64.decode words1[9]  = some (iRetMov 0#16) := by decide
private theorem dec_n10 : Arm64.decode words1[10] = some iRet := by decide
private theorem dec_n11 : Arm64.decode words1[11] = some (iRetMov 4#16) := by decide
private theorem dec_n12 : Arm64.decode words1[12] = some iRet := by decide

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
    Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m a)]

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
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub')
      simp only [readLE, byteAt, h0]
      rw [show a + off + 1 = a + (off + 1) from by omega, hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem bv64_msub_udiv_eq_umod (x y : BitVec 64) (hy : y ≠ 0#64) :
    x - (x / y) * y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hy_lt : y.toNat < 2 ^ 64 := y.isLt
  have hy_pos : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h0 | hp
    · exfalso; apply hy; exact BitVec.eq_of_toNat_eq h0
    · exact hp
  have hdm : x.toNat / y.toNat * y.toNat + x.toNat % y.toNat = x.toNat := by
    have := Nat.div_add_mod x.toNat y.toNat
    rw [Nat.mul_comm] at this
    exact this
  have hmul_le : x.toNat / y.toNat * y.toNat ≤ x.toNat := by omega
  have hmul_lt : x.toNat / y.toNat * y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hmul_le hx_lt
  have hprod : ((x / y) * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt hmul_lt]
  have hmod_lt : x.toNat % y.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ hy_pos) (Nat.le_of_lt hy_lt)
  rw [BitVec.toNat_sub, hprod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
  omega

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem next_idx_offset_fits (p : Preset) :
    nextWithdrawalBuilderIndexOffset p + 8 ≤ beaconStateMinBytes p := by
  unfold beaconStateMinBytes; omega

private theorem fits_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := builders_count_offset_fits a.preset; omega

private theorem fits_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 := by
  unfold Fits at hfit ⊢; have := next_idx_offset_fits a.preset; omega

private theorem within_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_builders_count a hfit
  have hadd : addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + buildersCountOffset a.preset + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := builders_count_offset_fits a.preset; omega

private theorem within_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_next_idx a hfit
  have hadd : addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + nextWithdrawalBuilderIndexOffset a.preset + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalBuilderIndexOffset a.preset + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := next_idx_offset_fits a.preset; omega

private theorem within_sweep_count (a : Args) (hfit : Fits a.processed_builders_sweep_count 8)
    (j : Nat) (hj : j < 8) :
    Within a.processed_builders_sweep_count 8
      (addr a.processed_builders_sweep_count + BitVec.ofNat 64 j) := by
  have hadd : addr a.processed_builders_sweep_count + BitVec.ofNat 64 j =
      addr (a.processed_builders_sweep_count + j) :=
    addr_add_nat _ j (by unfold Fits at hfit; omega)
  rw [hadd]
  have hlt : a.processed_builders_sweep_count + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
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
    (_hProg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem)
    (hApart : ∀ p, spec.writable m a p → ¬image e p)
    (hSFit : Fits a.state (beaconStateMinBytes a.preset))
    (val : BitVec 64) :
    (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded
      (e.state.mem.write64 (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) val) := by
  unfold Arm64.Program.CodeLoaded at hLoaded ⊢
  obtain ⟨hal, hfit, hcells⟩ := hLoaded
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have hFitSlot := fits_next_idx a hSFit
  have hnotW : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8
      ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base + BitVec.ofNat 64 i) := by
    intro hw
    have hSlotW : spec.writable m a
        ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base + BitVec.ofNat 64 i) := by
      show Within a.state (beaconStateMinBytes a.preset) _
      unfold Within at hw ⊢
      have := next_idx_offset_fits a.preset
      omega
    apply hApart _ hSlotW
    change Within e.base.toNat e.textBytes _
    have hlen : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length =
        4 * (presetWords a.preset).size := by
      rw [ofWords_code_length, Array.length_toList]
    have hb : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).base = e.base := rfl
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

/-! ## Opaque Per-Instruction Step Lemmas -/

private theorem step_movz (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = imm.setWidth 64 ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVZ (.gpr rd) imm 0) s =
      (s.writeReg64 (.gpr rd) (imm.setWidth 64)).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, BitVec.shiftLeft_zero]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_movk16 (prog : Arm64.Program) (s : Arm64.State)
    (rd : BitVec 5) (hrd : rd ≠ 31#5) (imm : BitVec 16) :
    let s' := prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s
    let oldVal := s.readReg64 (.gpr rd)
    let newVal := (oldVal &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16)
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rd) = newVal ∧
    (∀ k : BitVec 5, k ≠ rd → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have heq : prog.evalInst (.moveWide .W64 .MOVK (.gpr rd) imm 16) s =
      (s.writeReg64 (.gpr rd)
        ((s.readReg64 (.gpr rd) &&& ~~~(0xffff#64 <<< 16)) ||| ((imm.setWidth 64) <<< 16))).advancePC := by
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.readReg]
  rw [heq]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrd _

private theorem step_ldr_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (hrt : rt ≠ 31#5)
    (ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_ldr_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (hrt : rt ≠ 31#5)
    (off ea : BitVec 64) (hea : s.readReg64 (.gpr rn) + off = ea)
    (hcan : s.mem.canRead ea 8 = true) :
    let s' := prog.evalInst (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr rt) = s.mem.read64 ea ∧
    (∀ k : BitVec 5, k ≠ rt → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.readSized,
    hcan, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.writeReg,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ hrt _

private theorem step_cbz (prog : Arm64.Program) (s : Arm64.State)
    (rt : BitVec 5) (off : BitVec 64) :
    let s' := prog.evalInst (.cbz .W64 false (.gpr rt) off) s
    s'.pc = (if s.readReg64 (.gpr rt) == 0#64 then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr rt) == 0#64) = true
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst (.cbz .W64 false (.gpr rt) off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_bcond_cs (prog : Arm64.Program) (s : Arm64.State) (off : BitVec 64) :
    let s' := prog.evalInst (.bCond .CS off) s
    s'.pc = (if s.pstate.c then s.pc + off else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst (.bCond .CS off) s = s.setPC (s.pc + off) := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have hcf : s.pstate.c = false := Bool.eq_false_iff.mpr hc
    have heq : prog.evalInst (.bCond .CS off) s = s.advancePC := by
      simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, ConditionHolds, hcf]
    rw [heq]; simp only [hcf, Bool.false_eq_true, reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_iAdds (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iAdds s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) + s.readReg64 (.gpr 5#5) ∧
    s'.pstate.c = decide (2 ^ 64 ≤ (s.readReg64 (.gpr 3#5)).toNat + (s.readReg64 (.gpr 5#5)).toNat) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change (s.writeReg64 (.gpr 3#5)
        (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 5#5) <<< 0) false).1).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same _ _ (by decide), BitVec.shiftLeft_zero, addWithCarry64_false_res]
  · change (AddWithCarry64 (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 5#5) <<< 0) false).2.c = _
    rw [BitVec.shiftLeft_zero, addWithCarry64_false_c]
  · intro k hk
    change (s.writeReg64 (.gpr 3#5) _).readReg64 (.gpr k) = _
    exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_iUdiv (prog : Arm64.Program) (s : Arm64.State)
    (hx4 : s.readReg64 (.gpr 4#5) ≠ 0#64) :
    let s' := prog.evalInst iUdiv s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 3#5) / s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hne : (s.readReg64 (.gpr 4#5) == 0#64) = false := beq_false_of_ne hx4
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc2,
    Arm64.State.readReg, Arm64.State.writeReg, hne, Bool.false_eq_true, ↓reduceIte,
    Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_iMsub (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iMsub s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) =
      s.readReg64 (.gpr 3#5) - s.readReg64 (.gpr 5#5) * s.readReg64 (.gpr 4#5) ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execDataProc3,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same _ _ (by decide) _

private theorem step_str_reg (prog : Arm64.Program) (s : Arm64.State)
    (rt rn rm : BitVec 5) (ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm) = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0) = (ea, none) := by
    dsimp only [evalAddrMode, extendVal]; rw [BitVec.shiftLeft_zero, hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_str_off (prog : Arm64.Program) (s : Arm64.State)
    (rt rn : BitVec 5) (off ea v : BitVec 64)
    (hea : s.readReg64 (.gpr rn) + off = ea)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hcan : s.mem.canWrite ea 8 = true) :
    let s' := prog.evalInst (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem.write64 ea v ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hmode : evalAddrMode s (.Offset (.gpr rn) off) = (ea, none) := by
    dsimp only [evalAddrMode]; rw [hea]
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, hmode, MemWidth.bytes, Arm64.Memory.writeSized,
    hcan, hrt, Bool.not_true, Bool.false_eq_true, ite_false, Arm64.State.advancePC,
    Arm64.State.setMem]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem step_ret (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst iRet s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.setPC]
  refine ⟨trivial, trivial, trivial, trivial, fun _ => rfl⟩

private theorem ret_tail_exec (e : Env) (words : Array (BitVec 32)) (idx : Nat) (status : BitVec 16)
    (hidx_lt : idx + 1 < words.size)
    (hdec0 : Arm64.decode (words[idx]'(by omega)) = some (iRetMov status))
    (hdec1 : Arm64.decode (words[idx + 1]'hidx_lt) = some iRet)
    (hProg : e.prog = Arm64.Program.ofWords e.base words.toList)
    (hMkEv : e.mkEvent = mkEv)
    (sMid : Arm64.State)
    (hMidRun : sMid.status = .Running)
    (hMidPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * idx))
    (hMidSp : sMid.sp = e.state.sp)
    (hMidX30 : sMid.readReg64 (argReg 30) = e.state.readReg64 (argReg 30))
    (hMidOther : ∀ k, 18 ≤ k → k ≤ 29 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hLoadedMid : (Arm64.Program.ofWords e.base words.toList).CodeLoaded sMid.mem) :
    ∃ tailEvs f,
      DWalk e.prog e.mkEvent 0 sMid f tailEvs ∧
      tailEvs.length = 2 ∧
      f.readReg64 (argReg 0) = status.setWidth 64 ∧
      f.mem = sMid.mem ∧
      Returned e f ∧
      (∀ ev ∈ tailEvs, ev.low = e.state.sp) ∧
      dataBytes e false tailEvs = [] ∧
      dataBytes e true tailEvs = [] ∧
      calls e tailEvs = [] := by
  have f0 : e.prog.fetchMem sMid.mem sMid.pc = some (iRetMov status) := by
    rw [hMidPc, hProg, fetch_word_at e.base words sMid.mem hLoadedMid ⟨idx, by omega⟩]
    exact hdec0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst (iRetMov status) sMid := ⟨_, rfl⟩
  have hst0 := step_movz e.prog sMid 0#5 (by decide) status
  rw [← hs1] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_x0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1_pc0, hMidPc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have hs1_run : s1.status = .Running := hs1_run0.trans hMidRun
  have hs1_sp : s1.sp = e.state.sp := hs1_sp0.trans hMidSp
  have f1 : e.prog.fetchMem s1.mem s1.pc = some iRet := by
    rw [hs1_mem, hs1_pc, hProg, fetch_word_at e.base words sMid.mem hLoadedMid ⟨idx + 1, hidx_lt⟩]
    exact hdec1
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst iRet s1 := ⟨_, rfl⟩
  have hst1 := step_ret e.prog s1
  rw [← hs2] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst1
  have hs1_x30 : s1.readReg64 (.gpr 30#5) = ret e := by
    rw [hs1_regs 30#5 (by decide)]; exact hMidX30
  have hs2_pc : s2.pc = ret e := hs2_pc0.trans hs1_x30
  have hs2_mem : s2.mem = sMid.mem := hs2_mem0.trans hs1_mem
  have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
  have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
  have hs2_x0 : s2.readReg64 (argReg 0) = status.setWidth 64 := by
    rw [show argReg 0 = .gpr 0#5 from rfl, hs2_regs 0#5]; exact hs1_x0
  have hWalk : DWalk e.prog e.mkEvent 0 sMid s2 [e.mkEvent (iRetMov status) sMid, e.mkEvent iRet s1] := by
    refine dwalk_flat_step hMidRun f0 (by simp [isReturn]) (by simp [isCall]) ?_
    rw [← hs1]
    exact dwalk_last_eq e.prog e.mkEvent hs1_run f1 rfl (by rw [← hs2]; exact hs2_run) hs2
  let ev0 := e.mkEvent (iRetMov status) sMid
  let ev1 := e.mkEvent iRet s1
  have hev0 : ev0 = ⟨sMid.pc, e.state.sp, [], none⟩ := by
    simp [ev0, hMkEv, mkEv, dataAccesses, callTarget, hMidSp]
  have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by
    simp [ev1, hMkEv, mkEv, dataAccesses, callTarget, hs1_sp]
  refine ⟨[ev0, ev1], s2, hWalk, rfl, hs2_x0, hs2_mem, ⟨hs2_pc, hs2_sp, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (0#5 : BitVec 5).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    dsimp only [argReg] at hMidOther ⊢
    rw [hs2_regs (BitVec.ofNat 5 k), hs1_regs (BitVec.ofNat 5 k) hk0]
    exact hMidOther k (by omega) hk2
  · dsimp only [argReg] at hMidOther ⊢
    rw [hs2_regs 18#5, hs1_regs 18#5 (by decide)]
    exact hMidOther 18 (by omega) (by omega)
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · rw [hev0]
    · rw [hev1]
  · simp [dataBytes, hev0, hev1]
  · simp [dataBytes, hev0, hev1]
  · exact calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · rw [hev0]
      · rw [hev1]

private theorem guarantees_stack_of_eq {e : Env} {f : Arm64.State} {evs : List Event}
    (h : stackUse e evs = 0) : (project e f evs).stack ≤ 0 := by
  change stackUse e evs ≤ 0; rw [h]; exact Nat.zero_le _

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (hvMatch : VariantMatch e a.preset) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        (if buildersCount m a = 0 then
          ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e)
        else
          (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e)) ∧
      (project e f evs).writes =
        (if buildersCount m a = 0 ∨ 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a then []
        else
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e)) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps =
        (if buildersCount m a = 0 then
          match a.preset with | .mainnet => 6 | .minimal => 4
        else if 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a then
          match a.preset with | .mainnet => 12 | .minimal => 8
        else
          match a.preset with | .mainnet => 17 | .minimal => 11) := by
  rcases hent with ⟨_hSal, hSFit, _hCal, hCFit, _hApart⟩
  rcases hvMatch with ⟨v, hv, hpv, hProg, hText, hMkEv, hOff⟩
  have hVW := variantWords_eq_presetWords hv hpv
  rw [hVW] at hProg hText
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hadm.loaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    have h := hadm.argRegs 0 (by simp [argsList, UpdateNextWithdrawalBuilderIndex.argsList])
    simpa [argsList, UpdateNextWithdrawalBuilderIndex.argsList, argReg, addr] using h
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
    have h := hadm.argRegs 1 (by simp [argsList, UpdateNextWithdrawalBuilderIndex.argsList])
    simpa [argsList, UpdateNextWithdrawalBuilderIndex.argsList, argReg, addr] using h
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hOff]
  have hRun0 : e.state.status = .Running := hadm.running
  have hCanR_cnt : e.state.mem.canRead (addr (a.state + buildersCountOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem _ fun j hj =>
      hadm.readPerm _ (Or.inl (within_builders_count a hSFit j hj))
  have hCanR_next : e.state.mem.canRead (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem _ fun j hj =>
      hadm.readPerm _ (Or.inl (within_next_idx a hSFit j hj))
  have hCanR_sweep : e.state.mem.canRead (addr a.processed_builders_sweep_count) 8 = true :=
    canRead8_of_canRead1 e.state.mem _ fun j hj =>
      hadm.readPerm _ (Or.inr (within_sweep_count a hCFit j hj))
  have hCanW_next : e.state.mem.canWrite (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem _ fun j hj =>
      (hadm.writePerm _ (within_next_idx a hSFit j hj)).2
  let cntNat := buildersCount m a
  let cntVal : BitVec 64 := BitVec.ofNat 64 cntNat
  have hcnt_read64 : e.state.mem.read64 (addr (a.state + buildersCountOffset a.preset)) = cntVal :=
    read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.state + buildersCountOffset a.preset)
  let curIdxNat := nextBuilderIndex m a
  let curIdxVal : BitVec 64 := BitVec.ofNat 64 curIdxNat
  have hcur_read64 : e.state.mem.read64 (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) = curIdxVal :=
    read64_eq_ofNat_u64At e.state.mem m hadm.memory (a.state + nextWithdrawalBuilderIndexOffset a.preset)
  let sweepNat := sweepCount m a
  let sweepVal : BitVec 64 := BitVec.ofNat 64 sweepNat
  have hsweep_read64 : e.state.mem.read64 (addr a.processed_builders_sweep_count) = sweepVal :=
    read64_eq_ofNat_u64At e.state.mem m hadm.memory a.processed_builders_sweep_count
  have hcnt_isZero : (cntVal == 0#64) = decide (buildersCount m a = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      have hlt : cntNat < 2 ^ 64 := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _
      simpa [cntVal, cntNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using ht
    · intro h; simp [cntVal, cntNat, h]
  have hcnt_toNat : cntVal.toNat = buildersCount m a := by
    dsimp only [cntVal, cntNat, buildersCount]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _)]
  have hcur_toNat : curIdxVal.toNat = nextBuilderIndex m a := by
    dsimp only [curIdxVal, curIdxNat, nextBuilderIndex]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _)]
  have hsweep_toNat : sweepVal.toNat = sweepCount m a := by
    dsimp only [sweepVal, sweepNat, sweepCount]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Reference.UpdateNextWithdrawalBuilderIndex.u64At_lt m _)]
  cases hPre : a.preset
  · -- Case 1: Mainnet (words0, 19 words)
    have hLoadedM : (Arm64.Program.ofWords e.base (presetWords .mainnet).toList).CodeLoaded e.state.mem := by
      rw [← hPre]; exact hLoaded
    have hProgM : e.prog = Arm64.Program.ofWords e.base (presetWords .mainnet).toList := by
      rw [← hPre]; exact hProg
    have hCanR_cntM : e.state.mem.canRead (addr (a.state + 0x29c500)) 8 = true := by
      simpa [buildersCountOffset, buildersOffset, hPre] using hCanR_cnt
    have hcnt_read64M : e.state.mem.read64 (addr (a.state + 0x29c500)) = cntVal := by
      simpa [buildersCountOffset, buildersOffset, hPre] using hcnt_read64
    have hCanR_nextM : e.state.mem.canRead (addr (a.state + 0x29c508)) 8 = true := by
      simpa [nextWithdrawalBuilderIndexOffset, hPre] using hCanR_next
    have hcur_read64M : e.state.mem.read64 (addr (a.state + 0x29c508)) = curIdxVal := by
      simpa [nextWithdrawalBuilderIndexOffset, hPre] using hcur_read64
    have hCanW_nextM : e.state.mem.canWrite (addr (a.state + 0x29c508)) 8 = true := by
      simpa [nextWithdrawalBuilderIndexOffset, hPre] using hCanW_next
    -- Step 0: mov x16, #0xc500
    have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some im0 := by
      rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProgM,
        fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨0, by decide⟩]
      exact dec_m0
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst im0 e.state := ⟨_, rfl⟩
    have hst0 := step_movz e.prog e.state 16#5 (by decide) 0xc500#16
    rw [← hs1] at hst0
    obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_x16_0, hs1_regs⟩ := hst0
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by
      rw [hs1_pc0, hPc0, BitVec.add_assoc]; rfl
    have hs1_run : s1.status = .Running := hs1_run0.trans hRun0
    have hs1_sp : s1.sp = e.state.sp := hs1_sp0.trans rfl
    have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by rw [hs1_regs 0#5 (by decide), hX0]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
      rw [hs1_regs 1#5 (by decide), hX1]
    -- Step 1: movk x16, #0x29, lsl #16
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some im1 := by
      rw [hs1_mem, hs1_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨1, by decide⟩]
      exact dec_m1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst im1 s1 := ⟨_, rfl⟩
    have hst1 := step_movk16 e.prog s1 16#5 (by decide) 0x29#16
    rw [← hs2] at hst1
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x16_0, hs2_regs⟩ := hst1
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
    have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
    have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
    have hs2_x16 : s2.readReg64 (.gpr 16#5) = 0x29c500#64 := by
      rw [hs2_x16_0, hs1_x16_0]; decide
    have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by rw [hs2_regs 0#5 (by decide), hs1_x0]
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
      rw [hs2_regs 1#5 (by decide), hs1_x1]
    -- Step 2: ldr x4, [x0, x16]
    have hf2 : e.prog.fetchMem s2.mem s2.pc = some im2 := by
      rw [hs2_mem, hs2_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨2, by decide⟩]
      exact dec_m2
    have hsum2 : s2.readReg64 (.gpr 0#5) + s2.readReg64 (.gpr 16#5) = addr (a.state + 0x29c500) := by
      have hfc := fits_builders_count a hSFit; rw [hPre] at hfc; simp only [Fits, buildersCountOffset, buildersOffset] at hfc
      rw [hs2_x0, hs2_x16]
      exact addr_add_nat a.state 0x29c500 (by omega)
    obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst im2 s2 := ⟨_, rfl⟩
    have hst2 := step_ldr_reg e.prog s2 4#5 0#5 16#5 (by decide)
      (addr (a.state + 0x29c500)) hsum2 (by rw [hs2_mem]; exact hCanR_cntM)
    rw [← hs3] at hst2
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x4_0, hs3_regs⟩ := hst2
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.state.mem := hs3_mem0.trans hs2_mem
    have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
    have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = cntVal := by rw [hs3_x4_0, hs2_mem, hcnt_read64M]
    have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by rw [hs3_regs 0#5 (by decide), hs2_x0]
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
      rw [hs3_regs 1#5 (by decide), hs2_x1]
    have hs3_x30 : s3.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
      dsimp only [argReg] at *
      rw [hs3_regs 30#5 (by decide), hs2_regs 30#5 (by decide), hs1_regs 30#5 (by decide)]
    have hs3_oth : ∀ k, 18 ≤ k → k ≤ 29 → s3.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (4#5 : BitVec 5).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      change s3.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
      rw [hs3_regs _ hk4, hs2_regs _ hk16, hs1_regs _ hk16]
    -- Step 3: cbz x4, +0x30
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some im3 := by
      rw [hs3_mem, hs3_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨3, by decide⟩]
      exact dec_m3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst im3 s3 := ⟨_, rfl⟩
    have hst3 := step_cbz e.prog s3 4#5 0x30#64
    rw [← hs4] at hst3
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst3
    let ev0 := e.mkEvent im0 e.state
    let ev1 := e.mkEvent im1 s1
    let ev2 := e.mkEvent im2 s2
    let ev3 := e.mkEvent im3 s3
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [], none⟩ := by simp [ev0, hMkEv, mkEv, dataAccesses, callTarget]
    have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by simp [ev1, hMkEv, mkEv, dataAccesses, callTarget, hs1_sp]
    have hev2 : ev2 = ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + 0x29c500), 8⟩], none⟩ := by
      simp [ev2, hMkEv, mkEv, dataAccesses, evalAddrMode, extendVal, hsum2, callTarget, hs2_sp]
    have hev3 : ev3 = ⟨s3.pc, e.state.sp, [], none⟩ := by simp [ev3, hMkEv, mkEv, dataAccesses, callTarget, hs3_sp]
    by_cases hZero : buildersCount m a = 0
    · -- Mainnet branch 1: builders.count = 0 -> cbz taken to word 15
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 15) := by
        simp only [hs4_pc0, hs3_x4, hcnt_isZero, decide_eq_true hZero, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
      have hs4_x30 : s4.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at *
        rw [hs4_regs 30#5, hs3_x30]
      have hs4_oth : ∀ k, 18 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2; dsimp only [argReg] at *; rw [hs4_regs (BitVec.ofNat 5 k)]; exact hs3_oth k hk1 hk2
      obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
          hTailRd, hTailWr, hTailCalls⟩ :=
        ret_tail_exec e (words0) 15 0#16 (by decide) dec_m15
          dec_m16 hProgM hMkEv s4 hs4_run hs4_pc hs4_sp hs4_x30 hs4_oth
          (hs4_mem ▸ hLoadedM)
      let allEvs := [ev0, ev1, ev2, ev3] ++ tailEvs
      have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
        refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
        refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
        refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
        refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
        exact hTailWalk
      have hreads_eq : (project e f allEvs).reads =
          ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j).filter
            (pubFilter e) := by
        change dataBytes e false ([ev0, ev1, ev2, ev3] ++ tailEvs) = _
        rw [dataBytes_append, hTailRd, List.append_nil]
        simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hPre, buildersCountOffset, buildersOffset]; try rfl
      have hwrites_eq : (project e f allEvs).writes = [] := by
        change dataBytes e true ([ev0, ev1, ev2, ev3] ++ tailEvs) = []
        rw [dataBytes_append, hTailWr, List.append_nil]
        simp [dataBytes, hev0, hev1, hev2, hev3]; try rfl
      have hcalls_eq : (project e f allEvs).calls = [] := by
        change calls e ([ev0, ev1, ev2, ev3] ++ tailEvs) = []
        rw [calls_append, hTailCalls, List.append_nil]
        exact calls_eq_nil_of_all e _ fun ev hev => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl <;> first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3]
      have hMemF : f.mem = e.state.mem := hTailMem.trans hs4_mem
      refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hcalls_eq, rfl, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hexp := expectedNextWithdrawalBuilderIndex_zero hZero
          dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
          rw [hexp]
          refine ⟨?_, ?_, ?_⟩
          · simp [Status.OK, project, hTailX0]
          · refine ⟨UpdateNextWithdrawalBuilderIndex.u64At_lt m _, ?_⟩
            change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalBuilderIndexOffset a.preset) =
              nextBuilderIndex m a
            rw [hMemF]
            exact u64At_eq_of_agree _ m _ (fun j _ => hadm.memory _)
          · intro i _ _; change f.mem.read8 _ = m _; rw [hMemF, hadm.memory]
        · intro p hp; rw [hwrites_eq] at hp; cases hp
        · intro p hp
          rw [hreads_eq, List.mem_filter] at hp
          rcases hp with ⟨hp, _⟩
          simp only [List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
        · intro p _ _ _; change f.mem.read8 p = m p; rw [hMemF, hadm.memory]
        · intro hst _; exact absurd (by simp [project, hTailX0] : (project e f allEvs).status = 0) hst
        · intro _; rfl
        · intro c hc; rw [hcalls_eq] at hc; cases hc
        · have hStack0 : stackUse e allEvs = 0 := stackUse_eq_zero_of_sp e allEvs (fun ev hev => by
            simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (rfl | rfl | rfl | rfl) | hev
            · rw [hev0]
            · rw [hev1]
            · rw [hev2]
            · rw [hev3]
            · exact hTailSp ev hev)
          exact guarantees_stack_of_eq hStack0
        · exact show allEvs.length ≤ 17 from by simp [allEvs, hTailLen]
        · rfl
      · simp [hZero, hPre, hreads_eq]
      · simp [hZero, hwrites_eq]
      · simp [project, hZero, allEvs, hTailLen]
    · -- Mainnet branch 2: builders.count > 0 -> cbz fallthrough
      have hPos : 0 < buildersCount m a := Nat.pos_of_ne_zero hZero
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
        simp only [hs4_pc0, hs3_x4, hcnt_isZero, decide_eq_false hZero, Bool.false_eq_true, ↓reduceIte, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
      have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by rw [hs4_regs 0#5, hs3_x0]
      have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by rw [hs4_regs 1#5, hs3_x1]
      have hs4_x4 : s4.readReg64 (.gpr 4#5) = cntVal := by rw [hs4_regs 4#5, hs3_x4]
      have hs4_x30 : s4.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at *
        rw [hs4_regs 30#5, hs3_x30]
      have hs4_oth : ∀ k, 18 ≤ k → k ≤ 29 → s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2; dsimp only [argReg] at *; rw [hs4_regs (BitVec.ofNat 5 k)]; exact hs3_oth k hk1 hk2
      -- Step 4: mov x16, #0xc508
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some im4 := by
        rw [hs4_mem, hs4_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨4, by decide⟩]
        exact dec_m4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst im4 s4 := ⟨_, rfl⟩
      have hst4 := step_movz e.prog s4 16#5 (by decide) 0xc508#16
      rw [← hs5] at hst4
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x16_0, hs5_regs⟩ := hst4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; rfl
      have hs5_mem : s5.mem = e.state.mem := hs5_mem0.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
      -- Step 5: movk x16, #0x29, lsl #16
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some im5 := by
        rw [hs5_mem, hs5_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨5, by decide⟩]
        exact dec_m5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst im5 s5 := ⟨_, rfl⟩
      have hst5 := step_movk16 e.prog s5 16#5 (by decide) 0x29#16
      rw [← hs6] at hst5
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_x16_0, hs6_regs⟩ := hst5
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; rfl
      have hs6_mem : s6.mem = e.state.mem := hs6_mem0.trans hs5_mem
      have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
      have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
      have hs6_x16 : s6.readReg64 (.gpr 16#5) = 0x29c508#64 := by
        rw [hs6_x16_0, hs5_x16_0]; decide
      have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by
        rw [hs6_regs 0#5 (by decide), hs5_regs 0#5 (by decide), hs4_x0]
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
        rw [hs6_regs 1#5 (by decide), hs5_regs 1#5 (by decide), hs4_x1]
      have hs6_x4 : s6.readReg64 (.gpr 4#5) = cntVal := by
        rw [hs6_regs 4#5 (by decide), hs5_regs 4#5 (by decide), hs4_x4]
      -- Step 6: ldr x3, [x0, x16]
      have hf6 : e.prog.fetchMem s6.mem s6.pc = some im6 := by
        rw [hs6_mem, hs6_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨6, by decide⟩]
        exact dec_m6
      have hsum6 : s6.readReg64 (.gpr 0#5) + s6.readReg64 (.gpr 16#5) = addr (a.state + 0x29c508) := by
        have hfn := fits_next_idx a hSFit; rw [hPre] at hfn; simp only [Fits, nextWithdrawalBuilderIndexOffset] at hfn
        rw [hs6_x0, hs6_x16]
        exact addr_add_nat a.state 0x29c508 (by omega)
      obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst im6 s6 := ⟨_, rfl⟩
      have hst6 := step_ldr_reg e.prog s6 3#5 0#5 16#5 (by decide)
        (addr (a.state + 0x29c508)) hsum6 (by rw [hs6_mem]; exact hCanR_nextM)
      rw [← hs7] at hst6
      obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x3_0, hs7_regs⟩ := hst6
      have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; rfl
      have hs7_mem : s7.mem = e.state.mem := hs7_mem0.trans hs6_mem
      have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
      have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
      have hs7_x3 : s7.readReg64 (.gpr 3#5) = curIdxVal := by rw [hs7_x3_0, hs6_mem, hcur_read64M]
      have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by rw [hs7_regs 0#5 (by decide), hs6_x0]
      have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
        rw [hs7_regs 1#5 (by decide), hs6_x1]
      have hs7_x4 : s7.readReg64 (.gpr 4#5) = cntVal := by rw [hs7_regs 4#5 (by decide), hs6_x4]
      -- Step 7: ldr x5, [x1]
      have hf7 : e.prog.fetchMem s7.mem s7.pc = some iLdrSweep := by
        rw [hs7_mem, hs7_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨7, by decide⟩]
        exact dec_m7
      have hsum7 : s7.readReg64 (.gpr 1#5) + 0#64 = addr a.processed_builders_sweep_count := by
        rw [hs7_x1, BitVec.add_zero]
      obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iLdrSweep s7 := ⟨_, rfl⟩
      have hst7 := step_ldr_off e.prog s7 5#5 1#5 (by decide) 0#64
        (addr a.processed_builders_sweep_count) hsum7 (by rw [hs7_mem]; exact hCanR_sweep)
      rw [← hs8] at hst7
      obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x5_0, hs8_regs⟩ := hst7
      have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; rfl
      have hs8_mem : s8.mem = e.state.mem := hs8_mem0.trans hs7_mem
      have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
      have hs8_sp : s8.sp = e.state.sp := hs8_sp0.trans hs7_sp
      have hs8_x5 : s8.readReg64 (.gpr 5#5) = sweepVal := by rw [hs8_x5_0, hs7_mem, hsweep_read64]
      have hs8_x3 : s8.readReg64 (.gpr 3#5) = curIdxVal := by rw [hs8_regs 3#5 (by decide), hs7_x3]
      have hs8_x4 : s8.readReg64 (.gpr 4#5) = cntVal := by rw [hs8_regs 4#5 (by decide), hs7_x4]
      have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by rw [hs8_regs 0#5 (by decide), hs7_x0]
      -- Step 8: adds x3, x3, x5
      have hf8 : e.prog.fetchMem s8.mem s8.pc = some iAdds := by
        rw [hs8_mem, hs8_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨8, by decide⟩]
        exact dec_m8
      obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst iAdds s8 := ⟨_, rfl⟩
      have hst8 := step_iAdds e.prog s8
      rw [← hs9] at hst8
      obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_x3_0, hs9_c0, hs9_regs⟩ := hst8
      have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; rfl
      have hs9_mem : s9.mem = e.state.mem := hs9_mem0.trans hs8_mem
      have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
      have hs9_sp : s9.sp = e.state.sp := hs9_sp0.trans hs8_sp
      have hs9_x3 : s9.readReg64 (.gpr 3#5) = curIdxVal + sweepVal := by rw [hs9_x3_0, hs8_x3, hs8_x5]
      have hs9_c : s9.pstate.c = decide (2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a) := by
        rw [hs9_c0, hs8_x3, hs8_x5, hcur_toNat, hsweep_toNat]
      have hs9_x4 : s9.readReg64 (.gpr 4#5) = cntVal := by rw [hs9_regs 4#5 (by decide), hs8_x4]
      have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.state := by rw [hs9_regs 0#5 (by decide), hs8_x0]
      have hs9_x30 : s9.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at *
        rw [hs9_regs 30#5 (by decide), hs8_regs 30#5 (by decide), hs7_regs 30#5 (by decide),
          hs6_regs 30#5 (by decide), hs5_regs 30#5 (by decide)]
        exact hs4_x30
      have hs9_oth : ∀ k, 18 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs9_regs _ hk3, hs8_regs _ hk5, hs7_regs _ hk3, hs6_regs _ hk16, hs5_regs _ hk16]
        exact hs4_oth k hk1 hk2
      -- Step 9: b.hs +0x20
      have hf9 : e.prog.fetchMem s9.mem s9.pc = some im9 := by
        rw [hs9_mem, hs9_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨9, by decide⟩]
        exact dec_m9
      obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst im9 s9 := ⟨_, rfl⟩
      have hst9 := step_bcond_cs e.prog s9 0x20#64
      rw [← hs10] at hst9
      obtain ⟨hs10_pc0, hs10_mem0, hs10_run0, hs10_sp0, hs10_regs⟩ := hst9
      let ev4 := e.mkEvent im4 s4
      let ev5 := e.mkEvent im5 s5
      let ev6 := e.mkEvent im6 s6
      let ev7 := e.mkEvent iLdrSweep s7
      let ev8 := e.mkEvent iAdds s8
      let ev9 := e.mkEvent im9 s9
      have hev4 : ev4 = ⟨s4.pc, e.state.sp, [], none⟩ := by simp [ev4, hMkEv, mkEv, dataAccesses, callTarget, hs4_sp]
      have hev5 : ev5 = ⟨s5.pc, e.state.sp, [], none⟩ := by simp [ev5, hMkEv, mkEv, dataAccesses, callTarget, hs5_sp]
      have hev6 : ev6 = ⟨s6.pc, e.state.sp, [⟨false, addr (a.state + 0x29c508), 8⟩], none⟩ := by
        simp [ev6, hMkEv, mkEv, dataAccesses, evalAddrMode, extendVal, hsum6, callTarget, hs6_sp]
      have hev7 : ev7 = ⟨s7.pc, e.state.sp, [⟨false, addr a.processed_builders_sweep_count, 8⟩], none⟩ := by
        simp [ev7, hMkEv, mkEv, dataAccesses, evalAddrMode, hsum7, callTarget, hs7_sp]
      have hev8 : ev8 = ⟨s8.pc, e.state.sp, [], none⟩ := by simp [ev8, hMkEv, mkEv, dataAccesses, callTarget, hs8_sp]
      have hev9 : ev9 = ⟨s9.pc, e.state.sp, [], none⟩ := by simp [ev9, hMkEv, mkEv, dataAccesses, callTarget, hs9_sp]
      by_cases hOv : 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a
      · -- Mainnet branch 2a: overflow -> b.hs taken to word 17
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 17) := by
          simp only [hs10_pc0, hs9_c, decide_eq_true hOv, ↓reduceIte, hs9_pc, BitVec.add_assoc]; rfl
        have hs10_mem : s10.mem = e.state.mem := hs10_mem0.trans hs9_mem
        have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
        have hs10_sp : s10.sp = e.state.sp := hs10_sp0.trans hs9_sp
        have hs10_x30 : s10.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at *
          rw [hs10_regs 30#5, hs9_x30]
        have hs10_oth : ∀ k, 18 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2; dsimp only [argReg] at *; rw [hs10_regs (BitVec.ofNat 5 k)]; exact hs9_oth k hk1 hk2
        obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
            hTailRd, hTailWr, hTailCalls⟩ :=
          ret_tail_exec e (words0) 17 4#16 (by decide) dec_m17
          dec_m18 hProgM hMkEv s10 hs10_run hs10_pc hs10_sp hs10_x30 hs10_oth
          (hs10_mem ▸ hLoadedM)
        let allEvs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9] ++ tailEvs
        have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
          refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
          refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
          refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
          refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
          refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7]
          refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_; rw [← hs8]
          refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_; rw [← hs9]
          refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_; rw [← hs10]
          exact hTailWalk
        have hreads_eq : (project e f allEvs).reads =
            (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          change dataBytes e false ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9] ++ tailEvs) = _
          rw [dataBytes_append, hTailRd, List.append_nil]
          simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
            hPre, buildersCountOffset, buildersOffset, nextWithdrawalBuilderIndexOffset, List.append_assoc]; try rfl
        have hwrites_eq : (project e f allEvs).writes = [] := by
          change dataBytes e true ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9] ++ tailEvs) = []
          rw [dataBytes_append, hTailWr, List.append_nil]
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9]; try rfl
        have hcalls_eq : (project e f allEvs).calls = [] := by
          change calls e ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9] ++ tailEvs) = []
          rw [calls_append, hTailCalls, List.append_nil]
          exact calls_eq_nil_of_all e _ fun ev hev => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] |
                      rw [hev5] | rw [hev6] | rw [hev7] | rw [hev8] | rw [hev9]
        have hMemF : f.mem = e.state.mem := hTailMem.trans hs10_mem
        refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hcalls_eq, rfl, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hexp := expectedNextWithdrawalBuilderIndex_overflow hPos hOv
            dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
            rw [hexp]
            refine ⟨?_, ?_⟩
            · simp [Status.INVALID_OVERFLOW, project, hTailX0]
            · intro i _; change f.mem.read8 _ = m _; rw [hMemF, hadm.memory]
          · intro p hp; rw [hwrites_eq] at hp; cases hp
          · intro p hp
            rw [hreads_eq, List.mem_filter] at hp
            rcases hp with ⟨hp, _⟩
            simp only [List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
            · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
            · exact Or.inl (Or.inr (within_sweep_count a hCFit j hj))
          · intro p _ _ _; change f.mem.read8 p = m p; rw [hMemF, hadm.memory]
          · intro _ _ _; change f.mem.read8 _ = m _; rw [hMemF, hadm.memory]
          · intro _; rfl
          · intro c hc; rw [hcalls_eq] at hc; cases hc
          · have hStack0 : stackUse e allEvs = 0 := stackUse_eq_zero_of_sp e allEvs (fun ev hev => by
              simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
              · rw [hev0]
              · rw [hev1]
              · rw [hev2]
              · rw [hev3]
              · rw [hev4]
              · rw [hev5]
              · rw [hev6]
              · rw [hev7]
              · rw [hev8]
              · rw [hev9]
              · exact hTailSp ev hev)
            exact guarantees_stack_of_eq hStack0
          · exact show allEvs.length ≤ 17 from by simp [allEvs, hTailLen]
          · rfl
        · simp [hZero, hPre, hreads_eq]
        · simp [hZero, hOv, hwrites_eq]
        · simp [project, hZero, hOv, allEvs, hTailLen]
      · -- Mainnet branch 2b: no overflow -> b.hs fallthrough -> udiv, msub, movz, movk, str -> ret 0
        have hNoOv : nextBuilderIndex m a + sweepCount m a < 2 ^ 64 := Nat.lt_of_not_le hOv
        have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
          simp only [hs10_pc0, hs9_c, decide_eq_false hOv, Bool.false_eq_true, ↓reduceIte, hs9_pc, BitVec.add_assoc]; rfl
        have hs10_mem : s10.mem = e.state.mem := hs10_mem0.trans hs9_mem
        have hs10_run : s10.status = .Running := hs10_run0.trans hs9_run
        have hs10_sp : s10.sp = e.state.sp := hs10_sp0.trans hs9_sp
        have hs10_x3 : s10.readReg64 (.gpr 3#5) = curIdxVal + sweepVal := by rw [hs10_regs 3#5, hs9_x3]
        have hs10_x4 : s10.readReg64 (.gpr 4#5) = cntVal := by rw [hs10_regs 4#5, hs9_x4]
        have hs10_x0 : s10.readReg64 (.gpr 0#5) = addr a.state := by rw [hs10_regs 0#5, hs9_x0]
        have hs10_x30 : s10.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at *
          rw [hs10_regs 30#5, hs9_x30]
        have hs10_oth : ∀ k, 18 ≤ k → k ≤ 29 → s10.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2; dsimp only [argReg] at *; rw [hs10_regs (BitVec.ofNat 5 k)]; exact hs9_oth k hk1 hk2
        -- Step 10: udiv x5, x3, x4
        have hf10 : e.prog.fetchMem s10.mem s10.pc = some iUdiv := by
          rw [hs10_mem, hs10_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨10, by decide⟩]
          exact dec_m10
        have hx4_nz : s10.readReg64 (.gpr 4#5) ≠ 0#64 := by
          rw [hs10_x4]; intro h0; apply hZero
          have := congrArg BitVec.toNat h0; simpa [hcnt_toNat] using this
        obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst iUdiv s10 := ⟨_, rfl⟩
        have hst10 := step_iUdiv e.prog s10 hx4_nz
        rw [← hs11] at hst10
        obtain ⟨hs11_pc0, hs11_mem0, hs11_run0, hs11_sp0, hs11_x5_0, hs11_regs⟩ := hst10
        have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 (4 * 11) := by rw [hs11_pc0, hs10_pc, BitVec.add_assoc]; rfl
        have hs11_mem : s11.mem = e.state.mem := hs11_mem0.trans hs10_mem
        have hs11_run : s11.status = .Running := hs11_run0.trans hs10_run
        have hs11_sp : s11.sp = e.state.sp := hs11_sp0.trans hs10_sp
        have hs11_x3 : s11.readReg64 (.gpr 3#5) = curIdxVal + sweepVal := by rw [hs11_regs 3#5 (by decide), hs10_x3]
        have hs11_x4 : s11.readReg64 (.gpr 4#5) = cntVal := by rw [hs11_regs 4#5 (by decide), hs10_x4]
        have hs11_x0 : s11.readReg64 (.gpr 0#5) = addr a.state := by rw [hs11_regs 0#5 (by decide), hs10_x0]
        -- Step 11: msub x3, x5, x4, x3
        have hf11 : e.prog.fetchMem s11.mem s11.pc = some iMsub := by
          rw [hs11_mem, hs11_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨11, by decide⟩]
          exact dec_m11
        obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst iMsub s11 := ⟨_, rfl⟩
        have hst11 := step_iMsub e.prog s11
        rw [← hs12] at hst11
        obtain ⟨hs12_pc0, hs12_mem0, hs12_run0, hs12_sp0, hs12_x3_0, hs12_regs⟩ := hst11
        have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 (4 * 12) := by rw [hs12_pc0, hs11_pc, BitVec.add_assoc]; rfl
        have hs12_mem : s12.mem = e.state.mem := hs12_mem0.trans hs11_mem
        have hs12_run : s12.status = .Running := hs12_run0.trans hs11_run
        have hs12_sp : s12.sp = e.state.sp := hs12_sp0.trans hs11_sp
        let newIdxNat := (nextBuilderIndex m a + sweepCount m a) % buildersCount m a
        let newIdxVal : BitVec 64 := BitVec.ofNat 64 newIdxNat
        have hSumToNat : (curIdxVal + sweepVal).toNat = nextBuilderIndex m a + sweepCount m a := by
          rw [BitVec.toNat_add, hcur_toNat, hsweep_toNat, Nat.mod_eq_of_lt hNoOv]
        have hs12_x3 : s12.readReg64 (.gpr 3#5) = newIdxVal := by
          rw [hs12_x3_0, hs11_x5_0, hs11_x3, hs11_x4, hs10_x3, hs10_x4, bv64_msub_udiv_eq_umod _ _ (hs10_x4 ▸ hx4_nz),
            hSumToNat, hcnt_toNat]
        have hs12_x0 : s12.readReg64 (.gpr 0#5) = addr a.state := by rw [hs12_regs 0#5 (by decide), hs11_x0]
        -- Step 12: mov x16, #0xc508
        have hf12 : e.prog.fetchMem s12.mem s12.pc = some im4 := by
          rw [hs12_mem, hs12_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨12, by decide⟩]
          exact dec_m12
        obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst im4 s12 := ⟨_, rfl⟩
        have hst12 := step_movz e.prog s12 16#5 (by decide) 0xc508#16
        rw [← hs13] at hst12
        obtain ⟨hs13_pc0, hs13_mem0, hs13_run0, hs13_sp0, hs13_x16_0, hs13_regs⟩ := hst12
        have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 (4 * 13) := by rw [hs13_pc0, hs12_pc, BitVec.add_assoc]; rfl
        have hs13_mem : s13.mem = e.state.mem := hs13_mem0.trans hs12_mem
        have hs13_run : s13.status = .Running := hs13_run0.trans hs12_run
        have hs13_sp : s13.sp = e.state.sp := hs13_sp0.trans hs12_sp
        -- Step 13: movk x16, #0x29, lsl #16
        have hf13 : e.prog.fetchMem s13.mem s13.pc = some im5 := by
          rw [hs13_mem, hs13_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨13, by decide⟩]
          exact dec_m13
        obtain ⟨s14, hs14⟩ : ∃ s14, s14 = e.prog.evalInst im5 s13 := ⟨_, rfl⟩
        have hst13 := step_movk16 e.prog s13 16#5 (by decide) 0x29#16
        rw [← hs14] at hst13
        obtain ⟨hs14_pc0, hs14_mem0, hs14_run0, hs14_sp0, hs14_x16_0, hs14_regs⟩ := hst13
        have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 (4 * 14) := by rw [hs14_pc0, hs13_pc, BitVec.add_assoc]; rfl
        have hs14_mem : s14.mem = e.state.mem := hs14_mem0.trans hs13_mem
        have hs14_run : s14.status = .Running := hs14_run0.trans hs13_run
        have hs14_sp : s14.sp = e.state.sp := hs14_sp0.trans hs13_sp
        have hs14_x16 : s14.readReg64 (.gpr 16#5) = 0x29c508#64 := by rw [hs14_x16_0, hs13_x16_0]; decide
        have hs14_x0 : s14.readReg64 (.gpr 0#5) = addr a.state := by
          rw [hs14_regs 0#5 (by decide), hs13_regs 0#5 (by decide), hs12_x0]
        have hs14_x3 : s14.readReg64 (.gpr 3#5) = newIdxVal := by
          rw [hs14_regs 3#5 (by decide), hs13_regs 3#5 (by decide), hs12_x3]
        -- Step 14: str x3, [x0, x16]
        have hf14 : e.prog.fetchMem s14.mem s14.pc = some im14 := by
          rw [hs14_mem, hs14_pc, hProgM, fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨14, by decide⟩]
          exact dec_m14
        have hsum14 : s14.readReg64 (.gpr 0#5) + s14.readReg64 (.gpr 16#5) = addr (a.state + 0x29c508) := by
          have hfn := fits_next_idx a hSFit; rw [hPre] at hfn; simp only [Fits, nextWithdrawalBuilderIndexOffset] at hfn
          rw [hs14_x0, hs14_x16]
          exact addr_add_nat a.state 0x29c508 (by omega)
        obtain ⟨s15, hs15⟩ : ∃ s15, s15 = e.prog.evalInst im14 s14 := ⟨_, rfl⟩
        have hst14 := step_str_reg e.prog s14 3#5 0#5 16#5 (addr (a.state + 0x29c508)) newIdxVal
          hsum14 hs14_x3 (by rw [hs14_mem]; exact hCanW_nextM)
        rw [← hs15] at hst14
        obtain ⟨hs15_pc0, hs15_mem0, hs15_run0, hs15_sp0, hs15_regs⟩ := hst14
        have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 (4 * 15) := by rw [hs15_pc0, hs14_pc, BitVec.add_assoc]; rfl
        have hs15_run : s15.status = .Running := hs15_run0.trans hs14_run
        have hs15_sp : s15.sp = e.state.sp := hs15_sp0.trans hs14_sp
        have hs15_mem : s15.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal := by
          rw [hs15_mem0, hs14_mem]; simp [nextWithdrawalBuilderIndexOffset, hPre]
        have hs15_x30 : s15.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at *
          rw [hs15_regs 30#5, hs14_regs 30#5 (by decide), hs13_regs 30#5 (by decide),
            hs12_regs 30#5 (by decide), hs11_regs 30#5 (by decide)]
          exact hs10_x30
        have hs15_oth : ∀ k, 18 ≤ k → k ≤ 29 → s15.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          have hk16 : BitVec.ofNat 5 k ≠ 16#5 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, show (16#5 : BitVec 5).toNat = 16 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          change s15.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
          rw [hs15_regs _, hs14_regs _ hk16, hs13_regs _ hk16, hs12_regs _ hk3, hs11_regs _ hk5]
          exact hs10_oth k hk1 hk2
        have hLoaded15 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s15.mem := by
          rw [hs15_mem]
          exact codeLoaded_after_write64 e m a hProg hText hLoaded hadm.dataApart hSFit newIdxVal
        obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
            hTailRd, hTailWr, hTailCalls⟩ :=
          ret_tail_exec e words0 15 0#16 (by decide) dec_m15
            dec_m16 hProgM hMkEv s15 hs15_run hs15_pc hs15_sp
            hs15_x30 hs15_oth (by simpa [hPre, presetWords] using hLoaded15)
        let ev10 := e.mkEvent iUdiv s10
        let ev11 := e.mkEvent iMsub s11
        let ev12 := e.mkEvent im4 s12
        let ev13 := e.mkEvent im5 s13
        let ev14 := e.mkEvent im14 s14
        have hev10 : ev10 = ⟨s10.pc, e.state.sp, [], none⟩ := by simp [ev10, hMkEv, mkEv, dataAccesses, callTarget, hs10_sp]
        have hev11 : ev11 = ⟨s11.pc, e.state.sp, [], none⟩ := by simp [ev11, hMkEv, mkEv, dataAccesses, callTarget, hs11_sp]
        have hev12 : ev12 = ⟨s12.pc, e.state.sp, [], none⟩ := by simp [ev12, hMkEv, mkEv, dataAccesses, callTarget, hs12_sp]
        have hev13 : ev13 = ⟨s13.pc, e.state.sp, [], none⟩ := by simp [ev13, hMkEv, mkEv, dataAccesses, callTarget, hs13_sp]
        have hev14 : ev14 = ⟨s14.pc, e.state.sp, [⟨true, addr (a.state + 0x29c508), 8⟩], none⟩ := by
          simp [ev14, hMkEv, mkEv, dataAccesses, evalAddrMode, extendVal, hsum14, callTarget, hs14_sp]
        let allEvs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14] ++ tailEvs
        have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
          refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
          refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
          refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
          refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
          refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7]
          refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_; rw [← hs8]
          refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_; rw [← hs9]
          refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_; rw [← hs10]
          refine dwalk_flat_step hs10_run hf10 (by decide) (by decide) ?_; rw [← hs11]
          refine dwalk_flat_step hs11_run hf11 (by decide) (by decide) ?_; rw [← hs12]
          refine dwalk_flat_step hs12_run hf12 (by decide) (by decide) ?_; rw [← hs13]
          refine dwalk_flat_step hs13_run hf13 (by decide) (by decide) ?_; rw [← hs14]
          refine dwalk_flat_step hs14_run hf14 (by decide) (by decide) ?_; rw [← hs15]
          exact hTailWalk
        have hreads_eq : (project e f allEvs).reads =
            (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          change dataBytes e false ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14] ++ tailEvs) = _
          rw [dataBytes_append, hTailRd, List.append_nil]
          simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
            hev10, hev11, hev12, hev13, hev14, hPre, buildersCountOffset, buildersOffset,
            nextWithdrawalBuilderIndexOffset, List.append_assoc]; try rfl
        have hwrites_eq : (project e f allEvs).writes =
            ((List.range 8).map fun j =>
              addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
          change dataBytes e true ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14] ++ tailEvs) = _
          rw [dataBytes_append, hTailWr, List.append_nil]
          simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hev9,
            hev10, hev11, hev12, hev13, hev14, hPre, nextWithdrawalBuilderIndexOffset]; try rfl
        have hcalls_eq : (project e f allEvs).calls = [] := by
          change calls e ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8, ev9, ev10, ev11, ev12, ev13, ev14] ++ tailEvs) = []
          rw [calls_append, hTailCalls, List.append_nil]
          exact calls_eq_nil_of_all e _ fun ev hev => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl <;>
              first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] |
                      rw [hev5] | rw [hev6] | rw [hev7] | rw [hev8] | rw [hev9] |
                      rw [hev10] | rw [hev11] | rw [hev12] | rw [hev13] | rw [hev14]
        have hMemF : f.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal :=
          hTailMem.trans hs15_mem
        refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hcalls_eq, rfl, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hexp := expectedNextWithdrawalBuilderIndex_pos hPos hNoOv
            dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
            rw [hexp]
            have hNewLt : newIdxNat < 2 ^ 64 :=
              Nat.lt_of_lt_of_le (Nat.mod_lt _ hPos) (Nat.le_of_lt (UpdateNextWithdrawalBuilderIndex.u64At_lt m _))
            refine ⟨?_, ?_, ?_⟩
            · simp [Status.OK, project, hTailX0]
            · change HoldsU64 (fun p => f.mem.read8 p) (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxNat
              rw [hMemF]
              refine ⟨hNewLt, ?_⟩
              have hle := readLE_write64 e.state.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset)
                newIdxVal (fits_next_idx a hSFit)
              simpa [newIdxVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt] using hle
            · intro i _ hni
              change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
              rw [hMemF]
              have hnw : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 (addr (a.state + i)) := by
                intro hw
                unfold Within at hw
                have hlti : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
                rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlti] at hw
                exact hni ⟨by omega, by omega⟩
              rw [read8_write64_outside _ _ (fits_next_idx a hSFit) newIdxVal _ hnw, hadm.memory]
          · intro p hp
            rw [hwrites_eq, List.mem_filter] at hp
            rcases hp with ⟨hp, _⟩
            simp only [List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inl (within_next_idx a hSFit j hj)
          · intro p hp
            rw [hreads_eq, List.mem_filter] at hp
            rcases hp with ⟨hp, _⟩
            simp only [List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
            · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
            · exact Or.inl (Or.inr (within_sweep_count a hCFit j hj))
          · intro p hnw _ _
            change f.mem.read8 p = m p
            rw [hMemF]
            have hnw' : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 p := by
              intro hw
              apply hnw
              change Within a.state (beaconStateMinBytes a.preset) p
              unfold Within at hw ⊢; have := next_idx_offset_fits a.preset; omega
            rw [read8_write64_outside _ _ (fits_next_idx a hSFit) newIdxVal _ hnw', hadm.memory]
          · intro hst _; exact absurd (by simp [project, hTailX0] : (project e f allEvs).status = 0) hst
          · intro _; rfl
          · intro c hc; rw [hcalls_eq] at hc; cases hc
          · have hStack0 : stackUse e allEvs = 0 := stackUse_eq_zero_of_sp e allEvs (fun ev hev => by
              simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl) | hev
              · rw [hev0]
              · rw [hev1]
              · rw [hev2]
              · rw [hev3]
              · rw [hev4]
              · rw [hev5]
              · rw [hev6]
              · rw [hev7]
              · rw [hev8]
              · rw [hev9]
              · rw [hev10]
              · rw [hev11]
              · rw [hev12]
              · rw [hev13]
              · rw [hev14]
              · exact hTailSp ev hev)
            exact guarantees_stack_of_eq hStack0
          · exact show allEvs.length ≤ 17 from by simp [allEvs, hTailLen]
          · rfl
        · simp [hZero, hPre, hreads_eq]
        · simp [hZero, hOv, hPre, hwrites_eq]
        · simp [project, hZero, hOv, allEvs, hTailLen]
  · -- Case 2: Minimal (words1, 13 words)
    have hLoadedN : (Arm64.Program.ofWords e.base (presetWords .minimal).toList).CodeLoaded e.state.mem := by
      rw [← hPre]; exact hLoaded
    have hProgN : e.prog = Arm64.Program.ofWords e.base (presetWords .minimal).toList := by
      rw [← hPre]; exact hProg
    have hCanR_cntN : e.state.mem.canRead (addr (a.state + 0x2980)) 8 = true := by
      simpa [buildersCountOffset, buildersOffset, hPre] using hCanR_cnt
    have hcnt_read64N : e.state.mem.read64 (addr (a.state + 0x2980)) = cntVal := by
      simpa [buildersCountOffset, buildersOffset, hPre] using hcnt_read64
    have hCanR_nextN : e.state.mem.canRead (addr (a.state + 0x2988)) 8 = true := by
      simpa [nextWithdrawalBuilderIndexOffset, hPre] using hCanR_next
    have hcur_read64N : e.state.mem.read64 (addr (a.state + 0x2988)) = curIdxVal := by
      simpa [nextWithdrawalBuilderIndexOffset, hPre] using hcur_read64
    have hCanW_nextN : e.state.mem.canWrite (addr (a.state + 0x2988)) 8 = true := by
      simpa [nextWithdrawalBuilderIndexOffset, hPre] using hCanW_next
    -- Step 0: ldr x4, [x0, #0x2980]
    have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some in0 := by
      rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProgN,
        fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨0, by decide⟩]
      exact dec_n0
    have hsum0 : e.state.readReg64 (.gpr 0#5) + 0x2980#64 = addr (a.state + 0x2980) := by
      have hfc := fits_builders_count a hSFit; rw [hPre] at hfc; simp only [Fits, buildersCountOffset, buildersOffset] at hfc
      rw [hX0]
      exact addr_add_nat a.state 0x2980 (by omega)
    obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst in0 e.state := ⟨_, rfl⟩
    have hst0 := step_ldr_off e.prog e.state 4#5 0#5 (by decide) 0x2980#64
      (addr (a.state + 0x2980)) hsum0 hCanR_cntN
    rw [← hs1] at hst0
    obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_x4_0, hs1_regs⟩ := hst0
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hPc0, BitVec.add_assoc]; rfl
    have hs1_run : s1.status = .Running := hs1_run0.trans hRun0
    have hs1_sp : s1.sp = e.state.sp := hs1_sp0.trans rfl
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = cntVal := by rw [hs1_x4_0, hcnt_read64N]
    have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by rw [hs1_regs 0#5 (by decide), hX0]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
      rw [hs1_regs 1#5 (by decide), hX1]
    have hs1_x30 : s1.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := hs1_regs 30#5 (by decide)
    have hs1_oth : ∀ k, 18 ≤ k → k ≤ 29 → s1.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      intro k hk1 hk2
      have hk4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (4#5 : BitVec 5).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
      exact hs1_regs (BitVec.ofNat 5 k) hk4
    -- Step 1: cbz x4, +0x20
    have hf1 : e.prog.fetchMem s1.mem s1.pc = some in1 := by
      rw [hs1_mem, hs1_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨1, by decide⟩]
      exact dec_n1
    obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst in1 s1 := ⟨_, rfl⟩
    have hst1 := step_cbz e.prog s1 4#5 0x20#64
    rw [← hs2] at hst1
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst1
    let ev0 := e.mkEvent in0 e.state
    let ev1 := e.mkEvent in1 s1
    have hev0 : ev0 = ⟨e.state.pc, e.state.sp, [⟨false, addr (a.state + 0x2980), 8⟩], none⟩ := by
      simp [ev0, hMkEv, mkEv, dataAccesses, evalAddrMode, hsum0, callTarget]
    have hev1 : ev1 = ⟨s1.pc, e.state.sp, [], none⟩ := by simp [ev1, hMkEv, mkEv, dataAccesses, callTarget, hs1_sp]
    by_cases hZero : buildersCount m a = 0
    · -- Minimal branch 1: builders.count = 0 -> cbz taken to word 9
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        simp only [hs2_pc0, hs1_x4, hcnt_isZero, decide_eq_true hZero, ↓reduceIte, hs1_pc, BitVec.add_assoc]; rfl
      have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
      have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at *
        rw [hs2_regs 30#5, hs1_x30]
      have hs2_oth : ∀ k, 18 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2; dsimp only [argReg] at *; rw [hs2_regs (BitVec.ofNat 5 k)]; exact hs1_oth k hk1 hk2
      obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
          hTailRd, hTailWr, hTailCalls⟩ :=
        ret_tail_exec e (words1) 9 0#16 (by decide) dec_n9
          dec_n10 hProgN hMkEv s2 hs2_run hs2_pc hs2_sp hs2_x30 hs2_oth
          (hs2_mem ▸ hLoadedN)
      let allEvs := [ev0, ev1] ++ tailEvs
      have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
        refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
        refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
        exact hTailWalk
      have hreads_eq : (project e f allEvs).reads =
          ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j).filter
            (pubFilter e) := by
        change dataBytes e false ([ev0, ev1] ++ tailEvs) = _
        rw [dataBytes_append, hTailRd, List.append_nil]
        simp [dataBytes, DataAccess.addresses, hev0, hev1, hPre, buildersCountOffset, buildersOffset]; try rfl
      have hwrites_eq : (project e f allEvs).writes = [] := by
        change dataBytes e true ([ev0, ev1] ++ tailEvs) = []
        rw [dataBytes_append, hTailWr, List.append_nil]
        simp [dataBytes, hev0, hev1]
      have hcalls_eq : (project e f allEvs).calls = [] := by
        change calls e ([ev0, ev1] ++ tailEvs) = []
        rw [calls_append, hTailCalls, List.append_nil]
        exact calls_eq_nil_of_all e _ fun ev hev => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl <;> first | rw [hev0] | rw [hev1]
      have hMemF : f.mem = e.state.mem := hTailMem.trans hs2_mem
      refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hcalls_eq, rfl, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hexp := expectedNextWithdrawalBuilderIndex_zero hZero
          dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
          rw [hexp]
          refine ⟨?_, ?_, ?_⟩
          · simp [Status.OK, project, hTailX0]
          · refine ⟨UpdateNextWithdrawalBuilderIndex.u64At_lt m _, ?_⟩
            change u64At (fun p => f.mem.read8 p) (a.state + nextWithdrawalBuilderIndexOffset a.preset) =
              nextBuilderIndex m a
            rw [hMemF]
            exact u64At_eq_of_agree _ m _ (fun j _ => hadm.memory _)
          · intro i _ _; change f.mem.read8 _ = m _; rw [hMemF, hadm.memory]
        · intro p hp; rw [hwrites_eq] at hp; cases hp
        · intro p hp
          rw [hreads_eq, List.mem_filter] at hp
          rcases hp with ⟨hp, _⟩
          simp only [List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
        · intro p _ _ _; change f.mem.read8 p = m p; rw [hMemF, hadm.memory]
        · intro hst _; exact absurd (by simp [project, hTailX0] : (project e f allEvs).status = 0) hst
        · intro _; rfl
        · intro c hc; rw [hcalls_eq] at hc; cases hc
        · have hStack0 : stackUse e allEvs = 0 := stackUse_eq_zero_of_sp e allEvs (fun ev hev => by
            simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with (rfl | rfl) | hev
            · rw [hev0]
            · rw [hev1]
            · exact hTailSp ev hev)
          exact guarantees_stack_of_eq hStack0
        · exact show allEvs.length ≤ 17 from by simp [allEvs, hTailLen]
        · rfl
      · simp [hZero, hPre, hreads_eq]
      · simp [hZero, hwrites_eq]
      · simp [project, hZero, allEvs, hTailLen]
    · -- Minimal branch 2: builders.count > 0 -> cbz fallthrough
      have hPos : 0 < buildersCount m a := Nat.pos_of_ne_zero hZero
      have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        simp only [hs2_pc0, hs1_x4, hcnt_isZero, decide_eq_false hZero, Bool.false_eq_true, ↓reduceIte, hs1_pc, BitVec.add_assoc]; rfl
      have hs2_mem : s2.mem = e.state.mem := hs2_mem0.trans hs1_mem
      have hs2_run : s2.status = .Running := hs2_run0.trans hs1_run
      have hs2_sp : s2.sp = e.state.sp := hs2_sp0.trans hs1_sp
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by rw [hs2_regs 0#5, hs1_x0]
      have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by rw [hs2_regs 1#5, hs1_x1]
      have hs2_x4 : s2.readReg64 (.gpr 4#5) = cntVal := by rw [hs2_regs 4#5, hs1_x4]
      have hs2_x30 : s2.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at *
        rw [hs2_regs 30#5, hs1_x30]
      have hs2_oth : ∀ k, 18 ≤ k → k ≤ 29 → s2.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2; dsimp only [argReg] at *; rw [hs2_regs (BitVec.ofNat 5 k)]; exact hs1_oth k hk1 hk2
      -- Step 2: ldr x3, [x0, #0x2988]
      have hf2 : e.prog.fetchMem s2.mem s2.pc = some in2 := by
        rw [hs2_mem, hs2_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨2, by decide⟩]
        exact dec_n2
      have hsum2 : s2.readReg64 (.gpr 0#5) + 0x2988#64 = addr (a.state + 0x2988) := by
        have hfn := fits_next_idx a hSFit; rw [hPre] at hfn; simp only [Fits, nextWithdrawalBuilderIndexOffset] at hfn
        rw [hs2_x0]
        exact addr_add_nat a.state 0x2988 (by omega)
      obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst in2 s2 := ⟨_, rfl⟩
      have hst2 := step_ldr_off e.prog s2 3#5 0#5 (by decide) 0x2988#64
        (addr (a.state + 0x2988)) hsum2 (by rw [hs2_mem]; exact hCanR_nextN)
      rw [← hs3] at hst2
      obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_x3_0, hs3_regs⟩ := hst2
      have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 3) := by rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; rfl
      have hs3_mem : s3.mem = e.state.mem := hs3_mem0.trans hs2_mem
      have hs3_run : s3.status = .Running := hs3_run0.trans hs2_run
      have hs3_sp : s3.sp = e.state.sp := hs3_sp0.trans hs2_sp
      have hs3_x3 : s3.readReg64 (.gpr 3#5) = curIdxVal := by rw [hs3_x3_0, hs2_mem, hcur_read64N]
      have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by rw [hs3_regs 0#5 (by decide), hs2_x0]
      have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.processed_builders_sweep_count := by
        rw [hs3_regs 1#5 (by decide), hs2_x1]
      have hs3_x4 : s3.readReg64 (.gpr 4#5) = cntVal := by rw [hs3_regs 4#5 (by decide), hs2_x4]
      -- Step 3: ldr x5, [x1]
      have hf3 : e.prog.fetchMem s3.mem s3.pc = some iLdrSweep := by
        rw [hs3_mem, hs3_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨3, by decide⟩]
        exact dec_n3
      have hsum3 : s3.readReg64 (.gpr 1#5) + 0#64 = addr a.processed_builders_sweep_count := by
        rw [hs3_x1, BitVec.add_zero]
      obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst iLdrSweep s3 := ⟨_, rfl⟩
      have hst3 := step_ldr_off e.prog s3 5#5 1#5 (by decide) 0#64
        (addr a.processed_builders_sweep_count) hsum3 (by rw [hs3_mem]; exact hCanR_sweep)
      rw [← hs4] at hst3
      obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_x5_0, hs4_regs⟩ := hst3
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 4) := by rw [hs4_pc0, hs3_pc, BitVec.add_assoc]; rfl
      have hs4_mem : s4.mem = e.state.mem := hs4_mem0.trans hs3_mem
      have hs4_run : s4.status = .Running := hs4_run0.trans hs3_run
      have hs4_sp : s4.sp = e.state.sp := hs4_sp0.trans hs3_sp
      have hs4_x5 : s4.readReg64 (.gpr 5#5) = sweepVal := by rw [hs4_x5_0, hs3_mem, hsweep_read64]
      have hs4_x3 : s4.readReg64 (.gpr 3#5) = curIdxVal := by rw [hs4_regs 3#5 (by decide), hs3_x3]
      have hs4_x4 : s4.readReg64 (.gpr 4#5) = cntVal := by rw [hs4_regs 4#5 (by decide), hs3_x4]
      have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by rw [hs4_regs 0#5 (by decide), hs3_x0]
      -- Step 4: adds x3, x3, x5
      have hf4 : e.prog.fetchMem s4.mem s4.pc = some iAdds := by
        rw [hs4_mem, hs4_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨4, by decide⟩]
        exact dec_n4
      obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst iAdds s4 := ⟨_, rfl⟩
      have hst4 := step_iAdds e.prog s4
      rw [← hs5] at hst4
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x3_0, hs5_c0, hs5_regs⟩ := hst4
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 5) := by rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; rfl
      have hs5_mem : s5.mem = e.state.mem := hs5_mem0.trans hs4_mem
      have hs5_run : s5.status = .Running := hs5_run0.trans hs4_run
      have hs5_sp : s5.sp = e.state.sp := hs5_sp0.trans hs4_sp
      have hs5_x3 : s5.readReg64 (.gpr 3#5) = curIdxVal + sweepVal := by rw [hs5_x3_0, hs4_x3, hs4_x5]
      have hs5_c : s5.pstate.c = decide (2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a) := by
        rw [hs5_c0, hs4_x3, hs4_x5, hcur_toNat, hsweep_toNat]
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = cntVal := by rw [hs5_regs 4#5 (by decide), hs4_x4]
      have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.state := by rw [hs5_regs 0#5 (by decide), hs4_x0]
      have hs5_x30 : s5.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
        dsimp only [argReg] at *
        rw [hs5_regs 30#5 (by decide), hs4_regs 30#5 (by decide), hs3_regs 30#5 (by decide)]
        exact hs2_x30
      have hs5_oth : ∀ k, 18 ≤ k → k ≤ 29 → s5.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
        change s5.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
        rw [hs5_regs _ hk3, hs4_regs _ hk5, hs3_regs _ hk3]
        exact hs2_oth k hk1 hk2
      -- Step 5: b.hs +0x18
      have hf5 : e.prog.fetchMem s5.mem s5.pc = some in5 := by
        rw [hs5_mem, hs5_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨5, by decide⟩]
        exact dec_n5
      obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst in5 s5 := ⟨_, rfl⟩
      have hst5 := step_bcond_cs e.prog s5 0x18#64
      rw [← hs6] at hst5
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst5
      let ev2 := e.mkEvent in2 s2
      let ev3 := e.mkEvent iLdrSweep s3
      let ev4 := e.mkEvent iAdds s4
      let ev5 := e.mkEvent in5 s5
      have hev2 : ev2 = ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + 0x2988), 8⟩], none⟩ := by
        simp [ev2, hMkEv, mkEv, dataAccesses, evalAddrMode, hsum2, callTarget, hs2_sp]
      have hev3 : ev3 = ⟨s3.pc, e.state.sp, [⟨false, addr a.processed_builders_sweep_count, 8⟩], none⟩ := by
        simp [ev3, hMkEv, mkEv, dataAccesses, evalAddrMode, hsum3, callTarget, hs3_sp]
      have hev4 : ev4 = ⟨s4.pc, e.state.sp, [], none⟩ := by simp [ev4, hMkEv, mkEv, dataAccesses, callTarget, hs4_sp]
      have hev5 : ev5 = ⟨s5.pc, e.state.sp, [], none⟩ := by simp [ev5, hMkEv, mkEv, dataAccesses, callTarget, hs5_sp]
      by_cases hOv : 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a
      · -- Minimal branch 2a: overflow -> b.hs taken to word 11
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
          simp only [hs6_pc0, hs5_c, decide_eq_true hOv, ↓reduceIte, hs5_pc, BitVec.add_assoc]; rfl
        have hs6_mem : s6.mem = e.state.mem := hs6_mem0.trans hs5_mem
        have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
        have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
        have hs6_x30 : s6.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at *
          rw [hs6_regs 30#5, hs5_x30]
        have hs6_oth : ∀ k, 18 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2; dsimp only [argReg] at *; rw [hs6_regs (BitVec.ofNat 5 k)]; exact hs5_oth k hk1 hk2
        obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
            hTailRd, hTailWr, hTailCalls⟩ :=
          ret_tail_exec e (words1) 11 4#16 (by decide) dec_n11
          dec_n12 hProgN hMkEv s6 hs6_run hs6_pc hs6_sp hs6_x30 hs6_oth
          (hs6_mem ▸ hLoadedN)
        let allEvs := [ev0, ev1, ev2, ev3, ev4, ev5] ++ tailEvs
        have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
          refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
          refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
          refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
          refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
          refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
          exact hTailWalk
        have hreads_eq : (project e f allEvs).reads =
            (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          change dataBytes e false ([ev0, ev1, ev2, ev3, ev4, ev5] ++ tailEvs) = _
          rw [dataBytes_append, hTailRd, List.append_nil]
          simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hev4, hev5,
            hPre, buildersCountOffset, buildersOffset, nextWithdrawalBuilderIndexOffset, List.append_assoc]; try rfl
        have hwrites_eq : (project e f allEvs).writes = [] := by
          change dataBytes e true ([ev0, ev1, ev2, ev3, ev4, ev5] ++ tailEvs) = []
          rw [dataBytes_append, hTailWr, List.append_nil]
          simp [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5]; try rfl
        have hcalls_eq : (project e f allEvs).calls = [] := by
          change calls e ([ev0, ev1, ev2, ev3, ev4, ev5] ++ tailEvs) = []
          rw [calls_append, hTailCalls, List.append_nil]
          exact calls_eq_nil_of_all e _ fun ev hev => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] | rw [hev5]
        have hMemF : f.mem = e.state.mem := hTailMem.trans hs6_mem
        refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hcalls_eq, rfl, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hexp := expectedNextWithdrawalBuilderIndex_overflow hPos hOv
            dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
            rw [hexp]
            refine ⟨?_, ?_⟩
            · simp [Status.INVALID_OVERFLOW, project, hTailX0]
            · intro i _; change f.mem.read8 _ = m _; rw [hMemF, hadm.memory]
          · intro p hp; rw [hwrites_eq] at hp; cases hp
          · intro p hp
            rw [hreads_eq, List.mem_filter] at hp
            rcases hp with ⟨hp, _⟩
            simp only [List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
            · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
            · exact Or.inl (Or.inr (within_sweep_count a hCFit j hj))
          · intro p _ _ _; change f.mem.read8 p = m p; rw [hMemF, hadm.memory]
          · intro _ _ _; change f.mem.read8 _ = m _; rw [hMemF, hadm.memory]
          · intro _; rfl
          · intro c hc; rw [hcalls_eq] at hc; cases hc
          · have hStack0 : stackUse e allEvs = 0 := stackUse_eq_zero_of_sp e allEvs (fun ev hev => by
              simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hev
              · rw [hev0]
              · rw [hev1]
              · rw [hev2]
              · rw [hev3]
              · rw [hev4]
              · rw [hev5]
              · exact hTailSp ev hev)
            exact guarantees_stack_of_eq hStack0
          · exact show allEvs.length ≤ 17 from by simp [allEvs, hTailLen]
          · rfl
        · simp [hZero, hPre, hreads_eq]
        · simp [hZero, hOv, hwrites_eq]
        · simp [project, hZero, hOv, allEvs, hTailLen]
      · -- Minimal branch 2b: no overflow -> b.hs fallthrough -> udiv, msub, str -> ret 0
        have hNoOv : nextBuilderIndex m a + sweepCount m a < 2 ^ 64 := Nat.lt_of_not_le hOv
        have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
          simp only [hs6_pc0, hs5_c, decide_eq_false hOv, Bool.false_eq_true, ↓reduceIte, hs5_pc, BitVec.add_assoc]; rfl
        have hs6_mem : s6.mem = e.state.mem := hs6_mem0.trans hs5_mem
        have hs6_run : s6.status = .Running := hs6_run0.trans hs5_run
        have hs6_sp : s6.sp = e.state.sp := hs6_sp0.trans hs5_sp
        have hs6_x3 : s6.readReg64 (.gpr 3#5) = curIdxVal + sweepVal := by rw [hs6_regs 3#5, hs5_x3]
        have hs6_x4 : s6.readReg64 (.gpr 4#5) = cntVal := by rw [hs6_regs 4#5, hs5_x4]
        have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.state := by rw [hs6_regs 0#5, hs5_x0]
        have hs6_x30 : s6.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at *
          rw [hs6_regs 30#5, hs5_x30]
        have hs6_oth : ∀ k, 18 ≤ k → k ≤ 29 → s6.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2; dsimp only [argReg] at *; rw [hs6_regs (BitVec.ofNat 5 k)]; exact hs5_oth k hk1 hk2
        -- Step 6: udiv x5, x3, x4
        have hf6 : e.prog.fetchMem s6.mem s6.pc = some iUdiv := by
          rw [hs6_mem, hs6_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨6, by decide⟩]
          exact dec_n6
        have hx4_nz : s6.readReg64 (.gpr 4#5) ≠ 0#64 := by
          rw [hs6_x4]; intro h0; apply hZero
          have := congrArg BitVec.toNat h0; simpa [hcnt_toNat] using this
        obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst iUdiv s6 := ⟨_, rfl⟩
        have hst6 := step_iUdiv e.prog s6 hx4_nz
        rw [← hs7] at hst6
        obtain ⟨hs7_pc0, hs7_mem0, hs7_run0, hs7_sp0, hs7_x5_0, hs7_regs⟩ := hst6
        have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 (4 * 7) := by rw [hs7_pc0, hs6_pc, BitVec.add_assoc]; rfl
        have hs7_mem : s7.mem = e.state.mem := hs7_mem0.trans hs6_mem
        have hs7_run : s7.status = .Running := hs7_run0.trans hs6_run
        have hs7_sp : s7.sp = e.state.sp := hs7_sp0.trans hs6_sp
        have hs7_x3 : s7.readReg64 (.gpr 3#5) = curIdxVal + sweepVal := by rw [hs7_regs 3#5 (by decide), hs6_x3]
        have hs7_x4 : s7.readReg64 (.gpr 4#5) = cntVal := by rw [hs7_regs 4#5 (by decide), hs6_x4]
        have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by rw [hs7_regs 0#5 (by decide), hs6_x0]
        -- Step 7: msub x3, x5, x4, x3
        have hf7 : e.prog.fetchMem s7.mem s7.pc = some iMsub := by
          rw [hs7_mem, hs7_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨7, by decide⟩]
          exact dec_n7
        obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst iMsub s7 := ⟨_, rfl⟩
        have hst7 := step_iMsub e.prog s7
        rw [← hs8] at hst7
        obtain ⟨hs8_pc0, hs8_mem0, hs8_run0, hs8_sp0, hs8_x3_0, hs8_regs⟩ := hst7
        have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * 8) := by rw [hs8_pc0, hs7_pc, BitVec.add_assoc]; rfl
        have hs8_mem : s8.mem = e.state.mem := hs8_mem0.trans hs7_mem
        have hs8_run : s8.status = .Running := hs8_run0.trans hs7_run
        have hs8_sp : s8.sp = e.state.sp := hs8_sp0.trans hs7_sp
        let newIdxNat := (nextBuilderIndex m a + sweepCount m a) % buildersCount m a
        let newIdxVal : BitVec 64 := BitVec.ofNat 64 newIdxNat
        have hSumToNat : (curIdxVal + sweepVal).toNat = nextBuilderIndex m a + sweepCount m a := by
          rw [BitVec.toNat_add, hcur_toNat, hsweep_toNat, Nat.mod_eq_of_lt hNoOv]
        have hs8_x3 : s8.readReg64 (.gpr 3#5) = newIdxVal := by
          rw [hs8_x3_0, hs7_x5_0, hs7_x3, hs7_x4, hs6_x3, hs6_x4, bv64_msub_udiv_eq_umod _ _ (hs6_x4 ▸ hx4_nz),
            hSumToNat, hcnt_toNat]
        have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by rw [hs8_regs 0#5 (by decide), hs7_x0]
        -- Step 8: str x3, [x0, #0x2988]
        have hf8 : e.prog.fetchMem s8.mem s8.pc = some in8 := by
          rw [hs8_mem, hs8_pc, hProgN, fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨8, by decide⟩]
          exact dec_n8
        have hsum8 : s8.readReg64 (.gpr 0#5) + 0x2988#64 = addr (a.state + 0x2988) := by
          have hfn := fits_next_idx a hSFit; rw [hPre] at hfn; simp only [Fits, nextWithdrawalBuilderIndexOffset] at hfn
          rw [hs8_x0]
          exact addr_add_nat a.state 0x2988 (by omega)
        obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst in8 s8 := ⟨_, rfl⟩
        have hst8 := step_str_off e.prog s8 3#5 0#5 0x2988#64 (addr (a.state + 0x2988)) newIdxVal
          hsum8 hs8_x3 (by rw [hs8_mem]; exact hCanW_nextN)
        rw [← hs9] at hst8
        obtain ⟨hs9_pc0, hs9_mem0, hs9_run0, hs9_sp0, hs9_regs⟩ := hst8
        have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 (4 * 9) := by rw [hs9_pc0, hs8_pc, BitVec.add_assoc]; rfl
        have hs9_run : s9.status = .Running := hs9_run0.trans hs8_run
        have hs9_sp : s9.sp = e.state.sp := hs9_sp0.trans hs8_sp
        have hs9_mem : s9.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal := by
          rw [hs9_mem0, hs8_mem]; simp [nextWithdrawalBuilderIndexOffset, hPre]
        have hs9_x30 : s9.readReg64 (argReg 30) = e.state.readReg64 (argReg 30) := by
          dsimp only [argReg] at *
          rw [hs9_regs 30#5, hs8_regs 30#5 (by decide), hs7_regs 30#5 (by decide)]
          exact hs6_x30
        have hs9_oth : ∀ k, 18 ≤ k → k ≤ 29 → s9.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
          intro k hk1 hk2
          have hk3 : BitVec.ofNat 5 k ≠ 3#5 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, show (3#5 : BitVec 5).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          have hk5 : BitVec.ofNat 5 k ≠ 5#5 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, show (5#5 : BitVec 5).toNat = 5 from rfl, Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          change s9.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
          rw [hs9_regs _, hs8_regs _ hk3, hs7_regs _ hk5]
          exact hs6_oth k hk1 hk2
        have hLoaded9 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded s9.mem := by
          rw [hs9_mem]
          exact codeLoaded_after_write64 e m a hProg hText hLoaded hadm.dataApart hSFit newIdxVal
        obtain ⟨tailEvs, f, hTailWalk, hTailLen, hTailX0, hTailMem, hTailRet, hTailSp,
            hTailRd, hTailWr, hTailCalls⟩ :=
          ret_tail_exec e words1 9 0#16 (by decide) dec_n9
            dec_n10 hProgN hMkEv s9 hs9_run hs9_pc hs9_sp
            hs9_x30 hs9_oth (by simpa [hPre, presetWords] using hLoaded9)
        let ev6 := e.mkEvent iUdiv s6
        let ev7 := e.mkEvent iMsub s7
        let ev8 := e.mkEvent in8 s8
        have hev6 : ev6 = ⟨s6.pc, e.state.sp, [], none⟩ := by simp [ev6, hMkEv, mkEv, dataAccesses, callTarget, hs6_sp]
        have hev7 : ev7 = ⟨s7.pc, e.state.sp, [], none⟩ := by simp [ev7, hMkEv, mkEv, dataAccesses, callTarget, hs7_sp]
        have hev8 : ev8 = ⟨s8.pc, e.state.sp, [⟨true, addr (a.state + 0x2988), 8⟩], none⟩ := by
          simp [ev8, hMkEv, mkEv, dataAccesses, evalAddrMode, hsum8, callTarget, hs8_sp]
        let allEvs := [ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8] ++ tailEvs
        have hWalk : DWalk e.prog e.mkEvent 0 e.state f allEvs := by
          refine dwalk_flat_step hRun0 hf0 (by decide) (by decide) ?_; rw [← hs1]
          refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_; rw [← hs2]
          refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_; rw [← hs3]
          refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_; rw [← hs4]
          refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_; rw [← hs5]
          refine dwalk_flat_step hs5_run hf5 (by decide) (by decide) ?_; rw [← hs6]
          refine dwalk_flat_step hs6_run hf6 (by decide) (by decide) ?_; rw [← hs7]
          refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_; rw [← hs8]
          refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_; rw [← hs9]
          exact hTailWalk
        have hreads_eq : (project e f allEvs).reads =
            (((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
             ((List.range 8).map fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j)).filter (pubFilter e) := by
          change dataBytes e false ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8] ++ tailEvs) = _
          rw [dataBytes_append, hTailRd, List.append_nil]
          simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8,
            hPre, buildersCountOffset, buildersOffset, nextWithdrawalBuilderIndexOffset, List.append_assoc]; try rfl
        have hwrites_eq : (project e f allEvs).writes =
            ((List.range 8).map fun j =>
              addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter (pubFilter e) := by
          change dataBytes e true ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8] ++ tailEvs) = _
          rw [dataBytes_append, hTailWr, List.append_nil]
          simp [dataBytes, DataAccess.addresses, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8,
            hPre, nextWithdrawalBuilderIndexOffset]; try rfl
        have hcalls_eq : (project e f allEvs).calls = [] := by
          change calls e ([ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, ev8] ++ tailEvs) = []
          rw [calls_append, hTailCalls, List.append_nil]
          exact calls_eq_nil_of_all e _ fun ev hev => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
            rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rw [hev0] | rw [hev1] | rw [hev2] | rw [hev3] | rw [hev4] |
                      rw [hev5] | rw [hev6] | rw [hev7] | rw [hev8]
        have hMemF : f.mem = e.state.mem.write64 (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal :=
          hTailMem.trans hs9_mem
        refine ⟨f, allEvs, hWalk, ?_, hTailRet, ?_, ?_, hcalls_eq, rfl, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hexp := expectedNextWithdrawalBuilderIndex_pos hPos hNoOv
            dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
            rw [hexp]
            have hNewLt : newIdxNat < 2 ^ 64 :=
              Nat.lt_of_lt_of_le (Nat.mod_lt _ hPos) (Nat.le_of_lt (UpdateNextWithdrawalBuilderIndex.u64At_lt m _))
            refine ⟨?_, ?_, ?_⟩
            · simp [Status.OK, project, hTailX0]
            · change HoldsU64 (fun p => f.mem.read8 p) (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxNat
              rw [hMemF]
              refine ⟨hNewLt, ?_⟩
              have hle := readLE_write64 e.state.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset)
                newIdxVal (fits_next_idx a hSFit)
              simpa [newIdxVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt] using hle
            · intro i _ hni
              change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
              rw [hMemF]
              have hnw : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 (addr (a.state + i)) := by
                intro hw
                unfold Within at hw
                have hlti : a.state + i < 2 ^ 64 := by unfold Fits at hSFit; omega
                rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlti] at hw
                exact hni ⟨by omega, by omega⟩
              rw [read8_write64_outside _ _ (fits_next_idx a hSFit) newIdxVal _ hnw, hadm.memory]
          · intro p hp
            rw [hwrites_eq, List.mem_filter] at hp
            rcases hp with ⟨hp, _⟩
            simp only [List.mem_map, List.mem_range] at hp
            rcases hp with ⟨j, hj, rfl⟩
            exact Or.inl (within_next_idx a hSFit j hj)
          · intro p hp
            rw [hreads_eq, List.mem_filter] at hp
            rcases hp with ⟨hp, _⟩
            simp only [List.mem_append, List.mem_map, List.mem_range] at hp
            rcases hp with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · exact Or.inl (Or.inl (within_builders_count a hSFit j hj))
            · exact Or.inl (Or.inl (within_next_idx a hSFit j hj))
            · exact Or.inl (Or.inr (within_sweep_count a hCFit j hj))
          · intro p hnw _ _
            change f.mem.read8 p = m p
            rw [hMemF]
            have hnw' : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 p := by
              intro hw
              apply hnw
              change Within a.state (beaconStateMinBytes a.preset) p
              unfold Within at hw ⊢; have := next_idx_offset_fits a.preset; omega
            rw [read8_write64_outside _ _ (fits_next_idx a hSFit) newIdxVal _ hnw', hadm.memory]
          · intro hst _; exact absurd (by simp [project, hTailX0] : (project e f allEvs).status = 0) hst
          · intro _; rfl
          · intro c hc; rw [hcalls_eq] at hc; cases hc
          · have hStack0 : stackUse e allEvs = 0 := stackUse_eq_zero_of_sp e allEvs (fun ev hev => by
              simp only [allEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
              rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hev
              · rw [hev0]
              · rw [hev1]
              · rw [hev2]
              · rw [hev3]
              · rw [hev4]
              · rw [hev5]
              · rw [hev6]
              · rw [hev7]
              · rw [hev8]
              · exact hTailSp ev hev)
            exact guarantees_stack_of_eq hStack0
          · exact show allEvs.length ≤ 17 from by simp [allEvs, hTailLen]
          · rfl
        · simp [hZero, hPre, hreads_eq]
        · simp [hZero, hOv, hPre, hwrites_eq]
        · simp [project, hZero, hOv, allEvs, hTailLen]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hWalk, hGuar, hRet, _⟩ := eval_fn e m a hent hfix hadm hvm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hWalk', hProj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk hWalk'
  rw [hProj']
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1⟩, hvm1⟩ ⟨⟨hfix2, hadm2⟩, hvm2⟩
    hpub hnonsec ⟨evs1, hWalk1, hProj1⟩ ⟨evs2, hWalk2, hProj2⟩
  obtain ⟨f1', evs1', hWalk1', hGuar1, _, hRds1, hWrs1, hCls1, hEff1, hStp1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f2', evs2', hWalk2', hGuar2, _, hRds2, hWrs2, hCls2, hEff2, hStp2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk1' hWalk1
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk2' hWalk2
  have hcnt_eq : buildersCount m₁ a = buildersCount m₂ a := by
    refine u64At_eq_of_agree m₁ m₂ _ (fun j hj => ?_)
    have hw := within_builders_count a hent1.2.1 j hj
    have hadd : addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j =
        addr (a.state + buildersCountOffset a.preset + j) :=
      addr_add_nat _ j (by have := fits_builders_count a hent1.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hnext_eq : nextBuilderIndex m₁ a = nextBuilderIndex m₂ a := by
    refine u64At_eq_of_agree m₁ m₂ _ (fun j hj => ?_)
    have hw := within_next_idx a hent1.2.1 j hj
    have hadd : addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j =
        addr (a.state + nextWithdrawalBuilderIndexOffset a.preset + j) :=
      addr_add_nat _ j (by have := fits_next_idx a hent1.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hsweep_eq : sweepCount m₁ a = sweepCount m₂ a := by
    refine u64At_eq_of_agree m₁ m₂ _ (fun j hj => ?_)
    have hfitC : Fits a.processed_builders_sweep_count 8 := hent1.2.2.2.1
    have hw := within_sweep_count a hfitC j hj
    have hadd : addr a.processed_builders_sweep_count + BitVec.ofNat 64 j =
        addr (a.processed_builders_sweep_count + j) :=
      addr_add_nat _ j (by unfold Fits at hfitC; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inr hw) (by dsimp [spec]; exact not_false)
  have hpf := pubFilter_eq hpub
  rw [hProj1, hProj2]
  refine ⟨?_, ?_, hCls1.trans hCls2.symm, hEff1.trans hEff2.symm, ?_⟩
  · rw [hRds1, hRds2, hcnt_eq, hpf]
  · rw [hWrs1, hWrs2, hcnt_eq, hnext_eq, hsweep_eq, hpf]
  · rw [hStp1, hStp2, hcnt_eq, hnext_eq, hsweep_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x400000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words1.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) then codeMem.cells p
        else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal) then some (some Perm.rw, 0#8)
        else if (0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 8) then some (some Perm.ro, 0#8)
        else none }
  let regs0 : RegFile := ((RegFile.empty.write 0#5 (addr a.state)).write 1#5
    (addr a.processed_builders_sweep_count)).write 30#5 0#64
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
      textBytes := 4 * words1.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hcode : prog.CodeLoaded codeMem := mkCodeMem_codeLoaded base words1 (by decide) (by decide)
  have hlen : prog.code.length = 4 * words1.size := by
    rw [ofWords_code_length, Array.length_toList]
  have hloaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded at hcode ⊢
    obtain ⟨hal, hfit, hcells⟩ := hcode
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hi_lt : i < 52 := by
      have h52 : prog.code.length = 52 := by decide
      omega
    have hnat : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      have hb : base.toNat = 0x1000 := by decide
      have hi64 : i < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, Nat.mod_eq_of_lt (by omega)]
    have hin : base.toNat ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [hnat]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      change mem.cells (base + BitVec.ofNat 64 i) = codeMem.cells (base + BitVec.ofNat 64 i)
      dsimp only [mem]; split; · rfl
      · contradiction
    have hc := hcells i hi
    refine ⟨?_, ?_, ?_⟩
    · simp only [Arm64.Memory.read8, hcell] at hc ⊢; exact hc.1
    · simp only [Arm64.Memory.perm, hcell] at hc ⊢; exact hc.2.1
    · simp only [Arm64.Memory.isLazyFree, hcell] at hc ⊢; exact hc.2.2
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by unfold Fits a beaconStateMinBytes nextWithdrawalBuilderIndexOffset; decide,
     by decide, by unfold Fits a; decide,
     Or.inl (by unfold a beaconStateMinBytes nextWithdrawalBuilderIndexOffset; decide)⟩,
    ⟨⟨_, hv, himg⟩, ?_⟩, ⟨_, hv, rfl, himg⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 52 from by decide]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i < 2 := by simpa [argsList, UpdateNextWithdrawalBuilderIndex.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, UpdateNextWithdrawalBuilderIndex.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, UpdateNextWithdrawalBuilderIndex.argsList, a,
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
        change Within a.state (beaconStateMinBytes .minimal) p at hp
        change Within 0x1000 52 p at hw
        dsimp only [a] at hp
        unfold Within at hp hw
        rw [show beaconStateMinBytes .minimal = 10640 from by decide] at hp
        omega
      stackPerm := fun p hp => by
        have hnil : ¬Lantern.Proofs.ARM64.Contract.stack e p := by
          intro hs; unfold Lantern.Proofs.ARM64.Contract.stack at hs
          change 0x10000 - 0 ≤ p.toNat ∧ p.toNat < 0x10000 at hs; omega
        exact absurd hp hnil
      readPerm := fun p hr => by
        change Within 0x100000 (beaconStateMinBytes .minimal) p ∨ Within 0x400000 8 p at hr
        have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 52)
          rcases hr with hp | hw
          · unfold Within at hp; rw [show beaconStateMinBytes .minimal = 10640 from by decide] at hp; omega
          · unfold Within at hw; omega
        rcases hr with hp | hw
        · unfold Within at hp
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]; simp [h1, hp]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · unfold Within at hw
          have h2 : ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + beaconStateMinBytes .minimal) := by
            rw [show beaconStateMinBytes .minimal = 10640 from by decide]; omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [h1, h2, hw]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hp => by
        change Within 0x100000 (beaconStateMinBytes .minimal) p at hp
        unfold Within at hp
        have h1 : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(4096 ≤ p.toNat ∧ p.toNat < 4096 + 52); omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [h1, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.ARM64.lantern_update_next_withdrawal_builder_index
