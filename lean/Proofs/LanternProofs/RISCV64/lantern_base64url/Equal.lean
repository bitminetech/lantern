import LanternProofs.RISCV64.lantern_base64url.Loop

/-!
Top-level `Lantern.Contract.Spec.Equal`, `PublicTrace`, `nonVacuity`, and
return-value theorems for `lantern_base64url` on RV64GC (`LeanRV64D`).
-/
noncomputable section

namespace Lantern.RISCV64.lantern_base64url

open LeanRV64D
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.Base64Url
open Lantern.Contract
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.lantern_base64url

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  stepCount a.n

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

private theorem runEnv_of_entry_adm {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) : RunEnv e m a :=
  ⟨hadm.1, hadm.2, hentry⟩

private theorem bv_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem return_end {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a)
    {f : Lantern.Proofs.RISCV64.Contract.Final} {evs : List Lantern.Proofs.RISCV64.Contract.Event}
    (hexec : e.execRun e.sail e.cpu f.sail f.cpu evs) :
    f.cpu.reg 12#5 = BitVec.ofNat 64 (a.out + encodedLen a.n) := by
  have hrun := runEnv_of_entry_adm hentry hadm
  obtain ⟨fSail, fCpu, hwalk, _, _, _, _, ha2, _⟩ := exec_full hrun
  have hwalk' : ExecWalk e.sail e.cpu fSail fCpu (fullEvents e.base (e.cpu.reg 2#5) m a) := hwalk
  have hexec' : ExecWalk e.sail e.cpu f.sail f.cpu evs := by
    rw [hrun.hfix.2.2.2.2.2.2.2.2.2] at hexec; exact hexec
  obtain ⟨_, hcpu, _⟩ := ExecWalk.unique hexec' hwalk'
  rw [hcpu]; exact ha2

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  have hrun := runEnv_of_entry_adm hentry hadm
  obtain ⟨fSail, fCpu, hwalk, _, _, hfpc, hfmem, _, hfpres⟩ := exec_full hrun
  let f0 : Lantern.Proofs.RISCV64.Contract.Final := ⟨fSail, fCpu⟩
  let evs := fullEvents e.base (e.cpu.reg 2#5) m a
  let run0 := project e fCpu evs
  refine ⟨⟨f0, run0, ⟨evs, by rw [hrun.hfix.2.2.2.2.2.2.2.2.2]; exact hwalk, rfl⟩⟩, ?_⟩
  intro f run hexec
  rcases hexec with ⟨evs', hexec', rfl⟩
  have hexec'' : ExecWalk e.sail e.cpu f.sail f.cpu evs' := by
    rw [← hrun.hfix.2.2.2.2.2.2.2.2.2]; exact hexec'
  obtain ⟨_, hcpu, hevs⟩ := ExecWalk.unique hexec'' hwalk
  subst hevs
  have hproj : project e f.cpu evs = run0 := by rw [hcpu]
  rw [hproj]
  refine ⟨?_, ?_⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := ?_
        noFailedEffects := ?_
        calls := ?_
        stack := ?_
        steps := ?_
        effects := ?_ }
    · -- 1. Reference behaviour: result
      unfold Lantern.Reference.Base64Url.spec
      dsimp only [run0, project]
      apply holdsBytes_of_encodeRange
      intro j hj
      rw [hfmem]
      have hfits : a.out + (bvEncodeRange m a.bytes a.n).length ≤ 2 ^ 64 := by
        rw [bvEncodeRange_length]; exact hentry.2.2.2.2.1
      have hlen : j < (bvEncodeRange m a.bytes a.n).length := by
        rw [bvEncodeRange_length]; exact hj
      have hw := writeMemBytes_read_eq e.cpu.mem (BitVec.ofNat 64 a.out)
        (bvEncodeRange m a.bytes a.n) (by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact hfits) j hlen
      apply UInt8.eq_of_toBitVec_eq
      rw [← bvEncodeRange_eq_at m a.bytes a.n j hj]
      have haddr : BitVec.ofNat 64 (a.out + j) = BitVec.ofNat 64 a.out + BitVec.ofNat 64 j := by
        rw [bv_ofNat_add]
      change (writeMemBytes e.cpu.mem (BitVec.ofNat 64 a.out) (bvEncodeRange m a.bytes a.n)
        (BitVec.ofNat 64 (a.out + j))) = _
      rw [haddr, hw]
    · -- 3. Memory safety: writes
      intro p hp
      dsimp only [run0, project, evs] at hp
      rw [fullEvents_dataBytes_true] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      left
      unfold Lantern.Reference.Base64Url.spec Within
      dsimp only
      have hfits : Fits a.out (encodedLen a.n) := hentry.2.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
      omega
    · -- 3. Memory safety: reads
      intro p hp
      dsimp only [run0, project, evs] at hp
      have hplaced : RAMWindow e.base textSize := by
        rw [← hrun.hfix.2.2.2.2.2.1]; exact hadm.2.placed
      rw [fullEvents_dataBytes_false e m a hrun.hfix.2.1 hplaced] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      left
      unfold Lantern.Reference.Base64Url.spec Within
      dsimp only
      have hfits : Fits a.bytes a.n := hentry.2.2.2.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
      omega
    · -- 1/3. Frame: unchanged outside writable & stack
      intro p hnw _ _
      dsimp only [run0, project]
      rw [hfmem]
      have hfits : Fits a.out (encodedLen a.n) := hentry.2.2.2.2.1
      have hout : ∀ j < (bvEncodeRange m a.bytes a.n).length,
          BitVec.ofNat 64 a.out + BitVec.ofNat 64 j ≠ p := by
        intro j hj heq
        rw [bvEncodeRange_length] at hj
        apply hnw
        unfold Lantern.Reference.Base64Url.spec Within
        dsimp only
        rw [← heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Fits at hfits; omega),
          Nat.mod_eq_of_lt (by unfold Fits at hfits; omega),
          Nat.mod_eq_of_lt (by unfold Fits at hfits; omega)]
        omega
      rw [writeMemBytes_read_ne e.cpu.mem (BitVec.ofNat 64 a.out) p (bvEncodeRange m a.bytes a.n) hout]
      exact hadm.2.memory p
    · -- 2. State preservation: rollback
      intro _ p hp
      cases hp
    · -- 2/7. No failed effects
      intro _; rfl
    · -- 4. Calls
      intro c hc
      dsimp only [run0, project, evs] at hc
      rw [fullEvents_calls] at hc
      cases hc
    · -- 5. Stack bound
      dsimp only [run0, project, evs]
      rw [fullEvents_stackUse]
      exact Nat.le_refl _
    · -- 5. Step bound
      dsimp only [run0, project, evs, stepBound]
      rw [fullEvents_length]
      exact Nat.le_refl _
    · -- 7. Effects
      rfl
  · -- 2. Returned: PC at entry ra & LP64D preserved registers untouched
    dsimp only [machine, Lantern.Proofs.RISCV64.Contract.machine, Returned]
    rw [hcpu]
    refine ⟨hfpc, ?_⟩
    intro r hr
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hfpres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub _ hexec1 hexec2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  have hrun1 := runEnv_of_entry_adm hentry1 hadm1
  have hrun2 := runEnv_of_entry_adm hentry2 hadm2
  obtain ⟨f₁', c₁', hwalk1', _⟩ := exec_full hrun1
  obtain ⟨f₂', c₂', hwalk2', _⟩ := exec_full hrun2
  rcases hexec1 with ⟨evs1, hwalk1, rfl⟩
  rcases hexec2 with ⟨evs2, hwalk2, rfl⟩
  have hwalk1a : ExecWalk e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hrun1.hfix.2.2.2.2.2.2.2.2.2]; exact hwalk1
  have hwalk2a : ExecWalk e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hrun2.hfix.2.2.2.2.2.2.2.2.2]; exact hwalk2
  obtain ⟨_, _, hevs1⟩ := ExecWalk.unique hwalk1a hwalk1'
  obtain ⟨_, _, hevs2⟩ := ExecWalk.unique hwalk2a hwalk2'
  subst hevs1; subst hevs2
  have hplaced1 : RAMWindow e₁.base textSize := by
    rw [← hrun1.hfix.2.2.2.2.2.1]; exact hadm1.2.placed
  have hplaced2 : RAMWindow e₂.base textSize := by
    rw [← hrun2.hfix.2.2.2.2.2.1]; exact hadm2.2.placed
  have hpred : ∀ q : Addr,
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₁ q)) =
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₂ q)) := by
    intro q
    have hst : Lantern.Proofs.RISCV64.Contract.stack e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.stack e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.stack
      rw [hpub.2.2.2.1, hpub.2.2.2.2.2.2.1]
    have him : Lantern.Proofs.RISCV64.Contract.image e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.image e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.image
      rw [hpub.1, hpub.2.1]
    have hs_dec : decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.stack e₁ q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hi_dec : decide (Lantern.Proofs.RISCV64.Contract.image e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.image e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.image e₁ q
      · simp [h, him.mp h]
      · simp [h, mt him.mpr h]
    rw [hs_dec, hi_dec]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project]
    rw [fullEvents_dataBytes_false e₁ m₁ a hrun1.hfix.2.1 hplaced1,
        fullEvents_dataBytes_false e₂ m₂ a hrun2.hfix.2.1 hplaced2]
    congr 1; funext q; exact hpred q
  · dsimp only [project]
    rw [fullEvents_dataBytes_true, fullEvents_dataBytes_true]
    congr 1; funext q; exact hpred q
  · dsimp only [project]
    rw [fullEvents_calls, fullEvents_calls]
  · dsimp only [project]
    rw [fullEvents_length, fullEvents_length]

/-! ## Non-vacuity witness -/

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x81000000, 0, 0x82000000⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize then
    imageCodeBytes[p.toNat - 0x80000000]!
  else
    0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  fillBytes (fillZeros ∅ 0x80000000 0x80000000) 0x80000000 imageCodeBytes

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.bytes
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.n
      else if r = 12#5 then BitVec.ofNat 64 nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem nvSail_view : StateAgrees nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  by_cases hk : 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + textSize
  · have hlen : p.toNat - 0x80000000 < imageCodeBytes.length := by
      rw [imageCodeBytes_length]; omega
    have hhit := fillBytes_get?_hit (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes (p.toNat - 0x80000000) hlen
    rw [show 0x80000000 + (p.toNat - 0x80000000) = p.toNat by omega] at hhit
    rw [hhit]
    dsimp only [nvMem]
    simp only [hk, and_self, ↓reduceIte]
    exact congrArg some (list_getElem!_eq imageCodeBytes (p.toNat - 0x80000000) hlen).symm
  · have hmiss := fillBytes_get?_miss (fillZeros ∅ 0x80000000 0x80000000) 0x80000000
      imageCodeBytes p.toNat (by rw [imageCodeBytes_length]; omega)
    rw [hmiss, fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
    simp [nvMem, hk]

private theorem nvMem_codeLoaded : CodeLoaded nvBase nvMem := by
  intro k hk
  have hts : textSize = 288 := rfl
  have hk288 : k < 288 := by rw [← hts]; exact hk
  have haddr : (nvBase + BitVec.ofNat 64 k).toNat = 0x80000000 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hcond : 0x80000000 ≤ 0x80000000 + k ∧ 0x80000000 + k < 0x80000000 + textSize := by omega
  dsimp only [nvMem]
  rw [haddr]
  simp only [hcond, and_self, ↓reduceIte]
  rw [show 0x80000000 + k - 0x80000000 = k by omega]
  exact list_getElem!_eq imageCodeBytes k (by rw [imageCodeBytes_length]; exact hk)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let e : Lantern.Proofs.RISCV64.Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := textSize
      calleeName := fun _ => ""
      bound := 0
      entryOffset := 0
      board := ScalarBoard nvSail
      view := StateAgrees nvSail nvCpu
      placed := RAMWindow nvBase textSize
      imageRead := CodeLoaded nvBase nvCpu.mem
      canRead := fun a n => decide (RAMWindow a n)
      canWrite := fun a n => decide (RAMWindow a n)
      execRun := ExecWalk }
  have hentry : spec.entry nvMem nvArgs := by
    simp only [spec, nvArgs, encodedLen, Fits, Apart]
    decide
  refine ⟨e, nvMem, nvArgs, hentry, ⟨rfl, rfl, (by decide), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := ⟨by change 0x80000000 ≤ nvBase.toNat; decide,
        by change nvBase.toNat + textSize ≤ 0x100000000; rw [show textSize = 288 from rfl]; decide⟩
      imageRead := nvMem_codeLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change nvSp.toNat % 16 = 0; decide
      stackBound := rfl
      stackRAM := by
        change 0x80000000 + 0 ≤ nvSp.toNat ∧ nvSp.toNat ≤ 0x100000000
        decide
      raEven := by change nvRa.toNat % 2 = 0; decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
  · intro i hi
    simp only [argsList, List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp [e, nvCpu, CPU.reg, argsList, nvArgs]
  · intro x hx
    simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · intro p hp
    unfold Lantern.Proofs.RISCV64.Contract.stack at hp
    change nvSp.toNat - 0 ≤ p.toNat ∧ p.toNat < nvSp.toNat at hp
    omega
  · intro p hp
    simp only [spec, encodedLen, nvArgs, Within] at hp
    omega
  · intro p hp
    unfold Lantern.Proofs.RISCV64.Contract.stack at hp
    change nvSp.toNat - 0 ≤ p.toNat ∧ p.toNat < nvSp.toNat at hp
    omega
  · intro p hp
    simp only [spec, nvArgs, Within] at hp
    omega
  · intro p hp
    simp only [spec, encodedLen, nvArgs, Within] at hp
    omega

end Lantern.RISCV64.lantern_base64url
end
