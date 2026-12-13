import LanternProofs.ARM64.lantern_committee_cache_size.Replay
import LanternReference.SaturatingSub
import LanternProofs.ARM64.lantern_committee_cache_size.ABI

namespace Lantern.Proofs.ARM64.lantern_committee_cache_size

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private abbrev visible (e : Env) (q : Lantern.Reference.Address) : Bool :=
  !decide (stack e q) && !decide (image e q)

private theorem accessIsWord {b : BitVec 64} {q : Lantern.Reference.Address} {w : Bool}
    (hf : Fits b.toNat 8) (hq : q ∈ (DataAccess.addresses ⟨w, b, 8⟩)) :
    Within b.toNat 8 q := by
  change q ∈ (List.range 8).map (fun i => b + addr i) at hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hh := wordAddr hf (List.mem_range.mp hi)
  rwa [show addr b.toNat = b by simp] at hh

private theorem slotFiltered (e : Env) (b : BitVec 64) (w : Bool)
    (hf : Fits b.toNat 8) (hs : ∀ q, Within b.toNat 8 q → stack e q) :
    ((DataAccess.addresses ⟨w, b, 8⟩).filter (visible e)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp [hs q (accessIsWord hf hq)]

private theorem observedAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses =
      [⟨true, spFrame e.state, 8⟩, ⟨true, spFrame e.state + 8, 8⟩, ⟨false, addr a.validators, 8⟩] ++
      (if ok m a then [⟨true, addr a.size, 8⟩] else []) ++
      [⟨false, spFrame e.state, 8⟩, ⟨false, spFrame e.state + 8, 8⟩] := by
  by_cases h : ok m a <;> simp [events, prefixEvents, successEvents, suffixEvents, h, List.range_succ]

private theorem observedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m) :
    dataBytes e false (events e m a) =
      (DataAccess.addresses ⟨false, addr a.validators, 8⟩).filter (visible e) := by
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots h.stackBytes h.stackRoom
  unfold dataBytes
  rw [observedAccess]
  by_cases hn : ok m a <;> simp [hn, List.filter_append, List.flatMap_append,
    slotFiltered e _ false h0 hs0, slotFiltered e _ false h1 hs1]

private theorem observedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : Admissible (argsList a) 32 (readable m a) (writable m a) e m) :
    dataBytes e true (events e m a) =
      if ok m a then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (visible e) else [] := by
  obtain ⟨h0, h1, hs0, hs1⟩ := frameSlots h.stackBytes h.stackRoom
  unfold dataBytes
  rw [observedAccess]
  by_cases hn : ok m a <;> simp [hn, List.filter_append, List.flatMap_append,
    slotFiltered e _ true h0 hs0, slotFiltered e _ true h1 hs1]

private theorem observedCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (events e m a) = [] := by
  by_cases h : ok m a <;> simp [calls, events, prefixEvents, successEvents, suffixEvents, h, List.range_succ]

private theorem observedStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    stackUse e (events e m a) ≤ 32 := by
  have hsp : e.state.sp - spFrame e.state = 32 := by unfold spFrame; bv_omega
  apply stackUse_le_of_all
  intro ev hev
  have hlow : ev.low = spFrame e.state ∨ ev.low = e.state.sp := by
    by_cases h : ok m a <;>
      simp [events, prefixEvents, successEvents, suffixEvents, h, List.range_succ] at hev <;>
      first
      | rcases hev with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he] <;> simp
      | rcases hev with he | he | he | he | he | he | he | he | he | he | he | he <;> rw [he] <;> simp
  rcases hlow with ht | ht <;> simp [ht, hsp]

private theorem observedSteps (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  by_cases h : ok m a <;> simp [events, prefixEvents, successEvents, suffixEvents, stepBound, h]

private theorem execution_eq (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (r : Replay e m a) {f : State} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (events e m a) := by
  obtain ⟨trace, walked, projected⟩ := h
  obtain ⟨rfl, rfl⟩ := walked.unique r.walked
  exact ⟨rfl, projected⟩

private theorem outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (rr : Replay e m a) :
    result m a (project e rr.final (events e m a)).status (project e rr.final (events e m a)).after := by
  change result m a (rr.final.readReg64 (r 0)).toNat rr.final.mem.read8
  rw [rr.status, rr.memory]
  by_cases h : ok m a
  · simp only [resultMem, h, ite_true]
    have hf := (fits_iff _ _).2 h
    apply (result_ok hf).2
    refine ⟨rfl, hf, ?_⟩
    rw [readLE_write64 _ _ _ he.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  · simp only [resultMem, h, ite_false]
    apply (result_overflow (fun hs => h ((fits_iff _ _).1 hs))).2
    refine ⟨rfl, fun i hi => ?_⟩
    have hq : Within a.size 8 (addr (a.size + i)) := by
      change Within a.size 8 (BitVec.ofNat 64 (a.size + i))
      rw [BitVec.ofNat_add]; exact wordAddr he.2.2.2.1 hi
    have ho : ¬stack e (addr (a.size + i)) := fun hs => (ha.2.stackApart _ hs).2.2 hq
    exact ((frameWrite ha.2.stackBytes ha.2.stackRoom).outside _ ho).trans (ha.2.memory _)

private theorem outside (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a)
    (q : Lantern.Reference.Address) (hw : ¬writable m a q) (hs : ¬stack e q) :
    r.final.mem.read8 q = m q := by
  rw [r.memory]
  have hf := (frameWrite ha.2.stackBytes ha.2.stackRoom).outside q hs
  have hframe := hf.trans (ha.2.memory q)
  by_cases h : ok m a
  · simp only [resultMem, h, ite_true]
    exact (read8_write64_outside _ _ he.2.2.2.1 _ _ hw).trans hframe
  · simpa only [resultMem, h, ite_false] using hframe

private theorem checkedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    ∀ q ∈ dataBytes e true (events e m a), writable m a q ∨ spec.resourceFootprint m a q := by
  intro q hq
  rw [observedWrites e m a ha.2] at hq
  by_cases h : ok m a
  · rw [ite_eq_left h] at hq
    have hf := he.2.2.2.1
    have hz : (addr a.size).toNat = a.size := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
    have hw := accessIsWord (by rw [hz]; exact hf) (List.mem_filter.mp hq).1
    apply Or.inl
    change Within a.size 8 q
    simpa only [hz] using hw
  · simp [h] at hq

private theorem checkedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    ∀ q ∈ dataBytes e false (events e m a),
      readable m a q ∨ writable m a q ∨ spec.resourceFootprint m a q := by
  intro q hq
  rw [observedReads e m a ha.2] at hq
  have hf := he.2.1
  have hz : (addr a.validators).toNat = a.validators := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
  have hr := accessIsWord (by rw [hz]; exact hf) (List.mem_filter.mp hq).1
  apply Or.inl
  change Within a.validators 8 q
  simpa only [hz] using hr

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (rr : Replay e m a) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e rr.final (events e m a)) := by
  constructor
  · exact outcome e m a he ha rr
  · simpa only [project, spec] using checkedWrites e m a he ha
  · simpa only [project, spec] using checkedReads e m a he ha
  · intro q hw _ hs
    exact outside e m a he ha rr q hw hs
  · intro _ q hq
    exact hq.elim
  · intros; rfl
  · intro c hc
    simp only [project, observedCalls, List.not_mem_nil] at hc
  · simpa only [project, spec] using observedStack e m a
  · simpa only [project] using observedSteps e m a
  · rfl

theorem equal : spec.Equal .arm64 stepBound abiMachine := by
  intro e m a he ha
  change Env at e
  obtain ⟨rr⟩ := replay e m a ha he
  let projected := project e rr.final (events e m a)
  have hex : Exec e rr.final projected := ⟨_, rr.walked, rfl⟩
  refine ⟨⟨rr.final, projected, hex⟩, ?_⟩
  intro f run hex'
  change State at f
  obtain ⟨hf, hr⟩ := execution_eq e m a rr hex'
  rw [hf, hr]
  exact ⟨projectedGuarantees e m a he ha rr, rr.returnAbi, rr.linkRegister, rr.vectors, rr.fpStatus⟩

theorem sameEvents (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (be : e₁.base = e₂.base) (se : e₁.state.sp = e₂.state.sp)
    (ve : u64At m₁ a.validators = u64At m₂ a.validators) :
    events e₁ m₁ a = events e₂ m₂ a := by
  have hh : ok m₁ a ↔ ok m₂ a := by simp only [ok, ve]
  by_cases h : ok m₁ a
  · simp only [events, h, hh.mp h, ite_true, prefixEvents, successEvents, suffixEvents, spFrame, be, se]
  · have hn : ¬ok m₂ a := fun h' => h (hh.mpr h')
    simp only [events, h, hn, ite_false, prefixEvents, suffixEvents, spFrame, be, se]

theorem publicTrace : spec.PublicTrace abiMachine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hpub hmem hx₁ hx₂
  change Env at e₁ e₂
  change State at f₁ f₂
  obtain ⟨re₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨re₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hrun₁⟩ := execution_eq e₁ m₁ a re₁ hx₁
  obtain ⟨_, hrun₂⟩ := execution_eq e₂ m₂ a re₂ hx₂
  have hv : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have hh : Within a.validators 8 (addr (a.validators + j)) := by
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]; exact wordAddr he₁.2.1 hj
    exact hmem _ hh (fun h => h hh)
  rcases hpub with ⟨hb, ht, _, hstack, _, hsp, _⟩
  have hh := sameEvents e₁ e₂ m₁ m₂ a hb hsp hv
  have hviz : visible e₁ = visible e₂ := by
    funext q
    have hs : stack e₁ q ↔ stack e₂ q := by unfold stack; rw [hstack, hsp]
    have hi : image e₁ q ↔ image e₂ q := by unfold image; rw [hb, ht]
    unfold visible
    rw [decide_eq_decide.mpr hs, decide_eq_decide.mpr hi]
  have bytes (write : Bool) : dataBytes e₁ write (events e₁ m₁ a) = dataBytes e₂ write (events e₂ m₂ a) := by
    unfold dataBytes
    change List.filter (visible e₁) _ = List.filter (visible e₂) _
    rw [hh, hviz]
  have hc := (observedCalls e₁ m₁ a).trans (observedCalls e₂ m₂ a).symm
  have ht' := congrArg List.length hh
  rw [hrun₁, hrun₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simpa only [project] using bytes false
  · simpa only [project] using bytes true
  · simpa only [project] using hc
  · simpa only [project] using ht'

private def sample : Args := ⟨.minimal, .phase0, 0x2000, 0x2010⟩
private def sampleBase : BitVec 64 := 0x478410
private def sampleResume : BitVec 64 := 0x438c94
private def sampleSp : BitVec 64 := 0x3000
private def sampleProg : Program := Program.ofWords sampleBase (presetWords sample.preset).toList
private def sampleMem : Arm64.Memory :=
  { cells := fun q =>
      (mkCodeMem sampleBase sampleProg).cells q |>.orElse (fun _ => some (some Perm.rw, 0#8)) }
private def sampleEnv : Env :=
  { state := { regs := { regs := fun k => if k = 0#5 then addr sample.validators else
                 if k = 1#5 then addr sample.size else if k = 30#5 then sampleResume else 0#64 }
               sp := sampleSp, pc := sampleBase, mem := sampleMem, status := .Running }
    prog := sampleProg, base := sampleBase, textBytes := 60, calleeName := fun _ => ""
    mkEvent := mkEvent, stackBytes := 32, entryOffset := 0 }

private theorem samplePermission (q : Lantern.Reference.Address) (h : ¬image sampleEnv q) :
    sampleMem.canRead q 1 = true ∧ sampleMem.canWrite q 1 = true := by
  have he : (mkCodeMem sampleBase sampleProg).cells q = none := by
    have hn : ¬(sampleBase.toNat ≤ q.toNat ∧ q.toNat < sampleBase.toNat + sampleProg.code.length) := h
    simp only [mkCodeMem, hn, dite_false]
  have hz : sampleMem.cells q = some (some Perm.rw, 0#8) := by simp [sampleMem, he]
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hz, Perm.rw]
  exact ⟨rfl, rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ abiMachine.admissible e m a := by
  refine ⟨sampleEnv, sampleMem.read8, sample, ?_, ?_⟩
  · change 8192 % 8 = 0 ∧ Fits 8192 8 ∧ 8208 % 8 = 0 ∧ Fits 8208 8 ∧ Apart 8208 8 8192 8
    refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits; decide, ?_⟩
    unfold Apart
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl⟩, ?_⟩
    · exact ⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl⟩
    · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
        by decide, ?_, ?_, ?_, ?_, ?_⟩
      · change sampleProg.CodeLoaded sampleMem
        have H : sampleProg.CodeLoaded (mkCodeMem sampleBase sampleProg) :=
          mkCodeMem_codeLoaded sampleBase (presetWords sample.preset) (by decide) (by decide)
        rw [Program.CodeLoaded] at H ⊢
        refine ⟨H.1, H.2.1, fun i hi => ?_⟩
        let q := sampleProg.base + addr i
        have hp := (H.2.2 i hi).2.1
        have he : sampleMem.cells q = (mkCodeMem sampleBase sampleProg).cells q := by
          have hc : (mkCodeMem sampleBase sampleProg).cells q ≠ none := by
            intro hc
            change (mkCodeMem sampleBase sampleProg).perm q = some Perm.rx at hp
            simp [Arm64.Memory.perm, hc] at hp
          cases hh : (mkCodeMem sampleBase sampleProg).cells q with
          | none => contradiction
          | some x => simp [sampleMem, hh]
        obtain ⟨r, p, n⟩ := H.2.2 i hi
        change sampleMem.read8 q = sampleProg.code[i] ∧ sampleMem.perm q = some Perm.rx ∧
          sampleMem.isLazyFree q = false
        change (mkCodeMem sampleBase sampleProg).read8 q = sampleProg.code[i] at r
        change (mkCodeMem sampleBase sampleProg).perm q = some Perm.rx at p
        change (mkCodeMem sampleBase sampleProg).isLazyFree q = false at n
        exact ⟨by simpa only [Arm64.Memory.read8, he] using r,
          by simpa only [Arm64.Memory.perm, he] using p,
          by simpa only [Arm64.Memory.isLazyFree, he] using n⟩
      · intro i hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => simp [argsList] at hi; omega
      · intro q hq
        simp [argsList, sample] at hq
        rcases hq with rfl | rfl <;> decide
      · intro q hs
        change 12288 - 32 ≤ q.toNat ∧ q.toNat < 12288 at hs
        change ¬Within 0x478410 60 q ∧ ¬Within 8192 8 q ∧ ¬Within 8208 8 q
        unfold Within
        omega
      · intro q hq
        change Within 8208 8 q at hq
        change ¬Within 0x478410 60 q
        unfold Within at *
        omega
      · intro q hs
        apply samplePermission
        change 12288 - 32 ≤ q.toNat ∧ q.toNat < 12288 at hs
        change ¬Within 0x478410 60 q
        unfold Within
        omega
      · intro q hs
        apply (samplePermission q ?_).1
        change Within 8192 8 q at hs
        change ¬Within 0x478410 60 q
        unfold Within at *
        omega
      · intro q hs
        apply samplePermission
        change Within 8208 8 q at hs
        change ¬Within 0x478410 60 q
        unfold Within at *
        omega

end Lantern.Proofs.ARM64.lantern_committee_cache_size

namespace Lantern.ARM64.lantern_committee_cache_size

abbrev abiMachine := Lantern.Proofs.ARM64.lantern_committee_cache_size.abiMachine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_committee_cache_size.stepBound

theorem equal : Lantern.Reference.CommitteeCacheSize.spec.Equal .arm64 stepBound abiMachine :=
  Lantern.Proofs.ARM64.lantern_committee_cache_size.equal

theorem publicTrace : Lantern.Reference.CommitteeCacheSize.spec.PublicTrace abiMachine :=
  Lantern.Proofs.ARM64.lantern_committee_cache_size.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeCacheSize.spec.entry m a ∧ abiMachine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_committee_cache_size.nonVacuity

end Lantern.ARM64.lantern_committee_cache_size
