import LanternProofs.RISCV64.lantern_committee_cache_size.Replay
import LanternProofs.RISCV64.lantern_committee_cache_size.Witness
import LanternReference.SaturatingSub

namespace Lantern.RISCV64.lantern_committee_cache_size

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private abbrev visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (stack e p) && !decide (image e p)

private theorem accessIsWord {b : Addr} {q : Lantern.Reference.Address} {w : Bool}
    (hf : Fits b.toNat 8) (hq : q ∈ (DataAccess.addresses ⟨w, b, 8⟩)) :
    Within b.toNat 8 q := by
  change q ∈ (List.range 8).map (fun i => b + addr i) at hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hh := fitsWord hf (List.mem_range.mp hi)
  rwa [show addr b.toNat = b by change BitVec.ofNat 64 _ = _; simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hh

private theorem slotFiltered (e : Env) (w : Bool) (m : Lantern.Reference.Memory) (a : Args)
    (h : admitted e m a) :
    ((DataAccess.addresses ⟨w, frameSlot e, 8⟩).filter (visible e)) = [] := by
  obtain ⟨hf, _, hs⟩ := frameProps h.1
  rw [List.filter_eq_nil_iff]
  intro q hq
  simp [hs q (accessIsWord hf.noWrap hq)]

private theorem observedAccess (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).flatMap Event.accesses =
      [⟨true, frameSlot e, 8⟩, ⟨false, addr a.validators, 8⟩] ++
      (if ok m a then [⟨true, addr a.size, 8⟩] else []) ++ [⟨false, frameSlot e, 8⟩] := by
  by_cases h : ok m a <;> simp [events, prefixEvents, frameEvents, guardEvents, successEvents, suffixEvents, h]

private theorem observedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : admitted e m a) :
    dataBytes e false (events e m a) =
      (DataAccess.addresses ⟨false, addr a.validators, 8⟩).filter (visible e) := by
  unfold dataBytes
  rw [observedAccess]
  by_cases hn : ok m a <;> simp [hn, List.filter_append, List.flatMap_append, slotFiltered e false m a h]

private theorem observedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : admitted e m a) :
    dataBytes e true (events e m a) =
      if ok m a then (DataAccess.addresses ⟨true, addr a.size, 8⟩).filter (visible e) else [] := by
  unfold dataBytes
  rw [observedAccess]
  by_cases hn : ok m a <;> simp [hn, List.filter_append, List.flatMap_append, slotFiltered e true m a h]

private theorem observedCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (events e m a) = [] := by
  by_cases h : ok m a <;> simp [calls, events, prefixEvents, frameEvents, guardEvents, successEvents, suffixEvents, h]

private theorem observedStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    stackUse e (events e m a) ≤ 32 := by
  have hsp : e.cpu.reg 2#5 - frameSP e = 32#64 := by unfold frameSP; bv_omega
  have ht : (e.cpu.reg 2 - frameSP e).toNat = 32 := congrArg BitVec.toNat hsp
  have hz : (e.cpu.reg 2 - e.cpu.reg 2#5).toNat = 0 := by
    change (e.cpu.reg 2 - e.cpu.reg 2).toNat = 0
    rw [BitVec.sub_self]
    rfl
  by_cases h : ok m a <;>
    simp only [stackUse, events, prefixEvents, frameEvents, guardEvents, successEvents, suffixEvents, h, ite_true, ite_false,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      ht, hz, Nat.max_self, Nat.zero_le, Nat.max_eq_left] <;> decide

private theorem observedSteps (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (events e m a).length ≤ stepBound m a := by
  by_cases h : ok m a <;> simp [events, prefixEvents, frameEvents, guardEvents, successEvents, suffixEvents, stepBound, h]

private theorem execution_eq (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (h : exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e m a) := by
  obtain ⟨trace, walked, projected⟩ := h
  obtain ⟨hm, hcpu, rfl⟩ := walked.unique r.walked
  have hf : f = r.final := by
    calc f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, f.cpu⟩ := congrArg (fun s => Final.mk s f.cpu) hm
      _ = ⟨r.final.sail, r.final.cpu⟩ := congrArg (Final.mk r.final.sail) hcpu
      _ = r.final := by cases r.final; rfl
  exact ⟨hf, by simpa only [hf] using projected⟩

private theorem checkedOutcome (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    result m a (r.final.cpu.reg 10#5).toNat r.final.cpu.mem := by
  rw [r.status, r.after]
  by_cases h : ok m a
  · simp only [resultMem, h, ite_true]
    have hf := (fits_iff _ _).2 h
    apply (result_ok hf).2
    refine ⟨rfl, hf, ?_⟩
    rw [u64At_store64Mem _ _ _ he.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  · simp only [resultMem, h, ite_false]
    apply (result_overflow (fun hs => h ((fits_iff _ _).1 hs))).2
    refine ⟨rfl, fun i hi => ?_⟩
    have hq : Within a.size 8 (addr (a.size + i)) := by
      change Within a.size 8 (BitVec.ofNat 64 (a.size + i))
      rw [BitVec.ofNat_add]; exact fitsWord he.2.2.2.1 hi
    exact (frameOutside ha.1 _ (fun hs => (ha.1.stackApart _ hs).2.2 hq)).trans (ha.1.memory _)

private theorem checkedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) :
    ∀ q ∈ dataBytes e true (events e m a), writable m a q ∨ spec.resourceFootprint m a q := by
  intro q hq
  rw [observedWrites e m a ha] at hq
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
  rw [observedReads e m a ha] at hq
  have hf := he.2.1
  have hz : (addr a.validators).toNat = a.validators := Nat.mod_eq_of_lt (by unfold Fits at hf; omega)
  have hr := accessIsWord (by rw [hz]; exact hf) (List.mem_filter.mp hq).1
  apply Or.inl
  change Within a.validators 8 q
  simpa only [hz] using hr

private theorem checkedOutside (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a)
    (q : Lantern.Reference.Address) (hw : ¬writable m a q) (hs : ¬stack e q) :
    r.final.cpu.mem q = m q := by
  rw [r.after]
  have hframe := (frameOutside ha.1 q hs).trans (ha.1.memory q)
  by_cases h : ok m a
  · simp only [resultMem, h, ite_true]
    exact (store64Mem_outside _ _ _ he.2.2.2.1 _ hw).trans hframe
  · simpa only [resultMem, h, ite_false] using hframe

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e m a)) := by
  constructor
  · exact checkedOutcome e m a he ha r
  · simpa only [project, spec] using checkedWrites e m a he ha
  · simpa only [project, spec] using checkedReads e m a he ha
  · intro q hw _ hs
    exact checkedOutside e m a he ha r q hw hs
  · intro _ q hq
    exact hq.elim
  · intros; rfl
  · intro c hc
    simp only [project, observedCalls, List.not_mem_nil] at hc
  · simpa only [project, spec] using observedStack e m a
  · simpa only [project] using observedSteps e m a
  · rfl

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨rr⟩ := replay e m a ha he
  refine ⟨⟨rr.final, project e rr.final.cpu _, ⟨_, rr.walked, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, ht⟩ := execution_eq e m a rr hx
  rw [hf, ht]
  exact ⟨projectedGuarantees e m a he ha rr, rr.returned, rr.raPreserved, rr.systemPreserved⟩

theorem sameEvents (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (be : e₁.base = e₂.base) (se : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5)
    (ve : u64At m₁ a.validators = u64At m₂ a.validators) :
    events e₁ m₁ a = events e₂ m₂ a := by
  have hh : ok m₁ a ↔ ok m₂ a := by simp only [ok, ve]
  by_cases h : ok m₁ a
  · simp only [events, h, hh.mp h, ite_true, prefixEvents, frameEvents, guardEvents, successEvents, suffixEvents, frameSP, frameSlot, be, se]
  · have hn : ¬ok m₂ a := fun h' => h (hh.mpr h')
    simp only [events, h, hn, ite_false, prefixEvents, frameEvents, guardEvents, suffixEvents, frameSP, frameSlot, be, se]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hpub hmem hx₁ hx₂
  change Env at e₁ e₂
  change Final at f₁ f₂
  obtain ⟨re₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨re₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hrun₁⟩ := execution_eq e₁ m₁ a re₁ hx₁
  obtain ⟨_, hrun₂⟩ := execution_eq e₂ m₂ a re₂ hx₂
  have hv : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro i hi
    have hh : Within a.validators 8 (addr (a.validators + i)) := by
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + i))
      rw [BitVec.ofNat_add]; exact fitsWord he₁.2.1 hi
    exact hmem _ hh (fun h => h hh)
  rcases hpub with ⟨hb, ht, _, hstack, _, _, hsp, _⟩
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

end Lantern.RISCV64.lantern_committee_cache_size
