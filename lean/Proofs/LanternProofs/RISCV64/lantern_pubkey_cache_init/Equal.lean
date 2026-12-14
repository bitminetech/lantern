import LanternProofs.RISCV64.lantern_pubkey_cache_init.Complete
import LanternProofs.RISCV64.lantern_pubkey_cache_init.Witness
import LanternReference.SaturatingSub

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)
open lantern_pubkey_cache_size (wordIn)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private def cacheWrites (a : Args) (n : Nat) : List DataAccess :=
  (fixedWrites a.preset n ++ entryWrites a.preset n).map (fun w => ⟨true, addr (a.cache + w.1), 8⟩)

private def dataSchedule (a : Args) (n : Nat) : List DataAccess :=
  ⟨false, addr a.validators, 8⟩ ::
    (if maxValidators a.preset < n then [] else
      ⟨false, addr a.cache, 8⟩ :: if a.extent < exactSize a.preset n then [] else cacheWrites a n)

private theorem loopAccesses (e : Env) (a : Args) (i n : Nat) :
    (loopTrace e a i n).flatMap Event.accesses =
      (List.range' i n).map (fun j => ⟨true, addr (a.cache + entryStatus a.preset j), 8⟩) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, List.flatMap_append, ih, loopBlock, plain, List.flatMap_cons,
      List.flatMap_nil, List.nil_append, List.singleton_append, List.range'_succ, List.map_cons]

private theorem schedule (e : Env) (a : Args) (n : Nat) :
    (trace e a n).flatMap Event.accesses = dataSchedule a n := by
  by_cases ho : maxValidators a.preset < n
  · rw [trace, dataSchedule, ite_eq_left ho, ite_eq_left ho]
    rfl
  · by_cases hs : a.extent < exactSize a.preset n
    · rw [trace, dataSchedule, ite_eq_right ho, ite_eq_right ho, ite_eq_left hs, ite_eq_left hs]
      rfl
    · rw [trace, dataSchedule, ite_eq_right ho, ite_eq_right ho, ite_eq_right hs, ite_eq_right hs]
      simp only [List.flatMap_append, loopAccesses, cacheWrites, entryWrites, List.range_eq_range',
        List.map_append, List.map_map, Function.comp_def]
      simp only [prefixEvents, extentEvents, fixedEvents, cursorEvents, Exit.events,
        plain, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.singleton_append, List.cons_append,
        List.append_nil, fixedWrites, List.map_cons, List.map_nil]

private theorem addressesInWord {base : Nat} {write : Bool} {p : Reference.Address}
    (hf : Fits base 8) (hp : p ∈ (⟨write, addr base, 8⟩ : DataAccess).addresses) : Within base 8 p := by
  change p ∈ (List.range 8).map (fun j => addr base + addr j) at hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  exact wordIn hf (List.mem_range.mp hj)

private theorem accessesAllowed {e : Env} {m : Reference.Memory} {a : Args} (he : Entry m a)
    {write : Bool} {p : Reference.Address}
    (h : p ∈ dataBytes e write (trace e a (u64At m a.validators))) :
    if write then writable m a p else readable m a p := by
  unfold dataBytes at h
  rw [schedule] at h
  obtain ⟨acc, ha, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨ha, hwrite⟩ := List.mem_filter.mp ha
  have hw : acc.write = write := by simpa using hwrite
  let n := u64At m a.validators
  change acc ∈ dataSchedule a n at ha
  rw [dataSchedule, List.mem_cons] at ha
  rcases ha with rfl | ha
  · cases hw.symm
    exact Or.inl (addressesInWord he.validatorsFit hp)
  · by_cases ho : maxValidators a.preset < n
    · simp only [ho, ite_true, List.not_mem_nil] at ha
    · simp only [ho, ite_false, List.mem_cons] at ha
      rcases ha with rfl | ha
      · cases hw.symm
        have hf : Fits a.cache 8 := by
          have h1 := he.cacheFit
          have h2 := he.headerFit
          unfold Fits at *
          omega
        exact Or.inr (addressesInWord hf hp)
      · by_cases hs : a.extent < exactSize a.preset n
        · simp only [hs, ite_true, List.not_mem_nil] at ha
        · simp only [hs, ite_false, cacheWrites] at ha
          obtain ⟨w, hw', rfl⟩ := List.mem_map.mp ha
          cases hw.symm
          have hsize : exactSize a.preset n ≤ a.extent := Nat.le_of_not_gt hs
          have ok := wordWithin hsize (base := a.cache) hw'
          have hf : Fits (a.cache + w.1) 8 := by
            have hc := he.cacheFit
            have hbound := ok.2.2.1
            unfold Fits at *
            omega
          exact ok.2.2.2 _ (addressesInWord hf hp)

private theorem loopCalls (e : Env) (a : Args) (i n : Nat) :
    calls e (loopTrace e a i n) = [] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    unfold calls at *
    simp only [loopTrace, List.filterMap_append, ih, List.append_nil]
    rfl

private theorem callsNil (e : Env) (a : Args) (n : Nat) : calls e (trace e a n) = [] := by
  have append (x y : List Event) : calls e (x ++ y) = calls e x ++ calls e y :=
    List.filterMap_append
  by_cases ho : maxValidators a.preset < n
  · rw [trace, ite_eq_left ho]
    rfl
  · by_cases hs : a.extent < exactSize a.preset n
    · rw [trace, ite_eq_right ho, ite_eq_left hs]
      rfl
    · rw [trace, ite_eq_right ho, ite_eq_right hs]
      simp only [append, loopCalls, List.nil_append, List.append_nil]
      rfl

private theorem loopStack (e : Env) (a : Args) (i n k : Nat) :
    ((loopTrace e a i n).map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max k = k := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [loopTrace, List.map_append, List.foldl_append, loopBlock, plain, List.map_cons,
      List.map_nil, BitVec.sub_self, BitVec.toNat_ofNat, List.foldl_cons, List.foldl_nil, Nat.mod_zero,
      Nat.zero_mod, Nat.max_zero, ih]

private theorem stackZero (e : Env) (a : Args) (n : Nat) : stackUse e (trace e a n) = 0 := by
  unfold stackUse
  by_cases ho : maxValidators a.preset < n
  · rw [trace, ite_eq_left ho]
    simp only [prefixEvents, Exit.events, plain, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Nat.max_zero]
  · by_cases hs : a.extent < exactSize a.preset n
    · rw [trace, ite_eq_right ho, ite_eq_left hs]
      simp only [prefixEvents, extentEvents, Exit.events, plain, List.map_append, List.map_cons, List.map_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Nat.max_zero]
    · rw [trace, ite_eq_right ho, ite_eq_right hs]
      simp only [List.map_append, List.foldl_append, loopStack]
      simp only [prefixEvents, extentEvents, fixedEvents, cursorEvents, Exit.events, plain,
        List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
        BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Nat.max_zero]

private theorem loopTrace_len (e : Env) (a : Args) (i n : Nat) : (loopTrace e a i n).length = 4 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [loopTrace, List.length_append, ih]
    change 4 + 4 * n = 4 * (n + 1)
    omega

private theorem traceLength (e : Env) (a : Args) (n : Nat) :
    (trace e a n).length ≤ 34 + 4 * n := by
  by_cases ho : maxValidators a.preset < n
  · rw [trace, ite_eq_left ho]
    simp [prefixEvents, Exit.events]
    omega
  · by_cases hs : a.extent < exactSize a.preset n <;>
      simp [trace, ho, hs, prefixEvents, extentEvents, fixedEvents, cursorEvents, Exit.events, loopTrace_len] <;> omega

private theorem witnesses (e : Env) (m : Reference.Memory) (a : Args) (r : Lantern.Contract.Run)
    (hr : result m a r.status r.after) (hw : ∀ p ∈ r.writes, writable m a p)
    (hd : ∀ p ∈ r.reads, readable m a p)
    (hf : ∀ p, ¬writable m a p → r.after p = m p)
    (hc : r.calls = []) (he : r.effects = []) (hs : r.stack = 0) (hn : r.steps ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a r := by
  refine ⟨hr, fun p hp => .inl (hw p hp), fun p hp => .inl (hd p hp), fun p hp _ _ => hf p hp,
    fun _ _ h => h.elim, fun _ => he, ?_, ?_, hn, he⟩
  · intro c h
    rw [hc] at h
    exact (List.not_mem_nil h).elim
  · rw [hs]
    exact Nat.zero_le _

private theorem projectStatus (e : Env) (f : CPU) (es : List Event) :
    (project e f es).status = (f.reg 10).toNat := rfl

private theorem projectAfter (e : Env) (f : CPU) (es : List Event) :
    (project e f es).after = f.mem := rfl

private theorem projectWrites (e : Env) (f : CPU) (es : List Event) :
    (project e f es).writes = dataBytes e true es := rfl

private theorem projectReads (e : Env) (f : CPU) (es : List Event) :
    (project e f es).reads = dataBytes e false es := rfl

private theorem projectCalls (e : Env) (f : CPU) (es : List Event) :
    (project e f es).calls = calls e es := rfl

private theorem projectStack (e : Env) (f : CPU) (es : List Event) :
    (project e f es).stack = stackUse e es := rfl

private theorem projectSteps (e : Env) (f : CPU) (es : List Event) :
    (project e f es).steps = es.length := rfl

private theorem projectGuarantees (e : Env) (m : Reference.Memory) (a : Args) (r : Replay e m a)
    (he : Entry m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (trace e a (u64At m a.validators))) := by
  let es := trace e a (u64At m a.validators)
  let run := project e r.final.cpu es
  change spec.Guarantees .riscv64 stepBound (stack e) m a run
  have hc : run.calls = [] := (projectCalls e r.final.cpu es).trans (callsNil e a (u64At m a.validators))
  have hs : run.stack = 0 := (projectStack e r.final.cpu es).trans (stackZero e a (u64At m a.validators))
  have hn : run.steps ≤ stepBound m a := by
    rw [show run.steps = es.length from projectSteps e r.final.cpu es]
    exact traceLength e a (u64At m a.validators)
  refine witnesses e m a run ?_ ?_ ?_ ?_ hc rfl hs hn
  · rw [show run.status = _ from projectStatus e r.final.cpu es, show run.after = _ from projectAfter e r.final.cpu es]
    exact (result_iff _ _ _ _).2 ⟨r.status, r.memory⟩
  · rw [show run.writes = _ from projectWrites e r.final.cpu es]
    intro p hp
    exact accessesAllowed he hp
  · rw [show run.reads = _ from projectReads e r.final.cpu es]
    intro p hp
    exact accessesAllowed he hp
  · rw [show run.after = _ from projectAfter e r.final.cpu es]
    intro p h
    rw [r.memory]
    exact outputUnchanged m a p h

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := allExecution ha he
  let es := trace e a (u64At m a.validators)
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walked
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run ex
  obtain ⟨hf, hr⟩ := agreeTrace ha r ex
  exact ⟨hr.symm ▸ projectGuarantees e m a r he, hf.symm ▸ r.abi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨re₁⟩ := allExecution ha₁ he₁
  obtain ⟨re₂⟩ := allExecution ha₂ he₂
  obtain ⟨_, hr₁⟩ := agreeTrace ha₁ re₁ ex₁
  obtain ⟨_, hr₂⟩ := agreeTrace ha₂ re₂ ex₂
  rw [hr₁, hr₂]
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have h : readable m₁ a (addr (a.validators + j)) := by
      apply Or.inl
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact wordIn he₁.validatorsFit hj
    exact hmem _ h (fun ns => ns h)
  change Env at e₁ e₂
  obtain ⟨hbase, hbytes, _, hstack, _, _, hsp, _⟩ := hpub
  have hlo (i n : Nat) : loopTrace e₁ a i n = loopTrace e₂ a i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [loopTrace, ih, loopBlock, plain, hbase, hsp]
  have hevs : trace e₁ a (u64At m₁ a.validators) = trace e₂ a (u64At m₂ a.validators) := by
    simp only [hn, trace, prefixEvents, extentEvents, fixedEvents, cursorEvents, Exit.events, plain, hbase, hsp, hlo]
  have hfilter : (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    funext p
    have hs : stack e₁ p ↔ stack e₂ p := by
      unfold stack
      rw [hsp, hstack]
    have hi : image e₁ p ↔ image e₂ p := by
      unfold image
      rw [hbase, hbytes]
    have congrDecision {x y : Prop} [Decidable x] [Decidable y] (same : x ↔ y) : decide x = decide y := by
      by_cases hx : x
      · rw [decide_eq_true hx, decide_eq_true (same.1 hx)]
      · rw [decide_eq_false_iff_not.mpr hx, decide_eq_false_iff_not.mpr (fun hy => hx (same.2 hy))]
    rw [congrDecision hs, congrDecision hi]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]
    rw [hevs, hfilter]
  · dsimp only [project, dataBytes]
    rw [hevs, hfilter]
  · rw [projectCalls, projectCalls, callsNil, callsNil]
  · rw [projectSteps, projectSteps, hevs]

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

namespace Lantern.RISCV64.lantern_pubkey_cache_init

open Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
open Lantern.Reference.PubkeyCacheInit

theorem equal : spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_pubkey_cache_init.equal
theorem publicTrace : spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_pubkey_cache_init.publicTrace
theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_pubkey_cache_init.nonVacuity

end Lantern.RISCV64.lantern_pubkey_cache_init
