import LanternProofs.X86_64.lantern_zero_deltas.SuccessTrace

namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

attribute [local irreducible] count Zero.count

abbrev done (e : Env) (f : Cpu) := frameReturn e (atPC e f 81)

theorem successfulReturned (e : Env) (m : Memory) (a : Args) (c : Val) (f : Cpu)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hf : Returned (leafEnv e m a c) f)
    (hfloat : Lantern.Proofs.X86_64.lantern_zero.floatState f =
      Lantern.Proofs.X86_64.lantern_zero.floatState (entered e m a c)) :
    machine.returned e (done e f) := by
  have habe := callEntryABI e m a c ha
  refine ⟨⟨rfl, ?_, ?_, hf.2.2.2⟩, hfloat.trans habe.2⟩
  · change ((f.regs).set .rsp (sp e + 8)).get .rsp = sp e + 8
    exact Regs.get_set_same _ _ _
  · intro g hg
    have hsp : .rsp ≠ g := by intro h; subst g; simp [sysvCalleeSaved] at hg
    change ((f.regs).set .rsp (sp e + 8)).get g = e.cpu.regs.get g
    rw [Regs.get_set_ne _ _ _ _ hsp]
    exact (hf.2.2.1 g hg).trans (habe.1 g hg)

theorem successfulGuarantees (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} {f : Cpu} (hm : Match e c)
    (ha : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hn : count m a ≤ validatorLimit) (hcap : required m a ≤ a.extent)
    (hr : Run (fetchAt zBytes zInstrAt c) (entered e m a c) (zeroTrace e m a c) f)
    (hc : closes 0 (zeroTrace e m a c) = true)
    (hg : LeafGuarantees e m a c f (zeroTrace e m a c)) (hf : Returned (leafEnv e m a c) f)
    (hcalls : calls (leafEnv e m a c) (leafObs e m a c (zeroTrace e m a c)) = [])
    (hsteps : (zeroTrace e m a c).length = 8 * count m a + 5)
    (hraw : accessList (leafObs e m a c (zeroTrace e m a c)) = zeroEvents e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a
      (project e (done e f) (successPath e c (zeroTrace e m a c))) := by
  let tr := successPath e c (zeroTrace e m a c)
  let final := done e f
  have hp := finishSuccess e m a he hm ha hn hcap hr hc hg hf
  rw [hraw] at hp
  have hstatus : (final.regs.get .rax).toNat = Status.OK := by
    change (((f.regs).set .rsp (sp e + 8)).get .rax).toNat = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact hg.result.1
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := fun h _ _ => False.elim (h hstatus)
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := ?_
      steps := ?_
      effects := rfl }
  · change result m a (final.regs.get .rax).toNat f.mem.read
    rw [hstatus]
    have hr := successfulResult e m a he hm ha hn hcap hg
    have hs : (f.regs.get .rax).toNat = Status.OK := hg.result.1
    rwa [hs] at hr
  · intro p hw
    change p ∈ dataBytes e true _ at hw
    rw [filterEvents hp, successfulWrites e m a hm, List.mem_append] at hw
    left
    rcases hw with hh | hz
    · simp only [filterData, List.mem_filter, List.mem_flatMap, List.filter_cons, beq_self_eq_true,
        List.filter_nil, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hh
      obtain ⟨⟨ev, hev, hbyte⟩, _⟩ := hh
      rcases hev with rfl | rfl <;>
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbyte
      · exact headerWriteWithin hcap he (n := 8) (by have h : i < 8 := List.mem_range.mp hi; omega)
      · exact headerWriteWithin hcap he (n := 16) (by have h : i < 8 := List.mem_range.mp hi; omega)
    · exact zeroWriteSafe e m a he hcap p hz
  · intro p r
    change p ∈ dataBytes e false _ at r
    rw [filterEvents hp, successfulReads e m a hm] at r
    exact .inl (failedReads hm he true p r)
  · intro p hw _ hs
    exact leafPreservesOutside e m a he hm ha hn hcap hg p
      (fun h => hw (initialized_subset hcap h)) hs
  · intro s hs
    change s ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hs
    rw [successfulCalls e m a hm hr hcalls hp.walked] at hs
    exact hs
  · simp only [project, ZeroDeltas.spec]
    have h : stackUse e (observe e.cpu ((successPath e c (zeroTrace e m a c)).map Prod.snd)) ≤ 24 :=
      stackUse_le_of_all e _ 24 hp.stack
    exact h
  · simp only [project]
    change tr.length ≤ stepBound m a
    have hst : expectedStatus m a = Status.OK := by
      simp [expectedStatus, Nat.not_lt.mpr hn, Nat.not_lt.mpr hcap]
    rw [stepBound, ite_eq_left hst]
    simp only [tr, successPath, List.length_append, hsteps]
    change 15 + (8 * count m a + 5) + 1 + 2 ≤ _
    omega

def traceFor (e : Env) (m : Memory) (a : Args) (c : Val) : List (Val × Instr) :=
  if validatorLimit < count m a then invalidTrace e
  else if a.extent < required m a then shortTrace e
  else successPath e c (zeroTrace e m a c)

def eventsFor (e : Env) (m : Memory) (a : Args) : List DataAccess :=
  if validatorLimit < count m a then [⟨false, addr a.countPtr, 8⟩, ⟨false, sp e, 8⟩]
  else if a.extent < required m a then
    [⟨false, addr a.countPtr, 8⟩, ⟨false, addr a.list, 8⟩, ⟨false, sp e, 8⟩]
  else (callEvents e a ++ zeroEvents e m a) ++ [⟨false, sp e, 8⟩]

theorem evaluate (e : Env) (m : Memory) (a : Args) (he : Entry m a)
    {c : Val} (hm : Match e c) (ha : Admissible (argsList a) (readable m a) (writable m a) e m) :
    ∃ (f : Cpu), Prefix e f (traceFor e m a c) (eventsFor e m a) ∧
      closes 0 (traceFor e m a c) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f (traceFor e m a c)) ∧
      machine.returned e f ∧
      (project e f (traceFor e m a c)).calls = (if expectedStatus m a = Status.OK then ["lantern_zero"] else []) := by
  by_cases hn : validatorLimit < count m a
  · simp only [traceFor, eventsFor, expectedStatus, hn, ↓reduceIte]
    refine ⟨frameReturn e (failedInvalid e m a), invalidPath e m a he hm ha hn,
      rfl, failedGuarantees e m a he hm ha false hn, failedReturned e m a false ha, ?_⟩
    change calls e (observe e.cpu ((invalidTrace e).map Prod.snd)) = []
    exact failedCalls e false
  · have hn' := Nat.le_of_not_gt hn
    by_cases hs : a.extent < required m a
    · simp only [traceFor, eventsFor, expectedStatus, hn, hs, ↓reduceIte]
      refine ⟨frameReturn e (failedShort e m a), shortPath e m a he hm ha hn' hs,
        rfl, failedGuarantees e m a he hm ha true ⟨hn', hs⟩, failedReturned e m a true ha, ?_⟩
      change calls e (observe e.cpu ((shortTrace e).map Prod.snd)) = []
      exact failedCalls e true
    · have hc := Nat.le_of_not_gt hs
      obtain ⟨f, hr, hcl, hg, hret, hfloat, hcalls, hsteps, hraw⟩ := canonicalLeaf e m a he hm ha hn' hc
      have hp := finishSuccess e m a he hm ha hn' hc hr hcl hg hret
      rw [hraw] at hp
      simp only [traceFor, eventsFor, expectedStatus, hn, hs, ↓reduceIte]
      exact ⟨done e f, hp, successCloses e c _ hcl,
        successfulGuarantees e m a he hm ha hn' hc hr hcl hg hret hcalls hsteps hraw,
        successfulReturned e m a c f ha hret hfloat, successfulCalls e m a hm hr hcalls hp.walked⟩

end Lantern.Proofs.X86_64.lantern_zero_deltas
