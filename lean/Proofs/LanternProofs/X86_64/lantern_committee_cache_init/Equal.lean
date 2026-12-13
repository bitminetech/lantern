import LanternProofs.X86_64.lantern_committee_cache_init.Replay
import LanternProofs.X86_64.lantern_committee_cache_init.Witness

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open lantern_committee_cache_size (returnSlotIsStack)

set_option maxRecDepth 4096
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

theorem agreeTrace (e : Env) (m : Memory) (a : Args) (r : Replay e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (path e m a) := by
  obtain ⟨t, hr, hc, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := closes_unique hr hc r.ran (pathCloses e m a)
  exact ⟨rfl, hp⟩

private theorem statusWord (p : Preset) (n extent : Nat) :
    (addr (evaluate p n extent)).toNat = evaluate p n extent := by
  by_cases hf : n ≤ CommitteeCacheSize.maxValidators p
  · rw [evaluate_fits _ _ _ hf]
    split <;> rfl
  · rw [evaluate_overflow _ _ _ (by omega)]
    rfl

private theorem projectedStatus (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    spec.result m a (project e r.final (path e m a)).status (project e r.final (path e m a)).after := by
  change result m a (r.final.regs.get .rax).toNat r.final.mem.read
  rw [r.status, statusWord]
  exact ⟨rfl, fun p _ => congrFun r.mem p⟩

private theorem externalMem (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    ∀ p, ¬writable m a p → r.final.mem.read p = m p := by
  intro p hp
  rw [r.mem]
  by_cases hf : countFits m a
  · have hs := evaluate_fits a.preset (count m a) a.extent hf
    change evaluate a.preset (count m a) a.extent =
      (if required m a ≤ a.extent then Status.OK else Status.BUFFER_TOO_SMALL) at hs
    rw [hs]
    by_cases hc : required m a ≤ a.extent
    · rw [ite_eq_left hc, ite_eq_left rfl]
      exact referenceWriteFrame m m a hc p hp
    · rw [ite_eq_right hc, ite_eq_right (by decide)]
  · rw [evaluate_overflow _ _ _ (Nat.lt_of_not_ge hf), ite_eq_right (by decide)]

private theorem admittedAccess (e : Env) (m : Memory) (a : Args) (he : entry m a)
    (ha : admitted e m a) (r : Replay e m a) (b : Bool) (p : Reference.Address)
    (hp : p ∈ dataBytes e b (observations e.cpu (path e m a))) :
    if b then writable m a p else readable m a p ∨ writable m a p := by
  unfold dataBytes at hp
  rw [r.accesses] at hp
  obtain ⟨hbytes, hmask⟩ := List.mem_filter.mp hp
  obtain ⟨d, hd, hpin⟩ := List.mem_flatMap.mp hbytes
  obtain ⟨hd, hwrite⟩ := List.mem_filter.mp hd
  have hstack : ¬stack e p := by
    intro hs
    simp [hs] at hmask
  have hd : d ∈ [DataAccess.mk false (addr a.validators) 8] ∨
      (countFits m a ∧ d ∈ [DataAccess.mk false (addr a.cache) 8]) ∨
      (countFits m a ∧ required m a ≤ a.extent ∧
        d ∈ (writes a (count m a)).map (fun w => DataAccess.mk true (addr w.1) 8)) ∨
      d ∈ [DataAccess.mk false (e.cpu.regs.get .rsp) 8] := by
    by_cases hf : countFits m a <;> by_cases hc : required m a ≤ a.extent <;>
      simp only [observedData, List.mem_append, hf, hc, ↓reduceIte,
        List.not_mem_nil, true_and, false_and, or_false, false_or, or_assoc] at hd ⊢ <;> exact hd
  rcases hd with hd | ⟨_, hd⟩ | ⟨_, hc, hd⟩ | hd
  · have hdeq := List.mem_singleton.mp hd
    subst d
    cases b
    · exact Or.inl (Or.inl (writeAccess he.2.1 hpin))
    · cases hwrite
  · have hdeq := List.mem_singleton.mp hd
    subst d
    cases b
    · have hf : Fits a.cache 8 := by
        have hf := he.2.2.2.2.1
        have hl := he.2.2.2.1
        unfold Fits at *
        omega
      exact Or.inl (Or.inr (writeAccess hf hpin))
    · cases hwrite
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hd
    have hr := writeRange m a hc w hw
    have hf := he.2.2.2.2.1
    have hfit : Fits w.1 8 := by unfold Fits at *; omega
    have hinside := writeAccess hfit hpin
    have hwritable : writable m a p := by
      unfold writable Within at *
      omega
    cases b
    · cases hwrite
    · exact hwritable
  · have hdeq := List.mem_singleton.mp hd
    subst d
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpin
    exact False.elim (hstack (returnSlotIsStack e ha.1.2.2.2.1 (List.mem_range.mp hi)))

private theorem noCalls (e : Env) (m : Memory) (a : Args) :
    calls e (observations e.cpu (path e m a)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have h := observe_mem_snd hx
  have hall : ((path e m a).map Prod.snd).all (fun i => !isCall i) = true := by
    by_cases hf : countFits m a <;> by_cases hc : required m a ≤ a.extent <;>
      simp only [path, bodyPath, hf, hc, ↓reduceIte] <;> rfl
  have hh := List.all_eq_true.mp hall _ h
  cases x.2.op <;> simp_all [isCall, callName]

private theorem frameBound (e : Env) (m : Memory) (a : Args) (r : Replay e m a) :
    stackUse e (observations e.cpu (path e m a)) ≤ 32 := by
  apply stackUse_le_of_all
  intro x hx
  rcases r.stack x hx with h | h
  · rw [h, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 by bv_omega]
    decide
  · rw [h, show e.cpu.regs.get .rsp + 8 - savedSp e = 32#64 by unfold savedSp; bv_omega]
    decide

private theorem checkedWrites (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    ∀ p ∈ dataBytes e true (observations e.cpu (path e m a)), writable m a p ∨ spec.resourceFootprint m a p := by
  intro p hp
  exact Or.inl (admittedAccess e m a he ha r true p hp)

private theorem checkedReads (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    ∀ p ∈ dataBytes e false (observations e.cpu (path e m a)),
      readable m a p ∨ writable m a p ∨ spec.resourceFootprint m a p := by
  intro p hp
  rcases admittedAccess e m a he ha r false p hp with hr | hw
  · exact Or.inl hr
  · exact Or.inr (Or.inl hw)

private theorem projectedGuarantees (e : Env) (m : Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (r : Replay e m a) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e r.final (path e m a)) := by
  constructor
  · exact projectedStatus e m a r
  · simpa only [project, observations, spec] using checkedWrites e m a he ha r
  · simpa only [project, observations, spec] using checkedReads e m a he ha r
  · intro p hp _ _
    exact externalMem e m a r p hp
  · intro _ _ hf
    exact False.elim hf
  · intro _
    change ([] : List Lantern.Models.OS.BoundaryCall) = []
    rfl
  · intro c hc
    have hh : calls e (observe e.cpu ((path e m a).map Prod.snd)) = [] :=
      by simpa only [observations] using noCalls e m a
    simp only [project, hh] at hc
    exact False.elim (List.not_mem_nil hc)
  · simpa only [project, spec, observations] using frameBound e m a r
  · simpa only [project] using pathBound e m a
  · simp only [project, spec]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨r⟩ := replay e m a ha he
  let projected := project e r.final (path e m a)
  have hx : Exec e r.final projected := ⟨path e m a, r.ran, pathCloses e m a, rfl⟩
  refine ⟨⟨r.final, projected, hx⟩, ?_⟩
  intro f run hx'
  change Cpu at f
  obtain ⟨hf, ht⟩ := agreeTrace e m a r hx'
  rw [hf, ht]
  exact ⟨projectedGuarantees e m a he ha r, r.abi⟩

theorem pathDep (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args)
    (he : e₁.base = e₂.base) (hn : count m₁ a = count m₂ a) :
    path e₁ m₁ a = path e₂ m₂ a := by
  unfold path countFits required
  simp only [hn, he, countPrefix, capacityPrefix, bodyPath, headerPath, markersPath, loopPath, exitPath]

theorem controlTrace (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Cpu)
    (t₁ t₂ : List (Val × Instr)) (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (ha₁ : admitted e₁ m₁ a) (ha₂ : admitted e₂ m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (h₁ : Run e₁.fetch e₁.cpu t₁ f₁) (h₂ : Run e₂.fetch e₂.cpu t₂ f₂)
    (hc₁ : closes 0 t₁ = true) (hc₂ : closes 0 t₂ = true) :
    t₁ = t₂ := by
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨rfl, _⟩ := closes_unique h₁ hc₁ r₁.ran (pathCloses e₁ m₁ a)
  obtain ⟨rfl, _⟩ := closes_unique h₂ hc₂ r₂.ran (pathCloses e₂ m₂ a)
  exact pathDep e₁ e₂ m₁ m₂ a hp.1 (publicCount m₁ m₂ a he₁ (fun p h => hm p h (fun hn => hn h)))

private def controlExecution (e : machine.Env) (f : machine.Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Val × Instr), Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
    pcs = trace.map Prod.fst

/-- Equal public inputs produce the same sequence of retired instruction addresses. -/
def ControlTrace : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address),
    entry m₁ a → entry m₂ a → admitted e₁ m₁ a → admitted e₂ m₂ a → SamePublic e₁ e₂ →
    (∀ p, readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem pcTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  obtain ⟨t₁, h₁, hc₁, rfl⟩ := hx₁
  obtain ⟨t₂, h₂, hc₂, rfl⟩ := hx₂
  exact congrArg (List.map Prod.fst) (controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hp hm h₁ h₂ hc₁ hc₂)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm hx₁ hx₂
  change Env at e₁ e₂
  change Cpu at f₁ f₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, ht₁⟩ := agreeTrace e₁ m₁ a r₁ hx₁
  obtain ⟨_, ht₂⟩ := agreeTrace e₂ m₂ a r₂ hx₂
  have hn := publicCount m₁ m₂ a he₁ (fun p h => hm p h (fun hn => hn h))
  have hsp := hp.2.2.2.2.2.1
  have hbound := hp.2.2.2.1
  have hsize := hp.2.1
  have haccess : observedData e₁ m₁ a = observedData e₂ m₂ a := by
    simp only [observedData, countFits, required, hn, hsp]
    by_cases hf : countFits m₂ a <;> by_cases hc : required m₂ a ≤ a.extent <;>
      simp only [countFits, required] at hf hc <;> simp only [hf, hc, ↓reduceIte]
  have hdata (b : Bool) : dataBytes e₁ b (observations e₁.cpu (path e₁ m₁ a)) =
      dataBytes e₂ b (observations e₂.cpu (path e₂ m₂ a)) := by
    unfold dataBytes
    rw [r₁.accesses, r₂.accesses, haccess]
    have hmask : (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
        (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
      funext p
      have hs : stack e₁ p ↔ stack e₂ p := by unfold stack stackLow; rw [hsp, hbound]
      have hc : code e₁ p ↔ code e₂ p := by unfold code; rw [hsize, hp.1]
      rw [decide_eq_decide.mpr hs, decide_eq_decide.mpr hc]
    rw [hmask]
  rw [ht₁, ht₂]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simpa only [project, observations] using hdata false
  · simpa only [project, observations] using hdata true
  · simpa only [project, observations] using (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm
  · simpa only [project] using congrArg List.length (pathDep e₁ e₂ m₁ m₂ a hp.1 hn)

end Lantern.Proofs.X86_64.lantern_committee_cache_init

namespace Lantern.X86_64.lantern_committee_cache_init

abbrev machine := Lantern.Proofs.X86_64.lantern_committee_cache_init.machine
abbrev stepBound := Lantern.Proofs.X86_64.lantern_committee_cache_init.stepBound

theorem equal : Lantern.Reference.CommitteeCacheInit.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_committee_cache_init.equal

theorem publicTrace : Lantern.Reference.CommitteeCacheInit.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_committee_cache_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.CommitteeCacheInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_committee_cache_init.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_committee_cache_init.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_committee_cache_init.pcTrace

end Lantern.X86_64.lantern_committee_cache_init
