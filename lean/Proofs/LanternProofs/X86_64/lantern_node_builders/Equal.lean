import LanternProofs.X86_64.lantern_node_builders.Replay

namespace Lantern.Proofs.X86_64.lantern_node_builders

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

private theorem readAllowed {m : Memory} {a : Args} (he : Entry m a) {d : DataAccess}
    (hd : d ∈ reads a) {x : Val} (hx : x ∈ d.addresses) :
    d.write = false ∧ readable m a x := by
  cases h : hasBuilders a.fork with
  | false => simp [reads, h] at hd
  | true =>
    have fork : a.fork = .gloas := by simpa only [hasBuilders_eq, beq_iff_eq] using h
    have room := he.fixedFits
    rw [fork] at room
    have limit := buildersRef_bound a.preset
    have fits (off : Nat) (hoff : off ≤ 8) : Fits (a.state + buildersRef a.preset + off) 8 := by
      have hfit := he.stateFits
      unfold Fits at *
      omega
    have region (off : Nat) (hoff : off ≤ 8) (j : Nat) (hj : j < 8) :
        readable m a (addr (a.state + buildersRef a.preset + off) + addr j) := by
      have hh : buildersRef a.preset + off + j < a.stateBytes := by omega
      have hw := within_of_add he.stateFits hh
      rw [← BitVec.ofNat_add] at hw
      change Within a.state a.stateBytes (addr (a.state + (buildersRef a.preset + off + j))) at hw
      change Within a.state a.stateBytes (addr (a.state + buildersRef a.preset + off) + addr j)
      rw [← BitVec.ofNat_add]
      exact (show a.state + (buildersRef a.preset + off + j) = a.state + buildersRef a.preset + off + j by omega) ▸ hw
    simp only [reads, h, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact ⟨rfl, region 8 (by decide) j (List.mem_range.mp hj)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact ⟨rfl, region 0 (by decide) j (List.mem_range.mp hj)⟩

private theorem writeAllowed {m : Memory} {a : Args} (he : Entry m a) {d : DataAccess}
    (hd : d ∈ writes a) {x : Val} (hx : x ∈ d.addresses) :
    d.write = true ∧ writable m a x := by
  cases h : hasBuilders a.fork with
  | false => simp [writes, h] at hd
  | true =>
    have region (off : Nat) (hoff : off ≤ 16) (j : Nat) (hj : j < 8) :
        writable m a (addr (a.out + off) + addr j) := by
      have hf : off + j < outBytes := by unfold outBytes; omega
      have h := within_of_add he.outFits hf
      rw [← BitVec.ofNat_add, Nat.add_assoc]
      rw [← BitVec.ofNat_add] at h
      exact h
    simp only [writes, h, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    · exact ⟨rfl, region 0 (by decide) j (List.mem_range.mp hj)⟩
    · exact ⟨rfl, region 8 (by decide) j (List.mem_range.mp hj)⟩
    · exact ⟨rfl, region 16 (by decide) j (List.mem_range.mp hj)⟩

private theorem observedAllowed {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (c : Complete e m a) (w : Bool) (x : Val)
    (hx : x ∈ dataBytes e w (observe e.cpu ((path e a).map Prod.snd))) :
    if w then writable m a x else readable m a x := by
  unfold dataBytes at hx
  rw [c.accesses] at hx
  obtain ⟨raw, exposed⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, addressIn⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, sameWrite⟩ := List.mem_filter.mp hd
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with (hread | hwrite) | rfl
  · obtain ⟨kind, valid⟩ := readAllowed he hread addressIn
    have hw : w = false := by simpa [kind] using sameWrite
    simp [hw, valid]
  · obtain ⟨kind, valid⟩ := writeAllowed he hwrite addressIn
    have hw : w = true := by simpa [kind] using sameWrite
    simp [hw, valid]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp addressIn
    have present : stack e ((returnRead e).address + BitVec.ofNat 64 j) :=
      returnSlotStack ha.1 (List.mem_range.mp hj)
    simp [present] at exposed

private theorem noCalls (e : Env) (a : Args) :
    calls e (observe e.cpu ((path e a).map Prod.snd)) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  have hi := observe_mem_snd hx
  have h : ((path e a).map Prod.snd).all (fun i => !isCall i) = true := by
    cases b : hasBuilders a.fork <;> simp [path, program, b, isCall,
      loadInst, storeInst, absentInst, okInst, retInst]
  simpa using List.all_eq_true.mp h _ hi

private theorem deterministic {e : Env} {m : Memory} {a : Args} (c : Complete e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final (path e a) := by
  obtain ⟨trace, hw, hc, hr⟩ := hx
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc c.walked (closesPath e a)
  exact ⟨rfl, hr⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final (path e a), ⟨path e a, c.walked, closesPath e a, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic c hex
  refine ⟨⟨c.output, ?_, ?_, fun x hx _ _ => c.unchanged x hx, ?_, fun _ => rfl,
    ?_, ?_, ?_, rfl⟩, c.retState.symm ▸ returnedFacts e c.preReturn c.beforeRet⟩
  · exact fun x hx => Or.inl (observedAllowed he ha c true x hx)
  · exact fun x hx => Or.inl (observedAllowed he ha c false x hx)
  · intro _ x hx
    apply c.unchanged
    have h := he.apart
    unfold Apart at h
    unfold spec readable Within at hx
    unfold Within
    omega
  · intro c hc
    change c ∈ calls e (observe e.cpu ((path e a).map Prod.snd)) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (observe e.cpu ((path e a).map Prod.snd)) ≤ 8
    exact Nat.le_of_eq c.stackPeak
  · exact Nat.le_of_eq (pathSteps e m a)

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic c₂ ex₂
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  have compare (x : Val) :
      (!(decide (stack e₁ x)) && !(decide (code e₁ x))) =
        (!(decide (stack e₂ x)) && !(decide (code e₂ x))) := by
    have hs : stack e₁ x = stack e₂ x := by unfold stack stackLow; rw [sp, bound]
    have hc : code e₁ x = code e₂ x := by unfold code; rw [base, text]
    simp only [hs, hc]
  have data (w : Bool) :
      dataBytes e₁ w (observe e₁.cpu ((path e₁ a).map Prod.snd)) =
      dataBytes e₂ w (observe e₂.cpu ((path e₂ a).map Prod.snd)) := by
    unfold dataBytes
    rw [c₁.accesses, c₂.accesses, show returnRead e₁ = returnRead e₂ by simp [returnRead, sp]]
    exact congrArg (fun keep => List.filter keep _) (funext compare)
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    (pathSteps e₁ m₁ a).trans (pathSteps e₂ m₁ a).symm⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ trace : List (Val × Instr), Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
    pcs = trace.map Prod.fst

theorem controlTrace : NodeBuilders.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := ex₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := ex₂
  have h₁ := (closes_unique hw₁ hc₁ c₁.walked (closesPath e₁ a)).1
  have h₂ := (closes_unique hw₂ hc₂ c₂.walked (closesPath e₂ a)).1
  rw [h₁, h₂]
  simp [path, hpub.1]

end Lantern.Proofs.X86_64.lantern_node_builders
