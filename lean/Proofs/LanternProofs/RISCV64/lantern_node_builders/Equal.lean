import LanternProofs.RISCV64.lantern_node_builders.Replay

namespace Lantern.Proofs.RISCV64.lantern_node_builders

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

theorem eventsAccess (e : Env) (a : Args) :
    (events e a).flatMap Event.accesses =
      if hasBuilders a.fork then [readOffset a, readCount a, writeAt a 0, writeAt a 8, writeAt a 16] else [] := by
  cases hp : a.preset <;> cases h : hasBuilders a.fork <;>
    simp [events, h, hp, prefixRows, bodyRows, row]

private theorem allowed {e : Env} {a : Args} {m : Lantern.Reference.Memory} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (hx : q ∈ dataBytes e w (events e a)) :
    if w then writable m a q else readable m a q := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hx
  obtain ⟨d, hd, hdx⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  rw [eventsAccess] at hd
  cases h : hasBuilders a.fork
  · simp [h] at hd
  · simp only [h, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdx
    have hj' := List.mem_range.mp hj
    have kind : d.write = w := beq_iff_eq.mp same
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [← kind]; exact stateWordAllowed he h (j := 0) (by decide) hj'
    · rw [← kind]; exact stateWordAllowed he h (j := 8) (by decide) hj'
    · rw [← kind]; exact outputWordAllowed he (j := 0) (by decide) hj'
    · rw [← kind]; exact outputWordAllowed he (j := 8) (by decide) hj'
    · rw [← kind]; exact outputWordAllowed he (j := 16) (by decide) hj'

private theorem noCalls (e : Env) (a : Args) : calls e (events e a) = [] := by
  cases hp : a.preset <;> cases h : hasBuilders a.fork <;>
    simp [calls, events, h, hp, prefixRows, bodyRows, row]

private theorem noStack (e : Env) (a : Args) : stackUse e (events e a) = 0 := by
  cases hp : a.preset <;> cases h : hasBuilders a.fork <;>
    simp only [stackUse, events, h, hp, prefixRows, bodyRows, row, ite_true, Bool.false_eq_true, ite_false,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil, BitVec.sub_self,
      BitVec.toNat_ofNat, Nat.zero_mod, List.foldl_cons, List.foldl_nil, Nat.max_self]

private theorem steps (e : Env) (a : Args) (m : Lantern.Reference.Memory) :
    (events e a).length = stepBound m a := by
  cases hp : a.preset <;> cases h : hasBuilders a.fork <;>
    simp [events, h, hp, stepBound, prefixRows, bodyRows, instructions, offsetPrefix, body]

private theorem deterministic {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (c : Complete e m a) {f : Final} {run : Lantern.Contract.Run}
    (ex : Exec e f run) : f = c.final ∧ run = project e c.final.cpu (events e a) := by
  obtain ⟨trail, walk, rfl⟩ := ex
  rw [ha.1.execRun] at walk
  obtain ⟨hss, hcpu, htrail⟩ := GenericSailWalk.unique walk c.walked
  refine ⟨?_, ?_⟩
  · have eta : c.final = ⟨c.final.sail, c.final.cpu⟩ := by cases c.final; rfl
    cases f
    rw [← hss, ← hcpu] at eta
    exact eta.symm
  · rw [hcpu, htrail]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final.cpu (events e a), ⟨events e a, ?_, rfl⟩⟩, ?_⟩
  · rw [ha.1.execRun]; exact c.walked
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic ha c hex
  refine ⟨⟨c.output, ?_, ?_, fun x hx _ _ => c.unchanged x hx, ?_, fun _ => rfl,
    ?_, ?_, ?_, rfl⟩, c.abi⟩
  · exact fun x hx => Or.inl (allowed he true x hx)
  · exact fun x hx => Or.inl (allowed he false x hx)
  · intro _ x hx
    apply c.unchanged
    have h := he.apart
    unfold Apart at h
    change Within a.state a.stateBytes x at hx
    unfold Within at hx
    unfold writable Within
    omega
  · intro name hc
    change name ∈ calls e (events e a) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (events e a) ≤ 0
    exact Nat.le_of_eq (noStack e a)
  · exact Nat.le_of_eq (steps e a m)

theorem eventsEq {e₁ e₂ : Env} (a : Args) (pub : SamePublic e₁ e₂) :
    events e₁ a = events e₂ a := by
  obtain ⟨hb, _, _, _, _, _, hs, _⟩ := pub
  change e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 at hs
  cases hp : a.preset <;> cases h : hasBuilders a.fork <;>
    simp [events, h, hp, prefixRows, bodyRows, row, hb, hs]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ ex₂
  have eventsMatch := eventsEq a pub
  obtain ⟨hb, ht, _, hbound, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ a) = dataBytes e₂ w (events e₂ a) := by
    rw [eventsMatch]
    simp only [dataBytes, Lantern.Proofs.RISCV64.Contract.image, stack, hb, ht, hbound, hsp]
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    congrArg List.length eventsMatch⟩

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trail, SailWalk e.canRead e.sail e.cpu f.sail f.cpu trail ∧ pcs = trail.map Event.pc

theorem controlTrace : NodeBuilders.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub _ ex₁ ex₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨e₁s, ex₁, rfl⟩ := ex₁
  obtain ⟨e₂s, ex₂, rfl⟩ := ex₂
  rw [(GenericSailWalk.unique ex₁ c₁.walked).2.2, (GenericSailWalk.unique ex₂ c₂.walked).2.2, eventsEq a pub]

end Lantern.Proofs.RISCV64.lantern_node_builders
