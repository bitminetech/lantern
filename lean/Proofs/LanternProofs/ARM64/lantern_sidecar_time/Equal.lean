import LanternProofs.ARM64.lantern_sidecar_time.Witness
import LanternProofs.ARM64.lantern_sidecar_time.Replay
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.ARM64.lantern_sidecar_time

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep addRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

open Lantern.Proofs.SidecarTime
private theorem canReadFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e false (footprint e m a)) :
    Within a.view viewBytes q := by
  have h := (List.mem_filter.mp hq).1
  have hh : q ∈ (DataAccess.mk false (addr (a.view + 0)) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 8)) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 16)) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 24)) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 32)) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 40)) 8).addresses ++
      ((DataAccess.mk false (addr (a.view + 48)) 8).addresses)))))) := h
  simp only [List.mem_append] at hh
  rcases hh with hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 56) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 8 + 8 ≤ 56) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 16 + 8 ≤ 56) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 24 + 8 ≤ 56) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 32 + 8 ≤ 56) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 40 + 8 ≤ 56) (List.mem_range.mp hj)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact addr_within_sub he.viewFit (by decide : 48 + 8 ≤ 56) (List.mem_range.mp hj)

private theorem canWriteFootprint (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (q : Lantern.Reference.Address) (hq : q ∈ dataBytes e true (footprint e m a)) :
    Within a.out 8 q := by
  have h := (List.mem_filter.mp hq).1
  have hh : q ∈ (DataAccess.mk true (addr a.out) 8).addresses := h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
  exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)

private theorem noCalls (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    calls e (footprint e m a) = [] := by
  rfl

attribute [local irreducible] result

private theorem guarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (t : State) (evs : List Event)
    (postOk : result m a (get t 0).toNat t.mem.read8)
    (frame : ∀ p, ¬spec.writable m a p → t.mem.read8 p = m p)
    (hw : ∀ p ∈ dataBytes e true evs, Within a.out 8 p)
    (hr : ∀ p ∈ dataBytes e false evs, Within a.view viewBytes p)
    (hc : calls e evs = []) (hs : stackUse e evs ≤ 0) (hn : evs.length ≤ 30) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e t evs) := by
  refine ⟨postOk, fun p h => Or.inl (hw p h), fun p h => Or.inl (hr p h),
    fun p h _ _ => frame p h, fun _ _ h => h.elim, fun _ => rfl, ?_, hs, hn, rfl⟩
  intro c hh
  change c ∈ calls e evs at hh
  rw [hc] at hh
  exact (List.not_mem_nil hh).elim



theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e m a), footprint e m a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨guarantees e m a f (footprint e m a) postOk frame (canWriteFootprint e he)
    (canReadFootprint e he) (noCalls e m a) ?_ ?_, retOk⟩
  · change stackUse e (footprint e m a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hev
    rfl
  · change (footprint e m a).length ≤ 30
    exact Nat.le_refl 30

private theorem projectEq (e d : Env) (t u : State) (xs ys : List Event)
    (hd : ∀ w, dataBytes e w xs = dataBytes d w ys)
    (hc : calls e xs = calls d ys) (hn : xs.length = ys.length) :
    (project e t xs).reads = (project d u ys).reads ∧
    (project e t xs).writes = (project d u ys).writes ∧
    (project e t xs).calls = (project d u ys).calls ∧
    (project e t xs).effects = (project d u ys).effects ∧
    (project e t xs).steps = (project d u ys).steps :=
  ⟨hd false, hd true, hc, rfl, hn⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes, footprint, List.map_cons, List.map_nil, atStep, pcAt, stack, image, hb, hz, hk, hs]
  refine projectEq e₁ e₂ f₁ f₂ (footprint e₁ m₁ a) (footprint e₂ m₂ a) hd ?_ ?_
  · exact (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm
  · change (footprint e₁ m₁ a).length = (footprint e₂ m₂ a).length
    simp only [footprint, List.length_append, List.length_map]

private def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (f₁ f₂ : State)
    (pcs₁ pcs₂ : List Lantern.Reference.Address), Entry m₁ a → Entry m₂ a →
    admitted e₁ m₁ a → admitted e₂ m₂ a → SamePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hmem ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint,List.map_cons,List.map_nil,atStep,pcAt,hp.1,hp.2.2.2.2.2.1]

end Lantern.ARM64.lantern_sidecar_time
