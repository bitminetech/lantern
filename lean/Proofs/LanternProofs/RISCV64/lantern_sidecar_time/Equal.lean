import LanternProofs.RISCV64.lantern_sidecar_time.Witness
import LanternProofs.RISCV64.lantern_sidecar_time.Replay
import LanternProofs.SidecarTime.Arithmetic

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_sidecar_time

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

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

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (canWriteFootprint e he q hq),
    fun q hq => Or.inl (canReadFootprint e he q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e m a) ≤ 0
    exact Nat.le_of_eq (stackZero e m a)
  · change (footprint e m a).length ≤ 29
    exact Nat.le_refl 29

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,footprint,List.map_cons,List.map_nil,atStep,pcAt,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,rfl,rfl,rfl⟩

private def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args) (f₁ f₂ : Final)
    (pcs₁ pcs₂ : List Lantern.Reference.Address), Entry m₁ a → Entry m₂ a →
    admitted e₁ m₁ a → admitted e₂ m₂ a → SamePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  simp only [footprint,List.map_cons,List.map_nil,atStep,pcAt,hb,hp]

end Lantern.Proofs.RISCV64.lantern_sidecar_time

namespace Lantern.RISCV64.lantern_sidecar_time

abbrev machine := Lantern.Proofs.RISCV64.lantern_sidecar_time.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_sidecar_time.stepBound

theorem equal : Lantern.Reference.SidecarTime.spec.Equal .riscv64 stepBound machine := Lantern.Proofs.RISCV64.lantern_sidecar_time.equal
theorem publicTrace : Lantern.Reference.SidecarTime.spec.PublicTrace machine := Lantern.Proofs.RISCV64.lantern_sidecar_time.publicTrace
theorem nonVacuity : ∃ e m a, Lantern.Reference.SidecarTime.spec.entry m a ∧ machine.admissible e m a := Lantern.Proofs.RISCV64.lantern_sidecar_time.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_sidecar_time.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_sidecar_time.controlTrace

end Lantern.RISCV64.lantern_sidecar_time
