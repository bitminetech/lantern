import LanternProofs.RISCV64.lantern_api_pending_kind.Replay

noncomputable section

namespace Lantern.RISCV64.lantern_api_pending_kind

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_api_pending_kind hiding machine stepBound


abbrev machine := Lantern.Proofs.RISCV64.lantern_api_pending_kind.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_api_pending_kind.stepBound

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def visible (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (stack e p)) && !(decide (image e p))

theorem bytes (e : Env) (a : Args) (k : Kind) :
    dataBytes e false (events e a k) = (DataAccess.mk false (addr a.op) 8).addresses.filter (visible e) ∧
    dataBytes e true (events e a k) = (DataAccess.mk true (addr a.out) 8).addresses.filter (visible e) := by
  cases k <;> exact ⟨rfl, rfl⟩

theorem noCalls (e : Env) (a : Args) (k : Kind) : calls e (events e a k) = [] := by
  cases k <;> rfl

theorem noStack (e : Env) (a : Args) (k : Kind) : stackUse e (events e a k) ≤ 0 := by
  unfold stackUse
  have point (i : Nat) : (e.cpu.reg 2 - (eventAt e a i).sp).toNat = 0 := by
    change (e.cpu.reg 2 - e.cpu.reg 2).toNat = 0
    rw [BitVec.sub_self]
    rfl
  rw [show (events e a k).map (fun ev => (e.cpu.reg 2 - ev.sp).toNat) =
      (offsets k).map (fun _ => 0) by simp only [events, List.map_map, Function.comp_def, point]]
  cases k <;> decide

theorem agrees (ha : admitted e m a) (r : Replay e a k) (h : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (events e a k) := by
  obtain ⟨tr, hw, hr⟩ := h
  rw [ha.1.walk] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walked
  refine ⟨?_, ?_⟩
  · cases f with
    | mk sail cpu =>
      change sail = r.final.sail at hs
      change cpu = r.final.cpu at hc
      rw [hs, hc]
  · rw [hr, ht, hc]

private theorem guarantees (ha : admitted e m a) (he : Entry m a) (k : Kind)
    (hop : u64At m a.op = operation k) (r : Replay e a k) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (events e a k)) := by
  have hres : result m a (r.final.cpu.reg 10).toNat r.final.cpu.mem := by
    rw [r.status, r.memory]
    refine ⟨rfl, k, hop ▸ select_operation k, ?_⟩
    refine ⟨by cases k <;> decide, ?_⟩
    rw [u64At_store64Mem _ _ _ he.outFits]
    cases k <;> rfl
  refine ⟨hres, ?_, ?_, ?_, fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro p hp
    change p ∈ dataBytes e true (events e a k) at hp
    rw [(bytes e a k).2] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact Or.inl (inWord he.outFits (List.mem_range.mp hj))
  · intro p hp
    change p ∈ dataBytes e false (events e a k) at hp
    rw [(bytes e a k).1] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    exact Or.inl (inWord he.opFits (List.mem_range.mp hj))
  · intro p h _ _
    change r.final.cpu.mem p = m p
    rw [r.memory, ← ha.2.memory p]
    exact store64Mem_outside _ _ _ he.outFits p h
  · intro c hc
    change c ∈ calls e (events e a k) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · exact noStack e a k
  · change (events e a k).length ≤ 11
    simp only [events, List.length_map]
    cases k <;> decide

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  obtain ⟨k, hk⟩ := he.valid
  obtain ⟨r⟩ := replay ha he k hk
  refine ⟨⟨r.final, project e r.final.cpu _, ⟨_, ha.1.walk.symm ▸ r.walked, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨hf, hr⟩ := agrees ha r hex
  exact ⟨hr.symm ▸ guarantees ha he k hk r, hf.symm ▸ r.abi⟩

theorem eventsEq (pub : SamePublic e₁ e₂) (a : Args) (k : Kind) :
    events e₁ a k = events e₂ a k := by
  obtain ⟨hb, _, _, _, _, _, hsp, _⟩ := pub
  unfold events
  apply List.map_congr_left
  intro i _
  simp only [eventAt, row, hb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨k, hk⟩ := he₁.valid
  obtain ⟨p₁⟩ := replay ha₁ he₁ k hk
  obtain ⟨p₂⟩ := replay ha₂ he₂ k ((op_agrees he₁ hm).symm.trans hk)
  obtain ⟨_, h₁⟩ := agrees ha₁ p₁ ex₁
  obtain ⟨_, h₂⟩ := agrees ha₂ p₂ ex₂
  have ev := eventsEq hp a k
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := hp
  have data (w : Bool) : dataBytes e₁ w (events e₁ a k) = dataBytes e₂ w (events e₂ a k) := by
    rw [ev]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  rw [h₁, h₂]
  exact ⟨data false, data true, (noCalls e₁ a k).trans (noCalls e₂ a k).symm, rfl,
    congrArg List.length ev⟩

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub hp ex₁ ex₂
  obtain ⟨k, hk⟩ := he₁.valid
  obtain ⟨p₁⟩ := replay ha₁ he₁ k hk
  obtain ⟨p₂⟩ := replay ha₂ he₂ k ((op_agrees he₁ hp).symm.trans hk)
  obtain ⟨_, ex₁, rfl⟩ := ex₁
  obtain ⟨_, ex₂, rfl⟩ := ex₂
  rw [ha₁.1.walk] at ex₁
  rw [ha₂.1.walk] at ex₂
  rw [(GenericSailWalk.unique ex₁ p₁.walked).2.2, (GenericSailWalk.unique ex₂ p₂.walked).2.2,
    eventsEq pub a k]

end Lantern.RISCV64.lantern_api_pending_kind
