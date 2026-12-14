import LanternProofs.RISCV64.lantern_api_builder_status.Witness

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers

set_option linter.unusedSimpArgs false

private theorem allowed {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w (events e a)) :
    if w then writable m a p else readable m a p := by
  obtain ⟨raw, _⟩ := List.mem_filter.mp hp
  obtain ⟨d, hd, hdp⟩ := List.mem_flatMap.mp raw
  obtain ⟨hd, same⟩ := List.mem_filter.mp hd
  obtain ⟨event, hev, hde⟩ := List.mem_flatMap.mp hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hev
  have kind : d.write = w := beq_iff_eq.mp same
  unfold atIndex expectedAccess at hde
  change d ∈ (match i with
    | 0 => [DataAccess.mk false (addr (a.builder + withdrawableOffset)) 8]
    | 1 => [DataAccess.mk false (addr (a.builder + depositOffset)) 8]
    | 2 => [DataAccess.mk false (addr a.epoch) 8]
    | 9 => [DataAccess.mk true (addr a.out) 8]
    | _ => []) at hde
  split at hde
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact readBuilderWord he (off := withdrawableOffset) (by decide) (List.mem_range.mp hj)
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact readBuilderWord he (off := depositOffset) (by decide) (List.mem_range.mp hj)
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact readEpochWord he (List.mem_range.mp hj)
  · have val := List.mem_singleton.mp hde
    subst d
    rw [← kind]
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdp
    exact writeOutputWord he (List.mem_range.mp hj)
  · exact (List.not_mem_nil hde).elim

private theorem noCalls (e : Env) (a : Args) : calls e (events e a) = [] := by
  simp only [calls, events, List.filterMap_map]
  simp [atIndex]

private theorem noStack (e : Env) (a : Args) : stackUse e (events e a) = 0 := by
  unfold stackUse events
  rw [List.map_map]
  have mapped (xs : List Nat) :
      xs.map ((fun ev : Event => (e.cpu.reg 2 - Event.sp ev).toNat) ∘ atIndex e a) =
        xs.map (fun _ => 0) := by
    apply List.map_congr_left
    intro i _
    change (e.cpu.reg 2 - e.cpu.reg 2).toNat = 0
    rw [BitVec.sub_self]
    rfl
  rw [mapped]
  decide

private theorem deterministic {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    (c : Completed e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final.cpu (events e a) := by
  obtain ⟨tr, w, rfl⟩ := hx
  rw [ha.1.execRun] at w
  obtain ⟨hs, hc, rfl⟩ := GenericSailWalk.unique w c.walked
  have hf : f = c.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := rfl
      _ = ⟨c.final.sail, c.final.cpu⟩ := by rw [hs, hc]
      _ = c.final := rfl
  exact ⟨hf, congrArg (fun cpu => project e cpu (events e a)) hc⟩

private theorem projectedResult {e : Env} {m : Memory} {a : Args} (he : Entry m a)
    (c : Completed e m a) : result m a (c.final.cpu.reg 10).toNat c.final.cpu.mem := by
  rw [result, c.status, c.after]
  refine ⟨rfl, output_fits _ _, ?_⟩
  rw [u64At_store64Mem _ _ _ he.outFits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (output_fits _ _)]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execute e m a he ha
  have hw : e.execRun e.sail e.cpu c.final.sail c.final.cpu (events e a) := ha.1.execRun.symm ▸ c.walked
  refine ⟨⟨c.final, project e c.final.cpu (events e a), ⟨_, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨rfl, rfl⟩ := deterministic ha c hx
  refine ⟨⟨projectedResult he c, fun p hp => Or.inl (allowed he true p hp),
    fun p hp => Or.inl (allowed he false p hp), ?_, fun _ _ h => h.elim, fun _ => rfl,
    ?_, ?_, by change 12 ≤ 12; exact Nat.le_refl _, rfl⟩, c.abi⟩
  · intro p outside _ _
    change c.final.cpu.mem p = m p
    rw [c.after, ← ha.2.memory p]
    exact store64Mem_outside _ _ _ he.outFits p outside
  · intro name h
    change name ∈ calls e (events e a) at h
    rw [noCalls] at h
    exact (List.not_mem_nil h).elim
  · change stackUse e (events e a) ≤ 0
    exact Nat.le_of_eq (noStack e a)

theorem eventsEq {e₁ e₂ : Env} (a : Args) (pub : SamePublic e₁ e₂) :
    events e₁ a = events e₂ a := by
  obtain ⟨hb, _, _, _, _, _, hsp, _⟩ := pub
  unfold events
  apply List.map_congr_left
  intro i _
  simp only [atIndex, hb, hsp]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ pub _ hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic ha₁ c₁ hx₁
  obtain ⟨_, rfl⟩ := deterministic ha₂ c₂ hx₂
  have matchEvents := eventsEq a pub
  obtain ⟨hb, ht, _, hs, _, _, hsp, _⟩ := pub
  have data (w : Bool) : dataBytes e₁ w (events e₁ a) = dataBytes e₂ w (events e₂ a) := by
    rw [matchEvents]
    simp only [dataBytes, image, stack, hb, ht, hs, hsp]
  exact ⟨data false, data true, (noCalls e₁ a).trans (noCalls e₂ a).symm, rfl,
    congrArg List.length matchEvents⟩

def controlExecution (e : Env) (f : Final) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace : ApiBuilderStatus.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ pub _ hx₁ hx₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execute e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execute e₂ m₂ a he₂ ha₂
  obtain ⟨tr₁, w₁, rfl⟩ := hx₁
  obtain ⟨tr₂, w₂, rfl⟩ := hx₂
  rw [ha₁.1.execRun] at w₁
  rw [ha₂.1.execRun] at w₂
  rw [(GenericSailWalk.unique w₁ c₁.walked).2.2, (GenericSailWalk.unique w₂ c₂.walked).2.2, eventsEq a pub]

end Lantern.Proofs.RISCV64.lantern_api_builder_status

namespace Lantern.RISCV64.lantern_api_builder_status

abbrev machine := Lantern.Proofs.RISCV64.lantern_api_builder_status.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_api_builder_status.stepBound

theorem equal : Lantern.Reference.ApiBuilderStatus.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_api_builder_status.equal

theorem publicTrace : Lantern.Reference.ApiBuilderStatus.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_api_builder_status.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ApiBuilderStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_api_builder_status.nonVacuity

theorem controlTrace : Lantern.Reference.ApiBuilderStatus.ControlTrace machine Lantern.Proofs.RISCV64.lantern_api_builder_status.controlExecution :=
  Lantern.Proofs.RISCV64.lantern_api_builder_status.controlTrace

end Lantern.RISCV64.lantern_api_builder_status
