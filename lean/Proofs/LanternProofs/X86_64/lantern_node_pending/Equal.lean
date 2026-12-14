import LanternProofs.X86_64.lantern_node_pending.Permissions

namespace Lantern.Proofs.X86_64.lantern_node_pending

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 8000000
private theorem deterministic {e : Env} {m : Memory} {a : Args} (c : Complete e m a)
    {f : Cpu} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = c.final ∧ run = project e c.final (path e m a) := by
  obtain ⟨trace, hw, hc, hr⟩ := hx
  obtain ⟨rfl, rfl⟩ := closes_unique hw hc c.walked.walked (closesPath e m a)
  exact ⟨rfl, hr⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a he ha
  change Env at e
  obtain ⟨c⟩ := execution e m a he ha
  refine ⟨⟨c.final, project e c.final (path e m a), ⟨path e m a, c.walked.walked, closesPath e m a, rfl⟩⟩, ?_⟩
  intro f run hex
  obtain ⟨rfl, rfl⟩ := deterministic c hex
  refine ⟨⟨?_, ?_, ?_, fun x hx _ _ => c.unchanged x hx, ?_, fun _ => rfl,
    ?_, ?_, ?_, rfl⟩, c.abi⟩
  · change result m a (c.final.regs.get .rax).toNat c.final.mem.read
    simpa only [Complete.final, returnedRax, returnedMem] using c.output
  · exact fun x hx => Or.inl (observedAllowed he ha c true x hx)
  · exact fun x hx => Or.inl (observedAllowed he ha c false x hx)
  · intro _ x hx
    apply c.unchanged
    have hs := he.apartState
    change Within a.state a.stateBytes x at hx
    unfold Apart Within at *
    omega
  · intro c hc
    change c ∈ calls e (observe e.cpu ((path e m a).map Prod.snd)) at hc
    rw [noCalls] at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (observe e.cpu ((path e m a).map Prod.snd)) ≤ 8
    apply stackUse_le_of_all
    intro x hx
    rw [c.walked.stack x hx, BitVec.add_comm _ (8 : Val), BitVec.add_sub_cancel]
    decide
  · exact pathSteps e m a

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hp ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨_, rfl⟩ := deterministic c₁ ex₁
  obtain ⟨_, rfl⟩ := deterministic c₂ ex₂
  have eq := kind_eq_of_public he₁ hp
  have eqPath : path e₁ m₁ a = path e₂ m₂ a := by
    rw [pathEq, pathEq, eq]
    simp [locate, hpub.1]
  obtain ⟨base, text, _, bound, _, sp, _⟩ := hpub
  have compare (x : Val) :
      (!(decide (stack e₁ x)) && !(decide (code e₁ x))) =
        (!(decide (stack e₂ x)) && !(decide (code e₂ x))) := by
    have hs : stack e₁ x = stack e₂ x := by unfold stack stackLow; rw [sp, bound]
    have hc : code e₁ x = code e₂ x := by unfold code; rw [base, text]
    simp only [hs, hc]
  have data (w : Bool) :
      dataBytes e₁ w (observe e₁.cpu ((path e₁ m₁ a).map Prod.snd)) =
      dataBytes e₂ w (observe e₂.cpu ((path e₂ m₂ a).map Prod.snd)) := by
    unfold dataBytes
    rw [c₁.walked.accesses, c₂.walked.accesses]
    have same : accesses e₁ m₁ a = accesses e₂ m₂ a := by
      simp [accesses, selected, eq, returnRead, sp]
    rw [same]
    exact congrArg (fun keep => List.filter keep _) (funext compare)
  exact ⟨data false, data true, (noCalls e₁ m₁ a).trans (noCalls e₂ m₂ a).symm, rfl,
    congrArg List.length eqPath⟩

def controlExecution (e : Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ trace : List (Val × Instr), Lantern.Models.X86_64.Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
    pcs = trace.map Prod.fst

theorem controlTrace : NodePending.ControlTrace machine controlExecution := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hp ex₁ ex₂
  change Env at e₁ e₂
  obtain ⟨c₁⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨c₂⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := ex₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := ex₂
  have h₁ := (closes_unique hw₁ hc₁ c₁.walked.walked (closesPath e₁ m₁ a)).1
  have h₂ := (closes_unique hw₂ hc₂ c₂.walked.walked (closesPath e₂ m₂ a)).1
  rw [h₁, h₂, pathEq, pathEq, kind_eq_of_public he₁ hp]
  simp [locate, hpub.1]

end Lantern.Proofs.X86_64.lantern_node_pending
