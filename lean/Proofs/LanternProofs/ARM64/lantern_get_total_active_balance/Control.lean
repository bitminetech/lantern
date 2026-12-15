import LanternProofs.ARM64.lantern_get_total_active_balance.Equal

noncomputable section

namespace Lantern.ARM64.lantern_get_total_active_balance

/-- Absolute PC traces compare runs with the same public relocations.
    Entry, execution and return are unchanged. The access trace theorem also
    holds independently of the two callee addresses. -/
def linkedMachine : Lantern.Contract.Machine Lantern.Reference.GetTotalActiveBalance.Args :=
  { machine with samePublic := fun e d =>
      machine.samePublic e d ∧
      ∀ p, Lantern.Proofs.ARM64.lantern_get_total_active_balance.HasCalleePreset e p →
        Lantern.Proofs.ARM64.lantern_get_total_active_balance.HasCalleePreset d p →
        ∃ u v, Lantern.Proofs.ARM64.lantern_get_total_active_balance.LinkedAt e p u v ∧
          Lantern.Proofs.ARM64.lantern_get_total_active_balance.LinkedAt d p u v }

theorem linkedPublicTrace : Lantern.Reference.GetTotalActiveBalance.spec.PublicTrace linkedMachine := by
  intro e d m n a f g r s ent ent' adm adm' pub
  exact publicTrace e d m n a f g r s ent ent' adm adm' pub.1

def controlExecution (e : linkedMachine.Env) (f : linkedMachine.Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List Lantern.Proofs.ARM64.Contract.Event,
    Lantern.Proofs.ARM64.Contract.DWalk e.prog e.mkEvent 0 e.state f trace ∧
    pcs = trace.map Lantern.Proofs.ARM64.Contract.Event.pc

theorem addresses (e : linkedMachine.Env) (m : Lantern.Reference.Memory)
    (a : Lantern.Reference.GetTotalActiveBalance.Args) (f : linkedMachine.Final)
    (pcs : List Lantern.Reference.Address)
    (he : Lantern.Reference.GetTotalActiveBalance.spec.entry m a)
    (ha : linkedMachine.admissible e m a) (u v : BitVec 64)
    (hl : Lantern.Proofs.ARM64.lantern_get_total_active_balance.LinkedAt e a.preset u v)
    (exe : controlExecution e f pcs) :
    pcs = Lantern.Proofs.ARM64.lantern_get_total_active_balance.controlPCs e.base u v a.preset
      (decide (Lantern.Reference.GetTotalActiveBalance.scratchSize m a <
        Lantern.Reference.GetTotalActiveBalance.requiredScratchSize m a))
      (decide (Lantern.Proofs.ARM64.lantern_get_total_active_balance.overflows m a))
      (Lantern.Reference.GetTotalActiveBalance.checkedVisits m a 0 0
        (Lantern.Reference.GetTotalActiveBalance.validatorsCount m a)) := by
  obtain ⟨_, tr, walk, eq, _⟩ := Lantern.Proofs.ARM64.lantern_get_total_active_balance.evalAt e m a he ha u v hl
  obtain ⟨_, run, rfl⟩ := exe
  obtain ⟨rfl,rfl⟩ := Lantern.Proofs.ARM64.Contract.DWalk.unique run walk
  exact eq

theorem controlTrace :
    ∀ (e d : linkedMachine.Env) (m n : Lantern.Reference.Memory)
      (a : Lantern.Reference.GetTotalActiveBalance.Args) (f g : linkedMachine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetTotalActiveBalance.spec.entry m a → Lantern.Reference.GetTotalActiveBalance.spec.entry n a →
      linkedMachine.admissible e m a → linkedMachine.admissible d n a → linkedMachine.samePublic e d →
      (∀ p, Lantern.Reference.GetTotalActiveBalance.spec.readable m a p →
        ¬Lantern.Reference.GetTotalActiveBalance.spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e d m n a f g xs ys hm hn ha hb same bytes ex ey
  obtain ⟨u, v, left, right⟩ := same.2 a.preset ha.2.1 hb.2.1
  have inp := Lantern.Reference.BalanceCall.inputs (m₂ := n) hm
    (fun p hp => bytes p hp (fun h => h))
  rw [addresses e m a f xs hm ha u v left ex, addresses d n a g ys hn hb u v right ey, same.1.1]
  exact Lantern.Proofs.ARM64.lantern_get_total_active_balance.pcs_congr inp d.base u v

end Lantern.ARM64.lantern_get_total_active_balance
