import LanternReference.WithdrawalQueue

namespace Lantern.Reference.UpdatePendingPartialWithdrawals

abbrev Args := WithdrawalQueue.Args
abbrev spec := WithdrawalQueue.specialize false
abbrev ref := WithdrawalQueue.ref
theorem capacity : spec.CapacityRulesOutTooSmall := WithdrawalQueue.capacity _
abbrev ControlTrace (machine : Lantern.Contract.Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.UpdatePendingPartialWithdrawals
