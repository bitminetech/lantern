import LanternProofs.RISCV64.lantern_zero_deltas.Observe

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers

noncomputable section

set_option maxHeartbeats 700000
set_option maxRecDepth 100000
attribute [local irreducible] count

structure Outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) (f : Final) : Prop where
  walks : Walk e.canRead false e.sail e.cpu f.sail f.cpu (canonicalTrace e m a c)
  result : result m a (f.cpu.reg 10#5).toNat f.cpu.mem
  unchanged : ∀ p, ¬writable m a p → ¬stack e p → f.cpu.mem p = m p
  returned : machine.returned e f

theorem evaluate {e m a c hi lo} (h : Ctx e m a c hi lo) : ∃ f, Outcome e m a c f := by
  by_cases hn : validatorLimit < count m a
  · obtain ⟨fS, hw, hs, hr⟩ := invalidRun h hn
    rw [invalidTrace_eq h hn] at hw
    refine ⟨⟨fS, sFinal (sBadJoin e)⟩, hw, invalidResult h hn, ?_, ⟨hr, hs⟩⟩
    intro p _ hst
    change (sFinal (sBadJoin e)).mem p = m p
    rw [sFinalMem, invalidMem]
    exact savedOutside h p hst
  · have hn' := Nat.le_of_not_lt hn
    by_cases hc : a.extent < required m a
    · obtain ⟨fS, hw, hs, hr⟩ := shortRun h hn' hc
      rw [shortTrace_eq h hn' hc] at hw
      refine ⟨⟨fS, sFinal (sShort e)⟩, hw, shortResult h hn' hc, ?_, ⟨hr, hs⟩⟩
      intro p _ hst
      change (sFinal (sShort e)).mem p = m p
      rw [sFinalMem, shortMem]
      exact savedOutside h p hst
    · have hc' : sufficient m a := Nat.le_of_not_lt hc
      obtain ⟨fS, s, hw, hs, hr, hf⟩ := successRun h hn' hc'
      rw [successTrace_eq h hn' hc' hf] at hw
      refine ⟨⟨fS, sFinal (successReturn s)⟩, hw, successfulResult h hn' hc' hf, ?_, ⟨hr, hs⟩⟩
      intro p hp hst
      exact successUntouched h hc' hf p hst (fun hi => hp (initialized_subset hc' hi))

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
