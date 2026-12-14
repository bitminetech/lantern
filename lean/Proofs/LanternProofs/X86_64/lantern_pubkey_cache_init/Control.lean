import LanternProofs.X86_64.lantern_pubkey_cache_init.Equal

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 3000000

def controlExecution (e : Env) (f : Cpu) (pcs : List Reference.Address) : Prop :=
  ∃ rows : List (Val × Instr), Lantern.Models.X86_64.Run e.fetch e.cpu rows f ∧ closes 0 rows = true ∧ pcs = rows.map Prod.fst

private theorem samePath (e₁ e₂ : Env) (a : Args) (n : Nat) (hbase : e₁.base = e₂.base) :
    trace e₁ a n = trace e₂ a n := by
  have loop : ∀ n, loopTrace e₁ n = loopTrace e₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [loopTrace, ih, loopBlock, hbase]
  simp only [trace, firstTrace, extentTrace, fixedTrace, cursorTrace, Exit.trace, hbase, loop]

theorem controlTrace (e₁ e₂ : Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (pcs₁ pcs₂ : List Reference.Address)
    (he₁ : spec.entry m₁ a) (he₂ : spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (inputs : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (w₁ : controlExecution e₁ f₁ pcs₁) (w₂ : controlExecution e₂ f₂ pcs₂) : pcs₁ = pcs₂ := by
  obtain ⟨run₁⟩ := allExecution ha₁ he₁
  obtain ⟨run₂⟩ := allExecution ha₂ he₂
  obtain ⟨r₁, wr₁, hc₁, eq₁⟩ := w₁
  obtain ⟨r₂, wr₂, hc₂, eq₂⟩ := w₂
  obtain ⟨t₁, _⟩ := closes_unique wr₁ hc₁ run₁.run.walked (traceCloses e₁ a _)
  obtain ⟨t₂, _⟩ := closes_unique wr₂ hc₂ run₂.run.walked (traceCloses e₂ a _)
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have h : readable m₁ a (addr (a.validators + j)) := by
      apply Or.inl
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact inWord he₁.validatorsFit hj
    exact inputs _ h (fun hs => hs h)
  rcases pub with ⟨base, _, _, _, _, _, _⟩
  rw [eq₁, eq₂, t₁, t₂, hn, samePath _ _ _ _ base]

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init

namespace Lantern.X86_64.lantern_pubkey_cache_init

open Lantern.Proofs.X86_64.lantern_pubkey_cache_init
open Lantern.Reference.PubkeyCacheInit

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address) :
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.X86_64.lantern_pubkey_cache_init.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂

end Lantern.X86_64.lantern_pubkey_cache_init
