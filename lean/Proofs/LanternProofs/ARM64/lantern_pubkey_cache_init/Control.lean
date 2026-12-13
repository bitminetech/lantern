import LanternProofs.ARM64.lantern_pubkey_cache_init.Equal

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_pubkey_cache_size (wordAddr)

set_option maxHeartbeats 3000000

def controlExecution (e : Env) (f : State) (pcs : List Reference.Address) : Prop :=
  ∃ rows : List (Event), DWalk e.prog e.mkEvent 0 e.state f rows ∧ pcs = rows.map Event.pc

private theorem samePath (e₁ e₂ : Env) (a : Args) (n : Nat) (hbase : e₁.base = e₂.base) (hsp : e₁.state.sp = e₂.state.sp) :
    trace e₁ a n = trace e₂ a n := by
  have loop (i n : Nat) : loopTrace e₁ a i n = loopTrace e₂ a i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [loopTrace, ih, loopBlock, plain, hbase, hsp]
  simp only [trace, prefixEvents, extentEvents, fixedEvents, firstFields, lastFields, cursorEvents, Exit.events, plain, hbase, hsp, loop]

theorem controlTrace (e₁ e₂ : Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (f₁ f₂ : State) (pcs₁ pcs₂ : List Reference.Address)
    (he₁ : spec.entry m₁ a) (he₂ : spec.entry m₂ a)
    (ha₁ : machine.admissible e₁ m₁ a) (ha₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (inputs : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (w₁ : controlExecution e₁ f₁ pcs₁) (w₂ : controlExecution e₂ f₂ pcs₂) : pcs₁ = pcs₂ := by
  obtain ⟨run₁⟩ := allExecution ha₁ he₁
  obtain ⟨run₂⟩ := allExecution ha₂ he₂
  obtain ⟨r₁, wr₁, eq₁⟩ := w₁
  obtain ⟨r₂, wr₂, eq₂⟩ := w₂
  obtain ⟨_, t₁⟩ := DWalk.unique wr₁ run₁.walked
  obtain ⟨_, t₂⟩ := DWalk.unique wr₂ run₂.walked
  have hn : u64At m₁ a.validators = u64At m₂ a.validators := by
    apply SaturatingSub.u64At_of_sameBytes
    intro j hj
    have h : readable m₁ a (addr (a.validators + j)) := by
      apply Or.inl
      change Within a.validators 8 (BitVec.ofNat 64 (a.validators + j))
      rw [BitVec.ofNat_add]
      exact wordAddr he₁.validatorsFit hj
    exact inputs _ h (fun hs => hs h)
  rcases pub with ⟨base, _, _, _, _, sp, _⟩
  rw [eq₁, eq₂, t₁, t₂, hn, samePath _ _ _ _ base sp]

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init

namespace Lantern.ARM64.lantern_pubkey_cache_init

open Lantern.Proofs.ARM64.lantern_pubkey_cache_init
open Lantern.Reference.PubkeyCacheInit

abbrev machine := Lantern.Proofs.ARM64.lantern_pubkey_cache_init.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_pubkey_cache_init.stepBound

theorem controlTrace (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address) :
    spec.entry m₁ a → spec.entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂ :=
  Lantern.Proofs.ARM64.lantern_pubkey_cache_init.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂

end Lantern.ARM64.lantern_pubkey_cache_init
