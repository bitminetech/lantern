import LanternProofs.RISCV64.lantern_merkle_add.PublicTrace
import LanternProofs.RISCV64.lantern_merkle_add.Witness

/-! Concrete equality of the linked RV64 implementation and the EthLib-backed reference. -/
noncomputable section
namespace Lantern.RISCV64.lantern_merkle_add

open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.lantern_merkle_add
open Lantern.Reference
open Lantern.Reference.MerkleAdd

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList HasLinkedCode

def stepBound : Memory → Args → Nat := Lantern.Proofs.RISCV64.lantern_merkle_add.stepBound

attribute [local irreducible] Crypto.RISCV64.callCode stackUse

set_option maxHeartbeats 1500000 in
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry hadm
  change Env at e
  have hr : RunEnv e m a := ⟨hadm.1, hadm.2, hentry⟩
  obtain ⟨f, tail, walked, trace, ret, res, untouched⟩ := replay hr
  let events := prologueEvents (caller e) (e.cpu.reg 2#5) a ++ tail
  obtain ⟨inv, len⟩ := fullTraceProps hr trace
  change EventInv e m a events at inv
  change events.length ≤ stepBound m a at len
  have used : stackUse e events ≤ 832 := eventInv_stackUse inv
  refine ⟨⟨f, project e f.cpu events, ⟨events, ?_, rfl⟩⟩, ?_⟩
  · rw [hr.layout.exec]; exact walked
  intro g run executed
  obtain ⟨listed, ran, rfl⟩ := executed
  have actual : SailWalk e.textBytes (SHA e) e.base e.sail e.cpu g.sail g.cpu listed := by
    rw [← hr.layout.exec]; exact ran
  obtain ⟨_, cpu, obs⟩ := SailWalk.unique actual walked
  change listed = events at obs
  rw [cpu, obs]
  obtain ⟨written, read⟩ := eventInv_dataBytes inv
  refine ⟨?_, ?_⟩
  · refine
      { result := res
        writes := fun p hp => Or.inl (written p hp)
        reads := fun p hp => by
          rcases read p hp with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        unchanged := fun p hnw _ hns => untouched p hnw hns
        rollback := fun h _ _ => False.elim (h res.1)
        noFailedEffects := fun _ => rfl
        calls := eventInv_calls hr inv
        stack := used
        steps := len
        effects := rfl }
  · change Returned e g
    exact ⟨by rw [cpu]; exact ret.1, fun r h => by rw [cpu]; exact ret.2 r h⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 pub hmem hexec1 hexec2
  change Env at e₁ e₂
  change SamePublic e₁ e₂ at pub
  have hr1 : RunEnv e₁ m₁ a := ⟨hadm1.1, hadm1.2, hentry1⟩
  have hr2 : RunEnv e₂ m₂ a := ⟨hadm2.1, hadm2.2, hentry2⟩
  obtain ⟨g₁, tail₁, ref₁, trace₁, _, _, _⟩ := replay hr1
  obtain ⟨g₂, tail₂, ref₂, trace₂, _, _, _⟩ := replay hr2
  obtain ⟨evs1, ran₁, rfl⟩ := hexec1
  obtain ⟨evs2, ran₂, rfl⟩ := hexec2
  have w₁ : SailWalk e₁.textBytes (SHA e₁) e₁.base e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hr1.layout.exec]; exact ran₁
  have w₂ : SailWalk e₂.textBytes (SHA e₂) e₂.base e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hr2.layout.exec]; exact ran₂
  obtain ⟨_, _, ev₁⟩ := SailWalk.unique w₁ ref₁
  obtain ⟨_, _, ev₂⟩ := SailWalk.unique w₂ ref₂
  have count : expectedSize m₁ a.tree = expectedSize m₂ a.tree := by
    unfold expectedSize
    have hcon : ∀ j < 8, m₁ (addr (a.tree + j)) = m₂ (addr (a.tree + j)) := by
      intro j hj
      have ht : a.tree + 1288 ≤ 2 ^ 64 := hentry1.2.1
      have rd : spec.readable m₁ a (addr (a.tree + j)) :=
        Or.inl (by
          unfold Within TREE_BYTES MERKLE_DEPTH addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
      exact hmem _ rd (by simp [spec])
    rw [u64At_congr hcon]
  have same : evs1 = evs2 := ev₁.trans ((sameEvents pub count trace₁ trace₂).trans ev₂.symm)
  have inv : EventInv e₁ m₁ a evs1 := by rw [ev₁]; exact (fullTraceProps hr1 trace₁).1
  have stackIff (q : Addr) : stack e₁ q ↔ stack e₂ q := by
    unfold stack; rw [pub.2.2.2.1, pub.2.2.2.2.2.2.1]
  have imgIff (q : Addr) : image e₁ q ↔ image e₂ q := by
    unfold image; rw [pub.1, pub.2.1]
  have masks :
    (fun q => !decide (stack e₁ q) && !decide (image e₁ q)) =
    (fun q => !decide (stack e₂ q) && !decide (image e₂ q)) := by
    funext q
    have st : decide (stack e₁ q) = decide (stack e₂ q) := by
      by_cases h : stack e₁ q
      · simp [h, (stackIff q).mp h]
      · simp [h, mt (stackIff q).mpr h]
    have im : decide (image e₁ q) = decide (image e₂ q) := by
      by_cases h : image e₁ q
      · simp [h, (imgIff q).mp h]
      · simp [h, mt (imgIff q).mpr h]
    rw [st, im]
  have named := sameCalls pub hr1 hr2 inv
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]; rw [same, masks]
  · dsimp only [project, dataBytes]; rw [same, masks]
  · dsimp only [project]; rw [named, same]
  · dsimp only [project]; rw [same]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_merkle_add.nonVacuity

end Lantern.RISCV64.lantern_merkle_add
