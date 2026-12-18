import LanternReference.SrHash
import LanternModels.X86_64.lantern_sr_hashImage
import LanternProofs.X86_64.lantern_sha256_at.Equal

namespace Lantern.X86_64.lantern_sr_hash

open Lantern.Reference.SrHash
open Lantern.Proofs.X86_64.Contract

/-- The two entries expand the same body. The external call is independently
relocated at each site and bound to the pinned SHA-256 implementation. -/
def sameBody : Prop :=
  Models.X86_64.lantern_sr_hash.bytes0 = Models.X86_64.lantern_sha256_at.bytes0 ∧
  Models.X86_64.lantern_sr_hash.relocations0 =
    Models.X86_64.lantern_sha256_at.relocations0.map
      (fun r => if r.target = "crypto_sha256" then { r with target := "crypto_sr_sha256" } else r)

theorem bodyChecked : sameBody := by
  unfold sameBody
  repeat' first | rfl | constructor

abbrev stepBound := lantern_sha256_at.stepBound

def machine : Lantern.Contract.Machine Args :=
  { lantern_sha256_at.machine with
    admissible := fun e m a => sameBody ∧ lantern_sha256_at.machine.admissible e m a }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a h ha
  exact refineEqual lantern_sha256_at.equal e m a h ha.2

theorem publicTrace : spec.PublicTrace machine := by
  intro e f m n a x y r s hm hn he hf pub inputs left right
  exact lantern_sha256_at.publicTrace e f m n a x y r s hm.1 hn.1 he.2 hf.2 pub inputs left right

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, h, ha, loc, len, sep⟩ := Lantern.Proofs.X86_64.lantern_sha256_at.pairWitness
  exact ⟨e, m, a, ⟨h, loc, len, sep⟩, bodyChecked, ha⟩

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.SrHash.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.SrHash.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.SrHash.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (publicInputs : ∀ p, Lantern.Reference.SrHash.spec.readable m₁ a p →
       ¬Lantern.Reference.SrHash.spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : ∃ tr : List (BitVec 64 × X86.Instr),
       Lantern.Models.X86_64.Run e₁.fetch e₁.cpu tr f₁ ∧
       Lantern.Proofs.X86_64.Contract.closes 0 tr = true ∧ pcs₁ = tr.map Prod.fst)
    (run₂ : ∃ tr : List (BitVec 64 × X86.Instr),
       Lantern.Models.X86_64.Run e₂.fetch e₂.cpu tr f₂ ∧
       Lantern.Proofs.X86_64.Contract.closes 0 tr = true ∧ pcs₂ = tr.map Prod.fst) :
    pcs₁ = pcs₂ :=
  lantern_sha256_at.controlTrace e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂
    entry₁.1 entry₂.1 adm₁.2 adm₂.2 pub publicInputs run₁ run₂

end Lantern.X86_64.lantern_sr_hash
