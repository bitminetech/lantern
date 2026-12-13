import LanternProofs.RISCV64.lantern_merkle_add.Trace

/-! Compare exact traces at a shared linked layout and public leaf count. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private theorem sameCaller {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) : caller e₁ = caller e₂ := by
  unfold caller; rw [pub.1, pub.2.2.1]

private theorem sameSP {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) :
    e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := pub.2.2.2.2.2.2.1

private theorem sameLocalSP {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) :
    localSP e₁ = localSP e₂ := by unfold localSP; rw [sameSP pub]

private theorem sameCrypto {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) : SHA e₁ = SHA e₂ := by
  unfold SHA Lantern.RISCV64.lantern_sha256_short.shaAddress
  rw [pub.1, pub.2.1]

private theorem sameHash {e₁ e₂ : Env} {xs ys : List Event} (pub : SamePublic e₁ e₂)
    (x : HashExecution e₁ xs) (y : HashExecution e₂ ys) : xs = ys := by
  obtain ⟨m₁, s₁, f₁, sp₁, len₁, ent₁, adm₁, w₁, _⟩ := x
  obtain ⟨m₂, s₂, f₂, sp₂, len₂, ent₂, adm₂, w₂, _⟩ := y
  have sp : s₁.reg 2#5 = s₂.reg 2#5 := sp₁.trans ((sameLocalSP pub).trans sp₂.symm)
  have args : shortArgs (s₁.reg 2#5) = shortArgs (s₂.reg 2#5) := congrArg shortArgs sp
  have ent₂' := args.symm ▸ ent₂
  have adm₂' := args.symm ▸ adm₂
  have len₂' := args.symm ▸ len₂
  exact Lantern.RISCV64.lantern_sha256_short.pairedEvents_atLength
    ent₁ ent₂' adm₁ adm₂' pub.1 pub.2.1 sp (len₁.trans len₂'.symm) w₁ w₂

private theorem sameReturn {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) : returnEvents e₁ = returnEvents e₂ := by
  unfold returnEvents
  rw [sameCaller pub, sameLocalSP pub, sameSP pub]

private theorem sameOdd {e₁ e₂ : Env} (pub : SamePublic e₁ e₂) (a : Args) (i : Nat) :
    oddEvents e₁ a i = oddEvents e₂ a i := by
  unfold oddEvents
  rw [sameCaller pub, sameLocalSP pub, sameSP pub]

private theorem sameEven {e₁ e₂ : Env} (pub : SamePublic e₁ e₂)
    (a : Args) (i : Nat) (hash : List Event) : evenEvents e₁ a i hash = evenEvents e₂ a i hash := by
  unfold evenEvents setupEvents digestEvents carryEvents
  rw [sameCaller pub, sameLocalSP pub, sameSP pub, pub.1]

theorem sameLoop {e₁ e₂ : Env} {a} {i size} {xs ys : List Event} (pub : SamePublic e₁ e₂)
    (tx : LoopTrace e₁ a i size xs) (ty : LoopTrace e₂ a i size ys) :
    xs = ys := by
  induction tx generalizing ys with
  | out end₁ =>
    cases ty with
    | out => exact sameReturn pub
    | odd c _ => omega
    | even c _ _ _ => omega
  | @odd i size lev₁ odd₁ =>
    cases ty with
    | out c => omega
    | odd => rw [sameOdd pub a i, sameReturn pub]
    | even _ ev _ _ => omega
  | @even i size hash rest lev₁ even₁ sha₁ tail₁ ih =>
    cases ty with
    | out c => omega
    | odd _ od => omega
    | even _ _ sha₂ tail₂ =>
      rw [sameEven pub a i hash, sameHash pub sha₁ sha₂, ih tail₂]

theorem sameEvents {e₁ e₂ : Env} {m₁ m₂ a xs ys} (pub : SamePublic e₁ e₂)
    (count : expectedSize m₁ a.tree = expectedSize m₂ a.tree)
    (tx : LoopTrace e₁ a 0 (expectedSize m₁ a.tree) xs)
    (ty : LoopTrace e₂ a 0 (expectedSize m₂ a.tree) ys) :
    prologueEvents (caller e₁) (e₁.cpu.reg 2#5) a ++ xs =
      prologueEvents (caller e₂) (e₂.cpu.reg 2#5) a ++ ys := by
  have tx' : LoopTrace e₁ a 0 (expectedSize m₂ a.tree) xs := count ▸ tx
  rw [sameCaller pub, sameSP pub, sameLoop pub tx' ty]

theorem sameCalls {e₁ e₂ : Env} {m₁ m₂ a evs} (pub : SamePublic e₁ e₂)
    (hr₁ : RunEnv e₁ m₁ a) (hr₂ : RunEnv e₂ m₂ a) (inv : EventInv e₁ m₁ a evs) :
    calls e₁ evs = calls e₂ evs := by
  have names (ev : Event) (he : ev ∈ evs) : ev.target.map e₁.calleeName = ev.target.map e₂.calleeName := by
    cases target : ev.target with
    | none => rfl
    | some p =>
      rcases (inv ev he).2.1 p target with short | crypt
      · simp only [Option.map_some]
        rw [short, hr₁.layout.shortName, pub.1, hr₂.layout.shortName]
      · simp only [Option.map_some]
        rw [crypt, hr₁.layout.cryptoName, sameCrypto pub, hr₂.layout.cryptoName]
  clear inv
  unfold calls
  induction evs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filterMap_cons, names hd List.mem_cons_self,
      ih (fun ev he => names ev (List.mem_cons_of_mem _ he))]

end Lantern.Proofs.RISCV64.lantern_merkle_add
