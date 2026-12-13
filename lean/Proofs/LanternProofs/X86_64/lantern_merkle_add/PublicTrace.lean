import LanternProofs.X86_64.lantern_merkle_add.Replay

/-! Public trace equality for the exact relocated baseline replay. -/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private theorem visible_eq (e1 e2 : Env) (same : SamePublic e1 e2) :
    visible e1 = visible e2 := by
  rcases same with ⟨base, text, _, bound, _, rsp, _, _⟩
  funext p
  have sameStack : stack e1 p = stack e2 p := by
    unfold stack stackLow
    rw [rsp, bound]
  have codes : Contract.code e1 p = Contract.code e2 p := by unfold Contract.code; rw [base, text]
  simp only [visible, sameStack, codes]

private theorem samePublicCount (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m1 a)
    (memory : ∀ p, spec.readable m1 a p → ¬spec.secret m1 a p → m1 p = m2 p) :
    expectedSize m1 a.tree = expectedSize m2 a.tree := by
  have equalCount (off n : Nat) (room : off + n ≤ 8) :
      readLE m1 (a.tree + off) n = readLE m2 (a.tree + off) n := by
    induction n generalizing off with
    | zero => rfl
    | succ n ih =>
      have fit := entry.2.1
      unfold Fits TREE_BYTES MERKLE_DEPTH at fit
      have byteWithin : Within a.tree TREE_BYTES (addr (a.tree + off)) := by
        unfold Within TREE_BYTES MERKLE_DEPTH addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have head : byteAt m1 (a.tree + off) = byteAt m2 (a.tree + off) :=
        congrArg UInt8.ofBitVec (memory _ (.inl byteWithin) id)
      unfold readLE
      rw [head, Nat.add_assoc, ih (off + 1) (by omega)]
  have counts := equalCount 0 8 (by decide)
  unfold expectedSize u64At
  simp only [Nat.add_zero] at counts
  rw [counts]

private theorem sameLoopView (e1 e2 : Env) (a : Args) (same : visible e1 = visible e2)
    (rem level size : Nat) : loopView e1 a rem level size = loopView e2 a rem level size := by
  induction rem generalizing level size with
  | zero => rfl
  | succ rem ih =>
    unfold loopView
    by_cases odd : size % 2 = 1
    · simp [odd, oddView, frontierBytes, same]
    · by_cases empty : rem = 0
      · simp [odd, empty, evenView, frontierBytes, same]
      · simp [odd, empty, evenView, frontierBytes, same, ih]

theorem linkedPublicTrace : spec.PublicTrace linkedMachine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 entry1 entry2
    ⟨layout1, adm1, bound1⟩ ⟨layout2, adm2, bound2⟩ same memory
    ⟨tr1, ran1, closed1, eq1⟩ ⟨tr2, ran2, closed2, eq2⟩
  obtain ⟨out1, trace1, replay1, close1, _, _, _, _, _, _, view1⟩ :=
    runTreeEffect e1 m1 a entry1 layout1 adm1 bound1
  obtain ⟨out2, trace2, replay2, close2, _, _, _, _, _, _, view2⟩ :=
    runTreeEffect e2 m2 a entry2 layout2 adm2 bound2
  obtain ⟨rfl, rfl⟩ := closes_unique replay1 close1 ran1 closed1
  obtain ⟨rfl, rfl⟩ := closes_unique replay2 close2 ran2 closed2
  have visibleSame := visible_eq e1 e2 same
  have countSame := samePublicCount m1 m2 a entry1 memory
  have entrySame : entryView e1 m1 a = entryView e2 m2 a := by
    unfold entryView
    rw [countSame, sameLoopView e1 e2 a visibleSame]
    simp only [prologueView, visibleSame]
  have sameViews : publicView e1 e1.cpu trace1 = publicView e2 e2.cpu trace2 :=
    view1.trans (entrySame.trans view2.symm)
  rw [eq1, eq2]
  exact ⟨congrArg PublicView.reads sameViews, congrArg PublicView.writes sameViews,
    congrArg PublicView.calls sameViews, rfl, congrArg PublicView.steps sameViews⟩

end Lantern.Proofs.X86_64.lantern_merkle_add
