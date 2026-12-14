import LanternProofs.ARM64.lantern_seen_size.Checks

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

inductive ProductPhase where
  | bits | blocks

def ProductPhase.word : ProductPhase → Nat
  | .bits => 16
  | .blocks => 22

def ProductPhase.source : ProductPhase → Nat
  | .bits => 3
  | .blocks => 4

def ProductPhase.stride : ProductPhase → Nat
  | .bits => 320
  | .blocks => 48

def ProductPhase.path (p : ProductPhase) (path : List Nat) (steps : Nat) : List Nat :=
  (List.range steps).foldl (fun acc j => acc ++ [4 * (p.word + j)]) path

structure ProductDone (e : Env) (a : Args) (phase : ProductPhase) (path : List Nat)
    (s : State) (sum : Nat) where
  p : Point e a (4 * (phase.word + 6)) (phase.path path 6)
  total : value p.state 6 = addr sum
  fixed : ∀ j, j < 32 → j ≠ 6 → j ≠ 7 → j ≠ 8 → value p.state j = value s j

private theorem withinProduct (phase : ProductPhase) (i : Fin 6) : phase.word + i.val < 40 := by
  cases phase <;> decide +revert

private theorem productPure (phase : ProductPhase) (i : Fin 6) :
    4 * (phase.word + i.val) ≠ 0 ∧ 4 * (phase.word + i.val) ≠ 4 ∧
    4 * (phase.word + i.val) ≠ 120 ∧ 4 * (phase.word + i.val) ≠ 140 := by
  cases phase <;> decide +revert

/-- Both six-word product chunks use UMULH/CBNZ, followed by MUL/ADDS/BCS. -/
theorem product (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (phase : ProductPhase) {path : List Nat}
    (p : Point e a (4 * phase.word) path)
    (count total : Nat) (hc : count < 2 ^ 64) (ht : total < 2 ^ 64)
    (src : value p.state phase.source = addr count) (acc : value p.state 6 = addr total) :
    if count * phase.stride < 2 ^ 64 then
      if total + count * phase.stride < 2 ^ 64 then
        Nonempty (ProductDone e a phase path p.state (total + count * phase.stride))
      else Nonempty (Point e a 152 (phase.path path 6))
    else Nonempty (Point e a 152 (phase.path path 3)) := by
  let stride : BitVec 16 := BitVec.ofNat 16 phase.stride
  have hi0 : instrs[phase.word]! = movZ 7 stride := by cases phase <;> rfl
  have hi1 : instrs[phase.word + 1]! = umulh phase.source 7 := by cases phase <;> rfl
  have hi2 : instrs[phase.word + 2]! = cbnz 8 (addr (152 - 4 * (phase.word + 2))) :=
    by cases phase <;> rfl
  have hi3 : instrs[phase.word + 3]! = mul phase.source 7 := by cases phase <;> rfl
  have hi4 : instrs[phase.word + 4]! = adds 6 6 8 0 := by cases phase <;> rfl
  have hi5 : instrs[phase.word + 5]! = .bCond .CS (addr (152 - 4 * (phase.word + 5))) :=
    by cases phase <;> rfl
  have hpc2 : 4 * (phase.word + 2) + (152 - 4 * (phase.word + 2)) = 152 :=
    by cases phase <;> decide
  have hpc5 : 4 * (phase.word + 5) + (152 - 4 * (phase.word + 5)) = 152 :=
    by cases phase <;> decide
  have hc32 : phase.source < 32 := by cases phase <;> decide
  have hc7 : phase.source ≠ 7 := by cases phase <;> decide
  have hc8 : phase.source ≠ 8 := by cases phase <;> decide
  have hs320 : phase.stride ≤ 320 := by cases phase <;> decide
  have stride64 : stride.zeroExtend 64 = addr phase.stride := by cases phase <;> rfl
  let s1 := (put p.state 7 (stride.zeroExtend 64)).advancePC
  let q1 := assign ha (i := ⟨phase.word, withinProduct phase 0⟩) p 7 (stride.zeroExtend 64)
    (by decide) (by rw [hi0]; rfl) (by rw [hi0]; rfl)
    (by rw [hi0]; rfl) (productPure phase 0)
    (by rw [hi0]; exact moveStep _ _ _ _)
  have q1s : q1.state = s1 := rfl
  let high := (((value s1 phase.source).zeroExtend 128 * (value s1 7).zeroExtend 128) >>> 64).truncate 64
  let s2 := (put s1 8 high).advancePC
  let q2 := assign ha (i := ⟨phase.word + 1, withinProduct phase 1⟩) q1 8 high
    (by decide) (by rw [hi1]; rfl) (by rw [hi1]; rfl)
    (by rw [hi1]; rfl) (productPure phase 1) (by
      rw [hi1, q1s]
      exact highStep _ _ _ _)
  have q2s : q2.state = s2 := rfl
  have hsource : value s1 phase.source = addr count := by
    simp only [s1, value_advancePC, value_put_ne _ _ _ (by decide : 7 < 32) hc32 hc7]
    exact src
  have hstride : value s1 7 = addr phase.stride := by
    simp only [s1, value_advancePC, value_put_same _ _ (by decide : 7 < 31), stride64]
  have highOk : value s2 8 = 0#64 ↔ count * phase.stride < 2 ^ 64 := by
    simp only [s2, value_advancePC, value_put_same _ _ (by decide : 8 < 31), high, hsource, hstride]
    exact highProduct hc hs320
  by_cases hp : count * phase.stride < 2 ^ 64
  · rw [ite_eq_left hp]
    have pass : (value q2.state 8 != 0) = false := by rw [q2s, highOk.mpr hp]; rfl
    let q3 := checkZero ha (i := ⟨phase.word + 2, withinProduct phase 2⟩)
      q2 8 (152 - 4 * (phase.word + 2)) false pass hi2 (productPure phase 2)
    let s3 := s2.setPC (s2.pc + 4)
    have q3s : q3.state = s3 := rfl
    let s4 := (put s3 8 (value s3 phase.source * value s3 7)).advancePC
    let q4 := assign ha (i := ⟨phase.word + 3, withinProduct phase 3⟩)
      q3 8 (value s3 phase.source * value s3 7) (by decide)
      (by rw [hi3]; rfl) (by rw [hi3]; rfl) (by rw [hi3]; rfl)
      (productPure phase 3) (by rw [hi3, q3s]; exact lowStep _ _ _ _)
    have q4s : q4.state = s4 := rfl
    let q5 := checkedAdd ha (i := ⟨phase.word + 4, withinProduct phase 4⟩)
      q4 8 0 (by decide) hi4 (productPure phase 4)
    have q5s : q5.state = addState s4 8 0 := rfl
    have h4 (j : Nat) (hj : j < 32) (h7 : j ≠ 7) (h8 : j ≠ 8) :
        value s4 j = value p.state j := by
      simp only [s4, s3, s2, s1, value_advancePC, value_setPC, value_put_ne _ _ _
        (by decide : 7 < 32) hj h7, value_put_ne _ _ _ (by decide : 8 < 32) hj h8]
    have hprod : value s4 8 = addr (count * phase.stride) := by
      simp only [s4, s3, s2, value_advancePC, value_setPC, value_put_same _ _ (by decide : 8 < 31),
        value_put_ne _ _ _ (by decide : 8 < 32) (by decide : 7 < 32) (by decide : 7 ≠ 8),
        value_put_ne _ _ _ (by decide : 8 < 32) hc32 hc8, hsource, hstride, wordMul]
    have carry : q5.state.pstate.c = decide (2 ^ 64 ≤ total + count * phase.stride) := by
      rw [q5s]
      change (AddWithCarry64 (value s4 6) (value s4 8 <<< (0 : Nat)) false).2.c = _
      rw [BitVec.shiftLeft_zero, h4 6 (by decide) (by decide) (by decide), acc, hprod]
      exact sumCarryOfNat ht hp
    have sum : value q5.state 6 = addr (total + count * phase.stride) := by
      simp only [q5s, addState, value_advancePC, value_setPState,
        value_put_same _ _ (by decide : 6 < 31), BitVec.shiftLeft_zero,
        h4 6 (by decide) (by decide) (by decide), acc, hprod, wordAdd]
    by_cases hoff : total + count * phase.stride < 2 ^ 64
    · rw [ite_eq_left hoff]
      have hno := carry.trans (decide_eq_false (Nat.not_le_of_gt hoff))
      let q6 := checkCarry ha (i := ⟨phase.word + 5, withinProduct phase 5⟩)
        q5 (152 - 4 * (phase.word + 5)) false hno hi5 (productPure phase 5)
      have q6s : q6.state = q5.state.setPC (q5.state.pc + 4) := rfl
      refine ⟨⟨q6, ?_, ?_⟩⟩
      · simpa only [q6s, value_setPC] using sum
      · intro j hj hj6 hj7 hj8
        simp only [q6s, q5s, addState, value_advancePC, value_setPC, value_setPState,
          value_put_ne _ _ _ (by decide : 6 < 32) hj hj6, h4 j hj hj7 hj8]
    · rw [ite_eq_right hoff]
      have hy := carry.trans (decide_eq_true (Nat.le_of_not_gt hoff))
      exact ⟨hpc5 ▸ checkCarry ha (i := ⟨phase.word + 5, withinProduct phase 5⟩)
        q5 (152 - 4 * (phase.word + 5)) true hy hi5 (productPure phase 5)⟩
  · rw [ite_eq_right hp]
    have hne : value q2.state 8 ≠ 0#64 := fun h => hp (highOk.mp (q2s ▸ h))
    have fail : (value q2.state 8 != 0) = true := bne_iff_ne.mpr hne
    exact ⟨hpc2 ▸ checkZero ha (i := ⟨phase.word + 2, withinProduct phase 2⟩)
      q2 8 (152 - 4 * (phase.word + 2)) true fail hi2 (productPure phase 2)⟩

end Lantern.Proofs.ARM64.lantern_seen_size
