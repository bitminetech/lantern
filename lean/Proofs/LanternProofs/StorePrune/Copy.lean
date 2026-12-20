import LanternProofs.StorePrune.Index

namespace Lantern.Reference.StorePrune
open Lantern.Models
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
open Lantern.Reference.GetCurrentStoreEpoch (u64At_lt)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {m b c d : Memory} {a : Args} {i j k f p n x : Nat} {q : Address}
/-- Loop invariant in byte offsets. Source and destination are distinct
whole nodes, so even the final word is read from the original source. -/
structure Prefix (b c : Memory) (a : Args) (src dst n : Nat) : Prop where
  away : Away b c (row a dst) n
  words : ∀ off, off%8 = 0 → off+8 ≤ n →
    u64At c (row a dst+off) = u64At b (row a src+off)

theorem Prefix.empty (b : Memory) (a : Args) (i j : Nat) : Prefix b b a i j 0 :=
  ⟨fun _ _ => rfl,fun _ _ lt => False.elim (by omega)⟩

theorem Prefix.append (h : Entry m a) (hi : i < a.blocks) (lt : j < i)
    (hp : p%8 = 0) (ht : p+8 ≤ stride a.preset) (inv : Prefix b c a i j p)
    (write : Stored c d (row a j+p) 8 (u64At c (row a i+p))) :
    Prefix b d a i j (p+8) := by
  have step : Away c d (row a j+p) 8 := write.away
  refine ⟨(inv.away.grow (Nat.le_refl _) (by omega)).trans (step.grow (by omega) (by omega)),?_⟩
  intro off al endOff
  by_cases same : off = p
  · subst off
    have gap := separated a lt
    have fit := (rowWord h hi ht hp).1
    exact write.value.trans (inv.away.word fit (by unfold Apart;omega))
  have fit := (rowWord h (i:=j) (by omega) (show off+8 ≤ stride a.preset by omega) al).1
  rw [step.word fit (by unfold Apart;omega)]
  exact inv.words off al (by omega)

theorem Prefix.complete (inv : Prefix b c a i j (stride a.preset)) :
    Moved b c a i j := ⟨inv.away,inv.words⟩

end Lantern.Reference.StorePrune
