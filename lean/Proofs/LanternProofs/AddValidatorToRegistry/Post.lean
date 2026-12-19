import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ForkDataRoot
import LanternProofs.AddBuilderToRegistry

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Contract Lantern.Models
open ForkDataRoot (Wrote)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
variable {m b c f : Memory} {a : Args} {i j k p n q : Nat}



theorem unchanged (he : Entry m a) {st : Nat} (r : result m a st b)
    (q : Address) (nw : ¬Writable a q) : b q = m q := by
  rw [result] at r
  split at r
  · rename_i hs
    apply r.2.outside
    intro h
    apply nw
    rcases h with x|x|x|x|⟨hf,x⟩
    · exact (countLoc he).wr q x
    · exact (balCountLoc he).wr q x
    · exact constructorWritable he hs q x
    · exact (balanceLoc he hs).wr q x
    · rcases x with x|x|x|x|x|x
      · exact (prevCountLoc he hf).wr q x
      · exact (currCountLoc he hf).wr q x
      · exact (scoreCountLoc he hf).wr q x
      · exact (previousLoc he hs hf).wr q x
      · exact (currentLoc he hs hf).wr q x
      · exact (inactivityLoc he hs hf).wr q x
  · rw [r.2]

theorem rolled {st : Nat} (r : result m a st b)
    (bad : st ≠ 0) : ∀ q, Writable a q → b q = m q := by
  rw [result] at r
  split at r
  · exact (bad r.1).elim
  · rw [r.2];exact fun _ _ => rfl

end Lantern.Reference.AddValidatorToRegistry
