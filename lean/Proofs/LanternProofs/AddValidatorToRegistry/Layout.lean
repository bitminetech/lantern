import LanternProofs.AddValidatorToRegistry.Profile
import LanternProofs.ForkDataRoot
import LanternProofs.AddBuilderToRegistry

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Contract Lantern.Models
open ForkDataRoot (Wrote)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
variable {m b c f : Memory} {a : Args} {i j k p n q : Nat}

structure Place (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  al : p%n = 0
  wr : ∀ q, Within p n q → Writable a q

theorem Place.rd (h : Place a p n) (q : Address) (w : Within p n q) : Readable a q :=
  .inl (h.wr q w)

theorem place (he : Entry m a) (lo : a.state ≤ p) (hi : p+n ≤ a.state+a.extent)
    (al : p%n = 0) : Place a p n :=
  ⟨Nat.le_trans hi he.stateFit,al,fun _ h => ⟨Nat.le_trans lo h.1,Nat.lt_of_lt_of_le h.2 hi⟩⟩

theorem bounds (he : Entry m a) :
    a.state+8 ≤ vh a ∧ vh a+32 ≤ ph a ∧ ph a+16 ≤ a.state+a.val ∧
    vh a%8 = 0 ∧ ph a%8 = 0 ∧ a.state + a.extent ≤ 2^64 ∧
    a.val+a.count*128 ≤ a.bal ∧ a.bal+a.count*8 ≤ a.prev ∧ a.prev ≤ a.extent ∧
    a.count+1 < 2^64 ∧ a.val%8 = 0 ∧ a.bal%8 = 0 ∧ a.state%8 = 0 := by
  have size : ∀ p k, 8 ≤ validators p ∧ validators p+32 ≤ participation p ∧
      participation p+16 ≤ StateCopySize.fixed p k ∧ validators p%8 = 0 ∧ participation p%8 = 0 := by
    intro p k; cases p <;> cases k <;> decide
  have := size a.preset a.fork
  have := he.valValid
  have := he.balValid
  have := he.fixed
  have := he.bound
  have := he.stateAligned
  have := he.valAligned
  have := he.balAligned
  have z := he.stateFit
  unfold vh ph
  unfold Fits at z
  omega

theorem extraBounds (he : Entry m a) (hf : flags a) :
    ph a+176 ≤ a.state+a.val ∧ boundary a.preset a.fork+8 ≤ a.val ∧
    boundary a.preset a.fork%8 = 0 ∧ a.prev+a.count ≤ a.curr ∧ a.curr+a.count ≤ a.scores ∧
    a.scores+a.count*8 ≤ a.stop ∧ a.stop ≤ a.extent ∧ a.scores%8 = 0 := by
  have size : ∀ p k, k ≠ .phase0 → participation p+176 ≤ StateCopySize.fixed p k ∧
      boundary p k+8 ≤ StateCopySize.fixed p k ∧ boundary p k%8 = 0 := by
    intro p k;cases p <;> cases k <;> decide
  have := size a.preset a.fork hf
  have := he.fixed
  have h := he.extra hf
  refine ⟨?_,?_,?_,h.prevValid,h.currValid,h.scoreValid,h.bound,h.scoreAligned⟩ <;>
    (try unfold ph) <;> omega

theorem extraRoom (hs : sufficient a) (hf : flags a) : a.prev+(a.count+1) ≤ a.curr ∧
    a.curr+(a.count+1) ≤ a.scores ∧ a.scores+(a.count+1)*8 ≤ a.stop := hs.2 hf

theorem constructorEntry (he : Entry m a) (hs : sufficient a) (b : Memory) :
    GetValidatorFromDeposit.Entry b a.deposit := by
  have := bounds he
  have u := hs.1.2
  have k := he.keyApart
  have c := he.credApart
  have w := he.amountApart
  refine ⟨he.keyFit,he.keyAligned,he.credFit,he.credAligned,he.amountFit,he.amountAligned,?_,?_,?_,?_,?_⟩
  all_goals simp only [Args.deposit,vhEnd,Fits,Apart] at *;omega

theorem constructorWritable (he : Entry m a) (hs : sufficient a) (q : Address)
    (h : GetValidatorFromDeposit.Writable a.deposit q) : Writable a q := by
  have := bounds he
  have := hs.1.2
  simp only [GetValidatorFromDeposit.Writable,Args.deposit,vhEnd,Writable,Within] at h ⊢
  omega

theorem inputApart (he : Entry m a) (q : Address) (h : Input a q) : ¬Writable a q := by
  have k := he.keyApart
  have c := he.credApart
  have w := he.amountApart
  simp only [Input,GetValidatorFromDeposit.Readable,Args.deposit,Writable,Within,Apart] at *
  omega

theorem valLoc (he : Entry m a) : Place a (vh a) 8 := by
  have := bounds he
  apply place he <;> omega

theorem countLoc (he : Entry m a) : Place a (vh a+8) 8 := by
  have := bounds he
  apply place he <;> omega

theorem balLoc (he : Entry m a) : Place a (vh a+16) 8 := by
  have := bounds he
  apply place he <;> omega

theorem balCountLoc (he : Entry m a) : Place a (vh a+24) 8 := by
  have := bounds he
  apply place he <;> omega

theorem prevLoc (he : Entry m a) : Place a (ph a) 8 := by
  have := bounds he
  apply place he <;> omega

theorem prevCountLoc (he : Entry m a) (hf : flags a) : Place a (ph a+8) 8 := by
  have := bounds he
  have := extraBounds he hf
  apply place he <;> omega

theorem currLoc (he : Entry m a) (hf : flags a) : Place a (ph a+16) 8 := by
  have := bounds he
  have := extraBounds he hf
  apply place he <;> omega

theorem currCountLoc (he : Entry m a) (hf : flags a) : Place a (ph a+24) 8 := by
  have := bounds he
  have := extraBounds he hf
  apply place he <;> omega

theorem scoreLoc (he : Entry m a) (hf : flags a) : Place a (ph a+160) 8 := by
  have := bounds he
  have := extraBounds he hf
  apply place he <;> omega

theorem scoreCountLoc (he : Entry m a) (hf : flags a) : Place a (ph a+168) 8 := by
  have := bounds he
  have := extraBounds he hf
  apply place he <;> omega

theorem stopLoc (he : Entry m a) (hf : flags a) : Place a (a.state+boundary a.preset a.fork) 8 := by
  have := bounds he
  have := extraBounds he hf
  apply place he <;> omega

theorem balanceLoc (he : Entry m a) (hs : sufficient a) : Place a (bhEnd a) 8 := by
  have := bounds he
  have := hs.1.2
  unfold bhEnd
  apply place he <;> omega

theorem previousLoc (he : Entry m a) (hs : sufficient a) (hf : flags a) : Place a (previousEnd a) 1 := by
  have := bounds he
  have := extraBounds he hf
  have := hs.1.2
  have := extraRoom hs hf
  unfold previousEnd
  apply place he <;> omega

theorem currentLoc (he : Entry m a) (hs : sufficient a) (hf : flags a) : Place a (currentEnd a) 1 := by
  have := bounds he
  have := extraBounds he hf
  have := hs.1.2
  have := extraRoom hs hf
  unfold currentEnd
  apply place he <;> omega

theorem inactivityLoc (he : Entry m a) (hs : sufficient a) (hf : flags a) : Place a (scoreEnd a) 8 := by
  have := bounds he
  have := extraBounds he hf
  have := hs.1.2
  have := extraRoom hs hf
  unfold scoreEnd
  apply place he <;> omega


end Lantern.Reference.AddValidatorToRegistry
