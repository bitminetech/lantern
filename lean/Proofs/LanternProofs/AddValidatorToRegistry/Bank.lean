import LanternProofs.AddValidatorToRegistry.Layout
import LanternProofs.ForkDataRoot
import LanternProofs.AddBuilderToRegistry

namespace Lantern.Reference.AddValidatorToRegistry

open Lantern.Contract Lantern.Models
open ForkDataRoot (Wrote)
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
variable {m b c f : Memory} {a : Args} {i j k p n q : Nat}

open Lantern.Proofs.AddBuilderToRegistry (atByte byteEq)
open GetMaxPayloadGasLimit (readLE_congr)

def pos (a : Args) : Nat → Nat
  | 0 => previousEnd a
  | 1 => ph a+8
  | 2 => currentEnd a
  | 3 => ph a+24
  | 4 => scoreEnd a
  | 5 => ph a+168
  | 6 => bhEnd a
  | 7 => vh a+24
  | 8 => vh a+8
  | _ => a.state
def width (i : Nat) := if i = 0 ∨ i = 2 then 1 else 8
def data (m : Memory) (a : Args) : Nat → Nat
  | 0 => 0
  | 1 => a.count+1
  | 2 => 0
  | 3 => a.count+1
  | 4 => 0
  | 5 => a.count+1
  | 6 => u64At m a.amount
  | 7 => a.count+1
  | 8 => a.count+1
  | _ => 0
def Active (a : Args) (i : Nat) := i < 9 ∧ (i < 6 → flags a)

structure Bank (m : Memory) (a : Args) (i : Nat) (b : Memory) : Prop where
  ok : sufficient a
  start : i < 6 → flags a
  cells : ∀ j, j < i → Active a j → readLE b (pos a j) (width j) = data m a j
  outside : ∀ q, (∀ j, j < i → Active a j → ¬Within (pos a j) (width j) q) → b q = m q

theorem splitNine (j : Nat) (hj : j < 9) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega

theorem activePlace (he : Entry m a) (hs : sufficient a) (h : Active a j) :
    Place a (pos a j) (width j) := by
  rcases splitNine j h.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact previousLoc he hs (h.2 (by decide))
  · exact prevCountLoc he (h.2 (by decide))
  · exact currentLoc he hs (h.2 (by decide))
  · exact currCountLoc he (h.2 (by decide))
  · exact inactivityLoc he hs (h.2 (by decide))
  · exact scoreCountLoc he (h.2 (by decide))
  · exact balanceLoc he hs
  · exact balCountLoc he
  · exact countLoc he

theorem bankStart (hs : sufficient a) (hf : flags a) : Bank m a 0 m :=
  ⟨hs,fun _ => hf,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩

theorem bankShort (hs : sufficient a) (hf : ¬flags a) : Bank m a 6 m :=
  ⟨hs,fun h => (Nat.lt_irrefl _ h).elim,fun _ h w => (hf (w.2 h)).elim,fun _ _ => rfl⟩

theorem separate (he : Entry m a) (hs : sufficient a) (x : Active a i) (y : Active a j)
    (lt : i < j) : Apart (pos a i) (width i) (pos a j) (width j) := by
  have := bounds he
  have := hs.1.2
  by_cases hf : flags a
  · have := extraBounds he hf
    have := extraRoom hs hf
    rcases splitNine i x.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases splitNine j y.1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Apart,pos,width,previousEnd,currentEnd,scoreEnd,bhEnd] <;> omega
  · have := mt x.2 hf
    have := mt y.2 hf
    have : i = 6 ∨ i = 7 ∨ i = 8 := by have := x.1;omega
    have hj : j = 6 ∨ j = 7 ∨ j = 8 := by have := y.1;omega
    rcases this with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp [Apart,pos,width,bhEnd] <;> omega

theorem Bank.next (h : Bank m a i b) (he : Entry m a) (hi : i < 9)
    (w : Wrote b c (pos a i) (width i) (data m a i)) : Bank m a (i+1) c := by
  have x : Active a i := ⟨hi,h.start⟩
  refine ⟨h.ok,fun z => h.start (by omega),?_,?_⟩
  · intro j hj y
    by_cases e : j = i
    · subst j;exact w.value
    have d := separate he h.ok y x (by omega)
    apply Eq.trans _ (h.cells j (by omega) y)
    apply readLE_congr
    intro k hk
    apply w.frame
    have := atByte (activePlace he h.ok y).fit hk
    unfold Within at *
    unfold Apart at d
    omega
  · intro q z
    exact (w.frame q (z i (by omega) x)).trans (h.outside q (fun j hj => z j (by omega)))

theorem Bank.unchanged (h : Bank m a i b) (he : Entry m a) (q : Address)
    (hw : ¬Writable a q) : b q = m q :=
  h.outside q fun _ _ x w => hw ((activePlace he h.ok x).wr q w)

theorem Bank.input (h : Bank m a i b) (he : Entry m a) (q : Address)
    (r : Input a q) : b q = m q := h.unchanged he q (inputApart he q r)

theorem Bank.refEq (h : Bank m a i b) (he : Entry m a) :
    GetValidatorFromDeposit.ref b a.deposit = GetValidatorFromDeposit.ref m a.deposit := by
  have key : ∀ j : Fin 48, byteAt b (a.key+j.val) = byteAt m (a.key+j.val) :=
    fun j => UInt8.eq_of_toBitVec_eq (h.input he _ (.inl (atByte he.keyFit j.isLt)))
  have creds : ∀ j : Fin 32, byteAt b (a.credentials+j.val) = byteAt m (a.credentials+j.val) :=
    fun j => UInt8.eq_of_toBitVec_eq (h.input he _ (.inr (.inl (atByte he.credFit j.isLt))))
  have amt : u64At b a.amount = u64At m a.amount :=
    readLE_congr fun _ z => h.input he _ (.inr (.inr (atByte he.amountFit z)))
  simp only [GetValidatorFromDeposit.ref, Args.deposit,key,creds,amt]

end Lantern.Reference.AddValidatorToRegistry
