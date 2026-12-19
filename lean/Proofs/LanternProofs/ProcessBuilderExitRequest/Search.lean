import LanternProofs.ProcessBuilderExitRequest.Balance

namespace Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open EthLib.Consensus (Builder BuilderPendingWithdrawal BuilderPendingPayment findBuilderByPubkey
  processBuilderExitRequest getBuilder isActiveBuilder getCurrentEpoch getPendingBalanceToWithdrawForBuilder
  initiateBuilderExit pendingBuilderTotal owedBy liftAccessor liftArith FAR_FUTURE_EPOCH)
open EthLib.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false
variable {m b c : Memory} {a : Args} {i j k p q n acc : Nat}

def addrTest (a : Args) (i : Nat) :=
  if (a.builder i).executionAddress = a.query.sourceAddress then outcome a i (total a i)
  else .unchanged

def EqualThrough {n : Nat} (x y : Vector UInt8 n) (k : Nat) := ∀ j, j < k → x[j]! = y[j]!
theorem EqualThrough.eq {x y : Vector UInt8 n} (h : EqualThrough x y n) : x = y := by
  apply Vector.ext
  intro j hj
  simpa only [getElem!_pos x j hj,getElem!_pos y j hj] using h j hj

theorem addressWalk (hi : i < a.size) (fuel : k+n+1 = 20)
    (priorBytes : EqualThrough (a.builder i).executionAddress a.query.sourceAddress k) :
    Reaches a (addrTest a i) (.addressAt i k) (2*(n+1)+feeBound a) := by
  induction n generalizing k with
  | _ =>
    have hk : k < 20 := by omega
    apply Reaches.weaken (n:=2*(19-k)+feeBound a+1+1) _ (by omega)
    apply before
    · exact ⟨hi,hk⟩
    rw [next]
    split
    · rename_i same
      have more : EqualThrough (a.builder i).executionAddress a.query.sourceAddress (k+1) := by
        intro j hj
        by_cases lt : j < k
        · exact priorBytes _ lt
        · obtain rfl : j = k := by omega
          exact UInt8.toNat_inj.mp same
      apply before
      · exact ⟨hi,hk⟩
      rw [next]
      first
      | have fin : k+1 = 20 := by omega
        rw [ite_eq_left fin]
        rw [fin] at more
        rw [addrTest,ite_eq_left more.eq]
        exact (beginList hi).weaken (by omega)
      | rename_i nn ih
        rw [ite_eq_right (by omega)]
        exact (ih (k:=k+1) (by omega) more).weaken (by omega)
    · rename_i different
      have diff : (a.builder i).executionAddress ≠ a.query.sourceAddress := by
        intro e
        apply different
        unfold byte source
        rw [e]
      rw [addrTest,ite_eq_right diff]
      exact (valid a).weaken (by omega)

theorem checkBuilder (hi : i < a.size) :
    Reaches a (decision a i) (.hit i) (feeBound a+44) := by
  apply before
  · exact hi
  rw [next]
  apply before
  · exact hi
  rw [next]
  by_cases ha : active a i
  · rw [ite_eq_left ha]
    apply before
    · exact hi
    rw [next]
    by_cases hf : far a i
    · rw [ite_eq_left hf]
      apply before
      · exact hi
      rw [next]
      have eq : decision a i = addrTest a i := by
        unfold active at ha
        unfold far at hf
        rw [decision,ite_eq_left ha,ite_eq_left hf];rfl
      rw [eq]
      exact (addressWalk (n:=19) (k:=0) hi rfl (fun _ h => (Nat.not_lt_zero _ h).elim)).weaken (by omega)
    · rw [ite_eq_right hf]
      unfold active at ha
      unfold far at hf
      rw [decision,ite_eq_left ha,ite_eq_right hf]
      exact (valid a).weaken (by omega)
  · rw [ite_eq_right ha]
    unfold active at ha
    rw [decision,ite_eq_right ha]
    exact (valid a).weaken (by omega)

theorem packMore {x y : Vector UInt8 48} (h : EqualThrough x y k) (eq : pack x k = pack y k) :
    EqualThrough x y (k+4) := by
  intro j hj
  by_cases lt : j < k
  · exact h _ lt
  unfold pack at eq
  have x0 : (x[k]!).toNat < 256 := (x[k]!).toBitVec.isLt
  have y0 : (y[k]!).toNat < 256 := (y[k]!).toBitVec.isLt
  have x1 : (x[k+1]!).toNat < 256 := (x[k+1]!).toBitVec.isLt
  have y1 : (y[k+1]!).toNat < 256 := (y[k+1]!).toBitVec.isLt
  have x2 : (x[k+2]!).toNat < 256 := (x[k+2]!).toBitVec.isLt
  have y2 : (y[k+2]!).toNat < 256 := (y[k+2]!).toBitVec.isLt
  have x3 : (x[k+3]!).toNat < 256 := (x[k+3]!).toBitVec.isLt
  have y3 : (y[k+3]!).toNat < 256 := (y[k+3]!).toBitVec.isLt
  rcases (show j=k ∨ j=k+1 ∨ j=k+2 ∨ j=k+3 by omega) with rfl|rfl|rfl|rfl <;>
    apply UInt8.toNat_inj.mp <;> omega

def Good (a : Args) (s : Block) (n : Nat) := ∃ o, Agreement a o ∧ Reaches a o s n
variable {s : Block}
theorem Good.weaken (h : Good a s n) (le : n ≤ k) : Good a s k := by
  obtain ⟨o,u,r⟩ := h
  exact ⟨o,u,r.weaken le⟩
theorem stepGood (hs : permitted a s) (h : Good a (next a s) n) : Good a s (n+1) := by
  obtain ⟨o,u,r⟩ := h
  exact ⟨o,u,before hs r⟩

theorem keyWalk (he : Entry m a) (hi : i < a.size) (prior : NoEarlier a i)
    (fuel : k+4*(n+1) = 48)
    (priorBytes : EqualThrough (a.builder i).pubkey.bytes a.query.pubkey.bytes k)
    (miss : ¬keyMatch a i → Good a (.advance i) (p+feeBound a+44)) :
    Good a (.keyAt i k) (2*(n+1)+p+feeBound a+44) := by
  induction n generalizing k with
  | _ =>
    have hk : k%4 = 0 ∧ k+4 ≤ 48 := by omega
    apply stepGood
    · exact ⟨hi,hk⟩
    rw [next]
    split
    · rename_i same
      have more := packMore priorBytes same
      apply stepGood
      · exact ⟨hi,hk⟩
      rw [next]
      first
      | have fin : k+4 = 48 := by omega
        rw [ite_eq_left fin]
        rw [fin] at more
        have eq : keyMatch a i := by
          unfold keyMatch
          have heq := more.eq
          have aux (x y : EthLib.Cryptography.Bls.BLSPubkey) (h : x.bytes = y.bytes) : x = y := by
            cases x;cases y;exact congrArg _ h
          exact aux _ _ heq
        exact ⟨_,chosen he hi prior eq,(checkBuilder hi).weaken (by omega)⟩
      | rename_i nn ih
        rw [ite_eq_right (by omega)]
        exact (ih (k:=k+4) (by omega) more).weaken (by omega)
    · rename_i different
      apply Good.weaken (miss ?_) (by omega)
      intro eq
      apply different
      unfold keyMatch at eq
      unfold key want
      rw [eq]

theorem searchWalk (he : Entry m a) (fuel : i+n = a.size) (prior : NoEarlier a i) :
    Good a (.search i) (27*n+feeBound a+45) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at fuel
    subst i
    apply stepGood
    · exact Nat.le_refl _
    rw [next,ite_eq_left rfl]
    exact ⟨_,absent prior,(valid a).weaken (by omega)⟩
  | succ n ih =>
    have hi : i < a.size := by omega
    apply stepGood
    · exact Nat.le_of_lt hi
    rw [next,ite_eq_right (Nat.ne_of_lt hi)]
    apply stepGood
    · exact hi
    rw [next]
    apply Good.weaken (n:=2*12+(27*n+2)+feeBound a+44) _ (by omega)
    apply keyWalk (n:=11) he hi prior rfl (fun _ h => (Nat.not_lt_zero _ h).elim)
    intro ne
    apply stepGood
    · exact hi
    rw [next]
    apply Good.weaken (ih (i:=i+1) (by omega) ?_) (by omega)
    intro j hj
    by_cases lt : j < i
    · exact prior j lt
    · obtain rfl : j = i := by omega
      exact ne

def budget (a : Args) := 27*a.size+feeBound a+46
structure Schedule (a : Args) (o : Outcome) (path : Tape) : Prop where
  agree : Agreement a o
  route : Path a o .init path
  bound : path.length ≤ budget a

theorem scheduleExists (he : Entry m a) : ∃ last path, Schedule a last path := by
  have go : Good a .init (budget a) := by
    unfold budget
    apply stepGood
    · exact True.intro
    exact searchWalk (n:=a.size) he (Nat.zero_add _) (fun _ h => (Nat.not_lt_zero _ h).elim)
  obtain ⟨o,h,l,r,b⟩ := go
  exact ⟨o,l,h,r,b⟩

end Lantern.Proofs.ProcessBuilderExitRequest
