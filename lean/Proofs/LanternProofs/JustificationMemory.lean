import LanternProofs.JustificationSpans

namespace Lantern.Proofs.WeighJustificationAndFinalization

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open EthLib.Consensus (Checkpoint weighJustificationAndFinalization justifyCheckpoint
  getCurrentEpoch getPreviousEpoch finalizes shiftJustificationBits liftAccessor liftArith
  getBlockRoot getBlockRootAtSlot readCircular computeStartSlotAtEpoch)
open EthLib.Base.Uint64 (mulChecked addChecked saturatingSub)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)

def Unchanged (m : Memory) (a : Args) (b : Memory) :=
  ∀ q, ¬Writable a q → b q = m q

theorem Unchanged.push {v : Nat} (h : Unchanged m a b) (span : Output a p)
    (wr : Wrote b c p 8 v) : Unchanged m a c :=
  fun q nw => (wr.frame _ (fun w => nw (span.wr q w))).trans (h q nw)

theorem keep (wr : Wrote b c p 8 k) (fit : Fits n 8) (sep : Apart n 8 p 8) :
    u64At c n = u64At b n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte fit hl
  apply wr.frame
  unfold Within Apart at *
  omega



def target (a : Args) (j : Nat) : UInt64 :=
  if j = 0 then (bits a).toUInt64 else
  if j < 6 then a.words (j+5) else
  if j < 11 then
    if pick a = 0 then a.words j
    else if j = 6 then (chosen a).toUInt64 else a.roots (rowIndex a) (j-7)
  else a.words (finalIndex a+(j-11))

theorem decoded {w v : Nat → UInt64} {j : Nat} {e : UInt64}
    (h : w j = e) (r : ∀ k, k < 4 → w (j+1+k) = v k) :
    checkpoint w j = (⟨e,digest v⟩ : Checkpoint) := by
  have root : digest (fun k => w (j+1+k)) = digest v := by
    unfold digest
    apply Vector.ext
    intro l hl
    simp only [Vector.getElem_ofFn,Fin.val_mk,r (l/8) (by omega)]
  rw [checkpoint,h,root]

theorem previousWords (a : Args) :
    checkpoint (target a) 1 = checkpoint a.words 6 := by
  refine decoded (v:=fun k => a.words (6+1+k)) (e:=a.words 6) rfl ?_
  intro k hk
  simp [target,show 1+1+k < 6 by omega,show 1+1+k+5 = 6+1+k by omega] <;> omega

theorem currentWords (a : Args) :
    checkpoint (target a) 6 = newCurrent a := by
  unfold newCurrent
  by_cases h : pick a = 0
  · rw [ite_eq_left h]
    refine decoded (v:=fun k => a.words (6+1+k)) (e:=a.words 6) (by simp [target,h]) ?_
    intro k hk
    simp [target,h,show ¬7+k < 6 by omega,show 6+1+k < 11 by omega]
  rw [ite_eq_right h]
  refine decoded (v:=a.roots (rowIndex a)) (e:=(chosen a).toUInt64) (by simp [target,h]) ?_
  intro k hk
  simp [target,h,show ¬7+k < 6 by omega,show 6+1+k < 11 by omega,show 6+1+k ≠ 6 by omega,show 6+1+k-7=k by omega]

theorem finalizedWords (a : Args) :
    checkpoint (target a) 11 = checkpoint a.words (finalIndex a) := by
  refine decoded (v:=fun k => a.words (finalIndex a+1+k)) (e:=a.words (finalIndex a)) rfl ?_
  intro k hk
  simp [target,show ¬11+1+k < 6 by omega,show ¬11+1+k < 11 by omega,
    show finalIndex a+(11+1+k-11) = finalIndex a+1+k by omega]

theorem achieved (ok : ref a = .ok (updated a)) : Success a (target a) := by
  have hv : (target a 0).toNat = bits a := nat64 (by have := bitsBound a;omega)
  exact ⟨_,ok,hv.symm ▸ bitsBound a,by rw [hv];rfl,(previousWords a).symm,
    (currentWords a).symm,(finalizedWords a).symm⟩

/-- Write order preserves each source until the last copy from it. -/
def order (j : Nat) := if j < 11 then j+5 else j-11
structure Progress (m : Memory) (a : Args) (b : Memory) (n : Nat) : Prop where
  frame : Unchanged m a b
  read : ∀ j, j < 16 → u64At b (cell a j) =
    if order j < n then (target a j).toNat else (a.words j).toNat
  roots : ∀ i, i < history a → ∀ k, k < 4 → u64At b (table a i k) = (a.roots i k).toNat

theorem beginWrite (he : Entry m a) : Progress m a m 0 :=
  ⟨fun _ _ => rfl, fun j hj => by simpa using he.words j hj, he.roots⟩

theorem Progress.old (h : Progress m a b n) (j : Nat) (hj : j < 16) (future : n ≤ order j) :
    u64At b (cell a j) = (a.words j).toNat := by
  rw [h.read j hj,ite_eq_right (Nat.not_lt.mpr future)]

theorem Progress.advance (he : Entry m a) (h : Progress m a b n) (j : Nat) (hj : j < 16)
    (atIndex : order j = n) {v : Nat} (put : Wrote b c (cell a j) 8 v)
    (val : v = (target a j).toNat) : Progress m a c (n+1) := by
  refine ⟨h.frame.push (cellSpan he j hj).toOutput put,?_,?_⟩
  · intro i hi
    by_cases eq : i = j
    · subst i;rw [ite_eq_left (by omega)]
      exact put.value.trans val
    have sep : Apart (cell a i) 8 (cell a j) 8 := by unfold Apart cell;omega
    rw [keep put (cellSpan he i hi).fit sep,h.read i hi]
    have ne : order i ≠ n := by unfold order at *;split at atIndex <;> split <;> omega
    split <;> split <;> first | rfl | omega
  · intro i hi k hk
    have sep : Apart (table a i k) 8 (cell a j) 8 := by
      have := bounds he
      unfold Apart table cell;omega
    rw [keep put (tableSpan he i k hi hk).fit sep,h.roots i hi k hk]

theorem Progress.unchangedFinal (h : Progress m a b 0) (hz : source a = 0) :
    Progress m a b 5 := by
  rw [srcZero] at hz
  refine ⟨h.frame,fun j hj => ?_,h.roots⟩
  rw [h.old j hj (Nat.zero_le _)]
  split
  · rename_i hit
    have high : 11 ≤ j := by unfold order at hit; split at hit <;> omega
    simp [target,hz,show j ≠ 0 by omega,show ¬j < 6 by omega,show ¬j < 11 by omega,
      show 11+(j-11)=j by omega]
  · rfl

theorem Progress.unchangedCurrent (h : Progress m a b 11) (hz : pick a = 0) :
    Progress m a b 16 := by
  refine ⟨h.frame,fun j hj => ?_,h.roots⟩
  rw [h.read j hj,ite_eq_left (show order j < 16 by unfold order;split <;> omega)]
  split
  · rfl
  rename_i miss
  have hi : 6 ≤ j ∧ j < 11 := by unfold order at miss; split at miss <;> omega
  simp [target,hz,hi.2,show j ≠ 0 by omega,show ¬j < 6 by omega]

theorem successResult (he : Entry m a) (h : Progress m a b 16) (ok : ref a = .ok (updated a))
    (out : Wrote b c a.out 8 0) : Unchanged m a c ∧ Result m a 0 c := by
  refine ⟨h.frame.push (outSpan he) out,rfl,.inl ⟨⟨by decide,out.value⟩,target a,?_,achieved ok⟩⟩
  intro j hj
  have sep : Apart (cell a j) 8 a.out 8 := by
    have := he.stateOut;have := bounds he
    unfold Apart cell at *;omega
  rw [keep out (cellSpan he j hj).fit sep,h.read j hj,ite_eq_left (by unfold order;split <;> omega)]

theorem errorResult (he : Entry m a) (bad : Failure a n)
    (out : Wrote m c a.out 8 n) (hn : n < 2^64) : Unchanged m a c ∧ Result m a 0 c := by
  have h : Unchanged m a m := fun _ _ => rfl
  refine ⟨h.push (outSpan he) out,rfl,.inr ⟨n,⟨hn,out.value⟩,bad,fun q hq => ?_⟩⟩
  apply out.frame
  have := he.stateOut
  unfold Within Apart at *;omega

end Lantern.Proofs.WeighJustificationAndFinalization
