import LanternProofs.AddBuilderToRegistry

namespace Lantern.Proofs.AddBuilderToRegistry

open Lantern.Reference Lantern.Reference.AddBuilderToRegistry Lantern.Models
open Lantern.Reference.ForkDataRoot (Wrote)
open GetIndexForNewBuilder (u64At_lt currentEpoch findRem builderBalance builderWithdrawableEpoch)

variable {a : Args} {m b : Memory} {i j p k : Nat}

set_option maxHeartbeats 1400000

theorem addrDiff {d f : Nat} (le : f ≤ d) : addr d - addr f = addr (d-f) := by
  have z : addr (d-f) + addr f = addr d := by rw [addr,addr,← BitVec.ofNat_add,Nat.sub_add_cancel le]
  exact (congrArg (fun y => y - addr f) z.symm).trans (BitVec.add_sub_cancel _ _)

theorem addrZero {d : Nat} (fit : d < 2^64) : addr d = 0#64 ↔ d = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit];rfl

def now (m : Memory) (a : Args) := currentEpoch m a.scan
def due (m : Memory) (a : Args) (i : Nat) := u64At m (pos a i+88)
def funds (m : Memory) (a : Args) (i : Nat) := u64At m (pos a i+72)
def gap (a : Args) := a.state+a.endOffset - pos a a.count
def stop (a : Args) := a.state+lastField a.preset

theorem addrVal {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem neDiff (x y : Address) : x - y ≠ 0 ↔ x.toNat ≠ y.toNat := by
  simp only [ne_eq,BitVec.toNat_inj]
  constructor
  · rintro h rfl
    exact h (BitVec.sub_self _)
  · intro h eq
    apply h
    rw [← BitVec.sub_add_cancel x y,eq];exact BitVec.zero_add _

theorem decOne (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem nowShift (m : Memory) (a : Args) :
    addr (u64At m (a.state+48)) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset = addr (now m a) := by
  rw [now,GetIndexForNewBuilder.currentEpoch_eq_shift,shiftWord];rfl

theorem nowLt (m : Memory) (a : Args) : now m a < 2^64 := by
  rw [now,GetIndexForNewBuilder.currentEpoch_eq_shift]
  exact shBound _ _ _

theorem nextPos (a : Args) (i : Nat) : addr (pos a i) + addr 96 = addr (pos a (i+1)) := by
  rw [← BitVec.ofNat_add];unfold pos;rw [Nat.mul_succ,Nat.add_assoc]

theorem gapSub (he : Entry m a) : addr (a.state+a.endOffset) - addr (pos a a.count) = addr (gap a) :=
  addrDiff (by have := he.valid;unfold pos;omega)

theorem gapLt (he : Entry m a) : gap a < 2^64 := by
  have := he.bound
  have := he.stateFit
  have := fixed he
  unfold Fits gap pos at *
  omega

theorem incLt (he : Entry m a) : a.count+1 < 2^64 := by
  have := he.bound
  have := he.stateFit
  have := he.valid
  unfold Fits at *
  omega

theorem scanStep (he : Entry m a) :
    findRem m a.scan i (k+1) = if due m a i ≤ now m a ∧ funds m a i = 0 then i
      else findRem m a.scan (i+1) k := by
  have off : GetIndexForNewBuilder.buildersPartOffset m a.scan = a.offset := he.start
  rw [findRem,builderWithdrawableEpoch,builderBalance,GetIndexForNewBuilder.builderAddr,off]
  rfl

structure Span (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

theorem Span.rd (s : Span a p) (q : Address) (h : Within p 8 q) : Readable a q := Or.inl (s.wr q h)

theorem spanState (he : Entry m a) (lo : a.state ≤ p) (hi : p+8 ≤ a.state+a.extent)
    (al : p%8 = 0) : Span a p :=
  ⟨Nat.le_trans hi he.stateFit,al,fun q h => by unfold Writable Within at *;omega⟩

theorem slotSpan (he : Entry m a) : Span a (a.state+48) := by
  have := he.valid
  have := he.bound
  have := fixed he
  have := he.stateAligned
  apply spanState he <;> omega

theorem fieldSpan (he : Entry m a) : Span a (field a) := by
  have := he.valid
  have := he.bound
  have := fixed he
  apply spanState he (show a.state ≤ field a from Nat.le_add_right ..) <;> omega

theorem countSpan (he : Entry m a) : Span a (field a+8) :=
  ⟨countFit he,by have := fixed he;omega,countWrite he⟩

theorem endSpan (he : Entry m a) : Span a (stop a) := by
  have := he.valid
  have := he.bound
  have := fixed he
  have := he.stateAligned
  unfold stop
  apply spanState he <;> omega

theorem itemSpan (he : Entry m a) (hi : i < a.count) {off : Nat} (h : off = 72 ∨ off = 88) :
    Span a (pos a i+off) := by
  have := he.valid
  have := he.bound
  have := he.aligned
  have := he.stateAligned
  unfold pos
  apply spanState he <;> omega

theorem reuse (he : Entry m a) (lt : index m a < a.count) : Bank m a 0 m := by
  have eq : next m a = a.count := ite_eq_left lt
  exact ⟨by rw [enough,eq];exact he.valid,fun _ _ => rfl,
    ⟨by have := incLt he;rw [eq];omega,eq.symm ▸ he.length⟩,fun _ h => by omega⟩

theorem canAppend (idx : index m a = a.count) : enough m a ↔ ¬ gap a < 96 := by
  unfold enough next gap pos
  rw [idx,ite_eq_right (Nat.lt_irrefl _)]
  omega

theorem appendBank (he : Entry m a) (idx : index m a = a.count) (ok : enough m a)
    (wr : Wrote m b (field a+8) 8 (a.count+1)) : Bank m a 0 b := by
  have eq : next m a = a.count + 1 := ite_eq_right (by omega)
  refine ⟨ok,fun q h => wr.2 q (fun z => h (.inr ⟨idx,z⟩)),?_,fun _ h => by omega⟩
  rw [eq]
  exact ⟨incLt he,wr.1⟩

end Lantern.Proofs.AddBuilderToRegistry
