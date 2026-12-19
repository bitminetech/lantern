import LanternReference.GetBuilderWithdrawals
import LanternProofs.AddBuilderScan

namespace Lantern.Proofs.GetBuilderWithdrawals

open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.Reference.WithdrawalAppend (word)
open GetIndexForNewBuilder (u64At_lt)
open Lantern.Models

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

variable {a : Args} {m b c : Memory} {p n i j k : Nat}

theorem params (a : Args) :
    limit a ≤ 15 ∧ listBytes a.preset ≤ 792 ∧ extent a = 40+maxCount a.preset*48 ∧
    limit a < maxCount a.preset ∧ AddBuilderToRegistry.lastField a.preset%8 = 0 := by
  unfold limit extent
  cases a.preset <;> decide

theorem bounds (a : Args) : count a ≤ 15 ∧ count a ≤ a.queued ∧ count a < maxCount a.preset := by
  have := params a
  unfold count
  omega

theorem inside (a : Args) : 40+count a*48 ≤ extent a := by
  have := params a
  have := bounds a
  omega

structure Input (a : Args) (p n : Nat) : Prop where
  fit : Fits p n
  aligned : p%8 = 0
  rd : ∀ q, Within p n q → Readable a q

theorem priorSpan (he : Entry m a) : Input a (a.prior+16) 8 :=
  ⟨by have := he.priorFit;unfold Fits at *;omega,
   by have := he.priorAligned;omega,fun _ h => .inr (.inr (.inl h))⟩

theorem indexSpan (he : Entry m a) : Input a a.number 8 :=
  ⟨he.keyFit,he.keyAligned,fun _ h => .inr (.inl h)⟩

theorem fieldSpan (he : Entry m a) (j : Nat) (hj : j = 0 ∨ j = 8) :
    Input a (field a+j) 8 := by
  have := he.headerFit
  have := params a
  have := he.stateAligned
  refine ⟨by unfold Fits at *;omega,by unfold field;omega,fun q h => .inl ?_⟩
  unfold Within at *
  omega

theorem itemSpan (he : Entry m a) (hi : i < count a) {off : Nat}
    (lo : off%8 = 0) (lim : off+n ≤ 40) : Input a (source a i+off) n := by
  have := bounds a
  have := he.rows
  have := he.stateAligned
  have := he.aligned
  unfold source
  refine ⟨by unfold Fits at *;omega,by unfold base;omega,fun q h => .inr (.inr (.inr ?_))⟩
  unfold Within at *
  omega

structure Output (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ q, Within p 8 q → Writable a q

theorem outSpan (he : Entry m a) {off : Nat} (lo : off%8 = 0) (lim : off+8 ≤ 40) :
    Output a (a.out+off) := by
  have := inside a
  have := he.outFit
  have := he.outAligned
  refine ⟨by unfold Fits at *;omega,by omega,?_⟩
  intro q h
  unfold Writable Within at *
  omega

theorem destSpan (he : Entry m a) (hi : i < count a) {off : Nat}
    (lo : off%8 = 0) (lim : off+8 ≤ 88) : Output a (dest a i+off) := by
  have := inside a
  have := he.outFit
  have := he.outAligned
  unfold dest
  refine ⟨by unfold Fits at *;omega,by omega,?_⟩
  intro q h
  unfold Writable Within at *
  omega

def flagged (m : Memory) (p : Nat) :=
  (EthLib.Consensus.convertBuilderIndexToValidatorIndex (UInt64.ofNat (u64At m p))).toNat

theorem flag (m : Memory) (p : Nat) : addr (u64At m p) ||| addr (2^40) = addr (flagged m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide : 2^40 < 2^64),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show flagged m p < 2^64 from UInt64.toNat_lt _)]
  unfold flagged EthLib.Consensus.convertBuilderIndexToValidatorIndex
  rw [UInt64.toNat_or,WithdrawalAppend.u64exact]
  rfl

def value (m : Memory) (a : Args) (i : Nat) : Nat → Nat
  | 0 => a.first+i
  | 1 => flagged m (source a i+32)
  | 2 => u64At m (source a i)
  | 3 => u64At m (source a i+8)
  | 4 => u32At m (source a i+16)
  | _ => u64At m (source a i+24)

theorem valEq (ok : good a) (hi : i < count a) (m : Memory) (j : Nat) :
    word (row m a i) j = value m a i j := by
  let d : WithdrawalAppend.Args := ⟨a.preset,0,0,0,source a i,0,0,0,0⟩
  match j with
  | 0 => exact UInt64.toNat_ofNat_of_lt' (by have := ok.2;omega : a.first+i < 2^64)
  | 1 => rfl
  | 2 => exact WithdrawalAppend.pad_read (k:=.address) (a:=d) (m:=m) (i:=0) (by decide)
  | 3 => exact WithdrawalAppend.pad_read (k:=.address) (a:=d) (m:=m) (i:=8) (by decide)
  | 4 => exact WithdrawalAppend.pad_last (k:=.address) (a:=d) (m:=m)
  | _+5 => exact WithdrawalAppend.u64exact m _

theorem wordLt (w : EthLib.Consensus.Withdrawal) (j : Nat) : word w j < 2^64 := by
  match j with
  | 0 => exact w.index.toNat_lt
  | 1 => exact w.validatorIndex.toNat_lt
  | 2 => exact u64At_lt _ _
  | 3 => exact u64At_lt _ _
  | 4 => exact u64At_lt _ _
  | _+5 => exact w.amount.toNat_lt

theorem headerLt (ok : good a) (j : Nat) : header a j < 2^64 := by
  have := params a
  have := bounds a
  have := ok.2
  match j with
  | 0 | 1 | 2 | 3 | _+4 => simp only [header];omega

def cell (m : Memory) (a : Args) (k : Nat) :=
  if k < 5 then header a k else value m a ((k-5)/6) ((k-5)%6)

def total (a : Args) := 5+count a*6

structure Bank (m : Memory) (a : Args) (k : Nat) (b : Memory) : Prop where
  ok : good a
  same : ∀ q, ¬Within a.out (40+count a*48) q → b q = m q
  words : ∀ j, j < k → u64At b (a.out+j*8) = cell m a j

theorem initial (ok : good a) (m : Memory) : Bank m a 0 m :=
  ⟨ok,fun _ _ => rfl,fun _ h => by omega⟩

theorem Bank.frame (h : Bank m a k b) (q : Address) (nw : ¬Writable a q) : b q = m q := by
  apply h.same
  have := inside a
  unfold Writable Within at *
  omega

theorem Bank.read (h : Bank m a k b) (he : Entry m a) (f : Input a p n) :
    readLE b p n = readLE m p n := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  exact h.frame _ (he.separate _ (f.rd _ (AddBuilderToRegistry.atByte f.fit hl)))

theorem Bank.step (h : Bank m a k b) (he : Entry m a) (hk : k < total a)
    (wr : Wrote b c (a.out+k*8) 8 (cell m a k)) : Bank m a (k+1) c := by
  have := inside a
  have := he.outFit
  unfold total at hk
  refine ⟨h.ok,?_,?_⟩
  · intro q nq
    refine (wr.frame q ?_).trans (h.same q nq)
    unfold Within at *
    omega
  · intro j hj
    by_cases eq : j = k
    · subst j;exact wr.value
    refine Eq.trans (GetMaxPayloadGasLimit.readLE_congr ?_) (h.words j (by omega))
    intro l hl
    apply wr.frame
    unfold Within
    unfold Fits at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem Bank.head (h : Bank m a k b) (he : Entry m a) (hk : k < 5)
    (wr : Wrote b c (a.out+k*8) 8 (header a k)) : Bank m a (k+1) c := by
  apply h.step he (by unfold total;omega)
  rw [cell,ite_eq_left hk]
  exact wr

theorem cellEq (m : Memory) (a : Args) (i j : Nat) (hj : j < 6) :
    cell m a (5+i*6+j) = value m a i j := by
  rw [cell,ite_eq_right (by omega),show (5+i*6+j-5)/6 = i by omega,
    show (5+i*6+j-5)%6 = j by omega]

theorem Bank.item (h : Bank m a (5+i*6+j) b) (he : Entry m a)
    (hi : i < count a) (hj : j < 6)
    (wr : Wrote b c (dest a i+40+j*8) 8 (value m a i j)) :
    Bank m a (5+i*6+(j+1)) c := by
  rw [← Nat.add_assoc]
  apply h.step he (by unfold total;omega)
  rw [cellEq _ _ _ _ hj,show a.out+(5+i*6+j)*8 = dest a i+40+j*8 by unfold dest;omega]
  exact wr

theorem Bank.finish (h : Bank m a (total a) b) (he : Entry m a) : Result m a 0 b := by
  refine ⟨by rw [mark,ite_eq_left h.ok.1,ite_eq_left h.ok.2];rfl,?_,agreement he⟩
  rw [ite_eq_left h.ok]
  refine ⟨?_,?_,h.same⟩
  · intro j hj
    exact ⟨headerLt h.ok _,(h.words j (by unfold total;omega)).trans (ite_eq_left hj)⟩
  · intro i hi j hj
    refine ⟨wordLt _ _,?_⟩
    have w := h.words (5+i*6+j) (by unfold total;omega)
    rw [cellEq _ _ _ _ hj,show a.out+(5+i*6+j)*8 = dest a i+40+j*8 by unfold dest;omega] at w
    rw [valEq h.ok hi];exact w


def space (a : Args) := limit a - a.used
def room (a : Args) := 2^64-1-a.first

theorem limitLt (a : Args) : limit a < 2^64 := by have := params a;omega
theorem spaceLt (a : Args) : space a < 2^64 := by have := params a;unfold space;omega
theorem countLt (a : Args) : count a < 2^64 := by have := bounds a;omega
theorem roomLt (a : Args) : room a < 2^64 := by unfold room;omega
theorem spaceEq (h : ¬limit a < a.used) : addr (limit a) - addr a.used = addr (space a) :=
  AddBuilderToRegistry.addrDiff (by omega)
theorem roomEq (he : Entry m a) : addr (2^64-1) - addr a.first = addr (room a) :=
  AddBuilderToRegistry.addrDiff (by have := he.firstLt;omega)

theorem nextSource (a : Args) (i : Nat) : addr (source a i) + addr 40 = addr (source a (i+1)) := by
  rw [← BitVec.ofNat_add];unfold source;rw [Nat.succ_mul,Nat.add_assoc]

theorem nextDest (a : Args) (i : Nat) : addr (dest a i) + addr 48 = addr (dest a (i+1)) := by
  rw [← BitVec.ofNat_add];unfold dest;rw [Nat.succ_mul,Nat.add_assoc]

theorem nextNumber (a : Args) (i : Nat) : addr (a.first+i) + addr 1 = addr (a.first+(i+1)) := by
  rw [← BitVec.ofNat_add,Nat.add_assoc]

theorem valueLt (ok : good a) (hi : i < count a) (m : Memory) (j : Nat) :
    value m a i j < 2^64 := (valEq ok hi m j) ▸ wordLt (row m a i) j

end Lantern.Proofs.GetBuilderWithdrawals
