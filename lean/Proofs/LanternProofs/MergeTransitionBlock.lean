import LanternReference.MergeTransitionBlock
import LanternReference.Ancestor

namespace Lantern.Reference.MergeTransitionBlock
open Lantern.Models Lantern.Contract
export Ancestor (Write)
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

variable {m : Memory} {a : Args}

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem postHit (he : Entry m a) {f : Memory} {v : Nat} (h : ref m a = v)
    (w : Write m a.out v f) : Post m a 0 f := by
  refine ⟨⟨rfl,?_,fun _ _ p => agrees he p⟩,w.frame⟩
  rw [h]
  exact w.holds

def limb (m : Memory) (b off : Nat) : Address := addr (u64At m (b + off))
def seed (m : Memory) (b : Nat) := limb m b 528 ||| limb m b 544 ||| limb m b 552
def suffix (m : Memory) (b : Nat) (v : Address) :=
  v ||| (limb m b 408 <<< 32) |||
    limb m b 416 ||| limb m b 424 ||| limb m b 432 ||| limb m b 440 |||
    limb m b 456 ||| limb m b 464 ||| limb m b 472 ||| limb m b 480 |||
    limb m b 488 ||| limb m b 496 ||| limb m b 504 ||| limb m b 512 |||
    limb m b 520 ||| limb m b 536

def scan (m : Memory) (b : Nat) (v : Address) : Nat → Address
  | 0 => v
  | n+1 => scan m (b+8) (v ||| limb m b 8) n

theorem limbZero (m : Memory) (b k : Nat) :
    limb m b k = 0 ↔ spanZero m (b+k) 8 := by
  rw [← readLE_zero, ← BitVec.toNat_inj]
  unfold limb addr u64At
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show readLE m (b+k) 8 < 2^64 from readLE_bound ..)]
  rfl

theorem lowZero (m : Memory) (b : Nat) :
    limb m b 408 <<< 32 = 0 ↔ spanZero m (b+408) 4 := by
  rw [← readLE_zero, ← BitVec.toNat_inj]
  simp only [limb,addr,u64At,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat,
    BitVec.toNat_zero]
  generalize b+408 = p
  have h := readLE_bound m p 4
  have eq : readLE m p 8 = readLE m p 4 + 2^32 * readLE m (p+4) 4 := by
    simp only [readLE,Nat.add_assoc,Nat.reduceAdd]
    omega
  change (readLE m p 8 % 2^64 * 2^32) % 2^64 = 0 ↔ _
  omega

theorem orZero (x y : Address) : x ||| y = 0 ↔ x = 0 ∧ y = 0 :=
  BitVec.or_eq_zero_iff

theorem scanZero (m : Memory) (b : Nat) (v : Address) (n : Nat) :
    scan m b v n = 0 ↔ v = 0 ∧ spanZero m (b+8) (8*n) := by
  induction n generalizing v b with
  | zero => simp [scan, spanZero]
  | succ n ih =>
    rw [scan, ih, orZero, limbZero,Nat.mul_succ,Nat.add_comm (8*n),spanZero_split,
      and_assoc]

def hbase (m : Memory) (a : Args) := headerBase m a.toArgs
def headerFold (m : Memory) (a : Args) :=
  scan m (hbase m a) (suffix m (hbase m a) (seed m (hbase m a))) 50
def payloadFold (m : Memory) (a : Args) :=
  scan m (payloadBase m a) (suffix m (payloadBase m a) 0) 50

theorem cut32 (m : Memory) (b : Nat) :
    spanZero m b 32 ↔ spanZero m b 8 ∧ spanZero m (b+8) 24 := spanZero_split m b 8 24

theorem cut24 (m : Memory) (b : Nat) :
    spanZero m b 24 ↔ spanZero m b 8 ∧ spanZero m (b+8) 16 := spanZero_split m b 8 16

theorem cut16 (m : Memory) (b : Nat) :
    spanZero m b 16 ↔ spanZero m b 8 ∧ spanZero m (b+8) 8 := spanZero_split m b 8 8

theorem cut64 (m : Memory) (b : Nat) :
    spanZero m b 64 ↔ spanZero m b 8 ∧ spanZero m (b+8) 56 := spanZero_split m b 8 56

theorem cut56 (m : Memory) (b : Nat) :
    spanZero m b 56 ↔ spanZero m b 8 ∧ spanZero m (b+8) 48 := spanZero_split m b 8 48

theorem cut48 (m : Memory) (b : Nat) :
    spanZero m b 48 ↔ spanZero m b 8 ∧ spanZero m (b+8) 40 := spanZero_split m b 8 40

theorem cut40 (m : Memory) (b : Nat) :
    spanZero m b 40 ↔ spanZero m b 8 ∧ spanZero m (b+8) 32 := spanZero_split m b 8 32

theorem cut404 (m : Memory) (b : Nat) :
    spanZero m b 404 ↔ spanZero m b 400 ∧ spanZero m (b+400) 4 := spanZero_split m b 400 4

theorem headerEq (m : Memory) (a : Args) : headerFold m a = 0 ↔ headerZero m a.toArgs := by
  simp only [headerFold, hbase, headerZero, scanZero, suffix, seed, orZero, lowZero,
    limbZero, IsMergeTransitionComplete.extraCount, extraCount, txCount, u64At, readLE_zero,
    cut404, cut64, cut56, cut48, cut40, cut32, cut24, cut16, Nat.add_assoc, Nat.reduceAdd,
    Nat.reduceMul, true_and, and_assoc, and_left_comm, and_comm]

theorem payloadEq (m : Memory) (a : Args) : payloadFold m a = 0 ↔ payloadZero m a := by
  simp only [payloadFold, hbase, payloadZero, scanZero, suffix, seed, orZero, lowZero,
    limbZero, IsMergeTransitionComplete.extraCount, extraCount, txCount, u64At, readLE_zero,
    cut404, cut64, cut56, cut48, cut40, cut32, cut24, cut16, Nat.add_assoc, Nat.reduceAdd,
    Nat.reduceMul, true_and, and_assoc, and_left_comm, and_comm]


theorem equation (he : Entry m a) : ref m a =
    if headerFold m a = 0 then (if payloadFold m a = 0 then 0 else 1) else 0 := by
  classical
  simp only [refEq he, headerEq, payloadEq]


def Inside (a : Args) (p n : Nat) : Prop :=
  (a.state ≤ p ∧ p+n ≤ a.state + a.stateBytes) ∨ (a.body ≤ p ∧ p+n ≤ a.body + a.bodyBytes)

theorem Inside.sub {p n k q : Nat} (h : Inside a p n) (lo : p ≤ q) (hi : q+k ≤ p+n) :
    Inside a q k := by unfold Inside at *;omega

theorem Inside.read {p n : Nat} (h : Inside a p n) (he : Entry m a) {i : Nat} (hi : i < n) :
    Readable a (addr p + addr i) := by
  have hs := he.stateFits
  have hb := he.bodyFits
  rw [show addr p + addr i = addr (p+i) from (BitVec.ofNat_add ..).symm]
  unfold Inside at h
  unfold Fits at hs hb
  unfold Readable Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem hspan (he : Entry m a) : Inside a (hbase m a) 560 := by
  have h := he.toEntry.headerFits
  change headerOffset m a.toArgs + 560 ≤ a.stateBytes at h
  change Inside a (a.state + headerOffset m a.toArgs) 560
  left;omega

theorem pspan (he : Entry m a) : Inside a (payloadBase m a) 544 := by
  have h := he.payloadSize
  have h' := he.bodySize
  have h'' := he.fixed
  unfold payloadBase
  right;omega

theorem hptr (he : Entry m a) : Inside a (a.state + headerPart a.preset) 8 := by
  have h := he.headerStart
  change headerPart a.preset + 16 ≤ headerOffset m a.toArgs at h
  have h' := he.toEntry.headerFits
  change headerOffset m a.toArgs + 560 ≤ a.stateBytes at h'
  left;omega

theorem pptr (he : Entry m a) : Inside a (a.body + payloadPart a.preset) 8 := by
  have h := he.payloadStart
  have h' := he.payloadSize
  have h'' := he.bodySize
  right;omega

theorem predecessor (n : Nat) : addr (n+1) - 1 = addr n := by
  rw [show addr (n+1) = addr n + 1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]

theorem nz {n : Nat} (h : n ≤ 50) : addr n ≠ 0 ↔ n ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj]
  change ¬ n % 2^64 = 0 ↔ _
  rw [Nat.mod_eq_of_lt (by omega)]

theorem same {m' : Memory} (he : Entry m a)
    (h : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p) :
    hbase m a = hbase m' a ∧ payloadBase m a = payloadBase m' a ∧
    (headerFold m a = 0 ↔ headerFold m' a = 0) ∧
    (payloadFold m a = 0 ↔ payloadFold m' a = 0) := by
  have eq {b n : Nat} (hs : Inside a b n) (i) (hi : i < n) :
      m (addr (b+i)) = m' (addr (b+i)) := by
    rw [show addr (b+i) = addr b + addr i from BitVec.ofNat_add ..]
    exact h _ (hs.read he hi) (fun e => e)
  have hx : headerBase m a.toArgs = headerBase m' a.toArgs :=
    congrArg (a.state + ·) (AllZero.readLE_agree _ _ _ _ (eq (hptr he)))
  have px : payloadBase m a = payloadBase m' a :=
    congrArg (a.body + ·) (AllZero.readLE_agree _ _ _ _ (eq (pptr he)))
  have sz {b n : Nat} (hs : Inside a b n) : spanZero m b n ↔ spanZero m' b n :=
    IsMergeTransitionComplete.spanZero_congr (eq hs)
  refine ⟨hx,px,?_,?_⟩
  · have hs := hspan he
    unfold hbase at hs
    simp only [headerEq, headerZero, IsMergeTransitionComplete.extraCount, ← hx, u64At,readLE_zero]
    repeat' first | apply and_congr | exact sz (hs.sub (by omega) (by omega))
  · have hs := pspan he
    simp only [payloadEq, payloadZero, extraCount, txCount, ← px, u64At,readLE_zero]
    repeat' first | apply and_congr | exact sz (hs.sub (by omega) (by omega))

end Lantern.Reference.MergeTransitionBlock
