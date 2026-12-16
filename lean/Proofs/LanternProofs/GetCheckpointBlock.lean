import LanternReference.GetCheckpointBlock

namespace Lantern.Reference.GetCheckpointBlock
open Lantern.Models Lantern.Contract
export Ancestor (Shape shapeBytes Write aligned)

theorem bounds {m : Memory} {a : Args} (he : Entry m a) {i : Nat} (hi : i < a.size) :
    offset a i + 264 ≤ a.extent := by
  have h := Nat.mul_le_mul_right (stride a.preset) hi
  rw [Nat.succ_mul] at h
  have lo : 264 ≤ stride a.preset := by cases a.preset <;> decide
  have cap := he.room
  unfold offset start at cap ⊢
  omega

theorem sizeBound {m : Memory} {a : Args} (he : Entry m a) : a.size < 2^64 := by
  have lo : 1 ≤ stride a.preset := by cases a.preset <;> decide
  have h := Nat.mul_le_mul_left a.size lo
  have cap := he.room
  have fit := he.storeFit
  unfold Fits at fit
  unfold offset start at cap
  omega

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q


def walk (m : Memory) (a : Args) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, i =>
    if height m a i ≤ scaled m a then some i
    else if parent m a i = missing then none
    else walk m a n (parent m a i)


def answer (m : Memory) (a : Args) :=
  (lookup m a a.size).bind (walk m a a.size)

theorem success {m : Memory} {a : Args} (ok : high m a = 0) :
    ref m a = match answer m a with
      | none => (33, none)
      | some i => (0, some i) := by
  obtain ⟨slot,hs,eq⟩ := CheckpointBlock.under ok
  have same (n i p : Nat) :
      (CheckpointBlock.visit m a slot n i p).map Prod.fst = walk m a n i := by
    induction n generalizing i p with
    | zero => rfl
    | succ n ih =>
      rw [CheckpointBlock.visit,walk,eq]
      split
      · rfl
      split
      · rfl
      exact ih _ _

  unfold ref answer
  rw [hs]
  cases lookup m a a.size with
  | none => rfl
  | some i =>
    simp only [Option.bind, ← same _ _ 2]
    cases CheckpointBlock.visit m a slot a.size i 2 with
    | none => rfl
    | some x => cases x; rfl

theorem overflow {m : Memory} {a : Args} (bad : high m a ≠ 0) : ref m a = (4, none) := by
  have eq := CheckpointBlock.checked m a
  rw [ite_eq_right bad] at eq
  unfold ref
  cases raw : CheckpointBlock.raw m a with
  | error => rfl
  | ok => simp [raw] at eq

theorem postError {m : Memory} {a : Args} {s : Nat} (he : Entry m a)
    (h : ref m a = (s,none)) : Post m a s m := by
  exact ⟨⟨by rw [h],by simp [h],fun _ => rfl,agrees he⟩,fun _ _ => rfl⟩


private theorem sameBytes {f m : Memory} {n p q : Nat} (eq : readLE f p n = readLE m q n) :
    ∀ j < n, byteAt f (p+j) = byteAt m (q+j) := by
  induction n generalizing p q with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [readLE,readLE] at eq
    have hl : (byteAt f p).toNat < 256 := (byteAt f p).toBitVec.isLt
    have hr : (byteAt m q).toNat < 256 := (byteAt m q).toBitVec.isLt
    intro j hj
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      exact UInt8.toNat_inj.mp (by omega)
    | succ i =>
      have hit := ih (p := p+1) (q := q+1) (by omega) i (by omega)
      simpa only [Nat.add_assoc,Nat.add_comm 1] using hit

theorem postHit {m g k l f : Memory} {a : Args} {i : Nat} (he : Entry m a)
    (h : ref m a = (0,some i))
    (w0 : Write m a.out (u64At m (row a i)) g)
    (w1 : Write g (a.out+8) (u64At m (row a i+8)) k)
    (w2 : Write k (a.out+16) (u64At m (row a i+16)) l)
    (w3 : Write l (a.out+24) (u64At m (row a i+24)) f) :
    Post m a 0 f := by
  refine ⟨⟨by rw [h],?_,fun bad => (bad rfl).elim,agrees he⟩,?_⟩
  · intro j hj
    rw [h] at hj
    cases Option.some.inj hj
    have fit := he.outFits
    unfold Fits at fit
    have eq0 : u64At f (a.out+0) = u64At m (row a i+0) := by
      refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) w0.holds.2
      intro x hx
      have hq : (addr (a.out+0+x)).toNat = a.out+0+x := Nat.mod_eq_of_lt (by omega)
      exact (w3.frame _ (by unfold Within; omega)).trans ((w2.frame _ (by unfold Within; omega)).trans ((w1.frame _ (by unfold Within; omega))))
    have eq1 : u64At f (a.out+8) = u64At m (row a i+8) := by
      refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) w1.holds.2
      intro x hx
      have hq : (addr (a.out+8+x)).toNat = a.out+8+x := Nat.mod_eq_of_lt (by omega)
      exact (w3.frame _ (by unfold Within; omega)).trans ((w2.frame _ (by unfold Within; omega)))
    have eq2 : u64At f (a.out+16) = u64At m (row a i+16) := by
      refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) w2.holds.2
      intro x hx
      have hq : (addr (a.out+16+x)).toNat = a.out+16+x := Nat.mod_eq_of_lt (by omega)
      exact (w3.frame _ (by unfold Within; omega))

    apply Vector.ext
    intro t ht
    simp only [ConsensusEquality.root,root,Vector.getElem_ofFn]
    have chunk (d : Nat) (lo : d ≤ t) (hi : t < d+8)
        (eq : u64At f (a.out+d) = u64At m (row a i+d)) :
        byteAt f (a.out+t) = byteAt m (row a i+t) := by
      have e := sameBytes eq (t-d) (by omega)
      rwa [Nat.add_assoc,Nat.add_assoc,Nat.add_sub_of_le lo] at e
    by_cases a0 : t < 8
    · exact chunk 0 (by omega) a0 eq0
    by_cases a1 : t < 16
    · exact chunk 8 (by omega) a1 eq1
    by_cases a2 : t < 24
    · exact chunk 16 (by omega) a2 eq2
    exact chunk 24 (by omega) (by omega) w3.holds.2
  · intro q hq
    unfold Writable Within at hq
    exact (w3.frame _ (by unfold Within;omega)).trans ((w2.frame _ (by unfold Within;omega)).trans
      ((w1.frame _ (by unfold Within;omega)).trans (w0.frame _ (by unfold Within;omega))))

def diff (m : Memory) (a : Args) (i off : Nat) :=
  addr (u64At m (row a i + off)) ^^^ addr (u64At m (a.node + off))

def mask (m : Memory) (a : Args) (i : Nat) :=
  diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 ||| diff m a i 24

private theorem orZero (x y : BitVec 64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
private theorem xorZero (x y : BitVec 64) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff

private theorem same (m : Memory) (p q : Nat) :
    addr (u64At m p) = addr (u64At m q) ↔ u64At m p = u64At m q := by
  constructor
  · intro h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)] using congrArg BitVec.toNat h
  · exact congrArg addr

theorem maskEq (m : Memory) (a : Args) (i : Nat) :
    mask m a i = 0 ↔ root m a i = query m a := by
  change _ ↔ ConsensusEquality.root m (row a i) = ConsensusEquality.root m a.node
  rw [ConsensusEquality.root_eq]
  simp only [mask,diff,orZero,xorZero,same,ConsensusEquality.words,Nat.add_assoc,Nat.add_zero,
    Bool.and_eq_true,decide_eq_true_eq,and_true,and_assoc]


theorem maskSame {m₁ m₂ : Memory} {a : Args} (he : Entry m₁ a)
    (st : ∀ d, d+8 ≤ a.extent → u64At m₁ (a.store+d) = u64At m₂ (a.store+d))
    (nd : ∀ d, d+8 ≤ 32 → u64At m₁ (a.node+d) = u64At m₂ (a.node+d))
    (i : Nat) (live : i < a.size) : mask m₁ a i = mask m₂ a i := by
  have fit := bounds he live
  have same (d : Nat) (hd : d+8 ≤ 32) : diff m₁ a i d = diff m₂ a i d := by
    unfold diff row
    rw [Nat.add_assoc,st _ (by omega),nd d hd]
  rw [mask,mask,same 0 (by decide),same 8 (by decide),same 16 (by decide),same 24 (by decide)]

end Lantern.Reference.GetCheckpointBlock
