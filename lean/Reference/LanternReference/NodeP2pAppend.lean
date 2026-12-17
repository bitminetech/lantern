import LanternReference.NodeOutCount
import LanternReference.EpochReset

namespace Lantern.Reference.NodeP2pAppend

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  bytes : Nat
  added : Nat
  used : Nat
  capacity : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table a.bytes p ∨ Within a.query 16 p ∨ Within a.out a.capacity p
def dst (a : Args) := a.out+24+a.used
def Writable (a : Args) (p : Address) :=
  Within (a.out+16) 8 p ∨ Within (dst a) (min a.added (a.capacity-24-a.used)) p
def Enough (a : Args) := a.added ≤ a.capacity-24-a.used
instance (a : Args) : Decidable (Enough a) := by unfold Enough;infer_instance

def Args.view (a : Args) : NodeOutCount.Args := ⟨a.preset,a.table,a.query,a.out,a.bytes⟩
abbrev count (m : Memory) (a : Args) := NodeOutCount.ref m a.view
abbrev position (m : Memory) (a : Args) := NodeOutCount.position m a.view
abbrev atIndex (m : Memory) (a : Args) := NodeOutCount.atIndex m a.view
abbrev lengthAt (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex m a i)
abbrev kind (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex m a i+8)
abbrev inside (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex m a i+16)

/-- Source addresses of the words in an inner libp2p event. The header
itself is included, while the surrounding node envelope and padding are skipped. -/
def src (m : Memory) (a : Args) (i j : Nat) := atIndex m a i + 16 + j*8

def pieces (m : Memory) (a : Args) (i : Nat) :=
  SeenSize.ethRead m (atIndex m a i+16) 8 / 8

def chunk (m : Memory) (a : Args) (i j : Nat) := (List.range j).map (src m a i)
def collect (m : Memory) (a : Args) : Nat → List Nat
  | 0 => []
  | i+1 =>
    let xs := collect m a i
    if SeenSize.ethRead m (atIndex m a i+8) 8 = 8 then xs ++ chunk m a i (pieces m a i)
    else xs

def ref (m : Memory) (a : Args) := collect m a (count m a)
def partialWords (m : Memory) (a : Args) (i j : Nat) := collect m a i ++ chunk m a i j
def usedAt (m : Memory) (a : Args) (i j : Nat) := a.used + (collect m a i).length*8 + j*8
def dest (m : Memory) (a : Args) (i j : Nat) := a.out + 24 + usedAt m a i j

structure Entry (m : Memory) (a : Args) : Prop where
  tableFit : Fits a.table a.bytes
  tableAligned : a.table % 8 = 0
  tablePtr : a.table < 2^64
  queryFit : Fits a.query 16
  queryAligned : a.query % 8 = 0
  outFits : Fits a.out a.capacity
  outAligned : a.out % 8 = 0
  apartTable : Apart a.out a.capacity a.table a.bytes
  apartQuery : Apart a.out a.capacity a.query 16
  bytesEq : u64At m a.query = a.bytes
  addedEq : u64At m (a.query+8) = a.added
  capacityEq : u64At m a.out = a.capacity
  usedEq : u64At m (a.out+16) = a.used
  occupied : 24+a.used ≤ a.capacity
  alignedUsed : a.used % 8 = 0
  accurate : (ref m a).length * 8 = a.added
  complete : ∃ n, NodeOutCount.Prefix m a.view n ∧ ∀ i, i < n →
    16 ≤ lengthAt m a i ∧ lengthAt m a i % 8 = 0 ∧
    (kind m a i = 8 → 16 ≤ inside m a i ∧ inside m a i % 8 = 0 ∧ inside m a i+16 ≤ lengthAt m a i)

/-- The suffix is the ordered concatenation of all selected words. -/
def Suffix (m f : Memory) (a : Args) (xs : List Nat) :=
  ∀ j (hj : j < xs.length), HoldsU64 f (dst a + j*8) (SeenSize.ethRead m xs[j] 8)

structure Copied (m f : Memory) (a : Args) (xs : List Nat) : Prop where
  values : Suffix m f a xs
  frame : ∀ p, ¬Within (dst a) (xs.length*8) p → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  if Enough a then status = Status.OK ∧ HoldsU64 f (a.out+16) (a.used+a.added) ∧
    Suffix m f a (ref m a)
  else status = Status.BUFFER_TOO_SMALL ∧ f = m

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

theorem rollback {m f : Memory} {a : Args} {status : Nat}
    (h : result m a status f) (bad : status ≠ 0) (p : Address) : f p = m p := by
  unfold result at h
  split at h
  · exact (bad h.1).elim
  · exact congrFun h.2 p

def spec : Spec Args where
  name := "lantern_node_p2p_append"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Writable a x
  state := fun _ a => Within a.out a.capacity
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ a => Enough a
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ hs h
  change result m a status f at h
  unfold result at h
  rw [ite_eq_left (show Enough a from hs)] at h
  rw [h.1];decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂


variable {m m' : Memory} {a : Args} {i : Nat}

theorem Entry.base (h : Entry m a) : NodeOutCount.Entry m a.view := by
  obtain ⟨n,p,_⟩ := h.complete
  refine ⟨h.tableAligned,h.tableFit,h.queryAligned,?_,h.outAligned,?_,?_,?_,h.bytesEq,⟨n,p⟩⟩
  · have := h.queryFit;change Fits a.query 8;unfold Fits at *;omega
  · have := h.occupied;have := h.outFits;change Fits a.out 8;unfold Fits at *;omega
  · have := h.occupied;have := h.apartTable;change Apart a.out 8 a.table a.bytes;unfold Apart at *;omega
  · have := h.occupied;have := h.apartQuery;change Apart a.out 8 a.query 8;unfold Apart at *;omega

theorem Entry.valid (h : Entry m a) (lt : i < count m a) :
    16 ≤ lengthAt m a i ∧ lengthAt m a i % 8 = 0 ∧
    (kind m a i = 8 → 16 ≤ inside m a i ∧ inside m a i % 8 = 0 ∧ inside m a i+16 ≤ lengthAt m a i) := by
  obtain ⟨n,p,v⟩ := h.complete
  exact v i (p.ref_eq ▸ lt)

theorem Entry.bytesBound (h : Entry m a) : a.bytes < 2^64 :=
  h.bytesEq ▸ SeenSize.u64At_lt m _

theorem Entry.limit (h : Entry m a) (hi : i ≤ count m a) : position m a i ≤ a.bytes :=
  h.base.prefix.bound hi

theorem Entry.last (h : Entry m a) : position m a (count m a) = a.bytes := h.base.prefix.last

theorem next (m : Memory) (a : Args) (i : Nat) :
    position m a (i+1) = position m a i + lengthAt m a i := NodeOutCount.next m a.view i

theorem Entry.room (h : Entry m a) (lt : i < count m a) :
    position m a i + lengthAt m a i ≤ a.bytes := by rw [← next];exact h.limit lt

theorem Entry.fit (h : Entry m a) (lt : i < count m a) {d : Nat} (hd : d+8 ≤ lengthAt m a i) :
    Fits (atIndex m a i+d) 8 := by
  have := h.room lt
  have := h.tableFit
  change Fits (a.table + position m a i + d) 8
  unfold Fits at *
  omega

theorem Entry.within (h : Entry m a) (lt : i < count m a) {d : Nat} (hd : d+8 ≤ lengthAt m a i)
    (q : Address) (hq : Within (atIndex m a i+d) 8 q) : Readable a q := by
  left
  have := h.room lt
  change Within (a.table + position m a i + d) 8 q at hq
  unfold Within at *
  omega

theorem Entry.aligned (h : Entry m a) (lt : i < count m a) : atIndex m a i % 8 = 0 := by
  have v : position m a i % 8 = 0 := (h.base.prefix.valid i lt).1
  have := h.tableAligned
  change (a.table + position m a i) % 8 = 0
  omega

theorem Entry.atEnd (h : Entry m a) (hi : i ≤ count m a) :
    addr (position m a i) = addr a.bytes ↔ i = count m a := by
  have := h.limit hi
  have := h.bytesBound
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : position m a i < 2^64),Nat.mod_eq_of_lt h.bytesBound]
  constructor
  · intro eq
    by_cases e : i < count m a
    · have := h.room e;have := (h.valid e).1;omega
    · omega
  · intro eq;rw [eq,h.last]

theorem eqAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem kindEq (m : Memory) (a : Args) (i : Nat) : addr (kind m a i) = 8 ↔ kind m a i = 8 :=
  eqAddr (SeenSize.u64At_lt m (atIndex m a i+8)) (by decide : 8 < 2^64)

theorem more (m : Memory) (a : Args) (i : Nat) :
    collect m a (i+1) = if kind m a i = 8 then partialWords m a i (pieces m a i)
      else collect m a i := by
  simp only [collect,SeenSize.ethRead_eq,partialWords,kind,u64At,pieces]

theorem pieceBytes (h : Entry m a) (hi : i < count m a) (k : kind m a i = 8) :
    2 ≤ pieces m a i ∧ pieces m a i * 8 = inside m a i := by
  have := (h.valid hi).2.2 k
  have eq : pieces m a i = inside m a i / 8 := by rw [pieces,SeenSize.ethRead_eq];rfl
  rw [eq];omega

theorem zero (m : Memory) (a : Args) (i : Nat) : partialWords m a i 0 = collect m a i := by
  simp [partialWords,chunk]

theorem oneMore (m : Memory) (a : Args) (i j : Nat) :
    partialWords m a i (j+1) = partialWords m a i j ++ [src m a i j] := by
  simp [partialWords,chunk,List.range_succ]

theorem lengthPartial (m : Memory) (a : Args) (i j : Nat) :
    (partialWords m a i j).length = (collect m a i).length + j := by simp [partialWords,chunk]

theorem lengthLe (h : Entry m a) (hi : i ≤ count m a) :
    (collect m a i).length * 8 ≤ a.added := by
  have aux (n : Nat) (hi : i ≤ n) : (collect m a i).length ≤ (collect m a n).length := by
    induction n with
    | zero => have : i = 0 := by omega
              rw [this];exact Nat.le_refl _
    | succ n ih =>
      by_cases e : i = n+1
      · rw [e];exact Nat.le_refl _
      have := ih (by omega)
      rw [more];split
      · rw [lengthPartial];omega
      · exact this
  rw [← h.accurate]
  exact Nat.mul_le_mul_right _ (aux _ hi)

theorem roomWord {j : Nat} (h : Entry m a) (hi : i < count m a) (k : kind m a i = 8)
    (hj : j < pieces m a i) : (partialWords m a i j).length*8+8 ≤ a.added := by
  have lim := lengthLe h (show i+1 ≤ count m a from hi)
  rw [more,ite_eq_left k,lengthPartial] at lim
  rw [lengthPartial];omega

theorem skip (m : Memory) (a : Args) (i : Nat) (k : kind m a i ≠ 8) :
    usedAt m a (i+1) 0 = usedAt m a i 0 := by rw [usedAt,more,ite_eq_right k];rfl

theorem taken (m : Memory) (a : Args) (i : Nat) (k : kind m a i = 8) :
    usedAt m a (i+1) 0 = usedAt m a i (pieces m a i) := by
  unfold usedAt
  rw [more,ite_eq_left k,lengthPartial];omega

theorem endUsed (h : Entry m a) : usedAt m a (count m a) 0 = a.used+a.added := by
  unfold usedAt;rw [show (collect m a (count m a)).length*8 = a.added from h.accurate];rfl

theorem positionsAgree (h : Entry m a) (_h' : Entry m' a)
    (same : ∀ p, Readable a p → m p = m' p) :
    count m a = count m' a ∧
    (∀ i, i ≤ count m a → atIndex m a i = atIndex m' a i ∧ collect m a i = collect m' a i) ∧
    (∀ i, i < count m a → kind m a i = kind m' a i ∧ (kind m a i = 8 → pieces m a i = pieces m' a i)) := by
  obtain ⟨size,eq⟩ := NodeOutCount.positionsAgree h.base (m' := m') (fun p hp => same p (.inl hp))
  have agree (i : Nat) (lt : i < count m a) (d : Nat) (hd : d+8 ≤ lengthAt m a i) :
      u64At m (atIndex m a i+d) = u64At m' (atIndex m' a i+d) := by
    have e : atIndex m a i = atIndex m' a i := eq i (Nat.le_of_lt lt)
    rw [← e]
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply same
    apply h.within lt hd
    have := h.fit lt hd
    unfold Within Fits at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have kinds (i : Nat) (lt : i < count m a) : kind m a i = kind m' a i := agree i lt 8 (h.valid lt).1
  have pcs (i : Nat) (lt : i < count m a) (k : kind m a i = 8) :
      pieces m a i = pieces m' a i := by
    have := (h.valid lt).2.2 k
    unfold pieces
    rw [SeenSize.ethRead_eq,SeenSize.ethRead_eq]
    exact congrArg (· / 8) (agree i lt 16 (by omega))
  refine ⟨size,?_,fun i lt => ⟨kinds i lt,pcs i lt⟩⟩
  intro i hi
  refine ⟨eq i hi,?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [more,more,← kinds i hi]
    by_cases k : kind m a i = 8
    · rw [ite_eq_left k,ite_eq_left k,pcs i hi k]
      unfold partialWords chunk src
      rw [ih (by omega),show atIndex m a i = atIndex m' a i from eq i (Nat.le_of_lt hi)]
    · rw [ite_eq_right k,ite_eq_right k,ih (by omega)]

variable {f g : Memory} {xs : List Nat} {j : Nat}

theorem Entry.fitHeader (h : Entry m a) {d : Nat} (hd : d+8 ≤ 24) : Fits (a.out+d) 8 := by
  have := h.occupied;have := h.outFits;unfold Fits at *;omega

theorem Entry.roomDest (h : Entry m a) (ok : Enough a) (hi : i < count m a)
    (k : kind m a i = 8) (hj : j < pieces m a i) :
    a.out+24 ≤ dest m a i j ∧ dest m a i j+8 ≤ a.out+a.capacity ∧
    dst a ≤ dest m a i j ∧ dest m a i j+8 ≤ dst a+a.added := by
  have := roomWord h hi k hj
  rw [lengthPartial] at this
  have := h.occupied
  unfold dest usedAt dst Enough at *
  omega

theorem Entry.destFit (h : Entry m a) (ok : Enough a) (hi : i < count m a)
    (k : kind m a i = 8) (hj : j < pieces m a i) : Fits (dest m a i j) 8 := by
  have := h.roomDest ok hi k hj;have := h.outFits;unfold Fits at *;omega

theorem Entry.allow (h : Entry m a) (ok : Enough a) (hi : i < count m a)
    (k : kind m a i = 8) (hj : j < pieces m a i) :
    ∀ q, Within (dest m a i j) 8 q → Writable a q := by
  have := h.roomDest ok hi k hj
  intro q w;right;rw [Nat.min_eq_left ok];unfold Within at *;omega

theorem Entry.sourceRoom (h : Entry m a) (hi : i < count m a)
    (k : kind m a i = 8) (hj : j < pieces m a i) :
    16+j*8+8 ≤ lengthAt m a i := by
  have := pieceBytes h hi k
  have := (h.valid hi).2.2 k
  omega

theorem Entry.destAligned (h : Entry m a) : dest m a i j % 8 = 0 := by
  have := h.alignedUsed;have := h.outAligned;unfold dest usedAt;omega

theorem Entry.sourceFit (h : Entry m a) (hi : i < count m a)
    (k : kind m a i = 8) (hj : j < pieces m a i) : Fits (src m a i j) 8 := by
  unfold src;rw [Nat.add_assoc];exact h.fit hi (h.sourceRoom hi k hj)

theorem Entry.sourceWithin (h : Entry m a) (hi : i < count m a)
    (k : kind m a i = 8) (hj : j < pieces m a i) :
    ∀ q, Within (src m a i j) 8 q → Readable a q := by
  unfold src;rw [Nat.add_assoc];exact h.within hi (h.sourceRoom hi k hj)

theorem Entry.sourceAligned (h : Entry m a) (hi : i < count m a) :
    src m a i j % 8 = 0 := by have := h.aligned hi;unfold src;omega

theorem Copied.load (c : Copied m f a xs) (h : Entry m a) (ok : Enough a)
    (bound : xs.length*8 ≤ a.added) (hi : i < count m a) {d : Nat} (hd : d+8 ≤ lengthAt m a i) :
    u64At f (atIndex m a i+d) = u64At m (atIndex m a i+d) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply c.frame
  have := h.occupied;have := h.apartTable;have := h.room hi;have := h.tableFit
  unfold Within dst
  change ¬ (a.out+24+a.used ≤ (addr (a.table + position m a i+d+j)).toNat ∧ _)
  unfold Fits Enough Apart at *
  simp only [atIndex,NodeOutCount.atIndex,Args.view,position,BitVec.toNat_ofNat] at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Copied.source (c : Copied m f a (partialWords m a i j)) (h : Entry m a) (ok : Enough a)
    (hi : i < count m a) (k : kind m a i = 8) (hj : j < pieces m a i) :
    u64At f (src m a i j) = u64At m (src m a i j) := by
  have := roomWord h hi k hj
  unfold src;rw [Nat.add_assoc]
  exact c.load h ok (by omega) hi (h.sourceRoom hi k hj)

theorem empty (m : Memory) (a : Args) : Copied m m a [] :=
  ⟨fun _ h => by simp at h,fun _ _ => rfl⟩

theorem keepWord {p v q w : Nat} (y : EpochReset.Write f p v g) (fit : Fits q 8)
    (apart : Apart p 8 q 8) (old : HoldsU64 f q w) : HoldsU64 g q w := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro i hi
  apply y.frame
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Copied.push (c : Copied m f a xs) (p : Nat)
    (fit : Fits (dst a + xs.length*8) 8)
    (w : EpochReset.Write f (dst a + xs.length*8) (u64At m p) g) :
    Copied m g a (xs ++ [p]) := by
  constructor
  · intro j hj
    by_cases lt : j < xs.length
    · rw [List.getElem_append_left lt]
      exact keepWord w (by unfold Fits at *;omega) (Or.inr (by omega)) (c.values j lt)
    · simp only [List.length_append,List.length_singleton] at hj
      have : j = xs.length := by omega
      subst j
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self,List.getElem_cons_zero,SeenSize.ethRead_eq]
      exact w.holds
  · intro q nq
    simp only [List.length_append,List.length_singleton,Within] at nq
    exact (w.frame q (by unfold Within;omega)).trans (c.frame q (by unfold Within;omega))

theorem Copied.advance (c : Copied m f a (partialWords m a i j)) (h : Entry m a)
    (ok : Enough a) (hi : i < count m a) (k : kind m a i = 8) (hj : j < pieces m a i)
    (w : EpochReset.Write f (dest m a i j) (u64At m (src m a i j)) g) :
    Copied m g a (partialWords m a i (j+1)) := by
  rw [oneMore]
  have loc : dst a + (partialWords m a i j).length * 8 = dest m a i j := by
    rw [lengthPartial];unfold dst dest usedAt;omega
  exact c.push _ (loc.symm ▸ h.destFit ok hi k hj) (loc.symm ▸ w)

theorem Copied.finish (c : Copied m f a (ref m a)) (h : Entry m a) (ok : Enough a)
    (w : EpochReset.Write f (a.out+16) (a.used+a.added) g) : Post m a 0 g := by
  have fit := h.outFits; have occ := h.occupied
  have len := h.accurate
  unfold Fits at fit
  change a.added ≤ a.capacity-24-a.used at ok
  refine ⟨?_,?_⟩
  · unfold result
    rw [ite_eq_left (show Enough a from ok)]
    refine ⟨rfl,w.holds,?_⟩
    intro j hj
    exact keepWord w (by unfold Fits dst;omega) (Or.inl (by unfold dst;omega)) (c.values j hj)
  · intro q nq
    unfold Writable at nq
    rw [Nat.min_eq_left ok] at nq
    exact (w.frame q (fun hp => nq (.inl hp))).trans
      (c.frame q (fun hp => nq (.inr (len ▸ hp))))

theorem reject (m : Memory) (a : Args) (bad : ¬Enough a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  unfold result;rw [ite_eq_right bad];exact ⟨rfl,rfl⟩

end Lantern.Reference.NodeP2pAppend
