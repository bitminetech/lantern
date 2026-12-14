import LanternReference.NodeOutCount

namespace Lantern.Reference.NodeP2pLeft

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  table : Nat
  query : Nat
  accepted : Nat
  out : Nat
  bytes : Nat
  taken : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.accepted,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table a.bytes p ∨ Within a.query 8 p ∨ Within a.accepted 8 p

def Args.view (a : Args) : NodeOutCount.Args := ⟨a.preset,a.table,a.query,a.out,a.bytes⟩
abbrev count (m : Memory) (a : Args) := NodeOutCount.ref m a.view
abbrev position (m : Memory) (a : Args) := NodeOutCount.position m a.view
abbrev atIndex (m : Memory) (a : Args) := NodeOutCount.atIndex m a.view
abbrev lengthAt (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex m a i)
abbrev kind (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex m a i+8)
abbrev inside (m : Memory) (a : Args) (i : Nat) := u64At m (atIndex m a i+16)

structure Entry (m : Memory) (a : Args) : Prop where
  tableFit : Fits a.table a.bytes
  tableAligned : a.table % 8 = 0
  queryFit : Fits a.query 8
  queryAligned : a.query % 8 = 0
  acceptedFit : Fits a.accepted 8
  acceptedAligned : a.accepted % 8 = 0
  outFits : Fits a.out 16
  outAligned : a.out % 8 = 0
  apartTable : Apart a.out 16 a.table a.bytes
  apartQuery : Apart a.out 16 a.query 8
  apartAccepted : Apart a.out 16 a.accepted 8
  bytesEq : u64At m a.query = a.bytes
  takenEq : u64At m a.accepted = a.taken
  complete : ∃ n, NodeOutCount.Prefix m a.view n ∧ ∀ i, i < n →
    16 ≤ lengthAt m a i ∧ lengthAt m a i % 8 = 0 ∧
    (kind m a i = 8 → 16 ≤ inside m a i ∧ inside m a i % 8 = 0 ∧ inside m a i+16 ≤ lengthAt m a i)

structure Progress where
  skip : Nat
  first : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- Process the prefix in wire order using ETHLIB's little-endian size and kind
decoders. Only P2P records consume the accepted-event budget. -/
def progress (m : Memory) (a : Args) : Nat → Progress
  | 0 => ⟨SeenSize.ethRead m a.accepted 8,a.bytes,0⟩
  | i+1 =>
    let p := progress m a i
    if SeenSize.ethRead m (atIndex m a i+8) 8 = 8 then
      if p.skip = 0 then
        ⟨0,if p.first = a.bytes then position m a i else p.first,
          p.total + SeenSize.ethRead m (atIndex m a i+16) 8⟩
      else ⟨p.skip-1,p.first,p.total⟩
    else p

def ref (m : Memory) (a : Args) := progress m a (count m a)
def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).first ∧ HoldsU64 m' (a.out+8) (ref m a).total

def spec : Spec Args where
  name := "lantern_node_p2p_left"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 16 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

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
  refine ⟨h.tableAligned,h.tableFit,h.queryAligned,h.queryFit,h.outAligned,?_,?_,?_,h.bytesEq,⟨n,p⟩⟩
  · have := h.outFits;change Fits a.out 8;unfold Fits at *;omega
  · have := h.apartTable;change Apart a.out 8 a.table a.bytes;unfold Apart at *;omega
  · have := h.apartQuery;change Apart a.out 8 a.query 8;unfold Apart at *;omega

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

theorem start (h : Entry m a) : progress m a 0 = ⟨a.taken,a.bytes,0⟩ := by
  rw [progress,SeenSize.ethRead_eq];exact congrArg (fun n => Progress.mk n a.bytes 0) h.takenEq

theorem advance (m : Memory) (a : Args) (i : Nat) :
    progress m a (i+1) =
      let p := progress m a i
      if kind m a i = 8 then
        if p.skip = 0 then
          ⟨0,if p.first = a.bytes then position m a i else p.first,p.total+inside m a i⟩
        else ⟨p.skip-1,p.first,p.total⟩
      else p := by
  simp only [progress,SeenSize.ethRead_eq,kind,inside,u64At]
  rfl

theorem Entry.bounds (h : Entry m a) (hi : i ≤ count m a) :
    (progress m a i).skip ≤ a.taken ∧ (progress m a i).first ≤ a.bytes ∧
    (progress m a i).total ≤ position m a i := by
  induction i with
  | zero => rw [start h];exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨skip,first,total⟩ := ih (by omega)
    have := h.limit (i := i) (by omega)
    rw [advance,next]
    by_cases k : kind m a i = 8
    · have := ((h.valid hi).2.2 k).2.2
      simp only [k,ite_true]
      split
      · simp only;split <;> omega
      · simp only;omega
    · simp only [ite_eq_right k];omega

theorem eqAddr {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) : addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem Entry.firstLt (h : Entry m a) (hi : i ≤ count m a) : (progress m a i).first < 2^64 :=
  Nat.lt_of_le_of_lt (h.bounds hi).2.1 h.bytesBound

theorem Entry.totalLt (h : Entry m a) (hi : i ≤ count m a) : (progress m a i).total < 2^64 :=
  Nat.lt_of_le_of_lt (h.bounds hi).2.2 (Nat.lt_of_le_of_lt (h.limit hi) h.bytesBound)

theorem Entry.skipZero (h : Entry m a) (hi : i ≤ count m a) :
    addr (progress m a i).skip = 0 ↔ (progress m a i).skip = 0 :=
  eqAddr (Nat.lt_of_le_of_lt (h.bounds hi).1 (h.takenEq ▸ SeenSize.u64At_lt m _)) (by decide : 0 < 2^64)

theorem kindEq (m : Memory) (a : Args) (i : Nat) : addr (kind m a i) = 8 ↔ kind m a i = 8 :=
  eqAddr (SeenSize.u64At_lt m (atIndex m a i+8)) (by decide : 8 < 2^64)

theorem Entry.firstEq (h : Entry m a) (hi : i ≤ count m a) :
    addr (progress m a i).first = addr a.bytes ↔ (progress m a i).first = a.bytes :=
  eqAddr (h.firstLt hi) h.bytesBound

theorem positionsAgree (h : Entry m a) (h' : Entry m' a)
    (same : ∀ p, Readable a p → m p = m' p) :
    count m a = count m' a ∧
    (∀ i, i ≤ count m a → atIndex m a i = atIndex m' a i ∧ progress m a i = progress m' a i) ∧
    (∀ i, i < count m a → kind m a i = kind m' a i) := by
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
  refine ⟨size,?_,kinds⟩
  intro i hi
  refine ⟨eq i hi,?_⟩
  induction i with
  | zero => rw [start h,start h']
  | succ i ih =>
    have pos : position m a i = position m' a i := Nat.add_left_cancel (eq i (Nat.le_of_lt hi))
    rw [advance,advance,ih (by omega),pos,← kinds i hi]
    by_cases k : kind m a i = 8
    · have := (h.valid hi).2.2 k
      have ins : inside m a i = inside m' a i := agree i hi 16 (by omega)
      rw [ins]
    · simp only [ite_eq_right k]

variable {m'' : Memory}

structure Store (before after : Memory) (p v : Nat) : Prop where
  value : HoldsU64 after p v
  outside : ∀ q, ¬Within p 8 q → after q = before q

theorem Store.keeps {p v q w : Nat} (h : Store m' m'' p v) (fit : Fits q 8)
    (apart : Apart p 8 q 8) (old : HoldsU64 m' q w) : HoldsU64 m'' q w := by
  refine ⟨old.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) old.2⟩
  intro i hi
  apply h.outside
  unfold Within Fits Apart at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem Entry.outFit (h : Entry m a) : Fits a.out 8 := by
  have := h.outFits;unfold Fits at *;omega

theorem Entry.outFit8 (h : Entry m a) : Fits (a.out+8) 8 := by
  have := h.outFits;unfold Fits at *;omega

theorem publishBoth (h : Entry m a) (u : Store m m' a.out (ref m a).first)
    (v : Store m' m'' (a.out+8) (ref m a).total) : result m a Status.OK m'' :=
  ⟨rfl,v.keeps h.outFit (Or.inr (Nat.le_refl _)) u.value,v.value⟩

end Lantern.Reference.NodeP2pLeft
