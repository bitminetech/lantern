import LanternReference.NodeServing

namespace Lantern.Reference.NodeEntryServing

open Lantern.Models Lantern.Contract

structure Args where
  preset : Preset
  table : Nat
  layout : Nat
  block : Nat
  out : Nat
  count : Nat
  stride : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.layout,a.block,a.out]

def query (a : Args) (off : Nat) : NodeServing.Args :=
  ⟨a.preset,a.table,a.layout,a.block+off,a.out,a.count,a.stride⟩

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.layout 32 p ∨ Within a.block 248 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  layoutAligned : a.layout % 8 = 0
  layoutFit : Fits a.layout 32
  blockAligned : a.block % 8 = 0
  blockFit : Fits a.block 248
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartLayout : Apart a.out 8 a.layout 32
  apartBlock : Apart a.out 8 a.block 248
  countEq : u64At m a.layout = a.count
  strideEq : u64At m (a.layout+24) = a.stride
  strideAligned : a.stride % 8 = 0
  room : 0 < a.count → 88 ≤ a.stride
  listFit : ∀ i, i < a.count → NodeServing.active m (query a 72) i →
    NodeServing.bytes m (query a 72) i + 88 ≤ a.stride

/-- The two BufferId fields are independent ETHLIB little-endian words.
A zero ID never refers to a pending buffer. -/
def ref (m : Memory) (a : Args) : Nat :=
  if NodeServing.ref m (query a 72) = 0 then NodeServing.ref m (query a 216) else 1

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 f a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_entry_serving"
  entry := Entry
  readable := fun _ a p => Readable a p
  writable := fun _ a p => Within a.out 8 p
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := ["lantern_node_serving"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 56
    | _, _, _ => 48

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ _ h
  exact h.1 ▸ (by decide : Status.OK ≠ Status.BUFFER_TOO_SMALL)

variable {a : Args} {m n : Memory} {off : Nat} {p : Address}

theorem childFit (h : Entry m a) (key : off = 72 ∨ off = 216)
    (fit : ∀ p ∈ argsList a, p < 2^64) :
    ∀ p ∈ NodeServing.argsList (query a off), p < 2^64 := by
  intro p hp
  simp only [NodeServing.argsList,query,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact fit _ (by simp [argsList])
  · exact fit _ (by simp [argsList])
  · have := h.blockFit
    unfold Fits at this;omega
  · exact fit _ (by simp [argsList])

theorem Entry.callee (h : Entry m a) (key : off = 72 ∨ off = 216) :
    NodeServing.Entry m (query a off) := by
  refine ⟨h.tableAligned,h.tableFit,h.layoutAligned,h.layoutFit,?_,?_,h.outAligned,h.outFits,
    h.apartTable,h.apartLayout,?_,h.countEq,h.strideEq,h.strideAligned,h.room,h.listFit⟩
  · change (a.block+off)%8 = 0
    have := h.blockAligned
    omega
  · change Fits (a.block+off) 8
    have := h.blockFit
    unfold Fits at *;omega
  · change Apart a.out 8 (a.block+off) 8
    have := h.apartBlock
    unfold Apart at *;omega

theorem readable (key : off = 72 ∨ off = 216)
    (r : NodeServing.Readable (query a off) p) : Readable a p := by
  rcases r with r|r|r
  · exact .inl r
  · exact .inr (.inl r)
  · change Within (a.block+off) 8 p at r
    exact .inr (.inr (by unfold Within at *;omega))

theorem Entry.apart (h : Entry m a) (r : Readable a p) : ¬Within a.out 8 p := by
  have := h.apartTable
  have := h.apartLayout
  have := h.apartBlock
  unfold Readable at r
  unfold Apart Within at *;omega

theorem flag (m : Memory) (q : NodeServing.Args) :
    NodeServing.ref m q = 0 ∨ NodeServing.ref m q = 1 := by
  rw [NodeServing.ref_eq]
  unfold NodeServing.search
  split
  · exact .inl rfl
  · split <;> simp


theorem Entry.transport (h : Entry m a) (eq : ∀ p, Readable a p → m p = n p) :
    Entry n a := by
  have lay (i : Nat) (hi : i+8 ≤ 32) : u64At m (a.layout+i) = u64At n (a.layout+i) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply eq _ (.inr (.inl ?_))
    have := h.layoutFit
    unfold Fits at this
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.layout+i+j < 2^64)]
    omega
  refine { h with
    countEq := (lay 0 (by decide)).symm.trans h.countEq
    strideEq := (lay 24 (by decide)).symm.trans h.strideEq
    listFit := ?_ }
  intro i hi act
  let q := query a 72
  have hx : NodeServing.Entry m q := h.callee (.inl rfl)
  have ha := NodeServing.agree (r := n) hx (fun p r _ => eq p (readable (.inl rfl) r))
  have sa := h.listFit i hi ((ha.serving i hi).mpr act)
  have bytes : NodeServing.bytes m q i = NodeServing.bytes n q i := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply eq _ (.inl ?_)
    have bound : i*a.stride+88 ≤ a.count*a.stride := NodeServing.fitAt hx hi
    have := h.tableFit
    unfold Fits at this
    change Within a.table (a.count*a.stride) (addr (a.table+i*a.stride+80+j))
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.table+i*a.stride+80+j < 2^64)]
    omega
  rw [← bytes]
  exact sa

open NodeServing (inner innerMore innerEmpty search more empty limit first active item)

set_option maxHeartbeats 800000 in
theorem queryAgree (h : Entry m a) (key : off = 72 ∨ off = 216)
    (eq : ∀ p, Readable a p → m p = n p) :
    NodeServing.ref m (query a off) = NodeServing.ref n (query a off) := by
  let q := query a off
  have ag : NodeServing.Agreement m n q := NodeServing.agree (r := n) (h.callee key) (fun p r _ => eq p (readable key r))
  have loop (i : Nat) (hi : i < q.count) (act : active m q i) (f k j : Nat)
      (len : k = limit m q i - j) :
      inner m q i j k f = inner n q i j k f := by
    induction k generalizing j with
    | zero => rw [innerEmpty,innerEmpty]
    | succ k ih =>
      rw [innerMore,innerMore,ag.same i hi act j (by omega),ag.id,ih (j+1) (by omega)]
  have walk (k i : Nat) (len : i+k = q.count) : search m q i k = search n q i k := by
    induction k generalizing i with
    | zero => rw [empty,empty]
    | succ k ih =>
      have hi : i < q.count := by omega
      rw [more,more,ih (i+1) (by omega)]
      by_cases act : active m q i
      · rw [ite_eq_left act,ite_eq_left ((ag.serving i hi).mp act),
          ← ag.start i hi,← ag.stop i hi]
        exact loop i hi act _ _ _ rfl
      · rw [ite_eq_right act,ite_eq_right (mt (ag.serving i hi).mpr act)]
  rw [NodeServing.ref_eq, NodeServing.ref_eq,ag.id,walk q.count 0 (Nat.zero_add _)]

end Lantern.Reference.NodeEntryServing
