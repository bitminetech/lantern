import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.AppConnectionSlot

open Lantern.Models Lantern.Contract EthLib.Base

inductive Kind where
  | api
  | met
  deriving DecidableEq

/-- Count and stride describe the independent extent supplied by the owner
of the table. The caller supplies the same extent in the query. -/
structure Args where
  preset : Preset
  table : Nat
  query : Nat
  out : Nat
  count : Nat
  stride : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.table,a.query,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.table (a.count*a.stride) p ∨ Within a.query 24 p

structure Entry (m : Memory) (a : Args) : Prop where
  tableAligned : a.table % 8 = 0
  tableFit : Fits a.table (a.count*a.stride)
  queryAligned : a.query % 8 = 0
  queryFit : Fits a.query 24
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartTable : Apart a.out 8 a.table (a.count*a.stride)
  apartQuery : Apart a.out 8 a.query 24
  countEq : u64At m (a.query+8) = a.count
  strideEq : u64At m (a.query+16) = a.stride
  strideAligned : a.stride % 8 = 0
  room : 0 < a.count → 16 ≤ a.stride

def missing : Nat := 2^64 - 1


/-- A connection names a slot by its low 32 bits. The high half is the
generation that was current when the connection was opened. -/
def ref (m : Memory) (a : Args) : Nat :=
  let conn := SeenSize.ethRead m a.query 8
  let index := conn % 2^32
  let offset := index * a.stride
  let slot := a.table + offset
  if index < a.count then
    if SeenSize.ethRead m slot 8 = conn / 2^32 then
      if SeenSize.ethRead m (slot+8) 8 = 0 then missing else offset
    else missing
  else missing

def index (m : Memory) (a : Args) := u64At m a.query % 2^32
def generation (m : Memory) (a : Args) := u64At m a.query / 2^32
def offset (m : Memory) (a : Args) := index m a * a.stride
def slot (m : Memory) (a : Args) := a.table + offset m a
def choose (m : Memory) (a : Args) :=
  if index m a < a.count then
    if u64At m (slot m a) = generation m a then
      if u64At m (slot m a+8) = 0 then missing else offset m a
    else missing
  else missing

theorem ref_eq (m : Memory) (a : Args) : ref m a = choose m a := by
  simp only [ref,choose,index,generation,slot,offset,SeenSize.ethRead_eq,u64At]
  rfl

theorem indexBound (m : Memory) (a : Args) : index m a < 2^64 := by
  have := Nat.mod_lt (u64At m a.query) (by decide : 0 < 2^32)
  unfold index
  omega

theorem countBound {m : Memory} {a : Args} (h : Entry m a) : a.count < 2^64 :=
  h.countEq ▸ SeenSize.u64At_lt m (a.query+8)

theorem fitAt {m : Memory} {a : Args} (h : Entry m a) (lt : index m a < a.count) :
    offset m a + 16 ≤ a.count * a.stride := by
  have le := Nat.mul_le_mul_right a.stride (show index m a+1 ≤ a.count from lt)
  rw [Nat.succ_mul] at le
  have := h.room (by omega)
  unfold offset
  omega

theorem offsetBound {m : Memory} {a : Args} (h : Entry m a) (lt : index m a < a.count) :
    offset m a < missing := by
  have := fitAt h lt
  have fit := h.tableFit
  unfold Fits at fit
  unfold missing
  omega

theorem alignedSlot {m : Memory} {a : Args} (h : Entry m a) : slot m a % 8 = 0 := by
  simp [slot,offset,Nat.add_mod,Nat.mul_mod,h.tableAligned,h.strideAligned]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem low (m : Memory) (a : Args) :
    (addr (u64At m a.query) <<< 32) >>> 32 = addr (index m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,word,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (indexBound m a),Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold index
  rw [show 2^64 = (2^32)*(2^32) from rfl,Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (by decide : 0 < 2^32)]

theorem high (m : Memory) (a : Args) :
    addr (u64At m a.query) >>> 32 = addr (generation m a) := by
  apply BitVec.eq_of_toNat_eq
  unfold generation
  rw [BitVec.toNat_ushiftRight,word,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (SeenSize.u64At_lt m a.query))]

theorem sameGen (m : Memory) (a : Args) :
    addr (u64At m (slot m a)) = addr (generation m a) ↔ u64At m (slot m a) = generation m a := by
  rw [← BitVec.toNat_inj,word,BitVec.toNat_ofNat]
  have lt : generation m a < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (SeenSize.u64At_lt m a.query)
  rw [Nat.mod_eq_of_lt lt]

theorem free (m : Memory) (p : Nat) : addr (u64At m p) = 0 ↔ u64At m p = 0 := by
  rw [← BitVec.toNat_inj,word]; rfl

theorem refBound {m : Memory} {a : Args} (h : Entry m a) : ref m a < 2^64 := by
  rw [ref_eq,choose]
  split
  · next lt =>
    have := offsetBound h lt
    unfold missing at *
    split <;> first | omega | (split <;> omega)
  · decide

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

variable (k : Kind)

def spec : Spec Args where
  name := match k with
    | .api => "lantern_app_api_slot"
    | .met => "lantern_app_met_slot"
  entry := Entry
  readable := fun _ a x => Readable a x
  writable := fun _ a x => Within a.out 8 x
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

theorem capacity : (spec k).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec k).readable m₁ a p → ¬(spec k).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppConnectionSlot
