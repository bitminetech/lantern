import EthLib.Base.Proofs.Uint64
import LanternReference.SeenKeyRoom

namespace Lantern.Reference.SeenBitsRoom

open Lantern.Models Lantern.Contract EthLib.Base

abbrev viewOffset : Nat := 24
abbrev viewBytes : Nat := 24
abbrev stride := SeenSize.bitsStride

/-- The independent Seen extent and enclosing address are supplied by the caller
model. The machine receives the interior view pointer and the output pointer. -/
structure Args where
  preset : Preset
  seen : Nat
  extent : Nat
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.view, a.out]

def bitsAt (m : Memory) (p : Nat) : Nat := u64At m p
def countAt (m : Memory) (p : Nat) : Nat := u64At m (p + 8)
def blocksAt (m : Memory) (p : Nat) : Nat := u64At m (p + 16)

def bitsCapacity (bits blocks : Nat) : Nat := (blocks - bits) / stride

def room (bits count blocks : Nat) : Nat := bitsCapacity bits blocks - count

structure Entry (m : Memory) (a : Args) : Prop where
  enclosing : SeenKeyRoom.SeenGeometry m a.seen a.extent
  projection : a.view = a.seen + viewOffset
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outSeen : Apart a.out 8 a.seen a.extent

theorem Entry.viewFit {m : Memory} {a : Args} (h : Entry m a) : Fits a.view viewBytes := by
  have hExtent := h.enclosing.extentFits
  have hFixed := h.enclosing.fixedFits
  rw [h.projection]
  unfold Fits at *
  change 112 ≤ a.extent at hFixed
  change a.seen + 24 + 24 ≤ 2 ^ 64
  omega

theorem Entry.viewAligned {m : Memory} {a : Args} (h : Entry m a) : a.view % 8 = 0 := by
  rw [h.projection, Nat.add_mod, h.enclosing.baseAligned]
  decide

theorem Entry.outView {m : Memory} {a : Args} (h : Entry m a) :
    Apart a.out 8 a.view viewBytes := by
  have hFixed := h.enclosing.fixedFits
  change 112 ≤ a.extent at hFixed
  rw [h.projection]
  unfold Apart at *
  rcases h.outSeen with hLeft | hRight
  · left
    change a.out + 8 ≤ a.seen + 24
    omega
  · right
    change a.seen + 24 + 24 ≤ a.out
    omega

theorem Entry.bitsFit {m : Memory} {a : Args} (h : Entry m a) :
    bitsAt m a.view + countAt m a.view * stride ≤ blocksAt m a.view := by
  rw [h.projection]
  exact h.enclosing.bitsFit

theorem Entry.roomLimit {m : Memory} {a : Args} (_ : Entry m a) :
    room (bitsAt m a.view) (countAt m a.view) (blocksAt m a.view) < 2 ^ 64 := by
  have upper := SeenSize.u64At_lt m (a.view + 16)
  unfold room bitsCapacity blocksAt stride SeenSize.bitsStride
  omega

theorem room_maximal {bits count blocks extra : Nat} (fit : bits + count * stride ≤ blocks) :
    extra ≤ room bits count blocks ↔ bits + (count + extra) * stride ≤ blocks := by
  unfold room bitsCapacity
  change bits + count * 320 ≤ blocks at fit
  change extra ≤ (blocks - bits) / 320 - count ↔ bits + (count + extra) * 320 ≤ blocks
  omega

/-- The pinned EthLib logical Seen schema supplies the gossip key kinds.
Its values have no native table capacities, so the byte geometry is local.
The actual numeric reference uses checked EthLib operations. -/
def checkedRoom (bits count blocks : UInt64) : Except ArithError UInt64 := do
  let bytes ← Uint64.subChecked blocks bits
  let capacity ← Uint64.divChecked bytes (UInt64.ofNat stride)
  Uint64.subChecked capacity count

def readWord (m : Memory) (p : Nat) : UInt64 := UInt64.ofNat (SeenSize.ethRead m p 8)

theorem readWord_nat (m : Memory) (p : Nat) : (readWord m p).toNat = u64At m p := by
  unfold readWord
  rw [SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m p)

def ref (m : Memory) (view : Nat) : Except ArithError UInt64 :=
  checkedRoom (readWord m view) (readWord m (view + 8)) (readWord m (view + 16))

theorem checkedRoom_ok (bits count blocks : UInt64)
    (fit : bits.toNat + count.toNat * stride ≤ blocks.toNat) :
    checkedRoom bits count blocks = .ok (UInt64.ofNat (room bits.toNat count.toNat blocks.toNat)) := by
  have ordered : bits ≤ blocks := UInt64.le_iff_toNat_le.mpr (by omega)
  have hd : (blocks - bits).toNat = blocks.toNat - bits.toNat :=
    UInt64.toNat_sub_of_le blocks bits ordered
  have hCapacity : ((blocks - bits) / 320).toNat = bitsCapacity bits.toNat blocks.toNat := by
    simp [UInt64.toNat_div, hd, bitsCapacity, stride, SeenSize.bitsStride]
  have hUsed : count ≤ (blocks - bits) / 320 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [hCapacity]
    change count.toNat ≤ (blocks.toNat - bits.toNat) / 320
    change bits.toNat + count.toNat * 320 ≤ blocks.toNat at fit
    omega
  have hResult : (((blocks - bits) / 320) - count).toNat = room bits.toNat count.toNat blocks.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hUsed, hCapacity, room]
  unfold checkedRoom
  change (Uint64.subChecked blocks bits >>= fun bytes =>
    Uint64.divChecked bytes 320 >>= fun cap => Uint64.subChecked cap count) = _
  have hwn : UInt64.ofNat (room bits.toNat count.toNat blocks.toNat) =
      ((blocks - bits) / 320) - count := by
    rw [← hResult, UInt64.ofNat_toNat]
  rw [hwn]
  simp [Uint64.subChecked, Uint64.divChecked, ordered, hUsed, Bind.bind, Except.bind]

theorem ref_ok {m : Memory} {a : Args} (h : Entry m a) :
    ref m a.view = .ok (UInt64.ofNat (room (bitsAt m a.view) (countAt m a.view) (blocksAt m a.view))) := by
  unfold ref
  rw [checkedRoom_ok]
  · simp [readWord_nat, bitsAt, countAt, blocksAt]
  · simpa [readWord_nat, bitsAt, countAt, blocksAt] using h.bitsFit

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ref m a.view = .ok (readWord m' a.out)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (h : Entry m a) :
    result m a status m' ↔ status = Status.OK ∧
      HoldsU64 m' a.out (room (bitsAt m a.view) (countAt m a.view) (blocksAt m a.view)) := by
  have hu := h.roomLimit
  rw [result, ref_ok h]
  simp only [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' hu,
    readWord_nat, HoldsU64, hu, true_and, eq_comm]

def spec : Spec Args where
  name := "lantern_seen_bits_room"
  entry := Entry
  readable := fun _ a x => Within a.view viewBytes x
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

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

theorem room_bv (bits count blocks : BitVec 64)
    (fit : bits.toNat + count.toNat * stride ≤ blocks.toNat) :
    (((blocks - bits) / 320) - count).toNat = room bits.toNat count.toNat blocks.toNat := by
  have ordered : bits ≤ blocks := BitVec.le_def.mpr (by omega)
  have hcap : ((blocks - bits) / 320).toNat = bitsCapacity bits.toNat blocks.toNat := by
    rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le ordered]
    rfl
  have hcount : count ≤ (blocks - bits) / 320 := by
    apply BitVec.le_def.mpr
    rw [hcap]
    change count.toNat ≤ (blocks.toNat - bits.toNat) / 320
    change bits.toNat + count.toNat * 320 ≤ blocks.toNat at fit
    omega
  change (((blocks - bits) / 320) - count).toNat = _
  rw [BitVec.toNat_sub_of_le hcount, hcap, room]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenBitsRoom
