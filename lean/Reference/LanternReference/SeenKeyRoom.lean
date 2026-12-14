import EthLib.Base.Proofs.Uint64
import LanternReference.SeenSize

namespace Lantern.Reference.SeenKeyRoom

open Lantern.Models Lantern.Contract EthLib.Base

abbrev viewOffset : Nat := 8
abbrev viewBytes : Nat := 24
abbrev stride := SeenSize.keyStride
abbrev keyLimit := SeenSize.keysLimit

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

def keysAt (m : Memory) (p : Nat) : Nat := u64At m p
def countAt (m : Memory) (p : Nat) : Nat := u64At m (p + 8)
def bitsAt (m : Memory) (p : Nat) : Nat := u64At m (p + 16)

def keyCapacity (keys bits : Nat) : Nat := (bits - keys) / stride

def room (keys count bits : Nat) : Nat := keyCapacity keys bits - count

/-- Geometry of the existing Seen representation. The fields at 80, 8, 24,
40, 96 and 56 describe index, keys, bits, blocks, roots and headers in
the physical order stated below. Header byte count is independent of the
number of header records. The payload records are opaque to this leaf. -/
structure SeenGeometry (m : Memory) (seen extent : Nat) : Prop where
  extentFits : Fits seen extent
  fixedFits : SeenSize.fixedBytes ≤ extent
  extentMatches : u64At m seen = extent
  baseAligned : seen % 8 = 0
  indexAligned : u64At m (seen + 80) % 8 = 0
  keysAligned : u64At m (seen + 8) % 8 = 0
  bitsAligned : u64At m (seen + 24) % 8 = 0
  blocksAligned : u64At m (seen + 40) % 8 = 0
  rootsAligned : u64At m (seen + 96) % 8 = 0
  headersAligned : u64At m (seen + 56) % 8 = 0
  fixedBeforeIndex : SeenSize.fixedBytes ≤ u64At m (seen + 80)
  indexSlots : u64At m (seen + 88) =
    SeenSize.indexSlots (keyCapacity (u64At m (seen + 8)) (u64At m (seen + 24)))
  indexFits : u64At m (seen + 80) +
    SeenSize.indexBytes (keyCapacity (u64At m (seen + 8)) (u64At m (seen + 24))) ≤
      u64At m (seen + 8)
  keysFit : u64At m (seen + 8) + u64At m (seen + 16) * stride ≤ u64At m (seen + 24)
  bitsFit : u64At m (seen + 24) + u64At m (seen + 32) * SeenSize.bitsStride ≤
    u64At m (seen + 40)
  blocksFit : u64At m (seen + 40) + u64At m (seen + 48) * SeenSize.blockStride ≤
    u64At m (seen + 96)
  rootsFit : u64At m (seen + 96) + u64At m (seen + 104) * SeenSize.rootStride ≤
    u64At m (seen + 56)
  headersFit : u64At m (seen + 56) + u64At m (seen + 72) ≤ extent
  capacityLimit : keyCapacity (u64At m (seen + 8)) (u64At m (seen + 24)) < keyLimit

structure Entry (m : Memory) (a : Args) : Prop where
  enclosing : SeenGeometry m a.seen a.extent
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
  change a.seen + 8 + 24 ≤ 2 ^ 64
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
    change a.out + 8 ≤ a.seen + 8
    omega
  · right
    change a.seen + 8 + 24 ≤ a.out
    omega

theorem Entry.keysFit {m : Memory} {a : Args} (h : Entry m a) :
    keysAt m a.view + countAt m a.view * stride ≤ bitsAt m a.view := by
  rw [h.projection]
  exact h.enclosing.keysFit

theorem Entry.roomLimit {m : Memory} {a : Args} (h : Entry m a) :
    room (keysAt m a.view) (countAt m a.view) (bitsAt m a.view) < keyLimit := by
  have hLimit := h.enclosing.capacityLimit
  rw [h.projection]
  change keyCapacity (u64At m (a.seen + 8)) (u64At m (a.seen + 24)) -
      u64At m (a.seen + 16) < keyLimit
  omega

theorem room_maximal {keys count bits extra : Nat} (fit : keys + count * stride ≤ bits) :
    extra ≤ room keys count bits ↔ keys + (count + extra) * stride ≤ bits := by
  unfold room keyCapacity
  change keys + count * 32 ≤ bits at fit
  change extra ≤ (bits - keys) / 32 - count ↔ keys + (count + extra) * 32 ≤ bits
  omega

/-- The pinned EthLib logical Seen schema supplies the gossip key kinds.
Its values have no native table capacities, so the byte geometry is local.
The actual numeric reference uses checked EthLib operations. -/
def checkedRoom (keys count bits : UInt64) : Except ArithError UInt64 := do
  let bytes ← Uint64.subChecked bits keys
  let capacity ← Uint64.divChecked bytes (UInt64.ofNat stride)
  Uint64.subChecked capacity count

def readWord (m : Memory) (p : Nat) : UInt64 := UInt64.ofNat (SeenSize.ethRead m p 8)

theorem readWord_nat (m : Memory) (p : Nat) : (readWord m p).toNat = u64At m p := by
  unfold readWord
  rw [SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m p)

def ref (m : Memory) (view : Nat) : Except ArithError UInt64 :=
  checkedRoom (readWord m view) (readWord m (view + 8)) (readWord m (view + 16))

theorem checkedRoom_ok (keys count bits : UInt64)
    (fit : keys.toNat + count.toNat * stride ≤ bits.toNat) :
    checkedRoom keys count bits = .ok (UInt64.ofNat (room keys.toNat count.toNat bits.toNat)) := by
  have ordered : keys ≤ bits := UInt64.le_iff_toNat_le.mpr (by omega)
  have hd : (bits - keys).toNat = bits.toNat - keys.toNat :=
    UInt64.toNat_sub_of_le bits keys ordered
  have hCapacity : ((bits - keys) / 32).toNat = keyCapacity keys.toNat bits.toNat := by
    simp [UInt64.toNat_div, hd, keyCapacity, stride, SeenSize.keyStride]
  have hUsed : count ≤ (bits - keys) / 32 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [hCapacity]
    change count.toNat ≤ (bits.toNat - keys.toNat) / 32
    change keys.toNat + count.toNat * 32 ≤ bits.toNat at fit
    omega
  have hResult : (((bits - keys) / 32) - count).toNat = room keys.toNat count.toNat bits.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hUsed, hCapacity, room]
  unfold checkedRoom
  change (Uint64.subChecked bits keys >>= fun bytes =>
    Uint64.divChecked bytes 32 >>= fun cap => Uint64.subChecked cap count) = _
  have hwn : UInt64.ofNat (room keys.toNat count.toNat bits.toNat) =
      ((bits - keys) / 32) - count := by
    rw [← hResult, UInt64.ofNat_toNat]
  rw [hwn]
  simp [Uint64.subChecked, Uint64.divChecked, ordered, hUsed, Bind.bind, Except.bind]

theorem ref_ok {m : Memory} {a : Args} (h : Entry m a) :
    ref m a.view = .ok (UInt64.ofNat (room (keysAt m a.view) (countAt m a.view) (bitsAt m a.view))) := by
  unfold ref
  rw [checkedRoom_ok]
  · simp [readWord_nat, keysAt, countAt, bitsAt]
  · simpa [readWord_nat, keysAt, countAt, bitsAt] using h.keysFit

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ref m a.view = .ok (readWord m' a.out)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (h : Entry m a) :
    result m a status m' ↔ status = Status.OK ∧
      HoldsU64 m' a.out (room (keysAt m a.view) (countAt m a.view) (bitsAt m a.view)) := by
  have hl := h.roomLimit
  change room (keysAt m a.view) (countAt m a.view) (bitsAt m a.view) < 2147483648 at hl
  have hu : room (keysAt m a.view) (countAt m a.view) (bitsAt m a.view) < 2 ^ 64 := by omega
  rw [result, ref_ok h]
  simp only [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' hu,
    readWord_nat, HoldsU64, hu, true_and, eq_comm]

def spec : Spec Args where
  name := "lantern_seen_key_room"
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

theorem room_bv (keys count bits : BitVec 64)
    (fit : keys.toNat + count.toNat * stride ≤ bits.toNat) :
    (((bits - keys) >>> 5) - count).toNat = room keys.toNat count.toNat bits.toNat := by
  have ordered : keys ≤ bits := BitVec.le_def.mpr (by omega)
  have hcap : ((bits - keys) >>> 5).toNat = keyCapacity keys.toNat bits.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le ordered]
    rfl
  have hcount : count ≤ (bits - keys) >>> 5 := by
    apply BitVec.le_def.mpr
    rw [hcap]
    change count.toNat ≤ (bits.toNat - keys.toNat) / 32
    change keys.toNat + count.toNat * 32 ≤ bits.toNat at fit
    omega
  change (((bits - keys) >>> 5) - count).toNat = _
  rw [BitVec.toNat_sub_of_le hcount, hcap, room]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenKeyRoom
