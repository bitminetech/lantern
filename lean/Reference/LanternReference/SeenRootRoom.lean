import EthLib.Base.Proofs.Uint64
import LanternReference.SeenKeyRoom

namespace Lantern.Reference.SeenRootRoom

open Lantern.Models Lantern.Contract EthLib.Base

abbrev viewOffset : Nat := 56
abbrev viewBytes : Nat := 56
abbrev stride := SeenSize.rootStride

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

def rootsAt (m : Memory) (p : Nat) : Nat := u64At m (p + 40)
def countAt (m : Memory) (p : Nat) : Nat := u64At m (p + 48)
def headersAt (m : Memory) (p : Nat) : Nat := u64At m p

def rootsCapacity (roots headers : Nat) : Nat := (headers - roots) / stride

def room (roots count headers : Nat) : Nat := rootsCapacity roots headers - count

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
  change a.seen + 56 + 56 ≤ 2 ^ 64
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
    change a.out + 8 ≤ a.seen + 56
    omega
  · right
    change a.seen + 56 + 56 ≤ a.out
    omega

theorem Entry.rootsFit {m : Memory} {a : Args} (h : Entry m a) :
    rootsAt m a.view + countAt m a.view * stride ≤ headersAt m a.view := by
  rw [h.projection]
  exact h.enclosing.rootsFit

theorem Entry.roomLimit {m : Memory} {a : Args} (_ : Entry m a) :
    room (rootsAt m a.view) (countAt m a.view) (headersAt m a.view) < 2 ^ 64 := by
  have upper := SeenSize.u64At_lt m a.view
  unfold room rootsCapacity headersAt stride SeenSize.rootStride
  omega

theorem room_maximal {roots count headers extra : Nat} (fit : roots + count * stride ≤ headers) :
    extra ≤ room roots count headers ↔ roots + (count + extra) * stride ≤ headers := by
  unfold room rootsCapacity
  change roots + count * 128 ≤ headers at fit
  change extra ≤ (headers - roots) / 128 - count ↔ roots + (count + extra) * 128 ≤ headers
  omega

/-- The pinned EthLib logical Seen schema supplies the gossip key kinds.
Its values have no native table capacities, so the byte geometry is local.
The actual numeric reference uses checked EthLib operations. -/
def checkedRoom (roots count headers : UInt64) : Except ArithError UInt64 := do
  let bytes ← Uint64.subChecked headers roots
  let capacity ← Uint64.divChecked bytes (UInt64.ofNat stride)
  Uint64.subChecked capacity count

def readWord (m : Memory) (p : Nat) : UInt64 := UInt64.ofNat (SeenSize.ethRead m p 8)

theorem readWord_nat (m : Memory) (p : Nat) : (readWord m p).toNat = u64At m p := by
  unfold readWord
  rw [SeenSize.ethRead_eq]
  exact UInt64.toNat_ofNat_of_lt' (SeenSize.u64At_lt m p)

def ref (m : Memory) (view : Nat) : Except ArithError UInt64 :=
  checkedRoom (readWord m (view + 40)) (readWord m (view + 48)) (readWord m view)

theorem checkedRoom_ok (roots count headers : UInt64)
    (fit : roots.toNat + count.toNat * stride ≤ headers.toNat) :
    checkedRoom roots count headers = .ok (UInt64.ofNat (room roots.toNat count.toNat headers.toNat)) := by
  have ordered : roots ≤ headers := UInt64.le_iff_toNat_le.mpr (by omega)
  have hd : (headers - roots).toNat = headers.toNat - roots.toNat :=
    UInt64.toNat_sub_of_le headers roots ordered
  have hCapacity : ((headers - roots) / 128).toNat = rootsCapacity roots.toNat headers.toNat := by
    simp [UInt64.toNat_div, hd, rootsCapacity, stride, SeenSize.rootStride]
  have hUsed : count ≤ (headers - roots) / 128 := by
    apply UInt64.le_iff_toNat_le.mpr
    rw [hCapacity]
    change count.toNat ≤ (headers.toNat - roots.toNat) / 128
    change roots.toNat + count.toNat * 128 ≤ headers.toNat at fit
    omega
  have hResult : (((headers - roots) / 128) - count).toNat = room roots.toNat count.toNat headers.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hUsed, hCapacity, room]
  unfold checkedRoom
  change (Uint64.subChecked headers roots >>= fun bytes =>
    Uint64.divChecked bytes 128 >>= fun cap => Uint64.subChecked cap count) = _
  have hwn : UInt64.ofNat (room roots.toNat count.toNat headers.toNat) =
      ((headers - roots) / 128) - count := by
    rw [← hResult, UInt64.ofNat_toNat]
  rw [hwn]
  simp [Uint64.subChecked, Uint64.divChecked, ordered, hUsed, Bind.bind, Except.bind]

theorem ref_ok {m : Memory} {a : Args} (h : Entry m a) :
    ref m a.view = .ok (UInt64.ofNat (room (rootsAt m a.view) (countAt m a.view) (headersAt m a.view))) := by
  unfold ref
  rw [checkedRoom_ok]
  · simp [readWord_nat, rootsAt, countAt, headersAt]
  · simpa [readWord_nat, rootsAt, countAt, headersAt] using h.rootsFit

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ref m a.view = .ok (readWord m' a.out)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (h : Entry m a) :
    result m a status m' ↔ status = Status.OK ∧
      HoldsU64 m' a.out (room (rootsAt m a.view) (countAt m a.view) (headersAt m a.view)) := by
  have hu := h.roomLimit
  rw [result, ref_ok h]
  simp only [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' hu,
    readWord_nat, HoldsU64, hu, true_and, eq_comm]

def spec : Spec Args where
  name := "lantern_seen_root_room"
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

theorem room_bv (roots count headers : BitVec 64)
    (fit : roots.toNat + count.toNat * stride ≤ headers.toNat) :
    (((headers - roots) >>> 7) - count).toNat = room roots.toNat count.toNat headers.toNat := by
  have ordered : roots ≤ headers := BitVec.le_def.mpr (by omega)
  have hcap : ((headers - roots) >>> 7).toNat = rootsCapacity roots.toNat headers.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le ordered]
    rfl
  have hcount : count ≤ (headers - roots) >>> 7 := by
    apply BitVec.le_def.mpr
    rw [hcap]
    change count.toNat ≤ (headers.toNat - roots.toNat) / 128
    change roots.toNat + count.toNat * 128 ≤ headers.toNat at fit
    omega
  change (((headers - roots) >>> 7) - count).toNat = _
  rw [BitVec.toNat_sub_of_le hcount, hcap, room]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenRootRoom
