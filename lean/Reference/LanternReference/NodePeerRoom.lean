import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodePeerRoom

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view, a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view 440
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 24
  disjoint : Apart a.out 24 a.view 440
  ordered : u64At m (a.view+120) ≤ u64At m (a.view+136)
  sumFits : u64At m (a.view+128) + u64At m (a.view+432) < 2^64

/-- The two PartRef offsets delimit the peer storage. Decode public
node header fields with ETHLIB's little-endian byte interpretation.
One NodePeer occupies 240 bytes. Reserve one in eight for column dials. -/
def ref (m : Memory) (a : Args) : Nat × Nat × Nat :=
  let read := fun d => SeenSize.ethRead m (a.view+d) 8
  let n := (read 136 - read 120) / 240
  (n,n - n / 8,read 128 + read 432)

abbrev field (m : Memory) (a : Args) (d : Nat) := addr (u64At m (a.view+d))
abbrev span (m : Memory) (a : Args) := field m a 136 - field m a 120
abbrev slots (m : Memory) (a : Args) := span m a / 240
abbrev available (m : Memory) (a : Args) := slots m a - (slots m a >>> 3)
abbrev used (m : Memory) (a : Args) := field m a 128 + field m a 432

theorem ref_eq {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = ((slots m a).toNat,(available m a).toNat,(used m a).toNat) := by
  have rd (d : Nat) : SeenSize.ethRead m (a.view+d) 8 = (field m a d).toNat := by
    rw [field,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _),SeenSize.ethRead_eq];rfl
  have le : (field m a 120).toNat ≤ (field m a 136).toNat := by
    rw [← rd,← rd, SeenSize.ethRead_eq,SeenSize.ethRead_eq];exact he.ordered
  have fit : (field m a 128).toNat + (field m a 432).toNat < 2^64 := by
    rw [← rd,← rd, SeenSize.ethRead_eq,SeenSize.ethRead_eq];exact he.sumFits
  have len : (slots m a).toNat = ((field m a 136).toNat - (field m a 120).toNat) / 240 := by
    rw [slots,span,BitVec.toNat_udiv,BitVec.toNat_sub_of_le le];rfl
  have op : (available m a).toNat = (slots m a).toNat - (slots m a).toNat / 8 := by
    have sh : (slots m a >>> 3).toNat = (slots m a).toNat / 8 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rw [available,BitVec.toNat_sub_of_le (by change (slots m a >>> 3).toNat ≤ (slots m a).toNat;rw [sh];omega),sh]
  simp only [ref,rd,op,len,used,BitVec.toNat_add,Nat.mod_eq_of_lt fit]

theorem Entry.first {m : Memory} {a : Args} (he : Entry m a) : Fits a.out 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem Entry.second {m : Memory} {a : Args} (he : Entry m a) : Fits (a.out+8) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem Entry.lengthAligned {m : Memory} {a : Args} (he : Entry m a) : (a.out+8)%8 = 0 := by
  simp [he.outAligned]

theorem left {p : Address} {a : Args} (h : Within a.out 8 p) : Within a.out 24 p := by
  unfold Within at *
  omega

theorem right {p : Address} {a : Args} (h : Within (a.out+8) 8 p) : Within a.out 24 p := by
  unfold Within at *
  omega

theorem Entry.third {m : Memory} {a : Args} (he : Entry m a) : Fits (a.out+16) 8 := by
  have := he.outFits
  unfold Fits at *
  omega

theorem lastWord {p : Address} {a : Args} (h : Within (a.out+16) 8 p) : Within a.out 24 p := by
  unfold Within at *
  omega

theorem retained {before after : Memory} {a : Args} {v : Nat}
    (hf : Fits a.out 8) (h : HoldsU64 before a.out v)
    (keep : ∀ p, ¬Within (a.out+8) 8 p → after p = before p) : HoldsU64 after a.out v := by
  refine ⟨h.1, Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply keep
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem retainLast {before after : Memory} {a : Args} {v d : Nat}
    (hf : Fits a.out 24) (hd : d ≤ 8) (h : HoldsU64 before (a.out+d) v)
    (keep : ∀ p, ¬Within (a.out+16) 8 p → after p = before p) : HoldsU64 after (a.out+d) v := by
  refine ⟨h.1, Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply keep
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a).1 ∧ HoldsU64 m' (a.out+8) (ref m a).2.1 ∧
    HoldsU64 m' (a.out+16) (ref m a).2.2

def spec : Spec Args where
  name := "lantern_node_peer_room"
  entry := Entry
  readable := fun _ a x => Within a.view 440 x
  writable := fun _ a x => Within a.out 24 x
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

end Lantern.Reference.NodePeerRoom
