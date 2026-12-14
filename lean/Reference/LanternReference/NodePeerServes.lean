import LanternReference.ComputeEpochAtSlot
import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.NodePeerServes

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  peer : Nat
  slot : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.peer,a.slot,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.peer 240 p ∨ Within a.slot 8 p

structure Entry (m : Memory) (a : Args) : Prop where
  peerAligned : a.peer % 8 = 0
  peerFit : Fits a.peer 240
  slotAligned : a.slot % 8 = 0
  slotFit : Fits a.slot 8
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartPeer : Apart a.out 8 a.peer 240
  apartSlot : Apart a.out 8 a.slot 8

/-- Public words that determine whether a peer can serve a slot. -/
structure Fields where
  flags : BitVec 64
  slot : EthLib.Consensus.Slot
  earliest : EthLib.Consensus.Slot
  head : EthLib.Consensus.Slot
  deriving DecidableEq

def read (m : Memory) (p : Nat) := UInt64.ofNat (SeenSize.ethRead m p 8)

def fields (m : Memory) (a : Args) : Fields :=
  ⟨(read m (a.peer+16)).toBitVec,read m a.slot,read m (a.peer+112),read m (a.peer+104)⟩

abbrev epoch := ComputeEpochAtSlot.slotsPerEpoch

theorem epoch_eq (p : Preset) : epoch p = (match p with | .mainnet => 32 | .minimal => 8) := by
  cases p <;> rfl

/-- Lantern's one-epoch tolerance is inclusive. Widen before adding so that
a peer near the maximum slot does not lose coverage by unsigned wraparound. -/
def serves (p : Preset) (f : Fields) : Nat :=
  if f.flags.getLsbD 0 ∧ f.earliest.toNat ≤ f.slot.toNat ∧
    f.slot.toNat ≤ f.head.toNat + epoch p then 1 else 0

def ref (m : Memory) (a : Args) := serves a.preset (fields m a)

theorem read_eq (m : Memory) (p : Nat) : (read m p).toBitVec = addr (u64At m p) := by
  rw [read, SeenSize.ethRead_eq]
  rfl

theorem flag_eq (x : BitVec 64) : (x &&& 1) = 0 ↔ x.getLsbD 0 = false := by
  change (x &&& 1#64) = 0 ↔ _
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.getLsbD 0 <;> decide

inductive Path where
  | absent | early | wrap | late | covered
  deriving DecidableEq, Repr

def Path.flag : Path → Nat
  | .wrap | .covered => 1
  | _ => 0

def pathOf (p : Preset) (x y z h : BitVec 64) : Path :=
  if x &&& 1 = 0 then .absent
  else if y < z then .early
  else if h + addr (epoch p) < h then .wrap
  else if h + addr (epoch p) < y then .late else .covered

abbrev flags (m : Memory) (a : Args) := addr (u64At m (a.peer+16))
abbrev slot (m : Memory) (a : Args) := addr (u64At m a.slot)
abbrev earliest (m : Memory) (a : Args) := addr (u64At m (a.peer+112))
abbrev headSlot (m : Memory) (a : Args) := addr (u64At m (a.peer+104))

def path (m : Memory) (a : Args) :=
  pathOf a.preset (flags m a) (slot m a) (earliest m a) (headSlot m a)

theorem withinEpoch (p : Preset) (x y : BitVec 64) :
    y.toNat ≤ x.toNat + epoch p ↔ x + addr (epoch p) < x ∨ ¬(x + addr (epoch p) < y) := by
  rw [epoch_eq]
  cases p <;> simp only <;> bv_omega

theorem serves_eq (p : Preset) (f : Fields) :
    serves p f = (pathOf p f.flags f.slot.toBitVec f.earliest.toBitVec f.head.toBitVec).flag := by
  have within : f.slot.toNat ≤ f.head.toNat + epoch p ↔
      f.head.toBitVec + addr (epoch p) < f.head.toBitVec ∨
      ¬(f.head.toBitVec + addr (epoch p) < f.slot.toBitVec) :=
    withinEpoch p f.head.toBitVec f.slot.toBitVec
  have starts : f.earliest.toNat ≤ f.slot.toNat ↔ ¬(f.slot.toBitVec < f.earliest.toBitVec) :=
    (Nat.not_lt (a := f.slot.toNat) (b := f.earliest.toNat)).symm
  simp only [serves,pathOf,flag_eq,starts,within]
  cases f.flags.getLsbD 0 <;>
    by_cases e : f.slot.toBitVec < f.earliest.toBitVec <;>
    by_cases w : f.head.toBitVec + addr (epoch p) < f.head.toBitVec <;>
    by_cases l : f.head.toBitVec + addr (epoch p) < f.slot.toBitVec <;>
    simp only [e,w,l,Bool.false_eq_true,Bool.true_eq_false,false_and,true_and,
      ite_true,ite_false,not_true_eq_false,not_false_eq_true,true_or,false_or,Path.flag]

theorem ref_eq (m : Memory) (a : Args) : ref m a = (path m a).flag := by
  rw [ref,serves_eq]
  simp only [fields,read_eq,path,flags,slot,earliest,headSlot]

theorem flagBound (m : Memory) (a : Args) : ref m a < 2^64 := by
  rw [ref_eq];cases path m a <;> decide

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_node_peer_serves"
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

theorem samePath {m n : Memory} {a : Args} (he : Entry m a)
    (hm : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) :
    path m a = path n a := by
  have eq {p d size : Nat} (hf : Fits p size) (h : d + 8 ≤ size)
      (region : ∀ q, Within p size q → spec.readable m a q) :
      u64At m (p+d) = u64At n (p+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro i hi
    apply hm _ (region _ ?_) (fun h => h)
    unfold Fits at hf
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have peer (d : Nat) (h : d+8 ≤ 240) := eq he.peerFit h (fun _ h => Or.inl h)
  have q := eq he.slotFit (d := 0) (by decide) (fun _ h => Or.inr h)
  unfold path flags slot earliest headSlot
  rw [peer 16 (by decide),peer 112 (by decide),peer 104 (by decide),show u64At m a.slot = u64At n a.slot from q]

end Lantern.Reference.NodePeerServes
