import EthLib.Consensus.Gossip.Attestation
import LanternReference.ComputeEpochAtSlot
import LanternReference.GetMaxPayloadGasLimit
import EthLib.Base.Proofs.ByteOrder
import LanternReference.SeenSize

namespace Lantern.Reference.VerifyAttestationPayloadStatus

open Lantern.Models Lantern.Contract EthLib.Base

structure Args where
  preset : Preset
  node : Nat
  slot : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.node,a.slot,a.out]

def Readable (a : Args) (p : Address) :=
  Within a.node 280 p ∨ Within a.slot 16 p

structure Entry (m : Memory) (a : Args) : Prop where
  nodeAligned : a.node % 8 = 0
  nodeFit : Fits a.node 280
  slotAligned : a.slot % 8 = 0
  slotFit : Fits a.slot 16
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  apartNode : Apart a.out 8 a.node 280
  apartSlot : Apart a.out 8 a.slot 16


open EthLib.Consensus EthLib.Networking.Gossip

/-- The payload checks after the caller has resolved beacon_block_root
and established the other attestation checks. -/
def vote (blockSlot voteSlot : Slot) (index : CommitteeIndex) (verified : Bool)
    (status : PayloadValidationStatus) : Except ForkChoiceError ValidationResult :=
  (rejectUnless (blockSlot != voteSlot || index == 0)
    "same-slot attestation must attest with index 0").andThenM fun _ => do
  if index != 1 then return .accept else
  (ignoreUnless verified "execution payload envelope has not been seen").andThenM fun _ => do
    return (ignoreUnless (status != PAYLOAD_STATUS_NOT_VALIDATED)
      "attested payload is optimistic").andThen fun _ =>
      rejectUnless (status != PAYLOAD_STATUS_INVALIDATED) "attested payload is invalid"

theorem from_store {p : EthLib.Consensus.Preset} (store : Store p .glamsterdam)
    (statuses : PayloadStatuses) (data : AttestationData) (block : BeaconBlock p .glamsterdam)
    (found : store.block data.beaconBlockRoot = .ok block) :
    attestationPayloadOutcome store statuses data =
      vote block.slot data.slot data.index
        (store.isPayloadVerified (by decide) data.beaconBlockRoot)
        (statuses.get data.beaconBlockRoot) := by
  unfold attestationPayloadOutcome
  rw [dite_eq_left (by decide),found]
  rfl

def encode : Except ForkChoiceError ValidationResult → Nat
  | .ok .accept => 0
  | .ok (.ignore _) => 44
  | .ok (.reject _) => 45
  | .error _ => 4

def read (m : Memory) (p : Nat) := UInt64.ofNat (SeenSize.ethRead m p 8)

/-- Gloas stores the three engine status tags as little-endian u64 words. -/
def statusTag (w : UInt64) : PayloadValidationStatus :=
  if w == 2 then PAYLOAD_STATUS_NOT_VALIDATED else
  if w == 1 then PAYLOAD_STATUS_INVALIDATED else PAYLOAD_STATUS_VALID

def ref (m : Memory) (a : Args) :=
  encode (vote (read m (a.node+64)) (read m a.slot) (read m (a.slot+8))
    (read m (a.node+272) != 0) (statusTag (read m (a.node+208))))

inductive Path where
  | zero | same | other | unseen | optimistic | invalid | valid
  deriving DecidableEq, Repr

def Path.code : Path → Nat
  | .same | .invalid => 45
  | .unseen | .optimistic => 44
  | _ => 0

def choose (i b d v s : BitVec 64) : Path :=
  if i = 0 then .zero else
  if b = d then .same else
  if i ≠ 1 then .other else
  if v = 0 then .unseen else
  if s = 2 then .optimistic else
  if s = 1 then .invalid else .valid

abbrev index (m : Memory) (a : Args) := addr (u64At m (a.slot+8))
abbrev blockSlot (m : Memory) (a : Args) := addr (u64At m (a.node+64))
abbrev voteSlot (m : Memory) (a : Args) := addr (u64At m a.slot)
abbrev verified (m : Memory) (a : Args) := addr (u64At m (a.node+272))
abbrev status (m : Memory) (a : Args) := addr (u64At m (a.node+208))

def path (m : Memory) (a : Args) :=
  choose (index m a) (blockSlot m a) (voteSlot m a) (verified m a) (status m a)

theorem vote_eq (i b d v s : UInt64) :
    encode (vote b d i (v != 0) (statusTag s)) =
      (choose i.toBitVec b.toBitVec d.toBitVec v.toBitVec s.toBitVec).code := by
  have eq (a b : UInt64) : a.toBitVec = b.toBitVec ↔ a = b := UInt64.toBitVec_inj
  simp only [choose,show (0 : BitVec 64) = (0 : UInt64).toBitVec from rfl,
    show (1 : BitVec 64) = (1 : UInt64).toBitVec from rfl,
    show (2 : BitVec 64) = (2 : UInt64).toBitVec from rfl,ne_eq,eq]
  by_cases ii : i = 0
  · subst i
    simp [vote, rejectUnless, ValidationResult.andThenM, encode, Path.code] <;> rfl
  rw [ite_eq_right ii]
  by_cases bd : b = d
  · simp [bd,ii,vote,rejectUnless,ValidationResult.andThenM,encode,Path.code] <;> rfl
  rw [ite_eq_right bd]
  by_cases one : i = 1
  · subst i
    by_cases vv : v = 0
    · simp [vv,bd,vote,rejectUnless,ignoreUnless,ValidationResult.andThenM,encode,Path.code] <;> rfl
    by_cases opt : s = 2
    · simp [opt,vv,bd,vote,statusTag,rejectUnless,ignoreUnless,ValidationResult.andThenM,
        ValidationResult.andThen,encode,Path.code] <;> rfl
    by_cases inv : s = 1 <;>
      simp [opt,inv,vv,bd,vote,statusTag,rejectUnless,ignoreUnless,ValidationResult.andThenM,
        ValidationResult.andThen,encode,Path.code,PAYLOAD_STATUS_VALID,PAYLOAD_STATUS_INVALIDATED,
        PAYLOAD_STATUS_NOT_VALIDATED] <;> rfl
  · simp [bd,ii,one,vote,rejectUnless,ValidationResult.andThenM,encode,Path.code] <;> rfl

theorem ref_eq (m : Memory) (a : Args) : ref m a = (path m a).code := by
  have read_eq (p : Nat) : (read m p).toBitVec = addr (u64At m p) := by
    rw [read,SeenSize.ethRead_eq]
    rfl
  rw [ref,vote_eq]
  simp only [path,index,blockSlot,voteSlot,verified,status,read_eq]

theorem code_lt (p : Path) : p.code < 2^64 := by cases p <;> decide

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def spec : Spec Args where
  name := "lantern_verify_attestation_payload_status"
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
  have node (d : Nat) (h : d+8 ≤ 280) := eq he.nodeFit h (fun _ h => Or.inl h)
  have data (d : Nat) (h : d+8 ≤ 16) := eq he.slotFit h (fun _ h => Or.inr h)
  unfold path index blockSlot voteSlot verified status
  rw [node 64 (by decide),node 272 (by decide),node 208 (by decide),data 8 (by decide),
    show u64At m a.slot = u64At n a.slot from data 0 (by decide)]

end Lantern.Reference.VerifyAttestationPayloadStatus
