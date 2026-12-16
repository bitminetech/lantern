import EthLib.Consensus.DataAvailability.Column
import LanternReference.GetBlobParameters
import LanternReference.ComputeEpochAtSlot

namespace Lantern.Reference.VerifyDataColumnSidecar

open Lantern.Contract Lantern.Models
open EthLib.Cryptography.Kzg EthLib.Serialization.Ssz

inductive Era where
  | fulu
  | gloas
  deriving DecidableEq, Repr

structure Args where
  preset : Preset
  era : Era
  sidecar : Nat
  source : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.sidecar,a.source,a.out]

def fork : Era → EthLib.Base.Fork
  | .fulu => .fusaka
  | .gloas => .glamsterdam

abbrev preset := ComputeEpochAtSlot.toEthLibPreset
def index (m : Memory) (a : Args) := u64At m (a.sidecar + 8)
def cells (m : Memory) (a : Args) := u64At m (a.sidecar + 24)
def proofs (m : Memory) (a : Args) := u64At m (a.sidecar + if a.era = .fulu then 56 else 40)
def commits (m : Memory) (a : Args) :=
  if a.era = .fulu then u64At m (a.sidecar + 40) else u64At m (a.source + 208)
def slot (m : Memory) (a : Args) := u64At m (a.sidecar + 64)
def epoch (m : Memory) (a : Args) := ComputeEpochAtSlot.ref a.preset (slot m a)
def cfg (m : Memory) (a : Args) :=
  if a.era = .fulu then GetBlobParameters.configAt m a.source else EthLib.Consensus.Config.mainnet

/-- Only list lengths enter the shape test. Fill elements are immaterial by shape_eq below. -/
def entries {α : Type} (a : Args) (value : α) (n : Nat) :
    ForkList .glamsterdam (fork a.era) α (preset a.preset).MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
      (some (preset a.preset).MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :=
  ⟨Array.replicate (min n 4096) value, by
    have lim : (preset a.preset).MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat = 4096 := by
      cases a.preset <;> rfl
    simp only [Array.size_replicate,lim,forkLimit,ite_self,withinBound,decide_eq_true_eq]
    exact Nat.min_le_right _ _⟩

def commitments (m : Memory) (a : Args) :
    EthLib.Consensus.BlobKZGCommitments (preset a.preset) (fork a.era) :=
  entries a ⟨Vector.replicate 48 0⟩ (commits m a)

def sidecar (m : Memory) (a : Args) :
    EthLib.Consensus.DataColumnSidecar (preset a.preset) (fork a.era) where
  index := UInt64.ofNat (index m a)
  column := entries a (Vector.replicate _ 0) (cells m a)
  kzgCommitments := fun _ => commitments m a
  kzgProofs := entries a ⟨Vector.replicate 48 0⟩ (proofs m a)
  signedBlockHeader := fun _ =>
    ⟨⟨UInt64.ofNat (slot m a),0,Vector.replicate _ 0,Vector.replicate _ 0,Vector.replicate _ 0⟩,
      Vector.replicate _ 0⟩
  kzgCommitmentsInclusionProof := fun _ => Vector.replicate _ (Vector.replicate _ 0)
  slot := fun _ => 0
  beaconBlockRoot := fun _ => Vector.replicate _ 0

def ref (m : Memory) (a : Args) : Bool :=
  EthLib.Consensus.verifyDataColumnSidecar (preset a.preset) (cfg m a) (sidecar m a)
    (fun _ => commitments m a)

def sideBytes (a : Args) := if a.era = .fulu then 72 else 48
def sourceBytes (a : Args) := if a.era = .fulu then GetBlobParameters.configSize else 216

structure Entry (m : Memory) (a : Args) : Prop where
  sideAlign : a.sidecar % 8 = 0
  sourceAlign : a.source % 8 = 0
  outAlign : a.out % 8 = 0
  sideFit : Fits a.sidecar (sideBytes a)
  sourceFit : Fits a.source (sourceBytes a)
  outFit : Fits a.out 8
  sideApart : Apart a.out 8 a.sidecar (sideBytes a)
  sourceApart : Apart a.out 8 a.source (sourceBytes a)
  cellsBound : cells m a ≤ 4096
  proofsBound : proofs m a ≤ 4096
  commitsBound : commits m a ≤ 4096
  count : a.era = .fulu → GetBlobParameters.blobScheduleCount m a.source ≤ GetBlobParameters.blobScheduleMax
  sorted : a.era = .fulu → ∀ i j, i < j → j < GetBlobParameters.blobScheduleCount m a.source →
    GetBlobParameters.blobEntryEpoch m a.source i < GetBlobParameters.blobEntryEpoch m a.source j

def readable (_ : Memory) (a : Args) (p : Address) :=
  Within a.sidecar (sideBytes a) p ∨ Within a.source (sourceBytes a) p

def limit (m : Memory) (a : Args) :=
  ((cfg m a).getBlobParameters (UInt64.ofNat (epoch m a))).maxBlobsPerBlock.toNat

def shape (m : Memory) (a : Args) : Bool :=
  decide (index m a < 128) && commits m a != 0 &&
    (if a.era = .fulu then decide (commits m a ≤ limit m a) else true) &&
    cells m a == commits m a && cells m a == proofs m a


/-- Arbitrary cells, proofs, commitments, and header fields give the same result
whenever the index, three lengths and Fulu slot agree. -/
theorem shape_eq (m : Memory) (a : Args)
    (s : EthLib.Consensus.DataColumnSidecar (preset a.preset) (fork a.era))
    (bid : EthLib.Base.Since .glamsterdam (fork a.era)
      (EthLib.Consensus.BlobKZGCommitments (preset a.preset) (fork a.era)))
    (ix : s.index.toNat = index m a) (col : s.column.data.size = cells m a)
    (pr : s.kzgProofs.data.size = proofs m a)
    (cm : (s.commitments bid).data.size = commits m a)
    (sl : ∀ h, (s.signedBlockHeader h).message.slot = UInt64.ofNat (slot m a)) :
    EthLib.Consensus.verifyDataColumnSidecar (preset a.preset) (cfg m a) s bid = shape m a := by
  have num : (preset a.preset).NUMBER_OF_COLUMNS.toNat = 128 := by cases a.preset <;> rfl
  have ix' : decide (s.index < (preset a.preset).NUMBER_OF_COLUMNS) = decide (index m a < 128) := by
    simp only [UInt64.lt_iff_toNat_lt,ix,num]
  unfold EthLib.Consensus.verifyDataColumnSidecar shape
  simp only [cm,ix',col,pr]
  by_cases h : a.era = .fulu
  · have lt : fork a.era < .glamsterdam := by rw [h]; decide
    simp only [dite_eq_left lt,sl,ite_eq_left h,limit,epoch,ComputeEpochAtSlot.ref,UInt64.ofNat_toNat]
  · have ge : ¬fork a.era < .glamsterdam := by
      have : a.era = .gloas := by cases he : a.era <;> simp_all
      rw [this]; decide
    simp only [dite_eq_right ge,ite_eq_right h,decide_true]

theorem ref_eq_shape {m : Memory} {a : Args} (he : Entry m a) :
    ref m a = shape m a := by
  apply shape_eq m a (sidecar m a) (fun _ => commitments m a)
  · change (UInt64.ofNat (index m a)).toNat = index m a
    exact UInt64.toNat_ofNat_of_lt' (GetBlobParameters.u64At_lt m (a.sidecar + 8))
  · simp only [sidecar,entries,Array.size_replicate,Nat.min_eq_left he.cellsBound]
  · simp only [sidecar,entries,Array.size_replicate,Nat.min_eq_left he.proofsBound]
  · unfold EthLib.Consensus.DataColumnSidecar.commitments
    split <;> simp only [sidecar,commitments,entries,Array.size_replicate,Nat.min_eq_left he.commitsBound]
  · intro _; rfl

def spec : Spec Args where
  name := "lantern_verify_data_column_sidecar"
  entry := Entry
  readable := readable
  writable := fun _ a => Within a.out 8
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := fun m a code f => code = Status.OK ∧ HoldsU64 f a.out (ref m a).toNat
  sufficient _ _ := True
  secret _ _ _ := False
  callees := ["lantern_get_blob_parameters"]
  effects _ _ _ effs := effs = []
  stackBound isa _ a := if a.era = .fulu then (if isa = .x86_64 then 72 else 128)
    else GetBlobParameters.stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status f _ _ ok
  exact fun small => (by decide : Status.OK ≠ Status.BUFFER_TOO_SMALL) (ok.1.symm.trans small)








end Lantern.Reference.VerifyDataColumnSidecar
