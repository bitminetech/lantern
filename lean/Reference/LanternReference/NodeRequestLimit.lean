import EthLib.Consensus.DataAvailability.Column
import EthLib.Consensus.Config
import EthLib.Consensus.Preset
import LanternReference.SeenRootRoom

namespace Lantern.Reference.NodeRequestLimit

open Lantern.Models Lantern.Contract EthLib.Base

abbrev viewBytes : Nat := 8

/-- A pointer to Node.stream_bytes and a separate destination for the count. -/
structure Args where
  preset : Preset
  view : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) : List Nat := [a.view, a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  viewFit : Fits a.view viewBytes
  outAligned : a.out % 8 = 0
  outFits : Fits a.out 8
  outView : Apart a.out 8 a.view viewBytes
  header : 88 ≤ u64At m a.view
  aligned : u64At m a.view % 8 = 0

def config : Preset → EthLib.Consensus.Config
  | .mainnet => EthLib.Consensus.Config.mainnet
  | .minimal => EthLib.Consensus.Config.minimal

inductive Kind where
  | payloads
  | columns
  deriving DecidableEq, Repr

def params : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

def bound (p : Preset) : Kind → UInt64
  | .payloads => (config p).MAX_REQUEST_PAYLOADS
  | .columns => EthLib.Consensus.computeMaxRequestDataColumnSidecars (params p) (config p)

def limit : Kind → Nat
  | .payloads => 128
  | .columns => 16384

theorem limit_exact (p : Preset) (k : Kind) : (bound p k).toNat = limit k := by
  cases p <;> cases k <;> rfl

theorem limit_fits (k : Kind) : limit k < 2 ^ 64 := by cases k <;> decide

variable (k : Kind)

/-- NodeStream stores u64 buffer IDs after its 88-byte fixed header. -/
def room (k : Kind) (stride : Nat) : Nat := min (limit k) ((stride - 88) / 8)

theorem room_maximal {stride n : Nat} (h : 88 ≤ stride) :
    n ≤ room k stride ↔ n ≤ limit k ∧ 88 + 8 * n ≤ stride := by
  unfold room
  omega

theorem roomLimit (stride : Nat) : room k stride < 2^64 := by have := limit_fits k; unfold room; omega

abbrev readWord := SeenRootRoom.readWord

def checkedRoom (k : Kind) (p : Preset) (stride : UInt64) : Except ArithError UInt64 := do
  let bytes ← Uint64.subChecked stride 88
  let capacity ← Uint64.divChecked bytes 8
  let bound := bound p k
  return if bound ≤ capacity then bound else capacity

def ref (m : Memory) (a : Args) := checkedRoom k a.preset (readWord m a.view)

theorem checkedRoom_ok (p : Preset) (stride : UInt64) (h : 88 ≤ stride.toNat) :
    checkedRoom k p stride = .ok (UInt64.ofNat (room k stride.toNat)) := by
  have ordered : (88 : UInt64) ≤ stride := UInt64.le_iff_toNat_le.mpr h
  have hd := UInt64.toNat_sub_of_le _ _ ordered
  have hn : ((stride - 88) / 8).toNat = (stride.toNat - 88) / 8 := by
    rw [UInt64.toNat_div, hd]; rfl
  have cap : (if bound p k ≤ (stride - 88) / 8 then bound p k else (stride - 88) / 8) = UInt64.ofNat (room k stride.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat_of_lt' (roomLimit k _), room]
    split <;> rename_i hh <;> simp only [UInt64.le_iff_toNat_le, hn, limit_exact] at hh ⊢ <;> omega
  unfold checkedRoom
  simp [Uint64.subChecked, Uint64.divChecked, ordered, Bind.bind, Except.bind, cap]
  rfl

theorem ref_ok {m : Memory} {a : Args} (h : Entry m a) :
    ref k m a = .ok (UInt64.ofNat (room k (u64At m a.view))) := by
  unfold ref readWord
  rw [checkedRoom_ok, SeenRootRoom.readWord_nat]
  rw [SeenRootRoom.readWord_nat]
  exact h.header

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ref k m a = .ok (readWord m' a.out)

theorem result_iff {m : Memory} {a : Args} {status : Nat} {m' : Memory} (h : Entry m a) :
    result k m a status m' ↔ status = Status.OK ∧ HoldsU64 m' a.out (room k (u64At m a.view)) := by
  have hu := roomLimit k (u64At m a.view)
  rw [result, ref_ok k h]
  simp only [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.toNat_ofNat_of_lt' hu,
    readWord, SeenRootRoom.readWord_nat, HoldsU64, hu, true_and, eq_comm]

theorem capacity_bv (stride : BitVec 64) (h : 88 ≤ stride.toNat) :
    ((stride - 88) >>> 3).toNat = (stride.toNat - 88) / 8 := by
  have le : (88 : BitVec 64) ≤ stride := BitVec.le_def.mpr h
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_sub_of_le le]
  rfl

theorem room_bv (stride : BitVec 64) (h : 88 ≤ stride.toNat) :
    (if (addr (limit k)) ≤ (stride - 88) >>> 3 then addr (limit k) else (stride - 88) >>> 3).toNat = room k stride.toNat := by
  unfold room
  have hv : (addr (limit k)).toNat = limit k := by cases k <;> rfl
  split <;> rename_i hh <;> simp only [BitVec.le_def, capacity_bv stride h, hv] at hh ⊢ <;> omega

def spec : Spec Args where
  name := match k with
    | .payloads => "lantern_node_max_payloads"
    | .columns => "lantern_node_max_columns"
  entry := Entry
  readable := fun _ a x => Within a.view viewBytes x
  writable := fun _ a x => Within a.out 8 x
  state := fun _ _ _ => False
  resourceFootprint := fun _ _ _ => False
  result := result k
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

end Lantern.Reference.NodeRequestLimit
