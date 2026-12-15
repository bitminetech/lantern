import EthLib.Consensus.Containers.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenRootRoom

namespace Lantern.Reference.UpgradeEmptyHeader

open Lantern.Models Lantern.Contract EthLib.Base

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

structure Args where
  preset : Preset
  header : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.header]
abbrev dst (a : Args) := a.header

structure Entry (_ : Memory) (a : Args) : Prop where
  outFits : Fits a.header 560
  dstAligned : a.header % 8 = 0

def Writable (a : Args) (q : Address) := Within a.header 560 q

def toEthLibPreset : Preset → EthLib.Consensus.Preset
  | .mainnet => EthLib.Consensus.Preset.mainnet
  | .minimal => EthLib.Consensus.Preset.minimal

/-- The upgrade uses the empty Bellatrix header. The four padding bytes
after prevRandao align blockNumber. The empty extra_data part has its
offset and count at 448 and 456, and occupies no bytes after the roots. -/
def ref (a : Args) : Array UInt8 :=
  let h := EthLib.Consensus.ExecutionPayloadHeader.empty (toEthLibPreset a.preset) .bellatrix
  let le (v : Nat) := (ByteOrder.toLE 8 v).toArray
  le (560 + h.extraData.1.size) ++ h.parentHash.toArray ++ h.feeRecipient.toArray ++
    h.stateRoot.toArray ++ h.receiptsRoot.toArray ++ h.logsBloom.toArray ++
    h.prevRandao.toArray ++ #[0,0,0,0] ++ le h.blockNumber.toNat ++ le h.gasLimit.toNat ++
    le h.gasUsed.toNat ++ le h.timestamp.toNat ++ le 560 ++ le h.extraData.1.size ++
    (ByteOrder.toLE 32 h.baseFeePerGas.toNat).toArray ++ h.blockHash.toArray ++
    h.transactionsRoot.toArray ++ h.extraData.1

def field (j : Nat) : Nat := if j = 0 ∨ j = 56 then 560 else 0

theorem field_lt (j : Nat) : field j < 2^64 := by unfold field; split <;> decide

theorem layout (a : Args) : (ref a).size = 560 ∧
    ∀ j : Fin 70, ByteOrder.ofLE (Vector.ofFn (n := 8) fun i => (ref a)[j.val*8+i.val]!) = field j.val := by
  rcases a with ⟨p,x⟩
  cases p <;> simp only [ref,toEthLibPreset] <;> decide +kernel

def result (_ : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ (ref a).size = 560 ∧ ∀ j : Fin 70,
    HoldsU64 m' (dst a+j.val*8) (ByteOrder.ofLE (Vector.ofFn (n := 8) fun i => (ref a)[j.val*8+i.val]!))

def spec : Spec Args where
  name := "lantern_upgrade_empty_header"
  entry := Entry
  readable := fun _ _ _ => False
  writable := fun _ a x => Writable a x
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


variable {a : Args} {m m' m'' : Memory}

theorem Entry.wordFits (h : Entry m a) {d : Nat} (hd : d+8 ≤ 560) : Fits (dst a+d) 8 := by
  unfold dst
  have := h.outFits
  unfold Fits at *
  omega

theorem offsetWrite {q : Address} {d : Nat} (hd : d+8 ≤ 560) (hq : Within (dst a+d) 8 q) :
    Writable a q := by
  unfold Writable Within dst at *
  omega

structure Copied (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (field j)

theorem initial (a : Args) (eq : ∀ p, m' p = m p) : Copied m a 0 m' :=
  ⟨fun p _ => eq p,by intro j hj;omega⟩

theorem Copied.next {n : Nat} (hc : Copied m a n m') (he : Entry m a) (hn : n < 70)
    (store : HoldsU64 m'' (dst a+n*8) (field n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
    Copied m a (n+1) m'' := by
  constructor
  · intro q h
    exact (outside q (fun hw => h (offsetWrite (by omega) hw))).trans (hc.frame q h)
  intro j hj
  by_cases e : j = n
  · subst j; exact store
  have h := hc.words j (by omega)
  refine ⟨h.1,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.2⟩
  intro i hi
  apply outside
  have := he.outFits
  unfold Within Fits dst at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Copied.finish (hc : Copied m a 70 m') :
    result m a Status.OK m' ∧ (∀ q, ¬Writable a q → m' q = m q) := by
  refine ⟨⟨rfl,(layout a).1,?_⟩,hc.frame⟩
  intro j
  rw [(layout a).2 j]
  exact hc.words j.val j.isLt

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

end Lantern.Reference.UpgradeEmptyHeader
