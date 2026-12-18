import EthLib.Consensus.Containers.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenRootRoom

namespace Lantern.Reference.UpgradeHeader

open Lantern.Models Lantern.Contract EthLib.Base

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-- The two header upgrades with an explicit previous header. -/
inductive Stage where
  | capella
  | deneb
  deriving DecidableEq, Repr

abbrev Stage.source : Stage → EthLib.Base.Fork
  | .capella => .bellatrix
  | .deneb => .shapella

abbrev Stage.target : Stage → EthLib.Base.Fork
  | .capella => .shapella
  | .deneb => .dencun

def old : Stage → Nat
  | .capella => 560
  | .deneb => 592

def fixed : Stage → Nat
  | .capella => 592
  | .deneb => 608

def room (k : Stage) := fixed k + 32
abbrev oldWords : Stage → Nat
  | .capella => 70
  | .deneb => 74

abbrev fixedWords : Stage → Nat
  | .capella => 74
  | .deneb => 76

def slots : Stage → Nat
  | .capella => 78
  | .deneb => 80

theorem slotRoom (k : Stage) : slots k * 8 = room k := by cases k <;> decide

structure Args where
  stage : Stage
  pre : Nat
  extra : Nat
  header : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.pre,a.extra,a.header]
abbrev dst (a : Args) := a.header

def count (m : Memory) (a : Args) := u64At m (a.pre+456)

structure Entry (m : Memory) (a : Args) : Prop where
  preFits : Fits a.pre (old a.stage)
  preAligned : a.pre % 8 = 0
  extraFits : Fits a.extra 32
  extraAligned : a.extra % 8 = 0
  outFits : Fits a.header (room a.stage)
  dstAligned : a.header % 8 = 0
  apartPre : Apart a.header (room a.stage) a.pre (old a.stage)
  apartExtra : Apart a.header (room a.stage) a.extra 32
  bound : count m a ≤ 32

def Readable (a : Args) (q : Address) := Within a.pre (old a.stage) q ∨ Within a.extra 32 q
def Writable (a : Args) (q : Address) := Within a.header (room a.stage) q

/-- Project the shared fields in Lantern order. The PartRef offset is
rebuilt separately because the destination has more fixed fields. -/
def shared {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (h : EthLib.Consensus.ExecutionPayloadHeader p f) : Array UInt8 :=
  let le (v : Nat) := (ByteOrder.toLE 8 v).toArray
  le 0 ++ h.parentHash.toArray ++ h.feeRecipient.toArray ++ h.stateRoot.toArray ++
    h.receiptsRoot.toArray ++ h.logsBloom.toArray ++ h.prevRandao.toArray ++ #[0,0,0,0] ++
    le h.blockNumber.toNat ++ le h.gasLimit.toNat ++ le h.gasUsed.toNat ++ le h.timestamp.toNat ++
    le 0 ++ le h.extraData.1.size ++ (ByteOrder.toLE 32 h.baseFeePerGas.toNat).toArray ++
    h.blockHash.toArray ++ h.transactionsRoot.toArray

def readWord (bytes : Array UInt8) (j : Nat) : Nat :=
  ByteOrder.ofLE (Vector.ofFn (n := 8) fun i => bytes[j*8+i.val]?.getD 0)

def extraWord {p : EthLib.Consensus.Preset} {f : EthLib.Base.Fork}
    (h : EthLib.Consensus.ExecutionPayloadHeader p f) (j : Nat) :=
  readWord h.extraData.1 j

def clean (x : Nat) := x % 2^32

def sourceWord (m : Memory) (a : Args) (j : Nat) : Nat :=
  let w := u64At m (a.pre+j*8)
  if j = 51 then clean w else w

/-- The caller borrows the previous header with its PartRef resolved.
Alignment padding, the previous physical offset and old size are immaterial. -/
structure Represents (m : Memory) (a : Args) {p : EthLib.Consensus.Preset}
    (h : EthLib.Consensus.ExecutionPayloadHeader p a.stage.source) : Prop where
  len : count m a = h.extraData.1.size
  body : ∀ j, 0 < j → j < 70 → j ≠ 56 → sourceWord m a j = readWord (shared h) j
  tail : ∀ j, j < 4 → u64At m (a.extra+j*8) = extraWord h j
  root : ∀ pf : .shapella ≤ a.stage.source, ∀ j, j < 4 →
    u64At m (a.pre+(70+j)*8) = readWord (h.withdrawalsRoot pf).toArray j

def encode {p : EthLib.Consensus.Preset} (k : Stage)
    (h : EthLib.Consensus.ExecutionPayloadHeader p k.target) (j : Nat) : Nat :=
  if j = 0 then fixed k + roundUp8 h.extraData.1.size
  else if j = 56 then fixed k
  else if j < 70 then readWord (shared h) j
  else if j < 74 then readWord (h.withdrawalsRoot (by cases k <;> decide)).toArray (j-70)
  else if gas : .dencun ≤ k.target ∧ j < 76 then
    if j = 74 then (h.blobGasUsed gas.1).toNat else (h.excessBlobGas gas.1).toNat
  else extraWord h (j-fixedWords k)

def field (m : Memory) (a : Args) (j : Nat) : Nat :=
  if j = 0 then fixed a.stage + roundUp8 (count m a)
  else if j = 56 then fixed a.stage
  else if j < oldWords a.stage then sourceWord m a j
  else if j < fixedWords a.stage then 0
  else u64At m (a.extra+(j-fixedWords a.stage)*8)

theorem upgrade {m : Memory} {a : Args} {p : EthLib.Consensus.Preset}
    (h : EthLib.Consensus.ExecutionPayloadHeader p a.stage.source)
    (rep : Represents m a h) (j : Nat) (hj : j < slots a.stage) :
    field m a j = encode a.stage (h.upgrade a.stage.target) j := by
  unfold field encode
  by_cases hz : j = 0
  · rw [ite_eq_left hz,ite_eq_left hz,rep.len];rfl
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases ho : j = 56
  · rw [ite_eq_left ho,ite_eq_left ho]
  rw [ite_eq_right ho,ite_eq_right ho]
  by_cases small : j < 70
  · have hlt : j < oldWords a.stage := by cases a.stage <;> simp [oldWords] <;> omega
    rw [ite_eq_left hlt,ite_eq_left small,rep.body j (by omega) small ho]
    rfl
  rw [ite_eq_right small]
  rcases a with ⟨k,pre,extra,out⟩
  cases k <;> simp only [oldWords,fixedWords,Stage.target]
  · change j < 78 at hj
    simp only [small,ite_false]
    by_cases lo : j < 74
    · simp only [lo,ite_true]
      have z : ∀ n : Fin 4, readWord (Vector.replicate 32 (0 : UInt8)).toArray n.val = 0 := by decide +kernel
      exact (z ⟨j-70,by omega⟩).symm
    simp only [lo,ite_false]
    split
    · rename_i bad
      exact False.elim ((by decide : ¬ EthLib.Base.Fork.dencun ≤ .shapella) bad.1)
    exact rep.tail (j-74) (by omega)
  · change j < 80 at hj
    by_cases lo : j < 74
    · simp only [lo,ite_true]
      have r := rep.root (by change EthLib.Base.Fork.shapella ≤ .shapella;decide) (j-70) (by omega)
      rw [show 70+(j-70) = j from by omega] at r
      unfold sourceWord
      rw [ite_eq_right (by omega : j ≠ 51)]
      exact r
    simp only [lo,ite_false]
    by_cases g : j < 76
    · simp only [g,ite_true]
      split
      · split <;> rfl
      · rename_i bad
        exact False.elim (bad ⟨by change EthLib.Base.Fork.dencun ≤ .dencun;decide,trivial⟩)
    simp only [g,ite_false]
    split
    · rename_i impossible; exact impossible.2.elim
    exact rep.tail (j-76) (by omega)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧
  (∀ j, j < slots a.stage → HoldsU64 m' (dst a+j*8) (field m a j)) ∧
  ∀ (p : EthLib.Consensus.Preset) (h : EthLib.Consensus.ExecutionPayloadHeader p a.stage.source),
    Represents m a h → ∀ j, j < slots a.stage →
    HoldsU64 m' (dst a+j*8) (encode a.stage (h.upgrade a.stage.target) j)

def spec : Spec Args where
  name := "lantern_upgrade_header"
  entry := Entry
  readable := fun _ a => Readable a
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

theorem Entry.wordFits (h : Entry m a) {d : Nat} (hd : d+8 ≤ room a.stage) : Fits (dst a+d) 8 := by
  unfold dst
  have := h.outFits
  unfold Fits at *
  omega

theorem offsetWrite {q : Address} {d : Nat} (hd : d+8 ≤ room a.stage) (hq : Within (dst a+d) 8 q) :
    Writable a q := by
  unfold Writable Within dst at *
  omega

structure Copied (m : Memory) (a : Args) (n : Nat) (mem : Memory) : Prop where
  frame : ∀ p, ¬Writable a p → mem p = m p
  words : ∀ j, j < n → HoldsU64 mem (dst a+j*8) (field m a j)

theorem initial (a : Args) (eq : ∀ p, m' p = m p) : Copied m a 0 m' :=
  ⟨fun p _ => eq p,by intro j hj;omega⟩

theorem Copied.next {n : Nat} (hc : Copied m a n m') (he : Entry m a) (hn : n < slots a.stage)
    (store : HoldsU64 m'' (dst a+n*8) (field m a n))
    (outside : ∀ q, ¬Within (dst a+n*8) 8 q → m'' q = m' q) :
    Copied m a (n+1) m'' := by
  have size := slotRoom a.stage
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

theorem Copied.finish (hc : Copied m a (slots a.stage) m') :
    result m a Status.OK m' ∧ (∀ q, ¬Writable a q → m' q = m q) := by
  refine ⟨⟨rfl,hc.words,?_⟩,hc.frame⟩
  intro p h rep j hj
  rw [← upgrade h rep j hj]
  exact hc.words _ hj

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

end Lantern.Reference.UpgradeHeader
