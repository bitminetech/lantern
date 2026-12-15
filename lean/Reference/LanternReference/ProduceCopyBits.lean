import LanternReference.ProduceAttBits
import EthLib.Serialization.Ssz.Codec.Deserialize
import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.ProduceCopyBits

open Lantern.Models Lantern.Contract

open EthLib.Serialization.Ssz

structure Args where
  preset : Preset
  aggregate : Nat
  bits : Nat
  cursor : Nat
  size : Nat
  pos : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.aggregate,a.bits,a.cursor]
def src (a : Args) := a.aggregate+152
def total (a : Args) := a.pos+a.size
def span (a : Args) := (total a+7)/8
def target (a : Args) (i : Nat) := a.bits+(a.pos+i)/8
def limit (p : Preset) := (ProduceAttBits.toEthLibPreset p).MAX_VALIDATORS_PER_COMMITTEE.toNat
def capacityBits (p : Preset) :=
  56 + (ProduceAttBits.toEthLibPreset p).MAX_COMMITTEES_PER_SLOT.toNat * limit p

structure Entry (m : Memory) (a : Args) : Prop where
  aggAligned : a.aggregate % 8 = 0
  bitsAligned : a.bits % 8 = 0
  cursorAligned : a.cursor % 8 = 0
  aggFit : Fits a.aggregate 504
  bitsFit : Fits a.bits (span a)
  cursorFit : Fits a.cursor 8
  apart : Apart a.aggregate 504 a.bits (span a)
  apartCursor : Apart a.aggregate 504 a.cursor 8
  separate : Apart a.bits (span a) a.cursor 8
  sizeEq : u64At m (a.aggregate+136) = a.size
  posEq : u64At m a.cursor = a.pos
  sizeOk : a.size ≤ limit a.preset
  totalOk : total a ≤ capacityBits a.preset

def Readable (a : Args) (p : Address) :=
  Within a.aggregate 504 p ∨ Within a.bits (span a) p ∨ Within a.cursor 8 p

def Writable (a : Args) (p : Address) := Within a.cursor 8 p ∨ Within a.bits (span a) p

def packed (b : Nat → BitVec 8) (k : Nat) : ByteArray := ⟨Array.ofFn (fun i : Fin k => UInt8.ofBitVec (b i.val))⟩

def sourceBytes (m : Memory) (a : Args) := packed (fun i => m (addr (src a+i))) 256

def atBit (f : Memory) (a : Args) (j : Nat) := (f (addr (a.bits+j/8))).getLsbD (j%8)

/-- The EIP-7549 aggregate contributes its declared SSZ bits in order.
The same rule handles the single-committee case before Electra. -/
def mergeBit (prior : Bool) (source : Array Bool) (pos size j : Nat) : Bool :=
  prior || (if pos ≤ j ∧ j < pos+size then source[j-pos]?.getD false else false)

def merged (m : Memory) (a : Args) (pos size j : Nat) : Bool :=
  mergeBit (atBit m a j) (unpackBits (sourceBytes m a) size) pos size j

def ref (m : Memory) (a : Args) (f : Memory) :=
  let size := SeenSize.ethRead m (a.aggregate+136) 8
  let pos := SeenSize.ethRead m a.cursor 8
  HoldsU64 f a.cursor (pos+size) ∧
  (∀ j < ((pos+size+7)/8)*8, atBit f a j = merged m a pos size j) ∧
  ∀ p, ¬(Within a.cursor 8 p ∨ Within a.bits ((pos+size+7)/8) p) → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_produce_copy_bits"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ => Writable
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
  change result m a status m' at h
  rw [h.1]
  decide

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂




variable {a : Args} {m f g : Memory}



theorem bounds (he : Entry m a) :
    a.aggregate+504 ≤ 2^64 ∧ a.bits+span a ≤ 2^64 ∧ a.cursor+8 ≤ 2^64 ∧
    a.size ≤ 2048 ∧ a.pos+a.size ≤ 131128 ∧ total a ≤ 131128 ∧
    a.pos+a.size ≤ span a * 8 ∧ span a ≤ 16391 ∧ src a+256 ≤ 2^64 := by
  have h1 := Nat.le_trans he.sizeOk (show limit a.preset ≤ 2048 by cases a.preset <;> decide)
  have h2 := Nat.le_trans he.totalOk (show capacityBits a.preset ≤ 131128 by cases a.preset <;> decide)
  have := he.aggFit
  have := he.bitsFit
  have := he.cursorFit
  unfold Fits span total src at *
  omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)

set_option maxRecDepth 4096 in
theorem byte (x : BitVec 8) (k : Nat) (hk : k < 8) :
    (UInt8.ofBitVec x >>> UInt8.ofNat k &&& 1 == 1) = x.getLsbD k := by
  have e : ∀ b : BitVec 8, ∀ j : Fin 8, (UInt8.ofBitVec b >>> UInt8.ofNat j.val &&& 1 == 1) = b.getLsbD j.val := by decide
  exact e x ⟨k,hk⟩
private theorem packedBit (b : Nat → BitVec 8) (i n : Nat) (hi : i < n) (k : Nat) (hn : n ≤ k*8) :
    (unpackBits (packed b k) n)[i]? = some ((b (i/8)).getLsbD (i%8)) := by
  simp [unpackBits,hi]
  have hb : i/8 < (packed b k).size := by simp [packed,ByteArray.size];omega
  rw [getElem?_pos (packed b k) (i/8) hb]
  simp [packed,ByteArray.getElem_eq_getElem_data]
  exact byte _ _ (by omega)

theorem sourceBit (he : Entry m a) {i : Nat} (hi : i < a.size) :
    (unpackBits (sourceBytes m a) a.size)[i]?.getD false =
      (m (addr (src a+i/8))).getLsbD (i%8) := by
  unfold sourceBytes
  rw [packedBit _ _ _ hi 256 (by have := bounds he;omega)]
  rfl

def combine (x y : BitVec 8) (pos i : Nat) : BitVec 8 :=
  y ||| (((x >>> (i%8)) &&& 1) <<< ((pos+i)%8))

theorem combine_bit (x y : BitVec 8) (pos i j : Nat) :
    (combine x y pos i).getLsbD (j%8) =
      (y.getLsbD (j%8) || (if j%8 = (pos+i)%8 then x.getLsbD (i%8) else false)) := by
  rw [combine,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight,show (1 : BitVec 8) = 1#8 from rfl,BitVec.getLsbD_one]
  by_cases h : j%8 = (pos+i)%8
  · simp [h,Nat.mod_lt _ (by decide : 0 < 8)]
  by_cases lt : j%8 < (pos+i)%8
  · simp [h,lt]
  · simp [h,show j%8-(pos+i)%8 ≠ 0 by omega]


def expected (m : Memory) (a : Args) (n j : Nat) :=
  atBit m a j || (if a.pos ≤ j ∧ j < a.pos+n then
    (unpackBits (sourceBytes m a) a.size)[j-a.pos]?.getD false else false)

structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ p, ¬Within a.bits (span a) p → f p = m p
  correct : ∀ j < span a * 8, atBit f a j = expected m a n j

theorem start : Progress m a m 0 := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro j hj
  unfold expected;rw [ite_eq_right (by omega)];simp

theorem sourceIn (he : Entry m a) {i : Nat} (hi : i < a.size) :
    Within a.aggregate 504 (addr (src a+i/8)) := by
  have := bounds he
  rw [src,Nat.add_assoc]
  exact inRange (by omega) (by omega)

theorem targetIn (he : Entry m a) {i : Nat} (hi : i < a.size) :
    Within a.bits (span a) (addr (target a i)) := by
  have := bounds he
  exact inRange (by omega) (by omega)

theorem readByte (he : Entry m a) {i : Nat} (h : Progress m a f i) (hi : i < a.size) :
    f (addr (src a+i/8)) = m (addr (src a+i/8)) := by
  have ha := sourceIn he hi
  have hb := he.apart
  apply h.frame
  unfold Within Apart at *
  omega

theorem advance (he : Entry m a) {i : Nat} (h : Progress m a f i) (hi : i < a.size)
    (write : g (addr (target a i)) =
      combine (f (addr (src a+i/8))) (f (addr (target a i))) a.pos i)
    (outside : ∀ p, p ≠ addr (target a i) → g p = f p) :
    Progress m a g (i+1) := by
  have bound := bounds he
  constructor
  · intro p hp
    rw [outside p (by intro eq;rw [eq] at hp;exact hp (targetIn he hi)), h.frame p hp]
  intro j hj
  have step : atBit g a j = (atBit f a j ||
      (if j = a.pos+i then (m (addr (src a+i/8))).getLsbD (i%8) else false)) := by
    unfold atBit
    by_cases same : j/8 = (a.pos+i)/8
    · rw [same,← show target a i = a.bits+(a.pos+i)/8 from rfl,write,combine_bit,readByte he h hi]
      simp only [show (j%8 = (a.pos+i)%8) = (j = a.pos+i) by apply propext;omega]
    · have ne : addr (a.bits+j/8) ≠ addr (target a i) := by
        unfold target addr
        intro eq
        have t := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.bits+j/8 < 2^64),
          Nat.mod_eq_of_lt (by omega : a.bits+(a.pos+i)/8 < 2^64)] at t
        omega
      rw [outside _ ne,ite_eq_right (by omega)]
      simp
  rw [step,h.correct j hj,← sourceBit he hi]
  unfold expected
  by_cases eq : j = a.pos+i
  · subst j
    simp [show a.pos+i < a.pos+(i+1) by omega]
  · rw [ite_eq_right eq]
    simp only [show (a.pos ≤ j ∧ j < a.pos+(i+1)) = (a.pos ≤ j ∧ j < a.pos+i) by apply propext;omega]
    simp

set_option maxHeartbeats 900000 in
theorem after (he : Entry m a) (h : Progress m a f a.size)
    (w : Write f a.cursor (total a) g) : Post m a 0 g := by
  have frame (p : Address) (hp : ¬Writable a p) : g p = m p := by
    rw [w.frame p (fun hw => hp (.inl hw)),h.frame p (fun hw => hp (.inr hw))]
  refine ⟨⟨rfl,?_⟩,frame⟩
  unfold ref
  have hs := he.sizeEq
  have hv := he.posEq
  unfold u64At at hs hv
  simp only [SeenSize.ethRead_eq,hs,hv]
  refine ⟨w.holds,?_,frame⟩
  intro j hj
  change j < span a * 8 at hj
  change atBit g a j = expected m a a.size j
  rw [← h.correct j hj]
  have hb := he.bitsFit
  unfold Fits at hb
  have hp := inRange hb (show j/8 < span a by omega)
  have sep := he.separate
  unfold atBit
  rw [w.frame _ (by unfold Within Apart at *;omega)]

theorem octetIndex {n : Nat} (hn : n < 2^64) : addr n >>> (3 : Nat) = addr (n/8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,
    Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n/8 < 2^64)]

theorem bitIndex {n : Nat} (hn : n < 2^64) : addr n &&& 7 = addr (n%8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,
    show (7 : BitVec 64).toNat = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n%8 < 2^64)]

theorem indexNat (i : Nat) : (addr (i%8)).toNat % 64 = i%8 := by
  rw [BitVec.toNat_ofNat];omega

def placedBit (x : BitVec 8) (pos i : Nat) : BitVec 64 :=
  ((x.zeroExtend 64 >>> (i%8)) &&& 1) <<< ((pos+i)%8)

theorem joined (x y : BitVec 8) (pos i : Nat) :
    (placedBit x pos i ||| y.zeroExtend 64).setWidth 8 = combine x y pos i := by
  rw [BitVec.or_comm]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [placedBit,combine,BitVec.getLsbD_setWidth,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,
    show (1 : BitVec 64) = 1#64 from rfl, show (1 : BitVec 8) = 1#8 from rfl,
    BitVec.getLsbD_one]
  have hs : i%8+(j-(pos+i)%8) < 64 := by omega
  simp [hj,show j < 64 by omega,hs]

end Lantern.Reference.ProduceCopyBits
