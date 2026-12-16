import LanternReference.GetSeed
import LanternReference.RootLookup
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.SeenAddBlock

open Lantern.Models Lantern.Contract

set_option maxHeartbeats 350000

/-- The extent and partition bounds describe the caller's allocation. -/
structure Args where
  preset : Preset
  seen : Nat
  root : Nat
  payload : Nat
  slot : Nat
  extent : Nat
  blocks : Nat
  count : Nat
  roots : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.seen,a.root,a.payload,a.slot]
def table (a : Args) := a.seen + a.blocks
def capacity (a : Args) := (a.roots - a.blocks) / 48
def countPtr (a : Args) := a.seen + 48
def row (a : Args) (i : Nat) := table a + i * 48
def args (a : Args) (q p : Nat) : RootLookup.Args :=
  ⟨a.preset,table a,q,p,a.count,48⟩

structure Entry (m : Memory) (a : Args) : Prop where
  fixed : 112 ≤ a.blocks
  blocksAligned : a.blocks % 8 = 0
  rootsAligned : a.roots % 8 = 0
  room : a.blocks + a.count*48 ≤ a.roots
  endBound : a.roots ≤ a.extent
  seenFit : Fits a.seen a.extent
  seenAligned : a.seen % 8 = 0
  rootFit : Fits a.root 32
  rootAligned : a.root % 8 = 0
  payloadFit : Fits a.payload 8
  payloadAligned : a.payload % 8 = 0
  slotFit : Fits a.slot 8
  slotAligned : a.slot % 8 = 0
  separateRoot : Apart a.seen a.extent a.root 32
  separatePayload : Apart a.seen a.extent a.payload 8
  separateSlot : Apart a.seen a.extent a.slot 8
  blocksEq : u64At m (a.seen+40) = a.blocks
  countEq : u64At m (countPtr a) = a.count
  rootsEq : u64At m (a.seen+96) = a.roots

def Readable (a : Args) (p : Address) :=
  Within a.seen a.extent p ∨ Within a.root 32 p ∨ Within a.payload 8 p ∨ Within a.slot 8 p

abbrev missing := RootLookup.missing

/-- RootLookup compares complete ETHLIB roots. The original input contains
only the root. The machine supplies count and stride in its stack copy. -/
def found (m : Memory) (a : Args) := RootLookup.ref m (args a a.root 0)

def sufficient (m : Memory) (a : Args) := found m a ≠ missing ∨ a.count < capacity a
instance (m : Memory) (a : Args) : Decidable (sufficient m a) := by unfold sufficient;infer_instance

def index (m : Memory) (a : Args) := if found m a = missing then a.count else found m a
def dest (m : Memory) (a : Args) := row a (index m a)

def Writable (m : Memory) (a : Args) (p : Address) :=
  sufficient m a ∧ (Within (dest m a + 32) 16 p ∨
    (found m a = missing ∧ (Within (countPtr a) 8 p ∨ Within (dest m a) 32 p)))

structure Block where
  root : EthLib.Consensus.Root
  payload : Nat
  slot : Nat

def ref (m : Memory) (a : Args) : Option (Nat × Block) :=
  if sufficient m a then
    some (dest m a,⟨ConsensusEquality.root m a.root, SeenSize.ethRead m a.payload 8,
      SeenSize.ethRead m a.slot 8⟩)
  else none

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) : Prop :=
  match ref m a with
  | none => status = Status.BUFFER_TOO_SMALL
  | some (p,b) => status = Status.OK ∧
      HoldsU64 f (countPtr a) (if found m a = missing then a.count+1 else a.count) ∧
      ConsensusEquality.root f p = b.root ∧ HoldsU64 f (p+32) b.payload ∧ HoldsU64 f (p+40) b.slot

def spec : Spec Args where
  name := "lantern_seen_add_block"
  entry := Entry
  readable := fun _ => Readable
  writable := Writable
  state := fun _ a => Within a.seen a.extent
  resourceFootprint := fun _ _ _ => False
  result := result
  sufficient := sufficient
  secret := fun _ _ _ => False
  callees := ["lantern_seen_find_block"]
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 120
    | _, _, _ => 112

theorem enough : spec.CapacityRulesOutTooSmall := by
  intro m a st f _ ok res
  change result m a st f at res
  change sufficient m a at ok
  simp only [result,ref,ite_eq_left ok] at res
  rw [res.1];decide

variable {m n : Memory} {a : Args} {q p i : Nat}

theorem Entry.range (h : Entry m a) : a.seen + a.roots ≤ 2^64 ∧
    table a + a.count*48 ≤ a.seen + a.roots ∧ 0 < table a ∧ a.count < missing := by
  have := h.fixed
  have := h.room
  have := h.endBound
  have fit := h.seenFit
  unfold Fits at fit
  unfold table missing RootLookup.missing
  omega

theorem Entry.tableFit (h : Entry m a) : Fits (table a) (a.count*48) := by
  have := h.range
  unfold Fits;omega

theorem Entry.tableAligned (h : Entry m a) : table a % 8 = 0 := by
  simp [table,Nat.add_mod,h.seenAligned,h.blocksAligned]

theorem Entry.seenWord (h : Entry m a) {d : Nat} (hd : d + 8 ≤ 112) : Fits (a.seen+d) 8 := by
  have := h.range;have := h.fixed;unfold table at *
  unfold Fits;omega

theorem Entry.rowFits (_h : Entry m a) (hi : i < capacity a) :
    row a i + 48 ≤ a.seen+a.roots := by
  unfold capacity at hi
  unfold row table;omega

theorem Entry.roomCount (h : Entry m a) : a.count ≤ capacity a := by
  have := h.room
  unfold capacity;omega

theorem searchHit (m : Memory) (b : RootLookup.Args) (k t bound : Nat) (le : t+k ≤ bound) :
    RootLookup.search m b t k = RootLookup.missing ∨
    (RootLookup.search m b t k < bound ∧ RootLookup.hit m b (RootLookup.search m b t k)) := by
  induction k generalizing t with
  | zero => exact .inl (RootLookup.empty ..)
  | succ k ih =>
    rw [RootLookup.more m b t k]
    split
    · rename_i ok;exact .inr ⟨by omega,ok⟩
    · exact ih (t+1) (by omega)

theorem foundSpec (m : Memory) (a : Args) : found m a = missing ∨
    (found m a < a.count ∧ ConsensusEquality.root m (row a (found m a)) = ConsensusEquality.root m a.root) := by
  let b := args a a.root 0
  have res := searchHit m b a.count 0 a.count (by omega)
  change found m a = missing ∨ (found m a < a.count ∧ RootLookup.hit m b (found m a)) at res
  rcases res with h|⟨lt,hit⟩
  · exact .inl h
  exact .inr ⟨lt,(RootLookup.key_eq m b (found m a)).mpr hit⟩

theorem Entry.foundLt (h : Entry m a) : found m a < 2^64 := by
  have := h.range
  have := foundSpec m a
  unfold missing RootLookup.missing at *
  omega

theorem Entry.destFits (h : Entry m a) (hs : sufficient m a) :
    table a ≤ dest m a ∧ dest m a + 48 ≤ a.seen + a.roots := by
  unfold dest row
  refine ⟨by omega,?_⟩
  apply h.rowFits
  have := h.roomCount
  have := foundSpec m a
  unfold index
  unfold sufficient at hs
  split <;> omega

/-- Interface between the stack copy and the caller's original arrays. -/
structure Prepared (m n : Memory) (a : Args) (q : Nat) : Prop where
  key : ∀ d, d+8 ≤ 32 → d % 8 = 0 → u64At n (q+d) = u64At m (a.root+d)
  rows : ∀ x, Within (table a) (a.count*48) x → n x = m x

theorem searchesAgree (b c : RootLookup.Args) (bound : Nat)
    (eq : ∀ t, t < bound → (RootLookup.hit n b t ↔ RootLookup.hit m c t))
    (k t : Nat) (le : t+k ≤ bound) :
    RootLookup.search n b t k = RootLookup.search m c t k := by
  induction k generalizing t with
  | zero => exact (RootLookup.empty ..).trans (RootLookup.empty ..).symm
  | succ k ih =>
    refine (RootLookup.more n b t k).trans (Eq.trans ?_ (RootLookup.more m c t k).symm)
    by_cases hx : RootLookup.hit n b t
    · rw [ite_eq_left hx,ite_eq_left ((eq t (by omega)).mp hx)]
    · rw [ite_eq_right hx,ite_eq_right (mt (eq t (by omega)).mpr hx)]
      exact ih (t+1) (by omega)

/-- The endpoint of an empty final partition may be one past the
address space. No load uses this wrapped pointer when the count is zero. -/
def lookupArgs (a : Args) (q p : Nat) : RootLookup.Args :=
  ⟨a.preset,(addr (table a)).toNat,q,p,a.count,48⟩

theorem Entry.nonempty (he : Entry m a) (ne : 0 < a.count) :
    (addr (table a)).toNat = table a := by
  have := he.tableFit
  unfold Fits at *
  exact Nat.mod_eq_of_lt (by omega)

theorem Entry.readTable (he : Entry m a) {x : Address}
    (hx : Within (addr (table a)).toNat (a.count*48) x) : Readable a x := by
  have lt : 0 < a.count := by unfold Within at hx;omega
  rw [he.nonempty lt] at hx
  have := he.room
  have := he.endBound
  left
  unfold Within table at *
  omega

theorem Prepared.hits (h : Prepared m n a q) (he : Entry m a) (p t : Nat) (lt : t < a.count) :
    RootLookup.hit n (lookupArgs a q p) t ↔ RootLookup.hit m (args a a.root 0) t := by
  let b := lookupArgs a q p
  let c := args a a.root 0
  have eq (t : Nat) (lt : t < a.count) : RootLookup.hit n b t ↔ RootLookup.hit m c t := by
    have data (d : Nat) (hd : d+8 ≤ 32) :
        u64At n (row a t+d) = u64At m (row a t+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply h.rows
      have fit := he.tableFit
      unfold Fits at fit
      unfold Within row
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    have zero := data 0 (by decide)
    have key := h.key 0 (by decide) (by decide)
    simp only [Nat.add_zero] at zero key
    simp only [RootLookup.hit, RootLookup.atIndex,b,lookupArgs,he.nonempty (by omega)]
    change (u64At n (row a t) = u64At n q ∧ u64At n (row a t+8) = u64At n (q+8) ∧
      u64At n (row a t+16) = u64At n (q+16) ∧ u64At n (row a t+24) = u64At n (q+24)) ↔
      (u64At m (row a t) = u64At m a.root ∧ u64At m (row a t+8) = u64At m (a.root+8) ∧
      u64At m (row a t+16) = u64At m (a.root+16) ∧ u64At m (row a t+24) = u64At m (a.root+24))
    rw [zero,key,data 8 (by decide),data 16 (by decide),data 24 (by decide),
      h.key 8 (by decide) (by decide),h.key 16 (by decide) (by decide),h.key 24 (by decide) (by decide)]
  exact eq t lt

theorem Prepared.same (h : Prepared m n a q) (he : Entry m a) (p : Nat) :
    RootLookup.ref n (lookupArgs a q p) = found m a :=
  searchesAgree _ _ a.count (h.hits he p) a.count 0 (by omega)

structure Query (m n : Memory) (a : Args) (q p : Nat) : Prop extends Prepared m n a q where
  aligned : q % 8 = 0
  fits : Fits q 48
  outAligned : p % 8 = 0
  outFits : Fits p 8
  apart : Apart p 8 q 48
  sep : ∀ x, Within p 8 x → ¬Readable a x
  count : u64At n (q+32) = a.count
  stride : u64At n (q+40) = 48

theorem Query.entry (h : Query m n a q p) (he : Entry m a) :
    RootLookup.Entry n (lookupArgs a q p) := by
  refine ⟨?_,?_,h.aligned,h.fits,h.outAligned,h.outFits,?_,h.apart,h.count,h.stride,
    by change 48 % 8 = 0;decide,fun _ => by change 32 ≤ 48;decide⟩
  · change (addr (table a)).toNat % 8 = 0
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    exact he.tableAligned
  · change Fits (addr (table a)).toNat (a.count*48)
    have := he.tableFit
    have le := Nat.mod_le (table a) (2^64)
    unfold Fits at *
    rw [BitVec.toNat_ofNat]
    omega
  · change Apart p 8 (addr (table a)).toNat (a.count*48)
    have pos := h.outFits
    have := he.tableFit
    unfold Fits at *
    by_cases empty : a.count = 0
    · rw [empty,Nat.zero_mul]
      by_cases endEq : table a = 2^64
      · rw [endEq,BitVec.toNat_ofNat,Nat.mod_self];right;omega
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      by_cases le : p+8 ≤ table a
      · exact .inl le
      right
      apply Classical.byContradiction;intro hn
      exact h.sep (addr p) (by unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
        (.inl (by
          have := he.fixed;have := he.room;have := he.endBound
          unfold Within table at *
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
          omega))
    have ne := he.nonempty (by omega)
    unfold Apart
    apply Classical.byContradiction;intro hn
    let x := max p (addr (table a)).toNat
    have lt : x < 2^64 := by unfold x;omega
    refine h.sep (addr x) ?_ (he.readTable ?_)
    all_goals unfold Within;rw [show (addr x).toNat = x from Nat.mod_eq_of_lt lt];unfold x;omega

theorem eqBytes {b c : Nat} (eq : u64At m b = u64At n c) (j : Nat) (hj : j < 8) :
    m (addr (b+j)) = n (addr (c+j)) := by
  have h := GetSeed.byteAt_eq_readLE_shift m b 8 j hj
  unfold u64At at eq
  rw [eq,GetSeed.byteAt_eq_readLE_shift n c 8 j hj] at h
  exact congrArg UInt8.toBitVec h.symm

theorem rootEqOfWords {b c : Nat} (h : ∀ d, d+8 ≤ 32 → d%8 = 0 →
    u64At m (b+d) = u64At n (c+d)) :
    ConsensusEquality.root m b = ConsensusEquality.root n c := by
  apply Vector.ext
  intro i hi
  simp only [ConsensusEquality.root,Vector.getElem_ofFn]
  have eq := eqBytes (h (8*(i/8)) (by omega) (by omega)) (i%8) (by omega)
  rw [Nat.add_assoc,Nat.add_assoc,Nat.div_add_mod] at eq
  exact congrArg UInt8.ofBitVec eq

theorem Query.agree {f g : Memory} (h : Query m f a q p) (k : Query n g a q p)
    (he : Entry m a) (pub : ∀ x, Readable a x → m x = n x)
    (x : Address) (rd : RootLookup.Readable (lookupArgs a q p) x) : f x = g x := by
  rcases rd with ht | hq
  · change Within (addr (table a)).toNat (a.count*48) x at ht
    have hr := he.readTable ht
    have ne : 0 < a.count := by unfold Within at ht;omega
    rw [he.nonempty ne] at ht
    rw [h.rows x ht,k.rows x ht,pub x hr]
  · change Within q 48 x at hq
    have words (d : Nat) (hd : d+8 ≤ 48) (ha : d%8 = 0) :
        u64At f (q+d) = u64At g (q+d) := by
      by_cases small : d+8 ≤ 32
      · rw [h.key d small ha,k.key d small ha]
        apply GetMaxPayloadGasLimit.u64At_congr
        intro j hj
        apply pub
        right;left
        have fit := he.rootFit
        unfold Fits at fit
        unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        omega
      rcases (show d = 32 ∨ d = 40 by omega) with rfl | rfl
      · exact h.count.trans k.count.symm
      · exact h.stride.trans k.stride.symm
    unfold Within at hq
    let d := x.toNat - q
    have := eqBytes (words (8*(d/8)) (by unfold d;omega) (by omega)) (d%8) (by omega)
    rw [Nat.add_assoc,Nat.div_add_mod,show q+d = x.toNat by unfold d;omega,
      addr,BitVec.ofNat_toNat,BitVec.setWidth_eq] at this
    exact this

theorem foundAgree (he : Entry m a) (he' : Entry n a) (pub : ∀ x, Readable a x → m x = n x) :
    found m a = found n a := by
  have eq : Prepared n m a a.root := by
    constructor
    · intro d hd _
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply pub
      right;left
      have fit := he.rootFit
      unfold Fits at fit
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · intro x hx
      apply pub
      have ne : 0 < a.count := by unfold Within at hx;omega
      exact he.readTable (by rw [he.nonempty ne];exact hx)
  have ident : Prepared m m a a.root := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  have hits (i : Nat) (lt : i < a.count) : RootLookup.hit m (args a a.root 0) i ↔
      RootLookup.hit n (args a a.root 0) i :=
    (ident.hits he 0 i lt).symm.trans (eq.hits he' 0 i lt)
  exact searchesAgree _ _ a.count hits a.count 0 (by omega)

theorem Query.argFit (h : Query m n a q p) :
    ∀ x ∈ RootLookup.argsList (lookupArgs a q p), x < 2^64 := by
  intro x hx
  have fq := h.fits
  have fp := h.outFits
  unfold Fits at *
  change x ∈ [(addr (table a)).toNat,q,p] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact BitVec.isLt _
  all_goals omega

theorem Query.make (h : Entry m a) (stack : Address → Prop)
    (fq : Fits q 48) (aq : q%8 = 0) (fp : Fits p 8) (ap : p%8 = 0) (sep : q+48 ≤ p)
    (out : ∀ x, Within p 8 x → stack x)
    (ns : ∀ x, stack x → ¬Readable a x)
    (pres : ∀ x, ¬stack x → n x = m x)
    (k0 : u64At n q = u64At m a.root)
    (k1 : u64At n (q+8) = u64At m (a.root+8))
    (k2 : u64At n (q+16) = u64At m (a.root+16))
    (k3 : u64At n (q+24) = u64At m (a.root+24))
    (cnt : u64At n (q+32) = a.count) (stride : u64At n (q+40) = 48) :
    Query m n a q p := by
  refine ⟨⟨?_,?_⟩,aq,fq,ap,fp,.inr sep,fun x hx => ns x (out x hx),cnt,stride⟩
  · intro d hd ha
    rcases (show d = 0 ∨ d = 8 ∨ d = 16 ∨ d = 24 by omega) with rfl|rfl|rfl|rfl
    · exact k0
    · exact k1
    · exact k2
    · exact k3
  · intro x hx
    have ne : 0 < a.count := by unfold Within at hx;omega
    exact pres x (fun hs => ns x hs (h.readTable (by rw [h.nonempty ne];exact hx)))

structure InputWord (a : Args) (b : Nat) : Prop where
  fit : Fits b 8
  aligned : b%8 = 0
  rd : ∀ x, Within b 8 x → Readable a x

theorem Entry.header (h : Entry m a) (d : Nat) (hd : d + 8 ≤ 112) (ha : d%8 = 0) :
    InputWord a (a.seen+d) := by
  have := h.seenAligned
  refine ⟨h.seenWord hd,by omega,?_⟩
  intro x hx
  left
  have := h.room
  have := h.endBound
  have := h.fixed
  unfold Within at *
  omega

theorem Entry.key (h : Entry m a) (d : Nat) (hd : d + 8 ≤ 32) (ha : d%8 = 0) :
    InputWord a (a.root+d) := by
  have fit := h.rootFit
  have := h.rootAligned
  unfold Fits at fit
  refine ⟨by unfold Fits;omega,by omega,?_⟩
  intro x hx
  right;left
  unfold Within at *
  omega

theorem Entry.pay (h : Entry m a) : InputWord a a.payload :=
  ⟨h.payloadFit,h.payloadAligned,fun _ x => .inr (.inr (.inl x))⟩

theorem Entry.time (h : Entry m a) : InputWord a a.slot :=
  ⟨h.slotFit,h.slotAligned,fun _ x => .inr (.inr (.inr x))⟩

theorem Entry.countLt (h : Entry m a) : a.count < 2^64 := by
  rw [← h.countEq]
  exact SeenSize.u64At_lt ..

theorem Entry.blocksLt (h : Entry m a) : a.blocks < 2^64 := by
  rw [← h.blocksEq]
  exact SeenSize.u64At_lt ..

theorem Entry.rootsLt (h : Entry m a) : a.roots < 2^64 := by
  rw [← h.rootsEq]
  exact SeenSize.u64At_lt ..

end Lantern.Reference.SeenAddBlock
