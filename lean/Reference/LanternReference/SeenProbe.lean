import LanternReference.SeenKeyRoom
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.SeenProbe

open Lantern.Models Lantern.Contract
open SeenKeyRoom (readWord readWord_nat)

inductive Op where
  | find | add
  deriving DecidableEq, Repr

structure Args where
  preset : Preset
  seen : Nat
  extent : Nat
  key : Nat
  out : Nat
  deriving DecidableEq, Repr

def argsList (op : Op) (a : Args) :=
  match op with
  | .find => [a.seen,a.key,a.out]
  | .add => [a.seen,a.key]

/-- The four words of a numeric key, decoded with EthLib ByteOrder. -/
structure Key where
  kind : UInt64
  a : UInt64
  b : UInt64
  c : UInt64
  deriving DecidableEq, Repr

def decode (m : Memory) (p : Nat) : Key :=
  ⟨readWord m p,readWord m (p+8),readWord m (p+16),readWord m (p+24)⟩

/-- The numeric projections of EthLib's gossip sets. Root-keyed sets
live in other parts of Seen. -/
def contains (s : EthLib.Consensus.Seen) (k : Key) : Prop :=
  match k.kind.toNat with
  | 1 => (k.a,k.b) ∈ s.proposerSlots
  | 2 => (k.a,k.b) ∈ s.aggregatorEpochs
  | 3 => k.a ∈ s.voluntaryExitIndices
  | 4 => k.a ∈ s.proposerSlashingIndices
  | 5 => k.a ∈ s.attesterSlashingIndices
  | 6 => (k.a,k.b) ∈ s.attestationValidatorEpochs
  | 7 => (k.a,k.b,k.c) ∈ s.syncContributionAggregatorKeys
  | 8 => (k.a,k.b,k.c) ∈ s.syncMessageKeys
  | 9 => k.a ∈ s.blsToExecutionChangeIndices
  | 10 => (k.a,k.b,k.c) ∈ s.dataColumnSidecarTuples
  | 11 => (k.a,k.b,k.c) ∈ s.blobSidecarTuples
  | 12 => (k.a,k.b) ∈ s.payloadAttestationValidators
  | _ => False

def Key.canonical (k : Key) : Prop :=
  1 ≤ k.kind.toNat ∧ k.kind.toNat ≤ 12 ∧
  (k.kind.toNat ∈ [3,4,5,9] → k.b = 0) ∧
  (k.kind.toNat ∉ [7,8,10,11] → k.c = 0)

def count (m : Memory) (a : Args) := u64At m (a.seen+16)
def slots (m : Memory) (a : Args) := u64At m (a.seen+88)
def keys (m : Memory) (a : Args) := a.seen + u64At m (a.seen+8)
def table (m : Memory) (a : Args) := a.seen + u64At m (a.seen+80)
def row (m : Memory) (a : Args) (i : Nat) := keys m a + i*32
def keyAt (m : Memory) (a : Args) (i : Nat) := decode m (row m a i)
def query (m : Memory) (a : Args) := decode m a.key
def members (m : Memory) (a : Args) := (List.range (count m a)).map (keyAt m a)
def lookup (m : Memory) (a : Args) : Nat := if query m a ∈ members m a then 1 else 0

def Represents (m : Memory) (a : Args) (s : EthLib.Consensus.Seen) :=
  ∀ k : Key, k.canonical → (k ∈ members m a ↔ contains s k)

theorem lookup_ethlib {m a s} (h : Represents m a s) (hk : (query m a).canonical) :
    lookup m a = 1 ↔ contains s (query m a) := by
  simpa [lookup] using h _ hk

/-- The implementation index is separate from set membership. -/
def hash (k : Key) : Address :=
  let mul : Address := 0xffffffff9e3779b1
  let h := ((k.kind.toBitVec * mul + k.c.toBitVec) * mul + k.b.toBitVec) * mul + k.a.toBitVec
  h ^^^ (h >>> 29)

def mask (m : Memory) (a : Args) := addr (slots m a) - 1
def slot (m : Memory) (a : Args) (h : Address) := h &&& mask m a
def cell (m : Memory) (a : Args) (h : Address) := table m a + (slot m a h).toNat*4
def pos (m : Memory) (a : Args) (h : Address) := u32At m (cell m a h)
def start (m : Memory) (a : Args) := hash (query m a)
def next (m : Memory) (a : Args) (h : Address) := slot m a h + 1

/-- Linear probing from h to t through n occupied slots. -/
inductive Chain (m : Memory) (a : Args) : Address → Nat → Address → Prop
  | zero (h) : Chain m a h 0 h
  | step {h n t} : pos m a h ≠ 0 → Chain m a (next m a h) n t → Chain m a h (n+1) t

structure Entry (op : Op) (m : Memory) (a : Args) : Prop where
  geom : SeenKeyRoom.SeenGeometry m a.seen a.extent
  keyFit : Fits a.key 32
  keyAligned : a.key % 8 = 0
  output : op = .find → Fits a.out 8 ∧ a.out % 8 = 0 ∧
    Apart a.out 8 a.seen a.extent ∧ Apart a.out 8 a.key 32
  room : op = .add → Apart a.seen a.extent a.key 32 ∧
    row m a (count m a) + 32 ≤ a.seen + u64At m (a.seen+24)
  nonempty : 0 < slots m a
  range : ∀ h, pos m a h ≤ count m a
  gap : ∀ h, ∃ n t, Chain m a h n t ∧ pos m a t = 0 ∧ n < slots m a
  indexed : ∀ i, i < count m a → ∃ n t, Chain m a (hash (keyAt m a i)) n t ∧ pos m a t = i+1

def Changes (m : Memory) (a : Args) (h : Address) (p : Address) :=
  Within (a.seen+16) 8 p ∨ Within (row m a (count m a)) 32 p ∨ Within (cell m a h) 4 p

def insert (m : Memory) (a : Args) (f : Memory) : Prop :=
  HoldsU64 f (a.seen+16) (count m a+1) ∧
  members f a = members m a ++ [query m a] ∧
  ∃ n h, Chain m a (start m a) n h ∧ pos m a h = 0 ∧
    u32At f (cell m a h) = count m a+1 ∧
    ∀ p, ¬Changes m a h p → f p = m p

theorem insert_ethlib {m a f s} (h : Represents m a s) (hi : insert m a f)
    (k : Key) (hk : k.canonical) :
    k ∈ members f a ↔ contains s k ∨ k = query m a := by
  rw [hi.2.1,List.mem_append,List.mem_singleton,h k hk]

def Readable (a : Args) (p : Address) := Within a.seen a.extent p ∨ Within a.key 32 p
def Writable (op : Op) (a : Args) (p : Address) :=
  match op with
  | .find => Within a.out 8 p
  | .add => Within a.seen a.extent p

def result (op : Op) (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ match op with
  | .find => HoldsU64 f a.out (lookup m a)
  | .add => insert m a f

def Post (op : Op) (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result op m a status f ∧ ∀ p, ¬Writable op a p → f p = m p

def spec (op : Op) : Spec Args where
  name := match op with
    | .find => "lantern_seen_find_key"
    | .add => "lantern_seen_add_key"
  entry := Entry op
  readable := fun _ => Readable
  writable := fun _ => Writable op
  state := fun _ a p => op = .add ∧ Within a.seen a.extent p
  resourceFootprint := fun _ _ _ => False
  result := result op
  sufficient := fun _ _ => True
  secret := fun _ _ _ => False
  callees := []
  effects := fun _ _ _ es => es = []
  stackBound
    | .x86_64, _, _ => 8
    | _, _, _ => 0

theorem capacity (op : Op) : (spec op).CapacityRulesOutTooSmall := by
  intro m a status m' _ _ h
  have hz : status = Status.OK := h.1
  rw [hz]
  decide

variable {m f : Memory} {a : Args} {op : Op} {h t : Address} {n v : Nat}

def candidate (m : Memory) (a : Args) (h : Address) :=
  keyAt m a (pos m a h - 1)

inductive Seek (op : Op) (m : Memory) (a : Args) : Address → Nat → Address → Nat → Prop
  | empty {h : Address} : pos m a h = 0 → Seek op m a h 0 h 0
  | found {h : Address} : op = .find → pos m a h ≠ 0 → candidate m a h = query m a →
      Seek op m a h 0 h 1
  | more {h : Address} {n : Nat} {t : Address} {v : Nat} : pos m a h ≠ 0 → (op = .find → candidate m a h ≠ query m a) →
      Seek op m a (next m a h) n t v → Seek op m a h (n+1) t v

theorem seek (he : Entry op m a) :
    ∃ n t v, Seek op m a (start m a) n t v ∧ n < slots m a := by
  have go {j : Nat} {h t : Address} (c : Chain m a h j t) (z : pos m a t = 0) :
      ∃ n r v, Seek op m a h n r v ∧ n ≤ j := by
    induction c with
    | zero h => exact ⟨_,_,_,.empty z,Nat.le_refl _⟩
    | @step h j t hp _ ih =>
      by_cases hit : op = .find ∧ candidate m a h = query m a
      · exact ⟨_,_,_,.found hit.1 hp hit.2,Nat.zero_le _⟩
      obtain ⟨n,r,v,tail,le⟩ := ih z
      exact ⟨_,_,_,.more hp (fun ho eq => hit ⟨ho,eq⟩) tail,Nat.succ_le_succ le⟩
  obtain ⟨j,r,c,z,lt⟩ := he.gap (start m a)
  obtain ⟨n,t,v,p,le⟩ := go c z
  exact ⟨n,t,v,p,Nat.lt_of_le_of_lt le lt⟩

theorem Seek.add (p : Seek .add m a h n t v) :
    Chain m a h n t ∧ pos m a t = 0 ∧ v = 0 := by
  induction p with
  | empty z => exact ⟨.zero _,z,rfl⟩
  | found bad => contradiction
  | more hp _ _ ih => exact ⟨.step hp ih.1,ih.2⟩

theorem Seek.yes (he : Entry .find m a) (p : Seek .find m a h n t v) (hv : v ≠ 0) :
    query m a ∈ members m a ∧ v = 1 := by
  induction p with
  | empty => contradiction
  | @found h _ hp eq =>
    have := he.range h
    exact ⟨List.mem_map.mpr ⟨_, List.mem_range.mpr (show pos m a h - 1 < count m a by omega),
      eq⟩,rfl⟩
  | more _ _ _ ih => exact ih hv

theorem Seek.miss (p : Seek .find m a h n t v) (hv : v = 0)
    {j r i} (c : Chain m a h j r) (hi : pos m a r = i+1) (eq : keyAt m a i = query m a) :
    False := by
  induction p generalizing j with
  | empty z =>
    cases c with
    | zero => omega
    | step hp => contradiction
  | found => contradiction
  | more hp neq _ ih =>
    cases c with
    | zero => exact neq rfl (by simp only [candidate,hi,Nat.add_sub_cancel,eq])
    | step _ tail => exact ih hv tail

theorem Seek.find (he : Entry .find m a) (p : Seek .find m a (start m a) n t v) :
    lookup m a = v := by
  unfold lookup
  by_cases hv : v = 0
  · rw [ite_eq_right _,hv]
    intro mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    obtain ⟨j,r,c,hr⟩ := he.indexed i (List.mem_range.mp hi)
    rw [eq] at c
    exact p.miss hv c hr eq
  obtain ⟨mem,rfl⟩ := p.yes he hv
  exact ite_eq_left mem

theorem Entry.bounds (he : Entry op m a) :
    a.seen+112 ≤ table m a ∧ table m a + slots m a * 4 ≤ keys m a ∧
    row m a (count m a) ≤ a.seen + u64At m (a.seen+24) ∧
    a.seen + u64At m (a.seen+24) ≤ a.seen+a.extent ∧ count m a < 2^31 := by
  have g := he.geom
  have h₁ := g.fixedBeforeIndex
  have h₂ := g.indexFits
  have h₃ := g.keysFit
  have h₄ := g.bitsFit
  have h₅ := g.blocksFit
  have h₆ := g.rootsFit
  have h₇ := g.headersFit
  have h₈ := g.capacityLimit
  unfold row table slots keys count
  rw [g.indexSlots]
  unfold SeenSize.indexBytes roundUp8 at h₂
  unfold SeenSize.indexStride at h₂
  unfold SeenSize.fixedBytes at h₁
  unfold SeenKeyRoom.stride SeenSize.keyStride at h₃
  unfold SeenKeyRoom.keyCapacity SeenKeyRoom.stride SeenSize.keyStride SeenKeyRoom.keyLimit SeenSize.keysLimit at h₈
  omega

theorem Entry.slotLt (he : Entry op m a) (h : Address) :
    (slot m a h).toNat < slots m a := by
  have hp := he.nonempty
  have hl : slots m a < 2^64 := SeenSize.u64At_lt _ _
  have em : mask m a = addr (slots m a - 1) := by
    unfold mask addr
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (show 1 ≤ slots m a by omega)
  rw [slot,BitVec.toNat_and,em,addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

theorem Entry.cellBounds (he : Entry op m a) (h : Address) :
    a.seen+112 ≤ cell m a h ∧ cell m a h + 4 ≤ keys m a := by
  have := he.slotLt h
  obtain ⟨hl,hr,_⟩ := he.bounds
  unfold cell
  omega

theorem Entry.posLt (he : Entry op m a) (h : Address) :
    pos m a h < 2^32 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (he.range h) he.bounds.2.2.2.2) (by decide)

theorem Entry.cellFit (he : Entry op m a) (h : Address) : Fits (cell m a h) 4 := by
  obtain ⟨_,_,r,e,_⟩ := he.bounds
  have hc := (he.cellBounds h).2
  have hf := he.geom.extentFits
  unfold row at r
  unfold Fits at *
  omega

def item (m : Memory) (a : Args) (h : Address) := row m a (pos m a h - 1)

theorem Entry.itemBounds (he : Entry op m a) (hn : pos m a h ≠ 0) :
    a.seen+112 ≤ item m a h ∧ item m a h+32 ≤ a.seen+a.extent := by
  have := he.range h
  obtain ⟨hl,hc,r,e,_⟩ := he.bounds
  unfold item row at *
  omega

theorem Entry.header (he : Entry op m a) {j : Nat} (le : j+8 ≤ 112)
    {p : Address} (hw : Within (a.seen+j) 8 p) : Readable a p := by
  left
  have g : 112 ≤ a.extent := he.geom.fixedFits
  unfold Within at *
  omega

theorem Entry.queryByte (_he : Entry op m a) {j : Nat} (le : j+8 ≤ 32)
    {p : Address} (hw : Within (a.key+j) 8 p) : Readable a p := by
  right
  unfold Within at *
  omega

theorem Entry.itemByte (he : Entry op m a) (hn : pos m a h ≠ 0) {j : Nat} (le : j+8 ≤ 32)
    {p : Address} (hw : Within (item m a h+j) 8 p) : Readable a p := by
  left
  have := he.itemBounds hn
  unfold Within at *
  omega

theorem Entry.cellByte (he : Entry op m a) {p : Address} (hw : Within (cell m a h) 4 p) :
    Readable a p := by
  left
  have := he.cellBounds h
  obtain ⟨_,_,r,e,_⟩ := he.bounds
  unfold row at r
  unfold Within at *
  omega

def same (m : Memory) (a : Args) (h : Address) (j : Nat) :=
  u64At m (a.key+j) = u64At m (item m a h+j)
instance (m : Memory) (a : Args) (h : Address) (j : Nat) : Decidable (same m a h j) :=
  inferInstanceAs (Decidable (u64At m (a.key+j) = u64At m (item m a h+j)))

theorem candidate_eq :
    candidate m a h = query m a ↔
      same m a h 0 ∧ same m a h 8 ∧ same m a h 16 ∧ same m a h 24 := by
  simp only [candidate,keyAt,query,decode,Key.mk.injEq,same,item,Nat.add_zero,
    ← UInt64.toNat_inj,readWord_nat]
  simp only [eq_comm]

theorem word (m : Memory) (p : Nat) : (addr (u64At m p)).toNat = u64At m p :=
  Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)

theorem queryWord (m : Memory) (p : Nat) : (readWord m p).toBitVec = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  exact (readWord_nat m p).trans (word m p).symm

def mix (m : Memory) (a : Args) : Address :=
  let mul : Address := 0xffffffff9e3779b1
  ((addr (u64At m a.key) * mul + addr (u64At m (a.key+24))) * mul +
    addr (u64At m (a.key+16))) * mul + addr (u64At m (a.key+8))

theorem start_eq (m : Memory) (a : Args) :
    start m a = mix m a ^^^ (mix m a >>> 29) := by
  simp only [start,hash,query,decode,queryWord,mix]

theorem cell_eq (m : Memory) (a : Args) (h : Address) :
    addr (cell m a h) = addr (table m a) + (slot m a h <<< 2) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 2 = addr 4 by decide]
  simp only [cell,addr,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem item_eq (hn : pos m a h ≠ 0) :
    addr (item m a h) = addr (keys m a) - 32#64 + (addr (pos m a h) <<< 5) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 5 = addr 32 by decide]
  unfold item row addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul,← BitVec.ofNat_sub_ofNat_of_le _ _ (by decide)
    (show 1 ≤ pos m a h by omega)]
  bv_omega

structure Shared (m f : Memory) (a : Args) : Prop where
  count : SeenProbe.count m a = SeenProbe.count f a
  start : SeenProbe.start m a = SeenProbe.start f a
  next : ∀ h, SeenProbe.next m a h = SeenProbe.next f a h
  cell : ∀ h, SeenProbe.cell m a h = SeenProbe.cell f a h
  item : ∀ h, SeenProbe.item m a h = SeenProbe.item f a h
  pos : ∀ h, SeenProbe.pos m a h = SeenProbe.pos f a h
  same : ∀ h, SeenProbe.pos m a h ≠ 0 → ∀ j, j+8 ≤ 32 →
    (SeenProbe.same m a h j ↔ SeenProbe.same f a h j)

theorem shared (he : Entry op m a)
    (hm : ∀ p, (spec op).readable m a p → ¬(spec op).secret m a p → m p = f p) :
    Shared m f a := by
  have read (p n : Nat) (hf : Fits p n) (hr : ∀ q, Within p n q → Readable a q) :
      readLE m p n = readLE f p n := by
    apply GetMaxPayloadGasLimit.readLE_congr
    intro i hi
    apply hm _ (hr _ ?_) (by exact id)
    unfold Within addr
    unfold Fits at hf
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have hf := he.geom.extentFits
  have hj := he.keyFit
  have hl : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at hf hj
  have hd (j : Nat) (le : j+8 ≤ 112) : u64At m (a.seen+j) = u64At f (a.seen+j) :=
    read _ _ (by unfold Fits; omega) (fun _ => he.header le)
  have k (j : Nat) (le : j+8 ≤ 32) : u64At m (a.key+j) = u64At f (a.key+j) :=
    read _ _ (by unfold Fits; omega) (fun _ => he.queryByte le)
  have ce (h) : cell m a h = cell f a h := by
    simp only [cell,slot,table,mask,slots,hd 80 (by decide),hd 88 (by decide)]
  have pe (h) : pos m a h = pos f a h := by
    unfold pos
    rw [← ce]
    exact read _ _ (he.cellFit h) (fun _ => he.cellByte)
  have ie (h) : item m a h = item f a h := by simp only [item,row,keys,pe,hd 8 (by decide)]
  refine ⟨hd 16 (by decide),?_,?_,ce,ie,pe,?_⟩
  · have k0 : u64At m a.key = u64At f a.key := k 0 (by decide)
    simp only [start_eq,mix,k0,k 8 (by decide),k 16 (by decide),k 24 (by decide)]
  · intro h
    simp only [next,slot,mask,slots,hd 88 (by decide)]
  · intro h hn j le
    have := he.itemBounds hn
    have eq : u64At m (item m a h+j) = u64At f (item m a h+j) :=
      read _ _ (by unfold Fits; omega) (fun _ => he.itemByte hn le)
    rw [same,same,k j le,← ie,eq]

theorem Seek.transfer (p : Seek op m a h n t v) (sh : Shared m f a) :
    Seek op f a h n t v := by
  have hit (x) (hn : pos m a x ≠ 0) :
      candidate m a x = query m a ↔ candidate f a x = query f a := by
    rw [candidate_eq,candidate_eq,sh.same x hn 0 (by decide),sh.same x hn 8 (by decide),
      sh.same x hn 16 (by decide),sh.same x hn 24 (by decide)]
  induction p with
  | empty z => exact .empty (by rw [← sh.pos,z])
  | found op hn eq => exact .found op (by rwa [← sh.pos]) ((hit _ hn).mp eq)
  | more hn neq _ ih =>
    exact .more (by rwa [← sh.pos])
      (fun ho eq => neq ho ((hit _ hn).mpr eq)) (by rwa [← sh.next])

abbrev ControlTrace (op : Op) (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry op m₁ a → Entry op m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, (spec op).readable m₁ a p → ¬(spec op).secret m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.SeenProbe
