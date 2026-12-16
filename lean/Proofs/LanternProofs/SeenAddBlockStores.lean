import LanternReference.SeenAddBlock

namespace Lantern.Reference.SeenAddBlock

open Lantern.Models Lantern.Contract
set_option maxHeartbeats 650000

variable {m f g : Memory} {a : Args} {i d b : Nat} {x : Address} {stack : Address → Prop}

theorem Entry.bounds (h : Entry m a) (ok : sufficient m a) :
    countPtr a + 8 ≤ dest m a ∧ dest m a + 48 ≤ a.seen + a.extent ∧ dest m a + 48 ≤ 2^64 := by
  have := h.destFits ok
  have := h.fixed
  have := h.range
  have := h.endBound
  unfold table countPtr at *
  omega

theorem Entry.nextLt (h : Entry m a) : a.count+1 < 2^64 := by
  have := h.range
  unfold missing RootLookup.missing at *
  omega

theorem Entry.addrNe (h : Entry m a) (ok : sufficient m a) : addr (dest m a) ≠ 0 := by
  intro hz
  have := h.bounds ok
  have eq := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
  change dest m a = 0 at eq
  omega

theorem Entry.affected (h : Entry m a) (w : Writable m a x) : Within a.seen a.extent x := by
  have := h.bounds w.1
  unfold Writable Within countPtr at *
  omega

theorem Entry.readKey (h : Entry m a) (hx : Within a.root 32 x) : ¬Writable m a x := by
  intro w
  have := h.affected w
  have := h.separateRoot
  unfold Within Apart at *
  omega

structure OutputWord (m : Memory) (a : Args) (p : Nat) : Prop where
  fit : Fits p 8
  aligned : p%8 = 0
  wr : ∀ x, Within p 8 x → Writable m a x

theorem Entry.counter (h : Entry m a) (miss : found m a = missing) (ok : sufficient m a) :
    OutputWord m a (countPtr a) :=
  ⟨h.seenWord (by decide),by have := h.seenAligned;unfold countPtr;omega,
    fun _ hx => ⟨ok,.inr ⟨miss,.inl hx⟩⟩⟩

theorem Entry.target (h : Entry m a) (ok : sufficient m a)
    (lt : d+8 ≤ 48) (al : d%8 = 0) (access : found m a = missing ∨ 32 ≤ d) :
    OutputWord m a (dest m a+d) := by
  have := h.bounds ok
  refine ⟨by unfold Fits;omega,?_,?_⟩
  · have := h.tableAligned
    unfold dest row
    omega
  intro q hq
  refine ⟨ok,?_⟩
  by_cases ge : 32 ≤ d
  · left;unfold Within at *;omega
  right;exact ⟨access.resolve_right ge,.inr (by unfold Within at *;omega)⟩

theorem destHit (hit : found m a ≠ missing) :
    addr (table a) + addr (found m a) * 48#64 = addr (dest m a) := by
  simp only [dest,row,index,ite_eq_right hit,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem destMiss (miss : found m a = missing) :
    addr (table a) + addr a.count * 48#64 = addr (dest m a) := by
  simp only [dest,row,index,ite_eq_left miss,BitVec.ofNat_add,BitVec.ofNat_mul]

theorem Entry.space (h : Entry m a) :
    (addr a.roots - addr a.blocks) / 48#64 = addr (capacity a) := by
  have room := h.room
  have he : addr a.roots - addr a.blocks = addr (a.roots - a.blocks) := by
    have e : addr (a.roots - a.blocks) + addr a.blocks = addr a.roots := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [← e,BitVec.add_sub_cancel]
  have := h.rootsLt
  rw [he]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change (a.roots-a.blocks) / 48 = (addr ((a.roots-a.blocks)/48)).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Entry.capLt (h : Entry m a) : capacity a < 2^64 := by
  have := h.rootsLt
  unfold capacity;omega

theorem Entry.noSpace (h : Entry m a) :
    addr (capacity a) ≤ addr a.count ↔ ¬a.count < capacity a := by
  rw [BitVec.le_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.capLt,
    Nat.mod_eq_of_lt h.countLt];omega

def Unchanged (stack : Address → Prop) (m : Memory) (a : Args) (f : Memory) :=
  ∀ q, ¬stack q → ¬Writable m a q → f q = m q

structure SetWord (f : Memory) (b v : Nat) (g : Memory) : Prop where
  value : HoldsU64 g b v
  frame : ∀ q, ¬Within b 8 q → g q = f q

theorem SetWord.keeps {v : Nat} (w : SetWord f b v g)
    (fit : Fits d 8) (sep : Apart d 8 b 8) : u64At g d = u64At f d := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply w.frame
  unfold Fits Apart Within at *
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def expected (m : Memory) (a : Args) (j : Nat) :=
  if j < 4 then u64At m (a.root+j*8) else if j = 4 then u64At m a.payload else u64At m a.slot

def finalCount (m : Memory) (a : Args) :=
  if found m a = missing then a.count+1 else a.count

structure Progress (stack : Address → Prop) (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  ok : sufficient m a
  stable : Unchanged stack m a f
  count : HoldsU64 f (countPtr a) (finalCount m a)
  words : ∀ j, j < i → HoldsU64 f (dest m a+j*8) (expected m a j)

theorem startHit (h : Entry m a) (hit : found m a ≠ missing)
    (eq : ∀ q, Readable a q → f q = m q) (same : Unchanged stack m a f) :
    Progress stack m a 4 f := by
  have ok : sufficient m a := .inl hit
  have := h.bounds ok
  refine ⟨ok,same,?_,?_⟩
  · rw [finalCount,ite_eq_right hit]
    refine ⟨h.countLt,Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) h.countEq⟩
    intro j hj
    apply eq;apply (h.header 48 (by decide) (by decide)).rd
    unfold Within countPtr at *
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  intro j hj
  rw [expected,ite_eq_left hj]
  refine ⟨SeenSize.u64At_lt ..,?_⟩
  have key : ConsensusEquality.root m (dest m a) = ConsensusEquality.root m a.root := by
    rw [dest,index,ite_eq_right hit]
    exact ((foundSpec m a).resolve_left hit).2
  have bytes (k : Nat) (lt : k < 32) : m (addr (dest m a+k)) = m (addr (a.root+k)) := by
    have ex := congrArg (fun r : EthLib.Consensus.Root => r[k]) key
    simpa [ConsensusEquality.root,byteAt] using congrArg UInt8.toBitVec ex
  have le : a.seen ≤ dest m a := by unfold countPtr at *;omega
  unfold u64At
  have data (n k : Nat) (lt : k+n ≤ 32) :
      readLE f (dest m a+k) n = readLE m (a.root+k) n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      have rd : Readable a (addr (dest m a+k)) := by
        left;unfold Within
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
      simp only [readLE,byteAt,eq _ rd,bytes k (by omega),Nat.add_assoc,ih (k+1) (by omega)]
  exact data 8 _ (by omega)

theorem startMiss (miss : found m a = missing) (ok : sufficient m a)
    (same : Unchanged stack m a f) (w : SetWord f (countPtr a) (a.count+1) g) :
    Progress stack m a 0 g := by
  refine ⟨ok,fun q ns nw => (w.frame q (fun hw => nw ⟨ok,.inr ⟨miss,.inl hw⟩⟩)).trans
    (same q ns nw),?_,by intro j hj;omega⟩
  rw [finalCount,ite_eq_left miss];exact w.value

theorem Progress.next (pr : Progress stack m a i f) (h : Entry m a)
    (lt : i < 6) (access : found m a = missing ∨ 4 ≤ i)
    (w : SetWord f (dest m a+i*8) (expected m a i) g) : Progress stack m a (i+1) g := by
  have out := h.target (d:=i*8) pr.ok (by omega) (by omega) (by omega)
  have := h.bounds pr.ok
  refine ⟨pr.ok,fun q ns nw => (w.frame q (fun hw => nw (out.wr _ hw))).trans (pr.stable q ns nw),
    ⟨pr.count.1,(w.keeps (d:=countPtr a) (h.seenWord (by decide)) (by unfold Apart;omega)).trans pr.count.2⟩,?_⟩
  intro j hj
  by_cases last : j = i
  · subst j;exact w.value
  have saved := pr.words j (by omega)
  exact ⟨saved.1,(w.keeps (by unfold Fits;omega) (by unfold Apart;omega)).trans saved.2⟩

theorem Progress.finish (pr : Progress stack m a 6 f) : result m a Status.OK f := by
  simp only [result,ref,ite_eq_left pr.ok,SeenSize.ethRead_eq]
  refine ⟨trivial,pr.count,?_,pr.words 4 (by decide),pr.words 5 (by decide)⟩
  apply rootEqOfWords
  intro d hd ha
  have eq := (pr.words (d/8) (by omega)).2
  rw [expected,ite_eq_left (by omega),Nat.div_mul_cancel (by omega : 8 ∣ d)] at eq
  exact eq

theorem fullResult (no : ¬sufficient m a) : result m a Status.BUFFER_TOO_SMALL f := by
  simp [result,ref,no]

end Lantern.Reference.SeenAddBlock
