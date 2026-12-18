import LanternProofs.ShuffledPermutation
import LanternProofs.ForkDataRoot

namespace Lantern.Reference.ShuffledPermutation
open EthLib.Consensus.Shuffle
open ShuffledIndex (rounds prefixIndex prefixBound prefixNext seedAt Seed inside readWordEq)
open ForkDataRoot (Wrote)
variable {m b f : Memory} {a : Args} {n i k j d p r : Nat} {v : Seed} {q : Address}

structure Layout (m : Memory) (a : Args) (n : Nat) : Prop where
  entry : Entry m a
  count : u64At m a.count = n
  limit : n ≤ 2^40
  enough : Enough a n

def slot (a : Args) (i : Nat) := a.out+24+8*i
def digest (a : Args) (i : Nat) := a.work+8+32*i

theorem Layout.outFit (h : Layout m a n) (hi : i+k ≤ 24+8*n) : Fits (a.out+i) k := by
  have := h.enough.2
  have := h.entry.outFit
  unfold Fits at *
  omega

theorem Layout.outRange (h : Layout m a n) (hi : i+k ≤ 24+8*n)
    (hq : Within (a.out+i) k q) : Within a.out a.outBytes q := by
  have := h.enough.2
  unfold Within at *
  omega

theorem Layout.slotFit (h : Layout m a n) (hi : i < n) : Fits (slot a i) 8 := by
  unfold slot;rw [Nat.add_assoc];exact h.outFit (by omega)

theorem Layout.slotRange (h : Layout m a n) (hi : i < n)
    (hq : Within (slot a i) 8 q) : Within a.out a.outBytes q := by
  have := h.enough.2
  unfold slot Within at hq;unfold Within;omega

theorem Layout.digestFit (h : Layout m a n) (hi : i < buckets n) : Fits (digest a i) 32 := by
  have := h.enough.1
  have := h.entry.workFit
  unfold digest;unfold Fits at *
  omega

theorem Layout.digestRange (h : Layout m a n) (hi : i < buckets n)
    (hq : Within (digest a i) 32 q) : Within a.work a.workBytes q := by
  have := h.enough.1
  unfold digest Within at hq;unfold Within;omega

theorem disjoint (e : Entry m a) (w : Within a.work a.workBytes q)
    (o : Within a.out a.outBytes q) : False := by
  have := e.workOut
  unfold Within at *
  unfold Apart at *
  omega

def value (v : Seed) (n r i k : Nat) :=
  prefixIndex v n k (if k < i then r+1 else r)

structure Headers (a : Args) (b : Memory) (n : Nat) : Prop where
  work : u64At b a.work = a.workBytes
  size : u64At b a.out = a.outBytes
  start : u64At b (a.out+8) = 24
  count : u64At b (a.out+16) = n

def Init (a : Args) (b : Memory) (i : Nat) := ∀ k < i, u64At b (slot a k) = k
def Table (a : Args) (b : Memory) (v : Seed) (n r i : Nat) :=
  ∀ k < n, u64At b (slot a k) = value v n r i k
def Digests (a : Args) (b : Memory) (v : Seed) (r i : Nat) :=
  ∀ k < i, seedAt b (digest a k) = bucketBits v r k

theorem Headers.keep (h : Headers a b n) (l : Layout m a n)
    (same : ∀ q, Within a.work 8 q ∨ Within a.out 24 q → f q = b q) : Headers a f n := by
  have wf := l.entry.workFit
  have ww := l.entry.workHeader
  have ofit := l.entry.outFit
  have oo := l.enough.2
  unfold Fits at *
  constructor
  · exact (readWordEq (by unfold Fits;omega) (fun _ w => same _ (.inl w))).trans h.work
  · exact (readWordEq (by unfold Fits;omega) (fun _ o => same _ (.inr (by unfold Within at *;omega)))).trans h.size
  · exact (readWordEq (by unfold Fits;omega) (fun _ o => same _ (.inr (by unfold Within at *;omega)))).trans h.start
  · exact (readWordEq (by unfold Fits;omega) (fun _ o => same _ (.inr (by unfold Within at *;omega)))).trans h.count

theorem Headers.write (h : Headers a b n) (l : Layout m a n) (hi : i < n)
    (w : Wrote b f (slot a i) 8 k) : Headers a f n := by
  apply h.keep l
  intro q hq
  apply w.frame
  intro o
  rcases hq with z|z
  · have := l.entry.workHeader
    exact disjoint l.entry (by unfold Within at *;omega) (l.slotRange hi o)
  · unfold slot Within at o;unfold Within at z;omega

theorem Init.step (h : Init a b i) (l : Layout m a n) (hi : i < n)
    (w : Wrote b f (slot a i) 8 i) : Init a f (i+1) := by
  intro k hk
  by_cases e : k = i
  · subst k;exact w.value
  exact (readWordEq (l.slotFit (by omega)) (fun _ z => w.frame _
    (by unfold slot Within at *;omega))).trans (h k (by omega))

theorem Init.done (h : Init a b n) (v : Seed) : Table a b v n 0 0 := by
  intro k hk;simpa [value,ShuffledIndex.prefixZero] using h k hk

theorem Table.keep (h : Table a b v n r i) (l : Layout m a n)
    (same : ∀ q, Within a.out a.outBytes q → f q = b q) : Table a f v n r i :=
  fun k hk => (readWordEq (l.slotFit hk) (fun _ z => same _ (l.slotRange hk z))).trans (h k hk)

theorem Table.get (h : Table a b v n r i) (hi : i < n) :
    u64At b (slot a i) = prefixIndex v n i r := by simpa [value] using h i hi

theorem Table.step (h : Table a b v n r i) (l : Layout m a n)
    (w : Wrote b f (slot a i) 8 (indexRound v n r (prefixIndex v n i r))) :
    Table a f v n r (i+1) := by
  intro k hk
  by_cases e : k = i
  · subst k;simpa [value,prefixNext,u64At] using w.value
  rw [readWordEq (b := f) (c := b) (l.slotFit hk) (fun _ z => w.frame _
    (by unfold slot Within at *;omega)),h k hk,value,value]
  congr 1;split <;> split <;> omega

theorem Table.done (h : Table a b v n r n) : Table a b v n (r+1) 0 := by
  intro k hk;simpa [value,hk] using h k hk

theorem success (l : Layout m a n) (heads : Headers a b n)
    (h : Table a b (seedAt m a.seed) n (rounds a.preset) 0) :
    result m a Status.OK b := by
  have ok := accepted (a := a) (m := m) (by rw [l.count];exact l.limit)
  rw [l.count] at ok
  refine ⟨heads.work,.inl ⟨rfl,l.count.symm ▸ l.enough,_,ok,heads.size,heads.start,?_,?_,?_⟩⟩
  · simpa only [Array.size_map,indicesSize] using heads.count
  · simpa only [Array.size_map,indicesSize] using l.enough.2
  · intro k hk
    have kn : k < n := by simpa only [Array.size_map,indicesSize] using hk
    have lt := prefixBound (seedAt m a.seed) kn (rounds a.preset)
    have := l.limit
    rw [Array.getElem_map,indicesValue _ _ kn,ShuffledIndex.ofNatValue (by omega)]
    simpa [value,slot] using h k kn

end Lantern.Reference.ShuffledPermutation
