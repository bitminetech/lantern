import LanternReference.SeenSize
import LanternReference.GetBalanceAfterWithdrawals

namespace Lantern.Reference.AppPath

open Lantern.Models Lantern.Contract


/-- The App lends the path length and payload starting at APP_PATH + 16. -/
structure Args where
  preset : Preset
  bytes : Nat
  slice : Nat
  name : Nat
  more : Nat
  path : Nat
  offset : Nat
  size : Nat
  bias : Nat
  len : Nat
  deriving DecidableEq, Repr


def argsList (a : Args) := [a.bytes,a.slice,a.name,a.more,a.path]
def width (a : Args) := a.size + (a.len+1)
def count (a : Args) := if width a ≤ 4096 then width a else 0
def total (a : Args) := min (width a) 4097
def src (a : Args) := a.bytes+a.offset
def leaf (a : Args) := a.name+a.bias
def dst (a : Args) := a.path+8

/-- Directory bytes precede the separator. After it the cursor points
into the filename. The separator itself does not read either source. -/
def cursor (a : Args) (n : Nat) :=
  if n ≤ a.size then src a+n else leaf a+(n-(a.size+1))

def item (m : Memory) (a : Args) (n : Nat) :=
  if n = a.size then 47#8 else m (addr (cursor a n))

structure Entry (m : Memory) (a : Args) : Prop where
  bytesFit : Fits a.bytes (a.offset+a.size)
  bytesAligned : a.bytes % 8 = 0
  bytesPtr : a.bytes < 2^64
  sliceFit : Fits a.slice 16
  sliceAligned : a.slice % 8 = 0
  pathFit : Fits a.path 4104
  pathAligned : a.path % 8 = 0
  apart : Apart a.path 4104 a.bytes (a.offset+a.size)
  separate : Apart a.path 4104 a.slice 16
  offsetEq : u64At m a.slice = a.offset
  sizeEq : u64At m (a.slice+8) = a.size
  nameFit : Fits a.name (a.bias+a.len)
  nameAligned : a.name % 8 = 0
  namePtr : a.name < 2^64
  moreFit : Fits a.more 16
  moreAligned : a.more % 8 = 0
  nameApart : Apart a.path 4104 a.name (a.bias+a.len)
  moreApart : Apart a.path 4104 a.more 16
  biasEq : u64At m a.more = a.bias
  lenEq : u64At m (a.more+8) = a.len

def Readable (a : Args) (p : Address) :=
  Within a.slice 16 p ∨ Within a.more 16 p ∨ Within (src a) a.size p ∨ Within (leaf a) a.len p

def Writable (a : Args) (p : Address) :=
  Within a.path 8 p ∨ Within (dst a) (count a) p

/-- Decode both descriptors with ETHLIB and form directory/name. A length
of 4097 reports an excessive path without modifying the payload. -/
def ref (m : Memory) (a : Args) (f : Memory) :=
  let read := fun q => SeenSize.ethRead m q 8
  let d := read (a.slice+8)
  let w := d + (read (a.more+8)+1)
  let n := if w ≤ 4096 then w else 0
  HoldsU64 f a.path (min w 4097) ∧
  (∀ i < n, f (addr (a.path+8+i)) =
    if i = d then 47#8 else m (addr (if i ≤ d then a.bytes+read a.slice+i
      else a.name+read a.more+(i-(d+1))))) ∧
  ∀ p, ¬(Within a.path 8 p ∨ Within (a.path+8) n p) → f p = m p

def result (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  status = Status.OK ∧ ref m a f

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ p, ¬Writable a p → f p = m p

def spec : Spec Args where
  name := "lantern_app_path"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
  state := fun _ a => Within a.path 4104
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
    a.path+4104 ≤ 2^64 ∧ a.slice+16 ≤ 2^64 ∧ a.more+16 ≤ 2^64 ∧
    a.offset < 2^64 ∧ a.size < 2^64 ∧ a.bias < 2^64 ∧ a.len < 2^64 ∧
    total a ≤ 4097 ∧ dst a+count a ≤ a.path+4104 ∧ count a ≤ 4096 ∧
    count a ≤ width a ∧ (0 < count a → count a = width a) := by
  have := he.offsetEq ▸ GetBalanceAfterWithdrawals.u64At_lt m a.slice
  have := he.pathFit
  have := he.sliceFit
  have := he.moreFit
  have := he.sizeEq ▸ GetBalanceAfterWithdrawals.u64At_lt m (a.slice+8)
  have := he.biasEq ▸ GetBalanceAfterWithdrawals.u64At_lt m a.more
  have := he.lenEq ▸ GetBalanceAfterWithdrawals.u64At_lt m (a.more+8)
  unfold Fits at *
  have := Nat.min_le_right (width a) 4097
  unfold total dst count
  split <;> omega

theorem shortPath (h : width a ≤ 4096) :
    count a = width a ∧ total a = width a ∧ 0 < count a := by
  unfold count total
  rw [ite_eq_left h,Nat.min_eq_left (by omega)]
  unfold width
  omega

theorem longPath (h : 4096 < width a) : count a = 0 ∧ total a = 4097 := by
  unfold count total
  rw [ite_eq_right (by omega : ¬width a ≤ 4096),Nat.min_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

theorem cursor_start (a : Args) : cursor a 0 = src a := by simp [cursor]

theorem cursor_sep (a : Args) : cursor a (a.size+1) = leaf a := by simp [cursor] <;> omega

theorem cursor_step {n : Nat} (h : n ≠ a.size) : cursor a (n+1) = cursor a n+1 := by
  unfold cursor
  split <;> split <;> omega

theorem separator (he : Entry m a) {n left : Nat} (le : n+left = count a) (hi : 0 < left) :
    addr left = addr (a.len+1) ↔ n = a.size := by
  have hb := bounds he
  have countSize : count a = width a := by omega
  unfold width at countSize
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : left < 2^64),Nat.mod_eq_of_lt (by omega : a.len+1 < 2^64)]
  omega

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q


private theorem readLE_congr (m m' : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m' (addr (a + i)) = m (addr (b + i))) → readLE m' a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m' (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m' a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m m' (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]


structure Progress (m : Memory) (a : Args) (f : Memory) (n : Nat) : Prop where
  frame : ∀ p, ¬Writable a p → f p = m p
  length : HoldsU64 f a.path (total a)
  bytes : ∀ j < n, f (addr (dst a+j)) = item m a j

theorem start (w : Write m a.path (total a) f) : Progress m a f 0 :=
  ⟨fun p hp => w.frame p (fun h => hp (.inl h)),w.holds,fun _ hi => by omega⟩

theorem offset_after (he : Entry m a) (h : Progress m a f 0) : u64At f a.slice = a.offset := by
  rw [← he.offsetEq]
  apply readLE_congr
  intro i hi
  apply h.frame
  have := he.separate
  have hb := bounds he
  unfold Apart at this
  unfold Writable Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold dst at *
  omega

theorem bias_after (he : Entry m a) (h : Progress m a f 0) : u64At f a.more = a.bias := by
  rw [← he.biasEq]
  apply readLE_congr
  intro i hi
  apply h.frame
  have := he.moreApart
  have hb := bounds he
  unfold Apart at this
  unfold Writable Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold dst at *
  omega

theorem inRange {i b n : Nat} (hf : b+n ≤ 2^64) (hi : i < n) :
    Within b n (addr (b+i)) := by
  unfold Within addr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


theorem sourceWithin (he : Entry m a) {n : Nat} (hi : n < count a) (ne : n ≠ a.size) :
    Within (src a) a.size (addr (cursor a n)) ∨ Within (leaf a) a.len (addr (cursor a n)) := by
  have hb := bounds he
  have lim : count a ≤ width a := by omega
  unfold width at lim
  have := he.bytesFit
  have := he.nameFit
  unfold Fits at *
  unfold cursor
  split
  · left;apply inRange (by unfold src;omega) (by omega)
  · right;apply inRange (by unfold leaf;omega) (by omega)

theorem permissionAt (he : Entry m a) {n : Nat} (hi : n < count a) (ne : n ≠ a.size) :
    Readable a (addr (cursor a n)) := .inr (.inr (sourceWithin he hi ne))

theorem readByte (he : Entry m a) {n : Nat} (h : Progress m a f n)
    (hi : n < count a) (ne : n ≠ a.size) : f (addr (cursor a n)) = item m a n := by
  rw [item,ite_eq_right ne]
  apply h.frame
  have hb := bounds he
  have ha := he.apart
  have hn := he.nameApart
  have hm := sourceWithin he hi ne
  unfold Apart at ha hn
  unfold Within src leaf at hm
  unfold Writable Within
  unfold dst at *
  omega

theorem advance (he : Entry m a) {n : Nat} (h : Progress m a f n) (hi : n < count a)
    (byte : g (addr (dst a+n)) = item m a n)
    (keep : ∀ p, p ≠ addr (dst a+n) → g p = f p) : Progress m a g (n+1) := by
  have hb := bounds he
  have hm := inRange (show dst a+count a ≤ 2^64 by omega) hi
  refine ⟨fun p hp => (keep p (fun eq => hp (.inr (eq.symm ▸ hm)))).trans (h.frame p hp),
    ⟨h.length.1,?_⟩,?_⟩
  · have eq : SameBytes f g a.path 8 := by
      intro i hlt
      apply keep
      have hi' := inRange (show a.path+8 ≤ 2^64 by omega) hlt
      intro same
      rw [same] at hi'
      unfold Within dst at *
      omega
    exact (readLE_congr f g a.path a.path 8 eq).trans h.length.2
  · intro j hj
    by_cases eq : j = n
    · subst j;exact byte
    · rw [keep _ (by
        intro same
        have := congrArg BitVec.toNat same
        unfold addr at this
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega)]
      exact h.bytes j (by omega)

theorem after (he : Entry m a) (h : Progress m a f (count a)) : Post m a 0 f := by
  refine ⟨⟨rfl,?_⟩,h.frame⟩
  simp only [ref,SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,
    he.sizeEq,he.offsetEq,he.lenEq,he.biasEq]
  exact ⟨h.length,h.bytes,h.frame⟩

theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)


end Lantern.Reference.AppPath
