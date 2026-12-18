import LanternReference.SortByEligibility
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.SortByEligibility
open EthLib.Consensus (ValidatorIndex)

abbrev Values := List ValidatorIndex
def word (xs : Values) (i : Nat) := xs[i]?.getD 0
def val (xs : Values) (i : Nat) := (word xs i).toNat
def exchange (xs : Values) (i j : Nat) :=
  (xs.set i (word xs j)).set j (word xs i)

variable {xs ys : Values} {k n i j u v r c : Nat}

theorem word_eq (h : i < xs.length) : word xs i = xs[i] := by
  simp [word,List.getElem?_eq_getElem h]

theorem exchange_perm (a : i < xs.length) (b : j < xs.length) :
    (exchange xs i j).Perm xs := by
  rw [exchange,word_eq a,word_eq b]
  exact List.set_set_perm a b

@[simp] theorem exchange_length (xs : Values) (i j : Nat) :
    (exchange xs i j).length = xs.length := by simp [exchange]

theorem val_lt (xs : Values) (i : Nat) : val xs i < 2^64 := UInt64.toNat_lt _

def epoch (a : Args) (xs : Values) (i : Nat) := (a.epochs (val xs i)).toNat
def rank (a : Args) (xs : Values) (i : Nat) := key a.epochs (word xs i)

theorem epoch_lt (a : Args) (xs : Values) (i : Nat) : epoch a xs i < 2^64 := UInt64.toNat_lt _

theorem keyOrder (x y i j : Nat) (hi : i < 2^64) (hj : j < 2^64) :
    x * 2^64 + i ≤ y * 2^64 + j ↔ x < y ∨ x = y ∧ i ≤ j := by omega

open EthLib.Consensus (BeaconState FAR_FUTURE_EPOCH preActivationIndices)

/-- The caller filters the registry. The permutation produced here is exactly
the index projection of the waiting list sort in ETHLIB's Electra upgrade. -/
def waiting {p f} (s : BeaconState p f) :=
  s.validators.data.toList.zipIdx.filter fun v => v.1.activationEpoch = FAR_FUTURE_EPOCH

theorem preActivation_eq {p f} (s : BeaconState p f) (a : Args)
    (h : ∀ v ∈ waiting s, v.2 < 2^64 ∧ a.epochs v.2 = v.1.activationEligibilityEpoch) :
    preActivationIndices s = sort a.epochs ((waiting s).map (·.2.toUInt64)) := by
  unfold preActivationIndices sort
  apply List.map_mergeSort
  intro x hx y hy
  obtain ⟨ix,ex⟩ := h x hx
  obtain ⟨iy,ey⟩ := h y hy
  apply Bool.eq_iff_iff.mpr
  simp [key,Nat.mod_eq_of_lt ix,Nat.mod_eq_of_lt iy,ex,ey,UInt64.lt_iff_toNat_lt,
    ← UInt64.toNat_inj]
  omega

variable {a : Args}

theorem rank_exchange (a : Args) (ha : i < xs.length) (b : j < xs.length) (x : Nat) :
    rank a (exchange xs i j) x =
      if x = j then rank a xs i else if x = i then rank a xs j else rank a xs x := by
  by_cases hj : x = j
  · subst x
    simp [rank,word,exchange,b]
  by_cases hi : x = i
  · subst x
    simp [rank,word,exchange,ha,hj,Ne.symm hj]
  simp [rank,word,exchange,hj,hi,Ne.symm hi,Ne.symm hj]

def Edge (n i j : Nat) := (j = 2*i+1 ∨ j = 2*i+2) ∧ j < n

/-- The extracted suffix is sorted and no remaining element exceeds it. -/
def Suffix (a : Args) (xs : Values) (n : Nat) :=
  ∀ i j, i < j → n ≤ j → j < xs.length → rank a xs i ≤ rank a xs j

def Heap (a : Args) (xs : Values) (k n : Nat) :=
  ∀ i j, k ≤ i → Edge n i j → rank a xs j ≤ rank a xs i

/-- Sifting leaves one possible violation, at the moving root. Its parent
also bounds both children, so the larger child can safely move up. -/
structure Hole (a : Args) (xs : Values) (k n r : Nat) : Prop where
  lower : k ≤ r
  upper : r < n
  ordered : ∀ i j, k ≤ i → i ≠ r → Edge n i j → rank a xs j ≤ rank a xs i
  bound : ∀ i j, k ≤ i → Edge n i r → Edge n r j → rank a xs j ≤ rank a xs i

theorem startHeap (a : Args) (xs : Values) : Heap a xs (xs.length / 2) xs.length := by
  intro i j hi h
  unfold Edge at h
  omega

theorem startHole (h : Heap a xs (k+1) n) (hk : k < n) : Hole a xs k n k := by
  refine ⟨Nat.le_refl _,hk,fun i j hi ne => h i j (by omega),?_⟩
  intro i j hi e _
  unfold Edge at e
  omega

theorem Hole.fill (h : Hole a xs k n r)
    (root : ∀ j, Edge n r j → rank a xs j ≤ rank a xs r) : Heap a xs k n := by
  intro i j hi e
  by_cases eq : i = r
  · exact eq.symm ▸ root j (eq ▸ e)
  exact h.ordered i j hi eq e

theorem Hole.move (h : Hole a xs k n r) (len : n ≤ xs.length) (child : Edge n r c)
    (top : ∀ j, Edge n r j → rank a xs j ≤ rank a xs c) (lt : rank a xs r < rank a xs c) :
    Hole a (exchange xs r c) k n c := by
  have ch := child
  unfold Edge at ch
  have kr := h.lower
  have atVal := rank_exchange a (xs := xs) (i := r) (j := c) (by omega) (by omega)
  refine ⟨by omega,child.2,?_,?_⟩
  · intro i j hi ne e
    have edge := e
    unfold Edge at edge
    rw [atVal,atVal,ite_eq_right ne]
    by_cases ir : i = r
    · subst i
      rw [ite_eq_left rfl,ite_eq_right (by omega : j ≠ r)]
      split
      · exact Nat.le_of_lt lt
      · exact top j e
    · rw [ite_eq_right ir,ite_eq_right (by omega : j ≠ c)]
      split
      next jr => exact h.bound i c hi (jr ▸ e) child
      next => exact h.ordered i j hi ir e
  · intro i j hi ic cj
    unfold Edge at ic
    have edge := cj
    unfold Edge at edge
    have ir : i = r := by omega
    rw [atVal,atVal,ite_eq_right (by omega : j ≠ c),ite_eq_right (by omega : j ≠ r),
      ite_eq_right (by omega : i ≠ c),ite_eq_left ir]
    exact h.ordered c j (by omega) (by omega) cj

theorem Suffix.move (s : Suffix a xs n) (_len : n ≤ xs.length) (hr : r < n) (hc : c < n) :
    Suffix a (exchange xs r c) n := by
  intro i j lt nj hj
  rw [exchange_length] at hj
  have atVal := rank_exchange a (xs := xs) (i := r) (j := c) (by omega) (by omega)
  rw [atVal,atVal,ite_eq_right (by omega : j ≠ c),ite_eq_right (by omega : j ≠ r)]
  split
  · exact s r j (by omega) nj hj
  split
  · exact s c j (by omega) nj hj
  exact s i j lt nj hj

theorem Heap.maximum (h : Heap a xs 0 n) (hi : i < n) : rank a xs i ≤ rank a xs 0 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases z : i = 0
    · subst i;exact Nat.le_refl _
    have edge : Edge n ((i-1)/2) i := by unfold Edge;omega
    exact Nat.le_trans (h _ i (Nat.zero_le _) edge) (ih _ (by omega) (by omega))

theorem extract (heap : Heap a xs 0 (n+1)) (s : Suffix a xs (n+1)) (len : n < xs.length)
    (pos : 0 < n) : Hole a (exchange xs 0 n) 0 n 0 ∧ Suffix a (exchange xs 0 n) n := by
  have atVal := rank_exchange a (xs := xs) (i := 0) (by omega) len
  refine ⟨⟨Nat.zero_le _,pos,?_,?_⟩,?_⟩
  · intro i j hi ne e
    unfold Edge at e
    rw [atVal,atVal,ite_eq_right (by omega : j ≠ n),ite_eq_right (by omega : j ≠ 0),
      ite_eq_right (by omega : i ≠ n),ite_eq_right ne]
    exact heap i j hi ⟨e.1,by omega⟩
  · intro i j _ e _
    unfold Edge at e
    omega
  · intro i j ij nj hj
    by_cases eq : n = j
    · subst j
      rw [atVal,atVal,ite_eq_right (by omega : i ≠ n),ite_eq_left rfl]
      split <;> apply heap.maximum <;> omega
    · exact s.move len (by omega : 0 < n+1) (by omega : n < n+1) i j ij (by omega) hj


theorem complete (p : xs.Perm ys) (s : Suffix a xs n) (last : n < 2) :
    xs = sort a.epochs ys := by
  have pw : xs.Pairwise (fun i j => key a.epochs i ≤ key a.epochs j) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have h := s i j ij (by omega) hj
    rw [rank,rank,word_eq hi,word_eq hj] at h
    exact h
  have ps : (sort a.epochs ys).Pairwise (fun i j => key a.epochs i ≤ key a.epochs j) := by
    have h := List.pairwise_mergeSort (le := fun x y : ValidatorIndex =>
        decide (key a.epochs x ≤ key a.epochs y))
      (by simp;intro a b c h g;exact Nat.le_trans h g)
      (by simp;intro a b;exact Nat.le_total _ _) ys
    simpa [sort] using h
  refine List.Perm.eq_of_pairwise ?_ pw ps (p.trans (List.mergeSort_perm _ _).symm)
  intro x y _ _ h1 h2
  have hx := UInt64.toNat_lt x
  have hy := UInt64.toNat_lt y
  unfold key at h1 h2
  apply UInt64.toNat_inj.mp
  omega

inductive Encoding where
  | arm
  | amd
  | rv

inductive Touch where
  | quiet

  | epoch (v : ValidatorIndex)
  | count
  | rd (i : Nat)
  | wr (i : Nat)

abbrev Row := Nat × Touch

def Allowed (a : Args) : Touch → Prop
  | .quiet | .count => True
  | .epoch v => v ∈ a.xs
  | .rd i | .wr i => i < a.xs.length

def Checked (a : Args) (l : List Row) (n : Nat) :=
  l.length ≤ n ∧ ∀ r ∈ l, Allowed a r.2

inductive Mark where
  | p0
  | p1 (k n : Nat)
  | p2 (k n : Nat)
  | p3 (n : Nat)
  | p4 (n : Nat)
  | p5 (k n r : Nat)
  | p6 (k n r l : Nat)
  | p7 (k n r l : Nat)
  | p8 (k n r c : Nat)
  | p9 (k n r c : Nat)
  | p10 (k n : Nat)
  | p11

abbrev Obligation := Values → Mark → List Row → Prop

def beginSort : Encoding → List Row
  | .arm => [(0,.count), (1,.quiet)]
  | .amd => [(0,.count), (1,.quiet), (2,.quiet)]
  | .rv => [(0,.count), (1,.quiet)]

def testBuild : Encoding → List Row
  | .arm => [(2,.quiet)]
  | .amd => [(3,.quiet), (4,.quiet)]
  | .rv => [(2,.quiet)]

def startBuild : Encoding → List Row
  | .arm => [(3,.quiet), (4,.quiet), (5,.quiet)]
  | .amd => [(5,.quiet), (6,.quiet), (7,.quiet)]
  | .rv => [(3,.quiet), (4,.quiet), (5,.quiet)]

def testEnd : Encoding → List Row
  | .arm => [(6,.quiet), (7,.quiet)]
  | .amd => [(8,.quiet), (9,.quiet)]
  | .rv => [(6,.quiet), (7,.quiet)]

def pull (n : Nat) : Encoding → List Row
  | .arm => [(8,.quiet), (9,.rd 0), (10,.rd n), (11,.wr 0), (12,.wr n), (13,.quiet)]
  | .amd => [(10,.quiet), (11,.rd 0), (12,.rd n), (13,.wr 0), (14,.wr n), (15,.quiet)]
  | .rv => [(8,.quiet), (9,.rd 0), (10,.quiet), (11,.quiet), (12,.rd n), (13,.wr 0), (14,.wr n), (15,.quiet)]

def checkChild : Encoding → List Row
  | .arm => [(14,.quiet), (15,.quiet), (16,.quiet), (17,.quiet)]
  | .amd => [(16,.quiet), (17,.quiet), (18,.quiet)]
  | .rv => [(16,.quiet), (17,.quiet), (18,.quiet)]

def loadLeft (l : Nat) : Encoding → List Row
  | .arm => [(18,.rd l), (19,.quiet), (20,.quiet), (21,.quiet)]
  | .amd => [(19,.rd l), (20,.quiet), (21,.quiet), (22,.quiet)]
  | .rv => [(19,.quiet), (20,.quiet), (21,.rd l), (22,.quiet), (23,.quiet)]

def largerTiePath (xs : Values) (l : Nat) : Encoding → List Row
  | .arm => [(22,.rd (l+1)), (23,.quiet), (24,.epoch (word xs (l+1))), (25,.quiet), (26,.epoch (word xs l)), (27,.quiet), (28,.quiet), (29,.quiet), (30,.quiet), (31,.quiet)]
  | .amd => [(23,.rd (l+1)), (24,.quiet), (25,.epoch (word xs (l+1))), (26,.quiet), (27,.quiet), (28,.epoch (word xs l)), (29,.quiet), (30,.rd (l+1)), (31,.quiet), (32,.quiet), (33,.quiet), (34,.quiet), (35,.quiet)]
  | .rv => [(24,.rd (l+1)), (25,.quiet), (26,.quiet), (27,.epoch (word xs (l+1))), (28,.quiet), (29,.quiet), (30,.epoch (word xs l)), (31,.quiet), (32,.quiet), (33,.quiet), (34,.quiet), (35,.quiet), (36,.quiet)]

def largerDiffPath (xs : Values) (l : Nat) : Encoding → List Row
  | .arm => [(22,.rd (l+1)), (23,.quiet), (24,.epoch (word xs (l+1))), (25,.quiet), (26,.epoch (word xs l)), (27,.quiet), (28,.quiet), (30,.quiet), (31,.quiet)]
  | .amd => [(23,.rd (l+1)), (24,.quiet), (25,.epoch (word xs (l+1))), (26,.quiet), (27,.quiet), (28,.epoch (word xs l)), (29,.quiet), (30,.rd (l+1)), (31,.quiet), (33,.quiet), (34,.quiet), (35,.quiet)]
  | .rv => [(24,.rd (l+1)), (25,.quiet), (26,.quiet), (27,.epoch (word xs (l+1))), (28,.quiet), (29,.quiet), (30,.epoch (word xs l)), (31,.quiet), (34,.quiet), (35,.quiet), (36,.quiet)]

def smallerTiePath (xs : Values) (l : Nat) : Encoding → List Row
  | .arm => [(22,.rd (l+1)), (23,.quiet), (24,.epoch (word xs (l+1))), (25,.quiet), (26,.epoch (word xs l)), (27,.quiet), (28,.quiet), (29,.quiet), (30,.quiet), (31,.quiet)]
  | .amd => [(23,.rd (l+1)), (24,.quiet), (25,.epoch (word xs (l+1))), (26,.quiet), (27,.quiet), (28,.epoch (word xs l)), (29,.quiet), (30,.rd (l+1)), (31,.quiet), (32,.quiet), (33,.quiet)]
  | .rv => [(24,.rd (l+1)), (25,.quiet), (26,.quiet), (27,.epoch (word xs (l+1))), (28,.quiet), (29,.quiet), (30,.epoch (word xs l)), (31,.quiet), (32,.quiet), (33,.quiet), (34,.quiet)]

def smallerDiffPath (xs : Values) (l : Nat) : Encoding → List Row
  | .arm => [(22,.rd (l+1)), (23,.quiet), (24,.epoch (word xs (l+1))), (25,.quiet), (26,.epoch (word xs l)), (27,.quiet), (28,.quiet), (30,.quiet), (31,.quiet)]
  | .amd => [(23,.rd (l+1)), (24,.quiet), (25,.epoch (word xs (l+1))), (26,.quiet), (27,.quiet), (28,.epoch (word xs l)), (29,.quiet), (30,.rd (l+1)), (31,.quiet), (33,.quiet)]
  | .rv => [(24,.rd (l+1)), (25,.quiet), (26,.quiet), (27,.epoch (word xs (l+1))), (28,.quiet), (29,.quiet), (30,.epoch (word xs l)), (31,.quiet), (34,.quiet)]

def inOrderTiePath (xs : Values) (r c : Nat) : Encoding → List Row
  | .arm => [(32,.rd r), (33,.quiet), (34,.epoch (word xs r)), (35,.quiet), (36,.epoch (word xs c)), (37,.quiet), (38,.quiet), (39,.quiet), (40,.quiet)]
  | .amd => [(36,.rd r), (37,.quiet), (38,.epoch (word xs r)), (39,.quiet), (40,.quiet), (41,.epoch (word xs c)), (42,.quiet), (43,.rd r), (44,.quiet), (45,.quiet), (46,.quiet)]
  | .rv => [(37,.quiet), (38,.quiet), (39,.rd r), (40,.quiet), (41,.quiet), (42,.epoch (word xs r)), (43,.quiet), (44,.quiet), (45,.epoch (word xs c)), (46,.quiet), (47,.quiet), (48,.quiet), (49,.quiet)]

def inOrderDiffPath (xs : Values) (r c : Nat) : Encoding → List Row
  | .arm => [(32,.rd r), (33,.quiet), (34,.epoch (word xs r)), (35,.quiet), (36,.epoch (word xs c)), (37,.quiet), (38,.quiet), (40,.quiet)]
  | .amd => [(36,.rd r), (37,.quiet), (38,.epoch (word xs r)), (39,.quiet), (40,.quiet), (41,.epoch (word xs c)), (42,.quiet), (43,.rd r), (44,.quiet), (46,.quiet)]
  | .rv => [(37,.quiet), (38,.quiet), (39,.rd r), (40,.quiet), (41,.quiet), (42,.epoch (word xs r)), (43,.quiet), (44,.quiet), (45,.epoch (word xs c)), (46,.quiet), (49,.quiet)]

def needsSwapTiePath (xs : Values) (r c : Nat) : Encoding → List Row
  | .arm => [(32,.rd r), (33,.quiet), (34,.epoch (word xs r)), (35,.quiet), (36,.epoch (word xs c)), (37,.quiet), (38,.quiet), (39,.quiet), (40,.quiet)]
  | .amd => [(36,.rd r), (37,.quiet), (38,.epoch (word xs r)), (39,.quiet), (40,.quiet), (41,.epoch (word xs c)), (42,.quiet), (43,.rd r), (44,.quiet), (45,.quiet), (46,.quiet)]
  | .rv => [(37,.quiet), (38,.quiet), (39,.rd r), (40,.quiet), (41,.quiet), (42,.epoch (word xs r)), (43,.quiet), (44,.quiet), (45,.epoch (word xs c)), (46,.quiet), (47,.quiet), (48,.quiet), (49,.quiet)]

def needsSwapDiffPath (xs : Values) (r c : Nat) : Encoding → List Row
  | .arm => [(32,.rd r), (33,.quiet), (34,.epoch (word xs r)), (35,.quiet), (36,.epoch (word xs c)), (37,.quiet), (38,.quiet), (40,.quiet)]
  | .amd => [(36,.rd r), (37,.quiet), (38,.epoch (word xs r)), (39,.quiet), (40,.quiet), (41,.epoch (word xs c)), (42,.quiet), (43,.rd r), (44,.quiet), (46,.quiet)]
  | .rv => [(37,.quiet), (38,.quiet), (39,.rd r), (40,.quiet), (41,.quiet), (42,.epoch (word xs r)), (43,.quiet), (44,.quiet), (45,.epoch (word xs c)), (46,.quiet), (49,.quiet)]

def promote (r c : Nat) : Encoding → List Row
  | .arm => [(41,.wr r), (42,.wr c), (43,.quiet), (44,.quiet)]
  | .amd => [(47,.wr r), (48,.wr c), (49,.quiet), (50,.quiet)]
  | .rv => [(50,.wr r), (51,.quiet), (52,.quiet), (53,.wr c), (54,.quiet), (55,.quiet)]

def again : Encoding → List Row
  | .arm => [(45,.quiet)]
  | .amd => [(51,.quiet)]
  | .rv => [(56,.quiet)]

def finishSort : Encoding → List Row
  | .arm => [(46,.quiet), (47,.quiet)]
  | .amd => [(52,.quiet), (53,.quiet)]
  | .rv => [(57,.quiet), (58,.quiet)]

structure Steps (a : Args) (enc : Encoding) (W : Obligation) : Prop where
  beginRun
    {tail : List Row} (rest : W a.xs (.p1 (a.xs.length/2) a.xs.length) tail) :
    W a.xs (.p0) (beginSort enc ++ tail)
  buildMore {xs : Values} {k n : Nat}
    (h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : W xs (.p2 k n) tail) :
    W xs (.p1 (k+1) n) (testBuild enc ++ tail)
  buildDone {xs : Values} {n : Nat}
    {tail : List Row} (rest : W xs (.p3 n) tail) :
    W xs (.p1 0 n) (testBuild enc ++ tail)
  decStart {xs : Values} {k n : Nat}
    (h0 : k+1 ≤ a.xs.length)
    {tail : List Row} (rest : W xs (.p5 k n k) tail) :
    W xs (.p2 k n) (startBuild enc ++ tail)
  small {xs : Values} {n : Nat}
    (h0 : n < 2)
    {tail : List Row} (rest : W xs (.p11) tail) :
    W xs (.p3 n) (testEnd enc ++ tail)
  unsorted {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : W xs (.p4 n) tail) :
    W xs (.p3 (n+1)) (testEnd enc ++ tail)
  removeMax {xs : Values} {n : Nat}
    (h0 : 0 < n) (h1 : n < a.xs.length)
    {tail : List Row} (rest : W (exchange xs 0 n) (.p5 0 n 0) tail) :
    W xs (.p4 n) (pull n enc ++ tail)
  leaf {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : r < n) (h2 : n ≤ 2*r+1)
    {tail : List Row} (rest : W xs (.p10 k n) tail) :
    W xs (.p5 k n r) (checkChild enc ++ tail)
  hasLeft {xs : Values} {k n r : Nat}
    (h0 : n ≤ a.xs.length) (h1 : 2*r+1 < n)
    {tail : List Row} (rest : W xs (.p6 k n r (2*r+1)) tail) :
    W xs (.p5 k n r) (checkChild enc ++ tail)
  onlyLeft {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l < n) (h2 : n ≤ l+1)
    {tail : List Row} (rest : W xs (.p8 k n r l) tail) :
    W xs (.p6 k n r l) (loadLeft l enc ++ tail)
  both {xs : Values} {k n r l : Nat}
    (h0 : n ≤ a.xs.length) (h1 : l+1 < n)
    {tail : List Row} (rest : W xs (.p7 k n r l) tail) :
    W xs (.p6 k n r l) (loadLeft l enc ++ tail)
  largerTie {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) = epoch a xs l)
    {tail : List Row} (rest : W xs (.p8 k n r (l+1)) tail) :
    W xs (.p7 k n r l) (largerTiePath xs l enc ++ tail)
  largerDiff {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) ≠ epoch a xs l)
    {tail : List Row} (rest : W xs (.p8 k n r (l+1)) tail) :
    W xs (.p7 k n r l) (largerDiffPath xs l enc ++ tail)
  smallerTie {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) = epoch a xs l)
    {tail : List Row} (rest : W xs (.p8 k n r l) tail) :
    W xs (.p7 k n r l) (smallerTiePath xs l enc ++ tail)
  smallerDiff {xs : Values} {k n r l : Nat}
    (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) ≠ epoch a xs l)
    {tail : List Row} (rest : W xs (.p8 k n r l) tail) :
    W xs (.p7 k n r l) (smallerDiffPath xs l enc ++ tail)
  inOrderTie {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r = epoch a xs c)
    {tail : List Row} (rest : W xs (.p10 k n) tail) :
    W xs (.p8 k n r c) (inOrderTiePath xs r c enc ++ tail)
  inOrderDiff {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r ≠ epoch a xs c)
    {tail : List Row} (rest : W xs (.p10 k n) tail) :
    W xs (.p8 k n r c) (inOrderDiffPath xs r c enc ++ tail)
  needsSwapTie {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r = epoch a xs c)
    {tail : List Row} (rest : W xs (.p9 k n r c) tail) :
    W xs (.p8 k n r c) (needsSwapTiePath xs r c enc ++ tail)
  needsSwapDiff {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r ≠ epoch a xs c)
    {tail : List Row} (rest : W xs (.p9 k n r c) tail) :
    W xs (.p8 k n r c) (needsSwapDiffPath xs r c enc ++ tail)
  swapDown {xs : Values} {k n r c : Nat}
    (h0 : r < a.xs.length) (h1 : c < a.xs.length)
    {tail : List Row} (rest : W (exchange xs r c) (.p5 k n c) tail) :
    W xs (.p9 k n r c) (promote r c enc ++ tail)
  restart {xs : Values} {k n : Nat}
    {tail : List Row} (rest : W xs (.p1 k n) tail) :
    W xs (.p10 k n) (again enc ++ tail)
  exitSort :
    W (sort a.epochs a.xs) (.p11) (finishSort enc)


def Route (a : Args) (enc : Encoding) (xs : Values) (p : Mark) (fuel : Nat) : Prop :=
  ∃ l, Checked a l fuel ∧ ∀ W, Steps a enc W → W xs p l

variable {enc : Encoding} {fuel fuel' : Nat} {p : Mark}

theorem Route.weaken (h : Route a enc xs p fuel) (hf : fuel ≤ fuel') :
    Route a enc xs p fuel' := by
  obtain ⟨l,⟨cost,ok⟩,run⟩ := h
  exact ⟨l,⟨Nat.le_trans cost hf,ok⟩,run⟩

private theorem concat {l t : List Row} (hl : Checked a l n) (ht : Checked a t fuel)
    (le : n+fuel ≤ fuel') : Checked a (l++t) fuel' :=
  ⟨by rw [List.length_append];exact Nat.le_trans (Nat.add_le_add hl.1 ht.1) le, by
    intro x hx;rcases List.mem_append.mp hx with hx|hx
    · exact hl.2 _ hx
    · exact ht.2 _ hx⟩

theorem Route.beginRun
    (rest : Route a enc a.xs (.p1 (a.xs.length/2) a.xs.length) fuel) (le : 3+fuel ≤ fuel') :
    Route a enc a.xs (.p0) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨beginSort enc ++ tail,concat (n := 3) ?_ ok le,fun W st => st.beginRun (run W st)⟩
  cases enc <;> simp [Checked,Allowed,beginSort] <;> omega

theorem Route.buildMore {k n : Nat} (h0 : k+1 ≤ a.xs.length)
    (rest : Route a enc xs (.p2 k n) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc xs (.p1 (k+1) n) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨testBuild enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.buildMore h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,testBuild] <;> omega

theorem Route.buildDone {n : Nat}
    (rest : Route a enc xs (.p3 n) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc xs (.p1 0 n) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨testBuild enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.buildDone (run W st)⟩
  cases enc <;> simp [Checked,Allowed,testBuild] <;> omega

theorem Route.decStart {k n : Nat} (h0 : k+1 ≤ a.xs.length)
    (rest : Route a enc xs (.p5 k n k) fuel) (le : 3+fuel ≤ fuel') :
    Route a enc xs (.p2 k n) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨startBuild enc ++ tail,concat (n := 3) ?_ ok le,fun W st => st.decStart h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,startBuild] <;> omega

theorem Route.small {n : Nat} (h0 : n < 2)
    (rest : Route a enc xs (.p11) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc xs (.p3 n) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨testEnd enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.small h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,testEnd] <;> omega

theorem Route.unsorted {n : Nat} (h0 : 0 < n) (h1 : n < a.xs.length)
    (rest : Route a enc xs (.p4 n) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc xs (.p3 (n+1)) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨testEnd enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.unsorted h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,testEnd] <;> omega

theorem Route.removeMax {n : Nat} (h0 : 0 < n) (h1 : n < a.xs.length)
    (rest : Route a enc (exchange xs 0 n) (.p5 0 n 0) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc xs (.p4 n) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨pull n enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.removeMax h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,pull] <;> omega

theorem Route.leaf {k n r : Nat} (h0 : n ≤ a.xs.length) (h1 : r < n) (h2 : n ≤ 2*r+1)
    (rest : Route a enc xs (.p10 k n) fuel) (le : 4+fuel ≤ fuel') :
    Route a enc xs (.p5 k n r) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨checkChild enc ++ tail,concat (n := 4) ?_ ok le,fun W st => st.leaf h0 h1 h2 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,checkChild] <;> omega

theorem Route.hasLeft {k n r : Nat} (h0 : n ≤ a.xs.length) (h1 : 2*r+1 < n)
    (rest : Route a enc xs (.p6 k n r (2*r+1)) fuel) (le : 4+fuel ≤ fuel') :
    Route a enc xs (.p5 k n r) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨checkChild enc ++ tail,concat (n := 4) ?_ ok le,fun W st => st.hasLeft h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,checkChild] <;> omega

theorem Route.onlyLeft {k n r l : Nat} (h0 : n ≤ a.xs.length) (h1 : l < n) (h2 : n ≤ l+1)
    (rest : Route a enc xs (.p8 k n r l) fuel) (le : 5+fuel ≤ fuel') :
    Route a enc xs (.p6 k n r l) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨loadLeft l enc ++ tail,concat (n := 5) ?_ ok le,fun W st => st.onlyLeft h0 h1 h2 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,loadLeft] <;> omega

theorem Route.both {k n r l : Nat} (h0 : n ≤ a.xs.length) (h1 : l+1 < n)
    (rest : Route a enc xs (.p7 k n r l) fuel) (le : 5+fuel ≤ fuel') :
    Route a enc xs (.p6 k n r l) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨loadLeft l enc ++ tail,concat (n := 5) ?_ ok le,fun W st => st.both h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,loadLeft] <;> omega

theorem Route.largerTie {k n r l : Nat} (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) = epoch a xs l)
    (rest : Route a enc xs (.p8 k n r (l+1)) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p7 k n r l) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨largerTiePath xs l enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.largerTie h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,largerTiePath,h2,h3] <;> omega

theorem Route.largerDiff {k n r l : Nat} (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) ≠ epoch a xs l)
    (rest : Route a enc xs (.p8 k n r (l+1)) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p7 k n r l) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨largerDiffPath xs l enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.largerDiff h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,largerDiffPath,h2,h3] <;> omega

theorem Route.smallerTie {k n r l : Nat} (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) = epoch a xs l)
    (rest : Route a enc xs (.p8 k n r l) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p7 k n r l) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨smallerTiePath xs l enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.smallerTie h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,smallerTiePath,h2,h3] <;> omega

theorem Route.smallerDiff {k n r l : Nat} (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs) (h4 : epoch a xs (l+1) ≠ epoch a xs l)
    (rest : Route a enc xs (.p8 k n r l) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p7 k n r l) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨smallerDiffPath xs l enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.smallerDiff h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,smallerDiffPath,h2,h3] <;> omega

theorem Route.inOrderTie {k n r c : Nat} (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r = epoch a xs c)
    (rest : Route a enc xs (.p10 k n) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p8 k n r c) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨inOrderTiePath xs r c enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.inOrderTie h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,inOrderTiePath,h2,h3] <;> omega

theorem Route.inOrderDiff {k n r c : Nat} (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r ≠ epoch a xs c)
    (rest : Route a enc xs (.p10 k n) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p8 k n r c) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨inOrderDiffPath xs r c enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.inOrderDiff h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,inOrderDiffPath,h2,h3] <;> omega

theorem Route.needsSwapTie {k n r c : Nat} (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r = epoch a xs c)
    (rest : Route a enc xs (.p9 k n r c) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p8 k n r c) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨needsSwapTiePath xs r c enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.needsSwapTie h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,needsSwapTiePath,h2,h3] <;> omega

theorem Route.needsSwapDiff {k n r c : Nat} (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs) (h4 : epoch a xs r ≠ epoch a xs c)
    (rest : Route a enc xs (.p9 k n r c) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p8 k n r c) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨needsSwapDiffPath xs r c enc ++ tail,concat (n := 13) ?_ ok le,fun W st => st.needsSwapDiff h0 h1 h2 h3 h4 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,needsSwapDiffPath,h2,h3] <;> omega

theorem Route.swapDown {k n r c : Nat} (h0 : r < a.xs.length) (h1 : c < a.xs.length)
    (rest : Route a enc (exchange xs r c) (.p5 k n c) fuel) (le : 6+fuel ≤ fuel') :
    Route a enc xs (.p9 k n r c) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨promote r c enc ++ tail,concat (n := 6) ?_ ok le,fun W st => st.swapDown h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,promote] <;> omega

theorem Route.restart {k n : Nat}
    (rest : Route a enc xs (.p1 k n) fuel) (le : 1+fuel ≤ fuel') :
    Route a enc xs (.p10 k n) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨again enc ++ tail,concat (n := 1) ?_ ok le,fun W st => st.restart (run W st)⟩
  cases enc <;> simp [Checked,Allowed,again] <;> omega

theorem Route.exitSort
    (le : 2 ≤ fuel') :
    Route a enc (sort a.epochs a.xs) (.p11) fuel' := by
  refine ⟨finishSort enc,?_,fun W st => st.exitSort⟩
  cases enc <;> simp [Checked,Allowed,finishSort] <;> omega

theorem Route.larger {k n r l : Nat} (h0 : l+1 < a.xs.length) (h1 : rank a xs l < rank a xs (l+1)) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs)
    (rest : Route a enc xs (.p8 k n r (l+1)) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p7 k n r l) fuel' := by
  by_cases h : epoch a xs (l+1) = epoch a xs l
  · exact Route.largerTie h0 h1 h2 h3 h rest le
  · exact Route.largerDiff h0 h1 h2 h3 h rest le

theorem Route.smaller {k n r l : Nat} (h0 : l+1 < a.xs.length) (h1 : rank a xs (l+1) ≤ rank a xs l) (h2 : word xs (l+1) ∈ a.xs) (h3 : word xs l ∈ a.xs)
    (rest : Route a enc xs (.p8 k n r l) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p7 k n r l) fuel' := by
  by_cases h : epoch a xs (l+1) = epoch a xs l
  · exact Route.smallerTie h0 h1 h2 h3 h rest le
  · exact Route.smallerDiff h0 h1 h2 h3 h rest le

theorem Route.inOrder {k n r c : Nat} (h0 : r < a.xs.length) (h1 : rank a xs c ≤ rank a xs r) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs)
    (rest : Route a enc xs (.p10 k n) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p8 k n r c) fuel' := by
  by_cases h : epoch a xs r = epoch a xs c
  · exact Route.inOrderTie h0 h1 h2 h3 h rest le
  · exact Route.inOrderDiff h0 h1 h2 h3 h rest le

theorem Route.needsSwap {k n r c : Nat} (h0 : r < a.xs.length) (h1 : rank a xs r < rank a xs c) (h2 : word xs r ∈ a.xs) (h3 : word xs c ∈ a.xs)
    (rest : Route a enc xs (.p9 k n r c) fuel) (le : 13+fuel ≤ fuel') :
    Route a enc xs (.p8 k n r c) fuel' := by
  by_cases h : epoch a xs r = epoch a xs c
  · exact Route.needsSwapTie h0 h1 h2 h3 h rest le
  · exact Route.needsSwapDiff h0 h1 h2 h3 h rest le


private theorem sift {ticks : Nat} (len : n ≤ a.xs.length) (pr : xs.Perm a.xs)
    (sx : Suffix a xs n) (hole : Hole a xs k n r)
    (after : ∀ ys, ys.Perm a.xs → Suffix a ys n → Heap a ys k n →
      Route a enc ys (.p10 k n) fuel)
    (limit : n-r ≤ ticks) :
    Route a enc xs (.p5 k n r) (fuel + 64*ticks) := by
  induction ticks generalizing xs r with
  | zero => have := hole.upper;omega
  | succ ticks ih =>
    have hr := hole.upper
    have eq := pr.length_eq
    have mem (i : Nat) (hi : i < n) : word xs i ∈ a.xs := by
      apply pr.mem_iff.mp
      rw [word_eq (by omega : i < xs.length)]
      apply List.getElem_mem
    by_cases no : n ≤ 2*r+1
    · have full := hole.fill (by intro i e;unfold Edge at e;omega)
      exact Route.leaf len hr no (after xs pr sx full) (by omega)
    have choose (c : Nat) (hc : Edge n r c)
        (top : ∀ j, Edge n r j → rank a xs j ≤ rank a xs c) :
        Route a enc xs (.p8 k n r c) (fuel + 64*ticks + 25) := by
      have small := hc.2
      by_cases ok : rank a xs c ≤ rank a xs r
      · have full := hole.fill (fun j e => Nat.le_trans (top j e) ok)
        exact Route.inOrder (by omega) ok (mem _ hr) (mem _ small) (after xs pr sx full) (by omega)
      have sw := (exchange_perm (xs := xs) (i := r) (j := c) (by omega) (by omega)).trans pr
      have next := ih sw (sx.move (by omega) hr small)
        (hole.move (by omega) hc top (by omega)) (by unfold Edge at hc;omega)
      exact Route.needsSwap (by omega) (Nat.lt_of_not_ge ok) (mem _ hr) (mem _ small)
        (Route.swapDown (by omega) (by omega) next (Nat.le_refl _)) (by omega)
    by_cases only : n ≤ 2*r+1+1
    · have l := choose (2*r+1) ⟨Or.inl rfl,by omega⟩ (by
        intro j e
        have : j = 2*r+1 := by unfold Edge at e;omega
        rw [this];exact Nat.le_refl _)
      exact Route.hasLeft len (by omega) (Route.onlyLeft len (by omega) only l
        (Nat.le_refl _)) (by omega)
    by_cases big : rank a xs (2*r+1) < rank a xs (2*r+1+1)
    · have right := choose (2*r+1+1) ⟨Or.inr (by omega),by omega⟩ (by
        intro j e
        rcases e.1 with h|h
        · rw [h];exact Nat.le_of_lt big
        · rw [show j = 2*r+1+1 by omega];exact Nat.le_refl _)
      exact Route.hasLeft len (by omega) (Route.both len (by omega)
        (Route.larger (by omega) big (mem _ (by omega)) (mem _ (by omega)) right (Nat.le_refl _)) (Nat.le_refl _)) (by omega)
    · have left := choose (2*r+1) ⟨Or.inl rfl,by omega⟩ (by
        intro j e
        rcases e.1 with h|h
        · rw [h];exact Nat.le_refl _
        · rw [show j = 2*r+1+1 by omega];omega)
      exact Route.hasLeft len (by omega) (Route.both len (by omega)
        (Route.smaller (by omega) (Nat.le_of_not_gt big) (mem _ (by omega)) (mem _ (by omega)) left (Nat.le_refl _))
        (Nat.le_refl _)) (by omega)

private def price (a : Args) := 128*(a.xs.length+1)

private theorem loop (enc : Encoding) {rounds : Nat} (len : n ≤ a.xs.length)
    (pr : xs.Perm a.xs) (sx : Suffix a xs n) (hp : Heap a xs k n)
    (hk : k ≤ n) (limit : k+n ≤ rounds) :
    Route a enc xs (.p1 k n) (rounds*price a + 8) := by
  induction rounds generalizing xs k n with
  | zero =>
    have z : k = 0 := by omega
    subst k
    rw [complete pr sx (by omega)]
    exact Route.buildDone (Route.small (by omega) (Route.exitSort (Nat.le_refl _))
      (Nat.le_refl _)) (by omega)
  | succ rounds ih =>
    rw [Nat.succ_mul]
    cases k with
    | succ k =>
      have after : ∀ ys : Values, ys.Perm a.xs → Suffix a ys n → Heap a ys k n →
          Route a enc ys (.p10 k n) (1+(rounds*price a+8)) :=
        fun ys per sy hy => Route.restart (ih len per sy hy (by omega) (by omega))
          (Nat.le_refl _)
      have run := sift len pr sx (startHole hp hk) after (Nat.le_refl _)
      exact Route.buildMore (by omega) (Route.decStart (by omega) run (Nat.le_refl _))
        (by unfold price;omega)
    | zero =>
      by_cases done : n < 2
      · rw [complete pr sx done]
        exact Route.buildDone (Route.small done (Route.exitSort (Nat.le_refl _))
          (Nat.le_refl _)) (by omega)
      cases n with
      | zero => omega
      | succ n =>
        have eq := pr.length_eq
        obtain ⟨hole,tail⟩ := extract hp sx (by omega) (by omega)
        have per := (exchange_perm (xs := xs) (i := 0) (j := n) (by omega) (by omega)).trans pr
        have after : ∀ ys : Values, ys.Perm a.xs → Suffix a ys n → Heap a ys 0 n →
            Route a enc ys (.p10 0 n) (1+(rounds*price a+8)) :=
          fun ys py sy hy => Route.restart (ih (by omega) py sy hy (Nat.zero_le _) (by omega))
            (Nat.le_refl _)
        have run := sift (by omega) per tail hole after (Nat.le_refl _)
        exact Route.buildDone (Route.unsorted (by omega) len
          (Route.removeMax (by omega) len run (Nat.le_refl _)) (Nat.le_refl _))
          (by unfold price;omega)

/-- The same checked instruction and memory trace works for any valid
execution with these public inputs, including any placement of the code. -/
theorem route (a : Args) (enc : Encoding) : Route a enc a.xs .p0 (budget a) := by
  have run := loop enc (a := a) (rounds := 2*a.xs.length) (Nat.le_refl _)
    (List.Perm.refl a.xs) (by intro i j _ h l;omega) (startHeap a _) (by omega) (by omega)
  apply Route.beginRun run
  have h : budget a = (2*a.xs.length+2)*price a := by
    unfold budget price
    rw [← Nat.mul_assoc]
    congr 1
    omega
  rw [h,Nat.add_mul]
  unfold price
  omega

variable {m b b' : Memory}

theorem Entry.sizeBound (he : Entry m a) : a.xs.length ≤ 2^61 := by
  have h := he.entriesFit
  unfold Fits at h
  omega

theorem cellFit (he : Entry m a) (hi : i < a.xs.length) : Fits (cell a i) 8 := by
  have h := he.entriesFit
  unfold Fits at h ⊢
  unfold cell
  omega

theorem inside (hi : i < a.xs.length) {q : Address} (hq : Within (cell a i) 8 q) :
    Writable a q := by
  unfold Writable Within
  unfold Within cell at hq
  omega

theorem atCell (he : Entry m a) (hi : i < a.xs.length) {j : Nat} (hj : j < 8) :
    Within (cell a i) 8 (addr (cell a i + j)) := by
  have hf := cellFit he hi
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Kept (m : Memory) (a : Args) (xs : Values) (b : Memory) : Prop where
  length : xs.length = a.xs.length
  data : Stored b a xs
  frame : ∀ p, ¬Writable a p → b p = m p

theorem Kept.start (he : Entry m a) (hm : ∀ p, b p = m p) : Kept m a a.xs b :=
  ⟨rfl,funext hm ▸ he.data,fun p _ => hm p⟩

theorem Kept.read (h : Kept m a xs b) (hi : i < a.xs.length) :
    u64At b (cell a i) = val xs i := by
  rw [← h.length] at hi
  rw [val,word_eq hi,h.data _ hi]

theorem Kept.put (h : Kept m a xs b) (he : Entry m a) (hi : i < a.xs.length)
    (x : ValidatorIndex) (written : u64At b' (cell a i) = x.toNat)
    (rest : ∀ p, ¬Within (cell a i) 8 p → b' p = b p) :
    Kept m a (xs.set i x) b' := by
  have len := h.length
  refine ⟨by simp [len],?_,?_⟩
  · intro j hj
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    next eq => subst j;exact written
    next ne =>
      rw [← h.data j hj]
      apply GetMaxPayloadGasLimit.u64At_congr
      intro k hk
      apply rest
      have q := atCell he (i := j) (by omega) hk
      unfold Within cell at q ⊢
      omega
  · intro p hp
    exact (rest p (fun q => hp (inside hi q))).trans (h.frame p hp)

theorem half (n : Nat) (h : n < 2^64) :
    addr n >>> (1 : Nat) = addr (n/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

theorem stride (n : Nat) : addr n <<< (3 : Nat) = addr (8*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  simp [Nat.mul_comm,Nat.mul_mod_mod]

theorem double (n : Nat) : addr n <<< (1 : Nat) = addr (2*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  simp [Nat.mul_comm,Nat.mul_mod_mod]

theorem pred (n : Nat) : addr (n+1) - 1 = addr n := by
  rw [show addr (n+1) = addr n + 1 from BitVec.ofNat_add ..]
  bv_omega


/-- One witness for both runs of each relational trace obligation.
Existence and all bounds were proved above without a machine assumption. -/
noncomputable def schedule (a : Args) (enc : Encoding) : List Row :=
  Classical.choose (route a enc)

theorem scheduleOk (a : Args) (enc : Encoding) : Checked a (schedule a enc) (budget a) :=
  (Classical.choose_spec (route a enc)).1

theorem scheduleRun (st : Steps a enc W) : W a.xs .p0 (schedule a enc) :=
  (Classical.choose_spec (route a enc)).2 W st

theorem slotFit (he : Entry m a) {x : ValidatorIndex} (hx : x ∈ a.xs) : Fits (slot a x.toNat) 8 := by
  have len := he.tableFit
  have hi := he.indices _ hx
  unfold Fits at len ⊢
  unfold slot
  omega

theorem inTable {x : ValidatorIndex} (he : Entry m a) (hx : x ∈ a.xs)
    {q : Address} (hq : Within (slot a x.toNat) 8 q) : Within a.table (128*a.countV) q := by
  have hi := he.indices _ hx
  unfold Within slot at hq
  unfold Within
  omega

theorem Kept.field (h : Kept m a xs b) (he : Entry m a) (hi : word xs i ∈ a.xs) :
    u64At b (slot a (val xs i)) = epoch a xs i := by
  unfold epoch val
  rw [← he.fields _ (he.indices _ hi)]
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  have hf := slotFit he hi
  unfold Fits at hf
  have valid := he.indices _ hi
  have sep := he.separate
  unfold Apart at sep
  unfold Writable Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold slot at hf ⊢
  omega

theorem strideV (n : Nat) : addr n <<< (7 : Nat) = addr (128*n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  simp [Nat.mul_comm,Nat.mul_mod_mod]

theorem compareKey (a : Args) (xs : Values) (i j : Nat) :
    rank a xs i ≤ rank a xs j ↔ epoch a xs i < epoch a xs j ∨
      epoch a xs i = epoch a xs j ∧ val xs i ≤ val xs j :=
  keyOrder _ _ _ _ (val_lt xs i) (val_lt xs j)
end Lantern.Reference.SortByEligibility
