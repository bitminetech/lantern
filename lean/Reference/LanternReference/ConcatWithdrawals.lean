import LanternReference.GetBalanceAfterWithdrawals
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.ConcatWithdrawals

open Lantern.Models Lantern.Contract
open GetBalanceAfterWithdrawals (withdrawalsAt withdrawalAt toEthLibPreset)

structure Args where
  preset : Preset
  prior : Nat
  extra : Nat
  out : Nat
  first : Nat
  second : Nat
  priorBytes : Nat
  extraBytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.prior,a.extra,a.out]
def limit (p : Preset) := (toEthLibPreset p).MAX_WITHDRAWALS_PER_PAYLOAD.toNat
def room (p : Preset) := 24 + 48 * limit p
def total (a : Args) := a.first+a.second
def used (a : Args) := 24+48*total a
def input (a : Args) (side : Bool) := if side then a.extra else a.prior
def count (a : Args) (side : Bool) := if side then a.second else a.first
def size (a : Args) (side : Bool) := if side then a.extraBytes else a.priorBytes
def src (a : Args) (side : Bool) := input a side + 24
def span (a : Args) (side : Bool) := 48 * count a side
def dst (a : Args) (side : Bool) := a.out + 24 + (if side then 48*a.first else 0)

structure ListEntry (m : Memory) (b n len : Nat) : Prop where
  fits : Fits b len
  aligned : b % 8 = 0
  extent : 24 + 48 * n ≤ len
  bytes : u64At m b = len
  offset : u64At m (b+8) = 24
  length : u64At m (b+16) = n

structure Entry (m : Memory) (a : Args) : Prop where
  prior : ListEntry m a.prior a.first a.priorBytes
  extra : ListEntry m a.extra a.second a.extraBytes
  outFit : Fits a.out (room a.preset)
  aligned : a.out % 8 = 0
  enough : total a ≤ limit a.preset
  apart : Apart a.out (room a.preset) a.prior a.priorBytes
  other : Apart a.out (room a.preset) a.extra a.extraBytes

def Readable (a : Args) (q : Address) :=
  Within a.prior a.priorBytes q ∨ Within a.extra a.extraBytes q

def Writable (a : Args) (q : Address) := Within a.out (used a) q

/-- The exact operation in the three pinned ETHLIB withdrawal sweeps. -/
def ref (m : Memory) (a : Args) : Array EthLib.Consensus.Withdrawal :=
  withdrawalsAt m a.prior ++ withdrawalsAt m a.extra

structure Header (a : Args) (f : Memory) : Prop where
  capacity : HoldsU64 f a.out (room a.preset)
  offset : HoldsU64 f (a.out+8) 24
  length : HoldsU64 f (a.out+16) (total a)

def Prefix (m : Memory) (a : Args) (f : Memory) (side : Bool) (n : Nat) :=
  ∀ j < n, f (addr (dst a side+j)) = m (addr (src a side+j))

def result (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  st = Status.OK ∧ Header a f ∧ Prefix m a f false (span a false) ∧
    Prefix m a f true (span a true) ∧ withdrawalsAt f a.out = ref m a

def Post (m : Memory) (a : Args) (st : Nat) (f : Memory) :=
  result m a st f ∧ ∀ q, ¬Writable a q → f q = m q

def spec : Spec Args where
  name := "lantern_concat_withdrawals"
  entry := Entry
  readable := fun _ => Readable
  writable := fun _ => Writable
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



theorem small (p : Preset) : limit p ≤ 16 := by cases p <;> decide

variable {m f g : Memory} {a : Args}

theorem bounds (he : Entry m a) :
    total a ≤ 16 ∧ used a ≤ room a.preset ∧ a.out+room a.preset ≤ 2^64 ∧ room a.preset < 2^64 := by
  have := small a.preset
  have := he.enough
  have fit := he.outFit
  unfold Fits room at fit
  unfold room used
  omega

theorem inputs (he : Entry m a) (b : Bool) :
    ListEntry m (input a b) (count a b) (size a b) := by
  cases b
  · exact he.prior
  · exact he.extra

theorem outs (he : Entry m a) (b : Bool) :
    a.out + 24 ≤ dst a b ∧ dst a b + span a b ≤ a.out+used a ∧ dst a b % 8 = 0 := by
  have := he.aligned
  cases b <;> simp only [dst,span,count,used,total,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem readable (a : Args) (b : Bool) (q) (h : Within (input a b) (size a b) q) :
    Readable a q := by cases b;exact .inl h;exact .inr h

theorem separated (he : Entry m a) (q) (h : Readable a q) : ¬Writable a q := by
  have l := he.apart
  have r := he.other
  have := bounds he
  unfold Apart at l r
  unfold Readable Within at h
  unfold Writable Within
  omega

theorem allow (he : Entry m a) {b : Bool} {i : Nat} (le : i+8 ≤ span a b) (q)
    (h : Within (dst a b+i) 8 q) : Writable a q := by
  have := outs he b
  unfold Within at h
  unfold Writable Within
  omega

structure Copied (m : Memory) (a : Args) (f : Memory) (b : Bool) (n : Nat) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  head : Header a f
  first : b = true → Prefix m a f false (span a false)
  prefixBytes : Prefix m a f b n

structure Write (m : Memory) (p v : Nat) (f : Memory) : Prop where
  holds : HoldsU64 f p v
  frame : ∀ q, ¬Within p 8 q → f q = m q

private theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]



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





theorem allowHeader (a : Args) {i : Nat} (le : i+8 ≤ 24) (q)
    (h : Within (a.out+i) 8 q) : Writable a q := by
  unfold Within at h
  unfold Writable Within used
  omega

theorem start {u v : Memory} (he : Entry m a)
    (x : Write m a.out (room a.preset) u) (y : Write u (a.out+8) 24 v)
    (z : Write v (a.out+16) (total a) f) : Copied m a f false 0 := by
  have h := bounds he
  have b : 24 ≤ used a := Nat.le_add_right ..
  refine ⟨?_,⟨⟨x.holds.1,?_⟩,⟨y.holds.1,?_⟩,z.holds⟩,by simp,fun _ hi => by omega⟩
  · intro q hq
    rw [z.frame _ (fun hw => hq (allowHeader a (by decide : 16+8 ≤ 24) q hw)),
      y.frame _ (fun hw => hq (allowHeader a (by decide : 8+8 ≤ 24) q hw)),
      x.frame _ (fun hw => hq (allowHeader a (by decide : 0+8 ≤ 24) q hw))]
  · refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) x.holds.2
    intro j hj
    refine (z.frame _ ?_).trans (y.frame _ ?_)
    all_goals unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  · refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) y.holds.2
    intro j hj
    apply z.frame
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem equalWord (he : Entry m a) {b side : Bool} {n i : Nat} (h : Copied m a f b n)
    (le : i+8 ≤ size a side) :
    u64At f (input a side+i) = u64At m (input a side+i) := by
  have fit := (inputs he side).fits
  unfold Fits at fit
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.frame
  apply separated he
  apply readable a side
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem dataWord (he : Entry m a) {b : Bool} {n : Nat} (h : Copied m a f b n)
    (le : n+8 ≤ span a b) :
    u64At f (src a b+n) = u64At m (src a b+n) := by
  have cap := (inputs he b).extent
  unfold span at le
  unfold src
  rw [Nat.add_assoc]
  exact equalWord he h (by omega)

theorem extend (he : Entry m a) {b : Bool} {n : Nat} (h : Copied m a f b n)
    (le : n+8 ≤ span a b) (w : Write f (dst a b+n) (u64At m (src a b+n)) g) :
    Copied m a g b (n+8) := by
  have ho := outs he b
  have hb := bounds he
  have prev (k : Nat) (hk : k+8 ≤ dst a b+n) : u64At g k = u64At f k := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply w.frame
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨fun q hq => (w.frame _ (fun hw => hq (allow he le _ hw))).trans (h.frame q hq),?_,?_,?_⟩
  · exact ⟨⟨h.head.capacity.1,(prev _ (by omega)).trans h.head.capacity.2⟩,
      ⟨h.head.offset.1,(prev _ (by omega)).trans h.head.offset.2⟩,
      ⟨h.head.length.1,(prev _ (by omega)).trans h.head.length.2⟩⟩
  · intro ht i hi
    refine (w.frame _ ?_).trans (h.first ht i hi)
    subst b
    simp only [dst,span,count,ite_true,Bool.false_eq_true,ite_false] at ho le hi ⊢
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi
    by_cases lt : i < n
    · refine (w.frame _ ?_).trans (h.prefixBytes i lt)
      unfold Within
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    · have eq := readLE_inj m g (dst a b+n) (src a b+n) 8 w.holds.2 (i-n) (by omega)
      rwa [show dst a b+n+(i-n) = dst a b+i by omega,show src a b+n+(i-n) = src a b+i by omega] at eq

theorem switch (h : Copied m a f false (span a false)) : Copied m a f true 0 :=
  ⟨h.frame,h.head,fun _ => h.prefixBytes,fun _ hi => by omega⟩


private theorem recordEq {b : Bool} (h : Prefix m a f b (span a b))
    (i j : Nat) (hi : i < count a b) (hj : a.out+24+j*48 = dst a b+i*48) :
    withdrawalAt f a.out j = withdrawalAt m (input a b) i := by
  have eq (d : Nat) (hd : d < 48) :
      f (addr (a.out+24+j*48+d)) = m (addr (input a b+24+i*48+d)) := by
    rw [hj,Nat.add_assoc (dst a b),Nat.add_assoc (input a b+24)]
    exact h (i*48+d) (by unfold span;omega)
  have word (d : Nat) (hd : d+8 ≤ 48) :
      u64At f (a.out+24+j*48+d) = u64At m (input a b+24+i*48+d) := by
    apply readLE_congr
    intro k hk
    rw [Nat.add_assoc _ d k,Nat.add_assoc _ d k]
    exact eq _ (by omega)
  have recipient : (Vector.ofFn fun k : Fin 20 => byteAt f (a.out+24+j*48+16+k.val)) =
      (Vector.ofFn fun k : Fin 20 => byteAt m (input a b+24+i*48+16+k.val)) := by
    apply congrArg Vector.ofFn
    funext k
    apply UInt8.eq_of_toBitVec_eq
    rw [Nat.add_assoc (a.out+24+j*48) 16 k.val,Nat.add_assoc (input a b+24+i*48) 16 k.val]
    exact eq (16+k.val) (by omega)
  have first := word 0 (by decide)
  simp only [Nat.add_zero] at first
  unfold withdrawalAt GetBalanceAfterWithdrawals.withdrawalStride
  rw [first,word 8 (by decide),word 40 (by decide),recipient]

theorem agreement (he : Entry m a) (h : Copied m a f true (span a true)) :
    withdrawalsAt f a.out = ref m a := by
  have o : listCount f a.out = a.first+a.second := h.head.length.2
  have l : listCount m a.prior = a.first := he.prior.length
  have r : listCount m a.extra = a.second := he.extra.length
  unfold ref withdrawalsAt
  apply Array.ext
  · simp only [Array.size_append,Array.size_ofFn,o,l,r]
  intro j hj hj'
  simp only [Array.size_ofFn,o] at hj
  by_cases first : j < a.first
  · rw [Array.getElem_append_left (by simp only [Array.size_ofFn,l];exact first)]
    simp only [Array.getElem_ofFn]
    exact recordEq (h.first rfl) j j first rfl
  · rw [Array.getElem_append_right (by simp only [Array.size_ofFn,l];omega)]
    simp only [Array.getElem_ofFn,Array.size_ofFn,l]
    exact recordEq h.prefixBytes (j-a.first) j (by change j-a.first < a.second;omega)
      (by simp only [dst,ite_true];omega)

theorem after (he : Entry m a) (h : Copied m a f true (span a true)) : Post m a 0 f :=
  ⟨⟨rfl,h.head,h.first rfl,h.prefixBytes,agreement he h⟩,h.frame⟩


theorem countAfter {u : Memory} (he : Entry m a)
    (x : Write m a.out (room a.preset) u) (y : Write u (a.out+8) 24 f) (side : Bool) :
    u64At f (input a side+16) = count a side := by
  have fit := (inputs he side).fits
  have cap := (inputs he side).extent
  unfold Fits at fit
  refine Eq.trans (GetMaxPayloadGasLimit.u64At_congr ?_) (inputs he side).length
  intro j hj
  have h := separated he _ (readable a side (addr (input a side+16+j)) (by
    unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega))
  exact (y.frame _ (fun hw => h (allowHeader a (by decide : 8+8 ≤ 24) _ hw))).trans
    (x.frame _ (fun hw => h (allowHeader a (by decide : 0+8 ≤ 24) _ hw)))

theorem countAgain (he : Entry m a) (h : Copied m a f false (span a false)) :
    u64At f (a.extra+16) = a.second := by
  have := he.extra.extent
  exact (equalWord he h (side := true) (i := 16) (by change 24 ≤ a.extraBytes;omega)).trans he.extra.length


theorem cwWithin {base len off j : Nat} (hf : Fits base len) (le : off+8 ≤ len)
    (hj : j < 8) : Within base len (addr (base+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def Access (a : Args) (write : Bool) (p : Address) : Prop :=
  ∀ j : Nat, j < 8 → if write then Writable a (p + addr j) else Readable a (p + addr j)

theorem hdrRead (he : Entry m a) (side : Bool) :
    Access a false (addr (input a side+16)) := by
  have := (inputs he side).extent
  intro j hj
  exact readable a side _ (cwWithin (inputs he side).fits (by omega : 16+8 ≤ size a side) hj)

theorem hdrWrite (he : Entry m a) (d : Nat) (hd : d+8 ≤ 24) :
    Access a true (addr (a.out+d)) := by
  have := bounds he
  intro j hj
  exact cwWithin (show Fits a.out (used a) by unfold Fits;omega)
    (show d+8 ≤ used a by unfold used;omega) hj

theorem srcRead (he : Entry m a) (side : Bool) (d : Nat) (hd : d+8 ≤ span a side) :
    Access a false (addr (src a side+d)) := by
  have := (inputs he side).extent
  unfold span at hd
  intro j hj
  unfold src
  rw [Nat.add_assoc]
  exact readable a side _ (cwWithin (inputs he side).fits (by omega : 24+d+8 ≤ size a side) hj)

theorem dstWrite (he : Entry m a) (side : Bool) (d : Nat) (hd : d+8 ≤ span a side) :
    Access a true (addr (dst a side+d)) := by
  have := bounds he
  have := outs he side
  intro j hj
  apply allow he (b := side) (i := d) hd
  exact cwWithin (off := 0) (show Fits (dst a side+d) 8 by unfold Fits;omega) (by decide : 0+8 ≤ 8) hj

end Lantern.Reference.ConcatWithdrawals
