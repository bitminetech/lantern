import LanternReference.SettleBuilderPayment

namespace Lantern.Reference.SettleBuilderPayment

open Lantern.Contract Lantern.Models

set_option maxHeartbeats 1800000
variable {a : Args} {m f g : Memory} {i j : Nat} {q : Address}

theorem layout (p : Preset) :
    8 ≤ payments p ∧ payments p % 8 = 0 ∧ queue p % 8 = 0 ∧
    queue p + 24 ≤ NodePending.fixedBytes p .gloas ∧ limit p < 2^64 := by
  cases p <;> decide

theorem Entry.bounds (he : Entry m a) :
    a.state + a.extent ≤ 2^64 ∧ a.pos < 2^64 ∧ a.count+1 < 2^64 ∧
    a.state ≤ header a ∧ header a+24 ≤ a.state+a.start ∧ a.start ≤ offset a ∧
    offset a ≤ a.stop ∧ a.stop ≤ a.extent ∧ a.stop < 2^64 ∧
    dst a + room a = a.state + a.stop := by
  have sf := he.stateFit
  have := he.fixed
  have := layout a.preset
  have := he.fits
  have h := he.live
  have pos : a.pos < 2^64 := by rw [← he.indexEq];exact SettleBuilderPayment.u64At_lt ..
  have stop : a.stop < 2^64 := by rw [← he.stopEq];exact SettleBuilderPayment.u64At_lt ..
  unfold Fits at sf
  unfold header dst room offset at *
  omega

theorem Entry.valid (he : Entry m a) (ok : a.pos < limit a.preset) :
    a.state ≤ payment a ∧ payment a+56 ≤ header a ∧ payment a % 8 = 0 ∧ a.amount < 2^64 := by
  have amount : a.amount < 2^64 := by rw [← he.amountEq ok];exact SettleBuilderPayment.u64At_lt ..
  have := he.stateAligned
  have := layout a.preset
  unfold payment base header queue
  omega

theorem Entry.written (he : Entry m a) (hw : Writable a q) : Within a.state a.extent q := by
  have := he.bounds
  have := he.valid hw.1
  rcases hw with ⟨v,fit,clear | ⟨nonzero,added⟩⟩
  · unfold Within at *;omega
  have := fit v nonzero
  unfold Within dst at *
  omega

theorem Entry.roomEq (he : Entry m a) : addr a.stop - addr (offset a) = addr (room a) := by
  have : room a + offset a = a.stop := Nat.sub_add_cancel he.live
  rw [← this]
  unfold addr
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

structure Good (a : Args) : Prop where
  valid : a.pos < limit a.preset
  fits : sufficient a

theorem Good.zero (ok : Good a) (le : i < 7) (h : Within (payment a + 8*i) 8 q) : Writable a q :=
  ⟨ok.valid,ok.fits,.inl (by unfold Within at *;omega)⟩

theorem Good.count (ok : Good a) (nz : a.amount ≠ 0) (h : Within (header a+8) 8 q) : Writable a q :=
  ⟨ok.valid,ok.fits,.inr ⟨nz,.inl h⟩⟩

theorem Good.data (ok : Good a) (nz : a.amount ≠ 0) (le : i < 5)
    (h : Within (dst a + 8*i) 8 q) : Writable a q :=
  ⟨ok.valid,ok.fits,.inr ⟨nz,.inr (by unfold Within at *;omega)⟩⟩

theorem Entry.space (he : Entry m a) (ok : Good a) (nz : a.amount ≠ 0) :
    dst a+40 ≤ a.state+a.extent ∧ header a+24 ≤ dst a ∧ dst a % 8 = 0 := by
  have := he.bounds
  have := ok.fits ok.valid nz
  have := he.stateAligned
  have := he.startAligned
  unfold dst offset at *
  omega

theorem failure (he : Entry m a) (status : Nat) (no : ¬Good a)
    (res : status = if a.pos < limit a.preset then 1 else 70) (same : f = m) :
    Post m a status f := by
  subst f status
  constructor
  · unfold result
    by_cases h : a.pos < limit a.preset
    · have bad : ¬sufficient a := fun w => no ⟨h,w⟩
      rw [ite_eq_left h,ite_eq_right bad,ite_eq_left h];rfl
    · rw [ite_eq_right h,ite_eq_right h]
      refine ⟨rfl,fun state => ?_⟩
      unfold EthLib.Consensus.settleBuilderPayment
      rw [dite_eq_right (by rw [UInt64.toNat_ofNat_of_lt' he.bounds.2.1];exact h)]
  · exact fun _ _ => rfl

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  intro q _
  apply h.2
  intro w
  have r := h.1
  rw [result,ite_eq_left w.1,ite_eq_left w.2.1] at r
  exact bad r.1

private theorem outside {x y : Nat} (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Added (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  before : ∀ q, q.toNat < header a → f q = m q
  count : HoldsU64 f (header a+8) (a.count+1)
  data : ∀ j, j < i → u64At f (dst a + 8*j) = u64At m (src a + 8*j)

theorem startAdd (ok : Good a) (nz : a.amount ≠ 0)
    (w : Write m (header a+8) (a.count+1) f) : Added m a 0 f :=
  ⟨fun q h => w.frame q (fun h' => h (ok.count nz h')),
    fun q h => w.frame q (by unfold Within;omega),w.holds,by simp⟩

theorem Added.next (h : Added m a i f) (he : Entry m a) (ok : Good a) (nz : a.amount ≠ 0)
    (lt : i < 5) (w : Write f (dst a + 8*i) (u64At f (src a + 8*i)) g) :
    Added m a (i+1) g := by
  have := he.bounds
  have := he.valid ok.valid
  have := he.space ok nz
  refine ⟨fun q n => (w.frame q (fun b => n (ok.data nz lt b))).trans (h.frame q n),
    fun q n => (w.frame q (by unfold Within;omega)).trans (h.before q n),⟨h.count.1,?_⟩,?_⟩
  · exact (outside (by unfold Fits;omega) (by omega) w.frame).trans h.count.2
  intro j hj
  by_cases same : j = i
  · subst j
    rw [w.holds.2]
    apply readCongr
    intro k hk
    apply h.before
    unfold src
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact (outside (by unfold Fits;omega) (by omega) w.frame).trans (h.data j (by omega))

structure Clearing (m : Memory) (a : Args) (i : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  reset : ∀ j, j < i → u64At f (payment a + 8*j) = 0
  appended : a.amount ≠ 0 → HoldsU64 f (header a+8) (a.count+1) ∧
    ∀ j, j < 5 → u64At f (dst a + 8*j) = u64At m (src a + 8*j)

theorem noBid (zero : a.amount = 0) : Clearing m a 0 m :=
  ⟨fun _ _ => rfl,by simp,fun nz => (nz zero).elim⟩

theorem Added.ready (h : Added m a 5 f) : Clearing m a 0 f :=
  ⟨h.frame,by simp,fun _ => ⟨h.count,h.data⟩⟩

theorem Clearing.next (h : Clearing m a i f) (he : Entry m a) (ok : Good a)
    (lt : i < 7) (w : Write f (payment a + 8*i) 0 g) : Clearing m a (i+1) g := by
  have := he.bounds
  have := he.valid ok.valid
  refine ⟨fun q n => (w.frame q (fun b => n (ok.zero lt b))).trans (h.frame q n),?_,?_⟩
  · intro j hj
    by_cases same : j = i
    · subst j;exact w.holds.2
    exact (outside (by unfold Fits;omega) (by omega) w.frame).trans (h.reset j (by omega))
  intro nz
  have := he.space ok nz
  obtain ⟨cnt,bytes⟩ := h.appended nz
  refine ⟨⟨cnt.1,?_⟩,fun j hj => ?_⟩
  · exact (outside (by unfold Fits;omega) (by omega) w.frame).trans cnt.2
  · exact (outside (by unfold Fits;omega) (by omega) w.frame).trans (bytes j hj)


private theorem readAddress {x y : Nat}
    (h : ∀ i, i < 3 → u64At m (x+8*i) = u64At f (y+8*i)) :
    (Vector.ofFn (n := 20) fun i => byteAt m (x+i.val)) =
    (Vector.ofFn (n := 20) fun i => byteAt f (y+i.val)) := by
  congr 1
  funext i
  have hx := eqBytes (h (i.val/8) (by omega)) (i.val%8) (by omega)
  rw [show x+8*(i.val/8)+i.val%8 = x+i.val by omega,
    show y+8*(i.val/8)+i.val%8 = y+i.val by omega] at hx
  exact congrArg UInt8.ofBitVec hx

private theorem copyWithdrawal {x y : Nat}
    (h : ∀ i, i < 5 → u64At m (x+8*i) = u64At f (y+8*i)) :
    withdrawal m x = withdrawal f y := by
  have ad := readAddress (m := m) (f := f) (x := x) (y := y) (fun i hi => h i (by omega))
  unfold withdrawal
  rw [ad,show u64At m (x+24) = u64At f (y+24) from h 3 (by decide),
    show u64At m (x+32) = u64At f (y+32) from h 4 (by decide)]

private theorem empty (h : Settled m f a) : selected f a = .empty := by
  have eq : withdrawal f (src a) = withdrawal (fun _ => 0) 0 := by
    apply copyWithdrawal
    intro i hi
    rw [show src a + 8*i = payment a + 8*(i+1) by unfold src;omega,h.1 _ (by omega)]
    rfl
  unfold selected
  rw [eq,show u64At f (payment a) = 0 from h.1 0 (by decide),
    show u64At f (payment a+48) = 0 from h.1 6 (by decide)]
  rfl

theorem matchesEthLib (he : Entry m a) (h : Settled m f a)
    (frame : ∀ q, ¬Writable a q → f q = m q) : Matches m f a := by
  intro state v old size
  have b := he.bounds
  have r := he.valid v
  have ix : (UInt64.ofNat a.pos).toNat = a.pos := UInt64.toNat_ofNat_of_lt' b.2.1
  have amt : (selected m a).withdrawal.amount = UInt64.ofNat a.amount := by
    change UInt64.ofNat (u64At m (payment a + 32)) = _
    rw [he.amountEq v]
  have pos : 0 < (selected m a).withdrawal.amount ↔ a.amount ≠ 0 := by
    rw [amt,UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' r.2.2.2];simp;omega
  unfold EthLib.Consensus.settleBuilderPayment
  unfold limit at v
  simp only [ix]
  rw [dite_eq_left v,old,empty h]
  simp only [pos]
  refine ⟨_,rfl,rfl,?_,?_⟩
  · by_cases z : a.amount = 0
    · simp only [z,ne_eq,not_true_eq_false,ite_false,ite_true]
    · have cp := copyWithdrawal (h.2 z).2
      simp only [ite_eq_left z,ite_eq_right z,cp,selected]
  · by_cases z : a.amount = 0
    · simp only [z,ne_eq,not_true_eq_false,ite_false,size]
      refine ⟨by omega,Eq.trans ?_ he.countEq⟩
      apply readCongr
      intro j hj
      apply frame
      rintro ⟨_,_,w | ⟨nz,_⟩⟩
      · unfold Within at w
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at w
        omega
      exact nz z
    · simp only [ite_eq_left z,Array.size_push,size]
      exact (h.2 z).1

theorem Clearing.finish (h : Clearing m a 7 f) (he : Entry m a) (ok : Good a) : Post m a 0 f := by
  rw [Post,result,ite_eq_left ok.valid,ite_eq_left ok.fits]
  have settled : Settled m f a := ⟨h.reset,h.appended⟩
  exact ⟨⟨rfl,settled,matchesEthLib he settled h.frame⟩,h.frame⟩

end Lantern.Reference.SettleBuilderPayment
