import LanternReference.GetMatchingSourceAttestations

namespace Lantern.Reference.GetMatchingSourceAttestations

open Lantern.Contract Lantern.Models
open EthLib.Consensus (getPreviousEpoch getCurrentEpoch getMatchingSourceAttestations)
open EthLib.Base.Uint64 (toNat_saturatingSub)

set_option maxHeartbeats 700000

variable {a : Args} {m f g t : Memory} {i j n k x y : Nat} {q : Address}

theorem Entry.layout (he : Entry m a) : Layout m a (headAt a) (part a) := by
  unfold headAt part
  split
  · exact he.curLayout
  · exact he.oldLayout

theorem Entry.num (he : Entry m a) : a.count ≤ 4096 := by
  have h := he.layout.limit
  apply Nat.le_trans h
  cases a.preset <;> decide

theorem Entry.bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.out+a.room ≤ 2^64 ∧ 8 ≤ a.room ∧
    a.epoch+8 ≤ 2^64 ∧ a.state+72 ≤ curHead a ∧ curHead a+16 ≤ a.state+a.extent ∧
    a.state+56 ≤ headAt a ∧ headAt a+16 ≤ a.state+a.extent ∧ need a < 2^64 ∧
    (a.state+a.extent ≤ a.out ∨ a.out+a.room ≤ a.state) := by
  have := he.stateFit
  have := he.outFit
  have := he.queryFit
  have := he.header
  have := he.apart
  have := he.fixed
  have := he.num
  have : 72 ≤ curRef (shape a) ∧ curRef (shape a)+16 ≤ fixedBytes a.preset .phase0 := by
    unfold shape;cases a.preset <;> decide
  unfold Fits Apart at *
  unfold headAt curHead need
  split <;> omega

theorem Entry.range (he : Entry m a) (hi : i < a.count) :
    a.state ≤ cursor a i ∧ cursor a i+168 ≤ a.state+a.extent ∧
    pos a (i+1) = pos a i+u64At m (cursor a i) := by
  obtain ⟨_,_,hl,hn,hf,_⟩ := he.layout.records i hi
  unfold cursor pos
  exact ⟨by omega,by omega,hn⟩

theorem EpochBounds (a : Args) : current a < 2^64 ∧ prev a+1 < 2^64 := by
  unfold prev current
  have := a.slot.toNat_lt
  have := Nat.shiftRight_le a.slot.toNat (log2SlotsPerEpoch (shape a))
  omega

theorem previous {st : StateAt a} (h : st.slot = a.slot) :
    (getPreviousEpoch st).toNat = prev a := by
  unfold getPreviousEpoch
  rw [toNat_saturatingSub]
  unfold EthLib.Consensus.getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
  rw [h,UInt64.toNat_div]
  unfold prev current shape
  rw [Nat.shiftRight_eq_div_pow]
  have hz : (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat =
      2 ^ log2SlotsPerEpoch a.preset := by cases a.preset <;> rfl
  rw [hz];rfl


theorem agreement (a : Args) : Agreement a := by
  intro st hs hc hp
  have cur : (getCurrentEpoch st).toNat = current a := by
    unfold getCurrentEpoch EthLib.Consensus.computeEpochAtSlot
    rw [hs,UInt64.toNat_div]
    unfold current shape
    rw [Nat.shiftRight_eq_div_pow]
    have hz : (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat =
        2 ^ log2SlotsPerEpoch a.preset := by cases a.preset <;> rfl
    rw [hz]
  have hp' : a.query = getPreviousEpoch st ↔ a.query.toNat = prev a := by
    rw [← UInt64.toNat_inj,previous hs]
  have hc' : a.query = getCurrentEpoch st ↔ a.query.toNat = current a := by
    rw [← UInt64.toNat_inj,cur]
  unfold getMatchingSourceAttestations part
  simp only [EthLib.Base.ensure,hp',hc',hc,hp]
  split <;> simp_all only [bind,Except.bind,pure,Except.pure] <;> split <;> rfl

theorem writableCell (ok : Recent a) (cap : need a ≤ a.room) (hi : i < a.count)
    (hq : Within (cell a i) 8 q) : Writable a q := by
  refine ⟨⟨ok,cap⟩,?_⟩
  unfold cell Within at *;omega

structure Scanned (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  offset : HoldsU64 f (a.out+8) 24
  count : HoldsU64 f (a.out+16) a.count
  values : Stored a n f
  frame : ∀ q, ¬Within (a.out+8) (16+8*n) q → f q = m q

private theorem keep (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega




theorem start (he : Entry m a) (cap : need a ≤ a.room)
    (offset : Write m (a.out+8) 24 g) (count : Write g (a.out+16) a.count f) :
    Scanned m a 0 f := by
  have := he.bounds
  unfold need at cap
  refine ⟨?_,count.holds,by intro j hj;omega,?_⟩
  · unfold HoldsU64
    rw [keep (by unfold Fits;omega) (.inl (by omega)) count.frame]
    exact offset.holds
  · intro q hq
    unfold Within at hq
    rw [count.frame q (by unfold Within;omega),offset.frame q (by unfold Within;omega)]

theorem Scanned.push (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) (wr : Write f (cell a i) (pos a i) g) : Scanned m a (i+1) g := by
  have := he.bounds
  unfold need at cap
  constructor
  · unfold HoldsU64
    rw [keep (by unfold Fits;omega) (.inl (by unfold cell;omega)) wr.frame]
    exact h.offset
  · unfold HoldsU64
    rw [keep (by unfold Fits;omega) (.inl (by unfold cell;omega)) wr.frame]
    exact h.count
  · intro j hj
    by_cases hji : j = i
    · subst j;exact wr.holds
    · unfold HoldsU64
      rw [keep (by unfold Fits cell;omega) (.inl (by unfold cell;omega)) wr.frame]
      exact h.values j (by omega)
  · intro q hq
    unfold Within at hq
    rw [wr.frame q (by unfold Within cell;omega),h.frame q (by unfold Within;omega)]

theorem Scanned.read (h : Scanned m a (i+1) f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) : u64At f (cursor a i) = u64At m (cursor a i) := by
  have := he.range hi
  have := he.bounds
  unfold need at cap
  apply readCongr
  intro j hj
  apply h.frame
  unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem Scanned.finish (h : Scanned m a a.count f) (ok : Recent a) (cap : need a ≤ a.room) :
    Post m a 0 f := by
  exact ⟨⟨agreement a,.inl ⟨rfl,ok,cap,h.offset,h.count,h.values⟩⟩,
    fun q hq => h.frame q (fun hw => hq ⟨⟨ok,cap⟩,hw⟩)⟩

theorem short (m : Memory) (ok : Recent a) (bad : a.room < need a) : Post m a 1 m :=
  ⟨⟨agreement a,.inr (.inl ⟨rfl,ok,bad,rfl⟩)⟩,fun _ _ => rfl⟩

theorem invalid (m : Memory) (bad : ¬Recent a) : Post m a 3 m :=
  ⟨⟨agreement a,.inr (.inr ⟨rfl,bad,rfl⟩)⟩,fun _ _ => rfl⟩

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) : f = m := by
  rcases h.1.2 with ⟨rfl,_⟩ | ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩
  · contradiction
  · rfl
  · rfl

end Lantern.Reference.GetMatchingSourceAttestations
