import LanternReference.GetMatchingHeadAttestations
import LanternProofs.MatchingTargetArithmetic

namespace Lantern.Reference.GetMatchingHeadAttestations

open Lantern.Contract Lantern.Models
open EthLib.Consensus (getMatchingHeadAttestations getMatchingTargetAttestations getBlockRootAtSlot
  readCircular liftArith liftAccessor PendingAttestation TransitionError)
open EthLib.Base.Uint64 (addChecked)
export GetMatchingSourceAttestations (EpochBounds)
export GetMatchingTargetAttestations (sizes rootRange recent masked scaledSlot rootShift sum sum_eq sum_lt carry sameInput)

set_option maxHeartbeats 1600000

variable {a : Args} {m f g t : Memory} {i j n k x y : Nat} {q : Address}

theorem blockRange (he : Entry m a) (i : Nat) :
    a.state ≤ blockAt m a i ∧ blockAt m a i+32 ≤ a.state+a.extent ∧ blockAt m a i % 8 = 0 := by
  have := sizes a
  have := he.fixed
  have := he.stateAligned
  have := Nat.mod_lt (slot m a i) (sizes a).2.1
  unfold blockAt;omega

theorem recordData (he : Entry m a) (hi : i < a.count) :
    IsSlashableAttestationData.attestationDataAt m (cursor a i+24) = (item a i).data := by
  have idx : i < (part a).items.size := hi
  rw [item,Array.getElem?_eq_getElem idx,Option.getD_some]
  exact (he.layout.records i hi).2.2.2.2.2.2.2.1

theorem headEq (he : Entry m a) (hi : i < a.count) :
    ((item a i).data.beaconBlockRoot == vectorBytesAt m (blockAt m a i) 32) = headMatch m a i := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,← recordData he hi]
  change vectorBytesAt m (cursor a i+24+16) 32 = _ ↔ _
  rw [show cursor a i+24+16 = cursor a i+40 by omega,GetMatchingTargetAttestations.wordsEq]
  unfold headMatch beacon blockWord
  exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩

abbrev Att (a : Args) := PendingAttestation (toEthLibPreset a.preset)
def check (st : StateAt a) (v : Att a) : Except TransitionError Bool := do
  return v.data.beaconBlockRoot == (← liftAccessor (getBlockRootAtSlot st v.data.slot))

theorem checkEq (he : Entry m a) (hi : i < a.count) (st : StateAt a) (hs : st.slot = a.slot) (hr : Roots m a st) :
    check (a := a) st (item a i) =
    if slot m a i < a.slot.toNat then
      if slot m a i+hist a < 2^64 then
        if slot m a i+hist a < a.slot.toNat then
          .error (.accessor (.slotOutOfRange (item a i).data.slot a.slot))
        else .ok (headMatch m a i)
      else .error (.accessor (.arith .overflow))
    else .error (.accessor (.slotOutOfRange (item a i).data.slot a.slot)) := by
  let start := (item a i).data.slot
  let length := (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT
  have eq : start.toNat = slot m a i := by
    unfold start;rw [← recordData he hi]
    change (UInt64.ofNat (slot m a i)).toNat = _
    rw [UInt64.toNat_ofNat_of_lt' (show slot m a i < 2^64 from GetCurrentEpoch.u64At_lt ..)]
  have hl : length.toNat = hist a := (sizes a).2.2.2.2.1
  have nz : length ≠ 0 := (sizes a).2.2.2.2.2.1
  unfold check
  by_cases earlier : slot m a i < a.slot.toNat
  · have lt : start < st.slot := by rw [UInt64.lt_iff_toNat_lt,eq,hs];exact earlier
    rw [ite_eq_left earlier]
    by_cases safe : slot m a i+hist a < 2^64
    · have sum : addChecked start length = .ok (start+length) := by
        unfold addChecked;rw [ite_eq_left (by omega)]
      have read : readCircular st.blockRoots.elements start = .ok (vectorBytesAt m (blockAt m a i) 32) := by
        unfold readCircular
        rw [dite_eq_right nz,hr]
        simp only [UInt64.toNat_mod,eq,show (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat = hist a from hl,blockAt]
      rw [ite_eq_left safe]
      have up : st.slot ≤ start+length ↔ ¬slot m a i+hist a < a.slot.toNat := by
        rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega),hs];omega
      unfold length at sum up
      unfold start at sum up lt read
      simp only [getBlockRootAtSlot,lt,ite_true,sum,liftArith,Except.mapError,bind,Except.bind,up,ite_not,read]
      by_cases late : slot m a i+hist a < a.slot.toNat
      · simp only [ite_eq_left late];rw [hs];rfl
      · simp only [ite_eq_right late];rw [← headEq he hi];rfl
    · have sum : addChecked start length = .error .overflow := by
        unfold addChecked;rw [ite_eq_right (by omega)]
      rw [ite_eq_right safe]
      unfold length start at sum
      unfold start at lt
      simp only [getBlockRootAtSlot,lt,ite_true,sum,liftArith,Except.mapError,bind,Except.bind];rfl
  · have lt : ¬start < st.slot := by rw [UInt64.lt_iff_toNat_lt,eq,hs];exact earlier
    rw [ite_eq_right earlier]
    unfold start at lt
    simp only [getBlockRootAtSlot,lt,ite_false,bind,Except.bind]
    rw [hs];rfl

private theorem filterAppend {α ε : Type} (p : α → Except ε Bool) (l r acc : List α) :
    List.filterAuxM p (l ++ r) acc =
      (List.filterAuxM p l acc >>= fun z => List.filterAuxM p r z) := by
  induction l generalizing acc with
  | nil => simp [List.filterAuxM]
  | cons a l ih =>
    cases h : p a <;> simp [List.filterAuxM,h,bind,Except.bind,ih] <;> split <;> simp [ih,bind,Except.bind]

theorem usedBound (m : Memory) (a : Args) (n : Nat) : used m a n ≤ n := by
  simpa [used,indices] using List.length_filter_le (selected m a) (List.range n)

theorem appendIndex (yes : selected m a i = true) :
    indices m a (i+1) = indices m a i ++ [i] := by
  simp [indices,List.range_succ,yes]

theorem skipIndex (no : selected m a i = false) :
    indices m a (i+1) = indices m a i := by
  simp [indices,List.range_succ,no]

theorem usedNext (yes : selected m a i = true) : used m a (i+1) = used m a i + 1 := by
  simp [used,appendIndex yes]

theorem usedSame (no : selected m a i = false) : used m a (i+1) = used m a i := by
  simp [used,skipIndex no]

theorem usedMono (m : Memory) (a : Args) (hi : i ≤ j) : used m a i ≤ used m a j := by
  induction hi with
  | refl => exact Nat.le_refl _
  | step h ih =>
    rename_i k
    cases h : selected m a k with
    | true => rw [usedNext h];omega
    | false => rw [usedSame h];omega

theorem writableCell (ok : Recent a) (good : Good a) (cap : need a ≤ a.room) (hi : i < a.count)
    (hq : Within (cell a (used m a i)) 8 q) : Writable a q := by
  have h := usedBound m a i
  refine ⟨⟨ok,cap,good⟩,?_⟩
  unfold cell Within at *;omega


def Clean (m : Memory) (a : Args) (n : Nat) :=
  ∀ j, j < n → targetMatch m a j = true → available m a j

def targets (m : Memory) (a : Args) (n : Nat) :=
  (GetMatchingTargetAttestations.indices m a n).map (item a)

theorem cleanFilter (he : Entry m a) (st : StateAt a) (hs : st.slot = a.slot) (hr : Roots m a st)
    (le : n ≤ a.count) (clean : Clean m a n) :
    List.filterAuxM (check (a := a) st) (targets m a n) [] =
      .ok (((indices m a n).map (item a)).reverse) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hi : i < a.count := le
    have prev := ih (by omega) (fun j hj => clean j (by omega))
    by_cases yes : targetMatch m a i = true
    · have h := clean i (by omega) yes
      have eq := checkEq he hi st hs hr
      rw [ite_eq_left h.1,ite_eq_left h.2.1,ite_eq_right (Nat.not_lt_of_ge h.2.2)] at eq
      have add : targets m a (i+1) = targets m a i ++ [item a i] := by
        unfold targets;rw [GetMatchingTargetAttestations.appendIndex yes,List.map_append];rfl
      rw [add,filterAppend,prev]
      cases hh : headMatch m a i with
      | false =>
        rw [skipIndex (by simp [selected,yes,hh])]
        simp [bind,Except.bind,List.filterAuxM,eq,hh,pure,Except.pure]
      | true =>
        rw [appendIndex (by simp [selected,yes,hh])]
        simp [bind,Except.bind,List.filterAuxM,eq,hh,pure,Except.pure]
    · have no : targetMatch m a i = false := Bool.eq_false_iff.mpr yes
      have skip : targets m a (i+1) = targets m a i := by
        unfold targets;rw [GetMatchingTargetAttestations.skipIndex no]
      rw [skip,skipIndex (by simp [selected,no]),prev]

private theorem headResult (he : Entry m a) (ok : Recent a) (good : Good a)
    (st : StateAt a) (hs : st.slot = a.slot) (hr : Roots m a st)
    (hc : (st.currentEpochAttestations before).data = a.cur.items)
    (hp : (st.previousEpochAttestations before).data = a.old.items) :
    getMatchingHeadAttestations st before a.query =
      List.toArray <$> ((targets m a a.count).filterM (check (a := a) st)) := by
  have t := (GetMatchingTargetAttestations.success he ok good st hs hr hc hp).1 rfl
  unfold getMatchingHeadAttestations
  rw [t]
  change (targets m a a.count).toArray.filterM (check (a := a) st) = _
  rw [List.filterM_toArray]

theorem success (he : Entry m a) (ok : Recent a) (good : Good a) (clean : Clean m a a.count) :
    Agreement m a 0 := by
  intro st hs hr hc hp
  refine ⟨fun _ => ?_,by intro h;contradiction,by intro h;contradiction,by intro h;contradiction⟩
  rw [headResult he ok good st hs hr hc hp,List.filterM,cleanFilter he st hs hr (Nat.le_refl _) clean]
  simp [bind,Except.bind,pure,Except.pure];rfl

private theorem headError (he : Entry m a) (ok : Recent a) (good : Good a)
    (st : StateAt a) (hs : st.slot = a.slot) (hr : Roots m a st)
    (hc : (st.currentEpochAttestations before).data = a.cur.items)
    (hp : (st.previousEpochAttestations before).data = a.old.items)
    (hi : i < a.count) (clean : Clean m a i) (yes : targetMatch m a i = true)
    {err : TransitionError} (failure : check (a := a) st (item a i) = .error err) :
    getMatchingHeadAttestations st before a.query = .error err := by
  have more : ∃ tail, targets m a a.count = targets m a i ++ item a i :: tail := by
    let rest := a.count-(i+1)
    have count : a.count = i+1+rest := by unfold rest;omega
    unfold targets GetMatchingTargetAttestations.indices
    rw [count,List.range_add,List.range_succ,List.filter_append,List.filter_append]
    rw [List.map_append,List.map_append,List.append_assoc]
    simp [show GetMatchingTargetAttestations.selected m a i = true from yes]
  obtain ⟨tail,eq⟩ := more
  rw [headResult he ok good st hs hr hc hp,List.filterM,eq,filterAppend,
    cleanFilter he st hs hr (Nat.le_of_lt hi) clean]
  simp [bind,Except.bind,List.filterAuxM,failure];rfl

theorem short (m : Memory) (ok : Recent a) (bad : a.room < need a) : Post m a 1 m := by
  refine ⟨⟨?_,.inr (.inl ⟨rfl,ok,bad,rfl⟩)⟩,fun _ _ => rfl⟩
  intro st _ _ _ _
  exact ⟨by intro h;contradiction,by intro h;contradiction,by intro h;contradiction,by intro h;contradiction⟩

theorem invalid (m : Memory) (bad : ¬Recent a) : Post m a 3 m := by
  refine ⟨⟨?_,.inr (.inr (.inl ⟨rfl,bad,rfl⟩))⟩,fun _ _ => rfl⟩
  intro st hs _ hc hp
  refine ⟨by intro h;contradiction,by intro h;contradiction,fun _ => ?_,by intro h;contradiction⟩
  have source := GetMatchingSourceAttestations.agreement a st hs hc hp
  unfold Recent at bad
  rw [ite_eq_right bad] at source
  refine ⟨EthLib.Consensus.getPreviousEpoch st,EthLib.Consensus.getCurrentEpoch st,?_⟩
  unfold getMatchingHeadAttestations getMatchingTargetAttestations
  rw [source];rfl

theorem unavailable (he : Entry m a) (ok : Recent a) (cap : need a ≤ a.room)
    (ne : a.count ≠ 0) (bad : ¬first a < a.slot.toNat) : Post m a 2 m := by
  refine ⟨⟨?_,.inr (.inr (.inr (.inl ⟨rfl,ok,cap,ne,by omega,rfl⟩)))⟩,fun _ _ => rfl⟩
  intro st hs hr hc hp
  refine ⟨by intro h;contradiction,fun _ => ?_,by intro h;contradiction,by intro h;contradiction⟩
  unfold getMatchingHeadAttestations
  rw [GetMatchingTargetAttestations.target he ok st hs hr hc hp,ite_eq_right ne,ite_eq_right bad]
  exact ⟨_,_,rfl⟩

theorem overflow (he : Entry m a) (ok : Recent a) (cap : need a ≤ a.room)
    (ne : a.count ≠ 0) (early : first a < a.slot.toNat)
    (bad : ¬first a+hist a < 2^64) : Post m a 4 m := by
  refine ⟨⟨?_,.inr (.inr (.inr (.inr (.inl ⟨rfl,ok,cap,ne,early,by omega,rfl⟩))))⟩,fun _ _ => rfl⟩
  intro st hs hr hc hp
  refine ⟨by intro h;contradiction,by intro h;contradiction,by intro h;contradiction,fun _ => ?_⟩
  unfold getMatchingHeadAttestations
  rw [GetMatchingTargetAttestations.target he ok st hs hr hc hp,ite_eq_right ne,ite_eq_left early,ite_eq_right bad];rfl


structure Scanned (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  clean : Clean m a n
  values : Stored a (indices m a n) f
  frame : ∀ q, ¬Within (a.out+24) (8*used m a n) q → f q = m q

theorem start (m : Memory) (a : Args) : Scanned m a 0 m := by
  constructor
  · intro j hj;omega
  · simp [Stored,indices]
  · exact fun _ _ => rfl

theorem Scanned.extend (h : Scanned m a i f) (safe : targetMatch m a i = true → available m a i) :
    Clean m a (i+1) := by
  intro j hj
  by_cases eq : j = i
  · subst j;exact safe
  exact h.clean j (by omega)

theorem Scanned.skip (h : Scanned m a i f) (no : selected m a i = false)
    (safe : targetMatch m a i = true → available m a i) :
    Scanned m a (i+1) f := by
  constructor
  · exact h.extend safe
  · rw [skipIndex no];exact h.values
  · rw [usedSame no];exact h.frame

private theorem keep (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega



theorem Scanned.push (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) (yes : selected m a i = true)
    (safe : available m a i) (wr : Write f (cell a (used m a i)) (pos a i) g) : Scanned m a (i+1) g := by
  have := he.bounds
  have := usedBound m a i
  unfold need at cap
  constructor
  · exact h.extend (fun _ => safe)
  · rw [appendIndex yes]
    intro j hj
    by_cases hj' : j < (indices m a i).length
    · rw [List.getElem_append_left hj']
      have lt : j < used m a i := hj'
      have fit : Fits (cell a j) 8 := by unfold Fits cell;omega
      have apart : cell a j + 8 ≤ cell a (used m a i) := by unfold cell;omega
      unfold HoldsU64
      rw [keep fit (.inl apart) wr.frame]
      exact h.values j hj'
    · have eq : j = (indices m a i).length := by simp at hj;omega
      subst j
      rw [List.getElem_append_right (by omega)]
      simpa [used] using wr.holds
  · intro q hq
    rw [usedNext yes] at hq
    unfold Within at hq
    rw [wr.frame q (by unfold Within cell;omega),h.frame q (by unfold Within;omega)]

theorem Scanned.same (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i ≤ a.count) (hq : Within a.state a.extent q) : f q = m q := by
  have := he.apart
  have := usedBound m a i
  unfold need at cap
  apply h.frame
  unfold Within Apart at *
  omega


theorem Scanned.read (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i ≤ a.count) (lo : a.state ≤ x) (up : x+8 ≤ a.state+a.extent) :
    u64At f x = u64At m x := by
  have := he.bounds
  apply readCongr
  intro j hj
  apply h.same he cap hi
  unfold Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega

theorem Scanned.next (h : Scanned m a (i+1) f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) : u64At f (cursor a i) = u64At m (cursor a i) := by
  have := he.range hi
  exact h.read he cap hi (by omega) (by omega)

theorem Scanned.fields (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) (k : Nat) (hk : k ≤ 24) :
    u64At f (cursor a i+(120+k)) = left m a i k ∧ u64At f (rootAt a+k) = right m a k := by
  have := he.range hi
  have := rootRange he
  rw [h.read he cap (by omega) (by omega) (by omega),h.read he cap (by omega)
    (x := rootAt a+k) (by omega) (by omega)]
  unfold left right targetAt;rw [Nat.add_assoc];exact ⟨rfl,rfl⟩

theorem Scanned.finish (h : Scanned m a a.count f) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a) (offset : Write f (a.out+8) 24 g)
    (count : Write g (a.out+16) (used m a a.count) t) : Post m a 0 t := by
  have := he.bounds
  have := usedBound m a a.count
  have room : 24+8*a.count ≤ a.room := cap
  have frame : ∀ q, ¬Within (a.out+8) (16+8*used m a a.count) q → t q = m q := by
    intro q out
    unfold Within at out
    rw [count.frame q (by unfold Within;omega),offset.frame q (by unfold Within;omega),
      h.frame q (by unfold Within;omega)]
  refine ⟨⟨success he ok good h.clean,.inl ⟨rfl,ok,cap,good,?_,count.holds,?_,frame⟩⟩,?_⟩
  · unfold HoldsU64
    rw [keep (by unfold Fits;omega) (.inl (by omega)) count.frame]
    exact offset.holds
  · intro j hj
    have lt : j < used m a a.count := hj
    have fit : Fits (cell a j) 8 := by unfold Fits cell;omega
    unfold HoldsU64
    rw [keep fit (.inr (by unfold cell;omega)) count.frame,
      keep fit (.inr (by unfold cell;omega)) offset.frame]
    exact h.values j hj
  · intro q hq
    exact frame q (fun h => hq ⟨⟨ok,cap,good⟩,by unfold Within at *;omega⟩)



theorem Scanned.headFields (h : Scanned m a i f) (he : Entry m a) (cap : need a ≤ a.room)
    (hi : i < a.count) (k : Nat) (hk : k ≤ 24) :
    u64At f (cursor a i+(40+k)) = beacon m a i k ∧ u64At f (blockAt m a i+k) = blockWord m a i k := by
  have := he.range hi
  have := blockRange he i
  rw [h.read he cap (by omega) (by omega) (by omega),h.read he cap (by omega)
    (x := blockAt m a i+k) (by omega) (by omega)]
  unfold beacon blockWord;rw [Nat.add_assoc];exact ⟨rfl,rfl⟩

theorem Scanned.abort (h : Scanned m a i f) (he : Entry m a) (ok : Recent a)
    (cap : need a ≤ a.room) (good : Good a) (hi : i < a.count) (yes : targetMatch m a i = true)
    {status : Nat}
    (bad : (status = 2 ∧ (a.slot.toNat ≤ slot m a i ∨
          (slot m a i+hist a < 2^64 ∧ slot m a i+hist a < a.slot.toNat))) ∨
        (status = 4 ∧ slot m a i < a.slot.toNat ∧ 2^64 ≤ slot m a i+hist a)) :
    Post m a status f := by
  have sc : status = 2 ∨ status = 4 := by rcases bad with h|h;exact .inl h.1;exact .inr h.1
  refine ⟨⟨?_,.inr (.inr (.inr (.inr (.inr ⟨sc,ok,cap,good,i,hi,yes,h.clean,bad,h.frame⟩))))⟩,?_⟩
  · intro st hs hr hc hp
    have eq := checkEq he hi st hs hr
    have err := @headError a m i he ok good st hs hr hc hp hi h.clean yes
    refine ⟨by omega,fun two => ?_,by omega,fun four => ?_⟩
    · refine ⟨(item a i).data.slot,a.slot,err ?_⟩
      rw [eq]
      rcases bad with ⟨_,late|old⟩|h
      · rw [ite_eq_right (by omega)]
      · have := a.slot.toNat_lt
        rw [ite_eq_left (by omega),ite_eq_left old.1,ite_eq_left old.2]
      · omega
    · apply err
      rw [eq,ite_eq_left (by omega),ite_eq_right (by omega)]
  · intro p hp
    have := usedBound m a i
    exact h.frame p (fun hq => hp ⟨⟨ok,cap,good⟩,by unfold Within at *;omega⟩)

end Lantern.Reference.GetMatchingHeadAttestations
