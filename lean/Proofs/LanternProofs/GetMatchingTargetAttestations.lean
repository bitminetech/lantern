import LanternReference.GetMatchingTargetAttestations
import LanternProofs.GetMatchingSourceAttestations

namespace Lantern.Reference.GetMatchingTargetAttestations

open Lantern.Contract Lantern.Models
open EthLib.Consensus (getMatchingTargetAttestations getBlockRoot getBlockRootAtSlot readCircular
  computeStartSlotAtEpoch liftArith liftAccessor)
open EthLib.Base.Uint64 (mulChecked addChecked)
export GetMatchingSourceAttestations (EpochBounds)

set_option maxHeartbeats 1200000

variable {a : Args} {m f g t : Memory} {i j n k x y : Nat} {q : Address}

theorem sizes (a : Args) :
    hist a = 2^bits (shape a) ∧ 0 < hist a ∧ hist a ≤ 8192 ∧
    184+32*hist a ≤ NodeBuilders.fixedBytes a.preset .phase0 ∧
    (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat = hist a ∧
    (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT ≠ 0 ∧
    (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat = 2^log2SlotsPerEpoch (shape a) := by
  unfold hist shape;cases a.preset <;> decide

theorem rootRange (he : Entry m a) :
    a.state ≤ rootAt a ∧ rootAt a+32 ≤ a.state+a.extent ∧ rootAt a % 8 = 0 := by
  have := sizes a
  have := he.fixed
  have := he.stateAligned
  have := Nat.mod_lt (first a) (sizes a).2.1
  unfold rootAt;omega

theorem recent (ok : Recent a) :
    first a ≤ a.slot.toNat ∧ a.slot.toNat ≤ first a+hist a ∧ first a < 2^64 := by
  have := a.slot.toNat_lt
  unfold Recent prev current at ok
  simp only [Nat.shiftRight_eq_div_pow] at ok
  unfold first hist
  rw [Nat.shiftLeft_eq]
  revert ok;cases shape a <;> intro ok <;> simp [log2SlotsPerEpoch,slotsPerHistoricalRoot] at ok ⊢ <;> omega

theorem firstProduct (a : Args) : first a =
    a.query.toNat * (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat := by
  rw [(sizes a).2.2.2.2.2.2,first,Nat.shiftLeft_eq]

theorem rootResult (ok : Recent a) (st : StateAt a) (hs : st.slot = a.slot) (hr : Roots m a st) :
    getBlockRoot st a.query =
      if first a < a.slot.toNat then
        if first a+hist a < 2^64 then .ok (vectorBytesAt m (rootAt a) 32)
        else .error (.arith .overflow)
      else .error (.slotOutOfRange (a.query * (toEthLibPreset a.preset).SLOTS_PER_EPOCH) a.slot) := by
  let start := a.query * (toEthLibPreset a.preset).SLOTS_PER_EPOCH
  let length := (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT
  have h := recent ok
  have hmul : a.query.toNat * (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat < 2^64 := by
    rw [← firstProduct];omega
  have eq : start.toNat = first a := by
    unfold start;rw [UInt64.toNat_mul,Nat.mod_eq_of_lt hmul,firstProduct]
  have hl : length.toNat = hist a := (sizes a).2.2.2.2.1
  have nz : length ≠ 0 := (sizes a).2.2.2.2.2.1
  have he : computeStartSlotAtEpoch (toEthLibPreset a.preset) a.query = .ok start := by
    unfold computeStartSlotAtEpoch mulChecked;rw [ite_eq_left hmul]
  unfold getBlockRoot
  rw [he]
  change getBlockRootAtSlot st start = _
  by_cases earlier : first a < a.slot.toNat
  · have lt : start < st.slot := by rw [UInt64.lt_iff_toNat_lt,eq,hs];exact earlier
    rw [ite_eq_left earlier]
    by_cases safe : first a+hist a < 2^64
    · have sum : addChecked start length = .ok (start+length) := by
        unfold addChecked;rw [ite_eq_left (by omega)]
      have up : st.slot ≤ start+length := by
        rw [UInt64.le_iff_toNat_le,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega),hs];omega
      have read : readCircular st.blockRoots.elements start = .ok (vectorBytesAt m (rootAt a) 32) := by
        unfold readCircular
        rw [dite_eq_right nz,hr]
        simp only [UInt64.toNat_mod,eq,show (toEthLibPreset a.preset).SLOTS_PER_HISTORICAL_ROOT.toNat = hist a from hl,rootAt]
      rw [ite_eq_left safe]
      unfold length at sum up
      simp only [getBlockRootAtSlot,lt,ite_true,sum,liftArith,Except.mapError,bind,Except.bind,up,read]
    · have sum : addChecked start length = .error .overflow := by
        unfold addChecked;rw [ite_eq_right (by omega)]
      rw [ite_eq_right safe]
      unfold length at sum
      simp only [getBlockRootAtSlot,lt,ite_true,sum,liftArith,Except.mapError,bind,Except.bind]
  · have lt : ¬start < st.slot := by rw [UInt64.lt_iff_toNat_lt,eq,hs];exact earlier
    rw [ite_eq_right earlier]
    simp only [getBlockRootAtSlot,lt,ite_false,bind,Except.bind]
    rw [hs];rfl

private theorem readLE_inj (m : Memory) (a b : Nat) :
    ∀ w, readLE m a w = readLE m b w → ∀ i < w, m (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m (a + 1) (b + 1) w
    have hb1 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]

private theorem readLE_congr (m : Memory) (a b : Nat) :
    ∀ w, (∀ i < w, m (addr (a + i)) = m (addr (b + i))) → readLE m a w = readLE m b w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m (addr a) = m (addr b) := by simpa using h 0 (by omega)
    have hb : byteAt m a = byteAt m b := UInt8.eq_of_toBitVec_eq h0
    have htail : readLE m (a + 1) w = readLE m (b + 1) w :=
      readLE_congr m (a + 1) (b + 1) w fun i hi => by
        have hi' := h (i + 1) (by omega)
        rwa [show a + (i + 1) = (a + 1) + i by omega,
             show b + (i + 1) = (b + 1) + i by omega] at hi'
    simp [readLE, hb, htail]

private theorem vectorBytesAt_eq_of_bytes (m : Memory) (a1 a2 n : Nat)
    (h : ∀ j < n, m (addr (a1 + j)) = m (addr (a2 + j))) :
    vectorBytesAt m a1 n = vectorBytesAt m a2 n := by
  apply Vector.ext
  intro j hj
  simp only [vectorBytesAt, Vector.getElem_ofFn]
  exact UInt8.eq_of_toBitVec_eq (h j hj)

private theorem vectorBytesAt_bytes (m : Memory) (a1 a2 n : Nat)
    (heq : vectorBytesAt m a1 n = vectorBytesAt m a2 n) :
    ∀ j < n, m (addr (a1 + j)) = m (addr (a2 + j)) := by
  intro j hj
  have h1 := congrArg (fun (v : Vector UInt8 n) => v[j]'hj) heq
  simp only [vectorBytesAt, Vector.getElem_ofFn] at h1
  exact congrArg UInt8.toBitVec h1


theorem wordsEq (m : Memory) (x y : Nat) :
    vectorBytesAt m x 32 = vectorBytesAt m y 32 ↔
      u64At m (x+0) = u64At m (y+0) ∧ u64At m (x+8) = u64At m (y+8) ∧
      u64At m (x+16) = u64At m (y+16) ∧ u64At m (x+24) = u64At m (y+24) := by
  constructor
  · intro h
    have h' (k : Nat) (hk : k ≤ 24) : u64At m (x+k) = u64At m (y+k) := by
      apply readLE_congr
      intro i hi
      rw [Nat.add_assoc,Nat.add_assoc y]
      exact vectorBytesAt_bytes m x y 32 h _ (by omega)
    exact ⟨h' _ (by decide),h' _ (by decide),h' _ (by decide),h' _ (by decide)⟩
  · rintro ⟨h0,h1,h2,h3⟩
    apply vectorBytesAt_eq_of_bytes
    intro i hi
    have useWord (k : Nat) (hk : k ≤ i) (hl : i < k+8)
        (eq : u64At m (x+k) = u64At m (y+k)) : m (addr (x+i)) = m (addr (y+i)) := by
      have h := readLE_inj m (x+k) (y+k) 8 eq (i-k) (by omega)
      rwa [show x+k+(i-k) = x+i by omega,show y+k+(i-k) = y+i by omega] at h
    by_cases a : i < 8
    · exact useWord 0 (by omega) a h0
    by_cases b : i < 16
    · exact useWord 8 (by omega) b h1
    by_cases c : i < 24
    · exact useWord 16 (by omega) c h2
    exact useWord 24 (by omega) hi h3

theorem agrees (he : Entry m a) (hi : i < a.count) :
    ((item a i).data.target.root == vectorBytesAt m (rootAt a) 32) = selected m a i := by
  have hr := (he.layout.records i hi).2.2.2.2.2
  have idx : i < (part a).items.size := hi
  have eq : IsSlashableAttestationData.attestationDataAt m (cursor a i+24) = (part a).items[i].data := hr.2.2.1
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,item,Array.getElem?_eq_getElem idx,Option.getD_some,← eq]
  change vectorBytesAt m (cursor a i+24+88+8) 32 = _ ↔ _
  rw [show cursor a i+24+88+8 = targetAt a i by unfold targetAt;omega,wordsEq]
  unfold selected left right
  exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩

theorem filtered (he : Entry m a) :
    (part a).items.filter (·.data.target.root == vectorBytesAt m (rootAt a) 32) =
      ((indices m a a.count).map (item a)).toArray := by
  have all : (part a).items.toList = (List.range a.count).map (item a) := by
    apply List.ext_getElem
    · simp [GetMatchingSourceAttestations.Args.count]
    intro i hi hi'
    have idx : i < (part a).items.size := by simpa using hi
    simp [item,Array.getElem?_eq_getElem idx]
  apply Array.toList_inj.mp
  rw [Array.toList_filter,all,List.filter_map,List.toList_toArray]
  unfold indices
  congr 1
  apply List.filter_congr
  intro i hi
  exact agrees he (List.mem_range.mp hi)

theorem target (he : Entry m a) (ok : Recent a) (st : StateAt a) (hs : st.slot = a.slot)
    (hr : Roots m a st) (hc : (st.currentEpochAttestations before).data = a.cur.items)
    (hp : (st.previousEpochAttestations before).data = a.old.items) :
    getMatchingTargetAttestations st before a.query =
    if a.count = 0 then .ok #[] else
    if first a < a.slot.toNat then
      if first a+hist a < 2^64 then .ok (((indices m a a.count).map (item a)).toArray)
      else .error (.accessor (.arith .overflow))
    else .error (.accessor (.slotOutOfRange (a.query * (toEthLibPreset a.preset).SLOTS_PER_EPOCH) a.slot)) := by
  have source := GetMatchingSourceAttestations.agreement a st hs hc hp
  rw [ite_eq_left (show a.query.toNat = prev a ∨ a.query.toNat = current a from ok)] at source
  unfold getMatchingTargetAttestations
  rw [source]
  have empty : (part a).items.isEmpty = true ↔ a.count = 0 := Array.isEmpty_iff_size_eq_zero
  simp only [bind,Except.bind,empty,pure,Except.pure,rootResult ok st hs hr]
  by_cases hz : a.count = 0
  · rw [ite_eq_left hz,ite_eq_left hz]
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases lt : first a < a.slot.toNat
  · simp only [ite_eq_left lt]
    by_cases safe : first a+hist a < 2^64
    · simp only [ite_eq_left safe,liftAccessor,Except.mapError,filtered he]
    · simp only [ite_eq_right safe];rfl
  · simp only [ite_eq_right lt];rfl

theorem success (he : Entry m a) (ok : Recent a) (good : Good a) : Agreement m a 0 := by
  intro st hs hr hc hp
  have h := target he ok st hs hr hc hp
  refine ⟨fun _ => ?_,by intro h;contradiction,?_,?_⟩
  · rw [h]
    by_cases hz : a.count = 0
    · simp [hz,indices]
    · have both := good.resolve_left hz
      rw [ite_eq_right hz,ite_eq_left both.1,ite_eq_left both.2]
  · intro h;contradiction
  · intro h;contradiction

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
  unfold getMatchingTargetAttestations
  rw [source];rfl

theorem unavailable (he : Entry m a) (ok : Recent a) (cap : need a ≤ a.room)
    (ne : a.count ≠ 0) (bad : ¬first a < a.slot.toNat) : Post m a 2 m := by
  refine ⟨⟨?_,.inr (.inr (.inr (.inl ⟨rfl,ok,cap,ne,by omega,rfl⟩)))⟩,fun _ _ => rfl⟩
  intro st hs hr hc hp
  refine ⟨by intro h;contradiction,fun _ => ?_,by intro h;contradiction,by intro h;contradiction⟩
  rw [target he ok st hs hr hc hp,ite_eq_right ne,ite_eq_right bad]
  exact ⟨_,_,rfl⟩

theorem overflow (he : Entry m a) (ok : Recent a) (cap : need a ≤ a.room)
    (ne : a.count ≠ 0) (early : first a < a.slot.toNat)
    (bad : ¬first a+hist a < 2^64) : Post m a 4 m := by
  refine ⟨⟨?_,.inr (.inr (.inr (.inr ⟨rfl,ok,cap,ne,early,by omega,rfl⟩)))⟩,fun _ _ => rfl⟩
  intro st hs hr hc hp
  refine ⟨by intro h;contradiction,by intro h;contradiction,by intro h;contradiction,fun _ => ?_⟩
  rw [target he ok st hs hr hc hp,ite_eq_right ne,ite_eq_left early,ite_eq_right bad]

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

structure Scanned (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  values : Stored a (indices m a n) f
  frame : ∀ q, ¬Within (a.out+24) (8*used m a n) q → f q = m q

theorem start (m : Memory) (a : Args) : Scanned m a 0 m := by
  constructor
  · simp [Stored,indices]
  · exact fun _ _ => rfl

theorem Scanned.skip (h : Scanned m a i f) (no : selected m a i = false) :
    Scanned m a (i+1) f := by
  constructor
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
    (wr : Write f (cell a (used m a i)) (pos a i) g) : Scanned m a (i+1) g := by
  have := he.bounds
  have := usedBound m a i
  unfold need at cap
  constructor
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
  refine ⟨⟨success he ok good,.inl ⟨rfl,ok,cap,good,?_,count.holds,?_,frame⟩⟩,?_⟩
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

end Lantern.Reference.GetMatchingTargetAttestations
