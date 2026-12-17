import LanternReference.ProcessEth1Data

namespace Lantern.Reference.ProcessEth1Data

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Eth1Data processEth1Data)
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {m f g : Memory} {a : Args} {i j k x y : Nat} {q : Address}

theorem Entry.bounds (he : Entry m a) :
    a.state + a.extent ≤ 2^64 ∧ a.start < 2^64 ∧ a.count ≤ bound a ∧ bound a ≤ 2048 ∧
    a.next < 2^64 ∧ a.work < 2^64 ∧ a.scratch+8 ≤ 2^64 ∧
    a.state+8 ≤ selected a ∧ selected a+72 = base a ∧ base a+32 ≤ row a 0 ∧
    row a 0 ≤ dst a ∧ dst a + room a = a.state+a.next ∧ a.next ≤ a.extent ∧
    a.body ≤ src a ∧ src a+72 ≤ a.body+a.bodyBytes ∧ a.body+a.bodyBytes ≤ 2^64 ∧
    a.out+8 ≤ 2^64 ∧ (a.state+a.extent ≤ a.out ∨ a.out+8 ≤ a.state) ∧
    (a.state+a.extent ≤ a.body ∨ a.body+a.bodyBytes ≤ a.state) := by
  have pf : 80 ≤ field a.preset ∧ field a.preset+32 ≤ fixedBytes a.preset a.fork ∧ bound a ≤ 2048 := by
    unfold bound;cases a.preset <;> cases a.fork <;> decide
  have sf := he.stateFit
  have wf := he.workFit
  have bf := he.bodyFit
  have ofit := he.outFit
  have hv := he.hasVote
  have := he.stateBody
  have := he.stateOut
  have := he.header
  have := he.fixed
  have := he.live
  have := he.fits
  have := he.valid
  have hw : a.work < 2^64 := he.workEq ▸ u64At_lt m a.scratch
  have hn : a.next < 2^64 := he.nextEq ▸ u64At_lt m (base a+24)
  unfold Fits at sf wf bf ofit
  unfold Apart at *
  unfold selected base dst row room src
  omega

theorem Entry.rowBounds (_he : Entry m a) (hi : i < a.count) :
    row a 0 ≤ row a i ∧ row a i+72 ≤ dst a := by
  unfold dst row;omega

theorem Entry.space (he : Entry m a) (ok : sufficient a) : dst a + 72 ≤ a.state+a.extent := by
  have := he.bounds
  have := ok.2.2
  omega

theorem Entry.written (he : Entry m a) (w : Writable a q) :
    Within a.state a.extent q ∨ Within a.out 8 q := by
  have := he.bounds
  have := he.space w.1
  rcases w.2 with h | h | h | ⟨_,h⟩
  · exact .inr h
  all_goals left;unfold Within at *;try unfold counter at h
  all_goals omega

theorem Entry.roomEq (he : Entry m a) :
    addr a.next - addr a.start - addr (a.count*72) = addr (room a) := by
  have := he.live
  have eq : room a + a.count*72 + a.start = a.next := by unfold room;omega
  rw [← eq];unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem Entry.atRow (he : Entry m a) (hi : i < a.count) :
    previous a i = wordsAt m (row a i) := by
  rw [previous,← he.rowsEq,Array.getElem?_map,Array.getElem?_range,ite_eq_left hi];rfl

theorem value (m : Memory) (x : Nat) (hj : j < 9) :
    word (wordsAt m x) j = u64At m (x+8*j) := by
  simp [word,wordsAt,hj]

theorem Entry.rowWord (he : Entry m a) (hi : i < a.count) (hj : j < 9) :
    u64At m (row a i+8*j) = word (previous a i) j := by rw [he.atRow hi,value m _ hj]
theorem Entry.voteWord (he : Entry m a) (hj : j < 9) :
    u64At m (src a+8*j) = word a.vote j := by rw [← he.voteEq,value m _ hj]

theorem allWords {v w : Words} : v = w ↔ ∀ j, j < 9 → word v j = word w j := by
  constructor
  · intro h;rw [h];intros;rfl
  · intro h
    apply Vector.ext
    intro k hk
    simpa [word,hk] using h k hk

theorem voteEq : wordsAt m x = wordsAt f y ↔ voteAt m x = voteAt f y := by
  rw [allWords,voteAt,voteAt,Eth1Data.mk.injEq]
  constructor
  · intro h
    have w (i : Nat) (hi : i < 9) : u64At m (x+8*i) = u64At f (y+8*i) := by
      rw [← value m _ hi,← value f _ hi];exact h i hi
    have eq (i : Nat) (hi : i < 72) : byteAt m (x+i) = byteAt f (y+i) := by
      have e := eqBytes (w (i/8) (by omega)) (i%8) (by omega)
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm (8*(i/8)),Nat.mod_add_div] at e
      exact congrArg UInt8.ofBitVec e
    refine ⟨congrArg Vector.ofFn (funext fun i => eq i.val (by omega)),congrArg UInt64.ofNat (w 4 (by decide)),?_⟩
    apply congrArg Vector.ofFn
    funext i
    rw [Nat.add_assoc,Nat.add_assoc];exact eq _ (by omega)
  · rintro ⟨l,n,r⟩ j hj
    rw [value _ _ hj,value _ _ hj]
    by_cases mid : j = 4
    · subst j
      have e := congrArg UInt64.toNat n
      rw [UInt64.toNat_ofNat_of_lt' (u64At_lt ..),UInt64.toNat_ofNat_of_lt' (u64At_lt ..)] at e
      exact e
    apply readCongr
    intro k hk
    by_cases first : j < 4
    · have u := congrArg (fun z : Vector UInt8 32 => z[8*j+k]'(by omega)) l
      simp only [Vector.getElem_ofFn] at u
      rw [Nat.add_assoc,Nat.add_assoc];exact congrArg UInt8.toBitVec u
    · have u := congrArg (fun z : Vector UInt8 32 => z[8*j+k-40]'(by omega)) r
      simp only [Vector.getElem_ofFn] at u
      rw [show x+8*j+k = x+40+(8*j+k-40) by omega,show y+8*j+k = y+40+(8*j+k-40) by omega]
      exact congrArg UInt8.toBitVec u

theorem votesAdd (m : Memory) (a : Args) (n : Nat) :
    votes m a (n+1) = (votes m a n).push (voteAt m (row a n)) := by
  simp only [votes,Array.range_succ,Array.append_singleton,Array.map_push]

theorem tallyBound (a : Args) (i : Nat) : 1 ≤ tally a i ∧ tally a i ≤ i+1 := by
  induction i with
  | zero => simp [tally]
  | succ i ih => rw [tally];split <;> omega

theorem Entry.tallyEq (he : Entry m a) (hi : i ≤ a.count) :
    (votes m a i).count (voteAt m (src a)) + 1 = tally a i := by
  induction i with
  | zero => simp [votes,tally,show Array.range 0 = #[] from rfl]
  | succ i ih =>
    have hs : same a i ↔ voteAt m (row a i) = voteAt m (src a) := by
      rw [same,he.atRow (by omega),← he.voteEq,ProcessEth1Data.voteEq]
    simp only [votesAdd,Array.count_push,beq_iff_eq,tally,← hs]
    have := ih (by omega)
    split <;> omega


theorem postError (no : ¬sufficient a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_right no]
  exact ⟨rfl,rfl⟩

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  have res := h.1
  unfold result at res
  split at res
  · exact (bad res.1).elim
  · rw [res.2];simp

theorem allowOut (ok : sufficient a) (h : Within a.out 8 q) : Writable a q := ⟨ok,.inl h⟩
theorem allowCount (ok : sufficient a) (h : Within (base a+8) 8 q) : Writable a q :=
  ⟨ok,.inr (.inl h)⟩
theorem allowVote (ok : sufficient a) (hi : i < 9) (h : Within (dst a+8*i) 8 q) : Writable a q :=
  ⟨ok,.inr (.inr (.inl (by unfold Within at *;omega)))⟩
theorem allowAdopt (ok : sufficient a) (w : wins a) (hi : i < 9)
    (h : Within (selected a+8*i) 8 q) : Writable a q :=
  ⟨ok,.inr (.inr (.inr ⟨w,by unfold Within at *;omega⟩))⟩

private theorem keep (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Filled (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  frame : ∀ q, ¬Writable a q → f q = m q
  count : HoldsU64 f (counter a) (a.count+1)
  appended : ∀ i, i < 9 → i < n → u64At f (dst a + 8*i) = word a.vote i
  adopted : ∀ i, i < 9 → i+9 < n → u64At f (selected a + 8*i) = word a.vote i

theorem start (ok : sufficient a) (w : Write m (base a+8) (a.count+1) f) :
    Filled m a 0 f := by
  exact ⟨fun q h => w.frame q (fun z => h (allowCount ok z)), w.holds,by simp,by simp⟩

theorem Filled.source (h : Filled m a k f) (he : Entry m a) (hi : i < 9) :
    u64At f (src a+8*i) = word a.vote i := by
  rw [← he.voteWord hi]
  have := he.bounds
  have z := he.outBody
  unfold Apart at z
  apply readCongr
  intro j hj
  apply h.frame
  intro w
  have p := he.written w
  unfold Within at p
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at p
  omega

theorem Filled.append (h : Filled m a i f) (he : Entry m a) (ok : sufficient a)
    (hi : i < 9) (w : Write f (dst a+8*i) (word a.vote i) g) : Filled m a (i+1) g := by
  have := he.bounds
  have := he.space ok
  refine ⟨fun q no => (w.frame q (fun z => no (allowVote ok hi z))).trans (h.frame q no),
    ⟨h.count.1,?_⟩,?_,?_⟩
  · exact (keep (by unfold Fits counter;omega) (by unfold counter;omega) w.frame).trans h.count.2
  · intro j hj lt
    by_cases z : j = i
    · subst j;exact w.holds.2
    exact (keep (by unfold Fits;omega) (by omega) w.frame).trans (h.appended j hj (by omega))
  · intro j hj lt;omega

theorem Filled.adopt (h : Filled m a (9+i) f) (he : Entry m a) (ok : sufficient a)
    (win : wins a) (hi : i < 9) (w : Write f (selected a+8*i) (word a.vote i) g) :
    Filled m a (9+(i+1)) g := by
  have := he.bounds
  have := he.space ok
  refine ⟨fun q no => (w.frame q (fun z => no (allowAdopt ok win hi z))).trans (h.frame q no),
    ⟨h.count.1,?_⟩,?_,?_⟩
  · exact (keep (by unfold Fits counter;omega) (by unfold counter;omega) w.frame).trans h.count.2
  · intro j hj lt
    exact (keep (by unfold Fits;omega) (by omega) w.frame).trans (h.appended j hj (by omega))
  · intro j hj lt
    by_cases z : j = i
    · subst j;exact w.holds.2
    exact (keep (by unfold Fits;omega) (by omega) w.frame).trans (h.adopted j hj (by omega))

theorem Filled.output (h : Filled m a k f) (he : Entry m a) (ok : sufficient a)
    (w : Write f a.out 0 g) : Filled m a k g := by
  have := he.bounds
  have := he.space ok
  refine ⟨fun q no => (w.frame q (fun z => no (allowOut ok z))).trans (h.frame q no),
    ⟨h.count.1,?_⟩,?_,?_⟩
  · exact (keep (by unfold Fits counter;omega) (by unfold counter;omega) w.frame).trans h.count.2
  · intro j hj lt
    exact (keep (by unfold Fits;omega) (by omega) w.frame).trans (h.appended j hj lt)
  · intro j hj lt
    exact (keep (by unfold Fits;omega) (by omega) w.frame).trans (h.adopted j hj lt)


theorem Filled.prior (h : Filled m a k f) (he : Entry m a) :
    votes f a a.count = votes m a a.count := by
  apply Array.map_congr_left
  intro i hi
  have := he.bounds
  have := he.rowBounds (i := i) (by simpa using hi)
  apply voteEq.mp
  rw [allWords]
  intro j hj
  rw [value _ _ hj,value _ _ hj]
  apply readCongr
  intro b hb
  apply h.frame
  intro w
  rcases w.2 with hw|hw|hw|⟨_,hw⟩ <;> unfold Within at hw <;>
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hw <;> (try unfold counter at hw) <;> omega

theorem Filled.pushed (h : Filled m a k f) (he : Entry m a) (n : 9 ≤ k) :
    votes f a (a.count+1) = (votes m a a.count).push (voteAt m (src a)) := by
  rw [votesAdd,h.prior he]
  apply congrArg (votes m a a.count).push
  apply voteEq.mp
  rw [he.voteEq,allWords]
  intro j hj
  rw [value _ _ hj]
  exact h.appended j hj (by omega)

theorem Filled.current (h : Filled m a k f) (he : Entry m a) (n : wins a → 18 ≤ k) :
    voteAt f (selected a) = if wins a then voteAt m (src a) else voteAt m (selected a) := by
  split
  · next win =>
    apply voteEq.mp
    rw [he.voteEq,allWords]
    intro j hj
    rw [value _ _ hj]
    exact h.adopted j hj (by have := n win;omega)
  · next lose =>
    have := he.bounds
    apply voteEq.mp
    rw [allWords]
    intro j hj
    rw [value _ _ hj,value _ _ hj]
    apply readCongr
    intro b hb
    apply h.frame
    intro w
    rcases w.2 with hw|hw|hw|⟨win,_⟩
    · unfold Within at hw;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hw;omega
    · unfold Within counter at hw;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hw;omega
    · unfold Within at hw;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hw;omega
    · exact lose win

private theorem periodEq (p : Preset) :
    (toEthLibPreset p).EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
      (toEthLibPreset p).SLOTS_PER_EPOCH.toNat = period p := by cases p <;> decide

private theorem slots (p : Preset) : EthLib.Consensus.liftAccessor (EthLib.Consensus.liftArith
    (EthLib.Base.Uint64.mulChecked (toEthLibPreset p).EPOCHS_PER_ETH1_VOTING_PERIOD
      (toEthLibPreset p).SLOTS_PER_EPOCH)) = .ok (UInt64.ofNat (period p)) := by
  cases p <;> rfl

theorem periodFull (_he : Entry m a) (full : a.count = bound a) (st : StateAt a) (b : BodyAt a)
    (hv : (st.eth1DataVotes (before a)).data = votes m a a.count) :
    processEth1Data (before a) st b = .error (.tooManyEth1Votes (a.count+1) (bound a)) ∧
      Post m a 1 m := by
  have : ¬sufficient a := fun ok => (Nat.ne_of_lt ok.2.1) full
  refine ⟨?_,postError this⟩
  have size : ((st.eth1DataVotes (before a)).data.push (b.eth1Data (before a))).size = a.count+1 := by
    simp [hv,votes]
  have no : ¬((st.eth1DataVotes (before a)).data.push (b.eth1Data (before a))).size ≤
      (toEthLibPreset a.preset).EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
      (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat := by
    rw [size,periodEq,full];exact Nat.not_succ_le_self _
  unfold processEth1Data
  rw [dite_eq_right no,size,periodEq]
  rfl

theorem Filled.finish (h : Filled m a k f) (he : Entry m a) (ok : sufficient a)
    (n : 9 ≤ k) (win : wins a → 18 ≤ k) (out : HoldsU64 f a.out 0) : Post m a 0 f := by
  refine ⟨?_,h.frame⟩
  rw [result,ite_eq_left ok]
  refine ⟨rfl,out,?_⟩
  intro st b hv old body
  let vs := (st.eth1DataVotes (before a)).data.push (b.eth1Data (before a))
  have size : vs.size = a.count+1 := by simp [vs,hv,votes]
  have boundOk : vs.size ≤ (toEthLibPreset a.preset).EPOCHS_PER_ETH1_VOTING_PERIOD.toNat *
      (toEthLibPreset a.preset).SLOTS_PER_EPOCH.toNat := by
    rw [periodEq,size];exact ok.2.1
  have count : vs.count (b.eth1Data (before a)) = tally a a.count := by
    unfold vs
    rw [hv,body,Array.count_push,ite_eq_left (by simp)]
    exact he.tallyEq (Nat.le_refl _)
  have eq : (UInt64.ofNat (period a.preset)).toNat < vs.count (b.eth1Data (before a)) * 2 ↔ wins a := by
    have := he.bounds
    rw [count,UInt64.toNat_ofNat_of_lt' (by cases a.preset <;> decide)]
    unfold wins bound;omega
  have queue : vs = votes f a (a.count+1) := by rw [h.pushed he n,← hv,← body]
  have state := h.current he win
  unfold processEth1Data
  unfold vs at boundOk eq
  rw [dite_eq_left boundOk]
  simp only [slots,bind,Except.bind]
  by_cases hit : wins a
  · rw [ite_eq_left (eq.mpr hit)]
    rw [ite_eq_left hit] at state
    exact ⟨_,rfl,queue,by change HoldsU64 f (counter a) vs.size;rw [size];exact h.count,
      body.trans state.symm⟩
  · rw [ite_eq_right (fun z => hit (eq.mp z))]
    rw [ite_eq_right hit] at state
    exact ⟨_,rfl,queue,by change HoldsU64 f (counter a) vs.size;rw [size];exact h.count,
      old.trans state.symm⟩
end Lantern.Reference.ProcessEth1Data
