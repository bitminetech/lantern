import LanternReference.StoreJustifiedCheckpointState
import LanternReference.GetMaxPayloadGasLimit

namespace Lantern.Reference.StoreJustifiedCheckpointState
open Lantern.Models Lantern.Contract
open GetTotalActiveBalance (validatorsOffset beaconStateFixedBytes toEthLibPreset)

set_option maxHeartbeats 600000
variable {a : Args} {m b c d : Memory} {i j n p k v : Nat}

abbrev act (a : Args) (i : Nat) := (a.validator i).activationEpoch.toNat
abbrev stop (a : Args) (i : Nat) := (a.validator i).exitEpoch.toNat
abbrev slash (a : Args) (i : Nat) := (a.validator i).slashed.toNat
abbrev bal (a : Args) (i : Nat) := (a.validator i).effectiveBalance.toNat
abbrev now (a : Args) := (epoch a).toNat
abbrev keep (a : Args) (i : Nat) := (a.flags i).toNat &&& 26
abbrev mark (a : Args) (i : Nat) := (live a i).toNat

theorem live_eq (a : Args) (i : Nat) : live a i = true ↔
    act a i ≤ now a ∧ now a < stop a i ∧ slash a i = 0 := by
  unfold live counted EthLib.Consensus.isActiveValidator act now stop slash
  cases (a.validator i).slashed <;> simp [UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt]

theorem epoch_eq (a : Args) :
    now a = a.slot.toNat / 2^(if a.preset = .mainnet then 5 else 3) := by
  unfold now epoch EthLib.Consensus.computeEpochAtSlot
  rw [UInt64.toNat_div]
  cases a.preset <;> rfl

theorem floor_eq (a : Args) : total a = max 1000000000 (prefixSum a a.size) := by
  unfold total
  cases a.preset <;> rfl

theorem prefix_mono (a : Args) (h : i ≤ n) : prefixSum a i ≤ prefixSum a n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [prefixSum]; omega

theorem total_lt (h : prefixSum a a.size < 2^64) : total a < 2^64 := by
  rw [floor_eq]; omega

theorem keep_le (a : Args) (i : Nat) : keep a i ≤ 26 := by
  rw [keep,Nat.and_comm]
  exact Nat.and_le_left

theorem flags_lt (a : Args) (i : Nat) : newFlags a i < 2^64 := by
  have small : keep a i < 2^64 := by have := keep_le a i;omega
  have tiny : mark a i < 2^64 := by unfold mark;cases live a i <;> decide
  unfold newFlags
  split
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow small (by decide)) tiny
  · exact small

theorem balance_lt (a : Args) (i : Nat) : newBalance a i < 2^64 := by
  unfold newBalance
  split
  · exact UInt64.toNat_lt _
  · decide

theorem Entry.bounds (he : Entry m a) :
    a.count < 2^64 ∧ a.size < 2^64 ∧ a.offset < 2^64 ∧ a.registry < 2^64 ∧
    validatorsOffset a.preset + 16 ≤ a.registry ∧ 56 ≤ a.registry := by
  have lower : validatorsOffset a.preset + 16 ≤ beaconStateFixedBytes a.preset a.fork ∧
      56 ≤ beaconStateFixedBytes a.preset a.fork := by
    cases a.preset <;> cases a.fork <;> decide
  have := he.storeFits
  have f := he.stateFits
  have := he.entriesEnd
  have g := he.registryEnd
  have h := he.registryStart
  have hs := he.storeSize
  have ht := he.stateSize
  have lim (q : Nat) : u64At m q < 2^64 := by
    exact GetTotalActiveBalance.u64At_lt m q
  have := lim a.store
  have := lim a.state
  omega

theorem localByte (hf : Fits p n) (hj : j < n) : Within p n (addr (p+j)) := by
  unfold Fits at hf
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Grant (a : Args) (w : Bool) (p n : Nat) : Prop where
  fit : Fits p n
  ok : ∀ q, Within p n q → if w then Writable a q else Readable a q
  aligned : p % 8 = 0

theorem Grant.byte {w : Bool} (g : Grant a w p n) (hj : j < n) :
    if w then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
  rw [show addr p + addr j = addr (p+j) from (BitVec.ofNat_add ..).symm]
  exact g.ok _ (localByte g.fit hj)

theorem Entry.storeRead (he : Entry m a) (h : a.store ≤ p) (k : p+n ≤ a.store+2224)
    (al : p % 8 = 0) : Grant a false p n := by
  have := he.entriesStart
  have := he.entriesEnd
  have := he.storeFits
  unfold Fits at *
  refine ⟨by unfold Fits;omega,fun q hq => Or.inl ?_,al⟩
  unfold Within at *
  omega

theorem Entry.stateRead (he : Entry m a) (h : a.state ≤ p) (k : p+n ≤ a.state+a.registry)
    (al : p % 8 = 0) : Grant a false p n := by
  have := he.registryEnd
  have := he.stateFits
  unfold Fits at *
  refine ⟨by unfold Fits;omega,fun q hq => Or.inr ?_,al⟩
  unfold Within at *
  omega

theorem Entry.headerWrite (he : Entry m a) (h : a.store+216 ≤ p) (k : p+n ≤ a.store+264)
    (al : p % 8 = 0) : Grant a true p n := by
  refine ⟨(he.storeRead (p := p) (n := n) (by omega) (by omega) al).fit,fun q hq => Or.inl ?_,al⟩
  unfold Within at *
  omega

theorem Entry.validatorRead (he : Entry m a) (hi : i < a.size) (k : p+n ≤ 128)
    (al : p % 8 = 0) : Grant a false (record a i+p) n := by
  have := he.registryEnd
  have := he.stateFits
  have := he.stateAlign
  have := he.registryAlign
  unfold Fits at *
  unfold record
  refine ⟨by unfold Fits;omega,fun q hq => Or.inr ?_,by omega⟩
  unfold Within at *
  omega

theorem Entry.rowAccess (he : Entry m a) (hi : i < a.count) (w : Bool)
    (l : 16 ≤ p) (k : p+n ≤ 32) (al : p % 8 = 0) : Grant a w (row a i+p) n := by
  have := he.entriesEnd
  have := he.storeFits
  have := he.storeAlign
  have := he.entriesAlign
  unfold Fits at *
  unfold row
  refine ⟨by unfold Fits;omega,fun q hq => ?_,by omega⟩
  unfold Within at hq
  cases w
  · exact Or.inl (by unfold Within;omega)
  · exact Or.inr ⟨i,hi,by unfold Within row;omega⟩


theorem Writable.inside (he : Entry m a) {q : Address} (hw : Writable a q) :
    Within a.store a.storeBytes q := by
  have := he.entriesStart
  have := he.entriesEnd
  rcases hw with hw|⟨k,hk,hw⟩ <;> unfold Within at * <;> try unfold row at hw
  all_goals omega

structure Frame (m : Memory) (a : Args) (b : Memory) : Prop where
  outside : ∀ q, ¬Writable a q → b q = m q

structure Put (b c : Memory) (p v : Nat) : Prop where
  here : u64At c p = v
  rest : ∀ q, ¬Within p 8 q → c q = b q

theorem Frame.put (h : Frame m a b) (g : Grant a true p 8) (w : Put b c p v) :
    Frame m a c :=
  ⟨fun q no => (w.rest q (fun hq => no (g.ok _ hq))).trans (h.outside q no)⟩

theorem Put.other (h : Put b c p v) (hf : Fits k 8) (hx : k+8 ≤ p ∨ p+8 ≤ k) :
    u64At c k = u64At b k := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.rest
  have := localByte hf hj
  unfold Within at *
  omega

theorem Frame.state (h : Frame m a b) (he : Entry m a) {q : Address}
    (hq : Within a.state a.stateBytes q) : b q = m q := by
  apply h.outside
  intro hw
  have := hw.inside he
  have := he.apart
  unfold Within Apart at *
  omega

theorem Frame.validator (h : Frame m a b) (he : Entry m a) (hi : i < a.size)
    (k : p+8 ≤ 128) : u64At b (record a i+p) = u64At m (record a i+p) := by
  apply GetMaxPayloadGasLimit.u64At_congr
  intro j hj
  apply h.state he
  have := he.registryEnd
  have := he.stateFits
  unfold Fits at *
  unfold Within record
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Frame.byte (h : Frame m a b) (he : Entry m a) (hi : i < a.size) :
    (byteAt b (record a i+88)).toNat = slash a i := by
  have same : b (addr (record a i+88)) = m (addr (record a i+88)) := by
    apply h.state he
    have := he.registryEnd
    have := he.stateFits
    unfold Fits at *
    unfold Within record
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [slash,← he.slashed i hi,byteAt,byteAt,same]

theorem Frame.source (h : Frame m a b) (he : Entry m a) (hj : j < 5) :
    u64At b (a.store+24+8*j) = (a.checkpoint j).toNat := by
  rw [← he.checkpoint j hj]
  apply GetMaxPayloadGasLimit.u64At_congr
  intro x hx
  apply h.outside
  have := he.entriesStart
  have := he.entriesEnd
  have := he.storeFits
  unfold Fits at *
  have bound : (addr (a.store+24+8*j+x)).toNat = a.store+24+8*j+x := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  intro hw
  rcases hw with hw|⟨k,hk,hw⟩ <;> unfold Within at hw <;> try unfold row at hw
  all_goals omega

structure Filled (a : Args) (i : Nat) (b : Memory) : Prop where
  sum : u64At b (a.store+256) = total a
  done : ∀ j, j < i → u64At b (row a j+16) = newBalance a j ∧
    u64At b (row a j+24) = newFlags a j
  pending : ∀ j, i ≤ j → j < a.count → u64At b (row a j+24) = (a.flags j).toNat

theorem Filled.start (he : Entry m a) (w : Put m b (a.store+256) (total a)) :
    Filled a 0 b := by
  refine ⟨w.here,fun j hj => by omega,?_⟩
  intro j _ hj
  have := he.entriesStart
  rw [w.other (he.rowAccess (p := 24) (n := 8) hj false (by decide) (by decide) (by decide)).fit
    (by unfold row;omega), he.flags j hj]

theorem Filled.push (he : Entry m a) (h : Filled a i b) (hi : i < a.count)
    (w : Put b c (row a i+16) (newBalance a i))
    (x : Put c d (row a i+24) (newFlags a i)) : Filled a (i+1) d := by
  have := he.entriesStart
  have := he.storeAlign
  have hf := (he.headerWrite (p := a.store+256) (n := 8) (by omega) (by omega) (by omega)).fit
  refine ⟨?_,?_,?_⟩
  · rw [x.other hf (by unfold row;omega),w.other hf (by unfold row;omega),h.sum]
  · intro j hj
    have l := (he.rowAccess (p := 16) (n := 8) (show j < a.count by omega) true
      (by decide) (by decide) (by decide)).fit
    rw [x.other l (by unfold row;omega)]
    by_cases eq : j = i
    · subst j;exact ⟨w.here,x.here⟩
    have r := (he.rowAccess (p := 24) (n := 8) (show j < a.count by omega) true
      (by decide) (by decide) (by decide)).fit
    rw [w.other l (by unfold row;omega),x.other r (by unfold row;omega),w.other r (by unfold row;omega)]
    exact h.done j (by omega)
  · intro j hj hlim
    have r := (he.rowAccess (p := 24) (n := 8) hlim true (by decide) (by decide) (by decide)).fit
    rw [x.other r (by unfold row;omega),w.other r (by unfold row;omega)]
    exact h.pending j (by omega) hlim

structure Copied (a : Args) (j : Nat) (b : Memory) : Prop where
  filled : Filled a a.count b
  saved : ∀ k, k < j → u64At b (a.store+216+8*k) = (a.checkpoint k).toNat

theorem Copied.next (he : Entry m a) (h : Copied a j b) (hj : j < 5)
    (w : Put b c (a.store+216+8*j) (a.checkpoint j).toNat) : Copied a (j+1) c := by
  have := he.entriesStart
  have := he.storeAlign
  have hf := (he.headerWrite (p := a.store+256) (n := 8) (by omega) (by omega) (by omega)).fit
  refine ⟨⟨?_,?_,by intros;omega⟩,?_⟩
  · rw [w.other hf (by omega),h.filled.sum]
  · intro i hi
    have l := (he.rowAccess (p := 16) (n := 8) hi true (by decide) (by decide) (by decide)).fit
    have r := (he.rowAccess (p := 24) (n := 8) hi true (by decide) (by decide) (by decide)).fit
    rw [w.other l (by unfold row;omega),w.other r (by unfold row;omega)]
    exact h.filled.done _ hi
  · intro k hk
    by_cases eq : k = j
    · subst k;exact w.here
    have fit := (he.headerWrite (p := a.store+216+8*k) (n := 8) (by omega) (by omega) (by omega)).fit
    rw [w.other fit (by omega)]
    exact h.saved k (by omega)

theorem Copied.finish (h : Copied a 5 b) : Published a b :=
  ⟨h.filled.sum,h.saved,h.filled.done⟩

inductive Encoding where
  | arm
  | amd
  | rv

inductive Touch where
  | quiet
  | entries
  | count
  | validators
  | length
  | slot
  | total
  | activation (i : Nat)
  | exiting (i : Nat)
  | slashed (i : Nat)
  | balance (i : Nat)
  | flags (i : Nat)
  | saveBal (i : Nat)
  | saveFlags (i : Nat)
  | src (i : Nat)
  | dst (i : Nat)
  | pairIn (i : Nat)
  | pairOut (i : Nat)

abbrev Row := Nat × Touch

def Allowed (a : Args) : Touch → Prop
  | .quiet => True
  | .entries => True
  | .count => True
  | .validators => True
  | .length => True
  | .slot => True
  | .total => True
  | .activation i => i < a.size
  | .exiting i => i < a.size
  | .slashed i => i < a.size
  | .balance i => i < a.size
  | .flags i => i < a.count
  | .saveBal i => i < a.count
  | .saveFlags i => i < a.count
  | .src i => i < 5
  | .dst i => i < 5
  | .pairIn i => i+1 < 5
  | .pairOut i => i+1 < 5

theorem Entry.grantEntries (he : Entry m a) :
    Grant a false (a.store+280) 8 := by
  have := he.storeAlign
  apply he.storeRead <;> omega

theorem Entry.grantCount (he : Entry m a) :
    Grant a false (a.store+288) 8 := by
  have := he.storeAlign
  apply he.storeRead <;> omega

theorem Entry.grantValidators (he : Entry m a) :
    Grant a false (field a) 8 := by
  have := he.stateAlign
  have := he.bounds
  have aligned : validatorsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
  unfold field
  apply he.stateRead <;> omega

theorem Entry.grantLength (he : Entry m a) :
    Grant a false (field a+8) 8 := by
  have := he.stateAlign
  have := he.bounds
  have aligned : validatorsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
  unfold field
  apply he.stateRead <;> omega

theorem Entry.grantSlot (he : Entry m a) :
    Grant a false (a.state+48) 8 := by
  have := he.stateAlign
  have := he.bounds
  apply he.stateRead <;> omega

theorem Entry.grantTotal (he : Entry m a) :
    Grant a true (a.store+256) 8 := by
  have := he.storeAlign
  apply he.headerWrite <;> omega

theorem Entry.grantActivation (he : Entry m a) (hi : i < a.size) :
    Grant a false (record a i+104) 8 := by
  exact he.validatorRead hi (by decide) (by decide)

theorem Entry.grantExiting (he : Entry m a) (hi : i < a.size) :
    Grant a false (record a i+112) 8 := by
  exact he.validatorRead hi (by decide) (by decide)

theorem Entry.grantSlashed (he : Entry m a) (hi : i < a.size) :
    Grant a false (record a i+88) 1 := by
  exact he.validatorRead hi (by decide) (by decide)

theorem Entry.grantBalance (he : Entry m a) (hi : i < a.size) :
    Grant a false (record a i+80) 8 := by
  exact he.validatorRead hi (by decide) (by decide)

theorem Entry.grantFlags (he : Entry m a) (hi : i < a.count) :
    Grant a false (row a i+24) 8 := by
  exact he.rowAccess hi _ (by decide) (by decide) (by decide)

theorem Entry.grantSavebal (he : Entry m a) (hi : i < a.count) :
    Grant a true (row a i+16) 8 := by
  exact he.rowAccess hi _ (by decide) (by decide) (by decide)

theorem Entry.grantSaveflags (he : Entry m a) (hi : i < a.count) :
    Grant a true (row a i+24) 8 := by
  exact he.rowAccess hi _ (by decide) (by decide) (by decide)

theorem Entry.grantSrc (he : Entry m a) (hi : i < 5) :
    Grant a false (a.store+24+8*i) 8 := by
  have := he.storeAlign
  apply he.storeRead <;> omega

theorem Entry.grantDst (he : Entry m a) (hi : i < 5) :
    Grant a true (a.store+216+8*i) 8 := by
  have := he.storeAlign
  apply he.headerWrite <;> omega

theorem Entry.grantPairin (he : Entry m a) (hi : i+1 < 5) :
    Grant a false (a.store+24+8*i) 16 := by
  have := he.storeAlign
  apply he.storeRead <;> omega

theorem Entry.grantPairout (he : Entry m a) (hi : i+1 < 5) :
    Grant a true (a.store+216+8*i) 16 := by
  have := he.storeAlign
  apply he.headerWrite <;> omega

def Checked (a : Args) (l : List Row) (n : Nat) :=
  l.length ≤ n ∧ ∀ r ∈ l, Allowed a r.2

inductive Mark where
  | p0
  | p1
  | p2 (i : Nat)
  | p3 (i : Nat)
  | p4 (i : Nat)
  | p5 (i : Nat)
  | p6
  | p7
  | p8 (i : Nat)
  | p9 (i : Nat)
  | p10 (i : Nat)
  | p11 (i : Nat)
  | p12 (i : Nat)
  | p13
  | p14
  | p15
  | p16

abbrev Obligation := Mark → List Row → Prop

def shortStorePath (p : Preset) : Encoding → List Row
  | .arm => if p = .mainnet then
      [(0,.entries), (1,.count), (2,.quiet), (3,.quiet), (4,.quiet), (5,.validators), (6,.quiet), (7,.quiet), (8,.length), (9,.quiet), (10,.quiet), (11,.quiet)]
    else [(0,.entries), (1,.count), (2,.quiet), (5,.validators), (8,.length), (9,.quiet), (10,.quiet), (11,.quiet)]
  | .amd => [(0,.quiet), (1,.quiet), (2,.quiet), (3,.quiet), (4,.quiet), (5,.quiet), (6,.quiet), (7,.count), (8,.entries), (9,.quiet), (10,.length), (11,.validators), (12,.quiet), (13,.quiet), (14,.quiet)]
  | .rv => [(0,.count), (1,.entries), (2,.quiet), (3,.quiet), (4,.quiet), (5,.quiet), (6,.length), (7,.quiet), (8,.quiet), (9,.quiet), (10,.validators), (11,.quiet), (12,.quiet)]

def hasRoomPath (p : Preset) : Encoding → List Row
  | .arm => if p = .mainnet then
      [(0,.entries), (1,.count), (2,.quiet), (3,.quiet), (4,.quiet), (5,.validators), (6,.quiet), (7,.quiet), (8,.length), (9,.quiet), (10,.quiet), (11,.quiet)]
    else [(0,.entries), (1,.count), (2,.quiet), (5,.validators), (8,.length), (9,.quiet), (10,.quiet), (11,.quiet)]
  | .amd => [(0,.quiet), (1,.quiet), (2,.quiet), (3,.quiet), (4,.quiet), (5,.quiet), (6,.quiet), (7,.count), (8,.entries), (9,.quiet), (10,.length), (11,.validators), (12,.quiet), (13,.quiet), (14,.quiet)]
  | .rv => [(0,.count), (1,.entries), (2,.quiet), (3,.quiet), (4,.quiet), (5,.quiet), (6,.length), (7,.quiet), (8,.quiet), (9,.quiet), (10,.validators), (11,.quiet), (12,.quiet)]

def startSumPath : Encoding → List Row
  | .arm => [(12,.slot), (13,.quiet), (14,.quiet), (15,.quiet), (16,.quiet)]
  | .amd => [(15,.slot), (16,.quiet), (17,.quiet), (18,.quiet), (19,.quiet)]
  | .rv => [(13,.slot), (14,.quiet), (15,.quiet), (16,.quiet), (17,.quiet)]

def scanPath (_i : Nat) : Encoding → List Row
  | .arm => [(17,.quiet), (18,.quiet)]
  | .amd => [(20,.quiet), (21,.quiet)]
  | .rv => [(18,.quiet)]

def scannedPath : Encoding → List Row
  | .arm => [(17,.quiet), (18,.quiet)]
  | .amd => [(20,.quiet), (21,.quiet)]
  | .rv => [(18,.quiet)]

def checkFuturePath (i : Nat) : Encoding → List Row
  | .arm => [(19,.activation i), (20,.exiting i), (21,.slashed i), (22,.quiet), (23,.quiet), (24,.quiet), (25,.quiet), (26,.quiet)]
  | .amd => [(22,.quiet), (23,.activation i), (24,.quiet)]
  | .rv => [(19,.quiet), (20,.activation i), (21,.quiet)]

def checkExitedPath (i : Nat) : Encoding → List Row
  | .arm => [(19,.activation i), (20,.exiting i), (21,.slashed i), (22,.quiet), (23,.quiet), (24,.quiet), (25,.quiet), (26,.quiet)]
  | .amd => [(22,.quiet), (23,.activation i), (24,.quiet), (25,.exiting i), (26,.quiet)]
  | .rv => [(19,.quiet), (20,.activation i), (21,.quiet), (22,.exiting i), (23,.quiet)]

def checkSlashedPath (i : Nat) : Encoding → List Row
  | .arm => [(19,.activation i), (20,.exiting i), (21,.slashed i), (22,.quiet), (23,.quiet), (24,.quiet), (25,.quiet), (26,.quiet)]
  | .amd => [(22,.quiet), (23,.activation i), (24,.quiet), (25,.exiting i), (26,.quiet), (27,.slashed i), (28,.quiet)]
  | .rv => [(19,.quiet), (20,.activation i), (21,.quiet), (22,.exiting i), (23,.quiet), (24,.slashed i), (25,.quiet)]

def checkActivePath (i : Nat) : Encoding → List Row
  | .arm => [(19,.activation i), (20,.exiting i), (21,.slashed i), (22,.quiet), (23,.quiet), (24,.quiet), (25,.quiet), (26,.quiet)]
  | .amd => [(22,.quiet), (23,.activation i), (24,.quiet), (25,.exiting i), (26,.quiet), (27,.slashed i), (28,.quiet), (29,.quiet)]
  | .rv => [(19,.quiet), (20,.activation i), (21,.quiet), (22,.exiting i), (23,.quiet), (24,.slashed i), (25,.quiet), (26,.quiet)]

def tagFuturePath (i : Nat) : Encoding → List Row
  | .arm => [(48,.activation i), (49,.exiting i), (50,.slashed i), (51,.quiet), (52,.quiet), (53,.quiet), (54,.quiet), (55,.quiet)]
  | .amd => [(49,.quiet), (50,.activation i), (51,.quiet)]
  | .rv => [(46,.quiet), (47,.activation i), (48,.quiet)]

def tagExitedPath (i : Nat) : Encoding → List Row
  | .arm => [(48,.activation i), (49,.exiting i), (50,.slashed i), (51,.quiet), (52,.quiet), (53,.quiet), (54,.quiet), (55,.quiet)]
  | .amd => [(49,.quiet), (50,.activation i), (51,.quiet), (52,.exiting i), (53,.quiet)]
  | .rv => [(46,.quiet), (47,.activation i), (48,.quiet), (49,.exiting i), (50,.quiet)]

def tagSlashedPath (i : Nat) : Encoding → List Row
  | .arm => [(48,.activation i), (49,.exiting i), (50,.slashed i), (51,.quiet), (52,.quiet), (53,.quiet), (54,.quiet), (55,.quiet)]
  | .amd => [(49,.quiet), (50,.activation i), (51,.quiet), (52,.exiting i), (53,.quiet), (54,.slashed i), (55,.quiet)]
  | .rv => [(46,.quiet), (47,.activation i), (48,.quiet), (49,.exiting i), (50,.quiet), (51,.slashed i), (52,.quiet)]

def tagActivePath (i : Nat) : Encoding → List Row
  | .arm => [(48,.activation i), (49,.exiting i), (50,.slashed i), (51,.quiet), (52,.quiet), (53,.quiet), (54,.quiet), (55,.quiet)]
  | .amd => [(49,.quiet), (50,.activation i), (51,.quiet), (52,.exiting i), (53,.quiet), (54,.slashed i), (55,.quiet), (56,.quiet)]
  | .rv => [(46,.quiet), (47,.activation i), (48,.quiet), (49,.exiting i), (50,.quiet), (51,.slashed i), (52,.quiet), (53,.quiet)]

def skipPath (_i : Nat) : Encoding → List Row
  | .arm => [(27,.quiet)]
  | .amd => [(30,.quiet), (31,.quiet)]
  | .rv => [(27,.quiet)]

def includeBalancePath (i : Nat) : Encoding → List Row
  | .arm => [(27,.quiet), (28,.balance i), (29,.quiet), (30,.quiet)]
  | .amd => [(30,.quiet), (31,.quiet), (32,.balance i), (33,.quiet)]
  | .rv => [(27,.quiet), (28,.balance i), (29,.quiet), (30,.quiet), (31,.quiet)]

def overflowPath (i : Nat) : Encoding → List Row
  | .arm => [(27,.quiet), (28,.balance i), (29,.quiet), (30,.quiet)]
  | .amd => [(30,.quiet), (31,.quiet), (32,.balance i), (33,.quiet)]
  | .rv => [(27,.quiet), (28,.balance i), (29,.quiet), (30,.quiet)]

def advanceSumPath (_i : Nat) : Encoding → List Row
  | .arm => [(31,.quiet), (32,.quiet), (33,.quiet)]
  | .amd => [(34,.quiet), (35,.quiet), (36,.quiet)]
  | .rv => [(32,.quiet), (33,.quiet), (34,.quiet)]

def useFloorPath : Encoding → List Row
  | .arm => [(34,.quiet), (35,.quiet), (36,.quiet), (37,.quiet)]
  | .amd => [(37,.quiet), (38,.quiet), (39,.quiet)]
  | .rv => [(35,.quiet), (36,.quiet), (37,.quiet), (38,.quiet)]

def useSumPath : Encoding → List Row
  | .arm => [(34,.quiet), (35,.quiet), (36,.quiet), (37,.quiet)]
  | .amd => [(37,.quiet), (38,.quiet), (39,.quiet)]
  | .rv => [(35,.quiet), (36,.quiet), (37,.quiet)]

def saveTotalPath : Encoding → List Row
  | .arm => [(38,.total), (39,.quiet)]
  | .amd => [(40,.total), (41,.quiet)]
  | .rv => [(39,.total), (40,.quiet)]

def emitPath (_i : Nat) : Encoding → List Row
  | .arm => [(40,.quiet), (41,.quiet)]
  | .amd => [(42,.quiet), (43,.quiet)]
  | .rv => [(41,.quiet)]

def emittedPath : Encoding → List Row
  | .arm => [(40,.quiet), (41,.quiet)]
  | .amd => [(42,.quiet), (43,.quiet)]
  | .rv => [(41,.quiet)]

def outsidePath (i : Nat) : Encoding → List Row
  | .arm => [(42,.flags i), (43,.quiet), (44,.quiet), (45,.quiet), (46,.quiet), (47,.quiet)]
  | .amd => [(44,.flags i), (45,.quiet), (46,.quiet), (47,.quiet), (48,.quiet)]
  | .rv => [(42,.flags i), (43,.quiet), (44,.quiet), (45,.quiet)]

def insidePath (i : Nat) : Encoding → List Row
  | .arm => [(42,.flags i), (43,.quiet), (44,.quiet), (45,.quiet), (46,.quiet), (47,.quiet)]
  | .amd => [(44,.flags i), (45,.quiet), (46,.quiet), (47,.quiet), (48,.quiet)]
  | .rv => [(42,.flags i), (43,.quiet), (44,.quiet), (45,.quiet)]

def preparePath (i : Nat) : Encoding → List Row
  | .arm => [(56,.quiet), (57,.quiet), (58,.balance i), (59,.quiet)]
  | .amd => [(57,.quiet), (58,.quiet), (59,.balance i), (60,.quiet)]
  | .rv => [(54,.quiet), (55,.quiet), (56,.balance i), (57,.quiet)]

def saveRowPath (i : Nat) : Encoding → List Row
  | .arm => [(60,.saveBal i), (61,.saveFlags i), (62,.quiet), (63,.quiet), (64,.quiet)]
  | .amd => [(61,.saveBal i), (62,.saveFlags i), (63,.quiet), (64,.quiet), (65,.quiet)]
  | .rv => [(58,.saveBal i), (59,.saveFlags i), (60,.quiet), (61,.quiet), (62,.quiet)]

def copyCheckpointPath : Encoding → List Row
  | .arm => [(65,.quiet), (66,.quiet), (67,.pairIn 0), (68,.pairOut 0), (69,.pairIn 2), (70,.pairOut 2), (71,.src 4), (72,.dst 4)]
  | .amd => [(66,.quiet), (67,.quiet), (68,.pairIn 0), (69,.pairIn 2), (70,.pairOut 0), (71,.pairOut 2), (72,.src 4), (73,.dst 4)]
  | .rv => [(63,.quiet), (64,.quiet), (65,.src 0), (66,.src 1), (67,.dst 0), (68,.dst 1), (69,.src 2), (70,.src 3), (71,.dst 2), (72,.dst 3), (73,.src 4), (74,.dst 4)]

def succeedPath : Encoding → List Row
  | .arm => [(73,.quiet), (74,.quiet)]
  | .amd => [(74,.quiet), (75,.quiet), (76,.quiet), (77,.quiet), (78,.quiet), (79,.quiet), (80,.quiet), (81,.quiet), (82,.quiet)]
  | .rv => [(75,.quiet), (76,.quiet)]

def failOverflowPath : Encoding → List Row
  | .arm => [(75,.quiet), (76,.quiet)]
  | .amd => [(83,.quiet), (84,.quiet), (85,.quiet), (86,.quiet), (87,.quiet), (88,.quiet), (89,.quiet), (90,.quiet), (91,.quiet)]
  | .rv => [(77,.quiet), (78,.quiet)]

def failShortPath : Encoding → List Row
  | .arm => [(77,.quiet), (78,.quiet)]
  | .amd => [(92,.quiet), (93,.quiet), (94,.quiet), (95,.quiet), (96,.quiet), (97,.quiet), (98,.quiet), (99,.quiet), (100,.quiet)]
  | .rv => [(79,.quiet), (80,.quiet)]

structure Steps (a : Args) (enc : Encoding) (W : Obligation) : Prop where
  shortStore
    (h0 : a.count < a.size)
    {tail : List Row} (rest : W (.p16) tail) :
    W (.p0) (shortStorePath a.preset enc ++ tail)
  hasRoom
    (h0 : a.size ≤ a.count)
    {tail : List Row} (rest : W (.p1) tail) :
    W (.p0) (hasRoomPath a.preset enc ++ tail)
  startSum
    {tail : List Row} (rest : W (.p2 0) tail) :
    W (.p1) (startSumPath enc ++ tail)
  scan {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : W (.p3 i) tail) :
    W (.p2 i) (scanPath i enc ++ tail)
  scanned
    (h0 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : W (.p6) tail) :
    W (.p2 a.size) (scannedPath enc ++ tail)
  checkFuture {i : Nat}
    (h0 : i < a.size) (h1 : now a < act a i)
    {tail : List Row} (rest : W (.p4 i) tail) :
    W (.p3 i) (checkFuturePath i enc ++ tail)
  checkExited {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    {tail : List Row} (rest : W (.p4 i) tail) :
    W (.p3 i) (checkExitedPath i enc ++ tail)
  checkSlashed {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    {tail : List Row} (rest : W (.p4 i) tail) :
    W (.p3 i) (checkSlashedPath i enc ++ tail)
  checkActive {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    {tail : List Row} (rest : W (.p4 i) tail) :
    W (.p3 i) (checkActivePath i enc ++ tail)
  tagFuture {i : Nat}
    (h0 : i < a.size) (h1 : now a < act a i)
    {tail : List Row} (rest : W (.p11 i) tail) :
    W (.p10 i) (tagFuturePath i enc ++ tail)
  tagExited {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    {tail : List Row} (rest : W (.p11 i) tail) :
    W (.p10 i) (tagExitedPath i enc ++ tail)
  tagSlashed {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    {tail : List Row} (rest : W (.p11 i) tail) :
    W (.p10 i) (tagSlashedPath i enc ++ tail)
  tagActive {i : Nat}
    (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    {tail : List Row} (rest : W (.p11 i) tail) :
    W (.p10 i) (tagActivePath i enc ++ tail)
  skip {i : Nat}
    (h0 : live a i = false)
    {tail : List Row} (rest : W (.p5 i) tail) :
    W (.p4 i) (skipPath i enc ++ tail)
  includeBalance {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a (i+1) < 2^64)
    {tail : List Row} (rest : W (.p5 i) tail) :
    W (.p4 i) (includeBalancePath i enc ++ tail)
  overflow {i : Nat}
    (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a i < 2^64) (h3 : 2^64 ≤ prefixSum a (i+1))
    {tail : List Row} (rest : W (.p15) tail) :
    W (.p4 i) (overflowPath i enc ++ tail)
  advanceSum {i : Nat}
    {tail : List Row} (rest : W (.p2 (i+1)) tail) :
    W (.p5 i) (advanceSumPath i enc ++ tail)
  useFloor
    (h0 : prefixSum a a.size < 1000000000)
    {tail : List Row} (rest : W (.p7) tail) :
    W (.p6) (useFloorPath enc ++ tail)
  useSum
    (h0 : 1000000000 ≤ prefixSum a a.size) (h1 : prefixSum a a.size < 2^64)
    {tail : List Row} (rest : W (.p7) tail) :
    W (.p6) (useSumPath enc ++ tail)
  saveTotal
    (h0 : total a < 2^64)
    {tail : List Row} (rest : W (.p8 0) tail) :
    W (.p7) (saveTotalPath enc ++ tail)
  emit {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : W (.p9 i) tail) :
    W (.p8 i) (emitPath i enc ++ tail)
  emitted
    {tail : List Row} (rest : W (.p13) tail) :
    W (.p8 a.count) (emittedPath enc ++ tail)
  outside {i : Nat}
    (h0 : i < a.count) (h1 : a.size ≤ i)
    {tail : List Row} (rest : W (.p12 i) tail) :
    W (.p9 i) (outsidePath i enc ++ tail)
  inside {i : Nat}
    (h0 : i < a.count) (h1 : i < a.size)
    {tail : List Row} (rest : W (.p10 i) tail) :
    W (.p9 i) (insidePath i enc ++ tail)
  prepare {i : Nat}
    (h0 : i < a.size)
    {tail : List Row} (rest : W (.p12 i) tail) :
    W (.p11 i) (preparePath i enc ++ tail)
  saveRow {i : Nat}
    (h0 : i < a.count)
    {tail : List Row} (rest : W (.p8 (i+1)) tail) :
    W (.p12 i) (saveRowPath i enc ++ tail)
  copyCheckpoint
    {tail : List Row} (rest : W (.p14) tail) :
    W (.p13) (copyCheckpointPath enc ++ tail)
  succeed
    (h0 : Status.OK = status a) :
    W (.p14) (succeedPath enc)
  failOverflow
    (h0 : Status.INVALID_OVERFLOW = status a) :
    W (.p15) (failOverflowPath enc)
  failShort
    (h0 : Status.BUFFER_TOO_SMALL = status a) :
    W (.p16) (failShortPath enc)


def Route (a : Args) (enc : Encoding) (p : Mark) (fuel : Nat) : Prop :=
  ∃ l, Checked a l fuel ∧ ∀ W, Steps a enc W → W p l

variable {enc : Encoding} {fuel fuel' : Nat}

private theorem concat {l t : List Row} (hl : Checked a l n) (ht : Checked a t fuel)
    (le : n+fuel ≤ fuel') : Checked a (l++t) fuel' :=
  ⟨by rw [List.length_append];exact Nat.le_trans (Nat.add_le_add hl.1 ht.1) le, by
    intro x hx;rcases List.mem_append.mp hx with hx|hx
    · exact hl.2 _ hx
    · exact ht.2 _ hx⟩

theorem Route.shortStore (h0 : a.count < a.size)
    (rest : Route a enc (.p16) fuel) (le : 15+fuel ≤ fuel') :
    Route a enc (.p0) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨shortStorePath a.preset enc ++ tail,concat (n := 15) ?_ ok le,fun W st => st.shortStore h0 (run W st)⟩
  cases enc <;> cases a.preset <;> simp [Checked,Allowed,shortStorePath] <;> omega

theorem Route.hasRoom (h0 : a.size ≤ a.count)
    (rest : Route a enc (.p1) fuel) (le : 15+fuel ≤ fuel') :
    Route a enc (.p0) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨hasRoomPath a.preset enc ++ tail,concat (n := 15) ?_ ok le,fun W st => st.hasRoom h0 (run W st)⟩
  cases enc <;> cases a.preset <;> simp [Checked,Allowed,hasRoomPath] <;> omega

theorem Route.startSum
    (rest : Route a enc (.p2 0) fuel) (le : 5+fuel ≤ fuel') :
    Route a enc (.p1) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨startSumPath enc ++ tail,concat (n := 5) ?_ ok le,fun W st => st.startSum (run W st)⟩
  cases enc <;> simp [Checked,Allowed,startSumPath] <;> omega

theorem Route.scan (h0 : i < a.size)
    (rest : Route a enc (.p3 i) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc (.p2 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨scanPath i enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.scan h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,scanPath] <;> omega

theorem Route.scanned (h0 : prefixSum a a.size < 2^64)
    (rest : Route a enc (.p6) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc (.p2 a.size) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨scannedPath enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.scanned h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,scannedPath] <;> omega

theorem Route.checkFuture (h0 : i < a.size) (h1 : now a < act a i)
    (rest : Route a enc (.p4 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p3 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨checkFuturePath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.checkFuture h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,checkFuturePath] <;> omega

theorem Route.checkExited (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    (rest : Route a enc (.p4 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p3 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨checkExitedPath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.checkExited h0 h1 h2 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,checkExitedPath] <;> omega

theorem Route.checkSlashed (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    (rest : Route a enc (.p4 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p3 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨checkSlashedPath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.checkSlashed h0 h1 h2 h3 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,checkSlashedPath] <;> omega

theorem Route.checkActive (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    (rest : Route a enc (.p4 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p3 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨checkActivePath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.checkActive h0 h1 h2 h3 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,checkActivePath] <;> omega

theorem Route.tagFuture (h0 : i < a.size) (h1 : now a < act a i)
    (rest : Route a enc (.p11 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p10 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨tagFuturePath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.tagFuture h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,tagFuturePath] <;> omega

theorem Route.tagExited (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : stop a i ≤ now a)
    (rest : Route a enc (.p11 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p10 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨tagExitedPath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.tagExited h0 h1 h2 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,tagExitedPath] <;> omega

theorem Route.tagSlashed (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i ≠ 0)
    (rest : Route a enc (.p11 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p10 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨tagSlashedPath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.tagSlashed h0 h1 h2 h3 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,tagSlashedPath] <;> omega

theorem Route.tagActive (h0 : i < a.size) (h1 : act a i ≤ now a) (h2 : now a < stop a i) (h3 : slash a i = 0)
    (rest : Route a enc (.p11 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p10 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨tagActivePath i enc ++ tail,concat (n := 8) ?_ ok le,fun W st => st.tagActive h0 h1 h2 h3 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,tagActivePath] <;> omega

theorem Route.skip (h0 : live a i = false)
    (rest : Route a enc (.p5 i) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc (.p4 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨skipPath i enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.skip h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,skipPath] <;> omega

theorem Route.includeBalance (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a (i+1) < 2^64)
    (rest : Route a enc (.p5 i) fuel) (le : 5+fuel ≤ fuel') :
    Route a enc (.p4 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨includeBalancePath i enc ++ tail,concat (n := 5) ?_ ok le,fun W st => st.includeBalance h0 h1 h2 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,includeBalancePath] <;> omega

theorem Route.overflow (h0 : i < a.size) (h1 : live a i = true) (h2 : prefixSum a i < 2^64) (h3 : 2^64 ≤ prefixSum a (i+1))
    (rest : Route a enc (.p15) fuel) (le : 4+fuel ≤ fuel') :
    Route a enc (.p4 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨overflowPath i enc ++ tail,concat (n := 4) ?_ ok le,fun W st => st.overflow h0 h1 h2 h3 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,overflowPath] <;> omega

theorem Route.advanceSum
    (rest : Route a enc (.p2 (i+1)) fuel) (le : 3+fuel ≤ fuel') :
    Route a enc (.p5 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨advanceSumPath i enc ++ tail,concat (n := 3) ?_ ok le,fun W st => st.advanceSum (run W st)⟩
  cases enc <;> simp [Checked,Allowed,advanceSumPath] <;> omega

theorem Route.useFloor (h0 : prefixSum a a.size < 1000000000)
    (rest : Route a enc (.p7) fuel) (le : 4+fuel ≤ fuel') :
    Route a enc (.p6) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨useFloorPath enc ++ tail,concat (n := 4) ?_ ok le,fun W st => st.useFloor h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,useFloorPath] <;> omega

theorem Route.useSum (h0 : 1000000000 ≤ prefixSum a a.size) (h1 : prefixSum a a.size < 2^64)
    (rest : Route a enc (.p7) fuel) (le : 4+fuel ≤ fuel') :
    Route a enc (.p6) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨useSumPath enc ++ tail,concat (n := 4) ?_ ok le,fun W st => st.useSum h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,useSumPath] <;> omega

theorem Route.saveTotal (h0 : total a < 2^64)
    (rest : Route a enc (.p8 0) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc (.p7) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨saveTotalPath enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.saveTotal h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,saveTotalPath] <;> omega

theorem Route.emit (h0 : i < a.count)
    (rest : Route a enc (.p9 i) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc (.p8 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨emitPath i enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.emit h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,emitPath] <;> omega

theorem Route.emitted
    (rest : Route a enc (.p13) fuel) (le : 2+fuel ≤ fuel') :
    Route a enc (.p8 a.count) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨emittedPath enc ++ tail,concat (n := 2) ?_ ok le,fun W st => st.emitted (run W st)⟩
  cases enc <;> simp [Checked,Allowed,emittedPath] <;> omega

theorem Route.outside (h0 : i < a.count) (h1 : a.size ≤ i)
    (rest : Route a enc (.p12 i) fuel) (le : 6+fuel ≤ fuel') :
    Route a enc (.p9 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨outsidePath i enc ++ tail,concat (n := 6) ?_ ok le,fun W st => st.outside h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,outsidePath] <;> omega

theorem Route.inside (h0 : i < a.count) (h1 : i < a.size)
    (rest : Route a enc (.p10 i) fuel) (le : 6+fuel ≤ fuel') :
    Route a enc (.p9 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨insidePath i enc ++ tail,concat (n := 6) ?_ ok le,fun W st => st.inside h0 h1 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,insidePath] <;> omega

theorem Route.prepare (h0 : i < a.size)
    (rest : Route a enc (.p12 i) fuel) (le : 4+fuel ≤ fuel') :
    Route a enc (.p11 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨preparePath i enc ++ tail,concat (n := 4) ?_ ok le,fun W st => st.prepare h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,preparePath] <;> omega

theorem Route.saveRow (h0 : i < a.count)
    (rest : Route a enc (.p8 (i+1)) fuel) (le : 5+fuel ≤ fuel') :
    Route a enc (.p12 i) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨saveRowPath i enc ++ tail,concat (n := 5) ?_ ok le,fun W st => st.saveRow h0 (run W st)⟩
  cases enc <;> simp [Checked,Allowed,saveRowPath] <;> omega

theorem Route.copyCheckpoint
    (rest : Route a enc (.p14) fuel) (le : 12+fuel ≤ fuel') :
    Route a enc (.p13) fuel' := by
  obtain ⟨tail,ok,run⟩ := rest
  refine ⟨copyCheckpointPath enc ++ tail,concat (n := 12) ?_ ok le,fun W st => st.copyCheckpoint (run W st)⟩
  cases enc <;> simp [Checked,Allowed,copyCheckpointPath] <;> omega

theorem Route.succeed (h0 : Status.OK = status a)
    (le : 9 ≤ fuel') :
    Route a enc (.p14) fuel' := by
  refine ⟨succeedPath enc,?_,fun W st => st.succeed h0⟩
  cases enc <;> simp [Checked,Allowed,succeedPath] <;> omega

theorem Route.failOverflow (h0 : Status.INVALID_OVERFLOW = status a)
    (le : 9 ≤ fuel') :
    Route a enc (.p15) fuel' := by
  refine ⟨failOverflowPath enc,?_,fun W st => st.failOverflow h0⟩
  cases enc <;> simp [Checked,Allowed,failOverflowPath] <;> omega

theorem Route.failShort (h0 : Status.BUFFER_TOO_SMALL = status a)
    (le : 9 ≤ fuel') :
    Route a enc (.p16) fuel' := by
  refine ⟨failShortPath enc,?_,fun W st => st.failShort h0⟩
  cases enc <;> simp [Checked,Allowed,failShortPath] <;> omega

private theorem classified3 (hi : i < a.size)
    (rest : Route a enc (.p4 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p3 i) fuel' := by
  by_cases entered : act a i ≤ now a
  · by_cases active : now a < stop a i
    · by_cases clean : slash a i = 0
      · exact Route.checkActive hi entered active clean rest (by omega)
      · exact Route.checkSlashed hi entered active clean rest (by omega)
    · exact Route.checkExited hi entered (by omega) rest (by omega)
  · exact Route.checkFuture hi (by omega) rest (by omega)

private theorem classified10 (hi : i < a.size)
    (rest : Route a enc (.p11 i) fuel) (le : 8+fuel ≤ fuel') :
    Route a enc (.p10 i) fuel' := by
  by_cases entered : act a i ≤ now a
  · by_cases active : now a < stop a i
    · by_cases clean : slash a i = 0
      · exact Route.tagActive hi entered active clean rest (by omega)
      · exact Route.tagSlashed hi entered active clean rest (by omega)
    · exact Route.tagExited hi entered (by omega) rest (by omega)
  · exact Route.tagFuture hi (by omega) rest (by omega)


private theorem emitLoop {i : Nat} (enc : Encoding) (success : Status.OK = status a) (hi : i ≤ a.count) :
    Route a enc (.p8 i) (32 + 48*(a.count-i)) := by
  by_cases more : i < a.count
  · have tail := emitLoop enc success (i := i+1) more
    have output := Route.saveRow more tail (fuel' := 40 + 48*(a.count-(i+1))) (by omega)
    by_cases inReg : i < a.size
    · have prepared := Route.prepare inReg output (fuel' := 46 + 48*(a.count-(i+1))) (by omega)
      have marked := classified10 inReg prepared (fuel' := 54 + 48*(a.count-(i+1))) (by omega)
      have row := Route.inside more inReg marked (fuel' := 62 + 48*(a.count-(i+1))) (by omega)
      exact Route.emit more row (by omega)
    · have row := Route.outside more (by omega) output (fuel' := 48 + 48*(a.count-(i+1))) (by omega)
      exact Route.emit more row (by omega)
  · obtain rfl : i = a.count := by omega
    have done := Route.succeed (enc := enc) success (fuel' := 9) (by decide)
    exact Route.emitted (Route.copyCheckpoint done (fuel' := 24) (by decide)) (by omega)
termination_by a.count - i

private theorem sumLoop {i : Nat} (enc : Encoding) (room : a.size ≤ a.count) (hi : i ≤ a.size)
    (fits : prefixSum a i < 2^64) :
    Route a enc (.p2 i) (64 + 32*(a.size-i) + 48*a.count) := by
  by_cases more : i < a.size
  · suffices rest : Route a enc (.p4 i) (84 + 32*(a.size-(i+1)) + 48*a.count) by
      have step := classified3 more rest (fuel' := 92 + 32*(a.size-(i+1)) + 48*a.count) (by omega)
      exact Route.scan more step (by omega)
    by_cases ok : prefixSum a (i+1) < 2^64
    · have tail := sumLoop enc room (i := i+1) more ok
      have advance := Route.advanceSum tail (fuel' := 68 + 32*(a.size-(i+1)) + 48*a.count) (by omega)
      cases hc : live a i
      · exact Route.skip hc advance (by omega)
      · exact Route.includeBalance more hc ok advance (by omega)
    · have hc : live a i = true := by
        cases eq : live a i
        · simp [prefixSum,weight,eq,fits] at ok
        · rfl
      have over := prefix_mono a (show i+1 ≤ a.size from more)
      have fail : Status.INVALID_OVERFLOW = status a := by
        rw [status,ite_eq_right (by omega),ite_eq_left (by omega)]
      exact Route.overflow more hc fits (by omega)
        (Route.failOverflow fail (fuel' := 9) (by decide)) (by omega)
  · obtain rfl : i = a.size := by omega
    have success : Status.OK = status a := by rw [status,ite_eq_right (by omega),ite_eq_right (by omega)]
    have tail := emitLoop enc success (Nat.zero_le _)
    have save := Route.saveTotal (total_lt fits) tail (fuel' := 36 + 48*a.count) (by omega)
    by_cases small : prefixSum a a.size < 1000000000
    · exact Route.scanned fits (Route.useFloor small save (fuel' := 44 + 48*a.count) (by omega)) (by omega)
    · exact Route.scanned fits (Route.useSum (by omega) fits save (fuel' := 44 + 48*a.count) (by omega)) (by omega)
termination_by a.size - i

theorem route (a : Args) (enc : Encoding) : Route a enc .p0 (budget a) := by
  unfold budget
  by_cases room : a.size ≤ a.count
  · have tail := sumLoop enc room (Nat.zero_le _) (by rw [prefixSum];decide)
    exact Route.hasRoom room
      (Route.startSum tail (fuel' := 72 + 32*a.size + 48*a.count) (by omega)) (by omega)
  · have fail : Status.BUFFER_TOO_SMALL = status a := by rw [status,ite_eq_left (by omega)]
    exact Route.shortStore (by omega) (Route.failShort fail (fuel' := 9) (by decide)) (by omega)

/-- This witness depends only on the public input, not the machine or prior store bytes. -/
noncomputable def schedule (a : Args) (enc : Encoding) : List Row :=
  Classical.choose (route a enc)

theorem scheduleOk (a : Args) (enc : Encoding) : Checked a (schedule a enc) (budget a) :=
  (Classical.choose_spec (route a enc)).1

theorem scheduleRun {W : Obligation} (st : Steps a enc W) : W .p0 (schedule a enc) :=
  (Classical.choose_spec (route a enc)).2 W st

end Lantern.Reference.StoreJustifiedCheckpointState
