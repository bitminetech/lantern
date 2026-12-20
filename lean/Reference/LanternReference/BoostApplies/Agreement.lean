import LanternReference.BoostApplies

/-! Agreement with the previous-slot branch of ETHLIB's shouldApplyProposerBoost.
The caller supplies the checked fraction and pending score. The cache records
committee membership in validator order, whereas ETHLIB walks committees.
The comparison below permits either order and checks the u64 overflow case. -/
namespace Lantern.Reference.BoostApplies

open EthLib.Base EthLib.Consensus

set_option maxHeartbeats 2000000

variable {m : Memory} {a : Args} {p : Preset}
abbrev Chain (p : Preset) := Store p .glamsterdam
abbrev State (p : Preset) := BeaconState p .glamsterdam
abbrev Block (p : Preset) := BeaconBlock p .glamsterdam
abbrev FC := Except ForkChoiceError

/-- Every contribution is a lookup in the justified state. -/
inductive Contributions (s : Chain p) (j : State p) : List ValidatorIndex → List Nat → Prop
  | nil : Contributions s j [] []
  | skip {v vs ws} (absent : s.equivocatingIndices.contains v = false)
      (tail : Contributions s j vs ws) : Contributions s j (v::vs) ws
  | take {v vs ws known} (present : s.equivocatingIndices.contains v = true)
      (lookup : getValidator j v = .ok known) (tail : Contributions s j vs ws) :
      Contributions s j (v::vs) (known.effectiveBalance.toNat::ws)

inductive Committees (s : Chain p) (j head : State p) (t : Slot) : List Nat → List Nat → Prop
  | nil : Committees s j head t [] []
  | cons {i : Nat} {is committee ws rest}
      (lookup : getBeaconCommittee head t i.toUInt64 = .ok committee)
      (members : Contributions s j committee.toList ws)
      (tail : Committees s j head t is rest) :
      Committees s j head t (i::is) (ws ++ rest)

private def addMember (s : Chain p) (j : State p) (v : ValidatorIndex) (w : Nat) :
    FC (ForInStep Nat) := do
  if s.equivocatingIndices.contains v then
    let known ← (getValidator j v).mapError .accessor
    return .yield (w + known.effectiveBalance.toNat)
  else return .yield w

private def addCommittee (s : Chain p) (j head : State p) (t : Slot) (i w : Nat) :
    FC (ForInStep Nat) := do
  let committee ← (getBeaconCommittee head t i.toUInt64).mapError .accessor
  let total ← forIn committee w (addMember s j)
  if 2 ^ 64 ≤ total then throw (.arith .overflow)
  return .yield total

private theorem tally {s : Chain p} {j : State p} {vs ws} (h : Contributions s j vs ws) (w : Nat) :
    forIn vs w (addMember s j) = .ok (w + ws.sum) := by
  induction h generalizing w with
  | nil => simp only [List.forIn_nil,List.sum_nil,Nat.add_zero]; rfl
  | @skip v vs ws absent _ ih =>
    rw [List.forIn_cons]
    have step : addMember s j v w = .ok (.yield w) := by
      unfold addMember
      rw [absent]; rfl
    rw [step]
    exact ih w
  | @take v vs ws known present lookup _ ih =>
    have step : addMember s j v w = .ok (.yield (w+known.effectiveBalance.toNat)) := by
      unfold addMember
      rw [ite_eq_left present,lookup]; rfl
    rw [List.forIn_cons,step,List.sum_cons,← Nat.add_assoc]
    exact ih _

private theorem total {s : Chain p} {j head : State p} {t is ws}
    (h : Committees s j head t is ws) (w : Nat) (hw : w < 2^64) :
    forIn is w (addCommittee s j head t) =
      if w + ws.sum < 2^64 then .ok (w + ws.sum) else .error (.arith .overflow) := by
  induction h generalizing w with
  | nil => rw [List.forIn_nil,List.sum_nil,Nat.add_zero,ite_eq_left hw]; rfl
  | @cons i is committee ws rest lookup members _ ih =>
    have hm := tally members w
    rw [Array.forIn_toList] at hm
    rw [List.forIn_cons,List.sum_append,← Nat.add_assoc]
    by_cases small : w + ws.sum < 2^64
    · have step : addCommittee s j head t i w = .ok (.yield (w+ws.sum)) := by
        unfold addCommittee
        rw [lookup]
        simp only [Except.mapError,bind,Except.bind,hm,ite_eq_right (Nat.not_le.mpr small)]
        rfl
      rw [step]
      exact ih _ small
    · have step : addCommittee s j head t i w = .error (.arith .overflow) := by
        unfold addCommittee
        rw [lookup]
        simp only [Except.mapError,bind,Except.bind,hm,ite_eq_left (Nat.le_of_not_lt small)]
        rfl
      rw [step,ite_eq_right (show ¬ w + ws.sum + rest.sum < 2^64 by omega)]
      rfl

def cached (m : Memory) (a : Args) (i n : Nat) : List Nat :=
  (List.range' i n).filterMap fun k =>
    if flags m a k = 22 then some (balance m a k) else none

private theorem accumulate {n i w : Nat} (hw : w < 2^64)
    (valid : ∀ k, i ≤ k → k < i+n → flags m a k ≠ 18) :
    weigh m a n i w =
      if w + (cached m a i n).sum < 2^64 then
        if w + (cached m a i n).sum < threshold m a then scan m a a.nodes 0 else .applyBoost
      else .overflow := by
  induction n generalizing i w with
  | zero => simp [cached,weigh,hw]
  | succ n ih =>
    rw [weigh_step _ _ _ _ _ hw,ite_eq_right (valid i (by omega) (by omega))]
    have tail := fun k (h : i+1 ≤ k) (h' : k < i+1+n) => valid k (by omega) (by omega)
    unfold cached
    rw [List.range'_succ,List.filterMap_cons]
    by_cases take : flags m a i = 22
    · simp only [ite_eq_left take,List.sum_cons,← Nat.add_assoc]
      by_cases fits : w + balance m a i < 2^64
      · rw [ite_eq_left fits]
        exact ih fits tail
      · rw [ite_eq_right fits]; split <;> first | rfl | omega
    · simp only [ite_eq_right take]
      exact ih hw tail

def nextSlot (t : Slot) := (Uint64.addChecked t 1).mapError ForkChoiceError.arith

/-- The block directory identifies roots with live rows. In the preceding-slot
branch the boosted slot is the successor of the parent's slot. -/
structure Directory (m : Memory) (a : Args) (s : Chain p) (g : Fork.glamsterdam ≤ .glamsterdam)
    (root : Root) (parent : Block p) (row : Root → Nat) : Prop where
  parentSlot : slot m a.parent = parent.slot.toNat
  parentAuthor : proposer m a.parent = parent.proposerIndex.toNat
  live : ∀ b ∈ s.blocks.toList, row b.1 < a.nodes
  covers : ∀ i < a.nodes, ∃ b ∈ s.blocks.toList, row b.1 = i
  identity : ∀ b ∈ s.blocks.toList, node a (row b.1) = a.parent ↔ b.1 = root
  time : ∀ b ∈ s.blocks.toList, s.ptcTimely g b.1 = .ok (decide (timely m (node a (row b.1)) ≠ 0))
  authors : ∀ b ∈ s.blocks.toList, proposer m (node a (row b.1)) = b.2.proposerIndex.toNat
  slots : ∀ b ∈ s.blocks.toList, slot m (node a (row b.1)) = b.2.slot.toNat
  bounded : ∀ b ∈ s.blocks.toList, b.2.slot.toNat + 1 < 2^64

private def testBlock (s : Chain p) (g : Fork.glamsterdam ≤ .glamsterdam)
    (root : Root) (parent : Block p) (t : Slot) : Root × Block p → FC Bool :=
  fun (key, other) => do
    if !(← s.ptcTimely g key) || other.proposerIndex ≠ parent.proposerIndex then
      return false
    return (← nextSlot other.slot) = t && key ≠ root

private theorem test_eq {s : Chain p} {g root parent row} {t : Slot}
    (d : Directory m a s g root parent row) (ht : t.toNat = parent.slot.toNat + 1)
    (b : Root × Block p) (hb : b ∈ s.blocks.toList) :
    testBlock s g root parent t b = .ok (decide (early m a (node a (row b.1)))) := by
  have add : nextSlot b.2.slot = .ok (b.2.slot + 1) := by
    unfold nextSlot Uint64.addChecked
    rw [show (1 : UInt64).toNat = 1 from rfl,ite_eq_left (d.bounded b hb)]; rfl
  have succ : b.2.slot + 1 = t ↔ b.2.slot = parent.slot := by
    rw [← UInt64.toNat_inj,UInt64.toNat_add,show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (d.bounded b hb),ht,Nat.add_right_cancel_iff,UInt64.toNat_inj]
  have eq := d.identity b hb
  have tm := d.time b hb
  have prop := d.authors b hb
  have sl := d.slots b hb
  rcases b with ⟨k,v⟩
  simp only [testBlock,tm,bind,Except.bind,add,pure,Except.pure,early,prop,sl,
    d.parentSlot,d.parentAuthor,UInt64.toNat_inj]
  by_cases ht' : timely m (node a (row k)) = 0
  · simp [ht']
  by_cases hp : v.proposerIndex = parent.proposerIndex
  · simp [ht',hp,succ,eq,ne_eq, and_comm]
  · simp [ht',hp]

private theorem filter_ok {α : Type} (test : α → FC Bool) (hit : α → Prop)
    [DecidablePred hit] (xs acc : List α) (h : ∀ b ∈ xs, test b = .ok (decide (hit b))) :
    ∃ ys, List.filterAuxM test xs acc = .ok ys ∧
      (ys = [] ↔ acc = [] ∧ ∀ b ∈ xs, ¬hit b) := by
  induction xs generalizing acc with
  | nil => exact ⟨acc,rfl,by simp⟩
  | cons x xs ih =>
    rw [List.filterAuxM,h x (by simp)]
    have tail := fun b (hb : b ∈ xs) => h b (List.mem_cons_of_mem _ hb)
    by_cases hx : hit x
    · obtain ⟨ys,hy,empty⟩ := ih (x::acc) tail
      refine ⟨ys,?_,by simp [empty,hx]⟩
      rw [decide_eq_true hx]; exact hy
    · obtain ⟨ys,hy,empty⟩ := ih acc tail
      refine ⟨ys,?_,by simp [empty,hx]⟩
      rw [decide_eq_false hx]; exact hy

private theorem scan_eq (m : Memory) (a : Args) (i n : Nat) :
    scan m a n i =
      if (List.range' i n).any (fun k => decide (early m a (node a k))) then .suppress
      else .applyBoost := by
  induction n generalizing i with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,List.range'_succ,List.any_cons,ih]
    by_cases h : early m a (node a i)
    · rw [ite_eq_left h,decide_eq_true h]; rfl
    · rw [ite_eq_right h,decide_eq_false h,Bool.false_or]

def translate : FC Bool → Option Answer
  | .ok true => some .applyBoost
  | .ok false => some .suppress
  | .error (.arith .overflow) => some .overflow
  | .error (.accessor (.indexOutOfRange _)) => some .invalidIndex
  | _ => none

private theorem from_blocks {s : Chain p} {g root parent row} {t : Slot}
    (d : Directory m a s g root parent row) (ht : t.toNat = parent.slot.toNat + 1) :
    translate (do
      let hits ← s.blocks.toList.filterM (testBlock s g root parent t)
      pure hits.isEmpty : FC Bool) = some (scan m a a.nodes 0) := by
  obtain ⟨ys,hy,empty⟩ := filter_ok (testBlock s g root parent t)
    (fun b => early m a (node a (row b.1))) s.blocks.toList [] (test_eq d ht)
  rw [List.filterM,hy,scan_eq]
  change translate (.ok ys.reverse.isEmpty) = _
  rw [List.isEmpty_reverse]
  split
  next h =>
    obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
    obtain ⟨k,hk,rfl⟩ := List.mem_range'.mp hi
    simp only [Nat.one_mul,Nat.zero_add,decide_eq_true_eq] at he
    obtain ⟨b,hb,hr⟩ := d.covers k hk
    have nonempty : ys ≠ [] := fun eq => (empty.mp eq).2 b hb (hr.symm ▸ he)
    cases ys with
    | nil => contradiction
    | cons => rfl
  next h =>
    have zero : ys = [] := by
      refine empty.mpr ⟨rfl,fun b hb he => h (List.any_eq_true.mpr ⟨row b.1,?_,decide_eq_true he⟩)⟩
      exact List.mem_range'.mpr ⟨row b.1,d.live b hb,by simp⟩
    rw [zero]; rfl

/-- The cache obligations specify data sources, without assuming the weak-head
test, the early-equivocation test or the boost decision. -/
structure Cache (m : Memory) (a : Args) (s : Chain p) (config : Config)
    (parent : Block p) (root : Root) (j head : State p) (weights : List Nat) : Prop where
  justified : s.checkpointState s.justifiedCheckpoint = .ok j
  state : s.blockState root = .ok head
  fraction : calculateCommitteeFraction j config.REORG_HEAD_WEIGHT_THRESHOLD =
    .ok (UInt64.ofNat (threshold m a))
  pending : s.getAttestationScore ⟨root,.pending⟩ j = .ok (UInt64.ofNat (score m a))
  members : Committees s j head parent.slot
    (List.range (getCommitteeCountPerSlot head (computeEpochAtSlot p parent.slot)).toNat) weights
  order : weights.Perm (cached m a 0 a.validators)
  registry : ∀ i, i < a.validators → flags m a i ≠ 18

private theorem from_committees {s : Chain p} {config parent root j head weights}
    (c : Cache m a s config parent root j head weights)
    (lookup : s.block root = .ok parent) :
    Store.isHeadWeak config s root =
      if score m a + weights.sum < 2^64 then .ok (decide (score m a + weights.sum < threshold m a))
      else .error (.arith .overflow) := by
  have hw : score m a < 2^64 := SeenSize.u64At_lt ..
  have ht : threshold m a < 2^64 := SeenSize.u64At_lt ..
  unfold Store.isHeadWeak
  simp only [c.justified,bind,Except.bind,c.fraction,c.state,lookup,c.pending,
    UInt64.toNat_ofNat_of_lt' hw,UInt64.toNat_ofNat_of_lt' ht]
  change Except.bind (forIn _ (score m a) (addCommittee s j head parent.slot))
    (fun w => pure (decide (w < threshold m a))) = _
  rw [total c.members _ hw]
  split <;> rfl

theorem from_store {s : Chain p} {config block parent j head weights row}
    (g : Fork.glamsterdam ≤ .glamsterdam)
    (boosted : s.proposerBoostRoot ≠ Vector.replicate 32 0)
    (hb : s.block s.proposerBoostRoot = .ok block)
    (hp : s.block block.parentRoot = .ok parent)
    (ht : block.slot.toNat = parent.slot.toNat + 1)
    (c : Cache m a s config parent block.parentRoot j head weights)
    (d : Directory m a s g block.parentRoot parent row) :
    translate (Store.shouldApplyProposerBoost config s g) = some (ref m a) := by
  have hw : score m a < 2^64 := SeenSize.u64At_lt ..
  have hnext : Uint64.addChecked parent.slot 1 = .ok block.slot := by
    have good := block.slot.toNat_lt
    rw [ht] at good
    rw [Uint64.addChecked,show (1 : UInt64).toNat = 1 from rfl,ite_eq_left good]
    congr 1
    rw [← UInt64.toNat_inj,UInt64.toNat_add,show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt good, ht]
  rw [ref,accumulate hw (fun k _ hk => c.registry k (by omega)),← c.order.sum_nat]
  unfold Store.shouldApplyProposerBoost
  simp only [ite_eq_right boosted,hb,hp,bind,Except.bind,hnext,Except.mapError,
    ite_eq_right (show ¬ block.slot < block.slot by simp),from_committees c hp]
  by_cases fit : score m a + weights.sum < 2^64
  · rw [ite_eq_left fit,ite_eq_left fit]
    by_cases weak : score m a + weights.sum < threshold m a
    · rw [decide_eq_true weak,ite_eq_left weak]
      exact from_blocks d ht
    · rw [decide_eq_false weak,ite_eq_right weak]; rfl
  · rw [ite_eq_right fit,ite_eq_right fit]; rfl

end Lantern.Reference.BoostApplies
