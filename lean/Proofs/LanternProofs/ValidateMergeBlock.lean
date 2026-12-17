import LanternReference.ValidateMergeBlock

namespace Lantern.Proofs.ValidateMergeBlock

open Lantern.Reference Lantern.Reference.ValidateMergeBlock Lantern.Models

set_option maxHeartbeats 1500000

structure Cell (m : Memory) (a : Args) (p v : Nat) : Prop where
  fit : Fits p 8
  aligned : p % 8 = 0
  allow : ∀ q, Within p 8 q → Readable a q
  value : u64At m p = v

theorem Cell.permit {m : Memory} {a : Args} {p v : Nat} (c : Cell m a p v)
    (j : Nat) (hj : j < 8) : Readable a (addr p + addr j) := by
  apply c.allow
  have fit := c.fit
  unfold Fits at fit
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem Cell.bound {m : Memory} {a : Args} {p v : Nat} (c : Cell m a p v) : v < 2^64 :=
  c.value ▸ U256Lo.u64At_lt m p

variable {m : Memory} {a : Args}

theorem terminalBound (he : Entry m a) : a.terminal < 2^64 := by
  by_cases h : a.terminal = 0
  · omega
  have hf := he.terminalFit h
  unfold Fits at hf
  omega

theorem parentBound (he : Entry m a) : a.parent < 2^64 := by
  by_cases h : a.parent = 0
  · omega
  have hf := he.parentFit h
  unfold Fits at hf
  omega

theorem epochBound (he : Entry m a) : epoch a < 2^64 := by
  have h : a.slot < 2^64 := he.slotEq ▸ U256Lo.u64At_lt m (a.block+8)
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h

theorem epochShift (he : Entry m a) :
    addr a.slot >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (epoch a) := by
  have h : a.slot < 2^64 := he.slotEq ▸ U256Lo.u64At_lt m (a.block+8)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (epochBound he)]
  rfl

private theorem fieldFits (p n q : Nat) (fit : Fits p n) (range : p ≤ q ∧ q+8 ≤ p+n)
    (allowed : ∀ i, Within p n i → Readable a i) (al : q%8 = 0)
    (v : Nat) (eq : u64At m q = v) : Cell m a q v := by
  refine ⟨?_,al,?_,eq⟩
  · unfold Fits at *; omega
  · intro i hi
    apply allowed
    unfold Within at *
    omega


theorem readBodyOff (he : Entry m a) :
    Cell m a (a.block+88) a.bodyOff := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · omega
  · omega
  · exact he.bodyOffEq

theorem readPayloadOff (he : Entry m a) :
    Cell m a (body a + payloadField a.preset) a.payloadOff := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  have pf : payloadField a.preset % 8 = 0 := by cases a.preset <;> decide
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · unfold body; omega
  · unfold body; omega
  · exact he.payloadOffEq

theorem readOverrideHash0 (he : Entry m a) :
    Cell m a (a.config+984) a.overrideHash.w0 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.overrideHashEq)

theorem readOverrideHash1 (he : Entry m a) :
    Cell m a (a.config+992) a.overrideHash.w1 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.overrideHashEq)

theorem readOverrideHash2 (he : Entry m a) :
    Cell m a (a.config+1000) a.overrideHash.w2 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.overrideHashEq)

theorem readOverrideHash3 (he : Entry m a) :
    Cell m a (a.config+1008) a.overrideHash.w3 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.overrideHashEq)

theorem readPayloadHash0 (he : Entry m a) :
    Cell m a ((payload a)+8) a.payloadHash.w0 := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · unfold payload body; omega
  · unfold payload body; omega
  · exact congrArg Quad.w0 (he.payloadHashEq)

theorem readTerminalHash0 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a a.terminal a.terminalHash.w0 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.terminalHashEq ht)

theorem readPayloadHash1 (he : Entry m a) :
    Cell m a ((payload a)+16) a.payloadHash.w1 := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · unfold payload body; omega
  · unfold payload body; omega
  · exact congrArg Quad.w1 (he.payloadHashEq)

theorem readTerminalHash1 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+8) a.terminalHash.w1 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.terminalHashEq ht)

theorem readPayloadHash2 (he : Entry m a) :
    Cell m a ((payload a)+24) a.payloadHash.w2 := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · unfold payload body; omega
  · unfold payload body; omega
  · exact congrArg Quad.w2 (he.payloadHashEq)

theorem readTerminalHash2 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+16) a.terminalHash.w2 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.terminalHashEq ht)

theorem readPayloadHash3 (he : Entry m a) :
    Cell m a ((payload a)+32) a.payloadHash.w3 := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · unfold payload body; omega
  · unfold payload body; omega
  · exact congrArg Quad.w3 (he.payloadHashEq)

theorem readTerminalHash3 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+24) a.terminalHash.w3 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.terminalHashEq ht)

theorem readLinkHash0 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+32) a.linkHash.w0 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.linkHashEq ht)

theorem readPriorHash0 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a a.parent a.priorHash.w0 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.priorHashEq hp)

theorem readLinkHash1 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+40) a.linkHash.w1 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.linkHashEq ht)

theorem readPriorHash1 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+8) a.priorHash.w1 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.priorHashEq hp)

theorem readLinkHash2 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+48) a.linkHash.w2 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.linkHashEq ht)

theorem readPriorHash2 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+16) a.priorHash.w2 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.priorHashEq hp)

theorem readLinkHash3 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+56) a.linkHash.w3 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.linkHashEq ht)

theorem readPriorHash3 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+24) a.priorHash.w3 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.priorHashEq hp)

theorem readTotal3 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+88) a.total.w3 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.totalEq ht)

theorem readThreshold3 (he : Entry m a) :
    Cell m a (a.config+976) a.threshold.w3 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.thresholdEq)

theorem readTotal2 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+80) a.total.w2 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.totalEq ht)

theorem readThreshold2 (he : Entry m a) :
    Cell m a (a.config+968) a.threshold.w2 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.thresholdEq)

theorem readTotal1 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+72) a.total.w1 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.totalEq ht)

theorem readThreshold1 (he : Entry m a) :
    Cell m a (a.config+960) a.threshold.w1 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.thresholdEq)

theorem readTotal0 (he : Entry m a) (ht : a.terminal ≠ 0) :
    Cell m a (a.terminal+64) a.total.w0 := by
  have start := he.terminalAligned
  refine fieldFits _ _ _ (he.terminalFit ht) ?_ (fun _ h => .inr (.inr (.inl ⟨ht,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.totalEq ht)

theorem readThreshold0 (he : Entry m a) :
    Cell m a (a.config+952) a.threshold.w0 := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.thresholdEq)

theorem readEarlier3 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+88) a.earlier.w3 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w3 (he.earlierEq hp)

theorem readEarlier2 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+80) a.earlier.w2 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w2 (he.earlierEq hp)

theorem readEarlier1 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+72) a.earlier.w1 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w1 (he.earlierEq hp)

theorem readEarlier0 (he : Entry m a) (hp : a.parent ≠ 0) :
    Cell m a (a.parent+64) a.earlier.w0 := by
  have start := he.parentAligned
  refine fieldFits _ _ _ (he.parentFit hp) ?_ (fun _ h => .inr (.inr (.inr ⟨hp,h⟩))) ?_ _ ?_
  · omega
  · omega
  · exact congrArg Quad.w0 (he.earlierEq hp)

theorem readSlot (he : Entry m a) :
    Cell m a (a.block+8) a.slot := by
  have lo := he.bodyMin
  have hi := he.withinBlock
  have al := he.bodyAligned
  have al2 := he.payloadAligned
  have start := he.blockAligned
  have size := he.payloadMin
  refine fieldFits _ _ _ (he.blockFit) ?_ (fun _ h => .inl h) ?_ _ ?_
  · omega
  · omega
  · exact he.slotEq

theorem readActivation (he : Entry m a) :
    Cell m a (a.config+1016) a.activation := by
  have start := he.configAligned
  refine fieldFits _ _ _ (he.configFit) ?_ (fun _ h => .inr (.inl h)) ?_ _ ?_
  · omega
  · omega
  · exact he.activationEq

def resultOverride3 (a : Args) : Nat :=
  if a.payloadHash.w3 ≠ a.overrideHash.w3 then 47 else
  0

def resultOverride2 (a : Args) : Nat :=
  if a.payloadHash.w2 ≠ a.overrideHash.w2 then 47 else
  resultOverride3 a

def resultOverride1 (a : Args) : Nat :=
  if a.payloadHash.w1 ≠ a.overrideHash.w1 then 47 else
  resultOverride2 a

def resultOverride0 (a : Args) : Nat :=
  if a.payloadHash.w0 ≠ a.overrideHash.w0 then 47 else
  resultOverride1 a

def resultActivation (a : Args) : Nat :=
  if epoch a < a.activation then 47 else
  resultOverride0 a

def resultPrior0 (a : Args) : Nat :=
  if a.earlier.w0 < a.threshold.w0 then 0 else
  47

def resultPrior1 (a : Args) : Nat :=
  if a.earlier.w1 < a.threshold.w1 then 0 else
  if a.threshold.w1 < a.earlier.w1 then 47 else
  resultPrior0 a

def resultPrior2 (a : Args) : Nat :=
  if a.earlier.w2 < a.threshold.w2 then 0 else
  if a.threshold.w2 < a.earlier.w2 then 47 else
  resultPrior1 a

def resultPrior3 (a : Args) : Nat :=
  if a.earlier.w3 < a.threshold.w3 then 0 else
  if a.threshold.w3 < a.earlier.w3 then 47 else
  resultPrior2 a

def resultReached0 (a : Args) : Nat :=
  if a.total.w0 < a.threshold.w0 then 47 else
  resultPrior3 a

def resultReached1 (a : Args) : Nat :=
  if a.total.w1 < a.threshold.w1 then 47 else
  if a.threshold.w1 < a.total.w1 then resultPrior3 a else
  resultReached0 a

def resultReached2 (a : Args) : Nat :=
  if a.total.w2 < a.threshold.w2 then 47 else
  if a.threshold.w2 < a.total.w2 then resultPrior3 a else
  resultReached1 a

def resultReached3 (a : Args) : Nat :=
  if a.total.w3 < a.threshold.w3 then 47 else
  if a.threshold.w3 < a.total.w3 then resultPrior3 a else
  resultReached2 a

def resultSecond3 (a : Args) : Nat :=
  if a.linkHash.w3 ≠ a.priorHash.w3 then 47 else
  resultReached3 a

def resultSecond2 (a : Args) : Nat :=
  if a.linkHash.w2 ≠ a.priorHash.w2 then 47 else
  resultSecond3 a

def resultSecond1 (a : Args) : Nat :=
  if a.linkHash.w1 ≠ a.priorHash.w1 then 47 else
  resultSecond2 a

def resultSecond0 (a : Args) : Nat :=
  if a.linkHash.w0 ≠ a.priorHash.w0 then 47 else
  resultSecond1 a

def resultFirst3 (a : Args) : Nat :=
  if a.payloadHash.w3 ≠ a.terminalHash.w3 then 47 else
  resultSecond0 a

def resultFirst2 (a : Args) : Nat :=
  if a.payloadHash.w2 ≠ a.terminalHash.w2 then 47 else
  resultFirst3 a

def resultFirst1 (a : Args) : Nat :=
  if a.payloadHash.w1 ≠ a.terminalHash.w1 then 47 else
  resultFirst2 a

def resultFirst0 (a : Args) : Nat :=
  if a.payloadHash.w0 ≠ a.terminalHash.w0 then 47 else
  resultFirst1 a

def resultParentPresent (a : Args) : Nat :=
  if a.parent = 0 then 47 else
  resultFirst0 a

def resultBlockPresent (a : Args) : Nat :=
  if a.terminal = 0 then 47 else
  resultParentPresent a

def resultHash3 (a : Args) : Nat :=
  if a.overrideHash.w3 ≠ 0 then resultActivation a else
  resultBlockPresent a

def resultHash2 (a : Args) : Nat :=
  if a.overrideHash.w2 ≠ 0 then resultActivation a else
  resultHash3 a

def resultHash1 (a : Args) : Nat :=
  if a.overrideHash.w1 ≠ 0 then resultActivation a else
  resultHash2 a

def resultHash0 (a : Args) : Nat :=
  if a.overrideHash.w0 ≠ 0 then resultActivation a else
  resultHash1 a

private theorem quad_eq (x y : Quad) :
    x = y ↔ x.w0 = y.w0 ∧ x.w1 = y.w1 ∧ x.w2 = y.w2 ∧ x.w3 = y.w3 := by
  cases x; cases y; simp

private theorem ite_and {p q : Prop} [Decidable p] [Decidable q] {x y : Nat} :
    (if p ∧ q then x else y) = if p then (if q then x else y) else y := by
  by_cases h : p <;> simp [h]

private theorem if_test {p : Prop} [Decidable p] (b c : Bool) (x y : Nat) :
    (if (if p then b else c) then x else y) =
      if p then (if b then x else y) else (if c then x else y) := by
  by_cases h : p <;> simp [h]

theorem prior (a : Args) :
    resultPrior3 a = if lower a.earlier a.threshold then 0 else 47 := by
  unfold resultPrior3 resultPrior2 resultPrior1 resultPrior0 lower U256Lo.limbsLo
  simp only [if_test, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

theorem reached (a : Args) :
    resultReached3 a = if lower a.total a.threshold then 47 else resultPrior3 a := by
  unfold resultReached3 resultReached2 resultReached1 resultReached0 lower U256Lo.limbsLo
  simp only [if_test, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

theorem matchOverride (a : Args) :
    resultOverride0 a = if a.payloadHash = a.overrideHash then 0 else 47 := by
  simp only [quad_eq]
  unfold resultOverride0 resultOverride1 resultOverride2 resultOverride3
  simp only [ite_not,ite_and]

theorem matchSecond (a : Args) :
    resultSecond0 a = if a.linkHash = a.priorHash then resultReached3 a else 47 := by
  simp only [quad_eq]
  unfold resultSecond0 resultSecond1 resultSecond2 resultSecond3
  simp only [ite_not,ite_and]

theorem matchFirst (a : Args) :
    resultFirst0 a = if a.payloadHash = a.terminalHash then resultSecond0 a else 47 := by
  simp only [quad_eq]
  unfold resultFirst0 resultFirst1 resultFirst2 resultFirst3
  simp only [ite_not,ite_and]

theorem select (a : Args) :
    resultHash0 a = if a.overrideHash = zero then resultBlockPresent a else resultActivation a := by
  simp only [quad_eq]
  unfold resultHash0 resultHash1 resultHash2 resultHash3
  simp only [ite_not,ite_and]
  <;> rfl

theorem correct (a : Args) : resultHash0 a = decision a := by
  rw [select,decision]
  split
  · rw [resultBlockPresent,resultParentPresent,matchFirst,matchSecond,reached,prior]
    simp only [ite_and,ite_not, Bool.eq_false_iff]
  · rw [resultActivation,matchOverride]
    simp only [ite_and,← Nat.not_lt,ite_not]

theorem post (m : Memory) (a : Args) : Post m a (resultHash0 a) m :=
  ⟨⟨correct a,rfl⟩,fun _ _ => rfl⟩

end Lantern.Proofs.ValidateMergeBlock
