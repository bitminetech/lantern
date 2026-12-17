import LanternReference.ProcessEffectiveBalanceUpdates

namespace Lantern.Reference.ProcessEffectiveBalanceUpdates

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Validator BeaconState TransitionError withdrawalMaxEffectiveBalance
  updatedEffectiveBalance leavesBand updateEffectiveBalance processEffectiveBalanceUpdates
  getValidatorAt getBalanceAt liftAccessor)
open EthLib.Base.Uint64 (addChecked)
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600
set_option linter.unusedSimpArgs false

variable {a : Args} {m f g : Memory} {i j n x y : Nat} {q : Address}

private def over : TransitionError := .accessor (.arith .overflow)

private theorem cap_eq (v : Validator) (h : v.withdrawalCredentials[0].toNat = a.cred i) :
    (withdrawalMaxEffectiveBalance (toEthLibPreset a.preset) (forkToEthLib a.fork) v).toNat =
      cap a i := by
  have late : .pectra ≤ forkToEthLib a.fork ↔ (shape a).late = true := by
    unfold shape; cases a.fork <;> cases a.preset <;> decide
  have cred : EthLib.Consensus.hasCompoundingWithdrawalCredential v = true ↔ a.cred i = 2 := by
    unfold EthLib.Consensus.hasCompoundingWithdrawalCredential
      EthLib.Consensus.isCompoundingWithdrawalCredential
    rw [beq_iff_eq, ← UInt8.toNat_inj, h]
    rfl
  unfold cap high withdrawalMaxEffectiveBalance EthLib.Consensus.getMaxEffectiveBalance
  simp only [late,cred]
  split <;> rename_i h1
  · simp only [h1, true_and];split <;> cases a.preset <;> rfl
  · simp only [h1];cases a.preset <;> rfl

private theorem boost (x : UInt64) :
    liftAccessor (EthLib.Consensus.liftArith (.ok x)) = .ok x := rfl
private theorem reject :
    liftAccessor (EthLib.Consensus.liftArith (α := UInt64) (.error .overflow)) = .error over := rfl
private theorem okBind {α β : Type} (x : α) (k : α → Except TransitionError β) :
    (Except.ok x >>= k) = k x := rfl
private theorem errBind {α β : Type} (k : α → Except TransitionError β) :
    (Except.error over >>= k) = .error over := rfl

private def calcBand (b e limit : UInt64) : Except TransitionError UInt64 := do
  let outside ← leavesBand b e 250000000 1250000000
  return if outside then min (b - b % 1000000000) limit else e

private theorem reduceUpdate (p : Preset) (limit b e : UInt64) :
    updatedEffectiveBalance (toEthLibPreset p) limit b e = calcBand b e limit := by
  have inc : (toEthLibPreset p).EFFECTIVE_BALANCE_INCREMENT = 1000000000 := by cases p <;> decide
  have q : (toEthLibPreset p).HYSTERESIS_QUOTIENT = 4 := by cases p <;> decide
  have d : (toEthLibPreset p).HYSTERESIS_DOWNWARD_MULTIPLIER = 1 := by cases p <;> decide
  have u : (toEthLibPreset p).HYSTERESIS_UPWARD_MULTIPLIER = 5 := by cases p <;> decide
  have step : (1000000000 : UInt64) / 4 = 250000000 := by decide
  have d1 : (250000000 : UInt64).toNat * (1 : UInt64).toNat < 2^64 := by decide
  have d5 : (250000000 : UInt64).toNat * (5 : UInt64).toNat < 2^64 := by decide
  have m5 : (250000000 : UInt64) * 5 = 1250000000 := by decide
  have ok (x y : UInt64) (h : x.toNat * y.toNat < 2^64) :
      EthLib.Base.Uint64.mulChecked x y = .ok (x*y) := ite_eq_left h
  have m1 : (250000000 : UInt64) * 1 = 250000000 := by decide
  simp only [updatedEffectiveBalance,inc,q,d,u]
  simp only [step]
  simp only [ok _ _ d1,ok _ _ d5]
  simp only [m1,m5,boost]
  exact (show ∀ (k : UInt64 → UInt64 → Except TransitionError UInt64),
    (do let v ← Except.ok 250000000; let w ← Except.ok 1250000000; k v w) =
    k 250000000 1250000000 from fun _ => rfl) (fun x y => do
      let flag ← leavesBand b e x y
      return if flag then min (b - b % 1000000000) limit else e)

private theorem bandAux (b e dn up : UInt64) (d : dn.toNat = 250000000)
    (u : up.toNat = 1250000000) :
    (safe b.toNat e.toNat ∧ leavesBand b e dn up = .ok (decide (leaves b.toNat e.toNat))) ∨
    (¬safe b.toNat e.toNat ∧ leavesBand b e dn up = .error over) := by
  unfold safe leaves
  simp only [leavesBand,addChecked,d,u]
  by_cases h : b.toNat + 250000000 < 2^64
  · have low : b + dn < e ↔ b.toNat + 250000000 < e.toNat := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, d, Nat.mod_eq_of_lt h]
    by_cases down : b.toNat + 250000000 < e.toNat
    · left; refine ⟨⟨h,Or.inl down⟩,?_⟩
      simp only [boost,reject,okBind,errBind,h,ite_true,low,down,true_or,decide_true];rfl
    by_cases h' : e.toNat + 1250000000 < 2^64
    · left; refine ⟨⟨h,Or.inr h'⟩,?_⟩
      have large : e + up < b ↔ e.toNat + 1250000000 < b.toNat := by
        rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_add,u,Nat.mod_eq_of_lt h']
      simp only [boost,reject,okBind,errBind,h,h',ite_true,low,down,ite_false,false_or,large];rfl
    · right; refine ⟨fun v => h' (v.2.resolve_left down),?_⟩
      simp only [boost,reject,okBind,errBind,h,ite_true,low,down,ite_false,h']
  · right; refine ⟨fun h' => h h'.1,?_⟩
    simp only [boost,reject,okBind,errBind,h,ite_false]

private theorem update (p : Preset) (limit b e : UInt64) :
    (safe b.toNat e.toNat ∧ ∃ u, updatedEffectiveBalance (toEthLibPreset p) limit b e = .ok u ∧
      u.toNat = adjust b.toNat e.toNat limit.toNat) ∨
    (¬safe b.toNat e.toNat ∧ updatedEffectiveBalance (toEthLibPreset p) limit b e = .error over) := by
  rw [reduceUpdate]
  unfold calcBand
  rcases bandAux b e 250000000 1250000000 (by decide) (by decide) with ⟨h,hb⟩|⟨h,hb⟩
  · left
    simp only [hb]
    refine ⟨h, if leaves b.toNat e.toNat then min (b - b % 1000000000) limit else e, ?_, ?_⟩
    · simp only [okBind,decide_eq_true_eq];rfl
    · unfold adjust
      have inc : (1000000000 : UInt64).toNat = 1000000000 := by decide
      split
      · have hm : b % 1000000000 ≤ b := by
          rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
          exact Nat.mod_le _ _
        have mn (x y : UInt64) : (min x y).toNat = min x.toNat y.toNat := by
          rw [UInt64.min_def,Nat.min_def]
          simp only [UInt64.le_iff_toNat_le]
          split <;> rfl
        rw [mn,UInt64.toNat_sub_of_le _ _ hm,UInt64.toNat_mod,inc]
      · rfl
  · right; simp only [hb]; exact ⟨h,rfl⟩


private theorem replaced {st : StateAt a} (r : Represents a i st)
    (hi : i < st.validators.data.size) (u : UInt64) (hu : u.toNat = target a i) :
    Represents a (i+1) (st.putValidator i hi {st.validators.data[i] with effectiveBalance := u}) := by
  let v := {st.validators.data[i] with effectiveBalance := u}
  have sz : (st.validators.data.set i v hi).size = a.count := by
    rw [Array.size_set,r.sizeV]
  refine ⟨sz,r.sizeB,r.funds,?_,?_⟩
  · intro j hj
    change j < (st.validators.data.set i v hi).size at hj
    have h : j < st.validators.data.size := by rwa [Array.size_set] at hj
    change (st.validators.data.set i v hi)[j].withdrawalCredentials[0].toNat = _
    by_cases eq : i = j
    · subst j;rw [Array.getElem_set_self];exact r.cred i hi
    · rw [Array.getElem_set_ne hi h eq];exact r.cred j h
  · intro j hj
    change j < (st.validators.data.set i v hi).size at hj
    have h : j < st.validators.data.size := by rwa [Array.size_set] at hj
    change (st.validators.data.set i v hi)[j].effectiveBalance.toNat = _
    by_cases eq : i = j
    · subst j;rw [Array.getElem_set_self,ite_eq_left (Nat.lt_succ_self i)];exact hu
    · rw [Array.getElem_set_ne hi h eq,r.eff]
      split <;> split <;> first | rfl | omega

private theorem step {st : StateAt a} (r : Represents a i st) (hi : i < a.count) :
    (safe (a.bal i) (a.eff i) ∧ ∃ t, updateEffectiveBalance st i = .ok t ∧ Represents a (i+1) t) ∨
    (¬safe (a.bal i) (a.eff i) ∧ updateEffectiveBalance st i = .error over) := by
  have hv : i < st.validators.data.size := r.sizeV ▸ hi
  have hb : i < st.balances.data.size := r.sizeB ▸ hi
  let v := st.validators.data[i]
  let b := st.balances.data[i]
  let limit := withdrawalMaxEffectiveBalance (toEthLibPreset a.preset) (forkToEthLib a.fork) v
  have readV : liftAccessor (getValidatorAt st i) = .ok v := by
    unfold getValidatorAt;rw [Array.getElem?_eq_getElem hv];rfl
  have readB : liftAccessor (getBalanceAt st i) = .ok b := by
    unfold getBalanceAt;rw [Array.getElem?_eq_getElem hb];rfl
  have set (w : Validator) :
      liftAccessor (st.setValidatorAt i w) = .ok (st.putValidator i hv w) := by
    unfold BeaconState.setValidatorAt;rw [dite_eq_left hv];rfl
  have be : b.toNat = a.bal i := r.funds i hb
  have ee : v.effectiveBalance.toNat = a.eff i := (r.eff i hv).trans (ite_eq_right (Nat.lt_irrefl i))
  have ce : limit.toNat = cap a i := cap_eq v (r.cred i hv)
  have z := update a.preset limit b v.effectiveBalance
  rw [be,ee,ce] at z
  rcases z with ⟨h,u,ok,hu⟩|⟨h,bad⟩
  · refine Or.inl ⟨h,_,?_,replaced r hv u hu⟩
    simp only [updateEffectiveBalance,readV,readB,okBind]
    change (updatedEffectiveBalance (toEthLibPreset a.preset) limit b v.effectiveBalance >>=
      fun w => liftAccessor (st.setValidatorAt i {v with effectiveBalance := w})) = _
    rw [ok,okBind,set]
  · refine Or.inr ⟨h,?_⟩
    simp only [updateEffectiveBalance,readV,readB,okBind]
    change (updatedEffectiveBalance (toEthLibPreset a.preset) limit b v.effectiveBalance >>=
      fun w => liftAccessor (st.setValidatorAt i {v with effectiveBalance := w})) = _
    rw [bad,errBind]

private theorem fold (st : StateAt a) (r : Represents a 0 st) (hn : n ≤ a.count) :
    (validThrough a n ∧ ∃ t, (List.range n).foldlM updateEffectiveBalance st = .ok t ∧ Represents a n t) ∨
    (¬validThrough a n ∧ (List.range n).foldlM updateEffectiveBalance st = .error over) := by
  induction n with
  | zero => exact .inl ⟨fun i hi => by omega,st,rfl,r⟩
  | succ i ih =>
    rw [List.range_succ,List.foldlM_append]
    rcases ih (by omega) with ⟨h,t,ht,rep⟩|⟨h,bad⟩
    · rw [ht,okBind]
      rcases step rep hn with ⟨ok,t',eq,h'⟩|⟨bad,eq⟩
      · refine Or.inl ⟨?_,t',?_,h'⟩
        · intro j hj
          obtain rfl | hj := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
          · exact ok
          exact h j hj
        · simp only [List.foldlM_cons,eq,okBind];rfl
      · refine Or.inr ⟨fun z => bad (z i (Nat.lt_succ_self _)),?_⟩
        simp only [List.foldlM_cons,eq,errBind]
    · refine Or.inr ⟨fun z => h (fun j hj => z j (by omega)),?_⟩
      rw [bad,errBind]


theorem Entry.bounds (he : Entry m a) :
    a.state+a.extent ≤ 2^64 ∧ a.out+8 ≤ 2^64 ∧ a.count < 2^64 ∧
    a.state+8 ≤ headAt a ∧ headAt a+32 ≤ cursor a 0 ∧
    cursor a a.count ≤ funds a 0 ∧ funds a a.count ≤ a.state+a.extent ∧
    (a.state+a.extent ≤ a.out ∨ a.out+8 ≤ a.state) := by
  have st := he.stateFit
  have ot := he.outFit
  have ap := he.stateOut
  have := he.fixed
  have := he.order
  have := he.fits
  have : 8 ≤ valRef (shape a) ∧ valRef (shape a)+32 ≤ fixedBytes a.preset a.fork := by
    unfold shape;cases a.preset <;> cases a.fork <;> decide
  unfold Fits at st ot
  unfold Apart at ap
  unfold headAt cursor funds
  omega

theorem Entry.row (he : Entry m a) (hi : i < a.count) :
    a.state ≤ cursor a i ∧ cursor a i + 128 ≤ funds a 0 ∧
    funds a 0 ≤ funds a i ∧ funds a i+8 ≤ a.state+a.extent ∧
    a.bal i < 2^64 ∧ a.eff i < 2^64 := by
  have hb := he.bounds
  have b := u64At_lt m (funds a i)
  have e := u64At_lt m (cell a i)
  rw [he.balance i hi] at b
  rw [he.effective i hi] at e
  unfold cursor funds at *
  omega

theorem checkedNext (h : validThrough a i) (ok : safe (a.bal i) (a.eff i)) :
    validThrough a (i+1) := by
  intro j hj
  obtain rfl | lt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
  · exact ok
  exact h j lt

theorem finishError (hi : i < a.count) (no : ¬safe (a.bal i) (a.eff i))
    (wr : Write m a.out 4 f) : Post m a 0 f := by
  have bad : ¬allValid a := fun h => no (h i hi)
  refine ⟨⟨rfl,.inr ⟨wr,bad,?_⟩⟩,fun q h => wr.frame q (fun w => h (.inl w))⟩
  intro st r
  unfold processEffectiveBalanceUpdates
  rw [r.sizeV]
  exact ((fold st r (Nat.le_refl a.count)).resolve_left (fun h => bad h.1)).2

structure Applied (m : Memory) (a : Args) (n : Nat) (f : Memory) : Prop where
  done : ∀ i, i < n → HoldsU64 f (cell a i) (target a i)
  frame : ∀ q, ¬Changed a n q → f q = m q

theorem start (m : Memory) (a : Args) : Applied m a 0 m :=
  ⟨fun _ h => by omega, fun _ _ => rfl⟩

theorem Applied.after (h : Applied m a i f) (x : Nat) (lo : cursor a i ≤ x)
    (hi : x+8 ≤ 2^64) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply h.frame
  rintro ⟨j,hj,w⟩
  unfold Within at w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at w
  unfold cell cursor at *
  omega

theorem Applied.reads (h : Applied m a i f) (he : Entry m a) (hi : i < a.count) :
    u64At f (funds a i) = a.bal i ∧ u64At f (cell a i) = a.eff i ∧
    u64At f (cursor a i+48) = u64At m (cursor a i+48) := by
  have := he.row hi
  have := he.bounds
  unfold cell
  rw [h.after (funds a i) (by omega) (by omega),
    h.after (cursor a i+80) (by omega) (by omega),h.after (cursor a i+48) (by omega) (by omega)]
  exact ⟨he.balance i hi,he.effective i hi,rfl⟩

private theorem keep (fit : Fits x 8) (apart : x+8 ≤ y ∨ y+8 ≤ x)
    (frame : ∀ q, ¬Within y 8 q → f q = m q) : u64At f x = u64At m x := by
  apply readCongr
  intro k hk
  apply frame
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega



theorem Applied.step (h : Applied m a i f) (he : Entry m a) (hi : i < a.count)
    (wr : Write f (cell a i) (target a i) g) : Applied m a (i+1) g := by
  constructor
  · intro j hj
    obtain rfl | lt := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj)
    · exact wr.holds
    have := he.row hi
    have := he.bounds
    have ap : cell a j + 8 ≤ cell a i := by unfold cell cursor;omega
    have fit : Fits (cell a j) 8 := by unfold Fits cell;unfold cell at ap;omega
    exact ⟨(h.done j lt).1,(keep fit (.inl ap) wr.frame).trans (h.done j lt).2⟩
  · intro q no
    apply (wr.frame q (fun w => no ⟨i,by omega,w⟩)).trans
    apply h.frame
    rintro ⟨j,hj,w⟩
    exact no ⟨j,by omega,w⟩

theorem Applied.stay (h : Applied m a i f) (he : Entry m a) (hi : i < a.count)
    (inside : ¬leaves (a.bal i) (a.eff i)) : Applied m a (i+1) f := by
  apply h.step he hi
  rw [target,adjust,ite_eq_right inside]
  exact ⟨⟨(he.row hi).2.2.2.2.2,(h.reads he hi).2.1⟩,fun _ _ => rfl⟩

theorem Applied.finish (h : Applied m a a.count f) (he : Entry m a) (ok : allValid a)
    (wr : Write f a.out 0 g) : Post m a 0 g := by
  refine ⟨⟨rfl,.inl ⟨wr.holds,ok,?_,?_⟩⟩,?_⟩
  · intro j hj
    have := he.row hj
    have := he.bounds
    refine ⟨(h.done j hj).1, Eq.trans (keep ?_ ?_ wr.frame) (h.done j hj).2⟩
    · unfold Fits cell; omega
    · unfold cell; omega
  · intro st r
    unfold processEffectiveBalanceUpdates
    rw [r.sizeV]
    exact ((fold st r (Nat.le_refl a.count)).resolve_right (fun h => h.1 ok)).2
  · intro q no
    exact (wr.frame q (fun w => no (.inl w))).trans (h.frame q (fun w => no (.inr w)))

theorem rounded (h : leaves (a.bal i) (a.eff i)) :
    target a i = min (a.bal i - a.bal i % 1000000000) (cap a i) := by
  rw [target,adjust,ite_eq_left h]

theorem low (m : Memory) (x : Nat) : u64At m x % 256 = u8At m x := by
  have h : (byteAt m x).toNat < 256 := (byteAt m x).toBitVec.isLt
  simp only [u64At,readLE,u8At];omega

end Lantern.Reference.ProcessEffectiveBalanceUpdates
