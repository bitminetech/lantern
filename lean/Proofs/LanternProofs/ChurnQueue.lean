import EthLib.Consensus.Churn

namespace Lantern.Proofs.ChurnQueue

open EthLib.Consensus EthLib.Base EthLib.Base.Uint64

structure Input where
  earliest : Nat
  first : Nat
  rate : Nat
  left : Nat
  amount : Nat

structure Input.Bounded (x : Input) : Prop where
  earliest : x.earliest < 2^64
  first : x.first < 2^64
  rate : x.rate < 2^64
  left : x.left < 2^64
  amount : x.amount < 2^64

namespace Input
variable (x : Input)

def epoch := max x.earliest x.first
def available := if x.earliest < x.epoch then x.rate else x.left
def more := (x.amount - x.available - 1) / x.rate + 1
def product := x.more * x.rate
def enough := x.available + x.product
def advanced := x.epoch + x.more

def evaluate : Except ArithError (Nat × Nat) :=
  if x.amount ≤ x.available then .ok (x.epoch, x.available - x.amount)
  else if x.rate = 0 then .error .divisionByZero
  else if x.advanced < 2^64 ∧ x.product < 2^64 ∧ x.enough < 2^64 then
    .ok (x.advanced, x.enough - x.amount)
  else .error .overflow

def eth :=
  (churnQueue (UInt64.ofNat x.earliest) (UInt64.ofNat x.first)
    (UInt64.ofNat x.rate) (UInt64.ofNat x.left) (UInt64.ofNat x.amount)).map
    fun p => (p.1.toNat, p.2.toNat)

variable {x}
theorem epochLt (h : x.Bounded) : x.epoch < 2^64 := by
  have := h.earliest
  have := h.first
  unfold epoch
  omega

theorem availableLt (h : x.Bounded) : x.available < 2^64 := by
  unfold available
  split
  · exact h.rate
  · exact h.left

theorem moreLt (h : x.Bounded) (hg : x.available < x.amount) : x.more < 2^64 := by
  have h1 := Nat.div_le_self (x.amount - x.available - 1) x.rate
  have h2 := h.amount
  unfold more
  omega

theorem covers (hg : x.available < x.amount) (hp : 0 < x.rate) : x.amount ≤ x.enough := by
  have h := Nat.mod_lt (x.amount - x.available - 1) hp
  have he := Nat.div_add_mod (x.amount - x.available - 1) x.rate
  unfold enough product more
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (_ / _) x.rate]
  omega

private theorem extra {a b r : UInt64} (hg : b.toNat < a.toNat) :
    ((a - b - 1) / r + 1).toNat = (a.toNat - b.toNat - 1) / r.toNat + 1 := by
  have le : b ≤ a := Nat.le_of_lt hg
  have ha : a.toNat < 2^64 := a.toBitVec.isLt
  have one : (1 : UInt64) ≤ a - b := by
    change 1 ≤ (a - b).toNat
    rw [UInt64.toNat_sub_of_le _ _ le]
    omega
  have h1 := Nat.div_le_self (a.toNat - b.toNat - 1) r.toNat
  rw [UInt64.toNat_add,UInt64.toNat_div,UInt64.toNat_sub_of_le _ _ one,
    UInt64.toNat_sub_of_le _ _ le,show (1 : UInt64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]

private theorem epochEq (h : x.Bounded) :
    (max (UInt64.ofNat x.earliest) (UInt64.ofNat x.first)).toNat = x.epoch := by
  have ha := UInt64.toNat_ofNat_of_lt' h.earliest
  have hb := UInt64.toNat_ofNat_of_lt' h.first
  change (if UInt64.ofNat x.earliest ≤ UInt64.ofNat x.first then UInt64.ofNat x.first else UInt64.ofNat x.earliest).toNat = _
  unfold epoch
  split <;> rename_i hi
  · have hc : (UInt64.ofNat x.earliest).toNat ≤ (UInt64.ofNat x.first).toNat := hi
    omega
  · have hc : ¬ (UInt64.ofNat x.earliest).toNat ≤ (UInt64.ofNat x.first).toNat := hi
    omega

private theorem late {e a r v : UInt64}
    (he : e.toNat = x.epoch) (ha : a.toNat = x.amount)
    (hr : r.toNat = x.rate) (hv : v.toNat = x.available) (hg : x.available < x.amount) :
    Except.map (fun p : UInt64 × UInt64 => (p.1.toNat, p.2.toNat))
      (do
        let k ← divChecked (a-v-1) r
        let d := k+1
        let next ← addChecked e d
        let avail ← addChecked v (← mulChecked d r)
        pure (next,avail-a) : Except ArithError (UInt64 × UInt64)) = x.evaluate := by
  have hz : r = 0 ↔ x.rate = 0 := by
    rw [← hr];constructor
    · intro heq;rw [heq];rfl
    · intro h0;exact UInt64.toNat_inj.mp h0
  unfold evaluate
  rw [ite_eq_right (Nat.not_le_of_gt hg)]
  by_cases h0 : x.rate = 0
  · simp only [divChecked,ite_eq_left (hz.mpr h0),ite_eq_left h0];rfl
  have hk : ((a-v-1)/r+1).toNat = x.more := by
    rw [extra (by omega),ha,hv,hr];rfl
  simp only [divChecked, ite_eq_right (mt hz.mp h0), ite_eq_right h0, Bind.bind, Except.bind, addChecked,
    mulChecked,he,hk,hr,hv]
  by_cases ha' : x.advanced < 2^64
  · rw [ite_eq_left (show x.epoch + x.more < 2^64 from ha')]
    by_cases hp : x.product < 2^64
    · rw [ite_eq_left (show x.more * x.rate < 2^64 from hp)]
      simp only [UInt64.toNat_mul,hk,hr,Nat.mod_eq_of_lt (show x.more*x.rate < 2^64 from hp)]
      by_cases hsum : x.enough < 2^64
      · rw [ite_eq_left (show x.available + x.more*x.rate < 2^64 from hsum),ite_eq_left ⟨ha',hp,hsum⟩]
        have sum : (v+((a-v-1)/r+1)*r).toNat = x.enough := by
          rw [UInt64.toNat_add,hv,UInt64.toNat_mul,hk,hr,Nat.mod_eq_of_lt (show x.more*x.rate < 2^64 from hp),Nat.mod_eq_of_lt (show x.available + x.more*x.rate < 2^64 from hsum)]
          rfl
        have le : a ≤ v+((a-v-1)/r+1)*r := by
          change a.toNat ≤ (v+((a-v-1)/r+1)*r).toNat
          rw [ha, sum]
          exact covers hg (Nat.pos_of_ne_zero h0)
        simp only [Pure.pure,Except.pure,Except.map,UInt64.toNat_sub_of_le _ _ le,sum,ha,
          UInt64.toNat_add,he,hk,Nat.mod_eq_of_lt (show x.epoch+x.more < 2^64 from ha')]
        rfl
      · rw [ite_eq_right (show ¬ x.available + x.more*x.rate < 2^64 from hsum),ite_eq_right (fun h => hsum h.2.2)]
        rfl
    · rw [ite_eq_right (show ¬ x.more*x.rate < 2^64 from hp),ite_eq_right (fun h => hp h.2.1)]
      rfl
  · rw [ite_eq_right (show ¬ x.epoch + x.more < 2^64 from ha'),ite_eq_right (show ¬ (x.advanced < 2^64 ∧ x.product < 2^64 ∧ x.enough < 2^64) from fun h => ha' h.1)]
    rfl

theorem agreement (h : x.Bounded) : x.eth = x.evaluate := by
  let e := max (UInt64.ofNat x.earliest) (UInt64.ofNat x.first)
  let v := if UInt64.ofNat x.earliest < e then UInt64.ofNat x.rate else UInt64.ofNat x.left
  have he : e.toNat = x.epoch := epochEq h
  have hr := UInt64.toNat_ofNat_of_lt' h.rate
  have ha := UInt64.toNat_ofNat_of_lt' h.amount
  have hv : v.toNat = x.available := by
    have hc : UInt64.ofNat x.earliest < e ↔ x.earliest < x.epoch := by
      change (UInt64.ofNat x.earliest).toNat < e.toNat ↔ _
      rw [UInt64.toNat_ofNat_of_lt' h.earliest, he]
    simp only [v, hc,available]
    split
    · exact hr
    · exact UInt64.toNat_ofNat_of_lt' h.left
  have hc : UInt64.ofNat x.amount ≤ v ↔ x.amount ≤ x.available := by
    change (UInt64.ofNat x.amount).toNat ≤ v.toNat ↔ _
    rw [ha,hv]
  unfold eth churnQueue
  by_cases ok : x.amount ≤ x.available
  · rw [ite_eq_left (hc.mpr ok),evaluate,ite_eq_left ok]
    change Except.ok (e.toNat,(v-UInt64.ofNat x.amount).toNat) = _
    rw [UInt64.toNat_sub_of_le _ _ (hc.mpr ok),he,hv,ha]
  · rw [ite_eq_right (mt hc.mp ok)]
    exact late he ha hr hv (Nat.lt_of_not_ge ok)

end Input
end Lantern.Proofs.ChurnQueue
