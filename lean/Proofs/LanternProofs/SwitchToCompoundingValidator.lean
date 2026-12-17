import LanternReference.SwitchToCompoundingValidator
import LanternProofs.QueueExcessActiveBalance

namespace Lantern.Reference.SwitchToCompoundingValidator

open Lantern.Contract Lantern.Models
open EthLib.Consensus (Validator BeaconState queueExcessActiveBalance switchToCompoundingValidator getValidator)
export QueueExcessActiveBalance (enough shiftNat shifted word)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {a : Args} {m f g b : Memory} {i j : Nat} {q : Address}

def switched (m : Memory) (a : Args) : Memory :=
  fun q => if q = addr (credential a) then 2 else m q

theorem written (he : Entry m a) (w : Writable a q) : Within a.state a.extent q := by
  rcases w with ⟨_,h⟩ | w
  · have := he.bounds
    unfold Within credential at h
    unfold Within
    omega
  · exact he.written w

theorem allowPrefix (hs : space a) (h : Within (credential a) 1 q) : Writable a q :=
  .inl ⟨hs,h⟩
theorem allowCount (ok : Good a) (h : Within (base a+8) 8 q) : Writable a q :=
  .inr (ok.count h)
theorem allowBalance (ok : Good a) (h : Within (cell a) 8 q) : Writable a q :=
  .inr (ok.balance h)
theorem allowData (ok : Good a) (hi : i < 24) (h : Within (dst a+8*i) 8 q) : Writable a q :=
  .inr (ok.data hi h)

theorem postError (no : ¬space a) : Post m a 1 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  rw [result,ite_eq_right (show ¬sufficient a from no)]
  exact ⟨rfl,rfl⟩

theorem rollback {status : Nat} (h : Post m a status f) (bad : status ≠ 0) :
    ∀ q, Within a.state a.extent q → f q = m q := by
  have res := h.1
  unfold result at res
  split at res
  · exact (bad res.1).elim
  · rw [res.2];simp

theorem switchEntry (he : Entry m a) : Entry (switched m a) a := by
  have b := he.bounds
  have keep (x : Nat) (fit : x+8 ≤ 2^64)
      (apart : x+8 ≤ src a+48 ∨ src a+49 ≤ x) :
      u64At (switched m a) x = u64At m x := by
    apply readCongr
    intro k hk
    apply ite_eq_right
    intro h
    have := congrArg BitVec.toNat h
    unfold credential at this
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have i := he.indexFit
  have a' := he.apart
  unfold Fits at i
  unfold Apart at a'
  exact { he with
    sizeEq := (keep _ (by omega) (by omega)).trans he.sizeEq
    indexEq := (keep _ (by omega) (by omega)).trans he.indexEq
    valsEq := (keep _ (by omega) (by omega)).trans he.valsEq
    valsCount := (keep _ (by omega) (by omega)).trans he.valsCount
    balsEq := (keep _ (by omega) (by omega)).trans he.balsEq
    balsCount := (keep _ (by omega) (by omega)).trans he.balsCount
    startEq := (keep _ (by omega) (by omega)).trans he.startEq
    countEq := (keep _ (by omega) (by omega)).trans he.countEq
    nextEq := (keep _ (by omega) (by omega)).trans he.nextEq
    balanceEq := (keep _ (by omega) (by omega)).trans he.balanceEq }

def updated (v : Validator) : Validator :=
  { v with withdrawalCredentials := v.withdrawalCredentials.set 0 2 }

private theorem switchKey (he : Entry m a) {v : Validator} (key : Key m a v) :
    Key (switched m a) a (updated v) := by
  have := he.bounds
  have keep (j : Nat) (hj : j < 80) (ne : j ≠ 48) :
      byteAt (switched m a) (src a+j) = byteAt m (src a+j) := by
    unfold byteAt switched credential
    rw [ite_eq_right]
    intro h
    have eq := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq
    omega
  constructor
  · simp only [updated,key.1]
    congr 2
    funext i
    exact (keep i.val (by omega) (by omega)).symm
  · simp only [updated,key.2]
    apply Vector.ext
    intro i hi
    by_cases z : i = 0
    · subst i
      simp [byteAt,switched,credential]
      <;> rfl
    · simp [Ne.symm z,Nat.add_assoc,keep (48+i) (by omega) (by omega)]


private theorem preserved (st t : StateAt a) (era : .pectra ≤ forkToEthLib a.fork)
    (h : queueExcessActiveBalance st era (UInt64.ofNat a.pos) = .ok t) :
    t.validators.data = st.validators.data := by
  unfold queueExcessActiveBalance at h
  cases g : EthLib.Consensus.getBalance st (UInt64.ofNat a.pos) with
  | error e => simp [g,bind,Except.bind] at h
  | ok v =>
    simp only [g,bind,Except.bind] at h
    split at h
    · cases g' : getValidator st (UInt64.ofNat a.pos) with
      | error e => simp [g'] at h
      | ok val =>
        simp only [g'] at h
        generalize EthLib.Consensus.appendWithinLimit _ _ = xs at h
        cases xs with
        | error e => contradiction
        | ok xs =>
          by_cases inside : (UInt64.ofNat a.pos).toNat < st.balances.data.size <;>
            simp only [BeaconState.setBalance,inside,dite_true,dite_false] at h <;> cases h
          rfl
    · cases h; rfl

private theorem done (he : Entry m a) (ok : space a)
    (h : QueueExcessActiveBalance.Post (switched m a) a 0 f) : Post m a 0 f := by
  have b := he.bounds
  have res := h.1
  rw [QueueExcessActiveBalance.result,ite_eq_left
    (show QueueExcessActiveBalance.sufficient a from fun _ => ok)] at res
  refine ⟨?_,?_⟩
  · rw [result,ite_eq_left (show sufficient a from ok)]
    refine ⟨rfl,?_⟩
    intro st era v hb hv key sz
    have ix := UInt64.toNat_ofNat_of_lt' b.2.1
    have get : getValidator st (UInt64.ofNat a.pos) = .ok v := by
      unfold getValidator;rw [ix,hv]
    have inside : a.pos < st.validators.data.size := by
      apply Classical.byContradiction
      intro bad
      rw [Array.getElem?_eq_none (by omega)] at hv
      contradiction
    let changed := st.putValidator a.pos inside (updated v)
    have val : changed.validators.data[a.pos]? = some (updated v) := by
      change (st.validators.data.set a.pos (updated v) inside)[a.pos]? = _
      simp [inside]
    obtain ⟨t,run,bal,queue,cnt⟩ := res.2 changed era (updated v) hb val (switchKey he key) sz
    refine ⟨t,?_,⟨updated v,?_,?_⟩,bal,queue,cnt⟩
    · unfold switchToCompoundingValidator
      simp only [get,bind,Except.bind,BeaconState.setValidator,ix,dite_eq_left inside]
      exact run
    · rw [preserved changed t era run]
      exact val
    · have key' := switchKey he key
      have keep (j : Nat) (hj : j < 80) : byteAt f (src a+j) = byteAt (switched m a) (src a+j) := by
        unfold byteAt
        rw [h.2]
        intro hw
        rcases hw.2 with z|z|z <;> unfold Within at z <;>
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z <;> (try unfold prevCount at z) <;> omega
      constructor
      · rw [key'.1]
        congr 2
        funext i
        exact (keep i.val (by omega)).symm
      · rw [key'.2]
        apply congrArg Vector.ofFn
        funext i
        rw [Nat.add_assoc,keep _ (by omega)]
  · intro q no
    rw [h.2 q (fun z => no (.inr z))]
    apply ite_eq_right
    intro eq
    apply no
    apply allowPrefix ok
    rw [eq]
    unfold Within credential
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem noExcess (he : Entry m a) (hs : space a) (no : ¬threshold < a.balance) :
    Post m a 0 (switched m a) :=
  done he hs (QueueExcessActiveBalance.unchanged (switchEntry he) no)

abbrev Filled (m : Memory) (a : Args) (i : Nat) (f : Memory) :=
  QueueExcessActiveBalance.Filled (switched m a) a i f

theorem start (he : Entry m a) (ok : Good a)
    (cnt : Write (switched m a) (base a+8) (a.count+1) b) (bal : Write b (cell a) threshold f) :
    Filled m a 0 f := QueueExcessActiveBalance.start (switchEntry he) ok cnt bal

theorem complete (he : Entry m a) (ok : Good a) (h : Filled m a 24 f) : Post m a 0 f :=
  done he ok.fits (h.finish (switchEntry he) ok)
end Lantern.Reference.SwitchToCompoundingValidator
