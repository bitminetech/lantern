import LanternReference.AttestationSameSlot
import LanternReference.Ancestor

namespace Lantern.Reference.AttestationSameSlot

open Lantern.Models Lantern.Contract
export Ancestor (Write)
set_option maxHeartbeats 800000

variable {m : Memory} {a : Args}

def Post (m : Memory) (a : Args) (status : Nat) (f : Memory) :=
  result m a status f ∧ ∀ q, ¬Writable a q → f q = m q

theorem postError {s : Nat} (h : ref m a = (s,none)) : Post m a s m := by
  exact ⟨⟨by rw [h],by simp [h],fun _ _ _ => rfl,fun _ _ _ p => agrees p⟩,fun _ _ => rfl⟩

theorem postHit {f : Memory} {v : Nat} (h : ref m a = (0,some v)) (b : v ≤ 1)
    (w : Write m a.out v f) : Post m a 0 f := by
  refine ⟨⟨by rw [h],?_,fun bad => (bad rfl).elim,fun _ _ _ p => agrees p⟩,w.frame⟩
  intro y hy
  rw [h] at hy
  cases Option.some.inj hy
  exact ⟨b,w.holds⟩

theorem wordNat {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem slotLt (m : Memory) (a : Args) : slot m a < 2^64 := u64At_lt ..
theorem currentLt (m : Memory) (a : Args) : current m a < 2^64 := u64At_lt ..
theorem periodLt (a : Args) : period a < 2^64 := by unfold period;cases a.preset <;> decide

theorem pred (h : slot m a ≠ 0) : addr (slot m a) - 1 = addr (slot m a - 1) := by
  have eq : slot m a = slot m a - 1 + 1 := by omega
  conv => lhs;arg 1;arg 1;rw [eq]
  rw [show addr (slot m a - 1 + 1) = addr (slot m a - 1) + 1 from BitVec.ofNat_add ..]
  exact BitVec.add_sub_cancel ..

theorem bounds (a : Args) (i : Nat) : offset a i + 216 ≤ beaconStateMinBytes a.preset := by
  unfold offset period
  cases a.preset <;> simp only [slotsPerHistoricalRoot,beaconStateMinBytes] <;> omega

theorem masked (a : Args) (i : Nat) :
    addr i &&& addr (period a - 1) = addr (i % period a) := by
  unfold period
  cases a.preset <;> simp only [slotsPerHistoricalRoot,← BitVec.toNat_inj,BitVec.toNat_and,addr,BitVec.toNat_ofNat]
  · rw [show (8192 - 1) % 2^64 = 2^13 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod];omega
  · rw [show (64 - 1) % 2^64 = 2^6 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod];omega

theorem shifted (a : Args) (i : Nat) :
    addr (i % period a) <<< 5 = addr (offset a i) := by
  simp only [← BitVec.toNat_inj,addr,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    offset]
  omega

theorem rowAddr (a : Args) (i : Nat) : addr a.state + addr (offset a i) = addr (row a i) :=
  (BitVec.ofNat_add ..).symm

def diff (m : Memory) (a : Args) (i off : Nat) :=
  addr (u64At m (row a i + (184+off))) ^^^ addr (u64At m (a.vote + (16+off)))

def mask (m : Memory) (a : Args) (i : Nat) :=
  diff m a i 0 ||| diff m a i 8 ||| diff m a i 16 ||| diff m a i 24

private theorem orZero (x y : BitVec 64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := BitVec.or_eq_zero_iff
private theorem xorZero (x y : BitVec 64) : x ^^^ y = 0 ↔ x = y := BitVec.xor_eq_zero_iff

private theorem same (m : Memory) (p q : Nat) :
    addr (u64At m p) = addr (u64At m q) ↔ u64At m p = u64At m q := by
  constructor
  · intro h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt m _)] using congrArg BitVec.toNat h
  · exact congrArg addr

theorem maskEq (m : Memory) (a : Args) (i : Nat) :
    mask m a i = 0 ↔ head m a = block m a i := by
  rw [show head m a = block m a i ↔ block m a i = head m a from eq_comm,head,block]
  rw [ConsensusEquality.root_eq]
  simp only [mask,diff,orZero,xorZero,same,ConsensusEquality.words,Nat.add_assoc,Nat.add_zero,
    Bool.and_eq_true,decide_eq_true_eq,and_true,and_assoc]

theorem flag (m : Memory) (a : Args) :
    (if mask m a (slot m a) = 0 then (1#64) else 0) &&&
      (if mask m a (slot m a - 1) = 0 then 0 else 1) = addr (answer m a) := by
  simp only [answer,maskEq]
  split <;> split <;> rfl

theorem flagBound (m : Memory) (a : Args) : answer m a ≤ 1 := by
  unfold answer
  split
  · split <;> decide
  · decide

end Lantern.Reference.AttestationSameSlot
