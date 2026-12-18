import LanternProofs.ProduceChoice

namespace Lantern.Proofs.ProduceChoice
open Lantern.Reference Lantern.Reference.ProduceChoice

def ltWord (x y : Limb) : Limb := if x.toNat < y.toNat then 1 else 0
def flag (b : Bool) := addr b.toNat

theorem rvCarry (x y c : Limb) :
    mulHi x y + ltWord (low x y c) c = high x y c := by
  rw [← highEq,← lowEq]
  congr 1
  rw [ltWord,BitVec.toNat_add,decideBit]
  unfold radix
  split <;> split <;> first | rfl | omega

theorem maskEq (c v : Limb) : v ||| ((0 : Limb) - ltWord 0 c) = fill c v := by
  unfold fill ltWord
  by_cases h : c = 0
  · simp [h]
  · have nz : (0 : Limb).toNat < c.toNat := by
      rw [← BitVec.toNat_inj,show (0 : Limb).toNat = 0 by rfl] at h
      change 0 < c.toNat
      omega
    rw [ite_eq_left nz,ite_eq_right h,show (0 : Limb) - 1 = -1 by decide]
    exact BitVec.or_allOnes

theorem rvBorrow (x y : Limb) (b : Bool) :
    ltWord x y ||| ltWord (x-y) (flag b) = flag (borrow x y b) := by
  unfold borrow flag ltWord
  rw [decideBit]
  rw [BitVec.toNat_sub]
  cases b <;> simp only [show false.toNat = 0 by rfl,show true.toNat = 1 by rfl,
    show (addr 0).toNat = 0 by rfl,show (addr 1).toNat = 1 by rfl]
  all_goals split <;> split <;> split <;> first | rfl | omega

theorem rvFirst (x y : Limb) : ltWord x y = flag (borrow x y false) := by
  rw [← rvBorrow]
  simp [ltWord,flag,addr]

theorem high0 (x y : Limb) : mulHi x y = high x y 0 := by
  simp only [mulHi,high,prodN,show (0 : Limb).toNat = 0 by rfl,Nat.add_zero]

theorem low0 (x y : Limb) : x * y = low x y 0 := by
  rw [← lowEq,show (0 : Limb) = 0#64 by rfl,BitVec.add_zero];rfl

end Lantern.Proofs.ProduceChoice
