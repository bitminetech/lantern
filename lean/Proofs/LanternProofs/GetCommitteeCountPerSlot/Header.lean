import LanternProofs.GetCommitteeCountPerSlot.Result

namespace Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Models
open GetActiveValidatorIndices (validatorsOffset)

def countOffset (a : Args) := validatorsOffset a.preset + 8
def dataOffset (a : Args) := validatorsOffset a.preset
def countAddr (a : Args) := a.state + countOffset a
def dataAddr (a : Args) := a.state + dataOffset a

structure Input (a : Args) (m : Memory) (p v : Nat) : Prop where
  fit : Fits p 8
  align : p % 8 = 0
  readable : ∀ q, Within p 8 q → Readable a q
  value : u64At m p = v

variable {m b : Memory} {a : Args} {p v : Nat} {stk text : Address → Prop} {q : Nat}

theorem countInput (he : Entry m a) : Input a m (countAddr a) (total m a) := by
  have head := headerRoom he
  have hf := he.stateFit
  have al := he.stateAligned
  have val : validatorsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
  refine ⟨?_,?_,fun t ht => .inl ?_,rfl⟩ <;>
    simp only [countAddr,countOffset,Fits,Within] at * <;> omega

theorem baseInput (he : Entry m a) : Input a m (dataAddr a) (baseOffset m a) := by
  have head := headerRoom he
  have hf := he.stateFit
  have al := he.stateAligned
  have val : validatorsOffset a.preset % 8 = 0 := by cases a.preset <;> decide
  refine ⟨?_,?_,fun t ht => .inl ?_,rfl⟩ <;>
    simp only [dataAddr,dataOffset,Fits,Within] at * <;> omega

theorem epochInput (he : Entry m a) : Input a m a.epoch (u64At m a.epoch) :=
  ⟨he.epochFit,he.epochAligned,fun _ h => .inr (.inl h),rfl⟩

theorem scratchInput (he : Entry m a) : Input a m a.scratch a.room := by
  have fit := he.scratchFit
  have len := he.header
  exact ⟨by unfold Fits at *;omega,he.scratchAligned,fun _ h => .inr (.inr (.inl h)),he.size⟩

theorem Input.agree (h : Input a m p v) (d : Space a stk text q) (before : Before stk m b) :
    u64At b p = v := (sameRead (before.read d h.fit h.readable)).trans h.value

theorem inputStart (m : Memory) (a : Args) :
    addr (baseOffset m a) + addr a.state = addr (cursor m a 0) := by
  rw [cursorEq,BitVec.add_comm,← BitVec.ofNat_add,Nat.mul_zero,Nat.add_zero]

theorem inputCount (he : Entry m a) : (addr (total m a)).toNat = total m a :=
  Nat.mod_eq_of_lt (Nat.lt_trans (countLt he) (by decide))

theorem lowNat (p : Preset) : (addr (low p)).toNat = low p := by cases p <;> decide

end Lantern.Reference.GetCommitteeCountPerSlot
