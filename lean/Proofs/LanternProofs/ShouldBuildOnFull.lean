import LanternReference.ShouldBuildOnFull

namespace Lantern.Proofs.ShouldBuildOnFull

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.ShouldBuildOnFull
open EthLib.Base

def nextSlot (a : Args) := a.head.toNat + 1
def flag (a : Args) :=
  if nextSlot a = a.requested.toNat then a.full && !(a.late || a.missing) else a.full

theorem flag_lt (a : Args) : (flag a).toNat < 2^64 := by cases flag a <;> decide

theorem fits (a : Args) : a.head.toNat < 2^64 ∧ a.requested.toNat < 2^64 :=
  ⟨a.head.toNat_lt,a.requested.toNat_lt⟩

theorem reject {a : Args} (m : Memory) (bad : 2^64 ≤ nextSlot a) : Post m a 4 m := by
  refine ⟨?_,fun _ _ => rfl⟩
  unfold nextSlot at bad
  unfold result decision Uint64.addChecked
  simp only [show (1:UInt64).toNat = 1 from rfl]
  rw [ite_eq_right (Nat.not_lt.mpr bad)]
  exact ⟨rfl,trivial⟩

theorem choice {a : Args} (good : nextSlot a < 2^64) : decision a = .ok (flag a) := by
  unfold nextSlot at good
  have eq : (a.head+1 : UInt64) = a.requested ↔ nextSlot a = a.requested.toNat := by
    rw [← UInt64.toNat_inj,UInt64.toNat_add,show (1:UInt64).toNat = 1 from rfl,Nat.mod_eq_of_lt good]
    rfl
  unfold decision Uint64.addChecked
  simp only [show (1:UInt64).toNat = 1 from rfl]
  rw [ite_eq_left good]
  simp only [Except.mapError,Bind.bind,Except.bind,ne_eq,eq]
  by_cases same : nextSlot a = a.requested.toNat
  · cases hf : a.full <;> cases hl : a.late <;> cases hm : a.missing <;>
      simp [hf,hl,hm,same,flag] <;> rfl
  · simp [same,flag] <;> rfl

theorem accepted {m f : Memory} {a : Args} (good : nextSlot a < 2^64)
    (value : u64At f a.out = (flag a).toNat) (outside : ∀ q, ¬Writable a q → f q = m q) :
    Post m a 0 f := by
  refine ⟨?_,outside⟩
  unfold result
  rw [choice good]
  exact ⟨rfl,flag_lt a,value⟩

theorem both (a : Args) (same : nextSlot a = a.requested.toNat) :
    (addr a.full.toNat &&& ((addr a.late.toNat ||| addr a.missing.toNat) ^^^ 1#64)) =
      addr (flag a).toNat := by
  unfold flag;rw [ite_eq_left same]
  cases a.full <;> cases a.late <;> cases a.missing <;> decide

theorem mask (a : Args) (same : nextSlot a = a.requested.toNat) :
    (addr a.full.toNat &&& ~~~(addr a.late.toNat ||| addr a.missing.toNat)) =
      addr (flag a).toNat := by
  unfold flag;rw [ite_eq_left same]
  cases a.full <;> cases a.late <;> cases a.missing <;> decide

theorem other (a : Args) (different : nextSlot a ≠ a.requested.toNat) :
    addr a.full.toNat = addr (flag a).toNat := by unfold flag;rw [ite_eq_right different]

end Lantern.Proofs.ShouldBuildOnFull
