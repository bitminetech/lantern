import LanternReference.ShouldExtendPayload

namespace Lantern.Proofs.ShouldExtendPayload

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.ShouldExtendPayload

abbrev flag := decision

theorem flag_lt (a : Args) : (flag a).toNat < 2^64 := by cases flag a <;> decide

theorem accepted {m f : Memory} {a : Args}
    (value : u64At f a.out = (flag a).toNat) (outside : ∀ q, ¬Writable a q → f q = m q) :
    Post m a 0 f :=
  ⟨⟨rfl,flag_lt a,value⟩,outside⟩

theorem bits (a : Args) :
    (((addr a.timely.toNat &&& addr a.available.toNat) |||
      ((addr a.child.toNat ^^^ 1#64) ||| addr a.full.toNat)) &&& addr a.verified.toNat) =
        addr (flag a).toNat := by
  unfold flag decision
  cases a.verified <;> cases a.timely <;> cases a.available <;> cases a.child <;> cases a.full <;> decide

end Lantern.Proofs.ShouldExtendPayload
