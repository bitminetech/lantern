import LanternReference.IsBidCompatibleWithHead

namespace Lantern.Proofs.IsBidCompatibleWithHead

open Lantern.Models Lantern.Contract Lantern.Reference Lantern.Reference.IsBidCompatibleWithHead

abbrev flag := decision

theorem flag_lt (a : Args) : (flag a).toNat < 2^64 := by cases flag a <;> decide

theorem accepted {m f : Memory} {a : Args}
    (value : u64At f a.out = (flag a).toNat) (outside : ∀ q, ¬Writable a q → f q = m q) :
    Post m a 0 f :=
  ⟨⟨rfl,flag_lt a,value⟩,outside⟩

set_option maxHeartbeats 3600000 in
theorem bits (a : Args) :
    ((((addr a.late.toNat ||| addr a.equiv.toNat) &&& addr a.adjacent.toNat) &&& (addr a.parent.toNat &&& addr a.payload.toNat)) ||| (((((addr a.block.toNat ^^^ addr a.payload.toNat) &&& addr a.full.toNat) ^^^ addr a.payload.toNat) &&& addr a.head.toNat) &&& ((addr a.parent.toNat &&& addr a.payload.toNat) ^^^ 1#64))) =
        addr (flag a).toNat := by
  unfold flag decision
  cases a.parent <;> cases a.payload <;> cases a.adjacent <;> cases a.late <;>
    cases a.equiv <;> cases a.head <;> cases a.full <;> cases a.block <;> decide

end Lantern.Proofs.IsBidCompatibleWithHead
