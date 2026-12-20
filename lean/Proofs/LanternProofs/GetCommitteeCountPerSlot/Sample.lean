import LanternProofs.GetCommitteeCountPerSlot.Layout

namespace Lantern.Reference.GetCommitteeCountPerSlot

def sample : Args :=
  ⟨.minimal,0x81000000,0x81002000,0,0x81003000,0x81400000,8192,1048600,0,0⟩

def sampleData (p : Address) : BitVec 8 :=
  if p == 0x81000001 then 32 else
  if p == 0x81001129 then 32 else
  if p == 0x81003000 then 24 else
  if p == 0x81003002 then 16 else
  0

theorem sampleBounds (p : Address) (hp : Readable sample p ∨ Within sample.out 8 p ∨
    Within sample.scratch sample.room p) : 0x81000000 ≤ p.toNat ∧ p.toNat < 0x81500000 := by
  simp only [sample,Readable,Within] at hp
  omega

theorem sampleEntry {m : Memory}
    (h : ∀ p : Address, 0x81000000 ≤ p.toNat → p.toNat < 0x81500000 → m p = sampleData p) :
    Entry m sample := by
  have same (p : Nat) (lo : 0x81000000 ≤ p) (hi : p+8 ≤ 0x81500000) :
      u64At m p = u64At sampleData p := by
    apply sameRead
    intro j hj
    apply h <;> rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega
  have reg : GetActiveValidatorIndices.validatorsPartOffsetAt sample.preset m sample.state =
      8192 := (same 0x81001128 (by decide) (by decide)).trans (by decide)
  have len : GetActiveValidatorIndices.validatorsCountAt sample.preset m sample.state =
      0 := (same 0x81001130 (by decide) (by decide)).trans (by decide)
  refine ⟨?_,?_,(same 0x81000000 (by decide) (by decide)).trans (by decide),
    ?_,?_,?_,?_,?_,?_,?_,?_,(same 0x81003000 (by decide) (by decide)).trans (by decide),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | rw [reg,len] <;> decide
    | rw [reg] <;> decide
    | decide
    | unfold Fits;decide
    | unfold Apart;decide
    | rw [ite_eq_left (by rfl)] <;> rfl

end Lantern.Reference.GetCommitteeCountPerSlot
