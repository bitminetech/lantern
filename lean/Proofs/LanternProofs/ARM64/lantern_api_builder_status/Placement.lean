import LanternProofs.ARM64.lantern_api_builder_status.Execution

namespace Lantern.Proofs.ARM64.lantern_api_builder_status

/-- The complete linked BL word retains the opcode and signed immediate. -/
def linked (leaf caller site resume failure : Nat) (word : BitVec 32) : Prop :=
  leaf < caller ∧ leaf + 44 ≤ caller ∧ site = caller + 132 ∧ resume = site + 4 ∧
  word.toNat / 2 ^ 26 = 0x25 ∧ (site : Int) + 4 * (word.setWidth 26).toInt = leaf ∧
  failure = caller + 0x134 ∧ resume + 8 ≤ failure ∧ failure < 2 ^ 64 ∧
  leaf % 4 = 0 ∧ site % 4 = 0 ∧ resume % 4 = 0

end Lantern.Proofs.ARM64.lantern_api_builder_status
