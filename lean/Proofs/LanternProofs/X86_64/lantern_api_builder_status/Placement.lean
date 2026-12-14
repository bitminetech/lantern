import LanternProofs.X86_64.lantern_api_builder_status.Execution

namespace Lantern.Proofs.X86_64.lantern_api_builder_status

/-- The immediate is the four bytes after the linked E8 opcode. -/
def linked (leaf caller site resume failure : Nat) (immediate : BitVec 32) : Prop :=
  leaf < caller ∧ leaf + 42 ≤ caller ∧ site = caller + 140 ∧ resume = site + 5 ∧
  (resume : Int) + immediate.toInt = leaf ∧ failure = caller + 0x135 ∧
  resume + 14 ≤ failure ∧ failure < 2 ^ 47

end Lantern.Proofs.X86_64.lantern_api_builder_status
