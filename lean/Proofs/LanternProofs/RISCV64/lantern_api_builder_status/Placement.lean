import LanternProofs.RISCV64.lantern_api_builder_status.Execution

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

/-- The uniformly mapped addresses use the exact AUIPC/JALR immediates, with
JALR clearing bit zero. These calls reach even entry addresses, retaining the
byte displacement of the real linked instructions. -/
def linked (leaf caller site resume failure : Nat) (upper lower : BitVec 32) : Prop :=
  0x80000000 ≤ leaf ∧ leaf < caller ∧ leaf + 48 ≤ caller ∧
  leaf % 2 = 0 ∧ site % 2 = 0 ∧ resume % 2 = 0 ∧
  site = caller + 114 ∧ resume = site + 8 ∧ failure = caller + 0x10e ∧
  resume + 4 ≤ failure ∧ failure < 0x100000000 ∧
  (upper &&& 0xfff) = 0x097 ∧ (lower &&& 0xfffff) = 0x080e7 ∧
  (site : Int) + ((upper >>> 12).setWidth 20).toInt * 4096 + ((lower >>> 20).setWidth 12).toInt = leaf

end Lantern.Proofs.RISCV64.lantern_api_builder_status
