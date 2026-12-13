import LanternProofs.ARM64.lantern_committee_cache_size.Execution

namespace Lantern.Proofs.ARM64.lantern_committee_cache_size

open Arm64 Lantern.Proofs.ARM64.Contract Lantern.Reference.CommitteeCacheSize

/-- The full modeled return condition also preserves the link register, vector registers and FPSR. -/
def abiMachine : Lantern.Contract.Machine Args :=
  { machine with
    returned := fun e f =>
      Returned e f ∧ f.readReg64 (r 30) = e.state.readReg64 (r 30) ∧ f.vregs = e.state.vregs ∧ f.fpsr = e.state.fpsr }

end Lantern.Proofs.ARM64.lantern_committee_cache_size
