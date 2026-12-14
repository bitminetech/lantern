import LanternProofs.X86_64.lantern_committee_cache_size.Execution

namespace Lantern.Proofs.X86_64.lantern_committee_cache_size

open X86 Lantern.Proofs.X86_64.Contract Lantern.Reference.CommitteeCacheSize

/-- The full modeled return condition also preserves the modeled nonvolatile floating-point controls and thread bases. -/
def abiMachine : Lantern.Contract.Machine Args :=
  { machine with
    returned := fun e f =>
      Returned e f ∧ f.mxcsr = e.cpu.mxcsr ∧ f.fsBase = e.cpu.fsBase ∧ f.gsBase = e.cpu.gsBase }

end Lantern.Proofs.X86_64.lantern_committee_cache_size
