import LanternProofs.ARM64.ActivationChurn.ComputeBalance
import LanternProofs.ARM64.ActivationChurn.ComputeExit

namespace Lantern.Proofs.ARM64.ActivationChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem compute {s9 : Arm64.State} (h : Layout k e a l) (v : Valid k e m a) (ent : Entry k m a)
    (r : Resume k e m a t) (good : (t.readReg64 (argReg 0)).toNat = Status.OK)
    (ld : Loaded k e m a t s9) : ∃ u, Computed k e m a t s9 u := by
  cases k
  · exact BalanceCode.compute h v ent r good ld
  · exact ExitCode.compute h v ent r good ld

end Lantern.Proofs.ARM64.ActivationChurn
