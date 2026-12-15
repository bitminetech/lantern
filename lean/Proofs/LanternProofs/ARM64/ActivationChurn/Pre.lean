import LanternProofs.ARM64.ActivationChurn.PreBalance
import LanternProofs.ARM64.ActivationChurn.PreExit

namespace Lantern.Proofs.ARM64.ActivationChurn

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ActivationChurn Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem



theorem beginCall {k : Kind} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    (h : Layout k e a l) (hadm : Valid k e m a) : ∃ s, Pre k e a l s := by
  cases k
  · exact BalanceCode.beginCall h hadm
  · exact ExitCode.beginCall h hadm

end Lantern.Proofs.ARM64.ActivationChurn
