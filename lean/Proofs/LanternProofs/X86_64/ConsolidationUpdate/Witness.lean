import LanternProofs.X86_64.ConsolidationUpdate.Equal
import LanternProofs.X86_64.ConsolidationUpdate.Sample

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem nonVacuity : ∃ e m a, (spec .consolidation).entry m a ∧ machine.admissible e m a := witness

end Lantern.Proofs.X86_64.ConsolidationUpdate
