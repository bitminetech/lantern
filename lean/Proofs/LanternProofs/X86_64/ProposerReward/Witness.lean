import LanternProofs.X86_64.ProposerReward.Sample

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)

theorem nonVacuity : ∃ e m, ∃ a : Args, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨en,v,h⟩ := witness
  exact ⟨sampleEnv,wMem.read,sample,en,v,site,h⟩

end Lantern.Proofs.X86_64.ProposerReward
