import LanternProofs.ARM64.BaseReward.Invoke

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

theorem reloaded (h : Layout e a l) (v : Valid e m a) (r : Resume e m a t) :
    e.prog.CodeLoaded t.mem := by
  refine codeLoaded_of_mem_eq v.loaded (fun i hi => ?_) r.perm r.lazy
  rw [v.memory]
  apply r.outside
  apply fun hs => (v.stackApart _ hs).1 ?_
  have len : e.prog.code.length = e.textBytes := by
    rw [h.code, ofWords_code_length,h.text]; rfl
  have placed := v.placed
  rw [len] at hi
  have hb : e.prog.base = e.base := by rw [h.code]; rfl
  unfold image Within
  rw [hb, BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega


end Lantern.Proofs.ARM64.BaseReward
