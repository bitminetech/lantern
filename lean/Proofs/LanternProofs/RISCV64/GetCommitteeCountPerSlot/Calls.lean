import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Program


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (callUpper callLower callWordsDecode signedDisplacement)

private theorem reassemble (x : BitVec 32) :
    ((((x.extractLsb' 24 8).append (x.extractLsb' 16 8)).append (x.extractLsb' 8 8)).append
        (x.extractLsb' 0 8)) = x := by
  change (((x.extractLsb' 24 8 +++ x.extractLsb' 16 8) +++ x.extractLsb' 8 8) +++ x.extractLsb' 0 8 : BitVec 32) = x
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem linkedCalls (pr : Preset) (c : Calls) :
    word pr c (seedSite pr) = callUpper c.seed ∧
    word pr c (seedSite pr+4) = callLower c.seed ∧
    word pr c (keySite pr) = callUpper c.key ∧
    word pr c (keySite pr+4) = callLower c.key ∧
    word pr c (findSite pr) = callUpper c.find ∧
    word pr c (findSite pr+4) = callLower c.find := by
  cases pr <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    (simp (config := {decide := true}) only [word,wordAt,linkedByte,seedSite,keySite,findSite,
      callByte,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,↓reduceIte]
     exact reassemble _)

theorem reaches (site dest : Addr) (al : dest.getLsbD 0 = false)
    (range : signedDisplacement (dest-site) = dest-site) :
    (site + signedDisplacement (dest-site)) &&& 0xfffffffffffffffe#64 = dest :=
  Lantern.RISCV64.lantern_get_seed.signedCallTarget _ _ al range

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
