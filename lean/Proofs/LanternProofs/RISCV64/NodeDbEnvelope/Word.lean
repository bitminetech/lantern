import LanternProofs.RISCV64.NodeDbEnvelope.Tag

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeDbEnvelope

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeDbEnvelope
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}


def wordLog (e : Env) (a : Args) :=
  quiet e 52 :: if a.value = 0 then finishLog e a else tagLog e a

theorem selectWord (he : Entry m a) (ha : admitted e m a)
    (h : Ready e 52 u s) (orig : s.mem = m) (dst : s.reg 12 = addr a.out)
    (queryVal : s.reg 6 = addr a.slot) (wordVal : s.reg 5 = addr a.value)
    (live : a.live) :
    Runs e m a u s (wordLog e a) := by
  have hv := (he.inside live).2.2

  unfold wordLog
  refine emptyWord h _ hv wordVal _ rfl _ ?_
  intro w t H M same
  by_cases nz : a.value = 0
  · rw [ite_eq_left nz] at H ⊢
    exact closeResult he ha H (M.trans orig) ((same 12).trans dst) (by
      rw [same,wordVal,reference he,ite_eq_right (Nat.not_lt.mpr live.1),
        ite_eq_right (Nat.not_le.mpr live.2),recordId,ite_eq_left nz,nz])
  · rw [ite_eq_right nz] at H ⊢
    exact encode he ha H (M.trans orig) ((same 12).trans dst)
      ((same 6).trans queryVal) ((same 5).trans wordVal) live nz

end Lantern.Proofs.RISCV64.NodeDbEnvelope
