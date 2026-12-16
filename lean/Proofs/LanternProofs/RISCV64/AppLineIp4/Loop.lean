import LanternProofs.RISCV64.AppLineIp4.Read

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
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

theorem groups (he : Entry m a) (ha : admitted e m a) (k i n : Nat) {u : SailMachine} {s : CPU}
    (sum : i+k = 4) (H : Core e a (if i < 4 then 20 else 104) i n u s)
    (pr : Progress m a s.mem n (render a.ip i k)) :
    Play e m a u s (groupLog e a i n k) := by
  induction k generalizing i n u s with
  | zero =>
    rw [ite_eq_right (by omega)] at H
    exact publishSize he ha H.pc H.line H.used pr (.inl rfl)
  | succ k ih =>
    rw [ite_eq_left (by omega)] at H
    rw [groupLog]
    refine readPart he ha (by omega) H pr _ ?_
    intro u s H val packed pr
    refine divideAll H _ a.ip[i]!.isLt (sep i) val packed _ ?_
    intro v b B packB same
    have good := groupInfo a.ip i
    rw [render] at pr
    refine send he ha (by omega) (part a.ip i) _ B good.2.1 good.2.2
      (fun eq => by have h := good.1;rw [eq] at h;exact Nat.not_lt_zero _ h)
      (bs := render a.ip (i+1) k) (by rw [same];exact pr) packB ?_
    intro w t ht done
    exact ih _ _ (by omega) ht done

end Lantern.Proofs.RISCV64.AppLineIp4
