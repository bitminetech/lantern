import LanternProofs.ARM64.AppLineIp4.Read

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

theorem groups (he : Entry m a) (ha : admitted e m a) (k i n : Nat) {s : State}
    (sum : i+k = 4) (H : Core e a (if i < 4 then 3 else 26) i n s)
    (pr : Progress m a s.mem.read8 n (render a.ip i k)) :
    Play e m a s (groupLog e a i n k) := by
  induction k generalizing i n s with
  | zero =>
    rw [ite_eq_right (by omega)] at H
    exact publishSize he ha H.pc H.line H.used pr (.inl rfl)
  | succ k ih =>
    rw [ite_eq_left (by omega)] at H
    rw [groupLog]
    refine readPart he ha (by omega) H pr _ ?_
    intro s H val packed pr
    refine divideAll ha H _ a.ip[i]!.isLt (sep i) val packed _ ?_
    intro b B packB same
    have good := groupInfo a.ip i
    rw [render] at pr
    refine send he ha (by omega) (part a.ip i) _ B good.2.1 good.2.2
      (fun eq => by have h := good.1;rw [eq] at h;exact Nat.not_lt_zero _ h)
      (bs := render a.ip (i+1) k) (by rw [same];exact pr) packB ?_
    intro t ht done
    exact ih _ _ (by omega) ht done

end Lantern.ARM64.AppLineIp4
