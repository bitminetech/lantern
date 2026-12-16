import LanternProofs.ARM64.DbDiffer.Round

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def scan (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => resultLog e a
  | i,n+1 => roundLog e a i (scan e a (i+1) n)

theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat) (rem : i+n = a.stop)
    (v : BitVec 64) (good : Good m a i v)
    (h : Ready e a (if i < a.stop then 14 else 27) s)
    (state : get s 1 = addr a.state)
    (base : get s 0 = addr a.base)
    (common : get s 9 = addr a.common)
    (size : get s 10 = addr a.size)
    (ix : get s 11 = addr (i))
    (lim : get s 12 = addr (a.start+8))
    (acc : get s 13 = v) :
    Runs e m a s (ref m a) (scan e a i n) := by
  induction n generalizing s i v with
  | zero =>
    have eq : i = a.stop := by omega
    subst i
    rw [ite_eq_right (Nat.lt_irrefl _)] at h
    exact publishFlag he ha h v acc good.finish
  | succ n ih =>
    have hi : i < a.stop := by omega
    rw [ite_eq_left hi] at h
    rw [scan]
    refine round he ha i hi v h state base common size ix lim acc _ ?_
    intro t ht st b cm sz index tail value
    exact ih (i+1) (by omega) _ (good.step hi) ht st b cm sz index tail value

end Lantern.ARM64.DbDiffer
