import LanternProofs.RISCV64.DbDiffer.Round

noncomputable section
namespace Lantern.Proofs.RISCV64.DbDiffer

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU}

def scan (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => resultLog e a
  | i,n+1 => roundLog e a i (scan e a (i+1) n)

theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat) (rem : i+n = a.stop)
    (v : BitVec 64) (good : Good m a i v)
    (h : Ready e (if i < a.stop then 52 else 92) u s)
    (state : s.reg 11 = addr a.state)
    (base : s.reg 10 = addr a.base)
    (common : s.reg 5 = addr a.common)
    (size : s.reg 6 = addr a.size)
    (ix : s.reg 7 = addr (i))
    (lim : s.reg 28 = addr (a.start+8))
    (acc : s.reg 29 = v) :
    Runs e m a u s (ref m a) (scan e a i n) := by
  induction n generalizing u s i v with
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
    intro w t ht st b cm sz index tail value
    exact ih (i+1) (by omega) _ (good.step hi) ht st b cm sz index tail value

end Lantern.Proofs.RISCV64.DbDiffer
