import LanternProofs.RISCV64.ShuffledIndex.Seed

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


def back (n : Nat) := if n = 33 then 156 else 232
def linkEvent (e : Env) (i : Nat) : Event := ⟨start e + addr i,addr (low e),[],some e.base⟩
def setupEvents (e : Env) (i : Nat) :=
  [quiet e i,quiet e (i+4),quiet e (i+8),linkEvent e (i+12)]

structure Call (e : Env) (a : Args) (n : Nat) (v : SailMachine) (s : CPU) : Prop where
  pc : s.pc = e.base
  sp : s.reg 2 = addr (low e)
  live : Live e a.preset v s
  first : s.reg 10 = addr (low e)
  count : s.reg 11 = addr (low e+72)
  out : s.reg 12 = addr (low e+40)
  ra : s.reg 1 = start e + addr (back n)

end Lantern.Proofs.RISCV64.ShuffledIndex
