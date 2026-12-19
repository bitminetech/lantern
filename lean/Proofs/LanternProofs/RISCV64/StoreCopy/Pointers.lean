import LanternProofs.StoreResizeSchedule
import LanternProofs.RISCV64.StoreCopy.Logs

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.StoreCopy

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

def endOf : Site → Nat
  | .fixed => 172
  | .nodes => 288
  | .votes => 364

structure Pointers (s : CPU) (q : Lantern.Proofs.StoreCopy.Region) (n : Nat) : Prop where
  src : s.reg 11 = addr (q.src+n)
  dst : s.reg 17 = addr (q.dst+n)
  len : s.reg 13 = addr (q.len-n)
  width : s.reg 30 = addr 32

structure Keeps (s t : CPU) : Prop where
  z10 : t.reg 10 = s.reg 10
  z12 : t.reg 12 = s.reg 12
  z15 : t.reg 15 = s.reg 15
  z16 : t.reg 16 = s.reg 16
  z5 : t.reg 5 = s.reg 5
  z30 : t.reg 30 = s.reg 30

theorem Keeps.refl : Keeps s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Keeps.trans (x : Keeps s t) {f : CPU} (y : Keeps t f) : Keeps s f :=
  ⟨y.z10.trans x.z10,
   y.z12.trans x.z12,
   y.z15.trans x.z15,
   y.z16.trans x.z16,
   y.z5.trans x.z5,
   y.z30.trans x.z30⟩

end Lantern.Proofs.RISCV64.StoreCopy
