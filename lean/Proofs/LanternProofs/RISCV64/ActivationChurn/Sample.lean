import LanternProofs.RISCV64.BalanceChurn.Memory
import LanternProofs.RISCV64.ActivationChurn.Control

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


abbrev sample := Lantern.Proofs.RISCV64.BalanceChurn.sample
def site (k : Kind) : Site :=
  ⟨0x800bfa00,0#20,(if k = .balance then 0xbf4#12 else 0xbf6#12),Lantern.Proofs.RISCV64.BalanceChurn.site⟩

def cells (k : Kind) : Lantern.Proofs.RISCV64.BalanceChurn.Image :=
  (Lantern.Proofs.RISCV64.BalanceChurn.cells k).place 0x800bfe00 (length k) (linkedByte k (site k).hi (site k).lo)

def cpu (k : Kind) : CPU :=
  { pc := 0x800bfe00
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.state
      else if r = 11#5 then addr sample.config
      else if r = 12#5 then addr sample.scratch
      else if r = 13#5 then addr sample.out
      else 0#64
    mem := (cells k).data }

def sail (k : Kind) : SailMachine :=
  scalarStateInit (cpu k).pc (cpu k).reg (cells k).ram

def cr (p : Addr) (n : Nat) := decide (RAMWindow p n)
def cw (p : Addr) (n : Nat) := decide (RAMWindow p n ∧ 0x81000000 ≤ p.toNat)

theorem view (k : Kind) : StateAgrees cr (sail k) (cpu k) :=
  ⟨scalarStateInit_regsAgree (cpu k) (cells k).ram,
   fun p hp => (cells k).agrees p (of_decide_eq_true hp)⟩

end Lantern.Proofs.RISCV64.ActivationChurn
