import LanternProofs.BlockRoom.Frame
import LanternProofs.RISCV64.BlockRoom.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Final where
  mem := fun s => s.cpu.mem
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Live e m a 0 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.mem = m
  vote s :=
    Live e m a 8 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  legacy s :=
    Live e m a 64 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  registry s :=
    Live e m a 76 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  balances s :=
    Live e m a 128 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.mem = m
  phase s :=
    Live e m a 176 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.mem = m
  previousFlags s :=
    Live e m a 184 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.mem = m
  currentFlags s :=
    Live e m a 224 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.mem = m
  inactivity s :=
    Live e m a 264 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.mem = m
  execution s :=
    Live e m a 312 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.mem = m
  deposits s :=
    Live e m a 320 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.extra) ∧
    s.cpu.reg 12 = addr (a.field 56) ∧
    s.cpu.mem = m
  withdrawals s :=
    Live e m a 400 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 12 = addr (a.query) ∧
    s.cpu.mem = m
  consolidations s :=
    Live e m a 456 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 12 = addr (a.query) ∧
    s.cpu.mem = m
  builders s :=
    Live e m a 512 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 12 = addr (a.query) ∧
    s.cpu.mem = m
  builderRows s :=
    Live e m a 520 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 12 = addr (a.query) ∧
    s.cpu.mem = m
  payments s :=
    Live e m a 576 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  bid s :=
    Live e m a 632 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  attStart s :=
    Live e m a 724 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 11 = addr (a.body) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  payload s :=
    Live e m a 692 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.mem = m
  finish s :=
    Live e m a 720 s.sail s.cpu ∧
    s.cpu.mem = m
  succeed s :=
    Live e m a 856 s.sail s.cpu ∧
    s.cpu.mem = m
  failed s :=
    Live e m a 864 s.sail s.cpu ∧
    s.cpu.mem = m
  oldTest p n left s :=
    Live e m a 772 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.reg 28 = addr (p) ∧
    s.cpu.reg 29 = addr (n) ∧
    s.cpu.reg 7 = addr (left) ∧
    s.cpu.mem = m
  oldItem p n left s :=
    Live e m a 776 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.reg 28 = addr (p) ∧
    s.cpu.reg 29 = addr (n+1) ∧
    s.cpu.reg 7 = addr (left) ∧
    s.cpu.mem = m
  oldEnough left s :=
    Live e m a 796 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.reg 7 = addr (left) ∧
    s.cpu.mem = m
  newTest p n left s :=
    Live e m a 828 s.sail s.cpu ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.reg 28 = addr (p) ∧
    s.cpu.reg 29 = addr (n) ∧
    s.cpu.reg 7 = addr (left) ∧
    s.cpu.mem = m
  newItem p n left s :=
    Live e m a 832 s.sail s.cpu ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.reg 28 = addr (p) ∧
    s.cpu.reg 29 = addr (n+1) ∧
    s.cpu.reg 7 = addr (left) ∧
    s.cpu.mem = m
  newEnough left s :=
    Live e m a 852 s.sail s.cpu ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.reg 7 = addr (left) ∧
    s.cpu.mem = m
  curStart s :=
    Live e m a 800 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 5 = addr (a.attBytes) ∧
    s.cpu.mem = m
  done n s :=
    Live e m a (if n = 0 then 860 else 868) s.sail s.cpu ∧
    s.cpu.reg 10 = addr n
theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



end Lantern.Proofs.RISCV64.BlockRoom
