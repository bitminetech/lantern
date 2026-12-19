import LanternProofs.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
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
    s.cpu.reg 11 = addr (a.slot) ∧
    s.cpu.reg 12 = addr (a.scratch) ∧
    s.cpu.reg 13 = addr (a.extra) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.mem = m
  floorOk s :=
    Live e m a 20 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 11 = addr (a.slot) ∧
    s.cpu.mem = m
  crossed s :=
    Live e m a 52 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (a.target) ∧
    s.cpu.reg 12 = addr (a.now) ∧
    s.cpu.mem = m
  row h steps s :=
    Live e m a 80 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (steps) ∧
    s.cpu.mem = m
  atLimit h steps z s :=
    Live e m a 88 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (steps) ∧
    s.cpu.reg 7 = addr (z.row.field) ∧
    s.cpu.mem = m
  atEnd h steps z s :=
    Live e m a 96 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (steps) ∧
    s.cpu.reg 7 = addr (z.row.field) ∧
    s.cpu.mem = m
  atUsed h steps z s :=
    Live e m a 108 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (steps) ∧
    s.cpu.reg 7 = addr (z.row.field) ∧
    s.cpu.reg 28 = addr (z.last) ∧
    s.cpu.mem = m
  atNeed h steps z s :=
    Live e m a 136 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (steps) ∧
    s.cpu.reg 28 = addr (z.free) ∧
    s.cpu.mem = m
  onward h s :=
    Live e m a 148 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.mem = m
  atTrailer h s :=
    Live e m a 160 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.mem = m
  scratchAt h s :=
    Live e m a 184 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 29 = addr (a.available) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 28 = addr (a.projected) ∧
    s.cpu.mem = m
  epochAt h s :=
    Live e m a 204 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.mem = m
  pendingAt h s :=
    Live e m a 208 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 15 = addr (a.table+h) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.mem = m
  pending s :=
    Live e m a 216 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.state) ∧
    s.cpu.reg 7 = addr (a.prev) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.mem = m
  scanning p n left s :=
    Live e m a 240 s.sail s.cpu ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (p) ∧
    s.cpu.reg 12 = addr (n) ∧
    s.cpu.reg 29 = addr (left) ∧
    s.cpu.mem = m
  probe p n left s :=
    Live e m a 244 s.sail s.cpu ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (p) ∧
    s.cpu.reg 12 = addr (n) ∧
    s.cpu.reg 29 = addr (left) ∧
    s.cpu.mem = m
  advance p n left amount s :=
    Live e m a 252 s.sail s.cpu ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.reg 11 = addr (p) ∧
    s.cpu.reg 12 = addr (n+1) ∧
    s.cpu.reg 29 = addr (left) ∧
    s.cpu.reg 7 = addr (amount) ∧
    s.cpu.mem = m
  publishAt s :=
    Live e m a 268 s.sail s.cpu ∧
    s.cpu.reg 14 = addr (a.out) ∧
    s.cpu.reg 5 = addr (a.epochs) ∧
    s.cpu.mem = m
  failed s :=
    Live e m a 280 s.sail s.cpu ∧
    s.cpu.mem = m
  done n s :=
    Live e m a (if n = 0 then 276 else 284) s.sail s.cpu ∧
    s.cpu.reg 10 = addr n
theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



end Lantern.Proofs.RISCV64.SlotsRoom
