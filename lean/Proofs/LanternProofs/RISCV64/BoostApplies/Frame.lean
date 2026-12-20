import LanternProofs.BoostApplies.Frame
import LanternProofs.RISCV64.BoostApplies.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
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
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.mem = m
  vtest i n w s :=
    Live e m a 24 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (w) ∧
    s.cpu.reg 15 = addr (member a i) ∧
    s.cpu.reg 16 = addr (n) ∧
    s.cpu.reg 5 = addr (18) ∧
    s.cpu.reg 6 = addr (22) ∧
    s.cpu.mem = m
  select i n w s :=
    Live e m a 28 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (w) ∧
    s.cpu.reg 15 = addr (member a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.reg 5 = addr (18) ∧
    s.cpu.reg 6 = addr (22) ∧
    s.cpu.mem = m
  present i n w s :=
    Live e m a 40 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (w) ∧
    s.cpu.reg 15 = addr (member a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.reg 5 = addr (18) ∧
    s.cpu.reg 6 = addr (22) ∧
    s.cpu.reg 17 = addr (Lantern.Reference.BoostApplies.flags m a i) ∧
    s.cpu.mem = m
  addWeight i n w s :=
    Live e m a 44 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (w) ∧
    s.cpu.reg 15 = addr (member a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.reg 5 = addr (18) ∧
    s.cpu.reg 6 = addr (22) ∧
    s.cpu.mem = m
  nextV i n w s :=
    Live e m a 56 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (w) ∧
    s.cpu.reg 15 = addr (member a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.reg 5 = addr (18) ∧
    s.cpu.reg 6 = addr (22) ∧
    s.cpu.mem = m
  thresholdTest w s :=
    Live e m a 68 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (a.scores) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (w) ∧
    s.cpu.mem = m
  weak s :=
    Live e m a 76 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.mem = m
  btest i n s :=
    Live e m a 96 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (slot m a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (proposer m a.parent) ∧
    s.cpu.reg 15 = addr (node a i) ∧
    s.cpu.reg 16 = addr (n) ∧
    s.cpu.mem = m
  parentTest i n s :=
    Live e m a 100 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (slot m a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (proposer m a.parent) ∧
    s.cpu.reg 15 = addr (node a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.mem = m
  timeTest i n s :=
    Live e m a 104 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (slot m a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (proposer m a.parent) ∧
    s.cpu.reg 15 = addr (node a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.mem = m
  authorTest i n s :=
    Live e m a 116 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (slot m a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (proposer m a.parent) ∧
    s.cpu.reg 15 = addr (node a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.mem = m
  slotTest i n s :=
    Live e m a 124 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (slot m a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (proposer m a.parent) ∧
    s.cpu.reg 15 = addr (node a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.mem = m
  nextB i n s :=
    Live e m a 132 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.parent) ∧
    s.cpu.reg 12 = addr (slot m a.parent) ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.reg 14 = addr (proposer m a.parent) ∧
    s.cpu.reg 15 = addr (node a i) ∧
    s.cpu.reg 16 = addr (n+1) ∧
    s.cpu.mem = m
  allow s :=
    Live e m a 144 s.sail s.cpu ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.mem = m
  deny s :=
    Live e m a 160 s.sail s.cpu ∧
    s.cpu.reg 13 = addr (a.out) ∧
    s.cpu.mem = m
  overflow s :=
    Live e m a 172 s.sail s.cpu ∧
    s.cpu.mem = m
  invalid s :=
    Live e m a 180 s.sail s.cpu ∧
    s.cpu.mem = m
  done n s :=
    Live e m a (match n with | .applyBoost => 156 | .suppress => 168 | .overflow => 176 | .invalidIndex => 184) s.sail s.cpu ∧
    s.cpu.reg 10 = addr n.status
theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



end Lantern.Proofs.RISCV64.BoostApplies
