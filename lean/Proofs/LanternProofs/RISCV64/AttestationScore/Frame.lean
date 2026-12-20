import LanternProofs.AttestationScore.Frame
import LanternProofs.RISCV64.AttestationScore.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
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
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.mem = m
  initRows s :=
    Live e m a 20 s.sail s.cpu ∧
    s.cpu.reg 10 = addr (a.store) ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.mem = m
  initSum s :=
    Live e m a 36 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a 0) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed a.validators 0) ∧
    s.cpu.mem = m
  vtest i n w s :=
    Live e m a 60 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed n w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.mem = m
  select i n w s :=
    Live e m a 64 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.mem = m
  latestTest i n w s :=
    Live e m a 76 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.mem = m
  modeTest i n w j s :=
    Live e m a 84 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (j) ∧
    s.cpu.mem = m
  parentTest i n w j s :=
    Live e m a 100 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  parentStatus i n w j y s :=
    Live e m a 108 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.reg 31 = addr (y) ∧
    s.cpu.mem = m
  slotTest i n w j s :=
    Live e m a 124 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  bitTest i n w j s :=
    Live e m a 136 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  fullTest i n w j s :=
    Live e m a 148 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  setFull i n w j s :=
    Live e m a 156 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  setEmpty i n w j s :=
    Live e m a 164 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  setPending i n w j s :=
    Live e m a 172 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  walkTest i n w j p s :=
    Live e m a 176 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.reg 31 = addr (p) ∧
    s.cpu.mem = m
  stepUp i n w j s :=
    Live e m a 184 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.mem = m
  follow i n w j p s :=
    Live e m a 196 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (j) ∧
    s.cpu.reg 31 = addr (p) ∧
    s.cpu.mem = m
  sameRoot i n w j p s :=
    Live e m a 208 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (node a j) ∧
    s.cpu.reg 31 = addr (p) ∧
    s.cpu.mem = m
  pendingTest i n w p s :=
    Live e m a 220 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 31 = addr (p) ∧
    s.cpu.mem = m
  matchStatus i n w p s :=
    Live e m a 228 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.reg 30 = addr (selector m a) ∧
    s.cpu.reg 31 = addr (p) ∧
    s.cpu.mem = m
  addWeight i n w s :=
    Live e m a 232 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.mem = m
  carry i n w s :=
    Live e m a 244 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal (w + balance m a i)) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.mem = m
  nextV i n w s :=
    Live e m a 248 s.sail s.cpu ∧
    s.cpu.reg 11 = addr (a.query) ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 13 = addr (member a i) ∧
    s.cpu.reg 14 = addr (base a) ∧
    s.cpu.reg 15 = addr (targetSlot m a) ∧
    s.cpu.reg 16 = addr (packed (n+1) w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.reg 5 = addr (stride a.preset) ∧
    s.cpu.reg 6 = addr (missing) ∧
    s.cpu.reg 7 = addr (2) ∧
    s.cpu.reg 28 = addr (1) ∧
    s.cpu.reg 29 = addr (3) ∧
    s.cpu.mem = m
  finalTest w s :=
    Live e m a 260 s.sail s.cpu ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 16 = addr (packed 0 w) ∧
    s.cpu.reg 17 = addr (subtotal w) ∧
    s.cpu.mem = m
  publish w s :=
    Live e m a 264 s.sail s.cpu ∧
    s.cpu.reg 12 = addr (a.out) ∧
    s.cpu.reg 17 = addr (w) ∧
    s.cpu.mem = m
  overflow s :=
    Live e m a 276 s.sail s.cpu ∧
    s.cpu.mem = m
  unknown s :=
    Live e m a 284 s.sail s.cpu ∧
    s.cpu.mem = m
  done n s :=
    Live e m a (match n with | .ok _ => 272 | .overflow => 280 | .unknown => 288) s.sail s.cpu ∧
    s.cpu.reg 10 = addr n.status
theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]



end Lantern.Proofs.RISCV64.AttestationScore
