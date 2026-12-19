import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Facts

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend State where
  mem := fun s => s.mem.read8
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Ready e m a 0 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.slot) ∧
    get s 2 = addr (a.scratch) ∧
    get s 3 = addr (a.extra) ∧
    get s 4 = addr (a.out) ∧
    s.mem.read8 = m
  floorOk s :=
    Ready e m a 6 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table) ∧
    get s 9 = addr (a.available) ∧
    get s 1 = addr (a.slot) ∧
    s.mem.read8 = m
  crossed s :=
    Ready e m a 13 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (a.target) ∧
    get s 2 = addr (a.now) ∧
    s.mem.read8 = m
  row h steps s :=
    Ready e m a 19 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (steps) ∧
    s.mem.read8 = m
  atLimit h steps z s :=
    Ready e m a 21 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (steps) ∧
    get s 7 = addr (z.row.field) ∧
    s.mem.read8 = m
  atEnd h steps z s :=
    Ready e m a 24 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (steps) ∧
    get s 7 = addr (z.row.field) ∧
    s.mem.read8 = m
  atUsed h steps z s :=
    Ready e m a 27 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (steps) ∧
    get s 7 = addr (z.row.field) ∧
    get s 8 = addr (z.last) ∧
    s.mem.read8 = m
  atNeed h steps z s :=
    Ready e m a 34 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (steps) ∧
    get s 8 = addr (z.free) ∧
    s.mem.read8 = m
  onward h s :=
    Ready e m a 38 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    s.mem.read8 = m
  atTrailer h s :=
    Ready e m a 41 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    s.mem.read8 = m
  scratchAt h s :=
    Ready e m a 47 s ∧
    get s 0 = addr (a.state) ∧
    get s 4 = addr (a.out) ∧
    get s 5 = addr (a.table+h) ∧
    get s 9 = addr (a.available) ∧
    get s 6 = addr (a.epochs) ∧
    get s 8 = addr (a.projected) ∧
    s.mem.read8 = m
  epochAt h s :=
    Ready e m a 53 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table+h) ∧
    get s 6 = addr (a.epochs) ∧
    get s 4 = addr (a.out) ∧
    s.mem.read8 = m
  pendingAt h s :=
    Ready e m a 54 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table+h) ∧
    get s 6 = addr (a.epochs) ∧
    get s 4 = addr (a.out) ∧
    s.mem.read8 = m
  pending s :=
    Ready e m a 56 s ∧
    get s 0 = addr (a.state) ∧
    get s 7 = addr (a.prev) ∧
    get s 6 = addr (a.epochs) ∧
    get s 4 = addr (a.out) ∧
    s.mem.read8 = m
  scanning p n left s :=
    Ready e m a 62 s ∧
    get s 4 = addr (a.out) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (p) ∧
    get s 2 = addr (n) ∧
    get s 9 = addr (left) ∧
    s.mem.read8 = m
  probe p n left s :=
    Ready e m a 63 s ∧
    get s 4 = addr (a.out) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (p) ∧
    get s 2 = addr (n) ∧
    get s 9 = addr (left) ∧
    s.mem.read8 = m
  advance p n left amount s :=
    Ready e m a 66 s ∧
    get s 4 = addr (a.out) ∧
    get s 6 = addr (a.epochs) ∧
    get s 1 = addr (p) ∧
    get s 2 = addr (n+1) ∧
    get s 9 = addr (left) ∧
    get s 7 = addr (amount) ∧
    s.mem.read8 = m
  publishAt s :=
    Ready e m a 70 s ∧
    get s 4 = addr (a.out) ∧
    get s 6 = addr (a.epochs) ∧
    s.mem.read8 = m
  failed s :=
    Ready e m a 73 s ∧
    s.mem.read8 = m
  done n s :=
    Ready e m a (if n = 0 then 72 else 74) s ∧
    get s 0 = addr n

theorem product (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r x) (r y) .xzr) s =
      (put s d (get s x * get s y)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] <;> rfl

end Lantern.ARM64.SlotsRoom
