import LanternProofs.BoostApplies.Frame
import LanternProofs.ARM64.BoostApplies.Facts

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend State where
  mem := fun s => s.mem.read8
  segment := Prefix e
  chain := fun x y => x.join y
  start s :=
    Ready e m a 0 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    s.mem.read8 = m
  vtest i n w s :=
    Ready e m a 5 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (w) ∧
    get s 9 = addr (member a i) ∧
    get s 10 = addr (n) ∧
    get s 12 = addr (22) ∧
    s.mem.read8 = m
  select i n w s :=
    Ready e m a 6 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (w) ∧
    get s 9 = addr (member a i) ∧
    get s 10 = addr (n+1) ∧
    get s 12 = addr (22) ∧
    s.mem.read8 = m
  present i n w s :=
    Ready e m a 10 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (w) ∧
    get s 9 = addr (member a i) ∧
    get s 10 = addr (n+1) ∧
    get s 12 = addr (22) ∧
    get s 11 = addr (Lantern.Reference.BoostApplies.flags m a i) ∧
    s.mem.read8 = m
  addWeight i n w s :=
    Ready e m a 12 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (w) ∧
    get s 9 = addr (member a i) ∧
    get s 10 = addr (n+1) ∧
    get s 12 = addr (22) ∧
    s.mem.read8 = m
  nextV i n w s :=
    Ready e m a 15 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (w) ∧
    get s 9 = addr (member a i) ∧
    get s 10 = addr (n+1) ∧
    get s 12 = addr (22) ∧
    s.mem.read8 = m
  thresholdTest w s :=
    Ready e m a 18 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (a.scores) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (w) ∧
    s.mem.read8 = m
  weak s :=
    Ready e m a 21 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.parent) ∧
    get s 3 = addr (a.out) ∧
    s.mem.read8 = m
  btest i n s :=
    Ready e m a 26 s ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (slot m a.parent) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (proposer m a.parent) ∧
    get s 9 = addr (node a i) ∧
    get s 10 = addr (n) ∧
    s.mem.read8 = m
  parentTest i n s :=
    Ready e m a 27 s ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (slot m a.parent) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (proposer m a.parent) ∧
    get s 9 = addr (node a i) ∧
    get s 10 = addr (n+1) ∧
    s.mem.read8 = m
  timeTest i n s :=
    Ready e m a 29 s ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (slot m a.parent) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (proposer m a.parent) ∧
    get s 9 = addr (node a i) ∧
    get s 10 = addr (n+1) ∧
    s.mem.read8 = m
  authorTest i n s :=
    Ready e m a 32 s ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (slot m a.parent) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (proposer m a.parent) ∧
    get s 9 = addr (node a i) ∧
    get s 10 = addr (n+1) ∧
    s.mem.read8 = m
  slotTest i n s :=
    Ready e m a 35 s ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (slot m a.parent) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (proposer m a.parent) ∧
    get s 9 = addr (node a i) ∧
    get s 10 = addr (n+1) ∧
    s.mem.read8 = m
  nextB i n s :=
    Ready e m a 38 s ∧
    get s 1 = addr (a.parent) ∧
    get s 2 = addr (slot m a.parent) ∧
    get s 3 = addr (a.out) ∧
    get s 8 = addr (proposer m a.parent) ∧
    get s 9 = addr (node a i) ∧
    get s 10 = addr (n+1) ∧
    s.mem.read8 = m
  allow s :=
    Ready e m a 41 s ∧
    get s 3 = addr (a.out) ∧
    s.mem.read8 = m
  deny s :=
    Ready e m a 45 s ∧
    get s 3 = addr (a.out) ∧
    s.mem.read8 = m
  overflow s :=
    Ready e m a 48 s ∧
    s.mem.read8 = m
  invalid s :=
    Ready e m a 50 s ∧
    s.mem.read8 = m
  done n s :=
    Ready e m a (match n with | .applyBoost => 44 | .suppress => 47 | .overflow => 49 | .invalidIndex => 51) s ∧
    get s 0 = addr n.status

theorem product (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r x) (r y) .xzr) s =
      (put s d (get s x * get s y)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] <;> rfl

end Lantern.ARM64.BoostApplies
