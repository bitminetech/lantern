import LanternProofs.AttestationScore.Frame
import LanternProofs.ARM64.AttestationScore.Facts

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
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
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    s.mem.read8 = m
  initRows s :=
    Ready e m a 5 s ∧
    get s 0 = addr (a.store) ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    s.mem.read8 = m
  initSum s :=
    Ready e m a 9 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a 0) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed a.validators 0) ∧
    s.mem.read8 = m
  vtest i n w s :=
    Ready e m a 12 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed n w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    s.mem.read8 = m
  select i n w s :=
    Ready e m a 14 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    s.mem.read8 = m
  latestTest i n w s :=
    Ready e m a 18 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    s.mem.read8 = m
  modeTest i n w j s :=
    Ready e m a 21 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (j) ∧
    s.mem.read8 = m
  parentTest i n w j s :=
    Ready e m a 26 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  parentStatus i n w j y s :=
    Ready e m a 29 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    get s 5 = addr (y) ∧
    s.mem.read8 = m
  slotTest i n w j s :=
    Ready e m a 34 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  bitTest i n w j s :=
    Ready e m a 38 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  fullTest i n w j s :=
    Ready e m a 41 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  setFull i n w j s :=
    Ready e m a 44 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  setEmpty i n w j s :=
    Ready e m a 46 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  setPending i n w j s :=
    Ready e m a 48 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  walkTest i n w j p s :=
    Ready e m a 49 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    get s 5 = addr (p) ∧
    s.mem.read8 = m
  stepUp i n w j s :=
    Ready e m a 52 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    s.mem.read8 = m
  follow i n w j p s :=
    Ready e m a 56 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (j) ∧
    get s 5 = addr (p) ∧
    s.mem.read8 = m
  sameRoot i n w j p s :=
    Ready e m a 59 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (node a j) ∧
    get s 5 = addr (p) ∧
    s.mem.read8 = m
  pendingTest i n w p s :=
    Ready e m a 63 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 5 = addr (p) ∧
    s.mem.read8 = m
  matchStatus i n w p s :=
    Ready e m a 66 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    get s 4 = addr (selector m a) ∧
    get s 5 = addr (p) ∧
    s.mem.read8 = m
  addWeight i n w s :=
    Ready e m a 68 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    s.mem.read8 = m
  carry i n w s :=
    Ready e m a 71 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal (w + balance m a i)) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    s.mem.read8 = m
  nextV i n w s :=
    Ready e m a 72 s ∧
    get s 1 = addr (a.query) ∧
    get s 2 = addr (a.out) ∧
    get s 3 = addr (member a i) ∧
    get s 8 = addr (base a) ∧
    get s 9 = addr (targetSlot m a) ∧
    get s 10 = addr (packed (n+1) w) ∧
    get s 11 = addr (subtotal w) ∧
    get s 12 = addr (stride a.preset) ∧
    get s 13 = addr (missing) ∧
    s.mem.read8 = m
  finalTest w s :=
    Ready e m a 75 s ∧
    get s 2 = addr (a.out) ∧
    get s 10 = addr (packed 0 w) ∧
    get s 11 = addr (subtotal w) ∧
    s.mem.read8 = m
  publish w s :=
    Ready e m a 76 s ∧
    get s 2 = addr (a.out) ∧
    get s 11 = addr (w) ∧
    s.mem.read8 = m
  overflow s :=
    Ready e m a 79 s ∧
    s.mem.read8 = m
  unknown s :=
    Ready e m a 81 s ∧
    s.mem.read8 = m
  done n s :=
    Ready e m a (match n with | .ok _ => 78 | .overflow => 80 | .unknown => 82) s ∧
    get s 0 = addr n.status

theorem product (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r x) (r y) .xzr) s =
      (put s d (get s x * get s y)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] <;> rfl

end Lantern.ARM64.AttestationScore
