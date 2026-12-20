import LanternProofs.BlockRoom.Frame
import LanternProofs.ARM64.BlockRoom.Facts

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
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
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    s.mem.read8 = m
  vote s :=
    Ready e m a 2 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  legacy s :=
    Ready e m a 17 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  registry s :=
    Ready e m a 20 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  balances s :=
    Ready e m a 34 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    s.mem.read8 = m
  phase s :=
    Ready e m a 47 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    s.mem.read8 = m
  previousFlags s :=
    Ready e m a 49 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    s.mem.read8 = m
  currentFlags s :=
    Ready e m a 60 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    s.mem.read8 = m
  inactivity s :=
    Ready e m a 71 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    s.mem.read8 = m
  execution s :=
    Ready e m a 84 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    s.mem.read8 = m
  deposits s :=
    Ready e m a 86 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.extra) ∧
    get s 2 = addr (a.field 56) ∧
    s.mem.read8 = m
  withdrawals s :=
    Ready e m a 107 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 2 = addr (a.query) ∧
    s.mem.read8 = m
  consolidations s :=
    Ready e m a 122 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 2 = addr (a.query) ∧
    s.mem.read8 = m
  builders s :=
    Ready e m a 137 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 2 = addr (a.query) ∧
    s.mem.read8 = m
  builderRows s :=
    Ready e m a 139 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    get s 2 = addr (a.query) ∧
    s.mem.read8 = m
  payments s :=
    Ready e m a 154 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  bid s :=
    Ready e m a 169 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  attStart s :=
    Ready e m a 194 s ∧
    get s 0 = addr (a.state) ∧
    get s 1 = addr (a.body) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  payload s :=
    Ready e m a 185 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table) ∧
    s.mem.read8 = m
  finish s :=
    Ready e m a 193 s ∧
    s.mem.read8 = m
  succeed s :=
    Ready e m a 229 s ∧
    s.mem.read8 = m
  failed s :=
    Ready e m a 231 s ∧
    s.mem.read8 = m
  oldTest p n left s :=
    Ready e m a 206 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.attBytes) ∧
    get s 7 = addr (p) ∧
    get s 8 = addr (n) ∧
    get s 6 = addr (left) ∧
    s.mem.read8 = m
  oldItem p n left s :=
    Ready e m a 207 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.attBytes) ∧
    get s 7 = addr (p) ∧
    get s 8 = addr (n+1) ∧
    get s 6 = addr (left) ∧
    s.mem.read8 = m
  oldEnough left s :=
    Ready e m a 212 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.attBytes) ∧
    get s 6 = addr (left) ∧
    s.mem.read8 = m
  newTest p n left s :=
    Ready e m a 221 s ∧
    get s 3 = addr (a.attBytes) ∧
    get s 7 = addr (p) ∧
    get s 8 = addr (n) ∧
    get s 6 = addr (left) ∧
    s.mem.read8 = m
  newItem p n left s :=
    Ready e m a 222 s ∧
    get s 3 = addr (a.attBytes) ∧
    get s 7 = addr (p) ∧
    get s 8 = addr (n+1) ∧
    get s 6 = addr (left) ∧
    s.mem.read8 = m
  newEnough left s :=
    Ready e m a 227 s ∧
    get s 3 = addr (a.attBytes) ∧
    get s 6 = addr (left) ∧
    s.mem.read8 = m
  curStart s :=
    Ready e m a 214 s ∧
    get s 0 = addr (a.state) ∧
    get s 5 = addr (a.table) ∧
    get s 3 = addr (a.attBytes) ∧
    s.mem.read8 = m
  done n s :=
    Ready e m a (if n = 0 then 230 else 232) s ∧
    get s 0 = addr n

theorem product (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r x) (r y) .xzr) s =
      (put s d (get s x * get s y)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl,BitVec.zero_add] <;> rfl

end Lantern.ARM64.BlockRoom
