import LanternProofs.AttestationScore.Frame

namespace Lantern.Reference.AttestationScore
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def ticksStart (a : Args) : Isa → List Tick
  | .arm64 => [(0,(.read (a.store+264))),(4,.none),(8,(.read (a.query))),(12,.none),(16,(.read (node a a.target+64)))]
  | .riscv64 => [(0,(.read (a.store+264))),(4,.none),(8,(.read (a.query))),(12,.none),(16,(.read (node a a.target+64)))]
  | .x86_64 => [(0,(.read (a.store+264))),(7,.none),(10,(.read (a.query))),(13,.none),(16,(.read (node a a.target+64)))]

def ticksInitRows (a : Args) : Isa → List Tick
  | .arm64 => [(20,(.read (a.store+280))),(24,.none),(28,(.read (a.store+288))),(32,.none)]
  | .riscv64 => [(20,(.read (a.store+280))),(24,.none),(28,(.read (a.store+288))),(32,.none)]
  | .x86_64 => [(20,(.read (a.store+280))),(27,.none),(30,(.read (a.store+288))),(37,.none)]

def ticksInitSum : Isa → List Tick
  | .arm64 => [(36,.none),(40,.none),(44,.none)]
  | .riscv64 => [(36,.none),(40,.none),(44,.none),(48,.none),(52,.none),(56,.none)]
  | .x86_64 => [(40,.none)]

def ticksVtest : Isa → List Tick
  | .arm64 => [(48,.none),(52,.none)]
  | .riscv64 => [(60,.none)]
  | .x86_64 => [(46,.none),(50,.none)]

def ticksSelect (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(56,(.read (member a i+24))),(60,.none),(64,.none),(68,.none)]
  | .riscv64 => [(64,(.read (member a i+24))),(68,.none),(72,.none)]
  | .x86_64 => [(56,(.read (member a i+24))),(60,.none),(64,.none),(68,.none)]

def ticksLatestTest (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(72,(.read (member a i+8))),(76,.none),(80,.none)]
  | .riscv64 => [(76,(.read (member a i+8))),(80,.none)]
  | .x86_64 => [(74,(.read (member a i+8))),(78,.none),(82,.none)]

def ticksModeTest (a : Args) : Isa → List Tick
  | .arm64 => [(84,.none),(88,.none),(92,(.read (a.query+8))),(96,.none),(100,.none)]
  | .riscv64 => [(84,.none),(88,.none),(92,(.read (a.query+8))),(96,.none)]
  | .x86_64 => [(88,.none),(95,.none),(98,(.read (a.query+8))),(102,.none),(106,.none)]

def ticksParentTest (a : Args) (j : Nat) : Isa → List Tick
  | .arm64 => [(104,(.read (node a j+264))),(108,.none),(112,.none)]
  | .riscv64 => [(100,(.read (node a j+264))),(104,.none)]
  | .x86_64 => [(108,(.read (node a j+264))),(115,.none),(119,.none)]

def ticksParentStatus (a : Args) (y : Nat) : Isa → List Tick
  | .arm64 => [(116,.none),(120,.none),(124,(.read (node a y+208))),(128,.none),(132,.none)]
  | .riscv64 => [(108,.none),(112,.none),(116,(.read (node a y+208))),(120,.none)]
  | .x86_64 => [(121,.none),(128,.none),(131,(.read (node a y+208))),(138,.none),(142,.none)]

def ticksSlotTest (a : Args) (i j : Nat) : Isa → List Tick
  | .arm64 => [(136,(.read (node a j+64))),(140,(.read (member a i))),(144,.none),(148,.none)]
  | .riscv64 => [(124,(.read (node a j+64))),(128,(.read (member a i))),(132,.none)]
  | .x86_64 => [(144,(.read (node a j+64))),(148,(.read (member a i))),(151,.none)]

def ticksBitTest (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(152,(.read (member a i+24))),(156,.none),(160,.none)]
  | .riscv64 => [(136,(.read (member a i+24))),(140,.none),(144,.none)]
  | .x86_64 => [(153,(.read (member a i+24))),(157,.none),(161,.none),(165,.none)]

def ticksFullTest (a : Args) (j : Nat) : Isa → List Tick
  | .arm64 => [(164,(.read (node a j+208))),(168,.none),(172,.none)]
  | .riscv64 => [(148,(.read (node a j+208))),(152,.none)]
  | .x86_64 => [(167,(.read (node a j+208))),(174,.none),(178,.none)]

def ticksSetFull : Isa → List Tick
  | .arm64 => [(176,.none),(180,.none)]
  | .riscv64 => [(156,.none),(160,.none)]
  | .x86_64 => [(180,.none),(185,.none)]

def ticksSetEmpty : Isa → List Tick
  | .arm64 => [(184,.none),(188,.none)]
  | .riscv64 => [(164,.none),(168,.none)]
  | .x86_64 => [(187,.none),(192,.none)]

def ticksSetPending : Isa → List Tick
  | .arm64 => [(192,.none)]
  | .riscv64 => [(172,.none)]
  | .x86_64 => [(194,.none)]

def ticksWalkTest (a : Args) (j : Nat) : Isa → List Tick
  | .arm64 => [(196,(.read (node a j+64))),(200,.none),(204,.none)]
  | .riscv64 => [(176,(.read (node a j+64))),(180,.none)]
  | .x86_64 => [(199,(.read (node a j+64))),(203,.none)]

def ticksStepUp (a : Args) (j : Nat) : Isa → List Tick
  | .arm64 => [(208,(.read (node a j+256))),(212,(.read (node a j+80))),(216,.none),(220,.none)]
  | .riscv64 => [(184,(.read (node a j+256))),(188,(.read (node a j+80))),(192,.none)]
  | .x86_64 => [(205,(.read (node a j+256))),(212,(.read (node a j+80))),(216,.none),(220,.none)]

def ticksFollow : Isa → List Tick
  | .arm64 => [(224,.none),(228,.none),(232,.none)]
  | .riscv64 => [(196,.none),(200,.none),(204,.none)]
  | .x86_64 => [(222,.none),(229,.none),(232,.none)]

def ticksSameRoot (a : Args) : Isa → List Tick
  | .arm64 => [(236,.none),(240,(.read (a.query))),(244,.none),(248,.none)]
  | .riscv64 => [(208,.none),(212,(.read (a.query))),(216,.none)]
  | .x86_64 => [(234,.none),(237,(.read (a.query))),(240,.none)]

def ticksPendingTest (a : Args) : Isa → List Tick
  | .arm64 => [(252,(.read (a.query+8))),(256,.none),(260,.none)]
  | .riscv64 => [(220,(.read (a.query+8))),(224,.none)]
  | .x86_64 => [(242,(.read (a.query+8))),(246,.none),(250,.none)]

def ticksMatchStatus : Isa → List Tick
  | .arm64 => [(264,.none),(268,.none)]
  | .riscv64 => [(228,.none)]
  | .x86_64 => [(252,.none),(255,.none)]

def ticksAddWeight (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(272,(.read (member a i+16))),(276,.none),(280,.none)]
  | .riscv64 => [(232,(.read (member a i+16))),(236,.none),(240,.none)]
  | .x86_64 => [(257,(.read (member a i+16))),(261,.none),(264,.none)]

def ticksCarry : Isa → List Tick
  | .arm64 => [(284,.none)]
  | .riscv64 => [(244,.none)]
  | .x86_64 => [(266,.none)]

def ticksNextV : Isa → List Tick
  | .arm64 => [(288,.none),(292,.none),(296,.none)]
  | .riscv64 => [(248,.none),(252,.none),(256,.none)]
  | .x86_64 => [(270,.none),(274,.none),(278,.none)]

def ticksFinalTest : Isa → List Tick
  | .arm64 => [(300,.none)]
  | .riscv64 => [(260,.none)]
  | .x86_64 => [(283,.none),(286,.none)]

def ticksPublish (a : Args) : Isa → List Tick
  | .arm64 => [(304,(.write a.out)),(308,.none)]
  | .riscv64 => [(264,(.write a.out)),(268,.none)]
  | .x86_64 => [(288,(.write a.out)),(291,.none)]

def ticksOverflow : Isa → List Tick
  | .arm64 => [(316,.none)]
  | .riscv64 => [(276,.none)]
  | .x86_64 => [(294,.none)]

def ticksUnknown : Isa → List Tick
  | .arm64 => [(324,.none)]
  | .riscv64 => [(284,.none)]
  | .x86_64 => [(300,.none)]

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  start : ∀ {s}, B.start s →
    ∃ t, B.initRows t ∧ B.segment s t (ticksStart a isa)
  initRows : ∀ {s}, B.initRows s →
    ∃ t, B.initSum t ∧ B.segment s t (ticksInitRows a isa)
  initSum : ∀ {s}, B.initSum s →
    ∃ t, B.vtest 0 a.validators 0 t ∧ B.segment s t (ticksInitSum isa)
  vtest : ∀ {s i n w}, i+n = a.validators → B.vtest i n w s →
    ∃ t, (if n = 0 then B.finalTest w t else B.select i (n-1) w t) ∧ B.segment s t (ticksVtest isa)
  select : ∀ {s i n w}, i+n+1 = a.validators → B.select i n w s →
    ∃ t, (if active m a i = 1 then B.latestTest i n w t else B.nextV i n w t) ∧ B.segment s t (ticksSelect a i isa)
  latestTest : ∀ {s i n w}, i+n+1 = a.validators → B.latestTest i n w s →
    ∃ t, (if latest m a i = missing then B.nextV i n w t else B.modeTest i n w (latest m a i) t) ∧ B.segment s t (ticksLatestTest a i isa)
  modeTest : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.modeTest i n w j s →
    ∃ t, (if selector m a = 3 then B.fullTest i n w j t else B.parentTest i n w j t) ∧ B.segment s t (ticksModeTest a isa)
  parentTest : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.parentTest i n w j s →
    ∃ t, (if payloadParent m a j = missing then B.slotTest i n w j t else B.parentStatus i n w j (payloadParent m a j) t) ∧ B.segment s t (ticksParentTest a j isa)
  parentStatus : ∀ {s i n w j y}, i+n+1 = a.validators → j < a.nodes → y < a.nodes → B.parentStatus i n w j y s →
    ∃ t, (if invalid m a y = 1 then B.nextV i n w t else B.slotTest i n w j t) ∧ B.segment s t (ticksParentStatus a y isa)
  slotTest : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.slotTest i n w j s →
    ∃ t, (if messageSlot m a i ≤ height m a j then B.setPending i n w j t else B.bitTest i n w j t) ∧ B.segment s t (ticksSlotTest a i j isa)
  bitTest : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.bitTest i n w j s →
    ∃ t, (if present m a i = 0 then B.setEmpty i n w j t else B.fullTest i n w j t) ∧ B.segment s t (ticksBitTest a i isa)
  fullTest : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.fullTest i n w j s →
    ∃ t, (if invalid m a j = 1 then B.nextV i n w t else B.setFull i n w j t) ∧ B.segment s t (ticksFullTest a j isa)
  setFull : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.setFull i n w j s →
    ∃ t, B.walkTest i n w j 1 t ∧ B.segment s t (ticksSetFull isa)
  setEmpty : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.setEmpty i n w j s →
    ∃ t, B.walkTest i n w j 0 t ∧ B.segment s t (ticksSetEmpty isa)
  setPending : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.setPending i n w j s →
    ∃ t, B.walkTest i n w j 2 t ∧ B.segment s t (ticksSetPending isa)
  walkTest : ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → B.walkTest i n w j p s →
    ∃ t, (if height m a j ≤ targetSlot m a then B.sameRoot i n w j p t else B.stepUp i n w j t) ∧ B.segment s t (ticksWalkTest a j isa)
  stepUp : ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → B.stepUp i n w j s →
    ∃ t, (if parent m a j = missing then B.unknown t else B.follow i n w (parent m a j) (inherited m a j) t) ∧ B.segment s t (ticksStepUp a j isa)
  follow : ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → B.follow i n w j p s →
    ∃ t, B.walkTest i n w j p t ∧ B.segment s t (ticksFollow isa)
  sameRoot : ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → B.sameRoot i n w j p s →
    ∃ t, (if j = a.target then B.pendingTest i n w p t else B.nextV i n w t) ∧ B.segment s t (ticksSameRoot a isa)
  pendingTest : ∀ {s i n w p}, i+n+1 = a.validators → p < cap → B.pendingTest i n w p s →
    ∃ t, (if 2 ≤ selector m a then B.addWeight i n w t else B.matchStatus i n w p t) ∧ B.segment s t (ticksPendingTest a isa)
  matchStatus : ∀ {s i n w p}, i+n+1 = a.validators → p < cap → B.matchStatus i n w p s →
    ∃ t, (if selector m a = p then B.addWeight i n w t else B.nextV i n w t) ∧ B.segment s t (ticksMatchStatus isa)
  addWeight : ∀ {s i n w}, i+n+1 = a.validators → B.addWeight i n w s →
    ∃ t, (if subtotal w + balance m a i < cap then B.nextV i n (w+balance m a i) t else B.carry i n w t) ∧ B.segment s t (ticksAddWeight a i isa)
  carry : ∀ {s i n w}, i+n+1 = a.validators → ¬ subtotal w + balance m a i < cap → B.carry i n w s →
    ∃ t, B.nextV i n (w+balance m a i) t ∧ B.segment s t (ticksCarry isa)
  nextV : ∀ {s i n w}, i+n+1 = a.validators → B.nextV i n w s →
    ∃ t, B.vtest (i+1) n w t ∧ B.segment s t (ticksNextV isa)
  finalTest : ∀ {s w}, B.finalTest w s →
    ∃ t, (if w < cap then B.publish w t else B.overflow t) ∧ B.segment s t (ticksFinalTest isa)
  publish : ∀ {s w}, w < cap → B.publish w s →
    ∃ t, B.done (.ok w) t ∧ B.segment s t (ticksPublish a isa) ∧ HoldsU64 (B.mem t) a.out w ∧ (∀ q, ¬Writable a q → B.mem t q = m q)
  overflow : ∀ {s}, B.overflow s →
    ∃ t, B.done (.overflow) t ∧ B.segment s t (ticksOverflow isa) ∧ B.mem t = m
  unknown : ∀ {s}, B.unknown s →
    ∃ t, B.done (.unknown) t ∧ B.segment s t (ticksUnknown isa) ∧ B.mem t = m

end Lantern.Reference.AttestationScore
