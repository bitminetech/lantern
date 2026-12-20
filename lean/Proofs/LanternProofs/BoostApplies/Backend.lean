import LanternProofs.BoostApplies.Frame

namespace Lantern.Reference.BoostApplies
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def ticksStart (a : Args) : Isa → List Tick
  | .arm64 => [(0,(.read (a.scores+8))),(4,(.read (a.store+280))),(8,.none),(12,(.read (a.store+288))),(16,.none)]
  | .riscv64 => [(0,(.read (a.scores+8))),(4,(.read (a.store+280))),(8,.none),(12,(.read (a.store+288))),(16,.none),(20,.none)]
  | .x86_64 => [(0,(.read (a.scores+8))),(4,(.read (a.store+280))),(11,.none),(14,(.read (a.store+288)))]

def ticksVtest : Isa → List Tick
  | .arm64 => [(20,.none)]
  | .riscv64 => [(24,.none)]
  | .x86_64 => [(21,.none),(24,.none)]

def ticksSelect (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(24,(.read (member a i+24))),(28,.none),(32,.none),(36,.none)]
  | .riscv64 => [(28,(.read (member a i+24))),(32,.none),(36,.none)]
  | .x86_64 => [(26,(.read (member a i+24))),(30,.none),(34,.none),(38,.none)]

def ticksPresent : Isa → List Tick
  | .arm64 => [(40,.none),(44,.none)]
  | .riscv64 => [(40,.none)]
  | .x86_64 => [(44,.none),(48,.none)]

def ticksAddWeight (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(48,(.read (member a i+16))),(52,.none),(56,.none)]
  | .riscv64 => [(44,(.read (member a i+16))),(48,.none),(52,.none)]
  | .x86_64 => [(50,(.read (member a i+16))),(54,.none),(57,.none)]

def ticksNextV : Isa → List Tick
  | .arm64 => [(60,.none),(64,.none),(68,.none)]
  | .riscv64 => [(56,.none),(60,.none),(64,.none)]
  | .x86_64 => [(59,.none),(63,.none),(67,.none)]

def ticksThresholdTest (a : Args) : Isa → List Tick
  | .arm64 => [(72,(.read (a.scores))),(76,.none),(80,.none)]
  | .riscv64 => [(68,(.read (a.scores))),(72,.none)]
  | .x86_64 => [(69,(.read (a.scores))),(72,.none),(75,.none)]

def ticksWeak (a : Args) : Isa → List Tick
  | .arm64 => [(84,(.read (a.parent+64))),(88,(.read (a.parent+72))),(92,(.read (a.store+264))),(96,.none),(100,(.read (a.store+272)))]
  | .riscv64 => [(76,(.read (a.parent+64))),(80,(.read (a.parent+72))),(84,(.read (a.store+264))),(88,.none),(92,(.read (a.store+272)))]
  | .x86_64 => [(77,(.read (a.parent+64))),(81,(.read (a.parent+72))),(85,(.read (a.store+264))),(92,.none),(95,(.read (a.store+272)))]

def ticksBtest : Isa → List Tick
  | .arm64 => [(104,.none)]
  | .riscv64 => [(96,.none)]
  | .x86_64 => [(102,.none),(105,.none)]

def ticksParentTest : Isa → List Tick
  | .arm64 => [(108,.none),(112,.none)]
  | .riscv64 => [(100,.none)]
  | .x86_64 => [(107,.none),(110,.none)]

def ticksTimeTest (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(116,(.read (node a i+168))),(120,.none),(124,.none)]
  | .riscv64 => [(104,(.read (node a i+168))),(108,.none),(112,.none)]
  | .x86_64 => [(112,(.read (node a i+168))),(119,.none),(123,.none)]

def ticksAuthorTest (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(128,(.read (node a i+72))),(132,.none),(136,.none)]
  | .riscv64 => [(116,(.read (node a i+72))),(120,.none)]
  | .x86_64 => [(125,(.read (node a i+72))),(129,.none),(132,.none)]

def ticksSlotTest (a : Args) (i : Nat) : Isa → List Tick
  | .arm64 => [(140,(.read (node a i+64))),(144,.none),(148,.none)]
  | .riscv64 => [(124,(.read (node a i+64))),(128,.none)]
  | .x86_64 => [(134,(.read (node a i+64))),(138,.none),(141,.none)]

def ticksNextB : Isa → List Tick
  | .arm64 => [(152,.none),(156,.none),(160,.none)]
  | .riscv64 => [(132,.none),(136,.none),(140,.none)]
  | .x86_64 => [(143,.none),(150,.none),(154,.none)]

def ticksAllow (a : Args) : Isa → List Tick
  | .arm64 => [(164,.none),(168,(.write a.out)),(172,.none)]
  | .riscv64 => [(144,.none),(148,(.write a.out)),(152,.none)]
  | .x86_64 => [(156,.none),(161,(.write a.out)),(164,.none)]

def ticksDeny (a : Args) : Isa → List Tick
  | .arm64 => [(180,.none),(184,(.write a.out))]
  | .riscv64 => [(160,.none),(164,(.write a.out))]
  | .x86_64 => [(167,.none),(169,(.write a.out))]

def ticksOverflow : Isa → List Tick
  | .arm64 => [(192,.none)]
  | .riscv64 => [(172,.none)]
  | .x86_64 => [(173,.none)]

def ticksInvalid : Isa → List Tick
  | .arm64 => [(200,.none)]
  | .riscv64 => [(180,.none)]
  | .x86_64 => [(179,.none)]

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  start : ∀ {s}, B.start s →
    ∃ t, B.vtest 0 a.validators (score m a) t ∧ B.segment s t (ticksStart a isa)
  vtest : ∀ {s i n w}, i+n = a.validators → w < cap → B.vtest i n w s →
    ∃ t, (if n = 0 then B.thresholdTest w t else B.select i (n-1) w t) ∧ B.segment s t (ticksVtest isa)
  select : ∀ {s i n w}, i+n+1 = a.validators → w < cap → B.select i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 18 then B.invalid t else B.present i n w t) ∧ B.segment s t (ticksSelect a i isa)
  present : ∀ {s i n w}, i+n+1 = a.validators → w < cap → B.present i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 22 then B.addWeight i n w t else B.nextV i n w t) ∧ B.segment s t (ticksPresent isa)
  addWeight : ∀ {s i n w}, i+n+1 = a.validators → w < cap → B.addWeight i n w s →
    ∃ t, (if w + balance m a i < cap then B.nextV i n (w+balance m a i) t else B.overflow t) ∧ B.segment s t (ticksAddWeight a i isa)
  nextV : ∀ {s i n w}, i+n+1 = a.validators → w < cap → B.nextV i n w s →
    ∃ t, B.vtest (i+1) n w t ∧ B.segment s t (ticksNextV isa)
  thresholdTest : ∀ {s w}, w < cap → B.thresholdTest w s →
    ∃ t, (if w < threshold m a then B.weak t else B.allow t) ∧ B.segment s t (ticksThresholdTest a isa)
  weak : ∀ {s}, B.weak s →
    ∃ t, B.btest 0 a.nodes t ∧ B.segment s t (ticksWeak a isa)
  btest : ∀ {s i n}, i+n = a.nodes → B.btest i n s →
    ∃ t, (if n = 0 then B.allow t else B.parentTest i (n-1) t) ∧ B.segment s t (ticksBtest isa)
  parentTest : ∀ {s i n}, i+n+1 = a.nodes → B.parentTest i n s →
    ∃ t, (if node a i = a.parent then B.nextB i n t else B.timeTest i n t) ∧ B.segment s t (ticksParentTest isa)
  timeTest : ∀ {s i n}, i+n+1 = a.nodes → B.timeTest i n s →
    ∃ t, (if timely m (node a i) = 0 then B.nextB i n t else B.authorTest i n t) ∧ B.segment s t (ticksTimeTest a i isa)
  authorTest : ∀ {s i n}, i+n+1 = a.nodes → B.authorTest i n s →
    ∃ t, (if proposer m (node a i) = proposer m a.parent then B.slotTest i n t else B.nextB i n t) ∧ B.segment s t (ticksAuthorTest a i isa)
  slotTest : ∀ {s i n}, i+n+1 = a.nodes → B.slotTest i n s →
    ∃ t, (if slot m (node a i) = slot m a.parent then B.deny t else B.nextB i n t) ∧ B.segment s t (ticksSlotTest a i isa)
  nextB : ∀ {s i n}, i+n+1 = a.nodes → B.nextB i n s →
    ∃ t, B.btest (i+1) n t ∧ B.segment s t (ticksNextB isa)
  allow : ∀ {s}, B.allow s →
    ∃ t, B.done .applyBoost t ∧ B.segment s t (ticksAllow a isa) ∧ HoldsU64 (B.mem t) a.out 1 ∧ (∀ q, ¬Writable a q → B.mem t q = m q)
  deny : ∀ {s}, B.deny s →
    ∃ t, B.done .suppress t ∧ B.segment s t (ticksDeny a isa) ∧ HoldsU64 (B.mem t) a.out 0 ∧ (∀ q, ¬Writable a q → B.mem t q = m q)
  overflow : ∀ {s}, B.overflow s →
    ∃ t, B.done .overflow t ∧ B.segment s t (ticksOverflow isa) ∧ B.mem t = m
  invalid : ∀ {s}, B.invalid s →
    ∃ t, B.done .invalidIndex t ∧ B.segment s t (ticksInvalid isa) ∧ B.mem t = m

end Lantern.Reference.BoostApplies
