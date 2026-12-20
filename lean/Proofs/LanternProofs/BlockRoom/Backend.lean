import LanternProofs.BlockRoom.Frame

namespace Lantern.Reference.BlockRoom
open Lantern.Models Lantern.Contract

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

variable {a : Args} {m b c : Memory} {i j k n p h pos q : Nat} {ns : List Nat}

variable {S : Type} {isa : Isa}

def ticksStart : Isa → List Tick
  | .arm64 => [(0,.none),(4,.none)]
  | .riscv64 => [(0,.none),(4,.none)]
  | .x86_64 => [(0,.none)]

def ticksVote (a : Args) : Isa → List Tick
  | .arm64 => [(8,.none),(12,(.read (a.table))),(16,.none),(20,(.read (a.table+8))),(24,.none),(28,(.read (a.slot 8))),(32,(.read (a.slot 0))),(36,.none),(40,(.read (a.slot 0+8))),(44,.none),(48,.none),(52,.none),(56,.none),(60,.none),(64,.none)]
  | .riscv64 => [(8,.none),(12,(.read (a.table))),(16,.none),(20,(.read (a.table+8))),(24,.none),(28,(.read (a.slot 8))),(32,(.read (a.slot 0))),(36,.none),(40,(.read (a.slot 0+8))),(44,.none),(48,.none),(52,.none),(56,.none),(60,.none)]
  | .x86_64 => [(7,.none),(13,(.read (a.table))),(16,.none),(19,(.read (a.table+8))),(23,.none),(26,(.read (a.slot 8))),(29,(.read (a.slot 0))),(32,.none),(35,(.read (a.slot 0+8))),(39,.none),(42,.none),(46,.none),(51,.none),(55,.none),(58,.none)]

def ticksLegacy (a : Args) : Isa → List Tick
  | .arm64 => [(68,.none),(72,(.read (a.table+16))),(76,.none)]
  | .riscv64 => [(64,.none),(68,(.read (a.table+16))),(72,.none)]
  | .x86_64 => [(64,.none),(70,(.read (a.table+16))),(74,.none),(77,.none)]

def ticksRegistry (a : Args) : Isa → List Tick
  | .arm64 => [(80,(.read (a.body+264))),(84,(.read (a.table+8))),(88,.none),(92,(.read (a.table+16))),(96,.none),(100,(.read (a.slot 16))),(104,(.read (a.slot 8))),(108,.none),(112,(.read (a.slot 8+8))),(116,.none),(120,.none),(124,.none),(128,.none),(132,.none)]
  | .riscv64 => [(76,(.read (a.body+264))),(80,(.read (a.table+8))),(84,.none),(88,(.read (a.table+16))),(92,.none),(96,(.read (a.slot 16))),(100,(.read (a.slot 8))),(104,.none),(108,(.read (a.slot 8+8))),(112,.none),(116,.none),(120,.none),(124,.none)]
  | .x86_64 => [(83,(.read (a.body+264))),(90,(.read (a.table+8))),(94,.none),(97,(.read (a.table+16))),(101,.none),(104,(.read (a.slot 16))),(107,(.read (a.slot 8))),(110,.none),(113,(.read (a.slot 8+8))),(117,.none),(120,.none),(125,.none),(129,.none),(132,.none)]

def ticksBalances (a : Args) : Isa → List Tick
  | .arm64 => [(136,(.read (a.table+16))),(140,.none),(144,(.read (a.table+24))),(148,.none),(152,(.read (a.slot 24))),(156,(.read (a.slot 16))),(160,.none),(164,(.read (a.slot 16+8))),(168,.none),(172,.none),(176,.none),(180,.none),(184,.none)]
  | .riscv64 => [(128,(.read (a.table+16))),(132,.none),(136,(.read (a.table+24))),(140,.none),(144,(.read (a.slot 24))),(148,(.read (a.slot 16))),(152,.none),(156,(.read (a.slot 16+8))),(160,.none),(164,.none),(168,.none),(172,.none)]
  | .x86_64 => [(138,(.read (a.table+16))),(142,.none),(145,(.read (a.table+24))),(149,.none),(152,(.read (a.slot 24))),(155,(.read (a.slot 16))),(158,.none),(161,(.read (a.slot 16+8))),(165,.none),(168,.none),(173,.none),(177,.none),(180,.none)]

def ticksPhase (a : Args) : Isa → List Tick
  | .arm64 => [(188,(.read (a.table+40))),(192,.none)]
  | .riscv64 => [(176,(.read (a.table+40))),(180,.none)]
  | .x86_64 => [(186,(.read (a.table+40))),(190,.none),(193,.none)]

def ticksPreviousFlags (a : Args) : Isa → List Tick
  | .arm64 => [(196,(.read (a.table+24))),(200,.none),(204,(.read (a.table+32))),(208,.none),(212,(.read (a.slot 32))),(216,(.read (a.slot 24))),(220,.none),(224,(.read (a.slot 24+8))),(228,.none),(232,.none),(236,.none)]
  | .riscv64 => [(184,(.read (a.table+24))),(188,.none),(192,(.read (a.table+32))),(196,.none),(200,(.read (a.slot 32))),(204,(.read (a.slot 24))),(208,.none),(212,(.read (a.slot 24+8))),(216,.none),(220,.none)]
  | .x86_64 => [(199,(.read (a.table+24))),(203,.none),(206,(.read (a.table+32))),(210,.none),(213,(.read (a.slot 32))),(216,(.read (a.slot 24))),(219,.none),(222,(.read (a.slot 24+8))),(226,.none),(229,.none),(232,.none)]

def ticksCurrentFlags (a : Args) : Isa → List Tick
  | .arm64 => [(240,(.read (a.table+32))),(244,.none),(248,(.read (a.table+40))),(252,.none),(256,(.read (a.slot 40))),(260,(.read (a.slot 32))),(264,.none),(268,(.read (a.slot 32+8))),(272,.none),(276,.none),(280,.none)]
  | .riscv64 => [(224,(.read (a.table+32))),(228,.none),(232,(.read (a.table+40))),(236,.none),(240,(.read (a.slot 40))),(244,(.read (a.slot 32))),(248,.none),(252,(.read (a.slot 32+8))),(256,.none),(260,.none)]
  | .x86_64 => [(238,(.read (a.table+32))),(242,.none),(245,(.read (a.table+40))),(249,.none),(252,(.read (a.slot 40))),(255,(.read (a.slot 32))),(258,.none),(261,(.read (a.slot 32+8))),(265,.none),(268,.none),(271,.none)]

def ticksInactivity (a : Args) : Isa → List Tick
  | .arm64 => [(284,(.read (a.table+40))),(288,.none),(292,(.read (a.table+48))),(296,.none),(300,(.read (a.slot 48))),(304,(.read (a.slot 40))),(308,.none),(312,(.read (a.slot 40+8))),(316,.none),(320,.none),(324,.none),(328,.none),(332,.none)]
  | .riscv64 => [(264,(.read (a.table+40))),(268,.none),(272,(.read (a.table+48))),(276,.none),(280,(.read (a.slot 48))),(284,(.read (a.slot 40))),(288,.none),(292,(.read (a.slot 40+8))),(296,.none),(300,.none),(304,.none),(308,.none)]
  | .x86_64 => [(277,(.read (a.table+40))),(281,.none),(284,(.read (a.table+48))),(288,.none),(291,(.read (a.slot 48))),(294,(.read (a.slot 40))),(297,.none),(300,(.read (a.slot 40+8))),(304,.none),(307,.none),(312,.none),(316,.none),(319,.none)]

def ticksExecution (a : Args) : Isa → List Tick
  | .arm64 => [(336,(.read (a.table+56))),(340,.none)]
  | .riscv64 => [(312,(.read (a.table+56))),(316,.none)]
  | .x86_64 => [(325,(.read (a.table+56))),(329,.none),(332,.none)]

def ticksDeposits (a : Args) : Isa → List Tick
  | .arm64 => [(344,.none),(348,(.read (a.body+a.field 56))),(352,.none),(356,(.read (a.query+16))),(360,.none),(364,(.read (a.query+48))),(368,.none),(372,(.read (a.table+64))),(376,.none),(380,(.read (a.table+72))),(384,.none),(388,(.read (a.slot 72))),(392,(.read (a.slot 64))),(396,.none),(400,(.read (a.slot 64+8))),(404,.none),(408,.none),(412,.none),(416,.none),(420,.none),(424,.none)]
  | .riscv64 => [(320,.none),(324,(.read (a.body+a.field 56))),(328,.none),(332,(.read (a.query+16))),(336,.none),(340,(.read (a.query+48))),(344,.none),(348,(.read (a.table+64))),(352,.none),(356,(.read (a.table+72))),(360,.none),(364,(.read (a.slot 72))),(368,(.read (a.slot 64))),(372,.none),(376,(.read (a.slot 64+8))),(380,.none),(384,.none),(388,.none),(392,.none),(396,.none)]
  | .x86_64 => [(338,.none),(341,(.read (a.body+a.field 56))),(344,.none),(347,(.read (a.query+16))),(351,.none),(354,(.read (a.query+48))),(358,.none),(361,(.read (a.table+64))),(365,.none),(368,(.read (a.table+72))),(372,.none),(375,(.read (a.slot 72))),(378,(.read (a.slot 64))),(381,.none),(384,(.read (a.slot 64+8))),(388,.none),(391,.none),(395,.none),(400,.none),(404,.none),(407,.none)]

def ticksWithdrawals (a : Args) : Isa → List Tick
  | .arm64 => [(428,(.read (a.query+32))),(432,(.read (a.table+72))),(436,.none),(440,(.read (a.table+80))),(444,.none),(448,(.read (a.slot 80))),(452,(.read (a.slot 72))),(456,.none),(460,(.read (a.slot 72+8))),(464,.none),(468,.none),(472,.none),(476,.none),(480,.none),(484,.none)]
  | .riscv64 => [(400,(.read (a.query+32))),(404,(.read (a.table+72))),(408,.none),(412,(.read (a.table+80))),(416,.none),(420,(.read (a.slot 80))),(424,(.read (a.slot 72))),(428,.none),(432,(.read (a.slot 72+8))),(436,.none),(440,.none),(444,.none),(448,.none),(452,.none)]
  | .x86_64 => [(413,(.read (a.query+32))),(417,(.read (a.table+72))),(421,.none),(424,(.read (a.table+80))),(428,.none),(431,(.read (a.slot 80))),(434,(.read (a.slot 72))),(437,.none),(440,(.read (a.slot 72+8))),(444,.none),(447,.none),(451,.none),(456,.none),(460,.none),(463,.none)]

def ticksConsolidations (a : Args) : Isa → List Tick
  | .arm64 => [(488,(.read (a.query+48))),(492,(.read (a.table+80))),(496,.none),(500,(.read (a.table+88))),(504,.none),(508,(.read (a.slot 88))),(512,(.read (a.slot 80))),(516,.none),(520,(.read (a.slot 80+8))),(524,.none),(528,.none),(532,.none),(536,.none),(540,.none),(544,.none)]
  | .riscv64 => [(456,(.read (a.query+48))),(460,(.read (a.table+80))),(464,.none),(468,(.read (a.table+88))),(472,.none),(476,(.read (a.slot 88))),(480,(.read (a.slot 80))),(484,.none),(488,(.read (a.slot 80+8))),(492,.none),(496,.none),(500,.none),(504,.none),(508,.none)]
  | .x86_64 => [(469,(.read (a.query+48))),(473,(.read (a.table+80))),(477,.none),(480,(.read (a.table+88))),(484,.none),(487,(.read (a.slot 88))),(490,(.read (a.slot 80))),(493,.none),(496,(.read (a.slot 80+8))),(500,.none),(503,.none),(507,.none),(512,.none),(516,.none),(519,.none)]

def ticksBuilders (a : Args) : Isa → List Tick
  | .arm64 => [(548,(.read (a.table+88))),(552,.none)]
  | .riscv64 => [(512,(.read (a.table+88))),(516,.none)]
  | .x86_64 => [(525,(.read (a.table+88))),(529,.none),(532,.none)]

def ticksBuilderRows (a : Args) : Isa → List Tick
  | .arm64 => [(556,(.read (a.query+64))),(560,(.read (a.table+88))),(564,.none),(568,(.read (a.table+96))),(572,.none),(576,(.read (a.slot 96))),(580,(.read (a.slot 88))),(584,.none),(588,(.read (a.slot 88+8))),(592,.none),(596,.none),(600,.none),(604,.none),(608,.none),(612,.none)]
  | .riscv64 => [(520,(.read (a.query+64))),(524,(.read (a.table+88))),(528,.none),(532,(.read (a.table+96))),(536,.none),(540,(.read (a.slot 96))),(544,(.read (a.slot 88))),(548,.none),(552,(.read (a.slot 88+8))),(556,.none),(560,.none),(564,.none),(568,.none),(572,.none)]
  | .x86_64 => [(538,(.read (a.query+64))),(542,(.read (a.table+88))),(546,.none),(549,(.read (a.table+96))),(553,.none),(556,(.read (a.slot 96))),(559,(.read (a.slot 88))),(562,.none),(565,(.read (a.slot 88+8))),(569,.none),(572,.none),(576,.none),(581,.none),(585,.none),(588,.none)]

def ticksPayments (a : Args) : Isa → List Tick
  | .arm64 => [(616,.none),(620,(.read (a.table+96))),(624,.none),(628,(.read (a.table+104))),(632,.none),(636,(.read (a.slot 104))),(640,(.read (a.slot 96))),(644,.none),(648,(.read (a.slot 96+8))),(652,.none),(656,.none),(660,.none),(664,.none),(668,.none),(672,.none)]
  | .riscv64 => [(576,.none),(580,(.read (a.table+96))),(584,.none),(588,(.read (a.table+104))),(592,.none),(596,(.read (a.slot 104))),(600,(.read (a.slot 96))),(604,.none),(608,(.read (a.slot 96+8))),(612,.none),(616,.none),(620,.none),(624,.none),(628,.none)]
  | .x86_64 => [(594,.none),(600,(.read (a.table+96))),(604,.none),(607,(.read (a.table+104))),(611,.none),(614,(.read (a.slot 104))),(617,(.read (a.slot 96))),(620,.none),(623,(.read (a.slot 96+8))),(627,.none),(630,.none),(634,.none),(639,.none),(643,.none),(646,.none)]

def ticksBid (a : Args) : Isa → List Tick
  | .arm64 => [(676,(.read (a.table+120))),(680,.none),(684,(.read (a.body+a.field 120))),(688,.none),(692,(.read (a.signed+8))),(696,.none),(700,(.read (a.message))),(704,(.read (a.table+104))),(708,.none),(712,(.read (a.table+112))),(716,.none),(720,(.read (a.slot 112))),(724,(.read (a.slot 104))),(728,.none),(732,.none),(736,.none)]
  | .riscv64 => [(632,(.read (a.table+120))),(636,.none),(640,(.read (a.body+a.field 120))),(644,.none),(648,(.read (a.signed+8))),(652,.none),(656,(.read (a.message))),(660,(.read (a.table+104))),(664,.none),(668,(.read (a.table+112))),(672,.none),(676,(.read (a.slot 112))),(680,(.read (a.slot 104))),(684,.none),(688,.none)]
  | .x86_64 => [(652,(.read (a.table+120))),(656,.none),(659,(.read (a.body+a.field 120))),(662,.none),(665,(.read (a.signed+8))),(669,.none),(672,(.read (a.message))),(675,(.read (a.table+104))),(679,.none),(682,(.read (a.table+112))),(686,.none),(689,(.read (a.slot 112))),(692,(.read (a.slot 104))),(695,.none),(698,.none),(701,.none)]

def ticksPayload (a : Args) : Isa → List Tick
  | .arm64 => [(740,(.read (a.table+128))),(744,(.read (a.table+112))),(748,.none),(752,(.read (a.state))),(756,(.read (a.slot 112))),(760,.none),(764,.none),(768,.none)]
  | .riscv64 => [(692,(.read (a.table+128))),(696,(.read (a.table+112))),(700,.none),(704,(.read (a.state))),(708,(.read (a.slot 112))),(712,.none),(716,.none)]
  | .x86_64 => [(707,(.read (a.table+128))),(714,(.read (a.table+112))),(718,.none),(721,(.read (a.state))),(724,(.read (a.slot 112))),(727,.none),(730,.none),(733,.none)]

def ticksFinish : Isa → List Tick
  | .arm64 => [(772,.none)]
  | .riscv64 => [(720,.none)]
  | .x86_64 => [(735,.none)]

def ticksAttStart (a : Args) : Isa → List Tick
  | .arm64 => [(776,(.read (a.body+248))),(780,.none),(784,.none),(788,(.read (a.table+24))),(792,.none),(796,(.read (a.table+32))),(800,.none),(804,(.read (a.slot 32))),(808,(.read (a.slot 24))),(812,.none),(816,(.read (a.slot 24+8))),(820,.none)]
  | .riscv64 => [(724,(.read (a.body+248))),(728,.none),(732,.none),(736,(.read (a.table+24))),(740,.none),(744,(.read (a.table+32))),(748,.none),(752,(.read (a.slot 32))),(756,(.read (a.slot 24))),(760,.none),(764,(.read (a.slot 24+8))),(768,.none)]
  | .x86_64 => [(737,(.read (a.body+248))),(744,.none),(749,.none),(753,(.read (a.table+24))),(757,.none),(760,(.read (a.table+32))),(764,.none),(767,(.read (a.slot 32))),(770,(.read (a.slot 24))),(773,.none),(776,(.read (a.slot 24+8))),(780,.none)]

def ticksOldTest : Isa → List Tick
  | .arm64 => [(824,.none)]
  | .riscv64 => [(772,.none)]
  | .x86_64 => [(783,.none),(786,.none)]

def ticksOldItem (p : Nat) : Isa → List Tick
  | .arm64 => [(828,(.read (p))),(832,.none),(836,.none),(840,.none),(844,.none)]
  | .riscv64 => [(776,(.read (p))),(780,.none),(784,.none),(788,.none),(792,.none)]
  | .x86_64 => [(788,(.read (p))),(791,.none),(794,.none),(797,.none),(801,.none)]

def ticksOldEnough : Isa → List Tick
  | .arm64 => [(848,.none),(852,.none)]
  | .riscv64 => [(796,.none)]
  | .x86_64 => [(803,.none),(806,.none)]

def ticksCurStart (a : Args) : Isa → List Tick
  | .arm64 => [(856,(.read (a.table+32))),(860,.none),(864,(.read (a.state))),(868,(.read (a.slot 32))),(872,.none),(876,(.read (a.slot 32+8))),(880,.none)]
  | .riscv64 => [(800,(.read (a.table+32))),(804,.none),(808,(.read (a.state))),(812,(.read (a.slot 32))),(816,.none),(820,(.read (a.slot 32+8))),(824,.none)]
  | .x86_64 => [(808,(.read (a.table+32))),(812,.none),(815,(.read (a.state))),(818,(.read (a.slot 32))),(821,.none),(824,(.read (a.slot 32+8))),(828,.none)]

def ticksNewTest : Isa → List Tick
  | .arm64 => [(884,.none)]
  | .riscv64 => [(828,.none)]
  | .x86_64 => [(831,.none),(834,.none)]

def ticksNewItem (p : Nat) : Isa → List Tick
  | .arm64 => [(888,(.read (p))),(892,.none),(896,.none),(900,.none),(904,.none)]
  | .riscv64 => [(832,(.read (p))),(836,.none),(840,.none),(844,.none),(848,.none)]
  | .x86_64 => [(836,(.read (p))),(839,.none),(842,.none),(845,.none),(849,.none)]

def ticksNewEnough : Isa → List Tick
  | .arm64 => [(908,.none),(912,.none)]
  | .riscv64 => [(852,.none)]
  | .x86_64 => [(851,.none),(854,.none)]

def ticksSucceed : Isa → List Tick
  | .arm64 => [(916,.none)]
  | .riscv64 => [(856,.none)]
  | .x86_64 => [(856,.none)]

def ticksFailed : Isa → List Tick
  | .arm64 => [(924,.none)]
  | .riscv64 => [(864,.none)]
  | .x86_64 => [(862,.none)]

instance (a : Args) (i w g : Nat) : Decidable (a.room i w g) := by
  unfold Args.room
  infer_instance

structure Steps (m : Memory) (a : Args) (isa : Isa) (B : Backend S) : Prop where
  start : ∀ {s}, B.start s →
    ∃ t, B.vote t ∧ B.segment s t (ticksStart isa)
  vote : ∀ {s}, B.vote s →
    ∃ t, (if a.room 0 72 1 then B.legacy t else B.failed t) ∧ B.segment s t (ticksVote a isa)
  legacy : ∀ {s}, B.legacy s →
    ∃ t, (if a.legacy then B.registry t else B.execution t) ∧ B.segment s t (ticksLegacy a isa)
  registry : ∀ {s}, a.legacy → B.registry s →
    ∃ t, (if a.room 8 128 a.extra then B.balances t else B.failed t) ∧ B.segment s t (ticksRegistry a isa)
  balances : ∀ {s}, a.legacy → B.balances s →
    ∃ t, (if a.room 16 8 a.extra then B.phase t else B.failed t) ∧ B.segment s t (ticksBalances a isa)
  phase : ∀ {s}, a.legacy → B.phase s →
    ∃ t, (if a.fork = .phase0 then B.attStart t else B.previousFlags t) ∧ B.segment s t (ticksPhase a isa)
  previousFlags : ∀ {s}, a.legacy → a.fork ≠ .phase0 → B.previousFlags s →
    ∃ t, (if a.room 24 1 a.extra then B.currentFlags t else B.failed t) ∧ B.segment s t (ticksPreviousFlags a isa)
  currentFlags : ∀ {s}, a.legacy → a.fork ≠ .phase0 → B.currentFlags s →
    ∃ t, (if a.room 32 1 a.extra then B.inactivity t else B.failed t) ∧ B.segment s t (ticksCurrentFlags a isa)
  inactivity : ∀ {s}, a.legacy → a.fork ≠ .phase0 → B.inactivity s →
    ∃ t, (if a.room 40 8 a.extra then B.execution t else B.failed t) ∧ B.segment s t (ticksInactivity a isa)
  execution : ∀ {s}, B.execution s →
    ∃ t, (if a.execution then B.deposits t else B.succeed t) ∧ B.segment s t (ticksExecution a isa)
  deposits : ∀ {s}, a.execution → B.deposits s →
    ∃ t, (if a.room 64 192 a.pending then B.withdrawals t else B.failed t) ∧ B.segment s t (ticksDeposits a isa)
  withdrawals : ∀ {s}, a.execution → B.withdrawals s →
    ∃ t, (if a.room 72 24 a.growth.withdrawals then B.consolidations t else B.failed t) ∧ B.segment s t (ticksWithdrawals a isa)
  consolidations : ∀ {s}, a.execution → B.consolidations s →
    ∃ t, (if a.room 80 16 a.growth.consolidations then B.builders t else B.failed t) ∧ B.segment s t (ticksConsolidations a isa)
  builders : ∀ {s}, B.builders s →
    ∃ t, (if a.fork = .gloas then B.builderRows t else B.succeed t) ∧ B.segment s t (ticksBuilders a isa)
  builderRows : ∀ {s}, a.fork = .gloas → B.builderRows s →
    ∃ t, (if a.room 88 96 a.growth.builders then B.payments t else B.failed t) ∧ B.segment s t (ticksBuilderRows a isa)
  payments : ∀ {s}, a.fork = .gloas → B.payments s →
    ∃ t, (if a.room 96 40 1 then B.bid t else B.failed t) ∧ B.segment s t (ticksPayments a isa)
  bid : ∀ {s}, a.fork = .gloas → B.bid s →
    ∃ t, (if a.bidSize ≤ a.space 104 then B.payload t else B.failed t) ∧ B.segment s t (ticksBid a isa)
  payload : ∀ {s}, a.fork = .gloas → B.payload s →
    ∃ t, (if a.withdrawBytes ≤ a.extent-a.first 112 then B.finish t else B.failed t) ∧ B.segment s t (ticksPayload a isa)
  finish : ∀ {s}, B.finish s →
    ∃ t, B.succeed t ∧ B.segment s t (ticksFinish isa)
  attStart : ∀ {s}, a.fork = .phase0 → B.attStart s →
    ∃ t, B.oldTest (a.state+a.first 24) a.prior.length (a.space 24) t ∧ B.segment s t (ticksAttStart a isa)
  oldTest : ∀ {s n p left}, n < cap → B.oldTest p n left s →
    ∃ t, (if n = 0 then B.oldEnough left t else B.oldItem p (n-1) left t) ∧ B.segment s t (ticksOldTest isa)
  oldItem : ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → B.oldItem p ns.length left s →
    ∃ t, B.oldTest (p+n) ns.length (left-n) t ∧ B.segment s t (ticksOldItem p isa)
  oldEnough : ∀ {s left}, a.fork = .phase0 → left < cap → B.oldEnough left s →
    ∃ t, (if a.attBytes ≤ left then B.curStart t else B.failed t) ∧ B.segment s t (ticksOldEnough isa)
  curStart : ∀ {s}, a.fork = .phase0 → B.curStart s →
    ∃ t, B.newTest (a.state+a.first 32) a.current.length (a.extent-a.first 32) t ∧ B.segment s t (ticksCurStart a isa)
  newTest : ∀ {s n p left}, n < cap → B.newTest p n left s →
    ∃ t, (if n = 0 then B.newEnough left t else B.newItem p (n-1) left t) ∧ B.segment s t (ticksNewTest isa)
  newItem : ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → B.newItem p ns.length left s →
    ∃ t, B.newTest (p+n) ns.length (left-n) t ∧ B.segment s t (ticksNewItem p isa)
  newEnough : ∀ {s left}, a.fork = .phase0 → left < cap → B.newEnough left s →
    ∃ t, (if a.attBytes ≤ left then B.succeed t else B.failed t) ∧ B.segment s t (ticksNewEnough isa)
  succeed : ∀ {s}, B.succeed s →
    ∃ t, B.done 0 t ∧ B.segment s t (ticksSucceed isa) ∧ B.mem t = m
  failed : ∀ {s}, B.failed s →
    ∃ t, B.done 1 t ∧ B.segment s t (ticksFailed isa) ∧ B.mem t = m

end Lantern.Reference.BlockRoom
