import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.PairSeed


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}

theorem Related.beginLogEq (eq : Related e d) (a : Args) :
    beginLog e a = beginLog d a := by
  simp only [beginLog,capacityLog,beforeCopy,pc34,pc38,pc42,pc44,
      pc54,pc58,pc68,quiet,row,start,rwEvent,
      saveLog,entryEvent,slot,eq.frameEq,eq.areaEq,eq.topEq,eq.sp,
      eq.base,eq.preset]

theorem Related.endLogEq (eq : Related e d) (a : Args) (bad : Bool) :
    endLog e a bad = endLog d a bad := by
  simp only [endLog,finalPos,quiet,row,start,restoreLog,restorePC,
      shortPC,rwEvent,slot,eq.frameEq,eq.areaEq,eq.topEq,eq.sp,
      eq.base,eq.preset]

theorem Related.returnLogEq (eq : Related e d) (bad : Bool) :
    returnLog e bad = returnLog d bad := by
  simp only [returnLog,returnEvent,restorePC,finalPos,shortPC,start,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.testCacheLogEq (eq : Related e d) :
    testCacheLog e = testCacheLog d := by
  simp only [testCacheLog,beforeCopy,quiet,row,start,eq.frameEq,eq.areaEq,
      eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.setupSeedLogEq (eq : Related e d) :
    setupSeedLog e = setupSeedLog d := by
  simp only [setupSeedLog,beforeCopy,quiet,row,start,rwEvent,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.testSeedLogEq (eq : Related e d) :
    testSeedLog e = testSeedLog d := by
  simp only [testSeedLog,beforeCopy,quiet,row,start,eq.frameEq,eq.areaEq,
      eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.setupKeyLogEq (eq : Related e d) :
    setupKeyLog e = setupKeyLog d := by
  simp only [setupKeyLog,beforeCopy,quiet,row,start,eq.frameEq,eq.areaEq,
      eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.testKeyLogEq (eq : Related e d) :
    testKeyLog e = testKeyLog d := by
  simp only [testKeyLog,beforeCopy,quiet,row,start,eq.frameEq,eq.areaEq,
      eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.probeLogEq (eq : Related e d) (a : Args) :
    probeLog e a = probeLog d a := by
  simp only [probeLog,copyLog,copyPC,dstAt,rwEvent,row,start,
      srcAt,endQueryLog,beforeCopy,quiet,startQueryLog,eq.frameEq,eq.areaEq,
      eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.lapLogEq (eq : Related e d) (x : Lap) :
    lapLog e x = lapLog d x := by
  simp only [lapLog,pos,quiet,row,start,rwEvent,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.resultLogEq (eq : Related e d) (pr : Preset) (n : Nat) :
    resultLog e pr n = resultLog d pr n := by
  simp only [resultLog,finalPos,pos,quiet,row,start,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.seedHead (eq : Related e d) :
    [quiet e (seedPC e),branchEvent e (seedPC e) e.layout.seed] =
    [quiet d (seedPC d),branchEvent d (seedPC d) d.layout.seed] := by
  simp only [seedLog,branchEvent,start,quiet,row,seedPC,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.keyHead (eq : Related e d) :
    [quiet e (keyPC e),branchEvent e (keyPC e) e.layout.key] =
    [quiet d (keyPC d),branchEvent d (keyPC d) d.layout.key] := by
  simp only [keyLog,branchEvent,start,keyPC,quiet,row,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.findHead (eq : Related e d) :
    [quiet e (findPC e),branchEvent e (findPC e) e.layout.find] =
    [quiet d (findPC d),branchEvent d (findPC d) d.layout.find] := by
  simp only [findLog,branchEvent,start,findPC,quiet,row,eq.frameEq,
      eq.areaEq,eq.topEq,eq.sp,eq.base,eq.preset]

theorem Related.fallbackEq (eq : Related e d) (he : Entry m a) (data : Shared m b a) :
    fallbackLog e m a = fallbackLog d b a := by
  have ll : lapLog e = lapLog d := funext eq.lapLogEq
  unfold fallbackLog
  rw [tally_route he data.state data.epoch,route_agree he data.state data.epoch,
    (stateHeader he data.state).1,ll,eq.resultLogEq]
  simp only [fallbackLog,lapLog,pos,quiet,row,start,rwEvent,
      pc324,pc328,pc332,pc334,pc338,pc340,pc342,
      pc346,pc350,pc354,pc356,pc360,pc362,pc366,
      pc368,resultLog,finalPos,eq.frameEq,eq.areaEq,eq.topEq,eq.sp,
      eq.base,eq.preset]

theorem Related.lookupEq {f : Lantern.Reference.Memory} (eq : Related e d)
    (he : Entry m a) (data : Shared m b a) (pick : Selection m f a (area e) i) :
    lookupLog e m a i = lookupLog d b a i := by
  unfold lookupLog
  rw [eq.fallbackEq he data,eq.resultLogEq]
  by_cases miss : i = CommitteeFind.missing
  · rw [ite_eq_left miss,ite_eq_left miss]
    simp only [lookupLog,fallbackLog,lapLog,pos,quiet,row,start,
      rwEvent,pc324,pc328,pc332,pc334,pc338,pc340,
      pc342,pc346,pc350,pc354,pc356,pc360,pc362,
      pc366,pc368,resultLog,finalPos,pc278,pc282,pc286,
      pc290,pc294,pc298,pc302,pc304,pc308,pc312,
      pc316,pc318,pc322,eq.frameEq,eq.areaEq,eq.topEq,eq.sp,
      eq.base,eq.preset]
  rw [ite_eq_right miss,ite_eq_right miss,data.countEq pick.cache (pick.hit miss).1]
  simp only [lookupLog,fallbackLog,lapLog,pos,quiet,row,start,
      rwEvent,pc324,pc328,pc332,pc334,pc338,pc340,
      pc342,pc346,pc350,pc354,pc356,pc360,pc362,
      pc366,pc368,resultLog,finalPos,pc278,pc282,pc286,
      pc290,pc294,pc298,pc302,pc304,pc308,pc312,
      pc316,pc318,pc322,eq.frameEq,eq.areaEq,eq.topEq,eq.sp,
      eq.base,eq.preset]

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
