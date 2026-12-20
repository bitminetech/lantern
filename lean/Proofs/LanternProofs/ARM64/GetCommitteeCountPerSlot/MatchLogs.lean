import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.PairSeed

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : List Event}

theorem Related.beginLogEq (eq : Related e d) (a : Args) :
    beginLog e a = beginLog d a := by
  simp only [beginLog,capacityLog,beforeCopy,ev,atPC,loadSizeLog,saveLog,
      firstLog,slot,eq.frameEq,eq.topEq,eq.base,eq.preset]

theorem Related.endLogEq (eq : Related e d) (a : Args) (bad : Bool) :
    endLog e a bad = endLog d a bad := by
  simp only [endLog,ev,atPC,pos,restoreLog,restorePC,shortPC,
      slot,eq.frameEq,eq.base,eq.preset]

theorem Related.returnLogEq (eq : Related e d) (bad : Bool) :
    returnLog e bad = returnLog d bad := by
  simp only [returnLog,returnEvent,atPC,restorePC,pos,shortPC,eq.sp,
      eq.base,eq.preset]

theorem Related.testCacheLogEq (eq : Related e d) :
    testCacheLog e = testCacheLog d := by
  simp only [testCacheLog,beforeCopy,ev,atPC,eq.frameEq,eq.base,eq.preset]

theorem Related.setupSeedLogEq (eq : Related e d) :
    setupSeedLog e = setupSeedLog d := by
  simp only [setupSeedLog,beforeCopy,ev,atPC,eq.frameEq,eq.areaEq,eq.base,
      eq.preset]

theorem Related.testSeedLogEq (eq : Related e d) :
    testSeedLog e = testSeedLog d := by
  simp only [testSeedLog,beforeCopy,ev,atPC,eq.frameEq,eq.base,eq.preset]

theorem Related.setupKeyLogEq (eq : Related e d) :
    setupKeyLog e = setupKeyLog d := by
  simp only [setupKeyLog,beforeCopy,ev,atPC,eq.frameEq,eq.base,eq.preset]

theorem Related.testKeyLogEq (eq : Related e d) :
    testKeyLog e = testKeyLog d := by
  simp only [testKeyLog,beforeCopy,ev,atPC,eq.frameEq,eq.base,eq.preset]

theorem Related.probeLogEq (eq : Related e d) (a : Args) :
    probeLog e a = probeLog d a := by
  simp only [probeLog,copyLog,copyPC,dstAt,ev,atPC,srcAt,
      endQueryLog,beforeCopy,startQueryLog,eq.frameEq,eq.areaEq,eq.base,eq.preset]

theorem Related.lapLogEq (eq : Related e d) (x : Lap) :
    lapLog e x = lapLog d x := by
  simp only [lapLog,ev,atPC,pos,eq.frameEq,eq.base,eq.preset]

theorem Related.resultLogEq (eq : Related e d) :
    resultLog e = resultLog d := by
  simp only [resultLog,ev,atPC,pos,eq.frameEq,eq.base,eq.preset]

theorem Related.seedHead (eq : Related e d) :
    [branchEvent e (seedPC e) e.layout.seed] =
    [branchEvent d (seedPC d) d.layout.seed] := by
  simp only [branchEvent,atPC,seedPC,eq.frameEq,eq.base,eq.preset]

theorem Related.keyHead (eq : Related e d) :
    [branchEvent e (keyPC e) e.layout.key] =
    [branchEvent d (keyPC d) d.layout.key] := by
  simp only [branchEvent,atPC,keyPC,eq.frameEq,eq.base,eq.preset]

theorem Related.findHead (eq : Related e d) :
    [branchEvent e (findPC e) e.layout.find] =
    [branchEvent d (findPC d) d.layout.find] := by
  simp only [branchEvent,atPC,findPC,eq.frameEq,eq.base,eq.preset]

theorem Related.fallbackEq (eq : Related e d) (he : Entry m a) (data : Shared m b a) :
    fallbackLog e m a = fallbackLog d b a := by
  have ll : lapLog e = lapLog d := funext eq.lapLogEq
  unfold fallbackLog
  rw [route_agree he data.state data.epoch,
    (stateHeader he data.state).1,ll,eq.resultLogEq]
  simp only [afterIndex,checkLog,checkLimit,ev,atPC,pos,loadBaseLog,
      startIndex,loadCountLog,startCheck,resultLog,eq.frameEq,eq.base,eq.preset]

theorem Related.lookupEq {f : Lantern.Reference.Memory} (eq : Related e d)
    (he : Entry m a) (data : Shared m b a) (_pick : Selection m f a (area e) i) :
    lookupLog e m a i = lookupLog d b a i := by
  unfold lookupLog
  rw [eq.fallbackEq he data,eq.resultLogEq]
  simp only [ev,atPC,fallbackLog,afterIndex,checkLog,checkLimit,pos,
      loadBaseLog,startIndex,loadCountLog,startCheck,resultLog,pickPC,selectLog,
      eq.frameEq,eq.areaEq,eq.base,eq.preset]

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
