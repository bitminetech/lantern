import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.PairSeed

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

variable {d : Setup} {b : Lantern.Reference.Memory} {l k : Log}

theorem Related.beginLogEq (eq : Related e d) (a : Args) :
    beginLog e a = beginLog d a := by
  simp only [beginLog,capacityLog,entry,origin,saveLog,eq.base,eq.preset]

theorem Related.endLogEq (eq : Related e d) (a : Args) (bad : Bool) :
    endLog e a bad = endLog d a bad := by
  simp only [endLog,entry,origin,pos,restoreLog,restorePC,shortPC,
      eq.base,eq.preset]

theorem Related.returnLogEq (eq : Related e d) (bad : Bool) :
    returnLog e bad = returnLog d bad := by
  simp only [returnLog,entry,origin,restorePC,pos,shortPC,eq.base,
      eq.preset]

theorem Related.testCacheLogEq (eq : Related e d) :
    testCacheLog e = testCacheLog d := by
  simp only [testCacheLog,entry,origin,eq.base]

theorem Related.setupSeedLogEq (eq : Related e d) :
    setupSeedLog e = setupSeedLog d := by
  simp only [setupSeedLog,entry,origin,eq.base]

theorem Related.testSeedLogEq (eq : Related e d) :
    testSeedLog e = testSeedLog d := by
  simp only [testSeedLog,entry,origin,eq.base]

theorem Related.setupKeyLogEq (eq : Related e d) :
    setupKeyLog e = setupKeyLog d := by
  simp only [setupKeyLog,entry,origin,eq.base]

theorem Related.testKeyLogEq (eq : Related e d) :
    testKeyLog e = testKeyLog d := by
  simp only [testKeyLog,entry,origin,eq.base]

theorem Related.probeLogEq (eq : Related e d) :
    probeLog e = probeLog d := by
  simp only [probeLog,copyLog,entry,origin,endQueryLog,startQueryLog,eq.base]

theorem Related.lapLogEq (eq : Related e d) (x : Lap) :
    lapLog e x = lapLog d x := by
  simp only [lapLog,entry,origin,pos,eq.base,eq.preset]

theorem Related.resultLogEq (eq : Related e d) :
    resultLog e = resultLog d := by
  simp only [resultLog,entry,origin,pos,eq.base,eq.preset]

theorem Related.beginAccessEq (eq : Related e d) (a : Args) :
    beginAccess e a = beginAccess d a := by
  simp only [beginAccess,saveAccess,slot,eq.frameEq]

theorem Related.endAccessEq (eq : Related e d) (a : Args) (bad : Bool) :
    endAccess e a bad = endAccess d a bad := by
  simp only [endAccess,restoreAccess,slot,eq.frameEq]

theorem Related.returnAccessEq (eq : Related e d) :
    returnAccess e = returnAccess d := by
  simp only [returnAccess,eq.sp]

theorem Related.setupSeedAccessEq (eq : Related e d) :
    setupSeedAccess e = setupSeedAccess d := by
  simp only [setupSeedAccess,eq.areaEq]

theorem Related.probeAccessEq (eq : Related e d) (a : Args) :
    probeAccess e a = probeAccess d a := by
  simp only [probeAccess,copyAccess,dstAt,srcAt,endQueryAccess,startQueryAccess,eq.areaEq]

theorem Related.seedHead (eq : Related e d) :
    [entry e (seedPC e) (relCall (deltas e.layout e.pr).seed)] =
    [entry d (seedPC d) (relCall (deltas d.layout d.pr).seed)] := by
  simp only [entry,origin,seedPC,eq.base,eq.preset]

theorem Related.keyHead (eq : Related e d) :
    [entry e (keyPC e) (relCall (deltas e.layout e.pr).key)] =
    [entry d (keyPC d) (relCall (deltas d.layout d.pr).key)] := by
  simp only [entry,origin,keyPC,eq.base,eq.preset]

theorem Related.findHead (eq : Related e d) :
    [entry e (findPC e) (relCall (deltas e.layout e.pr).find)] =
    [entry d (findPC d) (relCall (deltas d.layout d.pr).find)] := by
  simp only [entry,origin,findPC,eq.base,eq.preset]

theorem Related.fallbackEq (eq : Related e d) (he : Entry m a) (data : Shared m b a) :
    fallbackLog e m a = fallbackLog d b a := by
  have ll : lapLog e = lapLog d := funext eq.lapLogEq
  unfold fallbackLog
  rw [route_agree he data.state data.epoch,
    (stateHeader he data.state).1,ll,eq.resultLogEq]
  simp only [entry,origin,pos,pc390,pc392,pc399,pc402,
      pc406,resultLog,eq.base,eq.preset]

theorem Related.lookupEq {f : Lantern.Reference.Memory} (eq : Related e d)
    (he : Entry m a) (data : Shared m b a) (_pick : Selection m f a (area e) i) :
    lookupLog e m a i = lookupLog d b a i := by
  unfold lookupLog
  rw [eq.fallbackEq he data,eq.resultLogEq]
  simp only [entry,origin,fallbackLog,pos,pc390,pc392,pc399,
      pc402,pc406,resultLog,selectLog,eq.base,eq.preset]

theorem fallbackAccessEq (he : Entry m a) (data : Shared m b a) :
    fallbackAccess m a = fallbackAccess b a := by
  unfold fallbackAccess
  rw [route_agree he data.state data.epoch,(stateHeader he data.state).1]

theorem Related.lookupAccessEq (eq : Related e d) (he : Entry m a) (data : Shared m b a) :
    lookupAccess e m a i = lookupAccess d b a i := by
  simp only [lookupAccess,selectAccess,eq.areaEq,fallbackAccessEq he data]

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
