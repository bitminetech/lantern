import LanternProofs.ARM64.AddValidatorToRegistry.Return
import LanternProofs.ARM64.AddValidatorToRegistry.PrevWrite
import LanternProofs.ARM64.AddValidatorToRegistry.CurrWrite
import LanternProofs.ARM64.AddValidatorToRegistry.ScoreWrite
import LanternProofs.ARM64.AddValidatorToRegistry.BalanceWrite
import LanternProofs.ARM64.AddValidatorToRegistry.Record
import LanternProofs.ARM64.AddValidatorToRegistry.Small
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

def routeSmallLog (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  pathSmallLog e a ++ [ev e 108]

theorem executeSmall (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 107 s)
    (orig : s.mem.read8 = m)
    (bad : ¬sufficient a) :
    Complete e m a s (routeSmallLog e m a) := by
  obtain ⟨t,h1,p,b,r0⟩ := runSmall ha he h orig
  apply prepend p
  obtain ⟨f,w,o,mem,st⟩ := finish ha h1 rfl
  refine ⟨f,w,o,?_⟩
  rw [result,ite_eq_right bad,st,r0,mem]
  exact ⟨rfl,b⟩

def routeRecordLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathRecordLog e a ++ endLog e m a

theorem executeRecord (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 58 s)
    (bank : Bank m a 8 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g11 : get s 11 = addr (a.count+1)) :
    Complete e m a s (routeRecordLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3⟩ := runRecord ha he h bank g0 g1 g2 g3 g4 g5 g7 g11
  apply prepend p
  obtain ⟨f,w,o,st,succ⟩ := constructorRun he ha h1 b r0 r1 r2 r3
  refine ⟨f,w,o,?_⟩
  rw [result,ite_eq_left b.ok]
  exact ⟨st,succ⟩

def routeBalanceWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalanceWriteLog e a ++ routeRecordLog e m a

theorem executeBalanceWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 52 s)
    (bank : Bank m a 6 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g11 : get s 11 = addr (a.count+1)) :
    Complete e m a s (routeBalanceWriteLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r11⟩ := runBalanceWrite ha he h bank g0 g1 g2 g3 g4 g5 g7 g8 g11
  apply prepend p
  exact executeRecord ha he h1 b r0 r1 r2 r3 r4 r5 r7 r11

def routeScoreWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoreWriteLog e a ++ routeBalanceWriteLog e m a

theorem executeScoreWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 47 s)
    (bank : Bank m a 4 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g9 : get s 9 = addr (ph a))
    (g11 : get s 11 = addr (a.count+1))
    (g13 : get s 13 = addr (a.scores)) :
    Complete e m a s (routeScoreWriteLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r11⟩ := runScoreWrite ha he h bank g0 g1 g2 g3 g4 g5 g7 g8 g9 g11 g13
  apply prepend p
  exact executeBalanceWrite ha he h1 b r0 r1 r2 r3 r4 r5 r7 r8 r11

def routeCurrWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrWriteLog e a ++ routeScoreWriteLog e m a

theorem executeCurrWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 43 s)
    (bank : Bank m a 2 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g9 : get s 9 = addr (ph a))
    (g11 : get s 11 = addr (a.count+1))
    (g12 : get s 12 = addr (a.curr))
    (g13 : get s 13 = addr (a.scores)) :
    Complete e m a s (routeCurrWriteLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r11,r13⟩ := runCurrWrite ha he h bank g0 g1 g2 g3 g4 g5 g7 g8 g9 g11 g12 g13
  apply prepend p
  exact executeScoreWrite ha he h1 b r0 r1 r2 r3 r4 r5 r7 r8 r9 r11 r13

def routePrevWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPrevWriteLog e a ++ routeCurrWriteLog e m a

theorem executePrevWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 39 s)
    (bank : Bank m a 0 s.mem.read8)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (g9 : get s 9 = addr (ph a))
    (g10 : get s 10 = addr (a.prev))
    (g11 : get s 11 = addr (a.count+1))
    (g12 : get s 12 = addr (a.curr))
    (g13 : get s 13 = addr (a.scores)) :
    Complete e m a s (routePrevWriteLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r11,r12,r13⟩ := runPrevWrite ha he h bank g0 g1 g2 g3 g4 g5 g7 g8 g9 g10 g11 g12 g13
  apply prepend p
  exact executeCurrWrite ha he h1 b r0 r1 r2 r3 r4 r5 r7 r8 r9 r11 r12 r13

end Lantern.Proofs.ARM64.AddValidatorToRegistry
