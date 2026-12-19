import LanternProofs.RISCV64.AddValidatorToRegistry.Return
import LanternProofs.RISCV64.AddValidatorToRegistry.PrevWrite
import LanternProofs.RISCV64.AddValidatorToRegistry.CurrWrite
import LanternProofs.RISCV64.AddValidatorToRegistry.ScoreWrite
import LanternProofs.RISCV64.AddValidatorToRegistry.BalanceWrite
import LanternProofs.RISCV64.AddValidatorToRegistry.Record
import LanternProofs.RISCV64.AddValidatorToRegistry.Small
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Basic

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

def routeSmallLog (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  pathSmallLog e a ++ [quiet e 420]

theorem executeSmall (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 416 u s)
    (keep : Held e s)
    (orig : s.mem = m)
    (bad : ¬sufficient a) :
    Complete e m a u s (routeSmallLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10⟩ := runSmall ha he h keep orig
  apply prepend p
  obtain ⟨f,w,o,sys,mem,st⟩ := finish ha h1 held rfl
  refine ⟨f,w,o,sys,?_⟩
  rw [result,ite_eq_right bad,st,r10,mem]
  exact ⟨rfl,b⟩

def routeRecordLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathRecordLog e a ++ endLog e m a

theorem executeRecord (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 212 u s)
    (keep : Held e s)
    (bank : Bank m a 8 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g28 : s.reg 28 = addr (a.count+1)) :
    Complete e m a u s (routeRecordLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13⟩ := runRecord ha he h keep bank g10 g11 g12 g13 g14 g15 g17 g28
  apply prepend p
  obtain ⟨f,w,o,sys,st,succ⟩ := constructorRun he ha h1 held b r10 r11 r12 r13
  refine ⟨f,w,o,sys,?_⟩
  rw [result,ite_eq_left b.ok]
  exact ⟨st,succ⟩

def routeBalanceWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalanceWriteLog e a ++ routeRecordLog e m a

theorem executeBalanceWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 188 u s)
    (keep : Held e s)
    (bank : Bank m a 6 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g28 : s.reg 28 = addr (a.count+1)) :
    Complete e m a u s (routeBalanceWriteLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r28⟩ := runBalanceWrite ha he h keep bank g10 g11 g12 g13 g14 g15 g17 g5 g28
  apply prepend p
  exact executeRecord ha he h1 held b r10 r11 r12 r13 r14 r15 r17 r28

def routeScoreWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoreWriteLog e a ++ routeBalanceWriteLog e m a

theorem executeScoreWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 168 u s)
    (keep : Held e s)
    (bank : Bank m a 4 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g6 : s.reg 6 = addr (ph a))
    (g28 : s.reg 28 = addr (a.count+1))
    (g30 : s.reg 30 = addr (a.scores)) :
    Complete e m a u s (routeScoreWriteLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r28⟩ := runScoreWrite ha he h keep bank g10 g11 g12 g13 g14 g15 g17 g5 g6 g28 g30
  apply prepend p
  exact executeBalanceWrite ha he h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r28

def routeCurrWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrWriteLog e a ++ routeScoreWriteLog e m a

theorem executeCurrWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 152 u s)
    (keep : Held e s)
    (bank : Bank m a 2 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g6 : s.reg 6 = addr (ph a))
    (g28 : s.reg 28 = addr (a.count+1))
    (g29 : s.reg 29 = addr (a.curr))
    (g30 : s.reg 30 = addr (a.scores)) :
    Complete e m a u s (routeCurrWriteLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r28,r30⟩ := runCurrWrite ha he h keep bank g10 g11 g12 g13 g14 g15 g17 g5 g6 g28 g29 g30
  apply prepend p
  exact executeScoreWrite ha he h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r6 r28 r30

def routePrevWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPrevWriteLog e a ++ routeCurrWriteLog e m a

theorem executePrevWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 136 u s)
    (keep : Held e s)
    (bank : Bank m a 0 s.mem)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (g17 : s.reg 17 = addr (a.val))
    (g5 : s.reg 5 = addr (a.bal))
    (g6 : s.reg 6 = addr (ph a))
    (g7 : s.reg 7 = addr (a.prev))
    (g28 : s.reg 28 = addr (a.count+1))
    (g29 : s.reg 29 = addr (a.curr))
    (g30 : s.reg 30 = addr (a.scores)) :
    Complete e m a u s (routePrevWriteLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r28,r29,r30⟩ := runPrevWrite ha he h keep bank g10 g11 g12 g13 g14 g15 g17 g5 g6 g7 g28 g29 g30
  apply prepend p
  exact executeCurrWrite ha he h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r6 r28 r29 r30

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
