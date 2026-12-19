import LanternProofs.X86_64.AddValidatorToRegistry.Return
import LanternProofs.X86_64.AddValidatorToRegistry.PrevWrite
import LanternProofs.X86_64.AddValidatorToRegistry.CurrWrite
import LanternProofs.X86_64.AddValidatorToRegistry.ScoreWrite
import LanternProofs.X86_64.AddValidatorToRegistry.BalanceWrite
import LanternProofs.X86_64.AddValidatorToRegistry.Record
import LanternProofs.X86_64.AddValidatorToRegistry.Small
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def routeSmallLog (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  pathSmallLog e a ++ retLog e 476

def routeSmallData (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  pathSmallData e a ++ retAcc e

theorem executeSmall (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 471)
    (orig : s.mem.read = m)
    (bad : ¬sufficient a) :
    Complete e m a s (routeSmallLog e m a) (routeSmallData e m a) := by
  obtain ⟨t,h1,p,b,rrax⟩ := runSmall ha he h orig
  apply prepend p
  obtain ⟨f,w,cl,o,mem,st,ds,cs,sp⟩ := finish ha h1 rfl
  refine ⟨f,w,cl,o,?_,ds,cs,sp⟩
  rw [result,ite_eq_right bad,st,rrax,mem]
  exact ⟨rfl,b⟩

def routeRecordLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathRecordLog e a ++ endLog e m a

def routeRecordData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathRecordData e a ++ endAccess e m a

theorem executeRecord (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 280)
    (bank : Bank m a 8 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    Complete e m a s (routeRecordLog e m a) (routeRecordData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx⟩ := runRecord ha he h bank grdi grsi grdx grcx gr8 gr9
  apply prepend p
  obtain ⟨f,w,cl,o,st,succ,ds,cs,sp⟩ := constructorRun he ha h1 b rrdi rrsi rrdx rrcx
  refine ⟨f,w,cl,o,?_,ds,cs,sp⟩
  rw [result,ite_eq_left b.ok]
  exact ⟨st,succ⟩

def routeBalanceWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalanceWriteLog e a ++ routeRecordLog e m a

def routeBalanceWriteData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalanceWriteData e a ++ routeRecordData e m a

theorem executeBalanceWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 250)
    (bank : Bank m a 6 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    Complete e m a s (routeBalanceWriteLog e m a) (routeBalanceWriteData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9⟩ := runBalanceWrite ha he h bank grdi grsi grdx grcx gr8 gr9
  apply prepend p
  exact executeRecord ha he h1 b rrdi rrsi rrdx rrcx rr8 rr9

def routeScoreWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoreWriteLog e a ++ routeBalanceWriteLog e m a

def routeScoreWriteData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoreWriteData e a ++ routeBalanceWriteData e m a

theorem executeScoreWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 223)
    (bank : Bank m a 4 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1))
    (grax : s.regs.get .rax = addr (0)) :
    Complete e m a s (routeScoreWriteLog e m a) (routeScoreWriteData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9⟩ := runScoreWrite ha he h bank grdi grsi grdx grcx gr8 gr9 grax
  apply prepend p
  exact executeBalanceWrite ha he h1 b rrdi rrsi rrdx rrcx rr8 rr9

def routeCurrWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrWriteLog e a ++ routeScoreWriteLog e m a

def routeCurrWriteData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrWriteData e a ++ routeScoreWriteData e m a

theorem executeCurrWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 200)
    (bank : Bank m a 2 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1))
    (grax : s.regs.get .rax = addr (0)) :
    Complete e m a s (routeCurrWriteLog e m a) (routeCurrWriteData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rrax⟩ := runCurrWrite ha he h bank grdi grsi grdx grcx gr8 gr9 grax
  apply prepend p
  exact executeScoreWrite ha he h1 b rrdi rrsi rrdx rrcx rr8 rr9 rrax

def routePrevWriteLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPrevWriteLog e a ++ routeCurrWriteLog e m a

def routePrevWriteData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPrevWriteData e a ++ routeCurrWriteData e m a

theorem executePrevWrite (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 175)
    (bank : Bank m a 0 s.mem.read)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1)) :
    Complete e m a s (routePrevWriteLog e m a) (routePrevWriteData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9,rrax⟩ := runPrevWrite ha he h bank grdi grsi grdx grcx gr8 gr9
  apply prepend p
  exact executeCurrWrite ha he h1 b rrdi rrsi rrdx rrcx rr8 rr9 rrax

end Lantern.Proofs.X86_64.AddValidatorToRegistry
