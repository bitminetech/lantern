import LanternProofs.X86_64.AddValidatorToRegistry.Capacity
import LanternProofs.X86_64.AddValidatorToRegistry.Limit
import LanternProofs.X86_64.AddValidatorToRegistry.Validators
import LanternProofs.X86_64.AddValidatorToRegistry.Balances
import LanternProofs.X86_64.AddValidatorToRegistry.Choose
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

def routeChooseLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathChooseLog e a ++ (if failed a 3 then routeBalanceWriteLog e m a else routePreviousLog e m a)

def routeChooseData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathChooseData e a ++ (if failed a 3 then routeBalanceWriteData e m a else routePreviousData e m a)

theorem executeChoose (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 77)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Complete e m a s (routeChooseLog e m a) (routeChooseData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9⟩ := runChoose ha he h orig grdi grsi grdx grcx gr8
  rw [routeChooseLog, routeChooseData]
  apply prepend p
  by_cases pass3 : failed a 3
  · simp only [ite_eq_left pass3] at h1 ⊢
    have hf : ¬flags a := fun hk => hk pass3
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun hk => (hf hk).elim⟩
    have bk : Bank m a 6 t.mem.read := by rw [b];exact bankShort hs hf
    exact executeBalanceWrite ha he h1 bk rrdi rrsi rrdx rrcx rr8 rr9
  · simp only [ite_eq_right pass3] at h1 ⊢
    have hf : flags a := pass3
    exact executePrevious ha he hf h1 b rrdi rrsi rrdx rrcx rr8 rr9 pass0 pass1 pass2

def routeBalancesLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalancesLog e a ++ (if failed a 2 then routeSmallLog e m a else routeChooseLog e m a)

def routeBalancesData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalancesData e a ++ (if failed a 2 then routeSmallData e m a else routeChooseData e m a)

theorem executeBalances (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 50)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) :
    Complete e m a s (routeBalancesLog e m a) (routeBalancesData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8⟩ := runBalances ha he h orig grdi grsi grdx grcx gr8
  rw [routeBalancesLog, routeBalancesData]
  apply prepend p
  by_cases pass2 : failed a 2
  · simp only [ite_eq_left pass2] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.1) pass2
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass2] at h1 ⊢
    exact executeChoose ha he h1 b rrdi rrsi rrdx rrcx rr8 pass0 pass1 pass2

def routeValidatorsLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathValidatorsLog e a ++ (if failed a 1 then routeSmallLog e m a else routeBalancesLog e m a)

def routeValidatorsData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathValidatorsData e a ++ (if failed a 1 then routeSmallData e m a else routeBalancesData e m a)

theorem executeValidators (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 23)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (pass0 : ¬failed a 0) :
    Complete e m a s (routeValidatorsLog e m a) (routeValidatorsData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8⟩ := runValidators ha he h orig grdi grsi grdx grcx gr8
  rw [routeValidatorsLog, routeValidatorsData]
  apply prepend p
  by_cases pass1 : failed a 1
  · simp only [ite_eq_left pass1] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.1) pass1
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass1] at h1 ⊢
    exact executeBalances ha he h1 b rrdi rrsi rrdx rrcx rr8 pass0 pass1

def routeLimitLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathLimitLog e a ++ (if failed a 0 then routeSmallLog e m a else routeValidatorsLog e m a)

def routeLimitData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathLimitData e a ++ (if failed a 0 then routeSmallData e m a else routeValidatorsData e m a)

theorem executeLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 0)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount)) :
    Complete e m a s (routeLimitLog e m a) (routeLimitData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8⟩ := runLimit ha he h orig grdi grsi grdx grcx
  rw [routeLimitLog, routeLimitData]
  apply prepend p
  by_cases pass0 : failed a 0
  · simp only [ite_eq_left pass0] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.1) pass0
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass0] at h1 ⊢
    exact executeValidators ha he h1 b rrdi rrsi rrdx rrcx rr8 pass0

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Complete e m a e.cpu (routeLimitLog e m a) (routeLimitData e m a) := by
  exact executeLimit ha he (Ready.init ha) (funext ha.2.1.memory)
    (ha.2.1.argValues 0 (by change 0 < 4;decide))
    (ha.2.1.argValues 1 (by change 1 < 4;decide))
    (ha.2.1.argValues 2 (by change 2 < 4;decide))
    (ha.2.1.argValues 3 (by change 3 < 4;decide))

end Lantern.Proofs.X86_64.AddValidatorToRegistry
