import LanternProofs.X86_64.AddValidatorToRegistry.Writes
import LanternProofs.X86_64.AddValidatorToRegistry.Previous
import LanternProofs.X86_64.AddValidatorToRegistry.Current
import LanternProofs.X86_64.AddValidatorToRegistry.Scores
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

def routeScoresLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoresLog e a ++ (if failed a 6 then routeSmallLog e m a else routePrevWriteLog e m a)

def routeScoresData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoresData e a ++ (if failed a 6 then routeSmallData e m a else routePrevWriteData e m a)

theorem executeScores (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e a s 144)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) (pass5 : ¬failed a 5) :
    Complete e m a s (routeScoresLog e m a) (routeScoresData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9⟩ := runScores ha he hf h orig grdi grsi grdx grcx gr8 gr9
  rw [routeScoresLog, routeScoresData]
  apply prepend p
  by_cases pass6 : failed a 6
  · simp only [ite_eq_left pass6] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.2.2) pass6
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass6] at h1 ⊢
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun _ => ⟨pass4,pass5,pass6⟩⟩
    have bk : Bank m a 0 t.mem.read := by rw [b];exact bankStart hs hf
    exact executePrevWrite ha he h1 bk rrdi rrsi rrdx rrcx rr8 rr9

def routeCurrentLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrentLog e a ++ (if failed a 5 then routeSmallLog e m a else routeScoresLog e m a)

def routeCurrentData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrentData e a ++ (if failed a 5 then routeSmallData e m a else routeScoresData e m a)

theorem executeCurrent (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e a s 121)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) :
    Complete e m a s (routeCurrentLog e m a) (routeCurrentData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9⟩ := runCurrent ha he hf h orig grdi grsi grdx grcx gr8 gr9
  rw [routeCurrentLog, routeCurrentData]
  apply prepend p
  by_cases pass5 : failed a 5
  · simp only [ite_eq_left pass5] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.2.1) pass5
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass5] at h1 ⊢
    exact executeScores ha he hf h1 b rrdi rrsi rrdx rrcx rr8 rr9 pass0 pass1 pass2 pass4 pass5

def routePreviousLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPreviousLog e a ++ (if failed a 4 then routeSmallLog e m a else routeCurrentLog e m a)

def routePreviousData (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPreviousData e a ++ (if failed a 4 then routeSmallData e m a else routeCurrentData e m a)

theorem executePrevious (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e a s 98)
    (orig : s.mem.read = m)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.key))
    (grdx : s.regs.get .rdx = addr (a.credentials))
    (grcx : s.regs.get .rcx = addr (a.amount))
    (gr8 : s.regs.get .r8 = addr (a.count))
    (gr9 : s.regs.get .r9 = addr (a.count+1))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Complete e m a s (routePreviousLog e m a) (routePreviousData e m a) := by
  obtain ⟨t,h1,p,b,rrdi,rrsi,rrdx,rrcx,rr8,rr9⟩ := runPrevious ha he hf h orig grdi grsi grdx grcx gr8 gr9
  rw [routePreviousLog, routePreviousData]
  apply prepend p
  by_cases pass4 : failed a 4
  · simp only [ite_eq_left pass4] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.1) pass4
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass4] at h1 ⊢
    exact executeCurrent ha he hf h1 b rrdi rrsi rrdx rrcx rr8 rr9 pass0 pass1 pass2 pass4

end Lantern.Proofs.X86_64.AddValidatorToRegistry
