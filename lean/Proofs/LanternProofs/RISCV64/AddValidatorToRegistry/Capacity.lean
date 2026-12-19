import LanternProofs.RISCV64.AddValidatorToRegistry.Writes
import LanternProofs.RISCV64.AddValidatorToRegistry.Previous
import LanternProofs.RISCV64.AddValidatorToRegistry.Current
import LanternProofs.RISCV64.AddValidatorToRegistry.Scores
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

def routeScoresLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoresLog e a ++ (if failed a 6 then routeSmallLog e m a else routePrevWriteLog e m a)

theorem executeScores (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e (profile a) 108 u s)
    (keep : Held e s)
    (orig : s.mem = m)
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
    (g30 : s.reg 30 = addr (a.scores))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) (pass5 : ¬failed a 5) :
    Complete e m a u s (routeScoresLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r7,r28,r29,r30⟩ := runScores ha he hf h keep orig g10 g11 g12 g13 g14 g15 g17 g5 g6 g7 g28 g29 g30
  rw [routeScoresLog]
  apply prepend p
  by_cases pass6 : failed a 6
  · simp only [ite_eq_left pass6] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.2.2) pass6
    exact executeSmall ha he h1 held b bad
  · simp only [ite_eq_right pass6] at h1 ⊢
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun _ => ⟨pass4,pass5,pass6⟩⟩
    have bk : Bank m a 0 t.mem := by rw [b];exact bankStart hs hf
    exact executePrevWrite ha he h1 held bk r10 r11 r12 r13 r14 r15 r17 r5 r6 r7 r28 r29 r30

def routeCurrentLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrentLog e a ++ (if failed a 5 then routeSmallLog e m a else routeScoresLog e m a)

theorem executeCurrent (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e (profile a) 96 u s)
    (keep : Held e s)
    (orig : s.mem = m)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) :
    Complete e m a u s (routeCurrentLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r7,r28,r29,r30⟩ := runCurrent ha he hf h keep orig g10 g11 g12 g13 g14 g15 g17 g5 g6 g7 g28 g29
  rw [routeCurrentLog]
  apply prepend p
  by_cases pass5 : failed a 5
  · simp only [ite_eq_left pass5] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.2.1) pass5
    exact executeSmall ha he h1 held b bad
  · simp only [ite_eq_right pass5] at h1 ⊢
    exact executeScores ha he hf h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r6 r7 r28 r29 r30 pass0 pass1 pass2 pass4 pass5

def routePreviousLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPreviousLog e a ++ (if failed a 4 then routeSmallLog e m a else routeCurrentLog e m a)

theorem executePrevious (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e (profile a) 84 u s)
    (keep : Held e s)
    (orig : s.mem = m)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Complete e m a u s (routePreviousLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r7,r28,r29⟩ := runPrevious ha he hf h keep orig g10 g11 g12 g13 g14 g15 g17 g5 g6 g7 g28
  rw [routePreviousLog]
  apply prepend p
  by_cases pass4 : failed a 4
  · simp only [ite_eq_left pass4] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.1) pass4
    exact executeSmall ha he h1 held b bad
  · simp only [ite_eq_right pass4] at h1 ⊢
    exact executeCurrent ha he hf h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r6 r7 r28 r29 pass0 pass1 pass2 pass4

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
