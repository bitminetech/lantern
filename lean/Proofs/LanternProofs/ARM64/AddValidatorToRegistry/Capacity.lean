import LanternProofs.ARM64.AddValidatorToRegistry.Writes
import LanternProofs.ARM64.AddValidatorToRegistry.Previous
import LanternProofs.ARM64.AddValidatorToRegistry.Current
import LanternProofs.ARM64.AddValidatorToRegistry.Scores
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

def routeScoresLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathScoresLog e a ++ (if failed a 6 then routeSmallLog e m a else routePrevWriteLog e m a)

theorem executeScores (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e 31 s)
    (orig : s.mem.read8 = m)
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
    (g13 : get s 13 = addr (a.scores))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) (pass5 : ¬failed a 5) :
    Complete e m a s (routeScoresLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r10,r11,r12,r13⟩ := runScores ha he hf h orig g0 g1 g2 g3 g4 g5 g7 g8 g9 g10 g11 g12 g13
  rw [routeScoresLog]
  apply prepend p
  by_cases pass6 : failed a 6
  · simp only [ite_eq_left pass6] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.2.2) pass6
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass6] at h1 ⊢
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun _ => ⟨pass4,pass5,pass6⟩⟩
    have bk : Bank m a 0 t.mem.read8 := by rw [b];exact bankStart hs hf
    exact executePrevWrite ha he h1 bk r0 r1 r2 r3 r4 r5 r7 r8 r9 r10 r11 r12 r13

def routeCurrentLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathCurrentLog e a ++ (if failed a 5 then routeSmallLog e m a else routeScoresLog e m a)

theorem executeCurrent (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e 27 s)
    (orig : s.mem.read8 = m)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) :
    Complete e m a s (routeCurrentLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r10,r11,r12,r13⟩ := runCurrent ha he hf h orig g0 g1 g2 g3 g4 g5 g7 g8 g9 g10 g11 g12
  rw [routeCurrentLog]
  apply prepend p
  by_cases pass5 : failed a 5
  · simp only [ite_eq_left pass5] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.2.1) pass5
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass5] at h1 ⊢
    exact executeScores ha he hf h1 b r0 r1 r2 r3 r4 r5 r7 r8 r9 r10 r11 r12 r13 pass0 pass1 pass2 pass4 pass5

def routePreviousLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathPreviousLog e a ++ (if failed a 4 then routeSmallLog e m a else routeCurrentLog e m a)

theorem executePrevious (ha : admitted e m a) (he : Entry m a)
    (hf : flags a)
    (h : Ready e 23 s)
    (orig : s.mem.read8 = m)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Complete e m a s (routePreviousLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r10,r11,r12⟩ := runPrevious ha he hf h orig g0 g1 g2 g3 g4 g5 g7 g8 g9 g10 g11
  rw [routePreviousLog]
  apply prepend p
  by_cases pass4 : failed a 4
  · simp only [ite_eq_left pass4] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.2 hf |>.1) pass4
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass4] at h1 ⊢
    exact executeCurrent ha he hf h1 b r0 r1 r2 r3 r4 r5 r7 r8 r9 r10 r11 r12 pass0 pass1 pass2 pass4

end Lantern.Proofs.ARM64.AddValidatorToRegistry
