import LanternProofs.ARM64.AddValidatorToRegistry.Capacity
import LanternProofs.ARM64.AddValidatorToRegistry.Limit
import LanternProofs.ARM64.AddValidatorToRegistry.Validators
import LanternProofs.ARM64.AddValidatorToRegistry.Balances
import LanternProofs.ARM64.AddValidatorToRegistry.Choose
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

def routeChooseLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathChooseLog e a ++ (if failed a 3 then routeBalanceWriteLog e m a else routePreviousLog e m a)

theorem executeChoose (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 20 s)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Complete e m a s (routeChooseLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r10,r11⟩ := runChoose ha he h orig g0 g1 g2 g3 g4 g5 g7 g8 g9 g10
  rw [routeChooseLog]
  apply prepend p
  by_cases pass3 : failed a 3
  · simp only [ite_eq_left pass3] at h1 ⊢
    have hf : ¬flags a := fun hk => hk pass3
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun hk => (hf hk).elim⟩
    have bk : Bank m a 6 t.mem.read8 := by rw [b];exact bankShort hs hf
    exact executeBalanceWrite ha he h1 bk r0 r1 r2 r3 r4 r5 r7 r8 r11
  · simp only [ite_eq_right pass3] at h1 ⊢
    have hf : flags a := pass3
    exact executePrevious ha he hf h1 b r0 r1 r2 r3 r4 r5 r7 r8 r9 r10 r11 pass0 pass1 pass2

def routeBalancesLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalancesLog e a ++ (if failed a 2 then routeSmallLog e m a else routeChooseLog e m a)

theorem executeBalances (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 12 s)
    (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (g7 : get s 7 = addr (a.val))
    (g8 : get s 8 = addr (a.bal))
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) :
    Complete e m a s (routeBalancesLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8,r9,r10⟩ := runBalances ha he h orig g0 g1 g2 g3 g4 g5 g7 g8
  rw [routeBalancesLog]
  apply prepend p
  by_cases pass2 : failed a 2
  · simp only [ite_eq_left pass2] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.1) pass2
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass2] at h1 ⊢
    exact executeChoose ha he h1 b r0 r1 r2 r3 r4 r5 r7 r8 r9 r10 pass0 pass1 pass2

def routeValidatorsLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathValidatorsLog e a ++ (if failed a 1 then routeSmallLog e m a else routeBalancesLog e m a)

theorem executeValidators (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 6 s)
    (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount))
    (g4 : get s 4 = addr (vh a))
    (g5 : get s 5 = addr (a.count))
    (pass0 : ¬failed a 0) :
    Complete e m a s (routeValidatorsLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5,r7,r8⟩ := runValidators ha he h orig g0 g1 g2 g3 g4 g5
  rw [routeValidatorsLog]
  apply prepend p
  by_cases pass1 : failed a 1
  · simp only [ite_eq_left pass1] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.1) pass1
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass1] at h1 ⊢
    exact executeBalances ha he h1 b r0 r1 r2 r3 r4 r5 r7 r8 pass0 pass1

def routeLimitLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathLimitLog e a ++ (if failed a 0 then routeSmallLog e m a else routeValidatorsLog e m a)

theorem executeLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 0 s)
    (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.key))
    (g2 : get s 2 = addr (a.credentials))
    (g3 : get s 3 = addr (a.amount)) :
    Complete e m a s (routeLimitLog e m a) := by
  obtain ⟨t,h1,p,b,r0,r1,r2,r3,r4,r5⟩ := runLimit ha he h orig g0 g1 g2 g3
  rw [routeLimitLog]
  apply prepend p
  by_cases pass0 : failed a 0
  · simp only [ite_eq_left pass0] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.1) pass0
    exact executeSmall ha he h1 b bad
  · simp only [ite_eq_right pass0] at h1 ⊢
    exact executeValidators ha he h1 b r0 r1 r2 r3 r4 r5 pass0

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Complete e m a e.state (routeLimitLog e m a) := by
  exact executeLimit ha he (ready0 ha) (funext ha.2.memory)
    (ha.2.argRegs 0 (by change 0 < 4;decide))
    (ha.2.argRegs 1 (by change 1 < 4;decide))
    (ha.2.argRegs 2 (by change 2 < 4;decide))
    (ha.2.argRegs 3 (by change 3 < 4;decide))

end Lantern.Proofs.ARM64.AddValidatorToRegistry
