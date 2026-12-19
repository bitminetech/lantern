import LanternProofs.RISCV64.AddValidatorToRegistry.Capacity
import LanternProofs.RISCV64.AddValidatorToRegistry.Limit
import LanternProofs.RISCV64.AddValidatorToRegistry.Validators
import LanternProofs.RISCV64.AddValidatorToRegistry.Balances
import LanternProofs.RISCV64.AddValidatorToRegistry.Choose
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

def routeChooseLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathChooseLog e a ++ (if failed a 3 then routeBalanceWriteLog e m a else routePreviousLog e m a)

theorem executeChoose (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 72 u s)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Complete e m a u s (routeChooseLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r7,r28⟩ := runChoose ha he h keep orig g10 g11 g12 g13 g14 g15 g17 g5 g6 g7
  rw [routeChooseLog]
  apply prepend p
  by_cases pass3 : failed a 3
  · simp only [ite_eq_left pass3] at h1 ⊢
    have hf : ¬flags a := fun hk => hk pass3
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun hk => (hf hk).elim⟩
    have bk : Bank m a 6 t.mem := by rw [b];exact bankShort hs hf
    exact executeBalanceWrite ha he h1 held bk r10 r11 r12 r13 r14 r15 r17 r5 r28
  · simp only [ite_eq_right pass3] at h1 ⊢
    have hf : flags a := pass3
    exact executePrevious ha he hf h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r6 r7 r28 pass0 pass1 pass2

def routeBalancesLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathBalancesLog e a ++ (if failed a 2 then routeSmallLog e m a else routeChooseLog e m a)

theorem executeBalances (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 44 u s)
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
    (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) :
    Complete e m a u s (routeBalancesLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5,r6,r7⟩ := runBalances ha he h keep orig g10 g11 g12 g13 g14 g15 g17 g5
  rw [routeBalancesLog]
  apply prepend p
  by_cases pass2 : failed a 2
  · simp only [ite_eq_left pass2] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.2.1) pass2
    exact executeSmall ha he h1 held b bad
  · simp only [ite_eq_right pass2] at h1 ⊢
    exact executeChoose ha he h1 held b r10 r11 r12 r13 r14 r15 r17 r5 r6 r7 pass0 pass1 pass2

def routeValidatorsLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathValidatorsLog e a ++ (if failed a 1 then routeSmallLog e m a else routeBalancesLog e m a)

theorem executeValidators (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 24 u s)
    (keep : Held e s)
    (orig : s.mem = m)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount))
    (g14 : s.reg 14 = addr (vh a))
    (g15 : s.reg 15 = addr (a.count))
    (pass0 : ¬failed a 0) :
    Complete e m a u s (routeValidatorsLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15,r17,r5⟩ := runValidators ha he h keep orig g10 g11 g12 g13 g14 g15
  rw [routeValidatorsLog]
  apply prepend p
  by_cases pass1 : failed a 1
  · simp only [ite_eq_left pass1] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.2.1) pass1
    exact executeSmall ha he h1 held b bad
  · simp only [ite_eq_right pass1] at h1 ⊢
    exact executeBalances ha he h1 held b r10 r11 r12 r13 r14 r15 r17 r5 pass0 pass1

def routeLimitLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pathLimitLog e a ++ (if failed a 0 then routeSmallLog e m a else routeValidatorsLog e m a)

theorem executeLimit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e (profile a) 0 u s)
    (keep : Held e s)
    (orig : s.mem = m)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.credentials))
    (g13 : s.reg 13 = addr (a.amount)) :
    Complete e m a u s (routeLimitLog e m a) := by
  obtain ⟨v,t,h1,p,held,b,r10,r11,r12,r13,r14,r15⟩ := runLimit ha he h keep orig g10 g11 g12 g13
  rw [routeLimitLog]
  apply prepend p
  by_cases pass0 : failed a 0
  · simp only [ite_eq_left pass0] at h1 ⊢
    have bad : ¬sufficient a := fun hs => ((fitIff he).mp hs |>.1) pass0
    exact executeSmall ha he h1 held b bad
  · simp only [ite_eq_right pass0] at h1 ⊢
    exact executeValidators ha he h1 held b r10 r11 r12 r13 r14 r15 pass0

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Complete e m a e.sail e.cpu (routeLimitLog e m a) := by
  exact executeLimit ha he (Ready.initial ha) (fun _ _ _ => rfl) (funext ha.2.memory)
    (ha.2.argRegs 0 (by change 0 < 4;decide))
    (ha.2.argRegs 1 (by change 1 < 4;decide))
    (ha.2.argRegs 2 (by change 2 < 4;decide))
    (ha.2.argRegs 3 (by change 3 < 4;decide))

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
