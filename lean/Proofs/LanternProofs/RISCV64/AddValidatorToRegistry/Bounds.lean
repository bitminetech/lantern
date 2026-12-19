import LanternProofs.RISCV64.AddValidatorToRegistry.Safe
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

theorem boundSmall (ha : admitted e m a) (he : Entry m a) :
    Safe e a (routeSmallLog e m a) ∧ (routeSmallLog e m a).length ≤ 2 := by
  refine ⟨?_,by exact Nat.le_refl 2⟩
  apply (okSmall ha he).join
  apply localSafe ha
  · simp [quiet,row,atSP]
  · simp [quiet,row,atSP]
  · simp [quiet,row,atSP,calls]

theorem boundRecord (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    Safe e a (routeRecordLog e m a) ∧ (routeRecordLog e m a).length ≤ 59 := by
  have ok := okRecord ha he
  have sz : (pathRecordLog e a).length = 8 := rfl
  rw [routeRecordLog,List.length_append,sz]
  have sz1 : (endLog e m a).length ≤ 43 := (lantern_get_validator_from_deposit.safety (enter e e.sail e.cpu a) m a.deposit (constructorEntry he hs m)).steps
  exact ⟨ok.join (safeEnd ha he hs),by omega⟩

theorem boundBalanceWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    Safe e a (routeBalanceWriteLog e m a) ∧ (routeBalanceWriteLog e m a).length ≤ 65 := by
  have ok := okBalanceWrite ha he hs
  have sz : (pathBalanceWriteLog e a).length = 6 := rfl
  rw [routeBalanceWriteLog,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundRecord ha he hs
  exact ⟨ok.join s1,by omega⟩

theorem boundScoreWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    Safe e a (routeScoreWriteLog e m a) ∧ (routeScoreWriteLog e m a).length ≤ 70 := by
  have ok := okScoreWrite ha he hs hf
  have sz : (pathScoreWriteLog e a).length = 5 := rfl
  rw [routeScoreWriteLog,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundBalanceWrite ha he hs
  exact ⟨ok.join s1,by omega⟩

theorem boundCurrWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    Safe e a (routeCurrWriteLog e m a) ∧ (routeCurrWriteLog e m a).length ≤ 74 := by
  have ok := okCurrWrite ha he hs hf
  have sz : (pathCurrWriteLog e a).length = 4 := rfl
  rw [routeCurrWriteLog,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundScoreWrite ha he hs hf
  exact ⟨ok.join s1,by omega⟩

theorem boundPrevWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    Safe e a (routePrevWriteLog e m a) ∧ (routePrevWriteLog e m a).length ≤ 78 := by
  have ok := okPrevWrite ha he hs hf
  have sz : (pathPrevWriteLog e a).length = 4 := rfl
  rw [routePrevWriteLog,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundCurrWrite ha he hs hf
  exact ⟨ok.join s1,by omega⟩

theorem boundScores (ha : admitted e m a) (he : Entry m a) (hf : flags a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) (pass5 : ¬failed a 5) :
    Safe e a (routeScoresLog e m a) ∧ (routeScoresLog e m a).length ≤ 85 := by
  have ok := okScores ha he hf
  have sz : (pathScoresLog e a).length = 7 := rfl
  rw [routeScoresLog,List.length_append,sz]
  by_cases pass6 : failed a 6
  · simp only [ite_eq_left pass6]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass6]
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun _ => ⟨pass4,pass5,pass6⟩⟩
    obtain ⟨s1,n1⟩ := boundPrevWrite ha he hs hf
    exact ⟨ok.join s1,by omega⟩

theorem boundCurrent (ha : admitted e m a) (he : Entry m a) (hf : flags a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) :
    Safe e a (routeCurrentLog e m a) ∧ (routeCurrentLog e m a).length ≤ 88 := by
  have ok := okCurrent ha he hf
  have sz : (pathCurrentLog e a).length = 3 := rfl
  rw [routeCurrentLog,List.length_append,sz]
  by_cases pass5 : failed a 5
  · simp only [ite_eq_left pass5]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass5]
    obtain ⟨s1,n1⟩ := boundScores ha he hf pass0 pass1 pass2 pass4 pass5
    exact ⟨ok.join s1,by omega⟩

theorem boundPrevious (ha : admitted e m a) (he : Entry m a) (hf : flags a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Safe e a (routePreviousLog e m a) ∧ (routePreviousLog e m a).length ≤ 91 := by
  have ok := okPrevious ha he hf
  have sz : (pathPreviousLog e a).length = 3 := rfl
  rw [routePreviousLog,List.length_append,sz]
  by_cases pass4 : failed a 4
  · simp only [ite_eq_left pass4]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass4]
    obtain ⟨s1,n1⟩ := boundCurrent ha he hf pass0 pass1 pass2 pass4
    exact ⟨ok.join s1,by omega⟩

theorem boundChoose (ha : admitted e m a) (he : Entry m a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    Safe e a (routeChooseLog e m a) ∧ (routeChooseLog e m a).length ≤ 94 := by
  have ok := okChoose ha he
  have sz : (pathChooseLog e a).length = 3 := rfl
  rw [routeChooseLog,List.length_append,sz]
  by_cases pass3 : failed a 3
  · simp only [ite_eq_left pass3]
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun hk => (hk pass3).elim⟩
    obtain ⟨s1,n1⟩ := boundBalanceWrite ha he hs
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass3]
    have hf : flags a := pass3
    obtain ⟨s1,n1⟩ := boundPrevious ha he hf pass0 pass1 pass2
    exact ⟨ok.join s1,by omega⟩

theorem boundBalances (ha : admitted e m a) (he : Entry m a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) :
    Safe e a (routeBalancesLog e m a) ∧ (routeBalancesLog e m a).length ≤ 101 := by
  have ok := okBalances ha he
  have sz : (pathBalancesLog e a).length = 7 := rfl
  rw [routeBalancesLog,List.length_append,sz]
  by_cases pass2 : failed a 2
  · simp only [ite_eq_left pass2]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass2]
    obtain ⟨s1,n1⟩ := boundChoose ha he pass0 pass1 pass2
    exact ⟨ok.join s1,by omega⟩

theorem boundValidators (ha : admitted e m a) (he : Entry m a) (pass0 : ¬failed a 0) :
    Safe e a (routeValidatorsLog e m a) ∧ (routeValidatorsLog e m a).length ≤ 106 := by
  have ok := okValidators ha he
  have sz : (pathValidatorsLog e a).length = 5 := rfl
  rw [routeValidatorsLog,List.length_append,sz]
  by_cases pass1 : failed a 1
  · simp only [ite_eq_left pass1]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass1]
    obtain ⟨s1,n1⟩ := boundBalances ha he pass0 pass1
    exact ⟨ok.join s1,by omega⟩

theorem boundLimit (ha : admitted e m a) (he : Entry m a) :
    Safe e a (routeLimitLog e m a) ∧ (routeLimitLog e m a).length ≤ 112 := by
  have ok := okLimit ha he
  have sz : (pathLimitLog e a).length = 6 := rfl
  rw [routeLimitLog,List.length_append,sz]
  by_cases pass0 : failed a 0
  · simp only [ite_eq_left pass0]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.join s1,by omega⟩
  · simp only [ite_eq_right pass0]
    obtain ⟨s1,n1⟩ := boundValidators ha he pass0
    exact ⟨ok.join s1,by omega⟩

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
