import LanternProofs.X86_64.AddValidatorToRegistry.Safe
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

theorem boundSmall (ha : admitted e m a) (_he : Entry m a) :
    All e a (routeSmallData e m a) ∧ (routeSmallLog e m a).length ≤ 2 := by
  refine ⟨?_,by exact Nat.le_refl 2⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp (show d ∈ retAcc e from hd)
  exact retSafe ha

theorem boundRecord (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    All e a (routeRecordData e m a) ∧ (routeRecordLog e m a).length ≤ 53 := by
  have ok := okRecord ha he
  have sz : (pathRecordLog e a).length = 8 := rfl
  rw [routeRecordLog, routeRecordData,List.length_append,sz]
  have sz1 : (endLog e m a).length ≤ 40 := (lantern_get_validator_from_deposit.short (enter e e.cpu a) m a.deposit).1
  exact ⟨ok.app (safeEnd ha he hs),by omega⟩

theorem boundBalanceWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    All e a (routeBalanceWriteData e m a) ∧ (routeBalanceWriteLog e m a).length ≤ 60 := by
  have ok := okBalanceWrite ha he hs
  have sz : (pathBalanceWriteLog e a).length = 7 := rfl
  rw [routeBalanceWriteLog, routeBalanceWriteData,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundRecord ha he hs
  exact ⟨ok.app s1,by omega⟩

theorem boundScoreWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    All e a (routeScoreWriteData e m a) ∧ (routeScoreWriteLog e m a).length ≤ 66 := by
  have ok := okScoreWrite ha he hs hf
  have sz : (pathScoreWriteLog e a).length = 6 := rfl
  rw [routeScoreWriteLog, routeScoreWriteData,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundBalanceWrite ha he hs
  exact ⟨ok.app s1,by omega⟩

theorem boundCurrWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    All e a (routeCurrWriteData e m a) ∧ (routeCurrWriteLog e m a).length ≤ 71 := by
  have ok := okCurrWrite ha he hs hf
  have sz : (pathCurrWriteLog e a).length = 5 := rfl
  rw [routeCurrWriteLog, routeCurrWriteData,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundScoreWrite ha he hs hf
  exact ⟨ok.app s1,by omega⟩

theorem boundPrevWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    All e a (routePrevWriteData e m a) ∧ (routePrevWriteLog e m a).length ≤ 77 := by
  have ok := okPrevWrite ha he hs hf
  have sz : (pathPrevWriteLog e a).length = 6 := rfl
  rw [routePrevWriteLog, routePrevWriteData,List.length_append,sz]
  obtain ⟨s1,n1⟩ := boundCurrWrite ha he hs hf
  exact ⟨ok.app s1,by omega⟩

theorem boundScores (ha : admitted e m a) (he : Entry m a) (hf : flags a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) (pass5 : ¬failed a 5) :
    All e a (routeScoresData e m a) ∧ (routeScoresLog e m a).length ≤ 84 := by
  have ok := okScores ha he hf
  have sz : (pathScoresLog e a).length = 7 := rfl
  rw [routeScoresLog, routeScoresData,List.length_append,sz]
  by_cases pass6 : failed a 6
  · simp only [ite_eq_left pass6]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass6]
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun _ => ⟨pass4,pass5,pass6⟩⟩
    obtain ⟨s1,n1⟩ := boundPrevWrite ha he hs hf
    exact ⟨ok.app s1,by omega⟩

theorem boundCurrent (ha : admitted e m a) (he : Entry m a) (hf : flags a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) (pass4 : ¬failed a 4) :
    All e a (routeCurrentData e m a) ∧ (routeCurrentLog e m a).length ≤ 88 := by
  have ok := okCurrent ha he hf
  have sz : (pathCurrentLog e a).length = 4 := rfl
  rw [routeCurrentLog, routeCurrentData,List.length_append,sz]
  by_cases pass5 : failed a 5
  · simp only [ite_eq_left pass5]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass5]
    obtain ⟨s1,n1⟩ := boundScores ha he hf pass0 pass1 pass2 pass4 pass5
    exact ⟨ok.app s1,by omega⟩

theorem boundPrevious (ha : admitted e m a) (he : Entry m a) (hf : flags a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    All e a (routePreviousData e m a) ∧ (routePreviousLog e m a).length ≤ 92 := by
  have ok := okPrevious ha he hf
  have sz : (pathPreviousLog e a).length = 4 := rfl
  rw [routePreviousLog, routePreviousData,List.length_append,sz]
  by_cases pass4 : failed a 4
  · simp only [ite_eq_left pass4]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass4]
    obtain ⟨s1,n1⟩ := boundCurrent ha he hf pass0 pass1 pass2 pass4
    exact ⟨ok.app s1,by omega⟩

theorem boundChoose (ha : admitted e m a) (he : Entry m a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) (pass2 : ¬failed a 2) :
    All e a (routeChooseData e m a) ∧ (routeChooseLog e m a).length ≤ 97 := by
  have ok := okChoose ha he
  have sz : (pathChooseLog e a).length = 5 := rfl
  rw [routeChooseLog, routeChooseData,List.length_append,sz]
  by_cases pass3 : failed a 3
  · simp only [ite_eq_left pass3]
    have hs := (fitIff he).mpr ⟨pass0,pass1,pass2,fun hk => (hk pass3).elim⟩
    obtain ⟨s1,n1⟩ := boundBalanceWrite ha he hs
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass3]
    have hf : flags a := pass3
    obtain ⟨s1,n1⟩ := boundPrevious ha he hf pass0 pass1 pass2
    exact ⟨ok.app s1,by omega⟩

theorem boundBalances (ha : admitted e m a) (he : Entry m a) (pass0 : ¬failed a 0) (pass1 : ¬failed a 1) :
    All e a (routeBalancesData e m a) ∧ (routeBalancesLog e m a).length ≤ 102 := by
  have ok := okBalances ha he
  have sz : (pathBalancesLog e a).length = 5 := rfl
  rw [routeBalancesLog, routeBalancesData,List.length_append,sz]
  by_cases pass2 : failed a 2
  · simp only [ite_eq_left pass2]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass2]
    obtain ⟨s1,n1⟩ := boundChoose ha he pass0 pass1 pass2
    exact ⟨ok.app s1,by omega⟩

theorem boundValidators (ha : admitted e m a) (he : Entry m a) (pass0 : ¬failed a 0) :
    All e a (routeValidatorsData e m a) ∧ (routeValidatorsLog e m a).length ≤ 107 := by
  have ok := okValidators ha he
  have sz : (pathValidatorsLog e a).length = 5 := rfl
  rw [routeValidatorsLog, routeValidatorsData,List.length_append,sz]
  by_cases pass1 : failed a 1
  · simp only [ite_eq_left pass1]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass1]
    obtain ⟨s1,n1⟩ := boundBalances ha he pass0 pass1
    exact ⟨ok.app s1,by omega⟩

theorem boundLimit (ha : admitted e m a) (he : Entry m a) :
    All e a (routeLimitData e m a) ∧ (routeLimitLog e m a).length ≤ 112 := by
  have ok := okLimit ha he
  have sz : (pathLimitLog e a).length = 5 := rfl
  rw [routeLimitLog, routeLimitData,List.length_append,sz]
  by_cases pass0 : failed a 0
  · simp only [ite_eq_left pass0]
    obtain ⟨s1,n1⟩ := boundSmall ha he
    exact ⟨ok.app s1,by omega⟩
  · simp only [ite_eq_right pass0]
    obtain ⟨s1,n1⟩ := boundValidators ha he pass0
    exact ⟨ok.app s1,by omega⟩

end Lantern.Proofs.X86_64.AddValidatorToRegistry
