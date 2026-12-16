import LanternProofs.RISCV64.ValidatorReward.Execute

noncomputable section
namespace Lantern.Proofs.RISCV64.ValidatorReward

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.GetBaseReward

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option maxRecDepth 120000
set_option linter.unusedSimpArgs false

open _root_.Lantern.Proofs.RISCV64.BaseReward (access0_of_mod2_local sail_update_even retire_store_8_expanded signExtend_auipc_shift
  read64Mem_congr read64Mem_store64Mem apart_of_not_both_within apart_zero_of_mod8 addr_add_nat pc_step
  cpuPut_reg_ne cpuPut_reg_eq lp64d_preserved_ne mask1_eq_of_even canReadSpan_of ramWindow_of_canRead8
  byteIn Saved)
open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall SailDWalk iAuipc iJalr)
variable {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}


def off36 (l : Site) : Nat := (if l.k then 36 else 24)
abbrev i36 (_l : Site) : instruction := op6502
theorem at36 (l : Site) : At l (off36 l) 2 (i36 l) := by
  unfold At Site.width Site.byte off36 i36
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_24 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 24) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_24 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 24) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_36 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 36) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_36 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 36) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off38 (l : Site) : Nat := (if l.k then 38 else 26)
abbrev i38 (_l : Site) : instruction := op65a2
theorem at38 (l : Site) : At l (off38 l) 2 (i38 l) := by
  unfold At Site.width Site.byte off38 i38
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_26 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 26) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_26 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 26) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_38 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 38) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_38 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 38) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off40 (l : Site) : Nat := (if l.k then 40 else 28)
abbrev i40 (_l : Site) : instruction := op618c
theorem at40 (l : Site) : At l (off40 l) 2 (i40 l) := by
  unfold At Site.width Site.byte off40 i40
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_28 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 28) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_28 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 28) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_40 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 40) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_40 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 40) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off42 (l : Site) : Nat := (if l.k then 42 else 30)
abbrev i42 (l : Site) : instruction := (if l.preset = .mainnet then op000808b7 else op6885)
theorem at42 (l : Site) : At l (off42 l) (if l.preset = .mainnet then 4 else 2) (i42 l) := by
  unfold At Site.width Site.byte off42 i42
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_30 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 30) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_30 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 30) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_42 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 42) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_42 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 42) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off46 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 46 else 44) else (if l.preset = .mainnet then 34 else 32))
abbrev i46 (_l : Site) : instruction := op13088893
theorem at46 (l : Site) : At l (off46 l) 4 (i46 l) := by
  unfold At Site.width Site.byte off46 i46
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_34 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 34) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_32 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 32) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_46 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 46) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_44 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 44) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off50 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 50 else 48) else (if l.preset = .mainnet then 38 else 36))
abbrev i50 (_l : Site) : instruction := op98aa
theorem at50 (l : Site) : At l (off50 l) 2 (i50 l) := by
  unfold At Site.width Site.byte off50 i50
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_38 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 38) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_36 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 36) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_50 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 50) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_48 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 48) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off52 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 52 else 50) else (if l.preset = .mainnet then 40 else 38))
abbrev i52 (_l : Site) : instruction := op0008b303
theorem at52 (l : Site) : At l (off52 l) 4 (i52 l) := by
  unfold At Site.width Site.byte off52 i52
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_40 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 40) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_38 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 38) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_52 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 52) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_50 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 50) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off56 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 56 else 54) else (if l.preset = .mainnet then 44 else 42))
abbrev i56 (l : Site) : instruction := (if l.preset = .mainnet then op000808b7 else op6885)
theorem at56 (l : Site) : At l (off56 l) (if l.preset = .mainnet then 4 else 2) (i56 l) := by
  unfold At Site.width Site.byte off56 i56
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_44 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 44) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_42 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 42) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_56 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 56) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_54 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 54) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off60 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 60 else 56) else (if l.preset = .mainnet then 48 else 44))
abbrev i60 (_l : Site) : instruction := op12888893
theorem at60 (l : Site) : At l (off60 l) 4 (i60 l) := by
  unfold At Site.width Site.byte off60 i60
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_48 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 48) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_44 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 44) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_60 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 60) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_56 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 56) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off64 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 64 else 60) else (if l.preset = .mainnet then 52 else 48))
abbrev i64 (_l : Site) : instruction := op98aa
theorem at64 (l : Site) : At l (off64 l) 2 (i64 l) := by
  unfold At Site.width Site.byte off64 i64
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_52 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 52) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_48 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 48) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_64 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 64) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_60 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 60) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off66 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 66 else 62) else (if l.preset = .mainnet then 54 else 50))
abbrev i66 (_l : Site) : instruction := op0008b283
theorem at66 (l : Site) : At l (off66 l) 4 (i66 l) := by
  unfold At Site.width Site.byte off66 i66
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_54 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 54) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_50 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 50) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_66 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 66) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_62 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 62) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off70 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 70 else 66) else (if l.preset = .mainnet then 58 else 54))
abbrev i70 (_l : Site) : instruction := op92aa
theorem at70 (l : Site) : At l (off70 l) 2 (i70 l) := by
  unfold At Site.width Site.byte off70 i70
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_58 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 58) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_54 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 54) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_70 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 70) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_66 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 66) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off72 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 72 else 68) else (if l.preset = .mainnet then 60 else 56))
abbrev i72 (_l : Site) : instruction := op059e
theorem at72 (l : Site) : At l (off72 l) 2 (i72 l) := by
  unfold At Site.width Site.byte off72 i72
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_60 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 60) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_56 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 56) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_72 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 72) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_68 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 68) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off74 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 74 else 70) else (if l.preset = .mainnet then 62 else 58))
abbrev i74 (_l : Site) : instruction := op92ae
theorem at74 (l : Site) : At l (off74 l) 2 (i74 l) := by
  unfold At Site.width Site.byte off74 i74
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_62 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 62) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_58 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 58) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_74 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 74) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_70 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 70) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off76 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 76 else 72) else (if l.preset = .mainnet then 64 else 60))
abbrev i76 (_l : Site) : instruction := op0502b283
theorem at76 (l : Site) : At l (off76 l) 4 (i76 l) := by
  unfold At Site.width Site.byte off76 i76
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_64 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 64) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_60 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 60) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_76 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 76) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_72 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 72) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

end Lantern.Proofs.RISCV64.ValidatorReward
