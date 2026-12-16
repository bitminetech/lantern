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


def off80 (l : Site) : Nat := (if l.preset = .mainnet then 80 else 76)
abbrev i80 (_l : Site) : instruction := op04000313
theorem at80 (l : Site) (hk : l.k = true) : At l (off80 l) 4 (i80 l) := by
  unfold At Site.width Site.byte off80 i80
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_80 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 80) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_76 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 76) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off84 (l : Site) : Nat := (if l.preset = .mainnet then 84 else 80)
abbrev i84 (_l : Site) : instruction := op026282b3
theorem at84 (l : Site) (hk : l.k = true) : At l (off84 l) 4 (i84 l) := by
  unfold At Site.width Site.byte off84 i84
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_84 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 84) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_80 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 80) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off88 (l : Site) : Nat := (if l.preset = .mainnet then 88 else 84)
abbrev i88 (_l : Site) : instruction := op7302
theorem at88 (l : Site) (hk : l.k = true) : At l (off88 l) 2 (i88 l) := by
  unfold At Site.width Site.byte off88 i88
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_88 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 88) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_84 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 84) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off90 (l : Site) : Nat := (if l.preset = .mainnet then 90 else 86)
abbrev i90 (_l : Site) : instruction := op0262d2b3
theorem at90 (l : Site) (hk : l.k = true) : At l (off90 l) 4 (i90 l) := by
  unfold At Site.width Site.byte off90 i90
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_90 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 90) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_86 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 86) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off94 (l : Site) : Nat := (if l.preset = .mainnet then 94 else 90)
abbrev i94 (_l : Site) : instruction := op0022d293
theorem at94 (l : Site) (hk : l.k = true) : At l (off94 l) 4 (i94 l) := by
  unfold At Site.width Site.byte off94 i94
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_94 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 94) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_90 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 90) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off98 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 98 else 94) else (if l.preset = .mainnet then 86 else 82))
abbrev i98 (_l : Site) : instruction := op6e42
theorem at98 (l : Site) : At l (off98 l) 2 (i98 l) := by
  unfold At Site.width Site.byte off98 i98
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_86 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 86) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_82 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 82) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_98 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 98) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_94 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 94) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off100 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 100 else 96) else (if l.preset = .mainnet then 88 else 84))
abbrev i100 (_l : Site) : instruction := op005e3023
theorem at100 (l : Site) : At l (off100 l) 4 (i100 l) := by
  unfold At Site.width Site.byte off100 i100
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_88 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 88) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_84 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 84) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at0_100 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 100) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at2_96 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 96) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off104 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 104 else 100) else (if l.preset = .mainnet then 92 else 88))
abbrev i104 (_l : Site) : instruction := op4501
theorem at104 (l : Site) : At l (off104 l) 2 (i104 l) := by
  unfold At Site.width Site.byte off104 i104
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_92 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 92) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_88 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 88) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_104 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 104) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_100 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 100) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off106 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 106 else 102) else (if l.preset = .mainnet then 94 else 90))
abbrev i106 (l : Site) : instruction := (if l.k then op70c2 else op7082)
theorem at106 (l : Site) : At l (off106 l) 2 (i106 l) := by
  unfold At Site.width Site.byte off106 i106
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_94 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 94) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_90 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 90) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_106 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 106) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_102 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 102) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off108 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 108 else 104) else (if l.preset = .mainnet then 96 else 92))
abbrev i108 (l : Site) : instruction := (if l.k then op6121 else op6145)
theorem at108 (l : Site) : At l (off108 l) 2 (i108 l) := by
  unfold At Site.width Site.byte off108 i108
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_96 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 96) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_92 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 92) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_108 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 108) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_104 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 104) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off110 (l : Site) : Nat := (if l.k then (if l.preset = .mainnet then 110 else 106) else (if l.preset = .mainnet then 98 else 94))
abbrev i110 (_l : Site) : instruction := op8082
theorem at110 (l : Site) : At l (off110 l) 2 (i110 l) := by
  unfold At Site.width Site.byte off110 i110
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_98 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 98) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_94 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 94) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_110 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 110) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_106 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 106) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off180 (l : Site) : Nat := (if l.preset = .mainnet then 68 else 64)
abbrev i180 (_l : Site) : instruction := op3b9ad337
theorem at180 (l : Site) (hk : l.k = false) : At l (off180 l) 4 (i180 l) := by
  unfold At Site.width Site.byte off180 i180
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_68 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 68) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_64 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 64) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off184 (l : Site) : Nat := (if l.preset = .mainnet then 72 else 68)
abbrev i184 (_l : Site) : instruction := opa0030313
theorem at184 (l : Site) (hk : l.k = false) : At l (off184 l) 4 (i184 l) := by
  unfold At Site.width Site.byte off184 i184
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_72 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 72) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_68 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 68) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off188 (l : Site) : Nat := (if l.preset = .mainnet then 76 else 72)
abbrev i188 (_l : Site) : instruction := op0262d2b3
theorem at188 (l : Site) (hk : l.k = false) : At l (off188 l) 4 (i188 l) := by
  unfold At Site.width Site.byte off188 i188
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_76 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 76) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_72 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 72) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off192 (l : Site) : Nat := (if l.preset = .mainnet then 80 else 76)
abbrev i192 (_l : Site) : instruction := op63e2
theorem at192 (l : Site) (hk : l.k = false) : At l (off192 l) 2 (i192 l) := by
  unfold At Site.width Site.byte off192 i192
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_80 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 80) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_76 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 76) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off194 (l : Site) : Nat := (if l.preset = .mainnet then 82 else 78)
abbrev i194 (_l : Site) : instruction := op027282b3
theorem at194 (l : Site) (hk : l.k = false) : At l (off194 l) 4 (i194 l) := by
  unfold At Site.width Site.byte off194 i194
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at1_82 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 82) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inr ⟨rfl,?_,fun m b => at3_78 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 78) = false
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

end Lantern.Proofs.RISCV64.ValidatorReward
