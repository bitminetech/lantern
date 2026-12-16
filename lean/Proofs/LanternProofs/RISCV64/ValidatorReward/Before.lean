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


def off0 (_l : Site) : Nat := 0
abbrev i0 (l : Site) : instruction := (if l.k then op7139 else op7179)
theorem at0 (l : Site) : At l (off0 l) 2 (i0 l) := by
  unfold At Site.width Site.byte off0 i0
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_0 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 0) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_0 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 0) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_0 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 0) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_0 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 0) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off2 (_l : Site) : Nat := 2
abbrev i2 (l : Site) : instruction := (if l.k then opf806 else opf006)
theorem at2 (l : Site) : At l (off2 l) 2 (i2 l) := by
  unfold At Site.width Site.byte off2 i2
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_2 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 2) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_2 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 2) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_2 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 2) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_2 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 2) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off4 (_l : Site) : Nat := 4
abbrev i4 (_l : Site) : instruction := ope02a
theorem at4 (l : Site) : At l (off4 l) 2 (i4 l) := by
  unfold At Site.width Site.byte off4 i4
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_4 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 4) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_4 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 4) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_4 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 4) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_4 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 4) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off6 (_l : Site) : Nat := 6
abbrev i6 (_l : Site) : instruction := ope42e
theorem at6 (l : Site) : At l (off6 l) 2 (i6 l) := by
  unfold At Site.width Site.byte off6 i6
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_6 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 6) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_6 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 6) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_6 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 6) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_6 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 6) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off8 (_l : Site) : Nat := 8
abbrev i8 (_l : Site) : instruction := ope836
theorem at8 (l : Site) : At l (off8 l) 2 (i8 l) := by
  unfold At Site.width Site.byte off8 i8
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_8 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 8) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_8 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 8) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_8 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 8) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_8 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 8) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off10 (_l : Site) : Nat := 10
abbrev i10 (_l : Site) : instruction := op85b2
theorem at10 (l : Site) : At l (off10 l) 2 (i10 l) := by
  unfold At Site.width Site.byte off10 i10
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_10 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 10) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_10 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 10) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_10 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 10) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_10 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 10) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off12 (_l : Site) : Nat := 12
abbrev i12 (_l : Site) : instruction := op0830
theorem at12 (l : Site) : At l (off12 l) 2 (i12 l) := by
  unfold At Site.width Site.byte off12 i12
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_12 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 12) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_12 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 12) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_12 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 12) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_12 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 12) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off22 (_l : Site) : Nat := 22
abbrev i22 (l : Site) : instruction := (if l.k then (if l.preset = .mainnet then ope931 else ope921) else (if l.preset = .mainnet then ope521 else ope131))
theorem at22 (l : Site) : At l (off22 l) 2 (i22 l) := by
  unfold At Site.width Site.byte off22 i22
  cases l.k <;> cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at1_22 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .mainnet l.ph l.pl l.sh l.sl) 22) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at3_22 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte false .minimal l.ph l.pl l.sh l.sl) 22) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_22 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 22) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_22 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 22) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off24 (_l : Site) : Nat := 24
abbrev i24 (_l : Site) : instruction := op0828
theorem at24 (l : Site) (hk : l.k = true) : At l (off24 l) 2 (i24 l) := by
  unfold At Site.width Site.byte off24 i24
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_24 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 24) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_24 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 24) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

def off26 (_l : Site) : Nat := 26
abbrev i26 (_l : Site) : instruction := op100c
theorem at26 (l : Site) (hk : l.k = true) : At l (off26 l) 2 (i26 l) := by
  unfold At Site.width Site.byte off26 i26
  rw [hk]
  cases l.preset
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at0_26 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .mainnet l.ph l.pl l.sh l.sl) 26) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · refine ⟨by decide,by decide,.inl ⟨rfl,?_,fun m b => at2_26 m b l.ph l.pl l.sh l.sl⟩⟩
    change isRVC (halfAt (linkedByte true .minimal l.ph l.pl l.sh l.sl) 26) = true
    simp (config := {decide := true}) only [halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide

end Lantern.Proofs.RISCV64.ValidatorReward
