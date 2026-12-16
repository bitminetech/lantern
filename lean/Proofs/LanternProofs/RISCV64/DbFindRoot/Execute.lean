import LanternProofs.RISCV64.DbFindRoot.Save
import LanternProofs.RISCV64.DbFindRoot.Call

noncomputable section
namespace Lantern.Proofs.RISCV64.DbFindRoot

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

open Lantern.Reference.DbFindRoot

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


def At (l : Site) (off n : Nat) (i : instruction) : Prop :=
  off + n ≤ l.width ∧ off % 2 = 0 ∧
  ((n = 2 ∧ isRVC (halfAt l.byte off) = true ∧ ∀ u, ScalarBoard u →
    (ext_decode_compressed (halfAt l.byte off)).run u = .ok i u) ∨
   (n = 4 ∧ isRVC (halfAt l.byte off) = false ∧ ∀ u, ScalarBoard u →
    (ext_decode (wordAt l.byte off)).run u = .ok i u))

theorem execute (h : Active e l u s) {off n : Nat} {i : instruction} (pc : s.pc = e.base + addr off)
    (atPc : At l off n i) (hr : Retires e n i u s) :
    ∃ w, stepScalar.run u = .ok (some i) w ∧ ScalarBoard w ∧ StateAgrees e.canRead w (cpuStep s i) := by
  obtain ⟨v,rt,b,a⟩ := hr
  obtain ⟨hs,he,hw⟩ := atPc
  refine ⟨v,?_,b,a⟩
  rcases hw with ⟨rfl,hc,hd⟩|⟨rfl,hc,hd⟩
  · obtain ⟨al,win,win4,rd,rd4⟩ := caller_rvc_pre h.window h.aligned h.read pc hs he
    refine stepScalar_rvc u v s h.view h.board al win win4 rd rd4 _ ?_ hc i (hd u h.board) rt
    rw [pc];exact read16_linked s e l off (by omega) h.loaded
  · obtain ⟨al,win,rd,rd1,rd2⟩ := caller_base_pre h.window h.aligned h.read pc hs he
    refine stepScalar_base u v s h.view h.board al win rd rd1 rd2 _ ?_ ?_ i (hd u h.board) rt
    · rw [pc];exact read32_linked s e l off (by omega) h.loaded
    · rw [pc,read16_linked s e l off (by omega) h.loaded];exact hc

theorem at8 (l : Site) : At l 8 4 (iAuipc l.high) := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · exact (linked8 l.high l.low).2
  · exact decode8 l.high l.low
theorem at12 (l : Site) : At l 12 4 (iJalr l.low) := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · exact (linked12 l.high l.low).2
  · exact decode12 l.high l.low

theorem at0 (l : Site) : At l 0 2 op1101 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_0 m b l.high l.low

theorem at2 (l : Site) : At l 2 2 ope806 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_2 m b l.high l.low

theorem at4 (l : Site) : At l 4 2 ope02a := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_4 m b l.high l.low

theorem at6 (l : Site) : At l 6 2 ope432 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_6 m b l.high l.low

theorem at16 (l : Site) : At l 16 2 op62a2 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_16 m b l.high l.low

theorem at18 (l : Site) : At l 18 4 op0002b503 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_18 m b l.high l.low

theorem at22 (l : Site) : At l 22 2 op52fd := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_22 m b l.high l.low

theorem at24 (l : Site) : At l 24 4 op00550663 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_24 m b l.high l.low

theorem at28 (l : Site) : At l 28 2 op6282 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_28 m b l.high l.low

theorem at30 (l : Site) : At l 30 4 op0082b283 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_30 m b l.high l.low

theorem at34 (l : Site) : At l 34 2 op9516 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_34 m b l.high l.low

theorem at36 (l : Site) : At l 36 2 op62a2 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_36 m b l.high l.low

theorem at38 (l : Site) : At l 38 4 op00a2b023 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_38 m b l.high l.low

theorem at42 (l : Site) : At l 42 2 op4501 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_42 m b l.high l.low

theorem at44 (l : Site) : At l 44 2 op60c2 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_44 m b l.high l.low

theorem at46 (l : Site) : At l 46 2 op6105 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_46 m b l.high l.low

theorem at48 (l : Site) : At l 48 2 op8082 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_48 m b l.high l.low

end Lantern.Proofs.RISCV64.DbFindRoot
