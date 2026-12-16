import LanternProofs.RISCV64.SeenAddBlock.Call

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBlock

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

open Lantern.Reference.SeenAddBlock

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

theorem at80 (l : Site) : At l 80 4 (iAuipc l.high) := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · exact (linked80 l.high l.low).2
  · exact decode80 l.high l.low
theorem at84 (l : Site) : At l 84 4 (iJalr l.low) := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · exact (linked84 l.high l.low).2
  · exact decode84 l.high l.low

theorem at0 (l : Site) : At l 0 2 op7159 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_0 m b l.high l.low

theorem at2 (l : Site) : At l 2 2 opf086 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_2 m b l.high l.low

theorem at4 (l : Site) : At l 4 2 op6210 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_4 m b l.high l.low

theorem at6 (l : Site) : At l 6 2 op6294 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_6 m b l.high l.low

theorem at8 (l : Site) : At l 8 2 ope02a := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_8 m b l.high l.low

theorem at10 (l : Site) : At l 10 2 ope42e := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_10 m b l.high l.low

theorem at12 (l : Site) : At l 12 2 ope832 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_12 m b l.high l.low

theorem at14 (l : Site) : At l 14 2 opec36 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_14 m b l.high l.low

theorem at16 (l : Site) : At l 16 4 op02853283 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_16 m b l.high l.low

theorem at20 (l : Site) : At l 20 4 op03053303 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_20 m b l.high l.low

theorem at24 (l : Site) : At l 24 2 op9516 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_24 m b l.high l.low

theorem at26 (l : Site) : At l 26 4 op03000393 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_26 m b l.high l.low

theorem at30 (l : Site) : At l 30 2 op1010 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_30 m b l.high l.low

theorem at32 (l : Site) : At l 32 4 op02663023 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_32 m b l.high l.low

theorem at36 (l : Site) : At l 36 4 op02763423 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_36 m b l.high l.low

theorem at40 (l : Site) : At l 40 2 opfe08 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_40 m b l.high l.low

theorem at42 (l : Site) : At l 42 4 op0005b283 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_42 m b l.high l.low

theorem at46 (l : Site) : At l 46 4 op0085b303 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_46 m b l.high l.low

theorem at50 (l : Site) : At l 50 4 op00563023 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_50 m b l.high l.low

theorem at54 (l : Site) : At l 54 4 op00663423 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_54 m b l.high l.low

theorem at58 (l : Site) : At l 58 4 op0105b283 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_58 m b l.high l.low

theorem at62 (l : Site) : At l 62 4 op0185b303 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_62 m b l.high l.low

theorem at66 (l : Site) : At l 66 4 op00563823 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_66 m b l.high l.low

theorem at70 (l : Site) : At l 70 4 op00663c23 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_70 m b l.high l.low

theorem at74 (l : Site) : At l 74 2 op85b2 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_74 m b l.high l.low

theorem at76 (l : Site) : At l 76 4 op03060613 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_76 m b l.high l.low

theorem at88 (l : Site) : At l 88 2 op62c6 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_88 m b l.high l.low

theorem at90 (l : Site) : At l 90 2 op6366 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_90 m b l.high l.low

theorem at92 (l : Site) : At l 92 2 op53fd := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_92 m b l.high l.low

theorem at94 (l : Site) : At l 94 2 op4501 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_94 m b l.high l.low

theorem at96 (l : Site) : At l 96 4 op00728863 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_96 m b l.high l.low

theorem at100 (l : Site) : At l 100 4 op03000393 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_100 m b l.high l.low

theorem at104 (l : Site) : At l 104 4 op027282b3 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_104 m b l.high l.low

theorem at108 (l : Site) : At l 108 4 op00530533 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_108 m b l.high l.low

theorem at112 (l : Site) : At l 112 2 ope939 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_112 m b l.high l.low

theorem at114 (l : Site) : At l 114 2 op6502 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_114 m b l.high l.low

theorem at116 (l : Site) : At l 116 2 op65a2 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_116 m b l.high l.low

theorem at118 (l : Site) : At l 118 4 op03053303 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_118 m b l.high l.low

theorem at122 (l : Site) : At l 122 4 op02853283 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_122 m b l.high l.low

theorem at126 (l : Site) : At l 126 2 op92aa := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_126 m b l.high l.low

theorem at128 (l : Site) : At l 128 4 op06053383 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_128 m b l.high l.low

theorem at132 (l : Site) : At l 132 4 op02853e03 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_132 m b l.high l.low

theorem at136 (l : Site) : At l 136 4 op41c383b3 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_136 m b l.high l.low

theorem at140 (l : Site) : At l 140 4 op03000e13 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_140 m b l.high l.low

theorem at144 (l : Site) : At l 144 4 op03c3d3b3 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_144 m b l.high l.low

theorem at148 (l : Site) : At l 148 4 op04737163 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_148 m b l.high l.low

theorem at152 (l : Site) : At l 152 4 op03c303b3 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_152 m b l.high l.low

theorem at156 (l : Site) : At l 156 2 op929e := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_156 m b l.high l.low

theorem at158 (l : Site) : At l 158 2 op0305 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_158 m b l.high l.low

theorem at160 (l : Site) : At l 160 4 op02653823 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_160 m b l.high l.low

theorem at164 (l : Site) : At l 164 4 op0005b803 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_164 m b l.high l.low

theorem at168 (l : Site) : At l 168 4 op0085b883 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_168 m b l.high l.low

theorem at172 (l : Site) : At l 172 4 op0102b023 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_172 m b l.high l.low

theorem at176 (l : Site) : At l 176 4 op0112b423 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_176 m b l.high l.low

theorem at180 (l : Site) : At l 180 4 op0105b803 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_180 m b l.high l.low

theorem at184 (l : Site) : At l 184 4 op0185b883 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_184 m b l.high l.low

theorem at188 (l : Site) : At l 188 4 op0102b823 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_188 m b l.high l.low

theorem at192 (l : Site) : At l 192 4 op0112bc23 := by
  refine ⟨by unfold Site.width;decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_192 m b l.high l.low

theorem at196 (l : Site) : At l 196 2 op8516 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_196 m b l.high l.low

theorem at198 (l : Site) : At l 198 2 op6642 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_198 m b l.high l.low

theorem at200 (l : Site) : At l 200 2 opf110 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_200 m b l.high l.low

theorem at202 (l : Site) : At l 202 2 op6662 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_202 m b l.high l.low

theorem at204 (l : Site) : At l 204 2 opf510 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_204 m b l.high l.low

theorem at206 (l : Site) : At l 206 2 op4501 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_206 m b l.high l.low

theorem at208 (l : Site) : At l 208 2 op7086 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_208 m b l.high l.low

theorem at210 (l : Site) : At l 210 2 op6165 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_210 m b l.high l.low

theorem at212 (l : Site) : At l 212 2 op8082 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_212 m b l.high l.low

theorem at214 (l : Site) : At l 214 2 op4505 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_214 m b l.high l.low

theorem at216 (l : Site) : At l 216 2 op7086 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_216 m b l.high l.low

theorem at218 (l : Site) : At l 218 2 op6165 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_218 m b l.high l.low

theorem at220 (l : Site) : At l 220 2 op8082 := by
  refine ⟨by unfold Site.width;decide,by decide,.inl ⟨rfl,?_,?_⟩⟩
  · simp (config := {decide := true}) only [Site.byte,halfAt,linkedByte,Nat.reduceAdd,↓reduceIte,↓reduceDIte] <;> decide
  · exact fun m b => at0_220 m b l.high l.low

end Lantern.Proofs.RISCV64.SeenAddBlock
