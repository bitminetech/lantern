import LanternProofs.RISCV64.ValidatorReward.Operations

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

theorem at14 (l : Site) : At l 14 4 (iAuipc l.ph) := by
  refine ⟨by unfold Site.width len;cases l.k <;> cases l.preset <;> decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · exact (linked14 l.k l.preset l.ph l.pl l.sh l.sl).2
  · exact decode14 l.k l.preset l.ph l.pl l.sh l.sl
theorem at18 (l : Site) : At l 18 4 (iJalr l.pl) := by
  refine ⟨by unfold Site.width len;cases l.k <;> cases l.preset <;> decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · exact (linked18 l.k l.preset l.ph l.pl l.sh l.sl).2
  · exact decode18 l.k l.preset l.ph l.pl l.sh l.sl
theorem at28 (l : Site) (old : l.k = true) : At l 28 4 (iAuipc l.sh) := by
  refine ⟨by unfold Site.width len;cases l.k <;> cases l.preset <;> decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · unfold Site.byte;rw [old];exact (linked28 l.preset l.ph l.pl l.sh l.sl).2
  · unfold Site.byte;rw [old];exact decode28 l.preset l.ph l.pl l.sh l.sl
theorem at32 (l : Site) (old : l.k = true) : At l 32 4 (iJalr l.sl) := by
  refine ⟨by unfold Site.width len;cases l.k <;> cases l.preset <;> decide,by decide,.inr ⟨rfl,?_,?_⟩⟩
  · unfold Site.byte;rw [old];exact (linked32 l.preset l.ph l.pl l.sh l.sl).2
  · unfold Site.byte;rw [old];exact decode32 l.preset l.ph l.pl l.sh l.sl

end Lantern.Proofs.RISCV64.ValidatorReward
