import LanternProofs.RISCV64.ValidatorReward.Resume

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
variable {e d viewer : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

open _root_.Lantern.Proofs.RISCV64.BaseReward (visible span8 readsAt activeReadsEq mem_stackUse_le_of_foldl agreed)

open BalanceCall (Inputs inputs status)
def rootArgs (e : Env) (a : Args) : IntegerSquareroot.Args :=
  ⟨tmp e a,(cell e a 32).toNat⟩

def rootEnv (e : Env) (l : Site) (u : SailMachine) (s : CPU) : Env :=
  { e with
    cpu := s
    sail := u
    base := l.root
    textBytes := 50
    entryOffset := 0
    bound := 0
    board := lantern_integer_squareroot.Board l.root e.canRead e.canWrite u
    view := RegistersAgree u s ∧ lantern_integer_squareroot.RAMReadAgrees e.canRead s.mem u
    placed := l.root.toNat % 4 = 0 ∧ l.root.toNat + 52 ≤ 2^64
    imageRead := lantern_integer_squareroot.Loaded l.root u
    execRun := lantern_integer_squareroot.FnRun e.canRead }

theorem rootEntry (v : Valid e m a) :
    IntegerSquareroot.spec.entry s.mem (rootArgs e a) := by
  have dim := dims a
  refine ⟨cellAligned v 24 (by omega) (by decide),cellAligned v 32 (by omega) (by decide),
    cellFits v 24 (by omega),cellFits v 32 (by omega),Or.inl ?_⟩
  change (cell e a 24).toNat + 8 ≤ (cell e a 32).toNat
  rw [cellNat v 24 (by omega),cellNat v 32 (by omega)]; omega

theorem rootBoard (h : Layout e a l) (board : ScalarBoard u) :
    lantern_integer_squareroot.Board l.root e.canRead e.canWrite u := by
  refine ⟨h.rootAlign,h.rootWin.noWrap,board.bare,⟨_,board.misa,by decide⟩,?_,?_,?_⟩
  · intro w sys off n hn hal hoff
    have win := h.rootWin
    have hba := h.rootAlign
    have b := board.of_system sys
    have hw : RAMWindow (l.root + BitVec.ofNat 64 off) n := win.offset hoff
    have hnat : (l.root + BitVec.ofNat 64 off).toNat = l.root.toNat + off := by
      have := win.noWrap
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    have hmod : (l.root + BitVec.ofNat 64 off).toNat % n = 0 := by
      rw [hnat]; rcases hn with rfl|rfl <;> omega
    have ram := scalarPhysicalRAM w _ n (.InstructionFetch ()) b hw hmod (.inr (.inr rfl))
    exact ⟨ram.inRange,ram.attributes,ram.protection,(ordinary_mmio w _ _ b hw).1⟩
  · intro w p sys span al fit
    have b := board.of_system sys
    have win : RAMWindow p 8 := by
      have ww := ramWindow_of_canRead8 e.canRead h.ram (base := p.toNat) fit (by rw [addrNat]; exact span)
      rwa [addrNat] at ww
    have ram := scalarPhysicalRAM w p 8 (.Load .Data) b win al (by simp)
    have mm := ordinary_mmio w p 8 b win
    exact ⟨fit,ram.attributes,ram.protection,mm.1⟩
  · intro w p sys span al fit
    have b := board.of_system sys
    have win : RAMWindow p 8 := by
      have ww := ramWindow_of_canRead8 e.canWrite h.writeRAM (base := p.toNat) fit (by rw [addrNat]; exact span)
      rwa [addrNat] at ww
    have ram := scalarPhysicalRAM w p 8 (.Store .Data) b win al (by simp)
    have mm := ordinary_mmio w p 8 b win
    exact ⟨fit,ram.attributes,ram.protection,mm.1,mm.2⟩

end Lantern.Proofs.RISCV64.ValidatorReward
