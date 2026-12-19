import LanternProofs.SlotsRoom
import LanternProofs.RISCV64.SlotsRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.SlotsRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockTurn (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h}, (backend e m a).onward h s →
    ∃ t, (backend e m a).row (h+40) a.epochs t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.turn .riscv64) := by
  intro s h hs
  let s148 := s.cpu
  let u148 := s.sail
  obtain ⟨h148,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u152,s152,h152,p148,v148,k148,m148⟩ := writeReg h148 (by decide) (by decide) (addi 11 5 0) (tailWide (by decide) (by decide)) (decode148 _ _ h148.ready.board)
    (lantern_store_size.retireAddi _ _ h148.ready.agree h148.ready.board _ _ _) rfl 11 (by decide) (addr (a.epochs)) (by change cpuPut (cpuAdvance s148 4) 11 (s148.reg 5+0#64) = _;rw [arg4,BitVec.add_zero]) rfl
  obtain ⟨u156,s156,h156,p152,v152,k152,m152⟩ := writeReg h152 (by decide) (by decide) (addi 15 15 40) (tailWide (by decide) (by decide)) (decode152 _ _ h152.ready.board)
    (lantern_store_size.retireAddi _ _ h152.ready.agree h152.ready.board _ _ _) rfl 15 (by decide) (addr (a.table+(h+40))) (by
      change cpuPut (cpuAdvance s152 4) 15 (s152.reg 15 + addr 40) = _
      rw [((k148 15 (by decide)).trans arg2)];exact congrArg (cpuPut (cpuAdvance s152 4) 15) (by change addr (a.table+h)+addr 40 = _;rw [addrPlus,Nat.add_assoc])) rfl
  obtain ⟨u80,s80,h80,p156,k156,m156⟩ := jumpStep h156 (by decide) (by decide) (jump (-76)) (tailWide (by decide) (by decide)) (decode156 _ _ h156.ready.board)
    (ProduceInSlashing.retireJump _ _ h156.ready.agree h156.ready.board (-76) (by decide) (h156.ready.even (by decide) (by decide))) 80 rfl (by
      change (({s156 with pc := s156.pc + (-76 : Addr)} : CPU)) = _
      rw [h156.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u80,s80⟩,⟨h80,
      ((k156 10).trans ((k152 10 (by decide)).trans ((k148 10 (by decide)).trans arg0))),
      ((k156 14).trans ((k152 14 (by decide)).trans ((k148 14 (by decide)).trans arg1))),
      ((k156 15).trans v152),
      ((k156 29).trans ((k152 29 (by decide)).trans ((k148 29 (by decide)).trans arg3))),
      ((k156 5).trans ((k152 5 (by decide)).trans ((k148 5 (by decide)).trans arg4))),
      ((k156 11).trans ((k152 11 (by decide)).trans v148)),
      ((m156.trans (m152.trans m148))).trans mem⟩,
    (p148.join (p152.join p156))⟩

end Lantern.Proofs.RISCV64.SlotsRoom
