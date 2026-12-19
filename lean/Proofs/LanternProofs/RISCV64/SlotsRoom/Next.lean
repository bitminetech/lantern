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

theorem blockNext (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s p remaining left n}, n ≤ left → (backend e m a).advance p remaining left n s →
    ∃ t, (backend e m a).scanning (p+n) remaining (left-n) t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.next .riscv64) := by
  intro s p remaining left n ok hs
  let s252 := s.cpu
  let u252 := s.sail
  obtain ⟨h252,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨u256,s256,h256,p252,v252,k252,m252⟩ := writeReg h252 (by decide) (by decide) (alu 29 29 7 .SUB) (tailWide (by decide) (by decide)) (decode252 _ _ h252.ready.board)
    (lantern_validator_room.retireSub _ _ h252.ready.agree h252.ready.board 29 29 7) rfl 29 (by decide) (addr (left-n)) (by change cpuPut (cpuAdvance s252 4) 29 (s252.reg 29 - s252.reg 7) = _;rw [arg4,arg5,addrMinus ok] <;> rfl) rfl
  obtain ⟨u260,s260,h260,p256,v256,k256,m256⟩ := writeReg h256 (by decide) (by decide) (alu 11 11 7 .ADD) (tailWide (by decide) (by decide)) (decode256 _ _ h256.ready.board)
    (lantern_store_size.retireAdd _ _ h256.ready.agree h256.ready.board _ _ _) rfl 11 (by decide) (addr (p+n)) (by change cpuPut (cpuAdvance s256 4) 11 (s256.reg 11 + s256.reg 7) = _;rw [((k252 11 (by decide)).trans arg2),((k252 7 (by decide)).trans arg5),addrPlus] <;> rfl) rfl
  have dec : addr (remaining+1) - addr 1 = addr remaining := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨u264,s264,h264,p260,v260,k260,m260⟩ := writeReg h260 (by decide) (by decide) (addi 12 12 4095) (tailWide (by decide) (by decide)) (decode260 _ _ h260.ready.board)
    (lantern_store_size.retireAddi _ _ h260.ready.agree h260.ready.board _ _ _) rfl 12 (by decide) (addr remaining) (by
      change cpuPut (cpuAdvance s260 4) 12 (s260.reg 12 + (-addr 1)) = _
      rw [((k256 12 (by decide)).trans ((k252 12 (by decide)).trans arg3)),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s260 4) 12) (dec)) rfl
  obtain ⟨u240,s240,h240,p264,k264,m264⟩ := jumpStep h264 (by decide) (by decide) (jump (-24)) (tailWide (by decide) (by decide)) (decode264 _ _ h264.ready.board)
    (ProduceInSlashing.retireJump _ _ h264.ready.agree h264.ready.board (-24) (by decide) (h264.ready.even (by decide) (by decide))) 240 rfl (by
      change (({s264 with pc := s264.pc + (-24 : Addr)} : CPU)) = _
      rw [h264.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u240,s240⟩,⟨h240,
      ((k264 14).trans ((k260 14 (by decide)).trans ((k256 14 (by decide)).trans ((k252 14 (by decide)).trans arg0)))),
      ((k264 5).trans ((k260 5 (by decide)).trans ((k256 5 (by decide)).trans ((k252 5 (by decide)).trans arg1)))),
      ((k264 11).trans ((k260 11 (by decide)).trans v256)),
      ((k264 12).trans v260),
      ((k264 29).trans ((k260 29 (by decide)).trans ((k256 29 (by decide)).trans v252))),
      ((m264.trans (m260.trans (m256.trans m252)))).trans mem⟩,
    (p252.join (p256.join (p260.join p264)))⟩

end Lantern.Proofs.RISCV64.SlotsRoom
