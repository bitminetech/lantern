import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockNextV (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).nextV i n w s →
    ∃ t, (backend e m a).vtest (i+1) n w t ∧ (backend e m a).segment s t (ticksNextV .riscv64) := by
  intro s i n w hi hs
  let s248 := s.cpu
  let u248 := s.sail
  obtain ⟨h248,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨u252,s252,h252,p248,v248,k248,m248⟩ := writeReg h248 (by decide) (by decide) (addi 13 13 32) (wide248 _) (decode248 _ _ h248.ready.board)
    (lantern_store_size.retireAddi _ _ h248.ready.agree h248.ready.board _ _ _) rfl 13 (by decide) (addr (member a (i+1))) (by
      change cpuPut (cpuAdvance s248 4) 13 (s248.reg 13 + addr 32) = _
      rw [arg2];exact congrArg (cpuPut (cpuAdvance s248 4) 13) (by rw [addrPlus,show member a i+32 = member a (i+1) by unfold member;omega])) rfl
  obtain ⟨u256,s256,h256,p252,v252,k252,m252⟩ := writeReg h252 (by decide) (by decide) (addi 16 16 4094) (wide252 _) (decode252 _ _ h252.ready.board)
    (lantern_store_size.retireAddi _ _ h252.ready.agree h252.ready.board _ _ _) rfl 16 (by decide) (addr (packed n w)) (by
      change cpuPut (cpuAdvance s252 4) 16 (s252.reg 16 + (-addr 2)) = _
      rw [((k248 16 (by decide)).trans arg5),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s252 4) 16) (by rw [addrMinus (by unfold packed;omega),show packed (n+1) w - 2 = packed n w by unfold packed;omega])) rfl
  obtain ⟨u60,s60,h60,p256,k256,m256⟩ := jumpStep h256 (by decide) (by decide) (jump (-196)) (wide256 _) (decode256 _ _ h256.ready.board)
    (ProduceInSlashing.retireJump _ _ h256.ready.agree h256.ready.board (-196) (by decide) (h256.ready.even (by decide) (by decide))) 60 rfl (by
      change (({s256 with pc := s256.pc + (-196 : Addr)} : CPU)) = _
      rw [h256.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u60,s60⟩,⟨h60,
      ((k256 11).trans ((k252 11 (by decide)).trans ((k248 11 (by decide)).trans arg0))),
      ((k256 12).trans ((k252 12 (by decide)).trans ((k248 12 (by decide)).trans arg1))),
      ((k256 13).trans ((k252 13 (by decide)).trans v248)),
      ((k256 14).trans ((k252 14 (by decide)).trans ((k248 14 (by decide)).trans arg3))),
      ((k256 15).trans ((k252 15 (by decide)).trans ((k248 15 (by decide)).trans arg4))),
      ((k256 16).trans v252),
      ((k256 17).trans ((k252 17 (by decide)).trans ((k248 17 (by decide)).trans arg6))),
      ((k256 5).trans ((k252 5 (by decide)).trans ((k248 5 (by decide)).trans arg7))),
      ((k256 6).trans ((k252 6 (by decide)).trans ((k248 6 (by decide)).trans arg8))),
      ((k256 7).trans ((k252 7 (by decide)).trans ((k248 7 (by decide)).trans arg9))),
      ((k256 28).trans ((k252 28 (by decide)).trans ((k248 28 (by decide)).trans arg10))),
      ((k256 29).trans ((k252 29 (by decide)).trans ((k248 29 (by decide)).trans arg11))),
      ((m256.trans (m252.trans m248))).trans mem⟩,
    (p248.join (p252.join p256))⟩

end Lantern.Proofs.RISCV64.AttestationScore
