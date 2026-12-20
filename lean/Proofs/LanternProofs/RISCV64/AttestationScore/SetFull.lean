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

theorem blockSetFull (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setFull i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 1 t ∧ (backend e m a).segment s t (ticksSetFull .riscv64) := by
  intro s i n w j hi hj hs
  let s156 := s.cpu
  let u156 := s.sail
  obtain ⟨h156,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u160,s160,h160,p156,v156,k156,m156⟩ := writeReg h156 (by decide) (by decide) (addi 31 0 1) (wide156 _) (decode156 _ _ h156.ready.board)
    (lantern_store_size.retireAddi _ _ h156.ready.agree h156.ready.board _ _ _) rfl 31 (by decide) (addr 1) (rfl) rfl
  obtain ⟨u176,s176,h176,p160,k160,m160⟩ := jumpStep h160 (by decide) (by decide) (jump (16)) (wide160 _) (decode160 _ _ h160.ready.board)
    (ProduceInSlashing.retireJump _ _ h160.ready.agree h160.ready.board (16) (by decide) (h160.ready.even (by decide) (by decide))) 176 rfl (by
      change (({s160 with pc := s160.pc + (16 : Addr)} : CPU)) = _
      rw [h160.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u176,s176⟩,⟨h176,
      ((k160 11).trans ((k156 11 (by decide)).trans arg0)),
      ((k160 12).trans ((k156 12 (by decide)).trans arg1)),
      ((k160 13).trans ((k156 13 (by decide)).trans arg2)),
      ((k160 14).trans ((k156 14 (by decide)).trans arg3)),
      ((k160 15).trans ((k156 15 (by decide)).trans arg4)),
      ((k160 16).trans ((k156 16 (by decide)).trans arg5)),
      ((k160 17).trans ((k156 17 (by decide)).trans arg6)),
      ((k160 5).trans ((k156 5 (by decide)).trans arg7)),
      ((k160 6).trans ((k156 6 (by decide)).trans arg8)),
      ((k160 7).trans ((k156 7 (by decide)).trans arg9)),
      ((k160 28).trans ((k156 28 (by decide)).trans arg10)),
      ((k160 29).trans ((k156 29 (by decide)).trans arg11)),
      ((k160 30).trans ((k156 30 (by decide)).trans arg12)),
      ((k160 31).trans v156),
      ((m160.trans m156)).trans mem⟩,
    (p156.join p160)⟩

end Lantern.Proofs.RISCV64.AttestationScore
