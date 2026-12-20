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

theorem blockSetEmpty (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setEmpty i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 0 t ∧ (backend e m a).segment s t (ticksSetEmpty .riscv64) := by
  intro s i n w j hi hj hs
  let s164 := s.cpu
  let u164 := s.sail
  obtain ⟨h164,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u168,s168,h168,p164,v164,k164,m164⟩ := writeReg h164 (by decide) (by decide) (addi 31 0 0) (wide164 _) (decode164 _ _ h164.ready.board)
    (lantern_store_size.retireAddi _ _ h164.ready.agree h164.ready.board _ _ _) rfl 31 (by decide) (addr 0) (rfl) rfl
  obtain ⟨u176,s176,h176,p168,k168,m168⟩ := jumpStep h168 (by decide) (by decide) (jump (8)) (wide168 _) (decode168 _ _ h168.ready.board)
    (ProduceInSlashing.retireJump _ _ h168.ready.agree h168.ready.board (8) (by decide) (h168.ready.even (by decide) (by decide))) 176 rfl (by
      change (({s168 with pc := s168.pc + (8 : Addr)} : CPU)) = _
      rw [h168.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u176,s176⟩,⟨h176,
      ((k168 11).trans ((k164 11 (by decide)).trans arg0)),
      ((k168 12).trans ((k164 12 (by decide)).trans arg1)),
      ((k168 13).trans ((k164 13 (by decide)).trans arg2)),
      ((k168 14).trans ((k164 14 (by decide)).trans arg3)),
      ((k168 15).trans ((k164 15 (by decide)).trans arg4)),
      ((k168 16).trans ((k164 16 (by decide)).trans arg5)),
      ((k168 17).trans ((k164 17 (by decide)).trans arg6)),
      ((k168 5).trans ((k164 5 (by decide)).trans arg7)),
      ((k168 6).trans ((k164 6 (by decide)).trans arg8)),
      ((k168 7).trans ((k164 7 (by decide)).trans arg9)),
      ((k168 28).trans ((k164 28 (by decide)).trans arg10)),
      ((k168 29).trans ((k164 29 (by decide)).trans arg11)),
      ((k168 30).trans ((k164 30 (by decide)).trans arg12)),
      ((k168 31).trans v164),
      ((m168.trans m164)).trans mem⟩,
    (p164.join p168)⟩

end Lantern.Proofs.RISCV64.AttestationScore
