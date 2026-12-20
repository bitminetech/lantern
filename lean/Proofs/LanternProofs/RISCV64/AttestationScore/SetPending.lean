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

theorem blockSetPending (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).setPending i n w j s →
    ∃ t, (backend e m a).walkTest i n w j 2 t ∧ (backend e m a).segment s t (ticksSetPending .riscv64) := by
  intro s i n w j hi hj hs
  let s172 := s.cpu
  let u172 := s.sail
  obtain ⟨h172,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u176,s176,h176,p172,v172,k172,m172⟩ := writeReg h172 (by decide) (by decide) (addi 31 0 2) (wide172 _) (decode172 _ _ h172.ready.board)
    (lantern_store_size.retireAddi _ _ h172.ready.agree h172.ready.board _ _ _) rfl 31 (by decide) (addr 2) (rfl) rfl
  exact ⟨⟨u176,s176⟩,⟨h176,
      ((k172 11 (by decide)).trans arg0),
      ((k172 12 (by decide)).trans arg1),
      ((k172 13 (by decide)).trans arg2),
      ((k172 14 (by decide)).trans arg3),
      ((k172 15 (by decide)).trans arg4),
      ((k172 16 (by decide)).trans arg5),
      ((k172 17 (by decide)).trans arg6),
      ((k172 5 (by decide)).trans arg7),
      ((k172 6 (by decide)).trans arg8),
      ((k172 7 (by decide)).trans arg9),
      ((k172 28 (by decide)).trans arg10),
      ((k172 29 (by decide)).trans arg11),
      ((k172 30 (by decide)).trans arg12),
      v172,
      (m172).trans mem⟩,
    p172⟩

end Lantern.Proofs.RISCV64.AttestationScore
