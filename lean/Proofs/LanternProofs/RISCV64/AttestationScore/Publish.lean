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

theorem blockPublish (ha : admitted e m a) (he : Entry m a) :
    ∀ {s w}, w < cap → (backend e m a).publish w s →
    ∃ t, (backend e m a).done (.ok w) t ∧ (backend e m a).segment s t (ticksPublish a .riscv64) ∧ HoldsU64 ((backend e m a).mem t) a.out w ∧ (∀ q, ¬Writable a q → (backend e m a).mem t q = m q) := by
  intro s w hw hs
  let s264 := s.cpu
  let u264 := s.sail
  obtain ⟨h264,arg0,arg1,mem⟩ := hs
  obtain ⟨u268,s268,h268,p264,k264,wr⟩ := storeData ha h264 (by decide) (by decide) 17 12 0 (wide264 _) (decode264 _ _ h264.ready.board) he.outWord (by rw [arg0];exact BitVec.add_zero _) w hw arg1
  obtain ⟨u272,s272,h272,p268,v268,k268,m268⟩ := writeReg h268 (by decide) (by decide) (addi 10 0 0) (wide268 _) (decode268 _ _ h268.ready.board)
    (lantern_store_size.retireAddi _ _ h268.ready.agree h268.ready.board _ _ _) rfl 10 (by decide) (addr 0) (rfl) rfl
  exact ⟨⟨u272,s272⟩,⟨h272,
      v268⟩,
    (p264.join p268),
    (by rw [← m268] at wr;exact wr),h272.memory⟩

end Lantern.Proofs.RISCV64.AttestationScore
