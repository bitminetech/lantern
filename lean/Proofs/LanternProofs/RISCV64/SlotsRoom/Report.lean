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

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).publishAt s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a ((backend e m a).mem t) ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.report a .riscv64) := by
  intro s hs
  have hp := he.epochsLt
  let s268 := s.cpu
  let u268 := s.sail
  obtain ⟨h268,r2,r4,mem⟩ := hs
  obtain ⟨u272,s272,h272,w268,k268,stored⟩ := storeData ha h268 (by decide) (by decide)
    5 14 0 (tailWide (by decide) (by decide)) (decode268 _ _ h268.ready.board) he.outWord
    (by rw [r2];exact BitVec.add_zero _) a.epochs hp (r4)
  obtain ⟨u276,s276,h276,w272,v272,k272,m272⟩ := writeReg h272 (by decide) (by decide)
    (addi 10 0 0) (tailWide (by decide) (by decide)) (decode272 _ _ h272.ready.board)
    (lantern_store_size.retireAddi _ _ h272.ready.agree h272.ready.board 10 0 (0)) rfl 10 (by decide) (addr 0) (rfl) rfl
  have published : HoldsU64 s276.mem a.out a.epochs := by rw [m272];exact stored
  have out : Output m a s276.mem := by unfold Output;exact ⟨published,h276.memory⟩
  exact ⟨⟨u276,s276⟩,⟨h276,
    v272⟩,
    out,w268.join w272⟩

theorem blockError (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s →
    ∃ t, (backend e m a).done Status.BUFFER_TOO_SMALL t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.fail .riscv64) := by
  intro s hs
  let s280 := s.cpu
  let u280 := s.sail
  obtain ⟨h280,mem⟩ := hs
  obtain ⟨u284,s284,h284,w280,v280,k280,m280⟩ := writeReg h280 (by decide) (by decide)
    (addi 10 0 1) (tailWide (by decide) (by decide)) (decode280 _ _ h280.ready.board)
    (lantern_store_size.retireAddi _ _ h280.ready.agree h280.ready.board 10 0 (1)) rfl 10 (by decide) (addr 1) (rfl) rfl
  exact ⟨⟨u284,s284⟩,⟨h284,
    v280⟩,
    m280.trans mem,w280⟩

end Lantern.Proofs.RISCV64.SlotsRoom
