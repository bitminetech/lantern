import LanternProofs.RISCV64.UpgradeSize.Tail

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s pos}, pos < cap → (backend e m a).publishAt pos s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a pos ((backend e m a).mem t) ∧ (backend e m a).segment s t (success .riscv64 a) := by
  intro s pos hp hs
  let s168 := s.cpu
  let u168 := s.sail
  obtain ⟨h168,r2,r4,mem⟩ := hs
  obtain ⟨u172,s172,h172,w168,k168,stored⟩ := storeData ha h168 (by decide) (by decide)
    5 12 0 (tailWide (by decide) (by decide)) (decode276 _ _ h168.ready.board) he.sizeWord
    (by rw [r2];exact BitVec.add_zero _) pos hp (r4)
  obtain ⟨u176,s176,h176,w172,v172,k172,m172⟩ := writeReg h172 (by decide) (by decide)
    (addi 10 0 0) (tailWide (by decide) (by decide)) (decode280 _ _ h172.ready.board)
    (lantern_store_size.retireAddi _ _ h172.ready.agree h172.ready.board 10 0 (0)) rfl 10 (by decide) (addr 0) (rfl) rfl
  have published : HoldsU64 s176.mem a.size pos := by rw [m172];exact stored
  have out : Output m a pos s176.mem := by rw [Output,ite_eq_left hp];exact ⟨published,h176.memory⟩
  exact ⟨⟨u176,s176⟩,⟨h176,
    v172⟩,
    out,w168.join w172⟩

theorem blockError (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s → ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (overflow .riscv64) := by
  intro s hs
  let s180 := s.cpu
  let u180 := s.sail
  obtain ⟨h180,mem⟩ := hs
  obtain ⟨u184,s184,h184,w180,v180,k180,m180⟩ := writeReg h180 (by decide) (by decide)
    (addi 10 0 4) (tailWide (by decide) (by decide)) (decode288 _ _ h180.ready.board)
    (lantern_store_size.retireAddi _ _ h180.ready.agree h180.ready.board 10 0 (4)) rfl 10 (by decide) (addr 4) (rfl) rfl
  exact ⟨⟨u184,s184⟩,⟨h184,
    v180⟩,
    m180.trans mem,w180⟩

end Lantern.Proofs.RISCV64.UpgradeSize
