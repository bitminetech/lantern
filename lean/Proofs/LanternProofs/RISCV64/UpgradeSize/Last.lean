import LanternProofs.RISCV64.UpgradeSize.Select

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

theorem blockLast (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i pos}, (backend e m a).scan pos i 0 s →
    ∃ t, (backend e m a).publishAt pos t ∧ (backend e m a).segment s t (if a.other = 0 then testB .riscv64 else testD .riscv64) := by
  intro s i pos hs
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s236 := s.cpu
    let u236 := s.sail
    have h236 := cur
    obtain ⟨u276,s276,h276,p236,k236,m236⟩ := jumpStep h236 (by decide) (by decide) (br 28 0 40 .BEQ) (tailWide (by decide) (by decide)) (decode236 _ _ h236.ready.board)
      (ProduceInSlashing.retireBeq _ _ h236.ready.agree h236.ready.board 28 0 (40) (by decide) (h236.ready.even (by decide) (by decide))) 276 rfl (by
        change (if decide (s236.reg 28 = s236.reg 0) then ({s236 with pc := s236.pc + (40 : Addr)} : CPU) else cpuAdvance s236 4) = _
        simp only [decide_eq_true (show s236.reg 28 = s236.reg 0 by rw [show s236.reg 0 = (0 : Addr) from rfl];exact by rw [arg3];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h236.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u276,s276⟩,⟨h276,
        ((k236 12).trans arg0),
        ((k236 5).trans arg1),
        (m236).trans mem⟩,
      p236⟩
  · simp only [ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s172 := s.cpu
    let u172 := s.sail
    have h172 := cur
    obtain ⟨u276,s276,h276,p172,k172,m172⟩ := jumpStep h172 (by decide) (by decide) (br 28 0 104 .BEQ) (tailWide (by decide) (by decide)) (decode172 _ _ h172.ready.board)
      (ProduceInSlashing.retireBeq _ _ h172.ready.agree h172.ready.board 28 0 (104) (by decide) (h172.ready.even (by decide) (by decide))) 276 rfl (by
        change (if decide (s172.reg 28 = s172.reg 0) then ({s172 with pc := s172.pc + (104 : Addr)} : CPU) else cpuAdvance s172 4) = _
        simp only [decide_eq_true (show s172.reg 28 = s172.reg 0 by rw [show s172.reg 0 = (0 : Addr) from rfl];exact by rw [arg3];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h172.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u276,s276⟩,⟨h276,
        ((k172 12).trans arg0),
        ((k172 5).trans arg1),
        (m172).trans mem⟩,
      p172⟩

end Lantern.Proofs.RISCV64.UpgradeSize
