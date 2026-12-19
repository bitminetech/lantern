import LanternProofs.RISCV64.UpgradeSize.Inspect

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

theorem inspectWaiting (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other ≠ 0) (ac : (a.record i).activation = 18446744073709551615)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .riscv64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,ac]
  rw [ite_eq_right hz] at cur
  let s172 := s.cpu
  let u172 := s.sail
  have h172 := cur
  obtain ⟨u176,s176,h176,p172,k172,m172⟩ := jumpStep h172 (by decide) (by decide) (br 28 0 104 .BEQ) (tailWide (by decide) (by decide)) (decode172 _ _ h172.ready.board)
    (ProduceInSlashing.retireBeq _ _ h172.ready.agree h172.ready.board 28 0 (104) (by decide) (h172.ready.even (by decide) (by decide))) 176 rfl (by
      change (if decide (s172.reg 28 = s172.reg 0) then ({s172 with pc := s172.pc + (104 : Addr)} : CPU) else cpuAdvance s172 4) = _
      simp only [decide_eq_false (show ¬s172.reg 28 = s172.reg 0 by rw [show s172.reg 0 = (0 : Addr) from rfl];exact by rw [arg3];exact notZero (by omega) (boundedCount he total)),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s172.pc + 4#64 = e.base + addr 176 := advanceAt h172.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  have hi := actBound he hz lt
  have flag : addr (a.record i).activation = 18446744073709551615 := (activeEq _ hi).mpr ac
  obtain ⟨u180,s180,h180,p176,v176,k176,m176⟩ := loadInput ha he h176 (by decide) (by decide) 7 29 104 (by decide) (tailWide (by decide) (by decide)) (decode176 _ _ h176.ready.board)
    (he.source.actWord he lt hz) (by rw [((k172 29).trans arg2)];exact addrPlus _ 104) ((a.record i).activation) (he.source.activation hz i lt)
  obtain ⟨u184,s184,h184,p180,v180,k180,m180⟩ := writeReg h180 (by decide) (by decide) (addi 7 7 1) (tailWide (by decide) (by decide)) (decode180 _ _ h180.ready.board)
    (lantern_store_size.retireAddi _ _ h180.ready.agree h180.ready.board _ _ _) rfl 7 (by decide) (addr (a.record i).activation + addr 1) (by change cpuPut (cpuAdvance s180 4) 7 (s180.reg 7 + addr 1) = _;rw [v176]) rfl
  have one : ∀ x : Addr, x + addr 1 = 0 ↔ x = 18446744073709551615 := by intro x;change x + 1 = 0 ↔ _;bv_omega
  obtain ⟨u208,s208,h208,p184,k184,m184⟩ := jumpStep h184 (by decide) (by decide) (br 7 0 24 .BEQ) (tailWide (by decide) (by decide)) (decode184 _ _ h184.ready.board)
    (ProduceInSlashing.retireBeq _ _ h184.ready.agree h184.ready.board 7 0 (24) (by decide) (h184.ready.even (by decide) (by decide))) 208 rfl (by
      change (if decide (s184.reg 7 = s184.reg 0) then ({s184 with pc := s184.pc + (24 : Addr)} : CPU) else cpuAdvance s184 4) = _
      simp only [decide_eq_true (show s184.reg 7 = s184.reg 0 by rw [show s184.reg 0 = (0 : Addr) from rfl];exact by rw [v180,one];exact flag),ite_true,ite_false,Bool.false_eq_true]
      rw [h184.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u208,s208⟩,⟨by rw [ite_eq_right hz];exact h208,
      ((k184 12).trans ((k180 12 (by decide)).trans ((k176 12 (by decide)).trans ((k172 12).trans arg0)))),
      ((k184 5).trans ((k180 5 (by decide)).trans ((k176 5 (by decide)).trans ((k172 5).trans arg1)))),
      ((k184 29).trans ((k180 29 (by decide)).trans ((k176 29 (by decide)).trans ((k172 29).trans arg2)))),
      ((k184 28).trans ((k180 28 (by decide)).trans ((k176 28 (by decide)).trans ((k172 28).trans arg3)))),
      (fun _ => ((k184 6).trans ((k180 6 (by decide)).trans ((k176 6 (by decide)).trans ((k172 6).trans (arg4 hz)))))),
      (fun _ => ((k184 16).trans ((k180 16 (by decide)).trans ((k176 16 (by decide)).trans ((k172 16).trans (arg5 hz)))))),
      ((m184.trans (m180.trans (m176.trans m172)))).trans mem⟩,
    (p172.join (p176.join (p180.join p184)))⟩

end Lantern.Proofs.RISCV64.UpgradeSize
