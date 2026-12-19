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

theorem inspectExcess (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other ≠ 0) (ac : (a.record i).activation ≠ 18446744073709551615) (cr : (a.record i).credential = 2#8) (bal : a.threshold < (a.record i).balance)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .riscv64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,ac,cr,bal]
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
  have flag : ¬addr (a.record i).activation = 18446744073709551615 := fun q => ac ((activeEq _ hi).mp q)
  obtain ⟨u180,s180,h180,p176,v176,k176,m176⟩ := loadInput ha he h176 (by decide) (by decide) 7 29 104 (by decide) (tailWide (by decide) (by decide)) (decode176 _ _ h176.ready.board)
    (he.source.actWord he lt hz) (by rw [((k172 29).trans arg2)];exact addrPlus _ 104) ((a.record i).activation) (he.source.activation hz i lt)
  obtain ⟨u184,s184,h184,p180,v180,k180,m180⟩ := writeReg h180 (by decide) (by decide) (addi 7 7 1) (tailWide (by decide) (by decide)) (decode180 _ _ h180.ready.board)
    (lantern_store_size.retireAddi _ _ h180.ready.agree h180.ready.board _ _ _) rfl 7 (by decide) (addr (a.record i).activation + addr 1) (by change cpuPut (cpuAdvance s180 4) 7 (s180.reg 7 + addr 1) = _;rw [v176]) rfl
  have one : ∀ x : Addr, x + addr 1 = 0 ↔ x = 18446744073709551615 := by intro x;change x + 1 = 0 ↔ _;bv_omega
  obtain ⟨u188,s188,h188,p184,k184,m184⟩ := jumpStep h184 (by decide) (by decide) (br 7 0 24 .BEQ) (tailWide (by decide) (by decide)) (decode184 _ _ h184.ready.board)
    (ProduceInSlashing.retireBeq _ _ h184.ready.agree h184.ready.board 7 0 (24) (by decide) (h184.ready.even (by decide) (by decide))) 188 rfl (by
      change (if decide (s184.reg 7 = s184.reg 0) then ({s184 with pc := s184.pc + (24 : Addr)} : CPU) else cpuAdvance s184 4) = _
      simp only [decide_eq_false (show ¬s184.reg 7 = s184.reg 0 by rw [show s184.reg 0 = (0 : Addr) from rfl];exact by rw [v180,one];exact flag),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s184.pc + 4#64 = e.base + addr 188 := advanceAt h184.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u192,s192,h192,p188,v188,k188,m188⟩ := load188 ha h188 (he.source.credWord he lt) (by rw [((k184 29).trans ((k180 29 (by decide)).trans ((k176 29 (by decide)).trans ((k172 29).trans arg2))))];exact addrPlus _ 48)
  rw [((m184.trans (m180.trans (m176.trans m172)))).trans mem,he.source.credential i lt] at v188
  obtain ⟨u196,s196,h196,p192,v192,k192,m192⟩ := writeReg h192 (by decide) (by decide) (addi 7 7 4094) (tailWide (by decide) (by decide)) (decode192 _ _ h192.ready.board)
    (lantern_store_size.retireAddi _ _ h192.ready.agree h192.ready.board _ _ _) rfl 7 (by decide) (((a.record i).credential.zeroExtend 64 - addr 2)) (by change cpuPut (cpuAdvance s192 4) 7 (s192.reg 7 + (-addr 2)) = _;rw [v188,← BitVec.sub_eq_add_neg]) rfl
  obtain ⟨u200,s200,h200,p196,k196,m196⟩ := jumpStep h196 (by decide) (by decide) (br 7 0 (24) .BNE) (tailWide (by decide) (by decide)) (decode196 _ _ h196.ready.board)
    (lantern_store_size.retireBne _ _ h196.ready.agree h196.ready.board 7 0 (24) (by decide) (h196.ready.even (by decide) (by decide))) 200 rfl (by
      change (if decide (s196.reg 7 ≠ s196.reg 0) then ({s196 with pc := s196.pc + (24 : Addr)} : CPU) else cpuAdvance s196 4) = _
      simp only [decide_eq_false (show ¬s196.reg 7 ≠ s196.reg 0 by rw [v192,show s196.reg 0 = (0 : Addr) from rfl,show addr 2 = (2#8).zeroExtend 64 from rfl];rw [subNeWord,byteNe];exact (fun h => h cr)),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s196.pc + 4#64 = e.base + addr 200 := advanceAt h196.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  have bh := amountBound he hz lt
  have th := thresholdBound a
  obtain ⟨u204,s204,h204,p200,v200,k200,m200⟩ := loadInput ha he h200 (by decide) (by decide) 7 6 0 (by decide) (tailWide (by decide) (by decide)) (decode200 _ _ h200.ready.board)
    (he.source.payWord he lt hz) (by rw [((k196 6).trans ((k192 6 (by decide)).trans ((k188 6 (by decide)).trans ((k184 6).trans ((k180 6 (by decide)).trans ((k176 6 (by decide)).trans ((k172 6).trans (arg4 hz))))))))];exact BitVec.add_zero _) ((a.record i).balance) (he.source.balance hz i lt)
  obtain ⟨u208,s208,h208,p204,k204,m204⟩ := jumpStep h204 (by decide) (by decide) (br 16 7 16 .BGEU) (tailWide (by decide) (by decide)) (decode204 _ _ h204.ready.board)
    (ProduceInSlashing.retireBgeu _ _ h204.ready.agree h204.ready.board 16 7 (16) (by decide) (h204.ready.even (by decide) (by decide))) 208 rfl (by
      change (if decide ((s204.reg 7).toNat ≤ (s204.reg 16).toNat) then ({s204 with pc := s204.pc + (16 : Addr)} : CPU) else cpuAdvance s204 4) = _
      simp only [decide_eq_false (show ¬(s204.reg 7).toNat ≤ (s204.reg 16).toNat by rw [v200,((k200 16 (by decide)).trans ((k196 16).trans ((k192 16 (by decide)).trans ((k188 16 (by decide)).trans ((k184 16).trans ((k180 16 (by decide)).trans ((k176 16 (by decide)).trans ((k172 16).trans (arg5 hz))))))))),addrNat bh,addrNat th];omega),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s204.pc + 4#64 = e.base + addr 208 := advanceAt h204.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  exact ⟨⟨u208,s208⟩,⟨by rw [ite_eq_right hz];exact h208,
      ((k204 12).trans ((k200 12 (by decide)).trans ((k196 12).trans ((k192 12 (by decide)).trans ((k188 12 (by decide)).trans ((k184 12).trans ((k180 12 (by decide)).trans ((k176 12 (by decide)).trans ((k172 12).trans arg0))))))))),
      ((k204 5).trans ((k200 5 (by decide)).trans ((k196 5).trans ((k192 5 (by decide)).trans ((k188 5 (by decide)).trans ((k184 5).trans ((k180 5 (by decide)).trans ((k176 5 (by decide)).trans ((k172 5).trans arg1))))))))),
      ((k204 29).trans ((k200 29 (by decide)).trans ((k196 29).trans ((k192 29 (by decide)).trans ((k188 29 (by decide)).trans ((k184 29).trans ((k180 29 (by decide)).trans ((k176 29 (by decide)).trans ((k172 29).trans arg2))))))))),
      ((k204 28).trans ((k200 28 (by decide)).trans ((k196 28).trans ((k192 28 (by decide)).trans ((k188 28 (by decide)).trans ((k184 28).trans ((k180 28 (by decide)).trans ((k176 28 (by decide)).trans ((k172 28).trans arg3))))))))),
      (fun _ => ((k204 6).trans ((k200 6 (by decide)).trans ((k196 6).trans ((k192 6 (by decide)).trans ((k188 6 (by decide)).trans ((k184 6).trans ((k180 6 (by decide)).trans ((k176 6 (by decide)).trans ((k172 6).trans (arg4 hz))))))))))),
      (fun _ => ((k204 16).trans ((k200 16 (by decide)).trans ((k196 16).trans ((k192 16 (by decide)).trans ((k188 16 (by decide)).trans ((k184 16).trans ((k180 16 (by decide)).trans ((k176 16 (by decide)).trans ((k172 16).trans (arg5 hz))))))))))),
      ((m204.trans (m200.trans (m196.trans (m192.trans (m188.trans (m184.trans (m180.trans (m176.trans m172))))))))).trans mem⟩,
    (p172.join (p176.join (p180.join (p184.join (p188.join (p192.join (p196.join (p200.join p204))))))))⟩

end Lantern.Proofs.RISCV64.UpgradeSize
