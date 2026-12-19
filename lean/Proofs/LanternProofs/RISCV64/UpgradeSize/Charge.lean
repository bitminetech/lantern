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

theorem addQueued (_ha : admitted e m a) {s i n pos} (hp : pos < cap) (hs : charge e m a pos i n s) :
    ∃ t, (if pos+a.width < cap then (backend e m a).advanceAt (pos+a.width) i n t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (if a.other = 0 then addB .riscv64 else addD .riscv64) := by
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [Args.width,ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s252 := s.cpu
    let u252 := s.sail
    have h252 := cur
    obtain ⟨u256,s256,h256,p252,v252,k252,m252⟩ := writeReg h252 (by decide) (by decide) (addi 5 5 96) (tailWide (by decide) (by decide)) (decode252 _ _ h252.ready.board)
      (lantern_store_size.retireAddi _ _ h252.ready.agree h252.ready.board _ _ _) rfl 5 (by decide) (addr (pos+96)) (by
        change cpuPut (cpuAdvance s252 4) 5 (s252.reg 5 + addr 96) = _
        rw [arg1];exact congrArg (cpuPut (cpuAdvance s252 4) 5) (addrPlus pos 96)) rfl
    obtain ⟨u260,s260,h260,p256,v256,k256,m256⟩ := writeReg h256 (by decide) (by decide) (.Make_instruction_I (.ITYPE (0x60, .Regidx 5, .Regidx 7, .SLTIU))) (tailWide (by decide) (by decide)) (decode256 _ _ h256.ready.board)
      (retireSLTIU _ _ h256.ready.agree h256.ready.board 7 5 96) rfl 7 (by decide) (if cap ≤ pos+96 then (1 : Addr) else 0) (by
        change cpuPut (cpuAdvance s256 4) 7 (if (s256.reg 5).toNat < (addr 96).toNat then 1 else 0) = _
        rw [v252,← addrPlus pos 96,addrNat (show 96 < cap by decide)]
        simp only [sumOver pos 96 hp (by decide)]) rfl
    by_cases ok : pos+96 < cap
    · simp only [ite_eq_left ok]
      obtain ⟨u264,s264,h264,p260,k260,m260⟩ := jumpStep h260 (by decide) (by decide) (br 7 0 (28) .BNE) (tailWide (by decide) (by decide)) (decode260 _ _ h260.ready.board)
        (lantern_store_size.retireBne _ _ h260.ready.agree h260.ready.board 7 0 (28) (by decide) (h260.ready.even (by decide) (by decide))) 264 rfl (by
          change (if decide (s260.reg 7 ≠ s260.reg 0) then ({s260 with pc := s260.pc + (28 : Addr)} : CPU) else cpuAdvance s260 4) = _
          simp only [decide_eq_false (show ¬s260.reg 7 ≠ s260.reg 0 by rw [v256,show s260.reg 0 = (0 : Addr) from rfl,ite_eq_right (Nat.not_le.mpr ok)];decide),ite_true,ite_false,Bool.false_eq_true]
          have nxt : s260.pc + 4#64 = e.base + addr 264 := advanceAt h260.ready.pc 4
          unfold cpuAdvance;rw [nxt]) rfl
      exact ⟨⟨u264,s264⟩,⟨by rw [ite_eq_left hz];exact h264,
          ((k260 12).trans ((k256 12 (by decide)).trans ((k252 12 (by decide)).trans arg0))),
          ((k260 5).trans ((k256 5 (by decide)).trans v252)),
          ((k260 29).trans ((k256 29 (by decide)).trans ((k252 29 (by decide)).trans arg2))),
          ((k260 28).trans ((k256 28 (by decide)).trans ((k252 28 (by decide)).trans arg3))),
          (fun ne => False.elim (ne hz)),
          (fun ne => False.elim (ne hz)),
          ((m260.trans (m256.trans m252))).trans mem⟩,
        (p252.join (p256.join p260))⟩
    · simp only [ite_eq_right ok]
      obtain ⟨u288,s288,h288,p260,k260,m260⟩ := jumpStep h260 (by decide) (by decide) (br 7 0 (28) .BNE) (tailWide (by decide) (by decide)) (decode260 _ _ h260.ready.board)
        (lantern_store_size.retireBne _ _ h260.ready.agree h260.ready.board 7 0 (28) (by decide) (h260.ready.even (by decide) (by decide))) 288 rfl (by
          change (if decide (s260.reg 7 ≠ s260.reg 0) then ({s260 with pc := s260.pc + (28 : Addr)} : CPU) else cpuAdvance s260 4) = _
          simp only [decide_eq_true (show s260.reg 7 ≠ s260.reg 0 by rw [v256,show s260.reg 0 = (0 : Addr) from rfl,ite_eq_left (Nat.le_of_not_gt ok)];decide),ite_true,ite_false,Bool.false_eq_true]
          rw [h260.ready.pc,BitVec.add_assoc];rfl) rfl
      exact ⟨⟨u288,s288⟩,⟨h288,
          ((m260.trans (m256.trans m252))).trans mem⟩,
        (p252.join (p256.join p260))⟩
  · simp only [Args.width,ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s208 := s.cpu
    let u208 := s.sail
    have h208 := cur
    obtain ⟨u212,s212,h212,p208,v208,k208,m208⟩ := writeReg h208 (by decide) (by decide) (addi 5 5 192) (tailWide (by decide) (by decide)) (decode208 _ _ h208.ready.board)
      (lantern_store_size.retireAddi _ _ h208.ready.agree h208.ready.board _ _ _) rfl 5 (by decide) (addr (pos+192)) (by
        change cpuPut (cpuAdvance s208 4) 5 (s208.reg 5 + addr 192) = _
        rw [arg1];exact congrArg (cpuPut (cpuAdvance s208 4) 5) (addrPlus pos 192)) rfl
    obtain ⟨u216,s216,h216,p212,v212,k212,m212⟩ := writeReg h212 (by decide) (by decide) (.Make_instruction_I (.ITYPE (0xc0, .Regidx 5, .Regidx 7, .SLTIU))) (tailWide (by decide) (by decide)) (decode212 _ _ h212.ready.board)
      (retireSLTIU _ _ h212.ready.agree h212.ready.board 7 5 192) rfl 7 (by decide) (if cap ≤ pos+192 then (1 : Addr) else 0) (by
        change cpuPut (cpuAdvance s212 4) 7 (if (s212.reg 5).toNat < (addr 192).toNat then 1 else 0) = _
        rw [v208,← addrPlus pos 192,addrNat (show 192 < cap by decide)]
        simp only [sumOver pos 192 hp (by decide)]) rfl
    by_cases ok : pos+192 < cap
    · simp only [ite_eq_left ok]
      obtain ⟨u220,s220,h220,p216,k216,m216⟩ := jumpStep h216 (by decide) (by decide) (br 7 0 (72) .BNE) (tailWide (by decide) (by decide)) (decode216 _ _ h216.ready.board)
        (lantern_store_size.retireBne _ _ h216.ready.agree h216.ready.board 7 0 (72) (by decide) (h216.ready.even (by decide) (by decide))) 220 rfl (by
          change (if decide (s216.reg 7 ≠ s216.reg 0) then ({s216 with pc := s216.pc + (72 : Addr)} : CPU) else cpuAdvance s216 4) = _
          simp only [decide_eq_false (show ¬s216.reg 7 ≠ s216.reg 0 by rw [v212,show s216.reg 0 = (0 : Addr) from rfl,ite_eq_right (Nat.not_le.mpr ok)];decide),ite_true,ite_false,Bool.false_eq_true]
          have nxt : s216.pc + 4#64 = e.base + addr 220 := advanceAt h216.ready.pc 4
          unfold cpuAdvance;rw [nxt]) rfl
      exact ⟨⟨u220,s220⟩,⟨by rw [ite_eq_right hz];exact h220,
          ((k216 12).trans ((k212 12 (by decide)).trans ((k208 12 (by decide)).trans arg0))),
          ((k216 5).trans ((k212 5 (by decide)).trans v208)),
          ((k216 29).trans ((k212 29 (by decide)).trans ((k208 29 (by decide)).trans arg2))),
          ((k216 28).trans ((k212 28 (by decide)).trans ((k208 28 (by decide)).trans arg3))),
          (fun _ => ((k216 6).trans ((k212 6 (by decide)).trans ((k208 6 (by decide)).trans (arg4 hz))))),
          (fun _ => ((k216 16).trans ((k212 16 (by decide)).trans ((k208 16 (by decide)).trans (arg5 hz))))),
          ((m216.trans (m212.trans m208))).trans mem⟩,
        (p208.join (p212.join p216))⟩
    · simp only [ite_eq_right ok]
      obtain ⟨u288,s288,h288,p216,k216,m216⟩ := jumpStep h216 (by decide) (by decide) (br 7 0 (72) .BNE) (tailWide (by decide) (by decide)) (decode216 _ _ h216.ready.board)
        (lantern_store_size.retireBne _ _ h216.ready.agree h216.ready.board 7 0 (72) (by decide) (h216.ready.even (by decide) (by decide))) 288 rfl (by
          change (if decide (s216.reg 7 ≠ s216.reg 0) then ({s216 with pc := s216.pc + (72 : Addr)} : CPU) else cpuAdvance s216 4) = _
          simp only [decide_eq_true (show s216.reg 7 ≠ s216.reg 0 by rw [v212,show s216.reg 0 = (0 : Addr) from rfl,ite_eq_left (Nat.le_of_not_gt ok)];decide),ite_true,ite_false,Bool.false_eq_true]
          rw [h216.ready.pc,BitVec.add_assoc];rfl) rfl
      exact ⟨⟨u288,s288⟩,⟨h288,
          ((m216.trans (m212.trans m208))).trans mem⟩,
        (p208.join (p212.join p216))⟩

end Lantern.Proofs.RISCV64.UpgradeSize
