import LanternProofs.BlockRoom.Backend
import LanternProofs.RISCV64.BlockRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockBalances (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).balances s →
    ∃ t, (if a.room 16 8 a.extra then (backend e m a).phase t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBalances a .riscv64) := by
  intro s hl hs
  let s128 := s.cpu
  let u128 := s.sail
  obtain ⟨h128,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := vr.balances
  have capacity : a.room 16 8 a.extra ↔ (a.count 16+a.extra)*8 ≤ a.space 16 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨u132,s132,h132,p128,v128,k128,m128⟩ := loadInput ha he h128 (by decide) (by decide) 6 15 16 (by decide) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
    (he.tableWord 16 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 16) (a.field 16) (he.layout 16 (by decide) (by decide))
  obtain ⟨u136,s136,h136,p132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode132 _ _ h132.ready.board)
    (lantern_store_size.retireAdd _ _ h132.ready.agree h132.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 16)) (by change cpuPut (cpuAdvance s132 4) 6 (s132.reg 6 + s132.reg 10) = _;rw [v128,((k128 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u140,s140,h140,p136,v136,k136,m136⟩ := loadInput ha he h136 (by decide) (by decide) 7 15 24 (by decide) (tailWide (by decide) (by decide)) (decode136 _ _ h136.ready.board)
    (he.tableWord 24 (by decide) (by decide)) (by rw [((k132 15 (by decide)).trans ((k128 15 (by decide)).trans arg2))];exact addrPlus _ 24) (a.field 24) (he.layout 24 (by decide) (by decide))
  obtain ⟨u144,s144,h144,p140,v140,k140,m140⟩ := writeReg h140 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
    (lantern_store_size.retireAdd _ _ h140.ready.agree h140.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 24)) (by change cpuPut (cpuAdvance s140 4) 7 (s140.reg 7 + s140.reg 10) = _;rw [v136,((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10 (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u148,s148,h148,p144,v144,k144,m144⟩ := loadInput ha he h144 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode144 _ _ h144.ready.board)
    (vp.stop.word he) (by rw [v140];exact BitVec.add_zero _) (a.first 24) (vp.stop.value)
  obtain ⟨u152,s152,h152,p148,v148,k148,m148⟩ := loadInput ha he h148 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode148 _ _ h148.ready.board)
    (vp.start.word he) (by rw [((k144 6 (by decide)).trans ((k140 6 (by decide)).trans ((k136 6 (by decide)).trans v132)))];exact BitVec.add_zero _) (a.first 16) (vp.start.value)
  obtain ⟨u156,s156,h156,p152,v152,k152,m152⟩ := writeReg h152 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode152 _ _ h152.ready.board)
    (lantern_validator_room.retireSub _ _ h152.ready.agree h152.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 16)) (by change cpuPut (cpuAdvance s152 4) 7 (s152.reg 7 - s152.reg 28) = _;rw [((k148 7 (by decide)).trans v144),v148,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u160,s160,h160,p156,v156,k156,m156⟩ := loadInput ha he h156 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode156 _ _ h156.ready.board)
    (vp.word he) (by rw [((k152 6 (by decide)).trans ((k148 6 (by decide)).trans ((k144 6 (by decide)).trans ((k140 6 (by decide)).trans ((k136 6 (by decide)).trans v132)))))];exact addrPlus _ 8) (a.count 16) (vp.count)
  obtain ⟨u164,s164,h164,p160,v160,k160,m160⟩ := writeReg h160 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode160 _ _ h160.ready.board)
    (lantern_store_size.retireAdd _ _ h160.ready.agree h160.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 16+a.extra)) (by change cpuPut (cpuAdvance s160 4) 28 (s160.reg 28 + s160.reg 5) = _;rw [v156,((k156 5 (by decide)).trans ((k152 5 (by decide)).trans ((k148 5 (by decide)).trans ((k144 5 (by decide)).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5 (by decide)).trans arg3)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u168,s168,h168,p164,v164,k164,m164⟩ := writeReg h164 (by decide) (by decide) (addi 6 0 8) (tailWide (by decide) (by decide)) (decode164 _ _ h164.ready.board)
    (lantern_store_size.retireAddi _ _ h164.ready.agree h164.ready.board _ _ _) rfl 6 (by decide) (addr 8) (rfl) rfl
  obtain ⟨u172,s172,h172,p168,v168,k168,m168⟩ := writeReg h168 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode168 _ _ h168.ready.board)
    (retireTimes h168.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 16+a.extra)*8)) (by change cpuPut (cpuAdvance s168 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s168.reg 28) (s168.reg 6) .Low) = _;rw [((k164 28 (by decide)).trans v160),v164,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 16+a.extra)*8 ≤ a.space 16
  · simp only [ite_eq_left ok]
    obtain ⟨u176,s176,h176,p172,k172,m172⟩ := jumpStep h172 (by decide) (by decide) (br 7 28 692 .BLTU) (tailWide (by decide) (by decide)) (decode172 _ _ h172.ready.board)
      (lantern_store_size.retireBltu _ _ h172.ready.agree h172.ready.board 7 28 (692) (by apply access0_of_mod2; change (s172.pc + addr 692).toNat%2 = 0;rw [h172.ready.pc,BitVec.add_assoc,addrPlus,pcNat h172.ready.code (by decide)];have := h172.ready.code.aligned;omega)) 176 rfl (by
        change (if decide ((s172.reg 7).toNat < (s172.reg 28).toNat) then ({s172 with pc := s172.pc + (692 : Addr)} : CPU) else cpuAdvance s172 4) = _
        simp only [decide_eq_false (show ¬(s172.reg 7).toNat < (s172.reg 28).toNat by rw [((k168 7 (by decide)).trans ((k164 7 (by decide)).trans ((k160 7 (by decide)).trans ((k156 7 (by decide)).trans v152)))),v168,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=16) (n:=8) (by decide) (Or.inl (by decide)) (by decide))];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s172.pc + 4#64 = e.base + addr 176 := advanceAt h172.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u176,s176⟩,⟨h176,
        ((k172 10).trans ((k168 10 (by decide)).trans ((k164 10 (by decide)).trans ((k160 10 (by decide)).trans ((k156 10 (by decide)).trans ((k152 10 (by decide)).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans ((k140 10 (by decide)).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10 (by decide)).trans arg0)))))))))))),
        ((k172 11).trans ((k168 11 (by decide)).trans ((k164 11 (by decide)).trans ((k160 11 (by decide)).trans ((k156 11 (by decide)).trans ((k152 11 (by decide)).trans ((k148 11 (by decide)).trans ((k144 11 (by decide)).trans ((k140 11 (by decide)).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans ((k128 11 (by decide)).trans arg1)))))))))))),
        ((k172 15).trans ((k168 15 (by decide)).trans ((k164 15 (by decide)).trans ((k160 15 (by decide)).trans ((k156 15 (by decide)).trans ((k152 15 (by decide)).trans ((k148 15 (by decide)).trans ((k144 15 (by decide)).trans ((k140 15 (by decide)).trans ((k136 15 (by decide)).trans ((k132 15 (by decide)).trans ((k128 15 (by decide)).trans arg2)))))))))))),
        ((k172 5).trans ((k168 5 (by decide)).trans ((k164 5 (by decide)).trans ((k160 5 (by decide)).trans ((k156 5 (by decide)).trans ((k152 5 (by decide)).trans ((k148 5 (by decide)).trans ((k144 5 (by decide)).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5 (by decide)).trans arg3)))))))))))),
        ((m172.trans (m168.trans (m164.trans (m160.trans (m156.trans (m152.trans (m148.trans (m144.trans (m140.trans (m136.trans (m132.trans m128)))))))))))).trans mem⟩,
      (p128.join (p132.join (p136.join (p140.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join (p168.join p172)))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p172,k172,m172⟩ := jumpStep h172 (by decide) (by decide) (br 7 28 692 .BLTU) (tailWide (by decide) (by decide)) (decode172 _ _ h172.ready.board)
      (lantern_store_size.retireBltu _ _ h172.ready.agree h172.ready.board 7 28 (692) (by apply access0_of_mod2; change (s172.pc + addr 692).toNat%2 = 0;rw [h172.ready.pc,BitVec.add_assoc,addrPlus,pcNat h172.ready.code (by decide)];have := h172.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s172.reg 7).toNat < (s172.reg 28).toNat) then ({s172 with pc := s172.pc + (692 : Addr)} : CPU) else cpuAdvance s172 4) = _
        simp only [decide_eq_true (show (s172.reg 7).toNat < (s172.reg 28).toNat by rw [((k168 7 (by decide)).trans ((k164 7 (by decide)).trans ((k160 7 (by decide)).trans ((k156 7 (by decide)).trans v152)))),v168,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=16) (n:=8) (by decide) (Or.inl (by decide)) (by decide))];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h172.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m172.trans (m168.trans (m164.trans (m160.trans (m156.trans (m152.trans (m148.trans (m144.trans (m140.trans (m136.trans (m132.trans m128)))))))))))).trans mem⟩,
      (p128.join (p132.join (p136.join (p140.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join (p168.join p172)))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
