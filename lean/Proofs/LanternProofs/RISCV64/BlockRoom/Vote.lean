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

theorem blockVote (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).vote s →
    ∃ t, (if a.room 0 72 1 then (backend e m a).legacy t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksVote a .riscv64) := by
  intro s  hs
  let s8 := s.cpu
  let u8 := s.sail
  obtain ⟨h8,arg0,arg1,arg2,mem⟩ := hs
  have vp := he.vote
  have capacity : a.room 0 72 1 ↔ (a.count 0+1)*9 ≤ a.space 0 / 8 := (wordCapacity a 0 9 1).symm
  simp only [capacity]
  obtain ⟨u12,s12,h12,p8,v8,k8,m8⟩ := writeReg h8 (by decide) (by decide) (addi 5 0 1) (tailWide (by decide) (by decide)) (decode8 _ _ h8.ready.board)
    (lantern_store_size.retireAddi _ _ h8.ready.agree h8.ready.board _ _ _) rfl 5 (by decide) (addr 1) (rfl) rfl
  obtain ⟨u16,s16,h16,p12,v12,k12,m12⟩ := loadInput ha he h12 (by decide) (by decide) 6 15 0 (by decide) (tailWide (by decide) (by decide)) (decode12 _ _ h12.ready.board)
    (he.tableWord 0 (by decide) (by decide)) (by rw [((k8 15 (by decide)).trans arg2)];exact BitVec.add_zero _) (a.field 0) (he.layout 0 (by decide) (by decide))
  obtain ⟨u20,s20,h20,p16,v16,k16,m16⟩ := writeReg h16 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode16 _ _ h16.ready.board)
    (lantern_store_size.retireAdd _ _ h16.ready.agree h16.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 0)) (by change cpuPut (cpuAdvance s16 4) 6 (s16.reg 6 + s16.reg 10) = _;rw [v12,((k12 10 (by decide)).trans ((k8 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u24,s24,h24,p20,v20,k20,m20⟩ := loadInput ha he h20 (by decide) (by decide) 7 15 8 (by decide) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
    (he.tableWord 8 (by decide) (by decide)) (by rw [((k16 15 (by decide)).trans ((k12 15 (by decide)).trans ((k8 15 (by decide)).trans arg2)))];exact addrPlus _ 8) (a.field 8) (he.layout 8 (by decide) (by decide))
  obtain ⟨u28,s28,h28,p24,v24,k24,m24⟩ := writeReg h24 (by decide) (by decide) (alu 7 7 10 .ADD) (tailWide (by decide) (by decide)) (decode24 _ _ h24.ready.board)
    (lantern_store_size.retireAdd _ _ h24.ready.agree h24.ready.board _ _ _) rfl 7 (by decide) (addr (a.slot 8)) (by change cpuPut (cpuAdvance s24 4) 7 (s24.reg 7 + s24.reg 10) = _;rw [v20,((k20 10 (by decide)).trans ((k16 10 (by decide)).trans ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u32,s32,h32,p28,v28,k28,m28⟩ := loadInput ha he h28 (by decide) (by decide) 7 7 0 (by decide) (tailWide (by decide) (by decide)) (decode28 _ _ h28.ready.board)
    (vp.stop.word he) (by rw [v24];exact BitVec.add_zero _) (a.first 8) (vp.stop.value)
  obtain ⟨u36,s36,h36,p32,v32,k32,m32⟩ := loadInput ha he h32 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode32 _ _ h32.ready.board)
    (vp.start.word he) (by rw [((k28 6 (by decide)).trans ((k24 6 (by decide)).trans ((k20 6 (by decide)).trans v16)))];exact BitVec.add_zero _) (a.first 0) (vp.start.value)
  obtain ⟨u40,s40,h40,p36,v36,k36,m36⟩ := writeReg h36 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode36 _ _ h36.ready.board)
    (lantern_validator_room.retireSub _ _ h36.ready.agree h36.ready.board 7 7 28) rfl 7 (by decide) (addr (a.space 0)) (by change cpuPut (cpuAdvance s36 4) 7 (s36.reg 7 - s36.reg 28) = _;rw [((k32 7 (by decide)).trans v28),v32,addrMinus (vp.ordered)] <;> rfl) rfl
  obtain ⟨u44,s44,h44,p40,v40,k40,m40⟩ := loadInput ha he h40 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode40 _ _ h40.ready.board)
    (vp.word he) (by rw [((k36 6 (by decide)).trans ((k32 6 (by decide)).trans ((k28 6 (by decide)).trans ((k24 6 (by decide)).trans ((k20 6 (by decide)).trans v16)))))];exact addrPlus _ 8) (a.count 0) (vp.count)
  obtain ⟨u48,s48,h48,p44,v44,k44,m44⟩ := writeReg h44 (by decide) (by decide) (alu 28 28 5 .ADD) (tailWide (by decide) (by decide)) (decode44 _ _ h44.ready.board)
    (lantern_store_size.retireAdd _ _ h44.ready.agree h44.ready.board _ _ _) rfl 28 (by decide) (addr (a.count 0+1)) (by change cpuPut (cpuAdvance s44 4) 28 (s44.reg 28 + s44.reg 5) = _;rw [v40,((k40 5 (by decide)).trans ((k36 5 (by decide)).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5 (by decide)).trans ((k20 5 (by decide)).trans ((k16 5 (by decide)).trans ((k12 5 (by decide)).trans v8)))))))),addrPlus] <;> rfl) rfl
  obtain ⟨u52,s52,h52,p48,v48,k48,m48⟩ := writeReg h48 (by decide) (by decide) (shift 7 7 3 .SRLI) (tailWide (by decide) (by decide)) (decode48 _ _ h48.ready.board)
    (lantern_store_size.retireSrl _ _ h48.ready.agree h48.ready.board 7 7 3) rfl 7 (by decide) (addr (a.space 0 / 8)) (by change cpuPut (cpuAdvance s48 4) 7 (s48.reg 7 >>> 3) = _;rw [((k44 7 (by decide)).trans ((k40 7 (by decide)).trans v36)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) rfl
  obtain ⟨u56,s56,h56,p52,v52,k52,m52⟩ := writeReg h52 (by decide) (by decide) (addi 6 0 9) (tailWide (by decide) (by decide)) (decode52 _ _ h52.ready.board)
    (lantern_store_size.retireAddi _ _ h52.ready.agree h52.ready.board _ _ _) rfl 6 (by decide) (addr 9) (rfl) rfl
  obtain ⟨u60,s60,h60,p56,v56,k56,m56⟩ := writeReg h56 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 6,.Regidx 28,.Regidx 28,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode56 _ _ h56.ready.board)
    (retireTimes h56.ready 28 28 6) rfl 28 (by decide) (addr ((a.count 0+1)*9)) (by change cpuPut (cpuAdvance s56 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s56.reg 28) (s56.reg 6) .Low) = _;rw [((k52 28 (by decide)).trans ((k48 28 (by decide)).trans v44)),v52,lowMul,addrMul] <;> rfl) rfl
  by_cases ok : (a.count 0+1)*9 ≤ a.space 0 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨u64,s64,h64,p60,k60,m60⟩ := jumpStep h60 (by decide) (by decide) (br 7 28 804 .BLTU) (tailWide (by decide) (by decide)) (decode60 _ _ h60.ready.board)
      (lantern_store_size.retireBltu _ _ h60.ready.agree h60.ready.board 7 28 (804) (by apply access0_of_mod2; change (s60.pc + addr 804).toNat%2 = 0;rw [h60.ready.pc,BitVec.add_assoc,addrPlus,pcNat h60.ready.code (by decide)];have := h60.ready.code.aligned;omega)) 64 rfl (by
        change (if decide ((s60.reg 7).toNat < (s60.reg 28).toNat) then ({s60 with pc := s60.pc + (804 : Addr)} : CPU) else cpuAdvance s60 4) = _
        simp only [decide_eq_false (show ¬(s60.reg 7).toNat < (s60.reg 28).toNat by rw [((k56 7 (by decide)).trans ((k52 7 (by decide)).trans v48)),v56,addrNat (vp.wordsLt he),addrNat (need0 he vp)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s60.pc + 4#64 = e.base + addr 64 := advanceAt h60.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u64,s64⟩,⟨h64,
        ((k60 10).trans ((k56 10 (by decide)).trans ((k52 10 (by decide)).trans ((k48 10 (by decide)).trans ((k44 10 (by decide)).trans ((k40 10 (by decide)).trans ((k36 10 (by decide)).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10 (by decide)).trans ((k16 10 (by decide)).trans ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans arg0)))))))))))))),
        ((k60 11).trans ((k56 11 (by decide)).trans ((k52 11 (by decide)).trans ((k48 11 (by decide)).trans ((k44 11 (by decide)).trans ((k40 11 (by decide)).trans ((k36 11 (by decide)).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans ((k20 11 (by decide)).trans ((k16 11 (by decide)).trans ((k12 11 (by decide)).trans ((k8 11 (by decide)).trans arg1)))))))))))))),
        ((k60 15).trans ((k56 15 (by decide)).trans ((k52 15 (by decide)).trans ((k48 15 (by decide)).trans ((k44 15 (by decide)).trans ((k40 15 (by decide)).trans ((k36 15 (by decide)).trans ((k32 15 (by decide)).trans ((k28 15 (by decide)).trans ((k24 15 (by decide)).trans ((k20 15 (by decide)).trans ((k16 15 (by decide)).trans ((k12 15 (by decide)).trans ((k8 15 (by decide)).trans arg2)))))))))))))),
        ((m60.trans (m56.trans (m52.trans (m48.trans (m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans (m20.trans (m16.trans (m12.trans m8)))))))))))))).trans mem⟩,
      (p8.join (p12.join (p16.join (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join (p44.join (p48.join (p52.join (p56.join p60)))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p60,k60,m60⟩ := jumpStep h60 (by decide) (by decide) (br 7 28 804 .BLTU) (tailWide (by decide) (by decide)) (decode60 _ _ h60.ready.board)
      (lantern_store_size.retireBltu _ _ h60.ready.agree h60.ready.board 7 28 (804) (by apply access0_of_mod2; change (s60.pc + addr 804).toNat%2 = 0;rw [h60.ready.pc,BitVec.add_assoc,addrPlus,pcNat h60.ready.code (by decide)];have := h60.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s60.reg 7).toNat < (s60.reg 28).toNat) then ({s60 with pc := s60.pc + (804 : Addr)} : CPU) else cpuAdvance s60 4) = _
        simp only [decide_eq_true (show (s60.reg 7).toNat < (s60.reg 28).toNat by rw [((k56 7 (by decide)).trans ((k52 7 (by decide)).trans v48)),v56,addrNat (vp.wordsLt he),addrNat (need0 he vp)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h60.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m60.trans (m56.trans (m52.trans (m48.trans (m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans (m20.trans (m16.trans (m12.trans m8)))))))))))))).trans mem⟩,
      (p8.join (p12.join (p16.join (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join (p44.join (p48.join (p52.join (p56.join p60)))))))))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
