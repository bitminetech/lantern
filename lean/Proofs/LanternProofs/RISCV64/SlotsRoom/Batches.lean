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

theorem blockBatches (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).crossed s → ∃ t, (backend e m a).row 16 a.batches t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.batches a .riscv64) := by
  intro s  hs
  let s52 := s.cpu
  let u52 := s.sail
  obtain ⟨h52,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨u56,s56,h56,p52,v52,k52,m52⟩ := loadInput ha he h52 (by decide) (by decide) 13 15 8 (by decide) (tailWide (by decide) (by decide)) (decode52 _ _ h52.ready.board)
    (he.shiftWord 8 (by decide)) (by rw [arg2];exact addrPlus _ 8) (batchShift a.preset) (he.batchEq)
  obtain ⟨u60,s60,h60,p56,v56,k56,m56⟩ := writeReg h56 (by decide) (by decide) (alu 6 11 13 .SRL) (tailWide (by decide) (by decide)) (decode56 _ _ h56.ready.board)
    (lantern_validator_room.retireRight _ _ h56.ready.agree h56.ready.board 6 11 13) rfl 6 (by decide) (addr (a.target/2^(batchShift a.preset))) (by change cpuPut (cpuAdvance s56 4) 6 (s56.reg 11 >>> ((s56.reg 13).setWidth 6).toNat) = _;rw [((k52 11 (by decide)).trans arg5),v52,show ((addr (batchShift a.preset)).setWidth 6).toNat = batchShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.targetLt]) rfl
  obtain ⟨u64,s64,h64,p60,v60,k60,m60⟩ := writeReg h60 (by decide) (by decide) (alu 7 12 13 .SRL) (tailWide (by decide) (by decide)) (decode60 _ _ h60.ready.board)
    (lantern_validator_room.retireRight _ _ h60.ready.agree h60.ready.board 7 12 13) rfl 7 (by decide) (addr (a.now/2^(batchShift a.preset))) (by change cpuPut (cpuAdvance s60 4) 7 (s60.reg 12 >>> ((s60.reg 13).setWidth 6).toNat) = _;rw [((k56 12 (by decide)).trans ((k52 12 (by decide)).trans arg6)),((k56 13 (by decide)).trans v52),show ((addr (batchShift a.preset)).setWidth 6).toNat = batchShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.nowLt]) rfl
  have hx : a.target/2^(batchShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.targetLt
  have hy : a.now/2^(batchShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.nowLt
  obtain ⟨u68,s68,h68,p64,v64,k64,m64⟩ := writeReg h64 (by decide) (by decide) (addi 11 0 0) (tailWide (by decide) (by decide)) (decode64 _ _ h64.ready.board)
    (lantern_store_size.retireAddi _ _ h64.ready.agree h64.ready.board _ _ _) rfl 11 (by decide) (addr 0) (rfl) rfl
  by_cases late : past a (batchShift a.preset)
  · simp only [Lantern.Reference.SlotsRoom.batches,correction,ite_eq_left late]
    have eq : a.batches = 0 := (batchSteps a).trans (Nat.sub_eq_zero_of_le (Nat.le_of_lt late))
    obtain ⟨u76,s76,h76,p68,k68,m68⟩ := jumpStep h68 (by decide) (by decide) (br 6 7 8 .BLTU) (tailWide (by decide) (by decide)) (decode68 _ _ h68.ready.board)
      (lantern_store_size.retireBltu _ _ h68.ready.agree h68.ready.board 6 7 (8) (by apply access0_of_mod2; change (s68.pc + addr 8).toNat%2 = 0;rw [h68.ready.pc,BitVec.add_assoc,addrPlus,pcNat h68.ready.code (by decide)];have := h68.ready.code.aligned;omega)) 76 rfl (by
        change (if decide ((s68.reg 6).toNat < (s68.reg 7).toNat) then ({s68 with pc := s68.pc + (8 : Addr)} : CPU) else cpuAdvance s68 4) = _
        simp only [decide_eq_true (show (s68.reg 6).toNat < (s68.reg 7).toNat by rw [((k64 6 (by decide)).trans ((k60 6 (by decide)).trans v56)),((k64 7 (by decide)).trans v60),addrNat hx,addrNat hy];exact late),ite_true,ite_false,Bool.false_eq_true]
        rw [h68.ready.pc,BitVec.add_assoc];rfl) rfl
    obtain ⟨u80,s80,h80,p76,v76,k76,m76⟩ := writeReg h76 (by decide) (by decide) (addi 15 15 16) (tailWide (by decide) (by decide)) (decode76 _ _ h76.ready.board)
      (lantern_store_size.retireAddi _ _ h76.ready.agree h76.ready.board _ _ _) rfl 15 (by decide) (addr (a.table+16)) (by
        change cpuPut (cpuAdvance s76 4) 15 (s76.reg 15 + addr 16) = _
        rw [((k68 15).trans ((k64 15 (by decide)).trans ((k60 15 (by decide)).trans ((k56 15 (by decide)).trans ((k52 15 (by decide)).trans arg2)))))];exact congrArg (cpuPut (cpuAdvance s76 4) 15) (addrPlus _ 16)) rfl
    exact ⟨⟨u80,s80⟩,⟨h80,
        ((k76 10 (by decide)).trans ((k68 10).trans ((k64 10 (by decide)).trans ((k60 10 (by decide)).trans ((k56 10 (by decide)).trans ((k52 10 (by decide)).trans arg0)))))),
        ((k76 14 (by decide)).trans ((k68 14).trans ((k64 14 (by decide)).trans ((k60 14 (by decide)).trans ((k56 14 (by decide)).trans ((k52 14 (by decide)).trans arg1)))))),
        v76,
        ((k76 29 (by decide)).trans ((k68 29).trans ((k64 29 (by decide)).trans ((k60 29 (by decide)).trans ((k56 29 (by decide)).trans ((k52 29 (by decide)).trans arg3)))))),
        ((k76 5 (by decide)).trans ((k68 5).trans ((k64 5 (by decide)).trans ((k60 5 (by decide)).trans ((k56 5 (by decide)).trans ((k52 5 (by decide)).trans arg4)))))),
        ((k76 11 (by decide)).trans ((((k68 11).trans v64)).trans (congrArg addr eq.symm))),
        ((m76.trans (m68.trans (m64.trans (m60.trans (m56.trans m52)))))).trans mem⟩,
      (p52.join (p56.join (p60.join (p64.join (p68.join p76)))))⟩
  · simp only [Lantern.Reference.SlotsRoom.batches,correction,ite_eq_right late]
    have le : a.now/2^(batchShift a.preset) ≤ a.target/2^(batchShift a.preset) := Nat.le_of_not_lt late
    obtain ⟨u72,s72,h72,p68,k68,m68⟩ := jumpStep h68 (by decide) (by decide) (br 6 7 8 .BLTU) (tailWide (by decide) (by decide)) (decode68 _ _ h68.ready.board)
      (lantern_store_size.retireBltu _ _ h68.ready.agree h68.ready.board 6 7 (8) (by apply access0_of_mod2; change (s68.pc + addr 8).toNat%2 = 0;rw [h68.ready.pc,BitVec.add_assoc,addrPlus,pcNat h68.ready.code (by decide)];have := h68.ready.code.aligned;omega)) 72 rfl (by
        change (if decide ((s68.reg 6).toNat < (s68.reg 7).toNat) then ({s68 with pc := s68.pc + (8 : Addr)} : CPU) else cpuAdvance s68 4) = _
        simp only [decide_eq_false (show ¬(s68.reg 6).toNat < (s68.reg 7).toNat by rw [((k64 6 (by decide)).trans ((k60 6 (by decide)).trans v56)),((k64 7 (by decide)).trans v60),addrNat hx,addrNat hy];exact late),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s68.pc + 4#64 = e.base + addr 72 := advanceAt h68.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u76,s76,h76,p72,v72,k72,m72⟩ := writeReg h72 (by decide) (by decide) (alu 11 6 7 .SUB) (tailWide (by decide) (by decide)) (decode72 _ _ h72.ready.board)
      (lantern_validator_room.retireSub _ _ h72.ready.agree h72.ready.board 11 6 7) rfl 11 (by decide) (addr (a.batches)) (by change cpuPut (cpuAdvance s72 4) 11 (s72.reg 6 - s72.reg 7) = _;rw [((k68 6).trans ((k64 6 (by decide)).trans ((k60 6 (by decide)).trans v56))),((k68 7).trans ((k64 7 (by decide)).trans v60)),addrMinus le,← batchSteps a] <;> rfl) rfl
    obtain ⟨u80,s80,h80,p76,v76,k76,m76⟩ := writeReg h76 (by decide) (by decide) (addi 15 15 16) (tailWide (by decide) (by decide)) (decode76 _ _ h76.ready.board)
      (lantern_store_size.retireAddi _ _ h76.ready.agree h76.ready.board _ _ _) rfl 15 (by decide) (addr (a.table+16)) (by
        change cpuPut (cpuAdvance s76 4) 15 (s76.reg 15 + addr 16) = _
        rw [((k72 15 (by decide)).trans ((k68 15).trans ((k64 15 (by decide)).trans ((k60 15 (by decide)).trans ((k56 15 (by decide)).trans ((k52 15 (by decide)).trans arg2))))))];exact congrArg (cpuPut (cpuAdvance s76 4) 15) (addrPlus _ 16)) rfl
    exact ⟨⟨u80,s80⟩,⟨h80,
        ((k76 10 (by decide)).trans ((k72 10 (by decide)).trans ((k68 10).trans ((k64 10 (by decide)).trans ((k60 10 (by decide)).trans ((k56 10 (by decide)).trans ((k52 10 (by decide)).trans arg0))))))),
        ((k76 14 (by decide)).trans ((k72 14 (by decide)).trans ((k68 14).trans ((k64 14 (by decide)).trans ((k60 14 (by decide)).trans ((k56 14 (by decide)).trans ((k52 14 (by decide)).trans arg1))))))),
        v76,
        ((k76 29 (by decide)).trans ((k72 29 (by decide)).trans ((k68 29).trans ((k64 29 (by decide)).trans ((k60 29 (by decide)).trans ((k56 29 (by decide)).trans ((k52 29 (by decide)).trans arg3))))))),
        ((k76 5 (by decide)).trans ((k72 5 (by decide)).trans ((k68 5).trans ((k64 5 (by decide)).trans ((k60 5 (by decide)).trans ((k56 5 (by decide)).trans ((k52 5 (by decide)).trans arg4))))))),
        ((k76 11 (by decide)).trans v72),
        ((m76.trans (m72.trans (m68.trans (m64.trans (m60.trans (m56.trans m52))))))).trans mem⟩,
      (p52.join (p56.join (p60.join (p64.join (p68.join (p72.join p76))))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom
