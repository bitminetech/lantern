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

theorem blockEpochs (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).floorOk s → ∃ t, (backend e m a).crossed t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.epochs a .riscv64) := by
  intro s  hs
  let s20 := s.cpu
  let u20 := s.sail
  obtain ⟨h20,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u24,s24,h24,p20,v20,k20,m20⟩ := loadInput ha he h20 (by decide) (by decide) 11 11 0 (by decide) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
    (he.slotWord) (by rw [arg4];exact BitVec.add_zero _) (a.target) (he.targetEq)
  obtain ⟨u28,s28,h28,p24,v24,k24,m24⟩ := loadInput ha he h24 (by decide) (by decide) 12 10 48 (by decide) (tailWide (by decide) (by decide)) (decode24 _ _ h24.ready.board)
    (he.nowWord) (by rw [((k20 10 (by decide)).trans arg0)];exact addrPlus _ 48) (a.now) (he.nowEq)
  obtain ⟨u32,s32,h32,p28,v28,k28,m28⟩ := loadInput ha he h28 (by decide) (by decide) 13 15 0 (by decide) (tailWide (by decide) (by decide)) (decode28 _ _ h28.ready.board)
    (show Grant a false a.table from he.shiftWord 0 (by decide)) (by rw [((k24 15 (by decide)).trans ((k20 15 (by decide)).trans arg2))];exact BitVec.add_zero _) (epochShift a.preset) (he.epochEq)
  obtain ⟨u36,s36,h36,p32,v32,k32,m32⟩ := writeReg h32 (by decide) (by decide) (alu 6 11 13 .SRL) (tailWide (by decide) (by decide)) (decode32 _ _ h32.ready.board)
    (lantern_validator_room.retireRight _ _ h32.ready.agree h32.ready.board 6 11 13) rfl 6 (by decide) (addr (a.target/2^(epochShift a.preset))) (by change cpuPut (cpuAdvance s32 4) 6 (s32.reg 11 >>> ((s32.reg 13).setWidth 6).toNat) = _;rw [((k28 11 (by decide)).trans ((k24 11 (by decide)).trans v20)),v28,show ((addr (epochShift a.preset)).setWidth 6).toNat = epochShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.targetLt]) rfl
  obtain ⟨u40,s40,h40,p36,v36,k36,m36⟩ := writeReg h36 (by decide) (by decide) (alu 7 12 13 .SRL) (tailWide (by decide) (by decide)) (decode36 _ _ h36.ready.board)
    (lantern_validator_room.retireRight _ _ h36.ready.agree h36.ready.board 7 12 13) rfl 7 (by decide) (addr (a.now/2^(epochShift a.preset))) (by change cpuPut (cpuAdvance s36 4) 7 (s36.reg 12 >>> ((s36.reg 13).setWidth 6).toNat) = _;rw [((k32 12 (by decide)).trans ((k28 12 (by decide)).trans v24)),((k32 13 (by decide)).trans v28),show ((addr (epochShift a.preset)).setWidth 6).toNat = epochShift a.preset from by cases a.preset <;> rfl,rightShift _ _ he.nowLt]) rfl
  have hx : a.target/2^(epochShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.targetLt
  have hy : a.now/2^(epochShift a.preset) < cap := Nat.lt_of_le_of_lt (Nat.div_le_self ..) he.nowLt
  obtain ⟨u44,s44,h44,p40,v40,k40,m40⟩ := writeReg h40 (by decide) (by decide) (addi 5 0 0) (tailWide (by decide) (by decide)) (decode40 _ _ h40.ready.board)
    (lantern_store_size.retireAddi _ _ h40.ready.agree h40.ready.board _ _ _) rfl 5 (by decide) (addr 0) (rfl) rfl
  by_cases late : past a (epochShift a.preset)
  · simp only [Lantern.Reference.SlotsRoom.epochs,correction,ite_eq_left late]
    have eq : a.epochs = 0 := (epochSteps he).trans (Nat.sub_eq_zero_of_le (Nat.le_of_lt late))
    obtain ⟨u52,s52,h52,p44,k44,m44⟩ := jumpStep h44 (by decide) (by decide) (br 6 7 8 .BLTU) (tailWide (by decide) (by decide)) (decode44 _ _ h44.ready.board)
      (lantern_store_size.retireBltu _ _ h44.ready.agree h44.ready.board 6 7 (8) (by apply access0_of_mod2; change (s44.pc + addr 8).toNat%2 = 0;rw [h44.ready.pc,BitVec.add_assoc,addrPlus,pcNat h44.ready.code (by decide)];have := h44.ready.code.aligned;omega)) 52 rfl (by
        change (if decide ((s44.reg 6).toNat < (s44.reg 7).toNat) then ({s44 with pc := s44.pc + (8 : Addr)} : CPU) else cpuAdvance s44 4) = _
        simp only [decide_eq_true (show (s44.reg 6).toNat < (s44.reg 7).toNat by rw [((k40 6 (by decide)).trans ((k36 6 (by decide)).trans v32)),((k40 7 (by decide)).trans v36),addrNat hx,addrNat hy];exact late),ite_true,ite_false,Bool.false_eq_true]
        rw [h44.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u52,s52⟩,⟨h52,
        ((k44 10).trans ((k40 10 (by decide)).trans ((k36 10 (by decide)).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10 (by decide)).trans arg0))))))),
        ((k44 14).trans ((k40 14 (by decide)).trans ((k36 14 (by decide)).trans ((k32 14 (by decide)).trans ((k28 14 (by decide)).trans ((k24 14 (by decide)).trans ((k20 14 (by decide)).trans arg1))))))),
        ((k44 15).trans ((k40 15 (by decide)).trans ((k36 15 (by decide)).trans ((k32 15 (by decide)).trans ((k28 15 (by decide)).trans ((k24 15 (by decide)).trans ((k20 15 (by decide)).trans arg2))))))),
        ((k44 29).trans ((k40 29 (by decide)).trans ((k36 29 (by decide)).trans ((k32 29 (by decide)).trans ((k28 29 (by decide)).trans ((k24 29 (by decide)).trans ((k20 29 (by decide)).trans arg3))))))),
        ((((k44 5).trans v40)).trans (congrArg addr eq.symm)),
        ((k44 11).trans ((k40 11 (by decide)).trans ((k36 11 (by decide)).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans v20)))))),
        ((k44 12).trans ((k40 12 (by decide)).trans ((k36 12 (by decide)).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans v24))))),
        ((m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans m20))))))).trans mem⟩,
      (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join p44))))))⟩
  · simp only [Lantern.Reference.SlotsRoom.epochs,correction,ite_eq_right late]
    have le : a.now/2^(epochShift a.preset) ≤ a.target/2^(epochShift a.preset) := Nat.le_of_not_lt late
    obtain ⟨u48,s48,h48,p44,k44,m44⟩ := jumpStep h44 (by decide) (by decide) (br 6 7 8 .BLTU) (tailWide (by decide) (by decide)) (decode44 _ _ h44.ready.board)
      (lantern_store_size.retireBltu _ _ h44.ready.agree h44.ready.board 6 7 (8) (by apply access0_of_mod2; change (s44.pc + addr 8).toNat%2 = 0;rw [h44.ready.pc,BitVec.add_assoc,addrPlus,pcNat h44.ready.code (by decide)];have := h44.ready.code.aligned;omega)) 48 rfl (by
        change (if decide ((s44.reg 6).toNat < (s44.reg 7).toNat) then ({s44 with pc := s44.pc + (8 : Addr)} : CPU) else cpuAdvance s44 4) = _
        simp only [decide_eq_false (show ¬(s44.reg 6).toNat < (s44.reg 7).toNat by rw [((k40 6 (by decide)).trans ((k36 6 (by decide)).trans v32)),((k40 7 (by decide)).trans v36),addrNat hx,addrNat hy];exact late),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s44.pc + 4#64 = e.base + addr 48 := advanceAt h44.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u52,s52,h52,p48,v48,k48,m48⟩ := writeReg h48 (by decide) (by decide) (alu 5 6 7 .SUB) (tailWide (by decide) (by decide)) (decode48 _ _ h48.ready.board)
      (lantern_validator_room.retireSub _ _ h48.ready.agree h48.ready.board 5 6 7) rfl 5 (by decide) (addr (a.epochs)) (by change cpuPut (cpuAdvance s48 4) 5 (s48.reg 6 - s48.reg 7) = _;rw [((k44 6).trans ((k40 6 (by decide)).trans ((k36 6 (by decide)).trans v32))),((k44 7).trans ((k40 7 (by decide)).trans v36)),addrMinus le,← epochSteps he] <;> rfl) rfl
    exact ⟨⟨u52,s52⟩,⟨h52,
        ((k48 10 (by decide)).trans ((k44 10).trans ((k40 10 (by decide)).trans ((k36 10 (by decide)).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10 (by decide)).trans ((k20 10 (by decide)).trans arg0)))))))),
        ((k48 14 (by decide)).trans ((k44 14).trans ((k40 14 (by decide)).trans ((k36 14 (by decide)).trans ((k32 14 (by decide)).trans ((k28 14 (by decide)).trans ((k24 14 (by decide)).trans ((k20 14 (by decide)).trans arg1)))))))),
        ((k48 15 (by decide)).trans ((k44 15).trans ((k40 15 (by decide)).trans ((k36 15 (by decide)).trans ((k32 15 (by decide)).trans ((k28 15 (by decide)).trans ((k24 15 (by decide)).trans ((k20 15 (by decide)).trans arg2)))))))),
        ((k48 29 (by decide)).trans ((k44 29).trans ((k40 29 (by decide)).trans ((k36 29 (by decide)).trans ((k32 29 (by decide)).trans ((k28 29 (by decide)).trans ((k24 29 (by decide)).trans ((k20 29 (by decide)).trans arg3)))))))),
        v48,
        ((k48 11 (by decide)).trans ((k44 11).trans ((k40 11 (by decide)).trans ((k36 11 (by decide)).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans v20))))))),
        ((k48 12 (by decide)).trans ((k44 12).trans ((k40 12 (by decide)).trans ((k36 12 (by decide)).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans v24)))))),
        ((m48.trans (m44.trans (m40.trans (m36.trans (m32.trans (m28.trans (m24.trans m20)))))))).trans mem⟩,
      (p20.join (p24.join (p28.join (p32.join (p36.join (p40.join (p44.join p48)))))))⟩

end Lantern.Proofs.RISCV64.SlotsRoom
