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

theorem blockPayload (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).payload s →
    ∃ t, (if a.withdrawBytes ≤ a.extent-a.first 112 then (backend e m a).finish t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPayload a .riscv64) := by
  intro s hb hs
  let s692 := s.cpu
  let u692 := s.sail
  obtain ⟨h692,arg0,arg1,mem⟩ := hs
  have vb := he.parent hb
  have withdraw : u64At m (a.table+128) = a.withdrawBytes := by rw [he.layout _ (by decide) (by decide)];simp [Args.field,hb]
  obtain ⟨u696,s696,h696,p692,v692,k692,m692⟩ := loadInput ha he h692 (by decide) (by decide) 5 15 128 (by decide) (tailWide (by decide) (by decide)) (decode692 _ _ h692.ready.board)
    (he.tableWord 128 (by decide) (by decide)) (by rw [arg1];exact addrPlus _ 128) (a.withdrawBytes) (withdraw)
  obtain ⟨u700,s700,h700,p696,v696,k696,m696⟩ := loadInput ha he h696 (by decide) (by decide) 6 15 112 (by decide) (tailWide (by decide) (by decide)) (decode696 _ _ h696.ready.board)
    (he.tableWord 112 (by decide) (by decide)) (by rw [((k692 15 (by decide)).trans arg1)];exact addrPlus _ 112) (a.field 112) (he.layout 112 (by decide) (by decide))
  obtain ⟨u704,s704,h704,p700,v700,k700,m700⟩ := writeReg h700 (by decide) (by decide) (alu 6 6 10 .ADD) (tailWide (by decide) (by decide)) (decode700 _ _ h700.ready.board)
    (lantern_store_size.retireAdd _ _ h700.ready.agree h700.ready.board _ _ _) rfl 6 (by decide) (addr (a.slot 112)) (by change cpuPut (cpuAdvance s700 4) 6 (s700.reg 6 + s700.reg 10) = _;rw [v696,((k696 10 (by decide)).trans ((k692 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u708,s708,h708,p704,v704,k704,m704⟩ := loadInput ha he h704 (by decide) (by decide) 7 10 0 (by decide) (tailWide (by decide) (by decide)) (decode704 _ _ h704.ready.board)
    (he.sizeWord) (by rw [((k700 10 (by decide)).trans ((k696 10 (by decide)).trans ((k692 10 (by decide)).trans arg0)))];exact BitVec.add_zero _) (a.extent) (he.stateSize)
  obtain ⟨u712,s712,h712,p708,v708,k708,m708⟩ := loadInput ha he h708 (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode708 _ _ h708.ready.board)
    (vb.last.word he) (by rw [((k704 6 (by decide)).trans v700)];exact BitVec.add_zero _) (a.first 112) (vb.last.value)
  obtain ⟨u716,s716,h716,p712,v712,k712,m712⟩ := writeReg h712 (by decide) (by decide) (alu 7 7 28 .SUB) (tailWide (by decide) (by decide)) (decode712 _ _ h712.ready.board)
    (lantern_validator_room.retireSub _ _ h712.ready.agree h712.ready.board 7 7 28) rfl 7 (by decide) (addr (a.extent-a.first 112)) (by change cpuPut (cpuAdvance s712 4) 7 (s712.reg 7 - s712.reg 28) = _;rw [((k708 7 (by decide)).trans v704),v708,addrMinus (vb.last.inside)] <;> rfl) rfl
  by_cases ok : a.withdrawBytes ≤ a.extent-a.first 112
  · simp only [ite_eq_left ok]
    obtain ⟨u720,s720,h720,p716,k716,m716⟩ := jumpStep h716 (by decide) (by decide) (br 7 5 148 .BLTU) (tailWide (by decide) (by decide)) (decode716 _ _ h716.ready.board)
      (lantern_store_size.retireBltu _ _ h716.ready.agree h716.ready.board 7 5 (148) (by apply access0_of_mod2; change (s716.pc + addr 148).toNat%2 = 0;rw [h716.ready.pc,BitVec.add_assoc,addrPlus,pcNat h716.ready.code (by decide)];have := h716.ready.code.aligned;omega)) 720 rfl (by
        change (if decide ((s716.reg 7).toNat < (s716.reg 5).toNat) then ({s716 with pc := s716.pc + (148 : Addr)} : CPU) else cpuAdvance s716 4) = _
        simp only [decide_eq_false (show ¬(s716.reg 7).toNat < (s716.reg 5).toNat by rw [v712,((k712 5 (by decide)).trans ((k708 5 (by decide)).trans ((k704 5 (by decide)).trans ((k700 5 (by decide)).trans ((k696 5 (by decide)).trans v692))))),addrNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he.extentLt),addrNat (withdrawLt a)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s716.pc + 4#64 = e.base + addr 720 := advanceAt h716.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u720,s720⟩,⟨h720,
        ((m716.trans (m712.trans (m708.trans (m704.trans (m700.trans (m696.trans m692))))))).trans mem⟩,
      (p692.join (p696.join (p700.join (p704.join (p708.join (p712.join p716))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u864,s864,h864,p716,k716,m716⟩ := jumpStep h716 (by decide) (by decide) (br 7 5 148 .BLTU) (tailWide (by decide) (by decide)) (decode716 _ _ h716.ready.board)
      (lantern_store_size.retireBltu _ _ h716.ready.agree h716.ready.board 7 5 (148) (by apply access0_of_mod2; change (s716.pc + addr 148).toNat%2 = 0;rw [h716.ready.pc,BitVec.add_assoc,addrPlus,pcNat h716.ready.code (by decide)];have := h716.ready.code.aligned;omega)) 864 rfl (by
        change (if decide ((s716.reg 7).toNat < (s716.reg 5).toNat) then ({s716 with pc := s716.pc + (148 : Addr)} : CPU) else cpuAdvance s716 4) = _
        simp only [decide_eq_true (show (s716.reg 7).toNat < (s716.reg 5).toNat by rw [v712,((k712 5 (by decide)).trans ((k708 5 (by decide)).trans ((k704 5 (by decide)).trans ((k700 5 (by decide)).trans ((k696 5 (by decide)).trans v692))))),addrNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he.extentLt),addrNat (withdrawLt a)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h716.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u864,s864⟩,⟨h864,
        ((m716.trans (m712.trans (m708.trans (m704.trans (m700.trans (m696.trans m692))))))).trans mem⟩,
      (p692.join (p696.join (p700.join (p704.join (p708.join (p712.join p716))))))⟩

end Lantern.Proofs.RISCV64.BlockRoom
