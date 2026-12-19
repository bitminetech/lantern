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

theorem blockGrowth (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps ≤ z.row.limit → (backend e m a).atNeed h steps z s →
    ∃ t, (if steps*z.row.growth ≤ z.free then (backend e m a).onward h t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (checkNeed a h .riscv64) := by
  intro s h steps z rs cur bound hs
  let s136 := s.cpu
  let u136 := s.sail
  obtain ⟨h136,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨u140,s140,h140,p136,v136,k136,m136⟩ := loadInput ha he h136 (by decide) (by decide) 31 15 24 (by decide) (tailWide (by decide) (by decide)) (decode136 _ _ h136.ready.board)
    (cur.tableWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 24) (z.row.growth) (cur.loaded.growth)
  obtain ⟨u144,s144,h144,p140,v140,k140,m140⟩ := writeReg h140 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 11,.Regidx 31,.Regidx 31,lantern_store_size.mulOp))) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
    (retireTimes h140.ready 31 31 11) rfl 31 (by decide) (addr (steps*z.row.growth)) (by change cpuPut (cpuAdvance s140 4) 31 (mult_to_bits_half (l := 64) .Signed .Signed (s140.reg 31) (s140.reg 11) .Low) = _;rw [v136,((k136 11 (by decide)).trans arg5),lowMul,addrMul,Nat.mul_comm z.row.growth steps] <;> rfl) rfl
  by_cases ok : steps*z.row.growth ≤ z.free
  · simp only [ite_eq_left ok]
    obtain ⟨u148,s148,h148,p144,k144,m144⟩ := jumpStep h144 (by decide) (by decide) (br 28 31 136 .BLTU) (tailWide (by decide) (by decide)) (decode144 _ _ h144.ready.board)
      (lantern_store_size.retireBltu _ _ h144.ready.agree h144.ready.board 28 31 (136) (by apply access0_of_mod2; change (s144.pc + addr 136).toNat%2 = 0;rw [h144.ready.pc,BitVec.add_assoc,addrPlus,pcNat h144.ready.code (by decide)];have := h144.ready.code.aligned;omega)) 148 rfl (by
        change (if decide ((s144.reg 28).toNat < (s144.reg 31).toNat) then ({s144 with pc := s144.pc + (136 : Addr)} : CPU) else cpuAdvance s144 4) = _
        simp only [decide_eq_false (show ¬(s144.reg 28).toNat < (s144.reg 31).toNat by rw [((k140 28 (by decide)).trans ((k136 28 (by decide)).trans arg6)),v140,addrNat (cur.valid.freeLt he),addrNat ((limitTest cur.valid).mp bound)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s144.pc + 4#64 = e.base + addr 148 := advanceAt h144.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u148,s148⟩,⟨h148,
        ((k144 10).trans ((k140 10 (by decide)).trans ((k136 10 (by decide)).trans arg0))),
        ((k144 14).trans ((k140 14 (by decide)).trans ((k136 14 (by decide)).trans arg1))),
        ((k144 15).trans ((k140 15 (by decide)).trans ((k136 15 (by decide)).trans arg2))),
        ((k144 29).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans arg3))),
        ((k144 5).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans arg4))),
        ((m144.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join p144))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u280,s280,h280,p144,k144,m144⟩ := jumpStep h144 (by decide) (by decide) (br 28 31 136 .BLTU) (tailWide (by decide) (by decide)) (decode144 _ _ h144.ready.board)
      (lantern_store_size.retireBltu _ _ h144.ready.agree h144.ready.board 28 31 (136) (by apply access0_of_mod2; change (s144.pc + addr 136).toNat%2 = 0;rw [h144.ready.pc,BitVec.add_assoc,addrPlus,pcNat h144.ready.code (by decide)];have := h144.ready.code.aligned;omega)) 280 rfl (by
        change (if decide ((s144.reg 28).toNat < (s144.reg 31).toNat) then ({s144 with pc := s144.pc + (136 : Addr)} : CPU) else cpuAdvance s144 4) = _
        simp only [decide_eq_true (show (s144.reg 28).toNat < (s144.reg 31).toNat by rw [((k140 28 (by decide)).trans ((k136 28 (by decide)).trans arg6)),v140,addrNat (cur.valid.freeLt he),addrNat ((limitTest cur.valid).mp bound)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h144.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u280,s280⟩,⟨h280,
        ((m144.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join p144))⟩

end Lantern.Proofs.RISCV64.SlotsRoom
