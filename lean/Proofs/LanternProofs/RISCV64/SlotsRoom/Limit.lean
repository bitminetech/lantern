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

theorem blockLimit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h steps z rs}, Cursor m a h (z::rs) → steps < cap → (backend e m a).atLimit h steps z s →
    ∃ t, (if steps ≤ z.row.limit then (backend e m a).atEnd h steps z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.limit a h .riscv64) := by
  intro s h steps z rs cur bound hs
  let s88 := s.cpu
  let u88 := s.sail
  obtain ⟨h88,arg0,arg1,arg2,arg3,arg4,arg5,arg6,mem⟩ := hs
  obtain ⟨u92,s92,h92,p88,v88,k88,m88⟩ := loadInput ha he h88 (by decide) (by decide) 30 15 32 (by decide) (tailWide (by decide) (by decide)) (decode88 _ _ h88.ready.board)
    (cur.tableWord he (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 32) (z.row.limit) (cur.loaded.limit)
  by_cases ok : steps ≤ z.row.limit
  · simp only [ite_eq_left ok]
    obtain ⟨u96,s96,h96,p92,k92,m92⟩ := jumpStep h92 (by decide) (by decide) (br 30 11 188 .BLTU) (tailWide (by decide) (by decide)) (decode92 _ _ h92.ready.board)
      (lantern_store_size.retireBltu _ _ h92.ready.agree h92.ready.board 30 11 (188) (by apply access0_of_mod2; change (s92.pc + addr 188).toNat%2 = 0;rw [h92.ready.pc,BitVec.add_assoc,addrPlus,pcNat h92.ready.code (by decide)];have := h92.ready.code.aligned;omega)) 96 rfl (by
        change (if decide ((s92.reg 30).toNat < (s92.reg 11).toNat) then ({s92 with pc := s92.pc + (188 : Addr)} : CPU) else cpuAdvance s92 4) = _
        simp only [decide_eq_false (show ¬(s92.reg 30).toNat < (s92.reg 11).toNat by rw [v88,((k88 11 (by decide)).trans arg5),addrNat (cur.loaded.limit ▸ SaturatingSub.u64At_lt m _),addrNat (bound)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s92.pc + 4#64 = e.base + addr 96 := advanceAt h92.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u96,s96⟩,⟨h96,
        ((k92 10).trans ((k88 10 (by decide)).trans arg0)),
        ((k92 14).trans ((k88 14 (by decide)).trans arg1)),
        ((k92 15).trans ((k88 15 (by decide)).trans arg2)),
        ((k92 29).trans ((k88 29 (by decide)).trans arg3)),
        ((k92 5).trans ((k88 5 (by decide)).trans arg4)),
        ((k92 11).trans ((k88 11 (by decide)).trans arg5)),
        ((k92 7).trans ((k88 7 (by decide)).trans arg6)),
        ((m92.trans m88)).trans mem⟩,
      (p88.join p92)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u280,s280,h280,p92,k92,m92⟩ := jumpStep h92 (by decide) (by decide) (br 30 11 188 .BLTU) (tailWide (by decide) (by decide)) (decode92 _ _ h92.ready.board)
      (lantern_store_size.retireBltu _ _ h92.ready.agree h92.ready.board 30 11 (188) (by apply access0_of_mod2; change (s92.pc + addr 188).toNat%2 = 0;rw [h92.ready.pc,BitVec.add_assoc,addrPlus,pcNat h92.ready.code (by decide)];have := h92.ready.code.aligned;omega)) 280 rfl (by
        change (if decide ((s92.reg 30).toNat < (s92.reg 11).toNat) then ({s92 with pc := s92.pc + (188 : Addr)} : CPU) else cpuAdvance s92 4) = _
        simp only [decide_eq_true (show (s92.reg 30).toNat < (s92.reg 11).toNat by rw [v88,((k88 11 (by decide)).trans arg5),addrNat (cur.loaded.limit ▸ SaturatingSub.u64At_lt m _),addrNat (bound)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h92.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u280,s280⟩,⟨h280,
        ((m92.trans m88)).trans mem⟩,
      (p88.join p92)⟩

end Lantern.Proofs.RISCV64.SlotsRoom
