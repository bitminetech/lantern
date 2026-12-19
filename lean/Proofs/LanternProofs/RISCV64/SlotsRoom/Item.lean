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

theorem blockItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → left < cap → (backend e m a).probe p (n::ns).length left s →
    ∃ t, (if n ≤ left then (backend e m a).advance p ns.length left n t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.item p .riscv64) := by
  intro s p n ns left w hl hs
  let s244 := s.cpu
  let u244 := s.sail
  obtain ⟨h244,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u248,s248,h248,p244,v244,k244,m244⟩ := loadInput ha he h244 (by decide) (by decide) 7 11 0 (by decide) (tailWide (by decide) (by decide)) (decode244 _ _ h244.ready.board)
    (w.word he) (by rw [arg2];exact BitVec.add_zero _) (n) (w.read)
  by_cases ok : n ≤ left
  · simp only [ite_eq_left ok]
    obtain ⟨u252,s252,h252,p248,k248,m248⟩ := jumpStep h248 (by decide) (by decide) (br 29 7 32 .BLTU) (tailWide (by decide) (by decide)) (decode248 _ _ h248.ready.board)
      (lantern_store_size.retireBltu _ _ h248.ready.agree h248.ready.board 29 7 (32) (by apply access0_of_mod2; change (s248.pc + addr 32).toNat%2 = 0;rw [h248.ready.pc,BitVec.add_assoc,addrPlus,pcNat h248.ready.code (by decide)];have := h248.ready.code.aligned;omega)) 252 rfl (by
        change (if decide ((s248.reg 29).toNat < (s248.reg 7).toNat) then ({s248 with pc := s248.pc + (32 : Addr)} : CPU) else cpuAdvance s248 4) = _
        simp only [decide_eq_false (show ¬(s248.reg 29).toNat < (s248.reg 7).toNat by rw [((k244 29 (by decide)).trans arg4),v244,addrNat (hl),addrNat (w.read ▸ SaturatingSub.u64At_lt m _)];exact (Nat.not_lt.mpr ok)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s248.pc + 4#64 = e.base + addr 252 := advanceAt h248.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u252,s252⟩,⟨h252,
        ((k248 14).trans ((k244 14 (by decide)).trans arg0)),
        ((k248 5).trans ((k244 5 (by decide)).trans arg1)),
        ((k248 11).trans ((k244 11 (by decide)).trans arg2)),
        ((k248 12).trans ((k244 12 (by decide)).trans arg3)),
        ((k248 29).trans ((k244 29 (by decide)).trans arg4)),
        ((k248 7).trans v244),
        ((m248.trans m244)).trans mem⟩,
      (p244.join p248)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u280,s280,h280,p248,k248,m248⟩ := jumpStep h248 (by decide) (by decide) (br 29 7 32 .BLTU) (tailWide (by decide) (by decide)) (decode248 _ _ h248.ready.board)
      (lantern_store_size.retireBltu _ _ h248.ready.agree h248.ready.board 29 7 (32) (by apply access0_of_mod2; change (s248.pc + addr 32).toNat%2 = 0;rw [h248.ready.pc,BitVec.add_assoc,addrPlus,pcNat h248.ready.code (by decide)];have := h248.ready.code.aligned;omega)) 280 rfl (by
        change (if decide ((s248.reg 29).toNat < (s248.reg 7).toNat) then ({s248 with pc := s248.pc + (32 : Addr)} : CPU) else cpuAdvance s248 4) = _
        simp only [decide_eq_true (show (s248.reg 29).toNat < (s248.reg 7).toNat by rw [((k244 29 (by decide)).trans arg4),v244,addrNat (hl),addrNat (w.read ▸ SaturatingSub.u64At_lt m _)];exact (Nat.lt_of_not_le ok)),ite_true,ite_false,Bool.false_eq_true]
        rw [h248.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u280,s280⟩,⟨h280,
        ((m248.trans m244)).trans mem⟩,
      (p244.join p248)⟩

end Lantern.Proofs.RISCV64.SlotsRoom
