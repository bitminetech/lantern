import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockFullTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).fullTest i n w j s →
    ∃ t, (if invalid m a j = 1 then (backend e m a).nextV i n w t else (backend e m a).setFull i n w j t) ∧ (backend e m a).segment s t (ticksFullTest a j .riscv64) := by
  intro s i n w j hi hj hs
  let s148 := s.cpu
  let u148 := s.sail
  obtain ⟨h148,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u152,s152,h152,p148,v148,k148,m148⟩ := loadInput ha he h148 (by decide) (by decide) 31 30 208 (by decide) (wide148 _) (decode148 _ _ h148.ready.board)
    (he.nodeWord hj (by simp)) (by rw [arg12];exact addrPlus _ 208) (invalid m a j) (rfl)
  have hx : invalid m a j < cap := SeenSize.u64At_lt ..
  have hy : 1 < cap := by decide
  have hh : addr (invalid m a j) = addr (1) ↔ invalid m a j = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : invalid m a j = 1
  · simp only [ite_eq_left ok]
    have same : addr (invalid m a j) = addr (1) := hh.mpr ok
    obtain ⟨u248,s248,h248,p152,k152,m152⟩ := jumpStep h152 (by decide) (by decide) (br 31 28 96 .BEQ) (wide152 _) (decode152 _ _ h152.ready.board)
      (ProduceInSlashing.retireBeq _ _ h152.ready.agree h152.ready.board 31 28 (96) (by decide) (h152.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide (s152.reg 31 = s152.reg 28) then ({s152 with pc := s152.pc + (96 : Addr)} : CPU) else cpuAdvance s152 4) = _
        simp only [decide_eq_true (show s152.reg 31 = s152.reg 28 by rw [v148,((k148 28 (by decide)).trans arg10)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h152.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k152 11).trans ((k148 11 (by decide)).trans arg0)),
        ((k152 12).trans ((k148 12 (by decide)).trans arg1)),
        ((k152 13).trans ((k148 13 (by decide)).trans arg2)),
        ((k152 14).trans ((k148 14 (by decide)).trans arg3)),
        ((k152 15).trans ((k148 15 (by decide)).trans arg4)),
        ((k152 16).trans ((k148 16 (by decide)).trans arg5)),
        ((k152 17).trans ((k148 17 (by decide)).trans arg6)),
        ((k152 5).trans ((k148 5 (by decide)).trans arg7)),
        ((k152 6).trans ((k148 6 (by decide)).trans arg8)),
        ((k152 7).trans ((k148 7 (by decide)).trans arg9)),
        ((k152 28).trans ((k148 28 (by decide)).trans arg10)),
        ((k152 29).trans ((k148 29 (by decide)).trans arg11)),
        ((m152.trans m148)).trans mem⟩,
      (p148.join p152)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (invalid m a j) = addr (1) := fun eq => ok (hh.mp eq)
    obtain ⟨u156,s156,h156,p152,k152,m152⟩ := jumpStep h152 (by decide) (by decide) (br 31 28 96 .BEQ) (wide152 _) (decode152 _ _ h152.ready.board)
      (ProduceInSlashing.retireBeq _ _ h152.ready.agree h152.ready.board 31 28 (96) (by decide) (h152.ready.even (by decide) (by decide))) 156 rfl (by
        change (if decide (s152.reg 31 = s152.reg 28) then ({s152 with pc := s152.pc + (96 : Addr)} : CPU) else cpuAdvance s152 4) = _
        simp only [decide_eq_false (show ¬s152.reg 31 = s152.reg 28 by rw [v148,((k148 28 (by decide)).trans arg10)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s152.pc + 4#64 = e.base + addr 156 := advanceAt h152.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u156,s156⟩,⟨h156,
        ((k152 11).trans ((k148 11 (by decide)).trans arg0)),
        ((k152 12).trans ((k148 12 (by decide)).trans arg1)),
        ((k152 13).trans ((k148 13 (by decide)).trans arg2)),
        ((k152 14).trans ((k148 14 (by decide)).trans arg3)),
        ((k152 15).trans ((k148 15 (by decide)).trans arg4)),
        ((k152 16).trans ((k148 16 (by decide)).trans arg5)),
        ((k152 17).trans ((k148 17 (by decide)).trans arg6)),
        ((k152 5).trans ((k148 5 (by decide)).trans arg7)),
        ((k152 6).trans ((k148 6 (by decide)).trans arg8)),
        ((k152 7).trans ((k148 7 (by decide)).trans arg9)),
        ((k152 28).trans ((k148 28 (by decide)).trans arg10)),
        ((k152 29).trans ((k148 29 (by decide)).trans arg11)),
        ((k152 30).trans ((k148 30 (by decide)).trans arg12)),
        ((m152.trans m148)).trans mem⟩,
      (p148.join p152)⟩

end Lantern.Proofs.RISCV64.AttestationScore
