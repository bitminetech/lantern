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

theorem blockLatestTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).latestTest i n w s →
    ∃ t, (if latest m a i = missing then (backend e m a).nextV i n w t else (backend e m a).modeTest i n w (latest m a i) t) ∧ (backend e m a).segment s t (ticksLatestTest a i .riscv64) := by
  intro s i n w hi hs
  let s76 := s.cpu
  let u76 := s.sail
  obtain ⟨h76,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨u80,s80,h80,p76,v76,k76,m76⟩ := loadInput ha he h76 (by decide) (by decide) 30 13 8 (by decide) (wide76 _) (decode76 _ _ h76.ready.board)
    (he.memberWord (k:=8) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 8) (latest m a i) (rfl)
  have hx : latest m a i < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (latest m a i) = addr (missing) ↔ latest m a i = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : latest m a i = missing
  · simp only [ite_eq_left ok]
    have same : addr (latest m a i) = addr (missing) := hh.mpr ok
    obtain ⟨u248,s248,h248,p80,k80,m80⟩ := jumpStep h80 (by decide) (by decide) (br 30 6 168 .BEQ) (wide80 _) (decode80 _ _ h80.ready.board)
      (ProduceInSlashing.retireBeq _ _ h80.ready.agree h80.ready.board 30 6 (168) (by decide) (h80.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide (s80.reg 30 = s80.reg 6) then ({s80 with pc := s80.pc + (168 : Addr)} : CPU) else cpuAdvance s80 4) = _
        simp only [decide_eq_true (show s80.reg 30 = s80.reg 6 by rw [v76,((k76 6 (by decide)).trans arg8)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h80.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k80 11).trans ((k76 11 (by decide)).trans arg0)),
        ((k80 12).trans ((k76 12 (by decide)).trans arg1)),
        ((k80 13).trans ((k76 13 (by decide)).trans arg2)),
        ((k80 14).trans ((k76 14 (by decide)).trans arg3)),
        ((k80 15).trans ((k76 15 (by decide)).trans arg4)),
        ((k80 16).trans ((k76 16 (by decide)).trans arg5)),
        ((k80 17).trans ((k76 17 (by decide)).trans arg6)),
        ((k80 5).trans ((k76 5 (by decide)).trans arg7)),
        ((k80 6).trans ((k76 6 (by decide)).trans arg8)),
        ((k80 7).trans ((k76 7 (by decide)).trans arg9)),
        ((k80 28).trans ((k76 28 (by decide)).trans arg10)),
        ((k80 29).trans ((k76 29 (by decide)).trans arg11)),
        ((m80.trans m76)).trans mem⟩,
      (p76.join p80)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (latest m a i) = addr (missing) := fun eq => ok (hh.mp eq)
    obtain ⟨u84,s84,h84,p80,k80,m80⟩ := jumpStep h80 (by decide) (by decide) (br 30 6 168 .BEQ) (wide80 _) (decode80 _ _ h80.ready.board)
      (ProduceInSlashing.retireBeq _ _ h80.ready.agree h80.ready.board 30 6 (168) (by decide) (h80.ready.even (by decide) (by decide))) 84 rfl (by
        change (if decide (s80.reg 30 = s80.reg 6) then ({s80 with pc := s80.pc + (168 : Addr)} : CPU) else cpuAdvance s80 4) = _
        simp only [decide_eq_false (show ¬s80.reg 30 = s80.reg 6 by rw [v76,((k76 6 (by decide)).trans arg8)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s80.pc + 4#64 = e.base + addr 84 := advanceAt h80.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u84,s84⟩,⟨h84,
        ((k80 11).trans ((k76 11 (by decide)).trans arg0)),
        ((k80 12).trans ((k76 12 (by decide)).trans arg1)),
        ((k80 13).trans ((k76 13 (by decide)).trans arg2)),
        ((k80 14).trans ((k76 14 (by decide)).trans arg3)),
        ((k80 15).trans ((k76 15 (by decide)).trans arg4)),
        ((k80 16).trans ((k76 16 (by decide)).trans arg5)),
        ((k80 17).trans ((k76 17 (by decide)).trans arg6)),
        ((k80 5).trans ((k76 5 (by decide)).trans arg7)),
        ((k80 6).trans ((k76 6 (by decide)).trans arg8)),
        ((k80 7).trans ((k76 7 (by decide)).trans arg9)),
        ((k80 28).trans ((k76 28 (by decide)).trans arg10)),
        ((k80 29).trans ((k76 29 (by decide)).trans arg11)),
        ((k80 30).trans v76),
        ((m80.trans m76)).trans mem⟩,
      (p76.join p80)⟩

end Lantern.Proofs.RISCV64.AttestationScore
