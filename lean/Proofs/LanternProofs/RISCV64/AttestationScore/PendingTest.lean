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

theorem blockPendingTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w p}, i+n+1 = a.validators → p < cap → (backend e m a).pendingTest i n w p s →
    ∃ t, (if 2 ≤ selector m a then (backend e m a).addWeight i n w t else (backend e m a).matchStatus i n w p t) ∧ (backend e m a).segment s t (ticksPendingTest a .riscv64) := by
  intro s i n w p hi hp hs
  let s220 := s.cpu
  let u220 := s.sail
  obtain ⟨h220,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u224,s224,h224,p220,v220,k220,m220⟩ := loadInput ha he h220 (by decide) (by decide) 30 11 8 (by decide) (wide220 _) (decode220 _ _ h220.ready.board)
    (he.queryWord (i:=8) (by simp)) (by rw [arg0];exact addrPlus _ 8) (selector m a) (rfl)
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : 2 < cap := by decide
  by_cases ok : 2 ≤ selector m a
  · simp only [ite_eq_left ok]
    obtain ⟨u232,s232,h232,p224,k224,m224⟩ := jumpStep h224 (by decide) (by decide) (br 30 7 8 .BGEU) (wide224 _) (decode224 _ _ h224.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h224.ready.agree h224.ready.board 30 7 (8) (by decide) (h224.ready.even (by decide) (by decide))) 232 rfl (by
        change (if decide ((s224.reg 7).toNat ≤ (s224.reg 30).toNat) then ({s224 with pc := s224.pc + (8 : Addr)} : CPU) else cpuAdvance s224 4) = _
        simp only [decide_eq_true (show (s224.reg 7).toNat ≤ (s224.reg 30).toNat by rw [v220,((k220 7 (by decide)).trans arg9),addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h224.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u232,s232⟩,⟨h232,
        ((k224 11).trans ((k220 11 (by decide)).trans arg0)),
        ((k224 12).trans ((k220 12 (by decide)).trans arg1)),
        ((k224 13).trans ((k220 13 (by decide)).trans arg2)),
        ((k224 14).trans ((k220 14 (by decide)).trans arg3)),
        ((k224 15).trans ((k220 15 (by decide)).trans arg4)),
        ((k224 16).trans ((k220 16 (by decide)).trans arg5)),
        ((k224 17).trans ((k220 17 (by decide)).trans arg6)),
        ((k224 5).trans ((k220 5 (by decide)).trans arg7)),
        ((k224 6).trans ((k220 6 (by decide)).trans arg8)),
        ((k224 7).trans ((k220 7 (by decide)).trans arg9)),
        ((k224 28).trans ((k220 28 (by decide)).trans arg10)),
        ((k224 29).trans ((k220 29 (by decide)).trans arg11)),
        ((m224.trans m220)).trans mem⟩,
      (p220.join p224)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u228,s228,h228,p224,k224,m224⟩ := jumpStep h224 (by decide) (by decide) (br 30 7 8 .BGEU) (wide224 _) (decode224 _ _ h224.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h224.ready.agree h224.ready.board 30 7 (8) (by decide) (h224.ready.even (by decide) (by decide))) 228 rfl (by
        change (if decide ((s224.reg 7).toNat ≤ (s224.reg 30).toNat) then ({s224 with pc := s224.pc + (8 : Addr)} : CPU) else cpuAdvance s224 4) = _
        simp only [decide_eq_false (show ¬(s224.reg 7).toNat ≤ (s224.reg 30).toNat by rw [v220,((k220 7 (by decide)).trans arg9),addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s224.pc + 4#64 = e.base + addr 228 := advanceAt h224.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u228,s228⟩,⟨h228,
        ((k224 11).trans ((k220 11 (by decide)).trans arg0)),
        ((k224 12).trans ((k220 12 (by decide)).trans arg1)),
        ((k224 13).trans ((k220 13 (by decide)).trans arg2)),
        ((k224 14).trans ((k220 14 (by decide)).trans arg3)),
        ((k224 15).trans ((k220 15 (by decide)).trans arg4)),
        ((k224 16).trans ((k220 16 (by decide)).trans arg5)),
        ((k224 17).trans ((k220 17 (by decide)).trans arg6)),
        ((k224 5).trans ((k220 5 (by decide)).trans arg7)),
        ((k224 6).trans ((k220 6 (by decide)).trans arg8)),
        ((k224 7).trans ((k220 7 (by decide)).trans arg9)),
        ((k224 28).trans ((k220 28 (by decide)).trans arg10)),
        ((k224 29).trans ((k220 29 (by decide)).trans arg11)),
        ((k224 30).trans v220),
        ((k224 31).trans ((k220 31 (by decide)).trans arg12)),
        ((m224.trans m220)).trans mem⟩,
      (p220.join p224)⟩

end Lantern.Proofs.RISCV64.AttestationScore
