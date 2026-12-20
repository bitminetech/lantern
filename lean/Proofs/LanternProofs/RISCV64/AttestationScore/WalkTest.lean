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

theorem blockWalkTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).walkTest i n w j p s →
    ∃ t, (if height m a j ≤ targetSlot m a then (backend e m a).sameRoot i n w j p t else (backend e m a).stepUp i n w j t) ∧ (backend e m a).segment s t (ticksWalkTest a j .riscv64) := by
  intro s i n w j p hi hj hp hs
  let s176 := s.cpu
  let u176 := s.sail
  obtain ⟨h176,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨u180,s180,h180,p176,v176,k176,m176⟩ := loadInput ha he h176 (by decide) (by decide) 10 30 64 (by decide) (wide176 _) (decode176 _ _ h176.ready.board)
    (he.nodeWord hj (by simp)) (by rw [arg12];exact addrPlus _ 64) (height m a j) (rfl)
  have hx : targetSlot m a < cap := SeenSize.u64At_lt ..
  have hy : height m a j < cap := SeenSize.u64At_lt ..
  by_cases ok : height m a j ≤ targetSlot m a
  · simp only [ite_eq_left ok]
    obtain ⟨u208,s208,h208,p180,k180,m180⟩ := jumpStep h180 (by decide) (by decide) (br 15 10 28 .BGEU) (wide180 _) (decode180 _ _ h180.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h180.ready.agree h180.ready.board 15 10 (28) (by decide) (h180.ready.even (by decide) (by decide))) 208 rfl (by
        change (if decide ((s180.reg 10).toNat ≤ (s180.reg 15).toNat) then ({s180 with pc := s180.pc + (28 : Addr)} : CPU) else cpuAdvance s180 4) = _
        simp only [decide_eq_true (show (s180.reg 10).toNat ≤ (s180.reg 15).toNat by rw [((k176 15 (by decide)).trans arg4),v176,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h180.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u208,s208⟩,⟨h208,
        ((k180 11).trans ((k176 11 (by decide)).trans arg0)),
        ((k180 12).trans ((k176 12 (by decide)).trans arg1)),
        ((k180 13).trans ((k176 13 (by decide)).trans arg2)),
        ((k180 14).trans ((k176 14 (by decide)).trans arg3)),
        ((k180 15).trans ((k176 15 (by decide)).trans arg4)),
        ((k180 16).trans ((k176 16 (by decide)).trans arg5)),
        ((k180 17).trans ((k176 17 (by decide)).trans arg6)),
        ((k180 5).trans ((k176 5 (by decide)).trans arg7)),
        ((k180 6).trans ((k176 6 (by decide)).trans arg8)),
        ((k180 7).trans ((k176 7 (by decide)).trans arg9)),
        ((k180 28).trans ((k176 28 (by decide)).trans arg10)),
        ((k180 29).trans ((k176 29 (by decide)).trans arg11)),
        ((k180 30).trans ((k176 30 (by decide)).trans arg12)),
        ((k180 31).trans ((k176 31 (by decide)).trans arg13)),
        ((m180.trans m176)).trans mem⟩,
      (p176.join p180)⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u184,s184,h184,p180,k180,m180⟩ := jumpStep h180 (by decide) (by decide) (br 15 10 28 .BGEU) (wide180 _) (decode180 _ _ h180.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h180.ready.agree h180.ready.board 15 10 (28) (by decide) (h180.ready.even (by decide) (by decide))) 184 rfl (by
        change (if decide ((s180.reg 10).toNat ≤ (s180.reg 15).toNat) then ({s180 with pc := s180.pc + (28 : Addr)} : CPU) else cpuAdvance s180 4) = _
        simp only [decide_eq_false (show ¬(s180.reg 10).toNat ≤ (s180.reg 15).toNat by rw [((k176 15 (by decide)).trans arg4),v176,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s180.pc + 4#64 = e.base + addr 184 := advanceAt h180.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u184,s184⟩,⟨h184,
        ((k180 11).trans ((k176 11 (by decide)).trans arg0)),
        ((k180 12).trans ((k176 12 (by decide)).trans arg1)),
        ((k180 13).trans ((k176 13 (by decide)).trans arg2)),
        ((k180 14).trans ((k176 14 (by decide)).trans arg3)),
        ((k180 15).trans ((k176 15 (by decide)).trans arg4)),
        ((k180 16).trans ((k176 16 (by decide)).trans arg5)),
        ((k180 17).trans ((k176 17 (by decide)).trans arg6)),
        ((k180 5).trans ((k176 5 (by decide)).trans arg7)),
        ((k180 6).trans ((k176 6 (by decide)).trans arg8)),
        ((k180 7).trans ((k176 7 (by decide)).trans arg9)),
        ((k180 28).trans ((k176 28 (by decide)).trans arg10)),
        ((k180 29).trans ((k176 29 (by decide)).trans arg11)),
        ((k180 30).trans ((k176 30 (by decide)).trans arg12)),
        ((m180.trans m176)).trans mem⟩,
      (p176.join p180)⟩

end Lantern.Proofs.RISCV64.AttestationScore
