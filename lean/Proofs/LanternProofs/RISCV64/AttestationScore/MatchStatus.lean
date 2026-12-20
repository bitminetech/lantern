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

theorem blockMatchStatus (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w p}, i+n+1 = a.validators → p < cap → (backend e m a).matchStatus i n w p s →
    ∃ t, (if selector m a = p then (backend e m a).addWeight i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksMatchStatus .riscv64) := by
  intro s i n w p hi hp hs
  let s228 := s.cpu
  let u228 := s.sail
  obtain ⟨h228,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs

  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : p < cap := hp
  have hh : addr (selector m a) = addr (p) ↔ selector m a = p := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : selector m a = p
  · simp only [ite_eq_left ok]
    have same : addr (selector m a) = addr (p) := hh.mpr ok
    obtain ⟨u232,s232,h232,p228,k228,m228⟩ := jumpStep h228 (by decide) (by decide) (br 30 31 20 .BNE) (wide228 _) (decode228 _ _ h228.ready.board)
      (lantern_store_size.retireBne _ _ h228.ready.agree h228.ready.board 30 31 (20) (by decide) (h228.ready.even (by decide) (by decide))) 232 rfl (by
        change (if decide (s228.reg 30 ≠ s228.reg 31) then ({s228 with pc := s228.pc + (20 : Addr)} : CPU) else cpuAdvance s228 4) = _
        simp only [decide_eq_false (show ¬s228.reg 30 ≠ s228.reg 31 by rw [arg12,arg13];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s228.pc + 4#64 = e.base + addr 232 := advanceAt h228.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u232,s232⟩,⟨h232,
        ((k228 11).trans arg0),
        ((k228 12).trans arg1),
        ((k228 13).trans arg2),
        ((k228 14).trans arg3),
        ((k228 15).trans arg4),
        ((k228 16).trans arg5),
        ((k228 17).trans arg6),
        ((k228 5).trans arg7),
        ((k228 6).trans arg8),
        ((k228 7).trans arg9),
        ((k228 28).trans arg10),
        ((k228 29).trans arg11),
        (m228).trans mem⟩,
      p228⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (selector m a) = addr (p) := fun eq => ok (hh.mp eq)
    obtain ⟨u248,s248,h248,p228,k228,m228⟩ := jumpStep h228 (by decide) (by decide) (br 30 31 20 .BNE) (wide228 _) (decode228 _ _ h228.ready.board)
      (lantern_store_size.retireBne _ _ h228.ready.agree h228.ready.board 30 31 (20) (by decide) (h228.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide (s228.reg 30 ≠ s228.reg 31) then ({s228 with pc := s228.pc + (20 : Addr)} : CPU) else cpuAdvance s228 4) = _
        simp only [decide_eq_true (show s228.reg 30 ≠ s228.reg 31 by rw [arg12,arg13];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h228.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k228 11).trans arg0),
        ((k228 12).trans arg1),
        ((k228 13).trans arg2),
        ((k228 14).trans arg3),
        ((k228 15).trans arg4),
        ((k228 16).trans arg5),
        ((k228 17).trans arg6),
        ((k228 5).trans arg7),
        ((k228 6).trans arg8),
        ((k228 7).trans arg9),
        ((k228 28).trans arg10),
        ((k228 29).trans arg11),
        (m228).trans mem⟩,
      p228⟩

end Lantern.Proofs.RISCV64.AttestationScore
