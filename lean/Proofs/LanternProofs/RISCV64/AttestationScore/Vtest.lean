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

theorem blockVtest (_ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n = a.validators → (backend e m a).vtest i n w s →
    ∃ t, (if n = 0 then (backend e m a).finalTest w t else (backend e m a).select i (n-1) w t) ∧ (backend e m a).segment s t (ticksVtest .riscv64) := by
  intro s i n w hi hs
  let s60 := s.cpu
  let u60 := s.sail
  obtain ⟨h60,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs

  have hx : packed n w < cap := by have := he.countFit; unfold packed;split <;> omega
  have hy : 2 < cap := by decide
  have zero : packed n w < 2 ↔ n = 0 := by unfold packed;split <;> omega
  by_cases ok : n = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u260,s260,h260,p60,k60,m60⟩ := jumpStep h60 (by decide) (by decide) (br 16 7 200 .BLTU) (wide60 _) (decode60 _ _ h60.ready.board)
      (lantern_store_size.retireBltu _ _ h60.ready.agree h60.ready.board 16 7 (200) (by apply access0_of_mod2; change (s60.pc + addr 200).toNat%2 = 0;rw [h60.ready.pc,BitVec.add_assoc,addrPlus,pcNat h60.ready.code (by decide)];have := h60.ready.code.aligned;omega)) 260 rfl (by
        change (if decide ((s60.reg 16).toNat < (s60.reg 7).toNat) then ({s60 with pc := s60.pc + (200 : Addr)} : CPU) else cpuAdvance s60 4) = _
        simp only [decide_eq_true (show (s60.reg 16).toNat < (s60.reg 7).toNat by rw [arg5,arg9,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h60.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u260,s260⟩,⟨h260,
        ((k60 12).trans arg1),
        (((k60 16).trans arg5).trans (congrArg (fun z => addr (packed z w)) ok)),
        ((k60 17).trans arg6),
        (m60).trans mem⟩,
      p60⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u64,s64,h64,p60,k60,m60⟩ := jumpStep h60 (by decide) (by decide) (br 16 7 200 .BLTU) (wide60 _) (decode60 _ _ h60.ready.board)
      (lantern_store_size.retireBltu _ _ h60.ready.agree h60.ready.board 16 7 (200) (by apply access0_of_mod2; change (s60.pc + addr 200).toNat%2 = 0;rw [h60.ready.pc,BitVec.add_assoc,addrPlus,pcNat h60.ready.code (by decide)];have := h60.ready.code.aligned;omega)) 64 rfl (by
        change (if decide ((s60.reg 16).toNat < (s60.reg 7).toNat) then ({s60 with pc := s60.pc + (200 : Addr)} : CPU) else cpuAdvance s60 4) = _
        simp only [decide_eq_false (show ¬(s60.reg 16).toNat < (s60.reg 7).toNat by rw [arg5,arg9,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s60.pc + 4#64 = e.base + addr 64 := advanceAt h60.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u64,s64⟩,⟨h64,
        ((k60 11).trans arg0),
        ((k60 12).trans arg1),
        ((k60 13).trans arg2),
        ((k60 14).trans arg3),
        ((k60 15).trans arg4),
        (((k60 16).trans arg5).trans (congrArg (fun z => addr (packed z w)) (show n = n-1+1 by omega))),
        ((k60 17).trans arg6),
        ((k60 5).trans arg7),
        ((k60 6).trans arg8),
        ((k60 7).trans arg9),
        ((k60 28).trans arg10),
        ((k60 29).trans arg11),
        (m60).trans mem⟩,
      p60⟩

end Lantern.Proofs.RISCV64.AttestationScore
