import LanternProofs.X86_64.ActivationChurn.Branch

namespace Lantern.Proofs.X86_64.ActivationChurn

open X86
open Lantern.Proofs.X86_64.BalanceChurn (step_add_rsp step_ret_q)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ActivationChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def lastTrace (e : Contract.Env) : Trace :=
  [(e.base + 61#64, i61),
    (e.base + 65#64, i65)]

theorem leave (h : Layout k e a l) (v : Valid k e m a)
    (inc : ∀ p, stack e p → stack viewer p)
    (s61 : Cpu) (start : Ready e s61 61)
    (caller : s61.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)) :
    ∃ f, Chunk e viewer s61 f (lastTrace e) [] [] [] ∧ Returned e f ∧ f.ms = none ∧
      f.mem = s61.mem ∧ f.regs.get .rax = s61.regs.get .rax := by
  have live61 := start.live
  have sp61 := start.sp
  have pc61 := start.ip
  have cl61 := start.clean
  have save61 := start.saved
  obtain ⟨s65,eq61⟩ : ∃ t, t = X86.step i61 s61 := ⟨_,rfl⟩
  have facts61 := step_add_rsp s61 live61
  try dsimp only at facts61
  have st61 := eq61.symm
  dsimp only [i61] at st61
  erw [st61] at facts61
  obtain ⟨live65,mem65,ip65,df65,val65,reg65⟩ := facts61
  have pc65 : s65.rip = e.base + 65#64 := by rw [ip65,pc61,BitVec.add_assoc] <;> rfl
  have c61 := single (viewer:=viewer) (off := 61) (i := i61) h v cl61 pc61 rfl (by change 61 + 4 ≤ 66; decide)
    live61 eq61 (depth40 sp61) [] [] [] rfl rfl rfl

  have sp65 : s65.regs.get .rsp = rsp e := by rw [val65,sp61]; bv_omega
  have cl65 : Clean e s65.mem := mem65.symm ▸ cl61
  have can : canonical (s65.mem.readSize .q (s65.regs.get .rsp)) = true := by
    rw [mem65,sp65,caller]
    exact v.returnCanonical
  obtain ⟨s66,eq65⟩ : ∃ t, t = X86.step i65 s65 := ⟨_,rfl⟩
  have facts65 := step_ret_q s65 live65 can
  try dsimp only at facts65
  have st65 := eq65.symm
  dsimp only [i65] at st65
  erw [st65] at facts65
  obtain ⟨live66,mem66,ip66,df66,val66,reg66⟩ := facts65
  have c65 := single (viewer:=viewer) (off := 65) (i := i65) h v cl65 pc65 rfl (by change 65 + 1 ≤ 66; decide)
    live65 eq65 (depth0 sp65) [] [] [] (by
      rw [visibleOne (b := s65.regs.get .rsp) (by rfl),sp65]
      simpa using masked h v inc 0 (by decide)) rfl rfl

  refine ⟨s66,c61.join c65,⟨?_,?_,?_,?_⟩,live66,mem66.trans mem65,?_⟩
  · rw [ip66,mem65,sp65,caller] <;> rfl
  · rw [val66,sp65] <;> rfl
  · have spare : GPR.rsp ∉ sysvCalleeSaved := by simp [sysvCalleeSaved]
    exact keep spare (keep spare save61 reg65) reg66
  · rw [df66,df65,start.df]
  · rw [reg66 _ (by decide),reg65 _ (by decide)]

end Lantern.Proofs.X86_64.ActivationChurn
