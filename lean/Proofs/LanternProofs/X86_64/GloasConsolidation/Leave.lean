import LanternProofs.X86_64.GloasConsolidation.Branch

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def lastTrace (e : Contract.Env) : Trace :=
  [(e.base + 75#64, i75),
    (e.base + 79#64, i79)]

theorem leave (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p)
    (s75 : Cpu) (start : Ready e s75 75)
    (caller : s75.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)) :
    ∃ f, Chunk e viewer s75 f (lastTrace e) [] [] [] ∧ Returned e f ∧ f.ms = none ∧
      f.mem = s75.mem ∧ f.regs.get .rax = s75.regs.get .rax := by
  have live75 := start.live
  have sp75 := start.sp
  have pc75 := start.ip
  have cl75 := start.clean
  have save75 := start.saved
  obtain ⟨s79,eq75⟩ : ∃ t, t = X86.step i75 s75 := ⟨_,rfl⟩
  have facts75 := step_add_rsp s75 live75
  try dsimp only at facts75
  have st75 := eq75.symm
  dsimp only [i75] at st75
  erw [st75] at facts75
  obtain ⟨live79,mem79,ip79,df79,val79,reg79⟩ := facts75
  have pc79 : s79.rip = e.base + 79#64 := by rw [ip79,pc75,BitVec.add_assoc] <;> rfl
  have c75 := single (viewer := viewer) (off := 75) (i := i75) h v cl75 pc75 rfl (by change 75 + 4 ≤ 80; decide)
    live75 eq75 (depth40 sp75) [] [] [] rfl rfl rfl

  have sp79 : s79.regs.get .rsp = rsp e := by rw [val79,sp75]; bv_omega
  have cl79 : Clean e s79.mem := mem79.symm ▸ cl75
  have can : canonical (s79.mem.readSize .q (s79.regs.get .rsp)) = true := by
    rw [mem79,sp79,caller]
    exact v.returnCanonical
  obtain ⟨s80,eq79⟩ : ∃ t, t = X86.step i79 s79 := ⟨_,rfl⟩
  have facts79 := step_ret_q s79 live79 can
  try dsimp only at facts79
  have st79 := eq79.symm
  dsimp only [i79] at st79
  erw [st79] at facts79
  obtain ⟨live80,mem80,ip80,df80,val80,reg80⟩ := facts79
  have c79 := single (viewer := viewer) (off := 79) (i := i79) h v cl79 pc79 rfl (by change 79 + 1 ≤ 80; decide)
    live79 eq79 (depth0 sp79) [] [] [] (by
      rw [visibleOne (b := s79.regs.get .rsp) (by rfl),sp79]
      simpa using masked h v incl 0 (by decide)) rfl rfl

  refine ⟨s80,c75.join c79,⟨?_,?_,?_,?_⟩,live80,mem80.trans mem79,?_⟩
  · rw [ip80,mem79,sp79,caller] <;> rfl
  · rw [val80,sp79] <;> rfl
  · have spare : GPR.rsp ∉ sysvCalleeSaved := by simp [sysvCalleeSaved]
    exact keep spare (keep spare save75 reg79) reg80
  · rw [df80,df79,start.df]
  · rw [reg80 _ (by decide),reg79 _ (by decide)]

end Lantern.Proofs.X86_64.GloasConsolidation
