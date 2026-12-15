import LanternProofs.X86_64.BalanceChurn.Branch

namespace Lantern.Proofs.X86_64.BalanceChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BalanceChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def lastTrace (e : Contract.Env) : Trace :=
  [(e.base + 89#64, i89),
    (e.base + 93#64, i93)]

theorem leave (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p)
    (s89 : Cpu) (start : Ready e s89 89)
    (caller : s89.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)) :
    ∃ f, Chunk e viewer s89 f (lastTrace e) [] [] [] ∧ Returned e f ∧ f.ms = none ∧
      f.mem = s89.mem ∧ f.regs.get .rax = s89.regs.get .rax := by
  have live89 := start.live
  have sp89 := start.sp
  have pc89 := start.ip
  have cl89 := start.clean
  have save89 := start.saved
  obtain ⟨s93,eq89⟩ : ∃ t, t = X86.step i89 s89 := ⟨_,rfl⟩
  have facts89 := step_add_rsp s89 live89
  try dsimp only at facts89
  have st89 := eq89.symm
  dsimp only [i89] at st89
  erw [st89] at facts89
  obtain ⟨live93,mem93,ip93,df93,val93,reg93⟩ := facts89
  have pc93 : s93.rip = e.base + 93#64 := by rw [ip93,pc89,BitVec.add_assoc] <;> rfl
  have c89 := single (viewer := viewer) (off := 89) (i := i89) h v cl89 pc89 rfl (by change 89 + 4 ≤ 94; decide)
    live89 eq89 (depth40 sp89) [] [] [] rfl rfl rfl

  have sp93 : s93.regs.get .rsp = rsp e := by rw [val93,sp89]; bv_omega
  have cl93 : Clean e s93.mem := mem93.symm ▸ cl89
  have can : canonical (s93.mem.readSize .q (s93.regs.get .rsp)) = true := by
    rw [mem93,sp93,caller]
    exact v.returnCanonical
  obtain ⟨s94,eq93⟩ : ∃ t, t = X86.step i93 s93 := ⟨_,rfl⟩
  have facts93 := step_ret_q s93 live93 can
  try dsimp only at facts93
  have st93 := eq93.symm
  dsimp only [i93] at st93
  erw [st93] at facts93
  obtain ⟨live94,mem94,ip94,df94,val94,reg94⟩ := facts93
  have c93 := single (viewer := viewer) (off := 93) (i := i93) h v cl93 pc93 rfl (by change 93 + 1 ≤ 94; decide)
    live93 eq93 (depth0 sp93) [] [] [] (by
      rw [visibleOne (b := s93.regs.get .rsp) (by rfl),sp93]
      simpa using masked h v incl 0 (by decide)) rfl rfl

  refine ⟨s94,c89.join c93,⟨?_,?_,?_,?_⟩,live94,mem94.trans mem93,?_⟩
  · rw [ip94,mem93,sp93,caller] <;> rfl
  · rw [val94,sp93] <;> rfl
  · have spare : GPR.rsp ∉ sysvCalleeSaved := by simp [sysvCalleeSaved]
    exact keep spare (keep spare save89 reg93) reg94
  · rw [df94,df93,start.df]
  · rw [reg94 _ (by decide),reg93 _ (by decide)]

end Lantern.Proofs.X86_64.BalanceChurn
