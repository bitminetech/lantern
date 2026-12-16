import LanternProofs.X86_64.ValidatorReward.Store

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open BaseReward (i68 step_ret_q)

def lastTrace (e : Contract.Env) (l : Site) : Trace :=
  [word e (endPC l) (restore l.k),word e (endPC l+4) i68]

theorem leave (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p)
    (s64 : Cpu) (start : Ready e l s64 (endPC l))
    (caller : s64.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)) :
    ∃ f, Chunk e viewer s64 f (lastTrace e l) [] [] [] ∧ Returned e f ∧ f.ms = none ∧
      f.mem = s64.mem ∧ f.regs.get .rax = s64.regs.get .rax := by
  have live64 := start.live
  have sp64 := start.sp
  have pc64 := start.ip
  have cl64 := start.clean
  have save64 := start.saved
  obtain ⟨s68,eq64⟩ : ∃ t, t = X86.step (restore l.k) s64 := ⟨_,rfl⟩
  have facts64 := step_add_rsp l s64 live64
  rw [← eq64] at facts64
  obtain ⟨live68,mem68,ip68,df68,val68,reg68⟩ := facts64
  have pc68 : s68.rip = e.base + addr (endPC l+4) := by rw [ip68,pc64,BitVec.add_assoc];unfold endPC;cases l.k <;> rfl
  have c64 := single (viewer := viewer) (off := endPC l) (i := (restore l.k)) h v cl64 pc64 (by unfold endPC;cases l.k <;> rfl) (by unfold endPC;cases l.k <;> decide)
    live64 eq64 (depthLocal h sp64) [] [] [] rfl rfl rfl

  have sp68 : s68.regs.get .rsp = rsp e := by rw [val68,sp64,frame]; bv_omega
  have cl68 : Clean e s68.mem := mem68.symm ▸ cl64
  have can : canonical (s68.mem.readSize .q (s68.regs.get .rsp)) = true := by
    rw [mem68,sp68,caller]
    exact v.returnCanonical
  obtain ⟨s69,eq68⟩ : ∃ t, t = X86.step i68 s68 := ⟨_,rfl⟩
  have facts68 := step_ret_q s68 live68 can
  try dsimp only at facts68
  have st68 := eq68.symm
  dsimp only [i68] at st68
  erw [st68] at facts68
  obtain ⟨live69,mem69,ip69,df69,val69,reg69⟩ := facts68
  have c68 := single (viewer := viewer) (off := endPC l+4) (i := i68) h v cl68 pc68 (by unfold endPC;cases l.k <;> rfl) (by unfold endPC;cases l.k <;> decide)
    live68 eq68 (depth0 h sp68) [] [] [] (by
      rw [visibleOne (b := s68.regs.get .rsp) (by rfl),sp68]
      simpa using masked h v incl 0 (by decide)) rfl rfl

  refine ⟨s69,c64.join c68,⟨?_,?_,?_,?_⟩,live69,mem69.trans mem68,?_⟩
  · rw [ip69,mem68,sp68,caller] <;> rfl
  · rw [val69,sp68] <;> rfl
  · have spare : GPR.rsp ∉ sysvCalleeSaved := by simp [sysvCalleeSaved]
    exact keep spare (keep spare save64 reg68) reg69
  · rw [df69,df68,start.df]
  · rw [reg69 _ (by decide),reg68 _ (by decide)]

end Lantern.Proofs.X86_64.ValidatorReward
