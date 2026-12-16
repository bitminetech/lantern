import LanternProofs.X86_64.SeenAddBlock.Copy

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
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


open Lantern.Reference (Memory)


open BaseReward (step_ret_q)

def lastTrace (e : Contract.Env) (j : Nat) : Trace :=
  [word e j i230,word e (j+4) i234]

theorem leave {j : Nat} (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p)
    (s64 : Cpu) (start : Cursor e l s64 j)
    (caller : s64.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e))
    (add : instrAt (disp e l) j = some i230)
    (ret : instrAt (disp e l) (j+4) = some i234) (fit : j+5 ≤ 245) :
    ∃ f, Chunk e viewer s64 f (lastTrace e j) [] [] [] ∧ Returned e f ∧ f.ms = none ∧
      f.mem = s64.mem ∧ f.regs.get .rax = s64.regs.get .rax := by
  have live64 := start.live
  have sp64 := start.sp
  have pc64 := start.ip
  have cl64 := start.clean
  have save64 := start.saved
  obtain ⟨s68,eq64⟩ : ∃ t, t = X86.step i230 s64 := ⟨_,rfl⟩
  have facts64 := step_add_rsp s64 live64
  rw [← eq64] at facts64
  obtain ⟨live68,mem68,ip68,df68,val68,reg68⟩ := facts64
  have pc68 : s68.rip = e.base + addr (j+4) := by rw [ip68,pc64,BitVec.add_assoc];unfold addr;rw [BitVec.ofNat_add]
  have c64 := single (viewer := viewer) (off := j) (i := i230) h v cl64 pc64 add (by change j+4 ≤ 245;omega)
    live64 eq64 (depthLocal h sp64) [] [] [] rfl rfl rfl

  have sp68 : s68.regs.get .rsp = rsp e := by rw [val68,sp64,frame]; bv_omega
  have cl68 : Clean e s68.mem := mem68.symm ▸ cl64
  have can : canonical (s68.mem.readSize .q (s68.regs.get .rsp)) = true := by
    rw [mem68,sp68,caller]
    exact v.returnCanonical
  obtain ⟨s69,eq68⟩ : ∃ t, t = X86.step i234 s68 := ⟨_,rfl⟩
  have facts68 := step_ret_q s68 live68 can
  try dsimp only at facts68
  have st68 := eq68.symm
  dsimp only [i234] at st68
  erw [st68] at facts68
  obtain ⟨live69,mem69,ip69,df69,val69,reg69⟩ := facts68
  have c68 := single (viewer := viewer) (off := j+4) (i := i234) h v cl68 pc68 ret fit
    live68 eq68 (depth0 h sp68) [] [] [] (by
      rw [visibleQ (b := s68.regs.get .rsp) (by rfl),sp68]
      simpa using masked h v incl 0 (by decide)) rfl rfl

  refine ⟨s69,c64.join c68,⟨?_,?_,?_,?_⟩,live69,mem69.trans mem68,?_⟩
  · rw [ip69,mem68,sp68,caller] <;> rfl
  · rw [val69,sp68] <;> rfl
  · have spare : GPR.rsp ∉ sysvCalleeSaved := by simp [sysvCalleeSaved]
    exact keep spare (keep spare save64 reg68) reg69
  · rw [df69,df68,start.df]
  · rw [reg69 _ (by decide),reg68 _ (by decide)]

end Lantern.Proofs.X86_64.SeenAddBlock
