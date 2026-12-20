import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Restore

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def returnLog (e : Setup) (bad : Bool) : Log := [entry e (restorePC e bad 17) i494]
def returnAccess (e : Setup) : List DataAccess := [⟨false,e.cpu.regs.get .rsp,8⟩]

theorem finish (ha : Admitted e m a) (bad : Bool)
    (h : Ready e (restorePC e bad 17) s) (r : Restored e s) :
    ∃ f, Run (fetch e) s (returnLog e bad) f ∧ closes 0 (returnLog e bad) = true ∧
      Returned e.env f ∧ f.mem = s.mem ∧ f.regs.get .rax = s.regs.get .rax ∧
      fnAccessList (obs s (returnLog e bad)) = returnAccess e ∧
      calls e.env (obs s (returnLog e bad)) = [] ∧
      ∀ x ∈ obs s (returnLog e bad), shallow e x.1 := by
  have same : s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have sp : s.regs.get .rsp = addr (slot e 6) := r.sp.trans (returnTop ha)
    rw [sp,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (slotFit ha (by decide)),r.secure 6 (by decide),
      BitVec.ofNat_toNat];rfl
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by rw [same];exact ha.entry.returnCanonical
  let f := step i494 s
  have op : instrAt e.pr (deltas e.layout e.pr) (restorePC e bad 17) = some i494 := by
    unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> rfl
  have last : Run (fetch e) s (returnLog e bad) f := by
    unfold returnLog entry
    rw [← h.pc]
    exact .step h.live (getOp ha h op (by unfold restorePC shortPC pos beginAt;cases bad <;> cases e.pr <;> decide)) (.nil _)
  obtain ⟨_,mf,pcf,dff,spf,gf⟩ := BalanceChurn.step_ret_q s h.live can
  have ret : Returned e.env f := by
    refine ⟨pcf.trans same,spf.trans (congrArg (· + 8) r.sp),?_,dff.trans h.df⟩
    intro g hg
    refine (gf g (by intro eq;subst g;simp [sysvCalleeSaved] at hg)).trans ?_
    cases g <;> simp [sysvCalleeSaved] at hg
    all_goals first | exact r.krbx | exact r.krbp | exact r.kr12 | exact r.kr13 | exact r.kr14 | exact r.kr15
  refine ⟨f,last,rfl,ret,mf,gf .rax (by decide),?_,rfl,?_⟩
  · rw [returnAccess,← r.sp];rfl
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.depth

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
