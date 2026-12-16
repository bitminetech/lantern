import LanternProofs.X86_64.DbDiffer.Loop

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def chooseLog (e : Env) (a : Args) :=
  (e.base+19,i19) :: (e.base+22,i22) ::
  (if a.common < a.start+8 then (e.base+34,i34) :: scan e a a.start (a.stop-a.start) else fastLog e)

def chooseData (e : Env) (a : Args) :=
  if a.common < a.start+8 then items e a a.start (a.stop-a.start) else fastData e a

theorem choose (he : Entry m a) (ha : admitted e m a)
    (h : At e s 19 e.cpu.mem)
    (state : s.regs.get .rsi = addr a.state)
    (base : s.regs.get .rdi = addr a.base)
    (common : s.regs.get .r8 = addr a.common)
    (size : s.regs.get .r9 = addr a.size)
    (ix : s.regs.get .rdx = addr (a.start))
    (lim : s.regs.get .r10 = addr (a.start+8)) :
    Runs e a s (ref m a) (chooseLog e a) (chooseData e a) := by
  have bounds := he.bounds
  unfold chooseLog chooseData
  by_cases short : a.common < a.start+8
  · simp only [short,ite_true,ite_false]
    refine cmpBranch ha h i19 rfl (by decide) rfl rfl rfl rfl (a.common) (a.start+8) ?_
      .b (10) 34 (34) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op19 h.live,show s.regs.get .r8 = _ from common,show s.regs.get .r10 = _ from lim] <;> rfl
    · rw [below _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s1 h1 same1
    refine putStep ha h1 i34 rfl (by decide) rfl rfl rfl .rax 0 [] ?_ _ _ ?_
    · intro t ht
      obtain ⟨ht1,hz⟩ := zeroed h1 ht
      refine ⟨ht1,hz,?_,rfl⟩
      intro r hr
      rw [ht]
      exact (Lantern.Proofs.X86_64.lantern_app_fork.step_i34 s1 h1.live).2.2.2.2.2 _ hr
    intro s2 h2 val2 keep2
    exact loop he ha (a.stop-a.start) a.start (by omega) 0 (startGood he)
      (by rw [ite_eq_left bounds.1];exact h2)
      ((keep2 .rsi (by decide)).trans ((congrArg (fun z => z.get .rsi) same1).trans state))
      ((keep2 .rdi (by decide)).trans ((congrArg (fun z => z.get .rdi) same1).trans base))
      ((keep2 .r8 (by decide)).trans ((congrArg (fun z => z.get .r8) same1).trans common))
      ((keep2 .r9 (by decide)).trans ((congrArg (fun z => z.get .r9) same1).trans size))
      ((keep2 .rdx (by decide)).trans ((congrArg (fun z => z.get .rdx) same1).trans ix))
      ((keep2 .r10 (by decide)).trans ((congrArg (fun z => z.get .r10) same1).trans lim))
      val2
  · simp only [short,ite_true,ite_false]
    refine cmpBranch ha h i19 rfl (by decide) rfl rfl rfl rfl (a.common) (a.start+8) ?_
      .b (10) 34 (24) (by decide) rfl rfl (by decide) ?_ _ _ ?_
    · rw [op19 h.live,show s.regs.get .r8 = _ from common,show s.regs.get .r10 = _ from lim] <;> rfl
    · rw [below _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq] <;>
        split <;> first | rfl | omega
    intro s1 h1 same1
    exact fast he ha (by omega) h1 ((congrArg (fun z => z.get .rdx) same1).trans ix)

end Lantern.X86_64.DbDiffer
