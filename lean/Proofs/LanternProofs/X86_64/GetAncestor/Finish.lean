import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.GetAncestor.Invoke


namespace Lantern.Proofs.X86_64.GetAncestor

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetAncestor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

def tailLog (g : Bool) (e : Contract.Env) : Log :=
  if g then [(e.base + addr 9,t9),(e.base + addr 13,t13)]
  else [(e.base + addr 80,f80),(e.base + addr 84,f84)]

def tailData (e : Contract.Env) : List DataAccess := [⟨false,caller e,8⟩]

structure Ready (g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr (if g then 9 else 80)
  sp : s.regs.get .rsp = bp g e
  df : s.flags.df = false
  fp : floatingState s = floatingState e.cpu
  save : Saved e s
  ret : s.mem.readSize .q (caller e) = e.cpu.mem.readSize .q (caller e)
  frame : ∀ p, ¬Writable a p → ¬stack e p → s.mem.read p = m p
  ok : result m a (s.regs.get .rax).toNat s.mem.read

structure Final (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  abi : Returned e s
  fp : floatingState s = floatingState e.cpu
  frame : ∀ p, ¬Writable a p → ¬stack e p → s.mem.read p = m p
  ok : result m a (s.regs.get .rax).toNat s.mem.read

theorem intact (v : Valid e m a) {mem : Mem}
    (f : ∀ p, ¬Writable a p → ¬stack e p → mem.read p = m p) : Clean e mem :=
  fun p hp => (f p (fun w => v.dataApart p w hp) (fun st => (v.stackApart p st).1 hp)).trans
    (v.memory p).symm

theorem freeStack (g : Bool) (e : Contract.Env) :
    bp g e + addr (depth g - 16) = caller e := by
  unfold bp low caller addr
  generalize e.cpu.regs.get .rsp = z
  cases g <;> simp [depth] <;> bv_omega

theorem returntrue (h : Layout true e a c) (v : Valid e m a) (done : Ready true e m a s) :
    ∃ f, Final e m a f ∧ Chunk true e s f (tailLog true e) (tailData e) [] := by
  have live9 := done.live
  have keep9 := done.save
  obtain ⟨s13,eq9⟩ : ∃ t, t = X86.step (t9) s := ⟨_,rfl⟩
  have facts9 := step_add_rsp8 s live9
  try dsimp only at facts9
  erw [← eq9] at facts9
  obtain ⟨live13,fp13,mem13,ip13,df13,val13,reg13⟩ := facts9
  have keep13 : Saved e s13 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep9 reg13
  have pc13 : s13.rip = e.base + addr 13 := ip13.trans (pcAdd (i := 9) done.pc 4)
  have sp13 : s13.regs.get .rsp = caller e := val13.trans (by rw [done.sp];exact freeStack true e)
  have cl := intact v done.frame
  have c1 := single (off := 9) (i := t9) (s := s) h v cl done.pc
    rfl (by decide) done.live eq9 (by rw [done.sp];exact atFrame _ _) [] [] rfl rfl
  have can : canonical (s13.mem.readSize .q (s13.regs.get .rsp)) = true := by
    rw [sp13,mem13,done.ret];exact v.returnCanonical
  obtain ⟨s100,eq13⟩ : ∃ t, t = X86.step (t13) s13 := ⟨_,rfl⟩
  have facts13 := step_ret_q s13 live13 can
  try dsimp only at facts13
  erw [← eq13] at facts13
  obtain ⟨live100,fp100,mem100,ip100,df100,val100,reg100⟩ := facts13
  have keep100 : Saved e s100 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep13 reg100
  have c2 := single (off := 13) (i := t13) (s := s13) h v (by rw [mem13];exact cl) pc13
    rfl (by decide) live13 eq13 (by rw [sp13];exact atTop _ _) (tailData e) []
    (by change [DataAccess.mk false (s13.regs.get .rsp) 8] = _;rw [sp13];rfl) rfl
  refine ⟨s100,⟨⟨?_,?_,keep100,?_⟩,?_,?_,?_⟩,c1.join c2⟩
  · rw [ip100,sp13,mem13,done.ret];rfl
  · rw [val100,sp13];rfl
  · rw [df100,df13,done.df]
  · rw [fp100,fp13,done.fp]
  · rw [mem100,mem13];exact done.frame
  · rw [mem100,mem13,reg100 .rax (by decide),reg13 .rax (by decide)];exact done.ok

theorem returnfalse (h : Layout false e a c) (v : Valid e m a) (done : Ready false e m a s) :
    ∃ f, Final e m a f ∧ Chunk false e s f (tailLog false e) (tailData e) [] := by
  have live80 := done.live
  have keep80 := done.save
  obtain ⟨s84,eq80⟩ : ∃ t, t = X86.step (f80) s := ⟨_,rfl⟩
  have facts80 := step_add_rsp s live80
  try dsimp only at facts80
  erw [← eq80] at facts80
  obtain ⟨live84,fp84,mem84,ip84,df84,val84,reg84⟩ := facts80
  have keep84 : Saved e s84 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep80 reg84
  have pc84 : s84.rip = e.base + addr 84 := ip84.trans (pcAdd (i := 80) done.pc 4)
  have sp84 : s84.regs.get .rsp = caller e := val84.trans (by rw [done.sp];exact freeStack false e)
  have cl := intact v done.frame
  have c1 := single (off := 80) (i := f80) (s := s) h v cl done.pc
    rfl (by decide) done.live eq80 (by rw [done.sp];exact atFrame _ _) [] [] rfl rfl
  have can : canonical (s84.mem.readSize .q (s84.regs.get .rsp)) = true := by
    rw [sp84,mem84,done.ret];exact v.returnCanonical
  obtain ⟨s100,eq84⟩ : ∃ t, t = X86.step (f84) s84 := ⟨_,rfl⟩
  have facts84 := step_ret_q s84 live84 can
  try dsimp only at facts84
  erw [← eq84] at facts84
  obtain ⟨live100,fp100,mem100,ip100,df100,val100,reg100⟩ := facts84
  have keep100 : Saved e s100 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep84 reg100
  have c2 := single (off := 84) (i := f84) (s := s84) h v (by rw [mem84];exact cl) pc84
    rfl (by decide) live84 eq84 (by rw [sp84];exact atTop _ _) (tailData e) []
    (by change [DataAccess.mk false (s84.regs.get .rsp) 8] = _;rw [sp84];rfl) rfl
  refine ⟨s100,⟨⟨?_,?_,keep100,?_⟩,?_,?_,?_⟩,c1.join c2⟩
  · rw [ip100,sp84,mem84,done.ret];rfl
  · rw [val100,sp84];rfl
  · rw [df100,df84,done.df]
  · rw [fp100,fp84,done.fp]
  · rw [mem100,mem84];exact done.frame
  · rw [mem100,mem84,reg100 .rax (by decide),reg84 .rax (by decide)];exact done.ok

end Lantern.Proofs.X86_64.GetAncestor
