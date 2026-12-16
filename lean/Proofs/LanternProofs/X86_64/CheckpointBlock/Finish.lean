import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Invoke


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

def tailLog (bad : Bool) (e : Contract.Env) : Log :=
  if bad then [(e.base + addr 42,f42),(e.base + addr 46,f46)]
  else [(e.base + addr 32,f32),(e.base + addr 36,f36)]

def tailData (e : Contract.Env) : List DataAccess := [⟨false,caller e,8⟩]

structure Ready (bad g : Bool) (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + addr (if bad then 42 else 32)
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

theorem returntruetrue (h : Layout true e a c) (v : Valid e m a) (done : Ready true true e m a s) :
    ∃ f, Final e m a f ∧ Chunk true e s f (tailLog true e) (tailData e) [] := by
  have live42 := done.live
  have keep42 := done.save
  obtain ⟨s46,eq42⟩ : ∃ t, t = X86.step (t42) s := ⟨_,rfl⟩
  have facts42 := step_add_rsp s live42
  try dsimp only at facts42
  erw [← eq42] at facts42
  obtain ⟨live46,fp46,mem46,ip46,df46,val46,reg46⟩ := facts42
  have keep46 : Saved e s46 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep42 reg46
  have pc46 : s46.rip = e.base + addr 46 := ip46.trans (pcAdd (i := 42) done.pc 4)
  have sp46 : s46.regs.get .rsp = caller e := val46.trans (by rw [done.sp];exact freeStack true e)
  have cl := intact v done.frame
  have c1 := single (off := 42) (i := t42) (s := s) h v cl done.pc
    rfl (by decide) done.live eq42 (by rw [done.sp];exact atFrame _ _) [] [] rfl rfl
  have can : canonical (s46.mem.readSize .q (s46.regs.get .rsp)) = true := by
    rw [sp46,mem46,done.ret];exact v.returnCanonical
  obtain ⟨s100,eq46⟩ : ∃ t, t = X86.step (t46) s46 := ⟨_,rfl⟩
  have facts46 := step_ret_q s46 live46 can
  try dsimp only at facts46
  erw [← eq46] at facts46
  obtain ⟨live100,fp100,mem100,ip100,df100,val100,reg100⟩ := facts46
  have keep100 : Saved e s100 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep46 reg100
  have c2 := single (off := 46) (i := t46) (s := s46) h v (by rw [mem46];exact cl) pc46
    rfl (by decide) live46 eq46 (by rw [sp46];exact atTop _ _) (tailData e) []
    (by change [DataAccess.mk false (s46.regs.get .rsp) 8] = _;rw [sp46];rfl) rfl
  refine ⟨s100,⟨⟨?_,?_,keep100,?_⟩,?_,?_,?_⟩,c1.join c2⟩
  · rw [ip100,sp46,mem46,done.ret];rfl
  · rw [val100,sp46];rfl
  · rw [df100,df46,done.df]
  · rw [fp100,fp46,done.fp]
  · rw [mem100,mem46];exact done.frame
  · rw [mem100,mem46,reg100 .rax (by decide),reg46 .rax (by decide)];exact done.ok

theorem returntruefalse (h : Layout true e a c) (v : Valid e m a) (done : Ready false true e m a s) :
    ∃ f, Final e m a f ∧ Chunk true e s f (tailLog false e) (tailData e) [] := by
  have live32 := done.live
  have keep32 := done.save
  obtain ⟨s36,eq32⟩ : ∃ t, t = X86.step (t32) s := ⟨_,rfl⟩
  have facts32 := step_add_rsp s live32
  try dsimp only at facts32
  erw [← eq32] at facts32
  obtain ⟨live36,fp36,mem36,ip36,df36,val36,reg36⟩ := facts32
  have keep36 : Saved e s36 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep32 reg36
  have pc36 : s36.rip = e.base + addr 36 := ip36.trans (pcAdd (i := 32) done.pc 4)
  have sp36 : s36.regs.get .rsp = caller e := val36.trans (by rw [done.sp];exact freeStack true e)
  have cl := intact v done.frame
  have c1 := single (off := 32) (i := t32) (s := s) h v cl done.pc
    rfl (by decide) done.live eq32 (by rw [done.sp];exact atFrame _ _) [] [] rfl rfl
  have can : canonical (s36.mem.readSize .q (s36.regs.get .rsp)) = true := by
    rw [sp36,mem36,done.ret];exact v.returnCanonical
  obtain ⟨s100,eq36⟩ : ∃ t, t = X86.step (t36) s36 := ⟨_,rfl⟩
  have facts36 := step_ret_q s36 live36 can
  try dsimp only at facts36
  erw [← eq36] at facts36
  obtain ⟨live100,fp100,mem100,ip100,df100,val100,reg100⟩ := facts36
  have keep100 : Saved e s100 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep36 reg100
  have c2 := single (off := 36) (i := t36) (s := s36) h v (by rw [mem36];exact cl) pc36
    rfl (by decide) live36 eq36 (by rw [sp36];exact atTop _ _) (tailData e) []
    (by change [DataAccess.mk false (s36.regs.get .rsp) 8] = _;rw [sp36];rfl) rfl
  refine ⟨s100,⟨⟨?_,?_,keep100,?_⟩,?_,?_,?_⟩,c1.join c2⟩
  · rw [ip100,sp36,mem36,done.ret];rfl
  · rw [val100,sp36];rfl
  · rw [df100,df36,done.df]
  · rw [fp100,fp36,done.fp]
  · rw [mem100,mem36];exact done.frame
  · rw [mem100,mem36,reg100 .rax (by decide),reg36 .rax (by decide)];exact done.ok

theorem returnfalsetrue (h : Layout false e a c) (v : Valid e m a) (done : Ready true false e m a s) :
    ∃ f, Final e m a f ∧ Chunk false e s f (tailLog true e) (tailData e) [] := by
  have live42 := done.live
  have keep42 := done.save
  obtain ⟨s46,eq42⟩ : ∃ t, t = X86.step (f42) s := ⟨_,rfl⟩
  have facts42 := step_add_rsp s live42
  try dsimp only at facts42
  erw [← eq42] at facts42
  obtain ⟨live46,fp46,mem46,ip46,df46,val46,reg46⟩ := facts42
  have keep46 : Saved e s46 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep42 reg46
  have pc46 : s46.rip = e.base + addr 46 := ip46.trans (pcAdd (i := 42) done.pc 4)
  have sp46 : s46.regs.get .rsp = caller e := val46.trans (by rw [done.sp];exact freeStack false e)
  have cl := intact v done.frame
  have c1 := single (off := 42) (i := f42) (s := s) h v cl done.pc
    rfl (by decide) done.live eq42 (by rw [done.sp];exact atFrame _ _) [] [] rfl rfl
  have can : canonical (s46.mem.readSize .q (s46.regs.get .rsp)) = true := by
    rw [sp46,mem46,done.ret];exact v.returnCanonical
  obtain ⟨s100,eq46⟩ : ∃ t, t = X86.step (f46) s46 := ⟨_,rfl⟩
  have facts46 := step_ret_q s46 live46 can
  try dsimp only at facts46
  erw [← eq46] at facts46
  obtain ⟨live100,fp100,mem100,ip100,df100,val100,reg100⟩ := facts46
  have keep100 : Saved e s100 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep46 reg100
  have c2 := single (off := 46) (i := f46) (s := s46) h v (by rw [mem46];exact cl) pc46
    rfl (by decide) live46 eq46 (by rw [sp46];exact atTop _ _) (tailData e) []
    (by change [DataAccess.mk false (s46.regs.get .rsp) 8] = _;rw [sp46];rfl) rfl
  refine ⟨s100,⟨⟨?_,?_,keep100,?_⟩,?_,?_,?_⟩,c1.join c2⟩
  · rw [ip100,sp46,mem46,done.ret];rfl
  · rw [val100,sp46];rfl
  · rw [df100,df46,done.df]
  · rw [fp100,fp46,done.fp]
  · rw [mem100,mem46];exact done.frame
  · rw [mem100,mem46,reg100 .rax (by decide),reg46 .rax (by decide)];exact done.ok

theorem returnfalsefalse (h : Layout false e a c) (v : Valid e m a) (done : Ready false false e m a s) :
    ∃ f, Final e m a f ∧ Chunk false e s f (tailLog false e) (tailData e) [] := by
  have live32 := done.live
  have keep32 := done.save
  obtain ⟨s36,eq32⟩ : ∃ t, t = X86.step (f32) s := ⟨_,rfl⟩
  have facts32 := step_add_rsp s live32
  try dsimp only at facts32
  erw [← eq32] at facts32
  obtain ⟨live36,fp36,mem36,ip36,df36,val36,reg36⟩ := facts32
  have keep36 : Saved e s36 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep32 reg36
  have pc36 : s36.rip = e.base + addr 36 := ip36.trans (pcAdd (i := 32) done.pc 4)
  have sp36 : s36.regs.get .rsp = caller e := val36.trans (by rw [done.sp];exact freeStack false e)
  have cl := intact v done.frame
  have c1 := single (off := 32) (i := f32) (s := s) h v cl done.pc
    rfl (by decide) done.live eq32 (by rw [done.sp];exact atFrame _ _) [] [] rfl rfl
  have can : canonical (s36.mem.readSize .q (s36.regs.get .rsp)) = true := by
    rw [sp36,mem36,done.ret];exact v.returnCanonical
  obtain ⟨s100,eq36⟩ : ∃ t, t = X86.step (f36) s36 := ⟨_,rfl⟩
  have facts36 := step_ret_q s36 live36 can
  try dsimp only at facts36
  erw [← eq36] at facts36
  obtain ⟨live100,fp100,mem100,ip100,df100,val100,reg100⟩ := facts36
  have keep100 : Saved e s100 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) keep36 reg100
  have c2 := single (off := 36) (i := f36) (s := s36) h v (by rw [mem36];exact cl) pc36
    rfl (by decide) live36 eq36 (by rw [sp36];exact atTop _ _) (tailData e) []
    (by change [DataAccess.mk false (s36.regs.get .rsp) 8] = _;rw [sp36];rfl) rfl
  refine ⟨s100,⟨⟨?_,?_,keep100,?_⟩,?_,?_,?_⟩,c1.join c2⟩
  · rw [ip100,sp36,mem36,done.ret];rfl
  · rw [val100,sp36];rfl
  · rw [df100,df36,done.df]
  · rw [fp100,fp36,done.fp]
  · rw [mem100,mem36];exact done.frame
  · rw [mem100,mem36,reg100 .rax (by decide),reg36 .rax (by decide)];exact done.ok

end Lantern.Proofs.X86_64.CheckpointBlock
