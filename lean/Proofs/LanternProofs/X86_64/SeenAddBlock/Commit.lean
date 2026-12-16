import LanternProofs.X86_64.SeenAddBlock.Epilogue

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


def goodTrace (e : Contract.Env) :=
  [word e 210 i210,word e 215 i215,word e 219 i219,word e 224 i224,word e 228 i228] ++ lastTrace e 230

def goodWrites (e : Contract.Env) (p : Nat) :=
  visible e (addr (p+32)) ++ visible e (addr (p+40))

def fullTrace (e : Contract.Env) :=
  word e 235 i235 :: lastTrace e 240

def Post (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) :=
  result m a (f.regs.get .rax).toNat f.mem.read ∧ Unchanged (stack e) m a f.mem.read

theorem commit (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c210 : Cursor e l s 210) (loc210 : Locals e m a s) (pr210 : Progress (stack e) m a 4 s.mem.read)
    (d210 : s.regs.get .rax = addr (dest m a)) :
    ∃ f, Chunk e e s f (goodTrace e) [] (goodWrites e (dest m a)) [] ∧ Returned e f ∧ Post e m a f := by
  let s210 := s
  have incl : ∀ q, stack e q → stack e q := fun _ => id
  have ea210 : s210.regs.get .rsp + 16#64 = cell e a 16 := by rw [c210.sp];exact cellEq e a 16 (by decide)
  obtain ⟨s215,c215,p210,m215,v215,reg215⟩ := advance (viewer:=e) (d:=.rdx) (rd:=[]) (x:=i210)
    h v c210 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s210.regs.get .rsp + 16#64)
      (by simp [i210,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,s210]),ea210]
        exact masked h v incl 88 (by decide)) rfl rfl (loadQ s210 .rsp 16#64 .rdx 5 c210.live)
  have val215 : s215.regs.get .rdx = addr (u64At m a.payload) := by rw [v215,ea210,loc210.payload]
  have ad215 : s215.regs.get .rax + 32#64 = addr (dest m a+32) := by
    rw [reg215 _ (by decide),d210];exact (BitVec.ofNat_add ..).symm
  have dst215 := ent.target (d:=32) pr210.ok (by decide) (by decide) (.inr (by decide))
  have step215 : X86.step i215 s215 =
      (s215.writeMem .q (addr (dest m a+32)) (addr (u64At m a.payload))).setRip (s215.rip+4#64) := by
    have hl : s215.stopped = false := by simp [Cpu.stopped,c215.live]
    rw [← ad215,← val215]
    simp [X86.step,i215,hl,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
      Ea.addr,Ea.offset,getReg_q] <;> rfl
  obtain ⟨s219,c219,p215,wr219,reg219,keep219⟩ := writeStep (viewer:=e) (i:=i215) h v c215 rfl
    (by decide) dst215 (SeenSize.u64At_lt m a.payload) step215
    (by rw [← ad215];simp [i215,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]) rfl
  have loc219 := Locals.keep (t:=s219) (loc210.same (t:=s215) m215) keep219
  have pr215 : Progress (stack e) m a 4 s215.mem.read := by rw [m215]; exact pr210
  have pr219 := pr215.next ent (by decide) (.inr (by decide)) wr219
  have d219 : s219.regs.get .rax = addr (dest m a) := by rw [reg219,reg215 _ (by decide),d210]
  have ea219 : s219.regs.get .rsp + 24#64 = cell e a 24 := by rw [c219.sp];exact cellEq e a 24 (by decide)
  obtain ⟨s224,c224,p219,m224,v224,reg224⟩ := advance (viewer:=e) (d:=.rdx) (rd:=[]) (x:=i219)
    h v c219 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    (by rw [visibleQ (b:=s219.regs.get .rsp + 24#64)
      (by simp [i219,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset,s210]),ea219]
        exact masked h v incl 80 (by decide)) rfl rfl (loadQ s219 .rsp 24#64 .rdx 5 c219.live)
  have val224 : s224.regs.get .rdx = addr (u64At m a.slot) := by rw [v224,ea219,loc219.slot]
  have ad224 : s224.regs.get .rax + 40#64 = addr (dest m a+40) := by
    rw [reg224 _ (by decide),d219];exact (BitVec.ofNat_add ..).symm
  have dst224 := ent.target (d:=40) pr219.ok (by decide) (by decide) (.inr (by decide))
  have step224 : X86.step i224 s224 =
      (s224.writeMem .q (addr (dest m a+40)) (addr (u64At m a.slot))).setRip (s224.rip+4#64) := by
    have hl : s224.stopped = false := by simp [Cpu.stopped,c224.live]
    rw [← ad224,← val224]
    simp [X86.step,i224,hl,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
      Ea.addr,Ea.offset,getReg_q] <;> rfl
  obtain ⟨s228,c228,p224,wr228,reg228,keep228⟩ := writeStep (viewer:=e) (i:=i224) h v c224 rfl
    (by decide) dst224 (SeenSize.u64At_lt m a.slot) step224
    (by rw [← ad224];simp [i224,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]) rfl
  have loc228 := Locals.keep (t:=s228) (loc219.same (t:=s224) m224) keep228
  have pr224 : Progress (stack e) m a 5 s224.mem.read := by rw [m224]; exact pr219
  have pr228 := pr224.next ent (by decide) (.inr (by decide)) wr228

  obtain ⟨s230,c230,p228,m230,val,_⟩ := advance (viewer:=e) (d:=.rax) (rd:=[]) (x:=i228)
    h v c228 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (BaseReward.c_step_xor_d_self s228 .rax 2 c228.live)
  obtain ⟨f,ep,ret,_,mf,cf⟩ := leave h v incl s230 c230 (by rw [m230,loc228.caller]) rfl rfl (by decide)
  have all := p210.join (p215.join (p219.join (p224.join (p228.join ep))))
  simp only [List.append_nil,List.nil_append] at all
  refine ⟨f,all,ret,?_⟩
  unfold Post;rw [mf,m230,cf,val];exact ⟨pr228.finish,pr228.stable⟩

theorem full (h : Layout e a l) (v : Valid e m a) (no : ¬sufficient m a)
    (c : Cursor e l s 235) (loc : Locals e m a s) (out : Outside e s.mem) :
    ∃ f, Chunk e e s f (fullTrace e) [] [] [] ∧ Returned e f ∧ Post e m a f := by
  obtain ⟨s240,c240,p235,m240,val,_⟩ := advance (viewer:=e) (d:=.rax) (rd:=[]) (x:=i235)
    h v c rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_mov_reg_imm_d s .rax 1#64 5 c.live)
  obtain ⟨f,ep,ret,_,mf,cf⟩ := leave h v (viewer:=e) (fun _ => id) s240 c240 (by rw [m240,loc.caller])
    rfl rfl (by decide)
  refine ⟨f,p235.join ep,ret,?_⟩
  unfold Post;rw [mf,m240,cf,val]
  exact ⟨fullResult no,fun q ns _ => (out q ns).trans (v.memory q)⟩

end Lantern.Proofs.X86_64.SeenAddBlock
