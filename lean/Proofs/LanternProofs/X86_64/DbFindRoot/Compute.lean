import LanternProofs.X86_64.DbFindRoot.Store

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

def calcTrace (e : Contract.Env) : Trace := [word e 32 i32,word e 36 i36]

theorem compute (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a t)
    (p : Ready e l s 32) (mem0 : s.mem = t.mem) (value : s.regs.get .rax = addr (found m a)) :
    ∃ f, Chunk e e s f (calcTrace e) (visible e (addr (a.table+8))) [] [] ∧
      Ready e l f 40 ∧ f.mem = t.mem ∧ f.regs.get .rax = addr (found m a + first m a) := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i32 s := ⟨_,rfl⟩
  have facts := BaseReward.step_mov_load_rsp s .rcx 0#64 4 p.live
  erw [← eq] at facts
  obtain ⟨live,mem,ip,df,val,reg⟩ := facts
  have pu := tick (t:=u) (k:=4) (g:=.rcx) p live mem ip df (by simp [sysvCalleeSaved]) (by decide) reg
  rw [p.sp,BitVec.add_zero,mem0,r.db] at val
  have c := single (viewer:=e) (off:=32) (i:=i32) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] (by
      rw [visibleOne (b:=s.regs.get .rsp) (by simp [i32,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [p.sp];exact masked h v (fun _ => id) 24 (by decide)) rfl rfl
  obtain ⟨f,eq'⟩ : ∃ f, f = X86.step i36 u := ⟨_,rfl⟩
  have facts := step_add_reg_mem_q u .rax {base:=some .rcx,disp:=8} 4 live rfl
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',val',reg'⟩ := facts
  have pt := tick (t:=f) (k:=4) (g:=.rax) pu live' mem' ip' df' (by simp [sysvCalleeSaved]) (by decide) reg'
  have ea : u.regs.get .rcx + 8#64 = addr (a.table+8) := by rw [val];exact (BitVec.ofNat_add ..).symm
  have d := single (viewer:=e) (off:=36) (i:=i36) h v pu.clean pu.ip rfl (by decide)
    live eq' (depthLocal h pu.sp) (visible e (addr (a.table+8))) [] [] (by
      rw [visibleOne (b:=u.regs.get .rcx + 8#64) (by simp [i36,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ea]) rfl rfl
  have inp : Inputs m t.mem.read a := fun q rd =>
    (r.outside q (fun st => (v.stackApart q st).2.1 (.inl rd)) (ent.apart rd)).symm
  refine ⟨f,c.join d,pt,mem'.trans (mem.trans mem0),?_⟩
  simp [Ea.addr,Ea.offset] at val'
  rw [val',ea,mem,mem0,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) ent.firstFit,
    reg _ (by decide),value,← inp.table ent (d:=8) (by have := ent.headerFit;omega)]
  exact (BitVec.ofNat_add ..).symm

end Lantern.Proofs.X86_64.DbFindRoot
