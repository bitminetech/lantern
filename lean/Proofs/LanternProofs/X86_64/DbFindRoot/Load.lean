import LanternProofs.X86_64.DbFindRoot.Steps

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

theorem tick {j k : Nat} {g : GPR} (p : Ready e l s j)
    (live : t.ms = none) (mem : t.mem = s.mem) (pc : t.rip = s.rip + addr k)
    (df : t.flags.df = s.flags.df) (ng : g ∉ sysvCalleeSaved) (ns : GPR.rsp ≠ g)
    (reg : ∀ x, x ≠ g → t.regs.get x = s.regs.get x) : Ready e l t (j+k) :=
  ⟨live,by rw [pc,p.ip,BitVec.add_assoc,BitVec.ofNat_add],
    (reg _ ns).trans p.sp,df.trans p.df,keep ng p.saved reg,by rw [mem];exact p.clean⟩

def loadTrace (e : Contract.Env) : Trace := [word e 18 i18,word e 23 i23]

theorem getIndex (h : Layout e a l) (v : Valid e m a) (p : Ready e l s 18) (r : Resume e m a s) :
    ∃ t, Chunk e e s t (loadTrace e) (visible e (addr a.out)) [] [] ∧
      Ready e l t 26 ∧ t.mem = s.mem ∧ t.regs.get .rax = addr (found m a) := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i18 s := ⟨_,rfl⟩
  have facts := BaseReward.step_mov_load_rsp s .rcx 8#64 5 p.live
  erw [← eq] at facts
  obtain ⟨live,mem,ip,df,val,reg⟩ := facts
  have pu := tick (t:=u) (k:=5) (g:=.rcx) p live mem ip df (by simp [sysvCalleeSaved]) (by decide) reg
  have ea : s.regs.get .rsp + 8#64 = rsp e - addr 16 := by rw [p.sp];unfold frame addr;bv_omega
  rw [ea,r.out] at val
  have c := single (viewer:=e) (off:=18) (i:=i18) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] (by
      rw [visibleOne (b:=s.regs.get .rsp + 8#64) (by simp [i18,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [ea];exact masked h v (fun _ => id) 16 (by decide)) rfl rfl
  obtain ⟨t,eq'⟩ : ∃ t, t = X86.step i23 u := ⟨_,rfl⟩
  have facts := step_mov_load_rcx u 0#64 .rax 3 live
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',val',reg'⟩ := facts
  have pt := tick (t:=t) (k:=3) (g:=.rax) pu live' mem' ip' df' (by simp [sysvCalleeSaved]) (by decide) reg'
  have d := single (viewer:=e) (off:=23) (i:=i23) h v pu.clean pu.ip rfl (by decide)
    live eq' (depthLocal h pu.sp) (visible e (addr a.out)) [] [] (by
      rw [visibleOne (b:=u.regs.get .rcx) (by simp [i23,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),val]) rfl rfl
  exact ⟨t,c.join d,pt,mem'.trans mem,by rw [val',mem,val,BitVec.add_zero,r.result]⟩

end Lantern.Proofs.X86_64.DbFindRoot
