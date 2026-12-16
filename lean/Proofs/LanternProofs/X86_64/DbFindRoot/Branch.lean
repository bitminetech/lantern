import LanternProofs.X86_64.DbFindRoot.Load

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

def branchTrace (e : Contract.Env) : Trace := [word e 26 i26,word e 30 i30]

theorem branch (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (p : Ready e l s 26)
    (val : s.regs.get .rax = addr (found m a)) :
    ∃ t, Chunk e e s t (branchTrace e) [] [] [] ∧
      Ready e l t (if found m a = missing then 40 else 32) ∧
      t.mem = s.mem ∧ t.regs.get .rax = addr (found m a) := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i26 s := ⟨_,rfl⟩
  have facts := cmp s p.live
  rw [← eq] at facts
  obtain ⟨live,mem,ip,df,zf,reg⟩ := facts
  have pc : u.rip = e.base + 30#64 := by rw [ip,p.ip,BitVec.add_assoc];rfl
  have cl : Clean e u.mem := by rw [mem];exact p.clean
  have sp : u.regs.get .rsp = frame e := by rw [reg,p.sp]
  have c := single (viewer:=e) (off:=26) (i:=i26) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] rfl rfl rfl
  have iff : s.regs.get .rax = -1#64 ↔ found m a = missing := by
    rw [val]
    refine ⟨fun h => ?_,fun h => by rw [h];rfl⟩
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.foundLt] at hn
    exact hn
  have sel : (if Cc.eval .e u.flags then u.rip + 2#64 + 8#64 else u.rip + 2#64) =
      e.base + addr (if found m a = missing then 40 else 32) := by
    simp only [zf,decide_eq_true_eq,iff,pc]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  have can : canonical (if Cc.eval .e u.flags then u.rip + 2#64 + 8#64 else u.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨t,eq'⟩ : ∃ t, t = X86.step i30 u := ⟨_,rfl⟩
  have facts := BaseReward.c_step_jcc u .e 8#64 2 live can
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',reg'⟩ := facts
  have d := single (viewer:=e) (off:=30) (i:=i30) h v cl pc rfl (by decide)
    live eq' (depthLocal h sp) [] [] [] rfl rfl rfl
  refine ⟨t,c.join d,⟨live',ip'.trans sel,by rw [reg',sp],by rw [df',df,p.df],?_,
    by rw [mem'];exact cl⟩,mem'.trans mem,by rw [reg',reg,val]⟩
  intro g hg
  rw [reg',reg];exact p.saved g hg

end Lantern.Proofs.X86_64.DbFindRoot
