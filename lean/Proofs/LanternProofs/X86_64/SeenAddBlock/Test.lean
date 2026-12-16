import LanternProofs.SeenAddBlockStores
import LanternProofs.X86_64.SeenAddBlock.Resume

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

structure Cursor (e : Contract.Env) (_l : Site) (s : Cpu) (pc : Nat) : Prop where
  live : s.ms = none
  ip : s.rip = e.base + BitVec.ofNat 64 pc
  sp : s.regs.get .rsp = frame e
  df : s.flags.df = false
  saved : Saved e s
  clean : Clean e s.mem
def word (e : Contract.Env) (n : Nat) (inst : Instr) := (e.base + addr n,inst)

theorem tick {j k : Nat} {g : GPR} (p : Cursor e l s j)
    (live : t.ms = none) (mem : t.mem = s.mem) (pc : t.rip = s.rip + addr k)
    (df : t.flags.df = s.flags.df) (ng : g ∉ sysvCalleeSaved) (ns : GPR.rsp ≠ g)
    (reg : ∀ x, x ≠ g → t.regs.get x = s.regs.get x) : Cursor e l t (j+k) :=
  ⟨live,by rw [pc,p.ip,BitVec.add_assoc,BitVec.ofNat_add],
    (reg _ ns).trans p.sp,df.trans p.df,keep ng p.saved reg,by rw [mem];exact p.clean⟩

theorem cmp (s : Cpu) (hlive : s.ms = none) :
    let t := X86.step i114 s
    t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 4#64 ∧ t.flags.df = s.flags.df ∧
    Cc.eval .e t.flags = decide (s.regs.get .rax = -1#64) ∧ t.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped,hlive]
  have eq : X86.step i114 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (-1#64) s.flags)).setRip (s.rip+4#64) := by
    simp [i114,X86.step,hstop,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand]
  rw [eq]
  refine ⟨hlive,rfl,rfl,rfl,?_,rfl⟩
  simp only [Cpu.setRip_flags,Cpu.setFlags_flags,Cc.eval,Flags.sub,Flags.fromResult,
    Flags.subResult,Value.isZero,getReg_q,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

def branchTrace (e : Contract.Env) : Trace := [word e 114 i114,word e 118 i118]

theorem branch (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (p : Cursor e l s 114)
    (val : s.regs.get .rax = addr (found m a)) :
    ∃ t, Chunk e viewer s t (branchTrace e) [] [] [] ∧
      Cursor e l t (if found m a = missing then 131 else 120) ∧
      t.mem = s.mem ∧ t.regs.get .rax = addr (found m a) := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i114 s := ⟨_,rfl⟩
  have facts := cmp s p.live
  rw [← eq] at facts
  obtain ⟨live,mem,ip,df,zf,reg⟩ := facts
  have pc : u.rip = e.base + 118#64 := by rw [ip,p.ip,BitVec.add_assoc];rfl
  have cl : Clean e u.mem := by rw [mem];exact p.clean
  have sp : u.regs.get .rsp = frame e := by rw [reg,p.sp]
  have c := single (viewer:=viewer) (off:=114) (i:=i114) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] rfl rfl rfl
  have iff : s.regs.get .rax = -1#64 ↔ found m a = missing := by
    rw [val]
    refine ⟨fun h => ?_,fun h => by rw [h];rfl⟩
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ent.foundLt] at hn
    exact hn
  have sel : (if Cc.eval .e u.flags then u.rip + 2#64 + 11#64 else u.rip + 2#64) =
      e.base + addr (if found m a = missing then 131 else 120) := by
    simp only [zf,decide_eq_true_eq,iff,pc]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  have can : canonical (if Cc.eval .e u.flags then u.rip + 2#64 + 11#64 else u.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl)
    rw [linkedBytes_size]
    split <;> decide
  obtain ⟨t,eq'⟩ : ∃ t, t = X86.step i118 u := ⟨_,rfl⟩
  have facts := BaseReward.c_step_jcc u .e 11#64 2 live can
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',reg'⟩ := facts
  have d := single (viewer:=viewer) (off:=118) (i:=i118) h v cl pc rfl (by decide)
    live eq' (depthLocal h sp) [] [] [] rfl rfl rfl
  refine ⟨t,c.join d,⟨live',ip'.trans sel,by rw [reg',sp],by rw [df',df,p.df],?_,
    by rw [mem'];exact cl⟩,mem'.trans mem,by rw [reg',reg,val]⟩
  intro g hg
  rw [reg',reg];exact p.saved g hg


theorem getIndex (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (r : Resume e m a s)
    (incl : ∀ p, stack e p → stack viewer p) :
    ∃ t, Chunk e viewer s t (word e 109 i109 :: branchTrace e) [] [] [] ∧
      Cursor e l t (if found m a = missing then 131 else 120) ∧ t.mem = s.mem ∧
      t.regs.get .rax = addr (found m a) := by
  have p : Cursor e l s 109 := ⟨r.live,r.pc,r.sp,r.df,r.saved,cleanStack v r.outside⟩
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i109 s := ⟨_,rfl⟩
  have facts := loadQ s .rsp 80#64 .rax 5 p.live
  erw [← eq] at facts
  obtain ⟨live,mem,ip,df,val,reg⟩ := facts
  have pu := tick (t:=u) (k:=5) (g:=.rax) p live mem ip df (by simp [sysvCalleeSaved]) (by decide) reg
  have ea : s.regs.get .rsp + 80#64 = cell e a 80 := by rw [p.sp];exact cellEq e a 80 (by decide)
  rw [ea,r.result] at val
  have c := single (viewer:=viewer) (off:=109) (i:=i109) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] (by
      rw [visibleQ (b:=s.regs.get .rsp + 80#64) (by simp [i109,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ea]
      exact masked h v incl 24 (by decide)) rfl rfl
  obtain ⟨t,d,rd,me,va⟩ := branch (viewer:=viewer) h v ent pu val
  exact ⟨t,c.join d,rd,me.trans mem,va⟩

end Lantern.Proofs.X86_64.SeenAddBlock
