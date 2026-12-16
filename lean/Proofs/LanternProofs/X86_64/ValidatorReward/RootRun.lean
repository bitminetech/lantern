import LanternProofs.X86_64.ValidatorReward.RootEnter

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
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


open BaseReward (u64At_eq_readSize_q_toNat)
def operand (m : Memory) (a : Args) :=
  if early a then IntegerSquareroot.ref (total m a) else response m a

def opAddr (e : Contract.Env) (l : Site) :=
  if l.k then rsp e - 24#64 else rsp e - 16#64

def beginPC (l : Site) := if l.k then 51 else 36

structure RootDone (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (f : Cpu) : Prop where
  ready : Ready e l f (beginPC l)
  outside : Outside e f.mem
  out : f.mem.readSize .q (localAddr e l 16) = addr a.out
  arg0 : f.mem.readSize .q (localAddr e l 0) = addr a.state
  arg1 : f.mem.readSize .q (localAddr e l 8) = addr a.index
  caller : f.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  value : f.mem.readSize .q (opAddr e l) = addr (operand m a)
  lower : l.k = true → 0 < operand m a
  upper : operand m a < 2 ^ 64

theorem later (h : Layout e a l) (v : Valid e m a) (late : l.k = false)
    (ready : Ready e l s 36) (r : Resume e m a l t) (eq : s.mem = t.mem) (ok : good m a) :
    RootDone e m a l s := by
  have w := r.result (r.status.trans ok)
  refine ⟨by rw [beginPC,late];exact ready,eq.symm ▸ r.outside,eq.symm ▸ r.out,eq.symm ▸ r.arg0,
    eq.symm ▸ r.arg1,eq.symm ▸ r.caller,?_,fun ht => (by cases late.symm.trans ht),?_⟩
  · have same : tmp e l = slot e 16 := by unfold tmp own;rw [late];rfl
    rw [same] at w
    have ea : addr (slot e 16) = rsp e - 16#64 := by simp only [addr,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [opAddr,late,Bool.false_eq_true,ite_false,operand,← h.fork,eq]
    rw [← ea,u64At_eq_readSize_q_toNat _ _ (slotFits h v 16 (by decide)),w.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt w.1]
  · simpa only [operand,← h.fork,late,Bool.false_eq_true,ite_false] using w.1

theorem rootRun {u : Cpu} (h : Layout e a l) (v : Valid e m a)
    (old : l.k = true) (incl : ∀ p, stack e p → stack viewer p) (pre : AtRoot e viewer l s u)
    (r : Resume e m a l t) (eq : s.mem = t.mem) (ok : good m a) :
    ∃ f tr, Chunk e viewer u f tr [] [] [] ∧ closes 0 tr = true ∧
      tr.map Prod.fst = lantern_integer_squareroot.pcs l.root (total m a) ∧
      tr.length ≤ 652 ∧ RootDone e m a l f := by
  have w := r.result (r.status.trans ok)
  have et : tmp e l = BaseReward.tmp e := by unfold tmp own;rw [old];rfl
  rw [response,← h.fork,ite_eq_left old,et] at w
  have ft := slotFits h v 32 (by decide)
  have inp : u64At u.mem.read (BaseReward.tmp e) = total m a := by
    rw [← u64At_eq_readSize_q_toNat _ _ ft]
    have addrTmp : addr (BaseReward.tmp e) = rsp e - 32#64 := by
      simp only [BaseReward.tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [addrTmp,pre.mem,other h v _ 64 32 (by decide) (by decide) (by decide),
      eq,← addrTmp,u64At_eq_readSize_q_toNat _ _ ft]
    exact w.2
  have out : Outside e s.mem := eq.symm ▸ r.outside
  let c := rootEnv e l u
  have sub : ∀ p, stack c p → stack viewer p := fun p hp => incl p (rootStack h v pre p hp).1
  have fix : lantern_integer_squareroot.fixEnv c := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,tr,run,closed,live,pcs,len,nocall,rd,wr,sp,mem,_,ret⟩ :=
    lantern_integer_squareroot.evalIn c viewer sub u.mem.read (BaseReward.rootArgs e) (rootEntry h v) fix
      (rootAdmissible h v pre out) rfl
  have dest : addr (BaseReward.rootSlot e) = rsp e - 24#64 := by
    simp only [BaseReward.rootSlot,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have val : f.mem = u.mem.writeN (rsp e - 24#64) (BitVec.ofNat 64 (IntegerSquareroot.ref (total m a))) 8 := by
    change f.mem = u.mem.writeN (addr (BaseReward.rootSlot e)) (BitVec.ofNat 64 (IntegerSquareroot.ref (u64At u.mem.read (BaseReward.tmp e)))) 8 at mem
    rw [inp,dest] at mem
    exact mem
  have outside : Outside e f.mem := by
    rw [val,pre.mem]; exact store h v (store h v out 64 (by decide) _) 24 (by decide) _
  refine ⟨f,tr,⟨run_mono (rootFetch h old u) run,?_,?_,?_,?_⟩,closed,?_,?_,⟨live,?_,?_,ret.2.2.2,?_,cleanStack v outside⟩,
    outside,?_,?_,?_,?_,?_,?_,?_⟩
  · apply rd.trans
    change visible viewer (addr (BaseReward.tmp e)) = []
    simp only [BaseReward.tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact masked h v incl 32 (by decide)
  · apply wr.trans
    change visible viewer (addr (BaseReward.rootSlot e)) = []
    rw [dest]; exact masked h v incl 24 (by decide)
  · exact calls_eq_nil_of_no_call e _ (fun z hz => by
      obtain ⟨⟨_, _⟩, htr, hpe⟩ := List.mem_map.mp (observe_mem_snd hz)
      exact (congrArg (fun ins => isCall ins = false) hpe).mp (nocall _ htr))
  · intro z hz
    have he : z.1.regs.get .rsp = u.regs.get .rsp := sp z hz
    rw [he,pre.sp,show rsp e + 8 - (rsp e - 64#64) = 72#64 by bv_omega,h.bound,low,old]
    decide
  · exact pcs.trans (congrArg (lantern_integer_squareroot.pcs l.root) inp)
  · rw [len]
    have lt := u64At_lt u.mem.read (BaseReward.rootArgs e).n
    split
    · omega
    · have := IntegerSquareroot.newtonCount_le (u64At u.mem.read (BaseReward.rootArgs e).n) (by omega)
      omega
  · have pc : f.rip = u.mem.readSize .q (u.regs.get .rsp) := ret.1
    rw [pc,pre.sp,pre.ret,beginPC,old];rfl
  · have eqsp : f.regs.get .rsp = u.regs.get .rsp + 8 := ret.2.1
    rw [eqsp,pre.sp,frame,own,old,ite_eq_left rfl];bv_omega
  · exact fun g hg => (ret.2.2.1 g hg).trans (pre.saved g hg)
  · have keep := r.out
    simp only [localAddr,own,old,ite_true] at keep ⊢
    rw [val,other h v _ 24 40 (by decide) (by decide) (by decide),
      pre.mem,other h v _ 64 40 (by decide) (by decide) (by decide),eq]
    exact keep
  · have keep := r.arg0
    simp only [localAddr,own,old,ite_true] at keep ⊢
    rw [val,other h v _ 24 56 (by decide) (by decide) (by decide),
      pre.mem,other h v _ 64 56 (by decide) (by decide) (by decide),eq]
    exact keep
  · have keep := r.arg1
    simp only [localAddr,own,old,ite_true] at keep ⊢
    rw [val,other h v _ 24 48 (by decide) (by decide) (by decide),
      pre.mem,other h v _ 64 48 (by decide) (by decide) (by decide),eq]
    exact keep
  · rw [← BitVec.sub_zero (rsp e),val,other h v _ 24 0 (by decide) (by decide) (by decide),
      pre.mem,other h v _ 64 0 (by decide) (by decide) (by decide),eq,BitVec.sub_zero,r.caller]
  · simp only [opAddr,operand,← h.fork,old,ite_true]
    rw [val,readSize_q_writeN_self _ _ _ (slotFits h v 24 (by decide))]

  · intro _
    simp only [operand,← h.fork,old,ite_true]
    exact GetBaseRewardPerIncrement.positive m a.toArgs w.1
  · simp only [operand,← h.fork,old,ite_true]
    exact IntegerSquareroot.ref_lt _ w.1

end Lantern.Proofs.X86_64.ValidatorReward
