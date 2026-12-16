import LanternProofs.X86_64.BaseReward.RootEnter

namespace Lantern.Proofs.X86_64.BaseReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseRewardPerIncrement
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

def total (m : Memory) (a : Args) := GetTotalActiveBalance.expectedTotalActiveBalance m a
def divisor (m : Memory) (a : Args) := IntegerSquareroot.ref (total m a)

structure RootDone (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) : Prop where
  ready : Ready e f 38
  outside : Outside e f.mem
  out : f.mem.readSize .q (rsp e - 40#64) = addr a.out
  caller : f.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  root : f.mem.readSize .q (rsp e - 24#64) = BitVec.ofNat 64 (divisor m a)
  lower : 0 < divisor m a
  upper : divisor m a < 2 ^ 64

set_option maxHeartbeats 800000 in
theorem rootRun {u : Cpu} (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (pre : AtRoot e viewer l s u)
    (r : Resume e m a t) (eq : s.mem = t.mem) (ok : good m a) :
    ∃ f tr, Chunk e viewer u f tr [] [] [] ∧ closes 0 tr = true ∧
      tr.map Prod.fst = lantern_integer_squareroot.pcs l.root (total m a) ∧
      tr.length ≤ 652 ∧ RootDone e m a f := by
  have w := r.result (r.status.trans ok)
  have ft := slotFits h v 32 (by decide)
  have inp : u64At u.mem.read (tmp e) = total m a := by
    rw [← u64At_eq_readSize_q_toNat _ _ ft]
    have addrTmp : addr (tmp e) = rsp e - 32#64 := by
      simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [addrTmp,pre.mem,other h v _ 48 32 (by decide) (by decide) (by decide),
      eq,← addrTmp,u64At_eq_readSize_q_toNat _ _ ft]
    exact w.2
  have out : Outside e s.mem := eq.symm ▸ r.outside
  let c := rootEnv e l u
  have sub : ∀ p, stack c p → stack viewer p := fun p hp => incl p (rootStack h v pre p hp).1
  have fix : lantern_integer_squareroot.fixEnv c := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,tr,run,closed,live,pcs,len,nocall,rd,wr,sp,mem,_,ret⟩ :=
    lantern_integer_squareroot.evalIn c viewer sub u.mem.read (rootArgs e) (rootEntry h v) fix
      (rootAdmissible h v pre out) rfl
  have dest : addr (rootSlot e) = rsp e - 24#64 := by
    simp only [rootSlot,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have val : f.mem = u.mem.writeN (rsp e - 24#64) (BitVec.ofNat 64 (divisor m a)) 8 := by
    change f.mem = u.mem.writeN (addr (rootSlot e)) (BitVec.ofNat 64 (IntegerSquareroot.ref (u64At u.mem.read (tmp e)))) 8 at mem
    rw [inp,dest] at mem
    exact mem
  have outside : Outside e f.mem := by
    rw [val,pre.mem]; exact store h v (store h v out 48 (by decide) _) 24 (by decide) _
  refine ⟨f,tr,⟨run_mono (rootFetch h u) run,?_,?_,?_,?_⟩,closed,?_,?_,⟨live,?_,?_,ret.2.2.2,?_,cleanStack v outside⟩,
    outside,?_,?_,?_,positive m a w.1,IntegerSquareroot.ref_lt _ w.1⟩
  · apply rd.trans
    change visible viewer (addr (tmp e)) = []
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact masked h v incl 32 (by decide)
  · apply wr.trans
    change visible viewer (addr (rootSlot e)) = []
    rw [dest]; exact masked h v incl 24 (by decide)
  · exact calls_eq_nil_of_no_call e _ (fun z hz => by
      obtain ⟨⟨_, _⟩, htr, hpe⟩ := List.mem_map.mp (observe_mem_snd hz)
      exact (congrArg (fun ins => isCall ins = false) hpe).mp (nocall _ htr))
  · intro z hz
    have he : z.1.regs.get .rsp = u.regs.get .rsp := sp z hz
    rw [he,pre.sp,show rsp e + 8 - (rsp e - 48#64) = 56#64 by bv_omega]
    decide
  · exact pcs.trans (congrArg (lantern_integer_squareroot.pcs l.root) inp)
  · rw [len]
    have lt := u64At_lt u.mem.read (rootArgs e).n
    split
    · omega
    · have := IntegerSquareroot.newtonCount_le (u64At u.mem.read (rootArgs e).n) (by omega)
      omega
  · have pc : f.rip = u.mem.readSize .q (u.regs.get .rsp) := ret.1
    rw [pc,pre.sp,pre.ret]
  · have eqsp : f.regs.get .rsp = u.regs.get .rsp + 8 := ret.2.1
    rw [eqsp,pre.sp]; bv_omega
  · exact fun g hg => (ret.2.2.1 g hg).trans (pre.saved g hg)
  · rw [val,other h v _ 24 40 (by decide) (by decide) (by decide),
      pre.mem,other h v _ 48 40 (by decide) (by decide) (by decide),eq,r.out]
  · rw [← BitVec.sub_zero (rsp e),val,other h v _ 24 0 (by decide) (by decide) (by decide),
      pre.mem,other h v _ 48 0 (by decide) (by decide) (by decide),eq,BitVec.sub_zero,r.caller]
  · rw [val,readSize_q_writeN_self _ _ _ (slotFits h v 24 (by decide))]

end Lantern.Proofs.X86_64.BaseReward
