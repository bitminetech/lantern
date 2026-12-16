import LanternProofs.X86_64.DbFindRoot.Leave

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

def shownBytes (e : Contract.Env) (b : Bool) (ds : List DataAccess) :=
  ((ds.filter (·.write == b)).flatMap DataAccess.addresses).filter
    fun p => !(decide (stack e p)) && !(decide (Contract.code e p))

structure Resume (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  outside : ∀ q, ¬stack e q → ¬Writable a q → s.mem.read q = m q
  db : s.mem.readSize .q (frame e) = addr a.table
  out : s.mem.readSize .q (rsp e - addr 16) = addr a.out
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  result : s.mem.readSize .q (addr a.out) = addr (found m a)

theorem resume (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Pre e e a l s) :
    ∃ t, Ready e l t 18 ∧ Resume e m a t ∧ closes 0 (body e l m a) = true ∧
      Chunk e e s t (body e l m a) (shownBytes e false (data e l m a))
        (shownBytes e true (data e l m a)) [] := by
  obtain ⟨t,r,cl,_,live,ret,mem,acc,calls,sp⟩ := invoke h v ent p
  have keepM (q) (nw : ¬Writable a q) : t.mem.read q = s.mem.read q := by
    rw [mem];exact writeSize_q_unchanged _ _ _ ent.outFits q nw
  have same (j : Nat) (hj : j ≤ 32) :
      t.mem.readSize .q (rsp e - addr j) = s.mem.readSize .q (rsp e - addr j) := by
    apply readSize_eq_of_agree
    intro i hi
    exact keepM _ (v.stackApart _ (slotIn h v j hj _ (slotByte h v j hj i hi))).2.2
  have outer (q) (ns : ¬stack e q) (nw : ¬Writable a q) :=
    (keepM q nw).trans (p.outside q ns)
  refine ⟨t,⟨live,?_,?_,ret.1.2.2.2,fun g hg => (ret.1.2.2.1 g hg).trans (p.saved g hg),?_⟩,
    ⟨fun q ns nw => (outer q ns nw).trans (v.memory q),
     (same 24 (by decide)).trans p.db,(same 16 (by decide)).trans p.out,?_,?_⟩,
    cl,run_mono (liftFetch h) r,?_,?_,calls,?_⟩
  · exact ret.1.1.trans (by change s.mem.readSize .q (s.regs.get .rsp) = _;rw [p.sp,p.ret])
  · refine ret.1.2.1.trans ?_
    change s.regs.get .rsp + 8 = frame e
    rw [p.sp,← fsub];bv_omega
  · exact fun q im => outer q (fun st => (v.stackApart q st).1 im) (fun wr => v.dataApart q wr im)
  · have eq := same 0 (by decide)
    simp [addr] at eq
    exact eq.trans p.caller
  · rw [mem]
    refine readSize_q_writeN_self s.mem (addr a.out) (addr (found m a)) ?_
    have fit := ent.outFits
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    exact fit
  · unfold dataBytes obs;rw [acc];rfl
  · unfold dataBytes obs;rw [acc];rfl
  · intro x hx
    have eq : x.1.regs.get .rsp = s.regs.get .rsp := sp x hx
    rw [eq,p.sp,callAddr,h.bound]
    have eq : rsp e + 8 - (rsp e - addr 32) = 40#64 := by unfold addr;bv_omega
    rw [eq];decide

end Lantern.Proofs.X86_64.DbFindRoot
