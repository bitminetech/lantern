import LanternProofs.X86_64.NodeEntryServing.Invoke

namespace Lantern.Proofs.X86_64.NodeEntryServing

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.NodeEntryServing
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

structure Slots (e : Contract.Env) (a : Args) (s : Cpu) : Prop where
  table : s.mem.readSize .q (rsp e - addr 40) = addr a.table
  layout : s.mem.readSize .q (rsp e - addr 32) = addr a.layout
  entry : s.mem.readSize .q (rsp e - addr 24) = addr a.block
  out : s.mem.readSize .q (rsp e - addr 16) = addr a.out
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)

structure Cursor (e : Contract.Env) (a : Args) (s : Cpu) (pc : Nat) : Prop where
  live : s.ms = none
  ip : s.rip = e.base + addr pc
  sp : s.regs.get .rsp = frame e
  df : s.flags.df = false
  saved : Saved e s
  slots : Slots e a s
  outside : ∀ q, ¬stack e q → ¬Within a.out 8 q → s.mem.read q = e.cpu.mem.read q

theorem Cursor.clean {i : Nat} (c : Cursor e a s i) (v : Valid e m a) : Clean e s.mem :=
  fun q im => c.outside q (fun st => (v.stackApart q st).1 im) (fun wr => v.dataApart q wr im)

theorem fsub (e : Contract.Env) : frame e - 8#64 = callAddr e := by
  unfold frame callAddr addr; bv_omega

theorem resume (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {off back : Nat} (key : off = 72 ∨ off = 216) (retAddr : back = 32 ∨ back = 71)
    (p : Ready e a l off back s) (slots : Slots e a s) (saved : Saved e s) :
    ∃ t, Cursor e a t back ∧ t.mem.readSize .q (addr a.out) = addr (NodeServing.ref m (query a off)) ∧
      (t.regs.get .rax).toNat = Status.OK ∧ closes 0 (body e l m a off) = true ∧
      Chunk e e s t (body e l m a off) (shownBytes e false (data e l m a off))
        (shownBytes e true (data e l m a off)) [] := by
  obtain ⟨t,r,cl,status,live,ret,mem,acc,calls,sp⟩ := invoke h v ent key retAddr p
  have keepM (q) (nw : ¬Within a.out 8 q) : t.mem.read q = s.mem.read q := by
    rw [mem];exact writeSize_q_unchanged _ _ _ ent.outFits q nw
  have same (j : Nat) (hj : j ≤ 48) :
      t.mem.readSize .q (rsp e - addr j) = s.mem.readSize .q (rsp e - addr j) := by
    apply readSize_eq_of_agree
    intro i hi
    exact keepM _ (v.stackApart _ (slotIn h v j hj _ (slotByte h v j hj i hi))).2.2
  refine ⟨t,⟨live,?_,?_,ret.1.2.2.2,fun g hg => (ret.1.2.2.1 g hg).trans (saved g hg),
    ⟨(same 40 (by decide)).trans slots.table,(same 32 (by decide)).trans slots.layout,
     (same 24 (by decide)).trans slots.entry,(same 16 (by decide)).trans slots.out,?_⟩,
     fun q ns nw => (keepM q nw).trans (p.outside q ns nw)⟩,
    ?_,status,cl,run_mono (liftFetch h) r,?_,?_,calls,?_⟩
  · exact ret.1.1.trans (by change s.mem.readSize .q (s.regs.get .rsp) = _;rw [p.sp,p.ret])
  · refine ret.1.2.1.trans ?_
    change s.regs.get .rsp + 8 = frame e
    rw [p.sp,← fsub];bv_omega
  · have eq := same 0 (by decide)
    simp [addr] at eq
    exact eq.trans slots.caller
  · rw [mem]
    refine readSize_q_writeN_self s.mem (addr a.out) (addr (NodeServing.ref m (query a off))) ?_
    have fit := ent.outFits
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]
    exact fit
  · unfold dataBytes obs;rw [acc];rfl
  · unfold dataBytes obs;rw [acc];rfl
  · intro x hx
    have eq : x.1.regs.get .rsp = s.regs.get .rsp := sp x hx
    rw [eq,p.sp,callAddr,h.bound]
    have eq : rsp e + 8 - (rsp e - addr 48) = 56#64 := by unfold addr;bv_omega
    rw [eq];decide

end Lantern.Proofs.X86_64.NodeEntryServing
