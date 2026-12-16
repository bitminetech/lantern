import LanternProofs.X86_64.SeenAddBlock.Limit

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


variable {p val : Nat}

theorem stored (mem : Mem) (out : OutputWord m a p) (lt : val < 2^64) :
    SetWord mem.read p val (mem.writeSize .q (addr p) (addr val)).read := by
  exact ⟨⟨lt,(readLE_write8 _ _ _ out.fit).trans (Nat.mod_eq_of_lt lt)⟩,
    fun q no => writeSize_q_unchanged _ _ _ out.fit q no⟩

theorem writeStep {off : Nat} {i : Instr} (h : Layout e a l) (v : Valid e m a)
    (c : Cursor e l s off) (atPc : instrAt (disp e l) off = some i) (fit : off+i.len ≤ 245)
    (dst : OutputWord m a p) (lt : val < 2^64)
    (step : X86.step i s = (s.writeMem .q (addr p) (addr val)).setRip (s.rip+addr i.len))
    (ac : opAccess i s = [⟨true,addr p,8⟩]) (nc : calls e [(s,i)] = []) :
    ∃ t, Cursor e l t (off+i.len) ∧ Chunk e viewer s t [word e off i] [] (visible viewer (addr p)) [] ∧
      SetWord s.mem.read p val t.mem.read ∧ t.regs = s.regs ∧
      ∀ j, j ≤ 112 → t.mem.readSize .q (rsp e - addr j) = s.mem.readSize .q (rsp e - addr j) := by
  let t := (s.writeMem .q (addr p) (addr val)).setRip (s.rip+addr i.len)
  have eq : SetWord s.mem.read p val t.mem.read := stored _ dst lt
  refine ⟨t,⟨c.live,?_,c.sp,c.df,fun g hg => c.saved g hg,?_⟩,
    single (i:=i) h v c.clean c.ip atPc fit c.live step.symm (depthLocal h c.sp) _ _ _ ?_
      (visibleQ ac) nc,eq,rfl,?_⟩
  · change s.rip + addr i.len = _
    rw [c.ip,BitVec.add_assoc,BitVec.ofNat_add]
  · exact fun q cp => (eq.frame _ (fun hw => v.dataApart q (dst.wr q hw) cp)).trans (c.clean q cp)
  · simp [bytesOf,ac]
  intro j hj
  apply readSize_eq_of_agree
  intro k hk
  exact eq.frame _ (fun hw => (v.stackApart _ (slotIn h v j hj _ (slotByte h v j hj k hk))).2.2 (dst.wr _ hw))

end Lantern.Proofs.X86_64.SeenAddBlock
