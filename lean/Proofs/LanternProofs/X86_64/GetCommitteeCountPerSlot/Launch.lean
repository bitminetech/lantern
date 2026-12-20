import LanternProofs.X86_64.BalanceChurn.Program
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Invoke

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


abbrev relCall (d : Val) : Instr := ⟨.call (.rel d),5⟩

theorem launch (ha : Admitted e m a) (h : Ready e i s) (hi : i+5 < length e.pr)
    (before : Before (stack e.env) m s.mem.read) (sp : s.regs.get .rsp = addr (frame e))
    (d dest : Val) (op : instrAt e.pr (deltas e.layout e.pr) i = some (relCall d))
    (go : origin e + addr i + 5 + d = dest) (can : canonical dest = true) :
    ∃ t, Calling e t ∧ t.rip = dest ∧
      t.mem.readSize .q (t.regs.get .rsp) = origin e + addr (i+5) ∧
      Before (stack e.env) m t.mem.read ∧
      (∀ p, frame e ≤ p.toNat → t.mem.read p = s.mem.read p) ∧
      (∀ k, k ≠ .rsp → t.regs.get k = s.regs.get k) ∧
      Run (fetch e) s [entry e i (relCall d)] t := by
  have link : s.rip+5 = origin e + addr (i+5) := by
    rw [h.pc,BitVec.add_assoc,addr,addr,BitVec.ofNat_add];rfl
  have target : s.rip+5+d = dest := by rw [h.pc,go]
  have canonicalTarget : canonical (s.rip+5+d) = true := target.symm ▸ can
  let t := step (relCall d) s
  obtain ⟨live,mem,pc,df,sp',regs⟩ := BalanceChurn.step_call_rel s d h.live canonicalTarget
  have lim := limits ha
  have fit : Fits (frame e-8) 8 := by unfold Fits frame;omega
  have slot : s.regs.get .rsp - 8#64 = addr (frame e-8) := by
    rw [sp]
    have back : addr (frame e-8) + 8#64 = addr (frame e) :=
      (BitVec.ofNat_add ..).symm.trans (congrArg addr (Nat.sub_add_cancel (by unfold frame;omega)))
    rw [← back,BitVec.add_sub_cancel]
  rw [slot] at sp' mem
  have outside (p : Val) (np : ¬Within (frame e-8) 8 p) : t.mem.read p = s.mem.read p := by
    change t.mem = _ at mem
    rw [mem]
    exact writeN_read_outside_within _ _ _ _ fit _ np
  have unchanged : Before (stack e.env) m t.mem.read := by
    intro p hp
    apply Eq.trans _ (before p hp)
    apply outside
    intro hit
    apply hp
    apply (stackRange ha).2
    unfold Within frame at hit
    omega
  have ret : t.mem.readSize .q (t.regs.get .rsp) = origin e + addr (i+5) := by
    change t.mem = _ at mem
    change t.regs.get .rsp = _ at sp'
    rw [sp',mem,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,u64At,
      readLE_writeN _ _ _ _ fit (by decide),Nat.mod_eq_of_lt (show (s.rip+5#64).toNat < 256^8 from
        (s.rip+5#64).isLt)]
    rw [BitVec.ofNat_toNat];exact link
  have canon : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true := by
    rw [ret]
    exact bytesLoaded_canonical_at (h.loaded ha) _ (by rw [bodySize];exact hi)
  refine ⟨t,⟨live,df.trans h.df,sp',canon,restoreLoaded ha unchanged⟩,pc.trans target,ret,
    unchanged,fun p hp => outside _ (by unfold Within frame at *;omega),regs,?_⟩
  unfold entry
  rw [← h.pc]
  exact .step h.live (getOp ha h op (by change i < _ ∧ i+5 ≤ _;omega)) (.nil _)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
