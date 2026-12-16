import LanternProofs.ARM64.AppendPendingDeposit.Steps

namespace Lantern.ARM64.AppendPendingDeposit

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000




open Lantern.Proofs.ARM64.lantern_app_store_slot (conditionNe conditionLo)

structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {i j : Nat}

theorem Ready.emit (h : Ready e a i s) (ha : admitted e m a)
    (ins : Instr) (bound : i < cut (shape a)+16) (fetchOp : (instrs (shape a))[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (step : e.prog.evalInst ins s = t) {ev : Event} (obs : event ins s = ev)
    {es : List Event} (tail : Runs e m a t es) :
    Runs e m a s (ev::es) := by
  obtain ⟨f,wk,post⟩ := tail
  have frag : Fragment e s t ev := by
    apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [fetchOp];assumption
  exact ⟨f,frag _ _ wk,post⟩

theorem Ready.put (h : Ready e a i s) (j : Nat) (small : j < 18) (v : BitVec 64) :
    Ready e a i (Lantern.Proofs.ARM64.lantern_app_store_slot.put s j v) := by
  refine ⟨h.pc,h.running,h.sp,h.fp,?_,h.loaded,h.read,h.write⟩
  intro r lo hi
  rw [getPutOther _ _ _ _ (apartReg lo hi small),h.saved r lo hi]

theorem Ready.flags (h : Ready e a i s) (p : PState) : Ready e a i (s.setPState p) :=
  ⟨h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write⟩

theorem Ready.next (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write⟩

theorem Ready.jump (h : Ready e a i s) (j : Nat) : Ready e a j (s.setPC (pcAt e j)) :=
  ⟨rfl,h.running,h.sp,h.fp,h.saved,h.loaded,h.read,h.write⟩

theorem Ready.store (h : Ready e a i s) (ha : admitted e m a) {b : Nat}
    (hf : Fits b 8) (inside : ∀ p, Within b 8 p → Writable a p) (v : BitVec 64) :
    Ready e a i (s.setMem (s.mem.write64 (addr b) v)) := by
  let post := s.mem.write64 (addr b) v
  refine ⟨h.pc,h.running,h.sp,h.fp,h.saved,?_,?_,?_⟩
  · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (inside q hq)) h.loaded
  · intro p hp
    have hr := h.read p hp
    change post.canRead p 1 = true
    simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
    refine ⟨hr.1,?_⟩
    have hl : s.mem.isLazyFree p = false := by simpa using hr.2
    simp [isLazyFree_write64_false s.mem (addr b) p v hl]
  · intro p hp
    change post.canWrite p 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp

theorem Ready.endStatus (h : Ready e a i s) (ha : admitted e m a) (v : BitVec 16)
    (hi : i+1 < cut (shape a)+16)
    (hz : (instrs (shape a))[i]! = movZ 0 v) (hr : (instrs (shape a))[i+1]! = retInst)
    (post : result m a (v.zeroExtend 64).toNat s.mem.read8 ∧
      (∀ p, ¬Writable a p → s.mem.read8 p = m p)) :
    Runs e m a s [quiet e i,quiet e (i+1)] :=
  done ha _ v hi hz hr s h.pc h.running h.sp h.fp h.saved h.loaded post

theorem decr (p : Program) (s : State) :
    p.evalInst (immOp .SUBS 14 14 8) s =
      ((put s 14 (get s 14 - 8)).setPState (AddWithCarry64 (get s 14) (~~~8) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg]
  have h := subResult (get s 14) (8 : BitVec 64)
  change (AddWithCarry64 (get s 14) 18446744073709551607#64 true).1 = _ at h
  rw [h]
  rfl

end Lantern.ARM64.AppendPendingDeposit
