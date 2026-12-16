import LanternProofs.ARM64.AppendPendingDeposit.Copy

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




theorem highStep (p : Program) (s : State) (k : Shape)
    (low : get s 9 = (BitVec.ofNat 16 k.offset).zeroExtend 64) :
    p.evalInst (hi k) s = (put s 9 (addr k.offset)).advancePC := by
  have eq : p.evalInst (hi k) s =
      (put s 9 ((get s 9 &&& ~~~(0xffff#64 <<< 16)) |||
        ((BitVec.ofNat 16 (k.offset / 65536)).zeroExtend 64 <<< 16))).advancePC := by
    simp only [hi,Program.evalInst,execInstWithSvc,execMoveWide,State.writeReg,State.readReg]
  rw [eq,low]
  cases k <;> rfl

theorem limitStep (p : Program) (s : State) :
    p.evalInst limitValue s = (put s 13 134217728).advancePC := rfl

theorem scaleStep (p : Program) (s : State) :
    p.evalInst scale s = (put s 10 (get s 10 + get s 11 * get s 14)).advancePC := rfl

theorem roomStep (p : Program) (s : State) :
    p.evalInst checkRoom s =
      (s.setPState (AddWithCarry64 (get s 12) (~~~192) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,checkRoom,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

theorem conditionHs (p : Program) (s : State) (offset : BitVec 64) :
    p.evalInst (.bCond .CS offset) s =
      if s.pstate.c = true then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds]
  split <;> simp_all

theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl

theorem Ready.load {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    {i : Nat} (h : Ready e a i s) (ha : admitted e m a) (he : Entry m a)
    (reg n v : Nat) (lim : n+8 ≤ 24) (ptr : get s 9 = addr (header a)) (mem : s.mem = e.state.mem)
    (val : u64At m (header a+n) = v) :
    e.prog.evalInst (readField reg (addr n)) s = (Lantern.Proofs.ARM64.lantern_app_store_slot.put s reg (addr v)).advancePC ∧
    event (readField reg (addr n)) s = rd e i (header a+n) 8 := by
  have loc : get s 9 + addr n = addr (header a+n) := by rw [ptr,← BitVec.ofNat_add]
  have read : s.mem.canRead (get s 9 + addr n) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (he.readHeader lim
      (addr_within_sub (he.headerFit lim) (by decide : 0+8 ≤ 8) hj)))
  constructor
  · rw [loadField _ _ _ _ read,loc,mem,uintRead e ha,val]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

end Lantern.ARM64.AppendPendingDeposit
