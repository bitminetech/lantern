import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockStart (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).vote t ∧ (backend e m a).segment s t (ticksStart .arm64) := by
  intro s  hs
  let s0 := s
  obtain ⟨h0,arg0,arg1,mem⟩ := hs
  obtain ⟨s4,h4,p0,v0,k0,m0⟩ := register ha h0 (by decide) (show (ops e a)[0]! = .adr true (r 5) (((delta e a).signExtend 64) <<< 12) from rfl) rfl rfl
    5 (by decide) (page s0.pc + ((delta e a).signExtend 64 <<< 12)) (by rfl)
    .none (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  obtain ⟨s8,h8,p4,v4,k4,m4⟩ := register ha h4 (by decide) (show (ops e a)[1]! = .addSubImm .W64 .ADD (r 5) (r 5) (offset a) false from rfl) rfl rfl
    5 (by decide) (addr a.table) (by
      rw [show e.prog.evalInst (.addSubImm .W64 .ADD (r 5) (r 5) (offset a) false) s4 =
          (put s4 5 (get s4 5 + (offset a).zeroExtend 64)).advancePC from addImm _ _ _ _ _, v0]
      apply congrArg (fun x => (put s4 5 x).advancePC)
      rw [show s0.pc = e.base from h0.pc.trans (BitVec.add_zero _)]
      rw [ha.1.reach,BitVec.add_comm (page e.base),BitVec.sub_add_cancel]
      unfold page offset
      generalize addr a.table = q
      rw [BitVec.add_eq_or_of_and_eq_zero]
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        by_cases h : i < 12
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
            revert hi h;revert i;decide]
          rfl
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = true by
            revert hi h;revert i;decide]
      · apply BitVec.eq_of_getElem_eq
        intro i hi
        by_cases h : i < 12
        · simp [BitVec.getElem_setWidth,h,show (0xfffffffffffff000#64)[i] = false by
            revert hi h;revert i;decide]
        · simp [BitVec.getElem_setWidth,h])
    .none (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)

  exact ⟨s8,⟨h8,
      ((k4 0 (by decide) (by decide)).trans ((k0 0 (by decide) (by decide)).trans arg0)),
      ((k4 1 (by decide) (by decide)).trans ((k0 1 (by decide) (by decide)).trans arg1)),
      v4,
      (congrArg (fun b : Arm64.Memory => b.read8) (m4.trans m0)).trans mem⟩,
    (p0.join p4)⟩

end Lantern.ARM64.BlockRoom
