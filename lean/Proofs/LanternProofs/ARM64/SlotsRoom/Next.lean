import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockNext (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s p remaining left n}, n ≤ left → (backend e m a).advance p remaining left n s →
    ∃ t, (backend e m a).scanning (p+n) remaining (left-n) t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.next .arm64) := by
  intro s p remaining left n ok hs
  let s264 := s
  obtain ⟨h264,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s268,h268,p264,v264,k264,m264⟩ := register ha h264 (by decide) (show (ops e a)[66]! = regOp .SUB (r 9) (r 9) (r 7) from rfl) rfl rfl
    9 (by decide) (addr (left-n)) (by rw [subRegStep,arg4,arg5,addrMinus ok] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  obtain ⟨s272,h272,p268,v268,k268,m268⟩ := register ha h268 (by decide) (show (ops e a)[67]! = regOp .ADD (r 1) (r 1) (r 7) from rfl) rfl rfl
    1 (by decide) (addr (p+n)) (by rw [addRegStep,((k264 1 (by decide) (by decide)).trans arg2),((k264 7 (by decide) (by decide)).trans arg5),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  have dec : addr (remaining+1) - addr 1 = addr remaining := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨s276,h276,p272,v272,k272,m272⟩ := register ha h272 (by decide) (show (ops e a)[68]! = immOp .SUB 2 2 0x1 from rfl) rfl rfl
    2 (by decide) (addr remaining) (by rw [subImm,((k268 2 (by decide) (by decide)).trans ((k264 2 (by decide) (by decide)).trans arg3))];exact congrArg (fun x => (put s272 2 x).advancePC) (dec)) .none (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  let s248 := s276.setPC (s276.pc+(-28))
  have h248 : Ready e m a 62 s248 := h276.hop (-28) (j:=62) rfl
  have p276 := one (t:=s248) ha h276 (by decide) (show (ops e a)[69]! = .b (-28) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  have k276 : ∀ d, get s248 d = get s276 d := fun d => getPc s276 d _
  have m276 : s248.mem = s276.mem := memPC s276 _
  exact ⟨s248,⟨h248,
      ((k276 4).trans ((k272 4 (by decide) (by decide)).trans ((k268 4 (by decide) (by decide)).trans ((k264 4 (by decide) (by decide)).trans arg0)))),
      ((k276 6).trans ((k272 6 (by decide) (by decide)).trans ((k268 6 (by decide) (by decide)).trans ((k264 6 (by decide) (by decide)).trans arg1)))),
      ((k276 1).trans ((k272 1 (by decide) (by decide)).trans v268)),
      ((k276 2).trans v272),
      ((k276 9).trans ((k272 9 (by decide) (by decide)).trans ((k268 9 (by decide) (by decide)).trans v264))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m276.trans (m272.trans (m268.trans m264)))).trans mem⟩,
    (p264.join (p268.join (p272.join p276)))⟩

end Lantern.ARM64.SlotsRoom
