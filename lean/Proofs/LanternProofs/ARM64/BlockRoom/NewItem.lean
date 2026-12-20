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

theorem blockNewItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → (backend e m a).newItem p ns.length left s →
    ∃ t, (backend e m a).newTest (p+n) ns.length (left-n) t ∧ (backend e m a).segment s t (ticksNewItem p .arm64) := by
  intro s p n ns left w hl hs
  let s888 := s
  obtain ⟨h888,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s892,h892,p888,v888,k888,m888⟩ := readAt ha he h888 (by decide) 4 7 0 (by decide) rfl
    (w.word he) (by rw [arg1];exact BitVec.add_zero _) (n) (w.read)
  obtain ⟨s896,h896,p892,v892,k892,m892⟩ := register ha h892 (by decide) (show (ops e a)[223]! = regOp .SUB (r 6) (r 6) (r 4) from rfl) rfl rfl
    6 (by decide) (addr (left-n)) (by rw [subRegStep,((k888 6 (by decide) (by decide)).trans arg3),v888,addrMinus hl] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h892.pc,h892.sp,rfl,rfl⟩)
  obtain ⟨s900,h900,p896,v896,k896,m896⟩ := register ha h896 (by decide) (show (ops e a)[224]! = regOp .ADD (r 7) (r 7) (r 4) from rfl) rfl rfl
    7 (by decide) (addr (p+n)) (by rw [addRegStep,((k892 7 (by decide) (by decide)).trans ((k888 7 (by decide) (by decide)).trans arg1)),((k892 4 (by decide) (by decide)).trans v888),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h896.pc,h896.sp,rfl,rfl⟩)
  have dec : addr (ns.length+1) - addr 1 = addr ns.length := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨s904,h904,p900,v900,k900,m900⟩ := register ha h900 (by decide) (show (ops e a)[225]! = immOp .SUB 8 8 0x1 from rfl) rfl rfl
    8 (by decide) (addr ns.length) (by rw [subImm,((k896 8 (by decide) (by decide)).trans ((k892 8 (by decide) (by decide)).trans ((k888 8 (by decide) (by decide)).trans arg2)))];exact congrArg (fun x => (put s900 8 x).advancePC) (dec)) .none (Event.mk.injEq .. |>.mpr ⟨h900.pc,h900.sp,rfl,rfl⟩)
  let s884 := s904.setPC (s904.pc+(-20))
  have h884 : Ready e m a 221 s884 := h904.hop (-20) (j:=221) rfl
  have p904 := one (t:=s884) ha h904 (by decide) (show (ops e a)[226]! = .b (-20) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h904.pc,h904.sp,rfl,rfl⟩)
  have k904 : ∀ d, get s884 d = get s904 d := fun d => getPc s904 d _
  have m904 : s884.mem = s904.mem := memPC s904 _
  exact ⟨s884,⟨h884,
      ((k904 3).trans ((k900 3 (by decide) (by decide)).trans ((k896 3 (by decide) (by decide)).trans ((k892 3 (by decide) (by decide)).trans ((k888 3 (by decide) (by decide)).trans arg0))))),
      ((k904 7).trans ((k900 7 (by decide) (by decide)).trans v896)),
      ((k904 8).trans v900),
      ((k904 6).trans ((k900 6 (by decide) (by decide)).trans ((k896 6 (by decide) (by decide)).trans v892))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m904.trans (m900.trans (m896.trans (m892.trans m888))))).trans mem⟩,
    (p888.join (p892.join (p896.join (p900.join p904))))⟩

end Lantern.ARM64.BlockRoom
