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

theorem blockOldItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → (backend e m a).oldItem p ns.length left s →
    ∃ t, (backend e m a).oldTest (p+n) ns.length (left-n) t ∧ (backend e m a).segment s t (ticksOldItem p .arm64) := by
  intro s p n ns left w hl hs
  let s828 := s
  obtain ⟨h828,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  obtain ⟨s832,h832,p828,v828,k828,m828⟩ := readAt ha he h828 (by decide) 4 7 0 (by decide) rfl
    (w.word he) (by rw [arg3];exact BitVec.add_zero _) (n) (w.read)
  obtain ⟨s836,h836,p832,v832,k832,m832⟩ := register ha h832 (by decide) (show (ops e a)[208]! = regOp .SUB (r 6) (r 6) (r 4) from rfl) rfl rfl
    6 (by decide) (addr (left-n)) (by rw [subRegStep,((k828 6 (by decide) (by decide)).trans arg5),v828,addrMinus hl] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h832.pc,h832.sp,rfl,rfl⟩)
  obtain ⟨s840,h840,p836,v836,k836,m836⟩ := register ha h836 (by decide) (show (ops e a)[209]! = regOp .ADD (r 7) (r 7) (r 4) from rfl) rfl rfl
    7 (by decide) (addr (p+n)) (by rw [addRegStep,((k832 7 (by decide) (by decide)).trans ((k828 7 (by decide) (by decide)).trans arg3)),((k832 4 (by decide) (by decide)).trans v828),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h836.pc,h836.sp,rfl,rfl⟩)
  have dec : addr (ns.length+1) - addr 1 = addr ns.length := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨s844,h844,p840,v840,k840,m840⟩ := register ha h840 (by decide) (show (ops e a)[210]! = immOp .SUB 8 8 0x1 from rfl) rfl rfl
    8 (by decide) (addr ns.length) (by rw [subImm,((k836 8 (by decide) (by decide)).trans ((k832 8 (by decide) (by decide)).trans ((k828 8 (by decide) (by decide)).trans arg4)))];exact congrArg (fun x => (put s840 8 x).advancePC) (dec)) .none (Event.mk.injEq .. |>.mpr ⟨h840.pc,h840.sp,rfl,rfl⟩)
  let s824 := s844.setPC (s844.pc+(-20))
  have h824 : Ready e m a 206 s824 := h844.hop (-20) (j:=206) rfl
  have p844 := one (t:=s824) ha h844 (by decide) (show (ops e a)[211]! = .b (-20) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h844.pc,h844.sp,rfl,rfl⟩)
  have k844 : ∀ d, get s824 d = get s844 d := fun d => getPc s844 d _
  have m844 : s824.mem = s844.mem := memPC s844 _
  exact ⟨s824,⟨h824,
      ((k844 0).trans ((k840 0 (by decide) (by decide)).trans ((k836 0 (by decide) (by decide)).trans ((k832 0 (by decide) (by decide)).trans ((k828 0 (by decide) (by decide)).trans arg0))))),
      ((k844 5).trans ((k840 5 (by decide) (by decide)).trans ((k836 5 (by decide) (by decide)).trans ((k832 5 (by decide) (by decide)).trans ((k828 5 (by decide) (by decide)).trans arg1))))),
      ((k844 3).trans ((k840 3 (by decide) (by decide)).trans ((k836 3 (by decide) (by decide)).trans ((k832 3 (by decide) (by decide)).trans ((k828 3 (by decide) (by decide)).trans arg2))))),
      ((k844 7).trans ((k840 7 (by decide) (by decide)).trans v836)),
      ((k844 8).trans v840),
      ((k844 6).trans ((k840 6 (by decide) (by decide)).trans ((k836 6 (by decide) (by decide)).trans v832))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m844.trans (m840.trans (m836.trans (m832.trans m828))))).trans mem⟩,
    (p828.join (p832.join (p836.join (p840.join p844))))⟩

end Lantern.ARM64.BlockRoom
