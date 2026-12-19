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

theorem blockTurn (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h}, (backend e m a).onward h s →
    ∃ t, (backend e m a).row (h+40) a.epochs t ∧ (backend e m a).segment s t (Lantern.Reference.SlotsRoom.turn .arm64) := by
  intro s h hs
  let s152 := s
  obtain ⟨h152,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s156,h156,p152,v152,k152,m152⟩ := register ha h152 (by decide) (show (ops e a)[38]! = .logicalShift .W64 .ORR (r 1) .xzr (r 6) .LSL 0 from rfl) rfl rfl
    1 (by decide) (addr (a.epochs)) (by rw [← arg4];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64,show ∀ u : State, u.readReg64 .xzr = 0#64 from fun _ => rfl] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  obtain ⟨s160,h160,p156,v156,k156,m156⟩ := register ha h156 (by decide) (show (ops e a)[39]! = immOp .ADD 5 5 0x28 from rfl) rfl rfl
    5 (by decide) (addr (a.table+(h+40))) (by rw [addImm,((k152 5 (by decide) (by decide)).trans arg2)];exact congrArg (fun x => (put s156 5 x).advancePC) (by change addr (a.table+h)+addr 40 = _;rw [addrPlus,Nat.add_assoc])) .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  let s76 := s160.setPC (s160.pc+(-84))
  have h76 : Ready e m a 19 s76 := h160.hop (-84) (j:=19) rfl
  have p160 := one (t:=s76) ha h160 (by decide) (show (ops e a)[40]! = .b (-84) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have k160 : ∀ d, get s76 d = get s160 d := fun d => getPc s160 d _
  have m160 : s76.mem = s160.mem := memPC s160 _
  exact ⟨s76,⟨h76,
      ((k160 0).trans ((k156 0 (by decide) (by decide)).trans ((k152 0 (by decide) (by decide)).trans arg0))),
      ((k160 4).trans ((k156 4 (by decide) (by decide)).trans ((k152 4 (by decide) (by decide)).trans arg1))),
      ((k160 5).trans v156),
      ((k160 9).trans ((k156 9 (by decide) (by decide)).trans ((k152 9 (by decide) (by decide)).trans arg3))),
      ((k160 6).trans ((k156 6 (by decide) (by decide)).trans ((k152 6 (by decide) (by decide)).trans arg4))),
      ((k160 1).trans ((k156 1 (by decide) (by decide)).trans v152)),
      (congrArg (fun b : Arm64.Memory => b.read8) (m160.trans (m156.trans m152))).trans mem⟩,
    (p152.join (p156.join p160))⟩

end Lantern.ARM64.SlotsRoom
