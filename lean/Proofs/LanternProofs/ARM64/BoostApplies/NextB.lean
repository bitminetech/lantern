import LanternProofs.BoostApplies.Backend
import LanternProofs.ARM64.BoostApplies.Frame

namespace Lantern.ARM64.BoostApplies

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BoostApplies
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

theorem blockNextB (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).nextB i n s →
    ∃ t, (backend e m a).btest (i+1) n t ∧ (backend e m a).segment s t (ticksNextB .arm64) := by
  intro s i n hi hs
  let s152 := s
  obtain ⟨h152,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  have pos : addr (node a i) + addr (stride a.preset) = addr (node a (i+1)) := by
    rw [addrPlus];simp [node,Nat.add_mul,Nat.add_assoc]
  obtain ⟨s156,h156,p152,v152,k152,m152⟩ := register ha h152 (by decide) (show (ops e a)[38]! = immOp .ADD 9 9 (if a.preset = .mainnet then 576 else 328) from rfl) rfl rfl
    9 (by decide) (addr (node a (i+1))) (by rw [addImm,arg4];apply congrArg (fun z => (put s152 9 z).advancePC);exact Eq.trans (by cases a.preset <;> rfl) pos) .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  obtain ⟨s160,h160,p156,v156,k156,m156⟩ := register ha h156 (by decide) (show (ops e a)[39]! = immOp .SUB 10 10 0x1 from rfl) rfl rfl
    10 (by decide) (addr n) (by rw [subImm,((k152 10 (by decide) (by decide)).trans arg5)];exact congrArg (fun x => (put s156 10 x).advancePC) ((addrMinus (by omega : 1 ≤ n+1)).trans (by simp))) .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  let s104 := s160.setPC (s160.pc+(-56))
  have h104 : Ready e m a 26 s104 := h160.hop (-56) (j:=26) rfl
  have p160 := one (t:=s104) ha h160 (by decide) (show (ops e a)[40]! = .b (-56) from rfl) rfl rfl
    (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  have k160 : ∀ d, get s104 d = get s160 d := fun d => getPc s160 d _
  have m160 : s104.mem = s160.mem := memPC s160 _
  exact ⟨s104,⟨h104,
      ((k160 1).trans ((k156 1 (by decide) (by decide)).trans ((k152 1 (by decide) (by decide)).trans arg0))),
      ((k160 2).trans ((k156 2 (by decide) (by decide)).trans ((k152 2 (by decide) (by decide)).trans arg1))),
      ((k160 3).trans ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans arg2))),
      ((k160 8).trans ((k156 8 (by decide) (by decide)).trans ((k152 8 (by decide) (by decide)).trans arg3))),
      ((k160 9).trans ((k156 9 (by decide) (by decide)).trans v152)),
      ((k160 10).trans v156),
      (congrArg (fun b : Arm64.Memory => b.read8) (m160.trans (m156.trans m152))).trans mem⟩,
    (p152.join (p156.join p160))⟩

end Lantern.ARM64.BoostApplies
