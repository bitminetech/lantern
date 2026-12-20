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

theorem blockTimeTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).timeTest i n s →
    ∃ t, (if timely m (node a i) = 0 then (backend e m a).nextB i n t else (backend e m a).authorTest i n t) ∧ (backend e m a).segment s t (ticksTimeTest a i .arm64) := by
  intro s i n hi hs
  let s116 := s
  obtain ⟨h116,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  have bits : addr (u64At m (node a i+168)) &&& addr 2 = addr (timely m (node a i)) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨s120,h120,p116,v116,k116,m116⟩ := readAt ha he h116 (by decide) 11 9 168 (by decide) rfl
    (he.nodeWord (by omega) (Or.inr (Or.inr rfl))) (by rw [arg4];exact addrPlus _ 168) (u64At m (node a i+168)) (rfl)
  obtain ⟨s124,h124,p120,v120,k120,m120⟩ := register ha h120 (by decide) (show (ops e a)[30]! = .logicalImm .W64 .AND (r 11) (r 11) 2 from rfl) rfl rfl
    11 (by decide) (addr (timely m (node a i))) (by rw [← bits,← v116];simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalLogical,shiftVal,shift64] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have lt : timely m (node a i) < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  by_cases ok : timely m (node a i) = 0
  · simp only [ite_eq_left ok]
    let s152 := s124.setPC (s124.pc+(28))
    have h152 : Ready e m a 38 s152 := h124.hop (28) (j:=38) rfl
    have p124 := one (t:=s152) ha h124 (by decide) (show (ops e a)[31]! = .cbz .W64 false (r 11) (28) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v120,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
    have k124 : ∀ d, get s152 d = get s124 d := fun d => getPc s124 d _
    have m124 : s152.mem = s124.mem := memPC s124 _
    exact ⟨s152,⟨h152,
        ((k124 1).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans arg0))),
        ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans arg1))),
        ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans arg2))),
        ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans arg3))),
        ((k124 9).trans ((k120 9 (by decide) (by decide)).trans ((k116 9 (by decide) (by decide)).trans arg4))),
        ((k124 10).trans ((k120 10 (by decide) (by decide)).trans ((k116 10 (by decide) (by decide)).trans arg5))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m124.trans (m120.trans m116))).trans mem⟩,
      (p116.join (p120.join p124))⟩
  · simp only [ite_eq_right ok]
    let s128 := s124.advancePC
    have h128 : Ready e m a 32 s128 := h124.inc
    have p124 := one (t:=s128) ha h124 (by decide) (show (ops e a)[31]! = .cbz .W64 false (r 11) (28) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v120];exact notZero (Nat.pos_of_ne_zero ok) lt)]) .none (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
    have k124 : ∀ d, get s128 d = get s124 d := fun d => getPc s124 d _
    have m124 : s128.mem = s124.mem := memPC s124 _
    exact ⟨s128,⟨h128,
        ((k124 1).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans arg0))),
        ((k124 2).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans arg1))),
        ((k124 3).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans arg2))),
        ((k124 8).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans arg3))),
        ((k124 9).trans ((k120 9 (by decide) (by decide)).trans ((k116 9 (by decide) (by decide)).trans arg4))),
        ((k124 10).trans ((k120 10 (by decide) (by decide)).trans ((k116 10 (by decide) (by decide)).trans arg5))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m124.trans (m120.trans m116))).trans mem⟩,
      (p116.join (p120.join p124))⟩

end Lantern.ARM64.BoostApplies
