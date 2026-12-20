import LanternProofs.AttestationScore.Backend
import LanternProofs.ARM64.AttestationScore.Frame

namespace Lantern.ARM64.AttestationScore

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationScore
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

theorem blockParentStatus (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j y}, i+n+1 = a.validators → j < a.nodes → y < a.nodes → (backend e m a).parentStatus i n w j y s →
    ∃ t, (if invalid m a y = 1 then (backend e m a).nextV i n w t else (backend e m a).slotTest i n w j t) ∧ (backend e m a).segment s t (ticksParentStatus a y .arm64) := by
  intro s i n w j y hi hj hyLive hs
  let s116 := s
  obtain ⟨h116,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  obtain ⟨s120,h120,p116,v116,k116,m116⟩ := register ha h116 (by decide) (show (ops e a)[29]! = .dataProc3 .W64 .MADD (r 5) (r 5) (r 12) .xzr from rfl) rfl rfl
    5 (by decide) (addr (offset a y)) (by rw [product,arg10,arg7,← BitVec.ofNat_mul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  obtain ⟨s124,h124,p120,v120,k120,m120⟩ := register ha h120 (by decide) (show (ops e a)[30]! = regOp .ADD (r 5) (r 5) (r 8) from rfl) rfl rfl
    5 (by decide) (addr (node a y)) (by rw [addRegStep,v116,((k116 8 (by decide) (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  obtain ⟨s128,h128,p124,v124,k124,m124⟩ := readAt ha he h124 (by decide) 5 5 208 (by decide) rfl
    (he.nodeWord hyLive (by simp)) (by rw [v120];exact addrPlus _ 208) (invalid m a y) (rfl)
  let s132 := flags s128 (addr (invalid m a y)) (addr (1))
  have h132 : Ready e m a 33 s132 := h128.flags _ _
  have p128 := one (t:=s132) ha h128 (by decide) (show (ops e a)[32]! = .addSubImm .W64 .SUBS .xzr (r 5) 0x1 false from rfl) rfl rfl
    (by rw [cmpCount5,v124] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have hx : invalid m a y < cap := SeenSize.u64At_lt ..
  have hy : 1 < cap := by decide
  have hh : addr (invalid m a y) = addr (1) ↔ invalid m a y = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : invalid m a y = 1
  · simp only [ite_eq_left ok]
    have same : addr (invalid m a y) = addr (1) := hh.mpr ok
    let s288 := s132.setPC (s132.pc+(156))
    have h288 : Ready e m a 72 s288 := h132.hop (156) (j:=72) rfl
    have p132 := one (t:=s288) ha h132 (by decide) (show (ops e a)[33]! = .bCond .EQ (156) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s132.pstate = true by change ((AddWithCarry64 (addr (invalid m a y)) (~~~addr (1)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
    have k132 : ∀ d, get s288 d = get s132 d := fun d => getPc s132 d _
    have m132 : s288.mem = s132.mem := memPC s132 _
    exact ⟨s288,⟨h288,
        ((k132 1).trans ((k124 1 (by decide) (by decide)).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans arg0)))),
        ((k132 2).trans ((k124 2 (by decide) (by decide)).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans arg1)))),
        ((k132 3).trans ((k124 3 (by decide) (by decide)).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans arg2)))),
        ((k132 8).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans arg3)))),
        ((k132 9).trans ((k124 9 (by decide) (by decide)).trans ((k120 9 (by decide) (by decide)).trans ((k116 9 (by decide) (by decide)).trans arg4)))),
        ((k132 10).trans ((k124 10 (by decide) (by decide)).trans ((k120 10 (by decide) (by decide)).trans ((k116 10 (by decide) (by decide)).trans arg5)))),
        ((k132 11).trans ((k124 11 (by decide) (by decide)).trans ((k120 11 (by decide) (by decide)).trans ((k116 11 (by decide) (by decide)).trans arg6)))),
        ((k132 12).trans ((k124 12 (by decide) (by decide)).trans ((k120 12 (by decide) (by decide)).trans ((k116 12 (by decide) (by decide)).trans arg7)))),
        ((k132 13).trans ((k124 13 (by decide) (by decide)).trans ((k120 13 (by decide) (by decide)).trans ((k116 13 (by decide) (by decide)).trans arg8)))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m132.trans (m124.trans (m120.trans m116)))).trans mem⟩,
      (p116.join (p120.join (p124.join (p128.join p132))))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (invalid m a y) = addr (1) := fun eq => ok (hh.mp eq)
    let s136 := s132.advancePC
    have h136 : Ready e m a 34 s136 := h132.inc
    have p132 := one (t:=s136) ha h132 (by decide) (show (ops e a)[33]! = .bCond .EQ (156) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s132.pstate = false by change ((AddWithCarry64 (addr (invalid m a y)) (~~~addr (1)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
    have k132 : ∀ d, get s136 d = get s132 d := fun d => getPc s132 d _
    have m132 : s136.mem = s132.mem := memPC s132 _
    exact ⟨s136,⟨h136,
        ((k132 1).trans ((k124 1 (by decide) (by decide)).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans arg0)))),
        ((k132 2).trans ((k124 2 (by decide) (by decide)).trans ((k120 2 (by decide) (by decide)).trans ((k116 2 (by decide) (by decide)).trans arg1)))),
        ((k132 3).trans ((k124 3 (by decide) (by decide)).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans arg2)))),
        ((k132 8).trans ((k124 8 (by decide) (by decide)).trans ((k120 8 (by decide) (by decide)).trans ((k116 8 (by decide) (by decide)).trans arg3)))),
        ((k132 9).trans ((k124 9 (by decide) (by decide)).trans ((k120 9 (by decide) (by decide)).trans ((k116 9 (by decide) (by decide)).trans arg4)))),
        ((k132 10).trans ((k124 10 (by decide) (by decide)).trans ((k120 10 (by decide) (by decide)).trans ((k116 10 (by decide) (by decide)).trans arg5)))),
        ((k132 11).trans ((k124 11 (by decide) (by decide)).trans ((k120 11 (by decide) (by decide)).trans ((k116 11 (by decide) (by decide)).trans arg6)))),
        ((k132 12).trans ((k124 12 (by decide) (by decide)).trans ((k120 12 (by decide) (by decide)).trans ((k116 12 (by decide) (by decide)).trans arg7)))),
        ((k132 13).trans ((k124 13 (by decide) (by decide)).trans ((k120 13 (by decide) (by decide)).trans ((k116 13 (by decide) (by decide)).trans arg8)))),
        ((k132 4).trans ((k124 4 (by decide) (by decide)).trans ((k120 4 (by decide) (by decide)).trans ((k116 4 (by decide) (by decide)).trans arg9)))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m132.trans (m124.trans (m120.trans m116)))).trans mem⟩,
      (p116.join (p120.join (p124.join (p128.join p132))))⟩

end Lantern.ARM64.AttestationScore
