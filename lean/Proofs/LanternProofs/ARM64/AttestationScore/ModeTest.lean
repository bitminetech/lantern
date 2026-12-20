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

theorem blockModeTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).modeTest i n w j s →
    ∃ t, (if selector m a = 3 then (backend e m a).fullTest i n w j t else (backend e m a).parentTest i n w j t) ∧ (backend e m a).segment s t (ticksModeTest a .arm64) := by
  intro s i n w j hi hj hs
  let s84 := s
  obtain ⟨h84,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  obtain ⟨s88,h88,p84,v84,k84,m84⟩ := register ha h84 (by decide) (show (ops e a)[21]! = .dataProc3 .W64 .MADD (r 4) (r 4) (r 12) .xzr from rfl) rfl rfl
    4 (by decide) (addr (offset a j)) (by rw [product,arg9,arg7,← BitVec.ofNat_mul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h84.pc,h84.sp,rfl,rfl⟩)
  obtain ⟨s92,h92,p88,v88,k88,m88⟩ := register ha h88 (by decide) (show (ops e a)[22]! = regOp .ADD (r 4) (r 4) (r 8) from rfl) rfl rfl
    4 (by decide) (addr (node a j)) (by rw [addRegStep,v84,((k84 8 (by decide) (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨s96,h96,p92,v92,k92,m92⟩ := readAt ha he h92 (by decide) 5 1 8 (by decide) rfl
    (he.queryWord (i:=8) (by simp)) (by rw [((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans arg0))];exact addrPlus _ 8) (selector m a) (rfl)
  let s100 := flags s96 (addr (selector m a)) (addr (3))
  have h100 : Ready e m a 25 s100 := h96.flags _ _
  have p96 := one (t:=s100) ha h96 (by decide) (show (ops e a)[24]! = .addSubImm .W64 .SUBS .xzr (r 5) 0x3 false from rfl) rfl rfl
    (by rw [cmpCount5,v92] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : 3 < cap := by decide
  have hh : addr (selector m a) = addr (3) ↔ selector m a = 3 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : selector m a = 3
  · simp only [ite_eq_left ok]
    have same : addr (selector m a) = addr (3) := hh.mpr ok
    let s164 := s100.setPC (s100.pc+(64))
    have h164 : Ready e m a 41 s164 := h100.hop (64) (j:=41) rfl
    have p100 := one (t:=s164) ha h100 (by decide) (show (ops e a)[25]! = .bCond .EQ (64) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s100.pstate = true by change ((AddWithCarry64 (addr (selector m a)) (~~~addr (3)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
    have k100 : ∀ d, get s164 d = get s100 d := fun d => getPc s100 d _
    have m100 : s164.mem = s100.mem := memPC s100 _
    exact ⟨s164,⟨h164,
        ((k100 1).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans arg0)))),
        ((k100 2).trans ((k92 2 (by decide) (by decide)).trans ((k88 2 (by decide) (by decide)).trans ((k84 2 (by decide) (by decide)).trans arg1)))),
        ((k100 3).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans arg2)))),
        ((k100 8).trans ((k92 8 (by decide) (by decide)).trans ((k88 8 (by decide) (by decide)).trans ((k84 8 (by decide) (by decide)).trans arg3)))),
        ((k100 9).trans ((k92 9 (by decide) (by decide)).trans ((k88 9 (by decide) (by decide)).trans ((k84 9 (by decide) (by decide)).trans arg4)))),
        ((k100 10).trans ((k92 10 (by decide) (by decide)).trans ((k88 10 (by decide) (by decide)).trans ((k84 10 (by decide) (by decide)).trans arg5)))),
        ((k100 11).trans ((k92 11 (by decide) (by decide)).trans ((k88 11 (by decide) (by decide)).trans ((k84 11 (by decide) (by decide)).trans arg6)))),
        ((k100 12).trans ((k92 12 (by decide) (by decide)).trans ((k88 12 (by decide) (by decide)).trans ((k84 12 (by decide) (by decide)).trans arg7)))),
        ((k100 13).trans ((k92 13 (by decide) (by decide)).trans ((k88 13 (by decide) (by decide)).trans ((k84 13 (by decide) (by decide)).trans arg8)))),
        ((k100 4).trans ((k92 4 (by decide) (by decide)).trans v88)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m100.trans (m92.trans (m88.trans m84)))).trans mem⟩,
      (p84.join (p88.join (p92.join (p96.join p100))))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (selector m a) = addr (3) := fun eq => ok (hh.mp eq)
    let s104 := s100.advancePC
    have h104 : Ready e m a 26 s104 := h100.inc
    have p100 := one (t:=s104) ha h100 (by decide) (show (ops e a)[25]! = .bCond .EQ (64) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s100.pstate = false by change ((AddWithCarry64 (addr (selector m a)) (~~~addr (3)) true).2.z) = _;rw [subZ];simp [show ∀ a b : BitVec 64, a - b = 0#64 ↔ a = b from by intros; bv_omega,same])] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
    have k100 : ∀ d, get s104 d = get s100 d := fun d => getPc s100 d _
    have m100 : s104.mem = s100.mem := memPC s100 _
    exact ⟨s104,⟨h104,
        ((k100 1).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans arg0)))),
        ((k100 2).trans ((k92 2 (by decide) (by decide)).trans ((k88 2 (by decide) (by decide)).trans ((k84 2 (by decide) (by decide)).trans arg1)))),
        ((k100 3).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans arg2)))),
        ((k100 8).trans ((k92 8 (by decide) (by decide)).trans ((k88 8 (by decide) (by decide)).trans ((k84 8 (by decide) (by decide)).trans arg3)))),
        ((k100 9).trans ((k92 9 (by decide) (by decide)).trans ((k88 9 (by decide) (by decide)).trans ((k84 9 (by decide) (by decide)).trans arg4)))),
        ((k100 10).trans ((k92 10 (by decide) (by decide)).trans ((k88 10 (by decide) (by decide)).trans ((k84 10 (by decide) (by decide)).trans arg5)))),
        ((k100 11).trans ((k92 11 (by decide) (by decide)).trans ((k88 11 (by decide) (by decide)).trans ((k84 11 (by decide) (by decide)).trans arg6)))),
        ((k100 12).trans ((k92 12 (by decide) (by decide)).trans ((k88 12 (by decide) (by decide)).trans ((k84 12 (by decide) (by decide)).trans arg7)))),
        ((k100 13).trans ((k92 13 (by decide) (by decide)).trans ((k88 13 (by decide) (by decide)).trans ((k84 13 (by decide) (by decide)).trans arg8)))),
        ((k100 4).trans ((k92 4 (by decide) (by decide)).trans v88)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m100.trans (m92.trans (m88.trans m84)))).trans mem⟩,
      (p84.join (p88.join (p92.join (p96.join p100))))⟩

end Lantern.ARM64.AttestationScore
