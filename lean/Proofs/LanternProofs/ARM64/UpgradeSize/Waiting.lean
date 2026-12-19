import LanternProofs.ARM64.UpgradeSize.Inspect

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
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

theorem inspectWaiting (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other ≠ 0) (ac : (a.record i).activation = 18446744073709551615)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .arm64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,ac]
  rw [ite_eq_right hz] at cur
  let s172 := s
  have h172 := cur
  let s176 := s172.advancePC
  have h176 : Ready e m a 44 s176 := h172.inc
  have p172 := one (t:=s176) ha h172 (by decide) (show (ops e a)[43]! = .cbz .W64 false (r 6) (100) from rfl) rfl rfl
    (by rw [cbz,ite_eq_right (by rw [arg3];exact notZero (by omega) (boundedCount he total))]) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have k172 : ∀ d, get s176 d = get s172 d := fun d => getPc s172 d _
  have m172 : s176.mem = s172.mem := memPC s172 _
  have hi := actBound he hz lt
  have flag : addr (a.record i).activation = 18446744073709551615 := (activeEq _ hi).mpr ac
  obtain ⟨s180,h180,p176,v176,k176,m176⟩ := readAt ha he h176 (by decide) 9 7 104 (by decide) rfl
    (he.source.actWord he lt hz) (by rw [((k172 7).trans arg2)];exact addrPlus _ 104) ((a.record i).activation) (he.source.activation hz i lt)
  let s184 := increment s180 (addr (a.record i).activation)
  have h184 : Ready e m a 46 s184 := ⟨advancePcAt (s:=s180.setPState _) h180.pc,h180.running,h180.sp,h180.fp,h180.saved,h180.loaded,h180.read,h180.write,h180.outside,h180.perms,h180.lazy,h180.cells⟩
  have p180 := one (t:=s184) ha h180 (by decide) (show (ops e a)[45]! = .addSubImm .W64 .ADDS .xzr (r 9) 1 false from rfl) rfl rfl
    (by rw [cmn,v176]) .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  let s212 := s184.setPC (s184.pc+(28))
  have h212 : Ready e m a 53 s212 := h184.hop (28) (j:=53) rfl
  have p184 := one (t:=s212) ha h184 (by decide) (show (ops e a)[46]! = .bCond .EQ (28) from rfl) rfl rfl
    (by rw [branch _ _ _ _ true (show ConditionHolds .EQ s184.pstate = true from (incFlag s180 (addr (a.record i).activation)).trans (decide_eq_true flag))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have k184 : ∀ d, get s212 d = get s184 d := fun d => getPc s184 d _
  have m184 : s212.mem = s184.mem := memPC s184 _
  exact ⟨s212,⟨by rw [ite_eq_right hz];exact h212,
      ((k184 2).trans ((k176 2 (by decide) (by decide)).trans ((k172 2).trans arg0))),
      ((k184 4).trans ((k176 4 (by decide) (by decide)).trans ((k172 4).trans arg1))),
      ((k184 7).trans ((k176 7 (by decide) (by decide)).trans ((k172 7).trans arg2))),
      ((k184 6).trans ((k176 6 (by decide) (by decide)).trans ((k172 6).trans arg3))),
      (fun _ => ((k184 5).trans ((k176 5 (by decide) (by decide)).trans ((k172 5).trans (arg4 hz))))),
      (fun _ => ((k184 8).trans ((k176 8 (by decide) (by decide)).trans ((k172 8).trans (arg5 hz))))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m184.trans (m176.trans m172))).trans mem⟩,
    (p172.join (p176.join (p180.join p184)))⟩

end Lantern.ARM64.UpgradeSize
