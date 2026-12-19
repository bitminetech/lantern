import LanternProofs.ARM64.BeaconStateCopy.Loop

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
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

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


theorem take64 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+64 ≤ len) (h : Ready e m a 45 s)
    (pt : Pointers s src dst len idx) :
    ∃ t, Ready e m a (if idx+64+64 ≤ len then 45 else 54) t ∧ Prefix e s t (bulk src dst idx .arm64) ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) 64 ∧ Kept s t ∧
      Pointers t src dst len (idx+64) := by
  have lt := v.small he
  obtain ⟨sm,hm,pm,mv,inc,km⟩ := wideMove ha he v hi h pt.srcReg pt.dstReg
  obtain ⟨s204,h204,p200,v200,k200,m200⟩ := register ha hm (by decide) (show (ops e a)[50]! = immOp .ADD 11 11 0x40 from rfl) rfl rfl
    11 (by decide) (addr (dst+(idx+64))) (by rw [addImm,((km 11 (by decide) (by decide)).trans pt.dstReg)];exact congrArg (fun x => (put sm 11 x).advancePC) (plusAddr _ 64 _ (Nat.add_assoc ..))) .none (Event.mk.injEq .. |>.mpr ⟨hm.pc,hm.sp,rfl,rfl⟩)
  obtain ⟨s208,h208,p204,v204,k204,m204⟩ := register ha h204 (by decide) (show (ops e a)[51]! = immOp .SUB 12 12 0x40 from rfl) rfl rfl
    12 (by decide) (addr (len-(idx+64))) (by rw [subImm,((k200 12 (by decide) (by decide)).trans ((km 12 (by decide) (by decide)).trans pt.count))];exact congrArg (fun x => (put s204 12 x).advancePC) (decWidth hi)) .none (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  have moved : Moved s.mem.read8 s208.mem.read8 (src+idx) (dst+idx) 64 := by rw [(m204.trans m200)];exact mv
  have kept : Kept s s208 := ⟨((k204 0 (by decide) (by decide)).trans ((k200 0 (by decide) (by decide)).trans ((km 0 (by decide) (by decide)).trans rfl))),
        ((k204 1 (by decide) (by decide)).trans ((k200 1 (by decide) (by decide)).trans ((km 1 (by decide) (by decide)).trans rfl))),
        ((k204 2 (by decide) (by decide)).trans ((k200 2 (by decide) (by decide)).trans ((km 2 (by decide) (by decide)).trans rfl))),
        ((k204 3 (by decide) (by decide)).trans ((k200 3 (by decide) (by decide)).trans ((km 3 (by decide) (by decide)).trans rfl))),
        ((k204 4 (by decide) (by decide)).trans ((k200 4 (by decide) (by decide)).trans ((km 4 (by decide) (by decide)).trans rfl))),
        ((k204 8 (by decide) (by decide)).trans ((k200 8 (by decide) (by decide)).trans ((km 8 (by decide) (by decide)).trans rfl)))⟩
  have out : Pointers s208 src dst len (idx+64) := ⟨((k204 10 (by decide) (by decide)).trans ((k200 10 (by decide) (by decide)).trans inc)),
        ((k204 11 (by decide) (by decide)).trans v200),
        v204⟩
  let s212 := flags s208 (addr (len-(idx+64))) (addr (64))
  have h212 : Ready e m a 53 s212 := h208.flags _ _
  have p208 := one (t:=s212) ha h208 (by decide) (show (ops e a)[52]! = .addSubImm .W64 .SUBS .xzr (r 12) 0x40 false from rfl) rfl rfl
    (by rw [cmpCount,v204] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  by_cases again : idx+64+64 ≤ len
  · rw [ite_eq_left again]
    let s180 := s212.setPC (s212.pc+(-32))
    have h180 : Ready e m a 45 s180 := h212.hop (-32) (j:=45) rfl
    have p212 := one (t:=s180) ha h212 (by decide) (show (ops e a)[53]! = .bCond .CS (-32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s212.pstate = true from (higherCS (x:=len-(idx+64)) (y:=64) (by unfold cap;omega) (by decide)).trans (decide_eq_true (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
    have k212 : ∀ d, get s180 d = get s212 d := fun d => getPc s212 d _
    have m212 : s180.mem = s212.mem := memPC s212 _
    refine ⟨s180,h180,(pm.join (p200.join (p204.join (p208.join p212)))),?_,?_,?_⟩
    · rw [show s180.mem = s212.mem from memPC s212 _];exact moved
    · exact ⟨(getPc s212 0 _).trans kept.r0,
        (getPc s212 1 _).trans kept.r1,
        (getPc s212 2 _).trans kept.r2,
        (getPc s212 3 _).trans kept.r3,
        (getPc s212 4 _).trans kept.r4,
        (getPc s212 8 _).trans kept.r8⟩
    · exact ⟨(getPc s212 10 _).trans out.srcReg,
        (getPc s212 11 _).trans out.dstReg,
        (getPc s212 12 _).trans out.count⟩
  · rw [ite_eq_right again]
    let s216 := s212.advancePC
    have h216 : Ready e m a 54 s216 := h212.inc
    have p212 := one (t:=s216) ha h212 (by decide) (show (ops e a)[53]! = .bCond .CS (-32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s212.pstate = false from (higherCS (x:=len-(idx+64)) (y:=64) (by unfold cap;omega) (by decide)).trans (decide_eq_false (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
    have k212 : ∀ d, get s216 d = get s212 d := fun d => getPc s212 d _
    have m212 : s216.mem = s212.mem := memPC s212 _
    refine ⟨s216,h216,(pm.join (p200.join (p204.join (p208.join p212)))),?_,?_,?_⟩
    · rw [show s216.mem = s212.mem from memPC s212 _];exact moved
    · exact ⟨(getPc s212 0 _).trans kept.r0,
        (getPc s212 1 _).trans kept.r1,
        (getPc s212 2 _).trans kept.r2,
        (getPc s212 3 _).trans kept.r3,
        (getPc s212 4 _).trans kept.r4,
        (getPc s212 8 _).trans kept.r8⟩
    · exact ⟨(getPc s212 10 _).trans out.srcReg,
        (getPc s212 11 _).trans out.dstReg,
        (getPc s212 12 _).trans out.count⟩

end Lantern.ARM64.BeaconStateCopy
