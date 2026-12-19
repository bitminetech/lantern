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


theorem take8 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+8 ≤ len) (h : Ready e m a 56 s)
    (pt : Pointers s src dst len idx) :
    ∃ t, Ready e m a (if idx+8+8 ≤ len then 56 else 63) t ∧ Prefix e s t (Lantern.Proofs.BeaconStateCopy.word src dst idx .arm64) ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) 8 ∧ Kept s t ∧
      Pointers t src dst len (idx+8) := by
  have lt := v.small he
  obtain ⟨sm,hm,pm,mv,km⟩ := singleWord ha he v hi h pt.srcReg pt.dstReg
  obtain ⟨s236,h236,p232,v232,k232,m232⟩ := register ha hm (by decide) (show (ops e a)[58]! = immOp .ADD 10 10 0x8 from rfl) rfl rfl
    10 (by decide) (addr (src+(idx+8))) (by rw [addImm,((km 10 (by decide) (by decide)).trans pt.srcReg)];exact congrArg (fun x => (put sm 10 x).advancePC) (plusAddr _ 8 _ (Nat.add_assoc ..))) .none (Event.mk.injEq .. |>.mpr ⟨hm.pc,hm.sp,rfl,rfl⟩)
  obtain ⟨s240,h240,p236,v236,k236,m236⟩ := register ha h236 (by decide) (show (ops e a)[59]! = immOp .ADD 11 11 0x8 from rfl) rfl rfl
    11 (by decide) (addr (dst+(idx+8))) (by rw [addImm,((k232 11 (by decide) (by decide)).trans ((km 11 (by decide) (by decide)).trans pt.dstReg))];exact congrArg (fun x => (put s236 11 x).advancePC) (plusAddr _ 8 _ (Nat.add_assoc ..))) .none (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  obtain ⟨s244,h244,p240,v240,k240,m240⟩ := register ha h240 (by decide) (show (ops e a)[60]! = immOp .SUB 12 12 0x8 from rfl) rfl rfl
    12 (by decide) (addr (len-(idx+8))) (by rw [subImm,((k236 12 (by decide) (by decide)).trans ((k232 12 (by decide) (by decide)).trans ((km 12 (by decide) (by decide)).trans pt.count)))];exact congrArg (fun x => (put s240 12 x).advancePC) (decWidth hi)) .none (Event.mk.injEq .. |>.mpr ⟨h240.pc,h240.sp,rfl,rfl⟩)
  have moved : Moved s.mem.read8 s244.mem.read8 (src+idx) (dst+idx) 8 := by rw [(m240.trans (m236.trans m232))];exact mv
  have kept : Kept s s244 := ⟨((k240 0 (by decide) (by decide)).trans ((k236 0 (by decide) (by decide)).trans ((k232 0 (by decide) (by decide)).trans ((km 0 (by decide) (by decide)).trans rfl)))),
        ((k240 1 (by decide) (by decide)).trans ((k236 1 (by decide) (by decide)).trans ((k232 1 (by decide) (by decide)).trans ((km 1 (by decide) (by decide)).trans rfl)))),
        ((k240 2 (by decide) (by decide)).trans ((k236 2 (by decide) (by decide)).trans ((k232 2 (by decide) (by decide)).trans ((km 2 (by decide) (by decide)).trans rfl)))),
        ((k240 3 (by decide) (by decide)).trans ((k236 3 (by decide) (by decide)).trans ((k232 3 (by decide) (by decide)).trans ((km 3 (by decide) (by decide)).trans rfl)))),
        ((k240 4 (by decide) (by decide)).trans ((k236 4 (by decide) (by decide)).trans ((k232 4 (by decide) (by decide)).trans ((km 4 (by decide) (by decide)).trans rfl)))),
        ((k240 8 (by decide) (by decide)).trans ((k236 8 (by decide) (by decide)).trans ((k232 8 (by decide) (by decide)).trans ((km 8 (by decide) (by decide)).trans rfl))))⟩
  have out : Pointers s244 src dst len (idx+8) := ⟨((k240 10 (by decide) (by decide)).trans ((k236 10 (by decide) (by decide)).trans v232)),
        ((k240 11 (by decide) (by decide)).trans v236),
        v240⟩
  let s248 := flags s244 (addr (len-(idx+8))) (addr (8))
  have h248 : Ready e m a 62 s248 := h244.flags _ _
  have p244 := one (t:=s248) ha h244 (by decide) (show (ops e a)[61]! = .addSubImm .W64 .SUBS .xzr (r 12) 0x8 false from rfl) rfl rfl
    (by rw [cmpCount,v240] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  by_cases again : idx+8+8 ≤ len
  · rw [ite_eq_left again]
    let s224 := s248.setPC (s248.pc+(-24))
    have h224 : Ready e m a 56 s224 := h248.hop (-24) (j:=56) rfl
    have p248 := one (t:=s224) ha h248 (by decide) (show (ops e a)[62]! = .bCond .CS (-24) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CS s248.pstate = true from (higherCS (x:=len-(idx+8)) (y:=8) (by unfold cap;omega) (by decide)).trans (decide_eq_true (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
    have k248 : ∀ d, get s224 d = get s248 d := fun d => getPc s248 d _
    have m248 : s224.mem = s248.mem := memPC s248 _
    refine ⟨s224,h224,(pm.join (p232.join (p236.join (p240.join (p244.join p248))))),?_,?_,?_⟩
    · rw [show s224.mem = s248.mem from memPC s248 _];exact moved
    · exact ⟨(getPc s248 0 _).trans kept.r0,
        (getPc s248 1 _).trans kept.r1,
        (getPc s248 2 _).trans kept.r2,
        (getPc s248 3 _).trans kept.r3,
        (getPc s248 4 _).trans kept.r4,
        (getPc s248 8 _).trans kept.r8⟩
    · exact ⟨(getPc s248 10 _).trans out.srcReg,
        (getPc s248 11 _).trans out.dstReg,
        (getPc s248 12 _).trans out.count⟩
  · rw [ite_eq_right again]
    let s252 := s248.advancePC
    have h252 : Ready e m a 63 s252 := h248.inc
    have p248 := one (t:=s252) ha h248 (by decide) (show (ops e a)[62]! = .bCond .CS (-24) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CS s248.pstate = false from (higherCS (x:=len-(idx+8)) (y:=8) (by unfold cap;omega) (by decide)).trans (decide_eq_false (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
    have k248 : ∀ d, get s252 d = get s248 d := fun d => getPc s248 d _
    have m248 : s252.mem = s248.mem := memPC s248 _
    refine ⟨s252,h252,(pm.join (p232.join (p236.join (p240.join (p244.join p248))))),?_,?_,?_⟩
    · rw [show s252.mem = s248.mem from memPC s248 _];exact moved
    · exact ⟨(getPc s248 0 _).trans kept.r0,
        (getPc s248 1 _).trans kept.r1,
        (getPc s248 2 _).trans kept.r2,
        (getPc s248 3 _).trans kept.r3,
        (getPc s248 4 _).trans kept.r4,
        (getPc s248 8 _).trans kept.r8⟩
    · exact ⟨(getPc s248 10 _).trans out.srcReg,
        (getPc s248 11 _).trans out.dstReg,
        (getPc s248 12 _).trans out.count⟩

end Lantern.ARM64.BeaconStateCopy
