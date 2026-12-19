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


theorem take1 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+1 ≤ len) (h : Ready e m a 64 s)
    (pt : Pointers s src dst len idx) :
    ∃ t, Ready e m a (if idx+1+1 ≤ len then 64 else 70) t ∧ Prefix e s t (byteStep src dst idx .arm64) ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) 1 ∧ Kept s t ∧
      Pointers t src dst len (idx+1) := by
  have lt := v.small he
  obtain ⟨sm,hm,pm,mv,km⟩ := tinyMove ha he v hi h pt.srcReg pt.dstReg
  obtain ⟨s268,h268,p264,v264,k264,m264⟩ := register ha hm (by decide) (show (ops e a)[66]! = immOp .ADD 10 10 0x1 from rfl) rfl rfl
    10 (by decide) (addr (src+(idx+1))) (by rw [addImm,((km 10 (by decide) (by decide)).trans pt.srcReg)];exact congrArg (fun x => (put sm 10 x).advancePC) (plusAddr _ 1 _ (Nat.add_assoc ..))) .none (Event.mk.injEq .. |>.mpr ⟨hm.pc,hm.sp,rfl,rfl⟩)
  obtain ⟨s272,h272,p268,v268,k268,m268⟩ := register ha h268 (by decide) (show (ops e a)[67]! = immOp .ADD 11 11 0x1 from rfl) rfl rfl
    11 (by decide) (addr (dst+(idx+1))) (by rw [addImm,((k264 11 (by decide) (by decide)).trans ((km 11 (by decide) (by decide)).trans pt.dstReg))];exact congrArg (fun x => (put s268 11 x).advancePC) (plusAddr _ 1 _ (Nat.add_assoc ..))) .none (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
  obtain ⟨s276,h276,p272,v272,k272,m272⟩ := register ha h272 (by decide) (show (ops e a)[68]! = immOp .SUB 12 12 0x1 from rfl) rfl rfl
    12 (by decide) (addr (len-(idx+1))) (by rw [subImm,((k268 12 (by decide) (by decide)).trans ((k264 12 (by decide) (by decide)).trans ((km 12 (by decide) (by decide)).trans pt.count)))];exact congrArg (fun x => (put s272 12 x).advancePC) (decWidth hi)) .none (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  have moved : Moved s.mem.read8 s276.mem.read8 (src+idx) (dst+idx) 1 := by rw [(m272.trans (m268.trans m264))];exact mv
  have kept : Kept s s276 := ⟨((k272 0 (by decide) (by decide)).trans ((k268 0 (by decide) (by decide)).trans ((k264 0 (by decide) (by decide)).trans ((km 0 (by decide) (by decide)).trans rfl)))),
        ((k272 1 (by decide) (by decide)).trans ((k268 1 (by decide) (by decide)).trans ((k264 1 (by decide) (by decide)).trans ((km 1 (by decide) (by decide)).trans rfl)))),
        ((k272 2 (by decide) (by decide)).trans ((k268 2 (by decide) (by decide)).trans ((k264 2 (by decide) (by decide)).trans ((km 2 (by decide) (by decide)).trans rfl)))),
        ((k272 3 (by decide) (by decide)).trans ((k268 3 (by decide) (by decide)).trans ((k264 3 (by decide) (by decide)).trans ((km 3 (by decide) (by decide)).trans rfl)))),
        ((k272 4 (by decide) (by decide)).trans ((k268 4 (by decide) (by decide)).trans ((k264 4 (by decide) (by decide)).trans ((km 4 (by decide) (by decide)).trans rfl)))),
        ((k272 8 (by decide) (by decide)).trans ((k268 8 (by decide) (by decide)).trans ((k264 8 (by decide) (by decide)).trans ((km 8 (by decide) (by decide)).trans rfl))))⟩
  have out : Pointers s276 src dst len (idx+1) := ⟨((k272 10 (by decide) (by decide)).trans ((k268 10 (by decide) (by decide)).trans v264)),
        ((k272 11 (by decide) (by decide)).trans v268),
        v272⟩
  have remaining : get s276 12 ≠ 0 ↔ idx+1+1 ≤ len := by
    rw [v272]
    constructor
    · intro ne;by_cases hit : idx+1+1 ≤ len;exact hit;exfalso;apply ne;rw [show len-(idx+1) = 0 by omega];rfl
    · intro ok;exact notZero (by omega) (by omega)
  by_cases again : idx+1+1 ≤ len
  · rw [ite_eq_left again]
    let s256 := s276.setPC (s276.pc+(-20))
    have h256 : Ready e m a 64 s256 := h276.hop (-20) (j:=64) rfl
    have p276 := one (t:=s256) ha h276 (by decide) (show (ops e a)[69]! = .cbz .W64 true (r 12) (-20) from rfl) rfl rfl
      (by rw [cbnz,ite_eq_left (remaining.mpr again)]) .none (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
    have k276 : ∀ d, get s256 d = get s276 d := fun d => getPc s276 d _
    have m276 : s256.mem = s276.mem := memPC s276 _
    refine ⟨s256,h256,(pm.join (p264.join (p268.join (p272.join p276)))),?_,?_,?_⟩
    · rw [show s256.mem = s276.mem from memPC s276 _];exact moved
    · exact ⟨(getPc s276 0 _).trans kept.r0,
        (getPc s276 1 _).trans kept.r1,
        (getPc s276 2 _).trans kept.r2,
        (getPc s276 3 _).trans kept.r3,
        (getPc s276 4 _).trans kept.r4,
        (getPc s276 8 _).trans kept.r8⟩
    · exact ⟨(getPc s276 10 _).trans out.srcReg,
        (getPc s276 11 _).trans out.dstReg,
        (getPc s276 12 _).trans out.count⟩
  · rw [ite_eq_right again]
    let s280 := s276.advancePC
    have h280 : Ready e m a 70 s280 := h276.inc
    have p276 := one (t:=s280) ha h276 (by decide) (show (ops e a)[69]! = .cbz .W64 true (r 12) (-20) from rfl) rfl rfl
      (by rw [cbnz,ite_eq_right ((not_congr remaining).mpr again)]) .none (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
    have k276 : ∀ d, get s280 d = get s276 d := fun d => getPc s276 d _
    have m276 : s280.mem = s276.mem := memPC s276 _
    refine ⟨s280,h280,(pm.join (p264.join (p268.join (p272.join p276)))),?_,?_,?_⟩
    · rw [show s280.mem = s276.mem from memPC s276 _];exact moved
    · exact ⟨(getPc s276 0 _).trans kept.r0,
        (getPc s276 1 _).trans kept.r1,
        (getPc s276 2 _).trans kept.r2,
        (getPc s276 3 _).trans kept.r3,
        (getPc s276 4 _).trans kept.r4,
        (getPc s276 8 _).trans kept.r8⟩
    · exact ⟨(getPc s276 10 _).trans out.srcReg,
        (getPc s276 11 _).trans out.dstReg,
        (getPc s276 12 _).trans out.count⟩

end Lantern.ARM64.BeaconStateCopy
