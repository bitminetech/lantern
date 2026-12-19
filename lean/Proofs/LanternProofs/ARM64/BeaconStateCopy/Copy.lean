import LanternProofs.ARM64.BeaconStateCopy.Walk8
import LanternProofs.ARM64.BeaconStateCopy.Walk1
import LanternProofs.ARM64.BeaconStateCopy.Walk64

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


theorem gate64 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Ready e m a 43 s) (pt : Pointers s src dst len idx)  :
    ∃ t, Ready e m a (if idx+64 ≤ len then 45 else 54) t ∧ Prefix e s t ([(172,Touch.none),(176,Touch.none)]) ∧
      t.mem = s.mem ∧ Kept s t ∧ Pointers t src dst len idx := by
  have lt := v.small he
  let s176 := flags s (addr (len-idx)) (addr (64))
  have h176 : Ready e m a 44 s176 := h.flags _ _
  have p172 := one (t:=s176) ha h (by decide) (show (ops e a)[43]! = .addSubImm .W64 .SUBS .xzr (r 12) 0x40 false from rfl) rfl rfl
    (by rw [cmpCount,pt.count] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  by_cases yes : idx+64 ≤ len
  · rw [ite_eq_left yes]
    let s180 := s176.advancePC
    have h180 : Ready e m a 45 s180 := h176.inc
    have p176 := one (t:=s180) ha h176 (by decide) (show (ops e a)[44]! = .bCond .CC (40) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s176.pstate = false from (lowerCC (x:=len-idx) (y:=64) (by unfold cap;omega) (by decide)).trans (decide_eq_false (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
    exact ⟨s180,h180,(p172.join p176),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨pt.srcReg,pt.dstReg,pt.count⟩⟩
  · rw [ite_eq_right yes]
    let s216 := s176.setPC (s176.pc+(40))
    have h216 : Ready e m a 54 s216 := h176.hop (40) (j:=54) rfl
    have p176 := one (t:=s216) ha h176 (by decide) (show (ops e a)[44]! = .bCond .CC (40) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s176.pstate = true from (lowerCC (x:=len-idx) (y:=64) (by unfold cap;omega) (by decide)).trans (decide_eq_true (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
    exact ⟨s216,h216,(p172.join p176),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨pt.srcReg,pt.dstReg,pt.count⟩⟩

theorem gate8 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Ready e m a 54 s) (pt : Pointers s src dst len idx)  :
    ∃ t, Ready e m a (if idx+8 ≤ len then 56 else 63) t ∧ Prefix e s t ([(216,Touch.none),(220,Touch.none)]) ∧
      t.mem = s.mem ∧ Kept s t ∧ Pointers t src dst len idx := by
  have lt := v.small he
  let s220 := flags s (addr (len-idx)) (addr (8))
  have h220 : Ready e m a 55 s220 := h.flags _ _
  have p216 := one (t:=s220) ha h (by decide) (show (ops e a)[54]! = .addSubImm .W64 .SUBS .xzr (r 12) 0x8 false from rfl) rfl rfl
    (by rw [cmpCount,pt.count] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  by_cases yes : idx+8 ≤ len
  · rw [ite_eq_left yes]
    let s224 := s220.advancePC
    have h224 : Ready e m a 56 s224 := h220.inc
    have p220 := one (t:=s224) ha h220 (by decide) (show (ops e a)[55]! = .bCond .CC (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s220.pstate = false from (lowerCC (x:=len-idx) (y:=8) (by unfold cap;omega) (by decide)).trans (decide_eq_false (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    exact ⟨s224,h224,(p216.join p220),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨pt.srcReg,pt.dstReg,pt.count⟩⟩
  · rw [ite_eq_right yes]
    let s252 := s220.setPC (s220.pc+(32))
    have h252 : Ready e m a 63 s252 := h220.hop (32) (j:=63) rfl
    have p220 := one (t:=s252) ha h220 (by decide) (show (ops e a)[55]! = .bCond .CC (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s220.pstate = true from (lowerCC (x:=len-idx) (y:=8) (by unfold cap;omega) (by decide)).trans (decide_eq_true (by omega)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    exact ⟨s252,h252,(p216.join p220),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨pt.srcReg,pt.dstReg,pt.count⟩⟩

theorem gate1 (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Ready e m a 63 s) (pt : Pointers s src dst len idx)  :
    ∃ t, Ready e m a (if idx+1 ≤ len then 64 else 70) t ∧ Prefix e s t ([(252,Touch.none)]) ∧
      t.mem = s.mem ∧ Kept s t ∧ Pointers t src dst len idx := by
  have lt := v.small he
  have remaining : get s 12 = 0 ↔ ¬idx+1 ≤ len := by
    rw [pt.count]
    constructor
    · intro eq hit;exact notZero (by omega) (by omega) eq
    · intro miss;rw [show len-idx = 0 by omega];rfl
  by_cases yes : idx+1 ≤ len
  · rw [ite_eq_left yes]
    let s256 := s.advancePC
    have h256 : Ready e m a 64 s256 := h.inc
    have p252 := one (t:=s256) ha h (by decide) (show (ops e a)[63]! = .cbz .W64 false (r 12) (28) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right ((not_congr remaining).mpr (fun h => h yes))]) .none (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
    exact ⟨s256,h256,p252,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨pt.srcReg,pt.dstReg,pt.count⟩⟩
  · rw [ite_eq_right yes]
    let s280 := s.setPC (s.pc+(28))
    have h280 : Ready e m a 70 s280 := h.hop (28) (j:=70) rfl
    have p252 := one (t:=s280) ha h (by decide) (show (ops e a)[63]! = .cbz .W64 false (r 12) (28) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (remaining.mpr yes)]) .none (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
    exact ⟨s280,h280,p252,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨pt.srcReg,pt.dstReg,pt.count⟩⟩

theorem runCopy {tag : Nat} (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (h : Ready e m a 43 s) (pt : Pointers s src dst len 0)
    (flag : get s 8 = addr tag) (small : tag < cap) :
    ∃ t, Ready e m a (if tag = 0 then 12 else 71) t ∧ Prefix e s t (copyLoop .arm64 src dst len) ∧
      Moved s.mem.read8 t.mem.read8 src dst len ∧ Kept s t := by
  obtain ⟨sa,ha1,pa,ma,ka,ra⟩ := gate64 ha he v h pt
  obtain ⟨sb,hb,pb,mb,kb,rb⟩ := walk64 (n:=len/64) ha he v
    (by omega) (by omega) ha1 ra
  obtain ⟨sc,hc,pc,mc,kc,rc⟩ := gate8 ha he v hb rb
  obtain ⟨sd,hd,pd,md,kd,rd⟩ := walk8 (n:=len%64/8) ha he v
    (by omega) (by omega) hc rc
  obtain ⟨se,he1,pe,me,ke,re⟩ := gate1 ha he v hd rd
  obtain ⟨sf,hf,pf,mf,kf,rf⟩ := walk1 (n:=len%8) ha he v
    (by omega) (by omega) he1 re
  rw [ma] at mb
  rw [mc] at md
  rw [me] at mf
  have mv := v.join he (i:=0) (n:=len/64*64) (k:=len%64/8*8) (by omega) mb md
  rw [Nat.add_assoc 0] at mf
  have all := v.join he (i:=0) (n:=len/64*64+len%64/8*8) (k:=len%8*1) (by omega) mv mf
  rw [show len/64*64+len%64/8*8+len%8*1 = len by omega] at all
  simp only [copyLoop,chunk,↓reduceIte,Nat.zero_add] at *
  have kept := ((((ka.trans kb).trans kc).trans kd).trans ke).trans kf
  have zero : get sf 8 = 0 ↔ tag = 0 := by
    rw [kept.r8,flag]
    constructor
    · intro eq
      by_cases zero : tag = 0
      · exact zero
      · exact (notZero (Nat.pos_of_ne_zero zero) small eq).elim
    · intro eq;rw [eq];rfl
  by_cases z : tag = 0
  · rw [ite_eq_left z]
    let s48 := sf.setPC (sf.pc+(-232))
    have h48 : Ready e m a 12 s48 := hf.hop (-232) (j:=12) rfl
    have p280 := one (t:=s48) ha hf (by decide) (show (ops e a)[70]! = .cbz .W64 false (r 8) (-232) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (zero.mpr z)]) .none (Event.mk.injEq .. |>.mpr ⟨hf.pc,hf.sp,rfl,rfl⟩)
    refine ⟨s48,h48,(((((pa.join pb).join pc).join pd).join pe).join pf).join p280,?_,?_⟩
    · rw [show s48.mem = sf.mem from memPC sf _];exact all
    · exact ⟨(getPc sf 0 _).trans kept.r0,
        (getPc sf 1 _).trans kept.r1,
        (getPc sf 2 _).trans kept.r2,
        (getPc sf 3 _).trans kept.r3,
        (getPc sf 4 _).trans kept.r4,
        (getPc sf 8 _).trans kept.r8⟩
  · rw [ite_eq_right z]
    let s284 := sf.advancePC
    have h284 : Ready e m a 71 s284 := hf.inc
    have p280 := one (t:=s284) ha hf (by decide) (show (ops e a)[70]! = .cbz .W64 false (r 8) (-232) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right ((not_congr zero).mpr z)]) .none (Event.mk.injEq .. |>.mpr ⟨hf.pc,hf.sp,rfl,rfl⟩)
    refine ⟨s284,h284,(((((pa.join pb).join pc).join pd).join pe).join pf).join p280,?_,?_⟩
    · rw [show s284.mem = sf.mem from memPC sf _];exact all
    · exact ⟨(getPc sf 0 _).trans kept.r0,
        (getPc sf 1 _).trans kept.r1,
        (getPc sf 2 _).trans kept.r2,
        (getPc sf 3 _).trans kept.r3,
        (getPc sf 4 _).trans kept.r4,
        (getPc sf 8 _).trans kept.r8⟩

end Lantern.ARM64.BeaconStateCopy
