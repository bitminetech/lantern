import LanternProofs.ARM64.BeaconStateCopy.Vector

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


theorem wideMove (ha : admitted e m a) (he : Entry m a) (v : Transfer a src dst len)
    (hi : idx+64 ≤ len) (h : Ready e m a 45 s)
    (rs : get s 10 = addr (src+idx)) (rd : get s 11 = addr (dst+idx)) :
    ∃ t, Ready e m a 50 t ∧ Prefix e s t [(180,.pair false (src+idx)),
       (184,.pair false (src+(idx+32))),(188,.none),(192,.pair true (dst+idx)),(196,.pair true (dst+(idx+32)))] ∧
      Moved s.mem.read8 t.mem.read8 (src+idx) (dst+idx) 64 ∧
      get t 10 = addr (src+(idx+64)) ∧ ∀ j, j < 31 → j ≠ 10 → get t j = get s j := by
  let s0 := s
  have h0 : Ready e m a 45 s0 := h
  have mv0 := Moved.empty s.mem.read8 (src+idx) (dst+idx)
  have st0 := h.protectedMem
  let m0 := s.mem
  let s1 := ((s0.writeVReg128 0#5 (s.mem.read128 (addr (src+(idx+0))))).writeVReg128 1#5 (s.mem.read128 (addr (src+(idx+16))))).advancePC
  have loc0 : s0.readReg64 (argReg 10) + 0 = addr (src+(idx+0)) := by
    change get s 10 + 0#64 = _
    rw [rs];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have next0 : addr (src+(idx+0)) + 16#64 = addr (src+(idx+16)) := plusAddr _ 16 _ (by omega)
  have perm0_0 : s0.mem.canRead (addr (src+(idx+0))) 16 = true := read16 h0 (source v he (by omega) (by omega))
  have perm0_16 : s0.mem.canRead (addr (src+(idx+16))) 16 = true := read16 h0 (source v he (by omega) (by omega))
  have cpu0 : e.prog.evalInst (.ldpSimd .Q128 0 1 (.Offset (r 10) 0)) s0 = s1 := by
    have ok : checkAddrSPAligned s0 (.Offset (argReg 10) 0) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc0,next0,
      perm0_0,perm0_16,Bool.and_self,SimdMemSize.bytes]

    rfl
  have p0 := one ha h0 (by decide)
    (op:=.ldpSimd .Q128 0 1 (.Offset (r 10) 0)) (by rfl) rfl rfl cpu0
    (.pair false (src+(idx+0))) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc0,next0,SimdMemSize.bytes]
      rw [show addr (src+(idx+16)) = addr (src+(idx+0)+16) from congrArg addr (by omega)]
      rfl,rfl⟩)
  have h1 : Ready e m a 46 s1 :=
    ⟨advancePcAt (s:=((s0.writeVReg128 0#5 (s.mem.read128 (addr (src+(idx+0))))).writeVReg128 1#5 (s.mem.read128 (addr (src+(idx+16)))))) h0.pc,h.running,h.sp,h0.vectors.pair 0 1 (by decide) (by decide) _ _,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
  let s2 := ((s1.writeVReg128 2#5 (s.mem.read128 (addr (src+(idx+32))))).writeVReg128 3#5 (s.mem.read128 (addr (src+(idx+48))))).advancePC
  have loc1 : s1.readReg64 (argReg 10) + 32 = addr (src+(idx+32)) := by
    change get s 10 + 32#64 = _
    rw [rs];exact plusAddr _ 32 _ (Nat.add_assoc ..)
  have next1 : addr (src+(idx+32)) + 16#64 = addr (src+(idx+48)) := plusAddr _ 16 _ (by omega)
  have perm1_32 : s1.mem.canRead (addr (src+(idx+32))) 16 = true := read16 h1 (source v he (by omega) (by omega))
  have perm1_48 : s1.mem.canRead (addr (src+(idx+48))) 16 = true := read16 h1 (source v he (by omega) (by omega))
  have cpu1 : e.prog.evalInst (.ldpSimd .Q128 2 3 (.Offset (r 10) 32)) s1 = s2 := by
    have ok : checkAddrSPAligned s1 (.Offset (argReg 10) 32) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc1,next1,
      perm1_32,perm1_48,Bool.and_self,SimdMemSize.bytes]

    rfl
  have p1 := one ha h1 (by decide)
    (op:=.ldpSimd .Q128 2 3 (.Offset (r 10) 32)) (by rfl) rfl rfl cpu1
    (.pair false (src+(idx+32))) (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc1,next1,SimdMemSize.bytes]
      rw [show addr (src+(idx+48)) = addr (src+(idx+32)+16) from congrArg addr (by omega)]
      rfl,rfl⟩)
  have h2 : Ready e m a 47 s2 :=
    ⟨advancePcAt (s:=((s1.writeVReg128 2#5 (s.mem.read128 (addr (src+(idx+32))))).writeVReg128 3#5 (s.mem.read128 (addr (src+(idx+48)))))) h1.pc,h.running,h.sp,h1.vectors.pair 2 3 (by decide) (by decide) _ _,h.saved,h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
  let s2a := (put s2 10 (addr (src+(idx+64)))).advancePC
  have h2a : Ready e m a 48 s2a :=
    ⟨advancePcAt (s:=put s2 10 _) h2.pc,h.running,h.sp,⟨h2.vectors.1,h2.vectors.2⟩,
      fun j lo hi => (getPutOther s2 j 10 (addr (src+(idx+64))) (by intro eq;have ee := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at ee;omega)).trans (h.saved j lo hi),
      h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩
  have p2a := one ha h2 (by decide) (show (ops e a)[47]! = immOp .ADD 10 10 64 from rfl) rfl rfl
    (t:=s2a) (by rw [addImm];change (put s2 10 (get s 10 + addr 64)).advancePC = _;rw [rs,addrPlus,Nat.add_assoc])
    .none (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  let m16 := m0.write128 (addr (dst+(idx+0))) (s.mem.read128 (addr (src+(idx+0))))
  have pair0 := vector16 ha he v (idx:=idx) (n:=0) (by omega) (b:=s.mem) (c:=m0) st0 mv0
  have st16 : Protected e m a m16 := pair0.1
  have mv16 : Moved s.mem.read8 m16.read8 (src+idx) (dst+idx) 16 := pair0.2
  let m32 := m16.write128 (addr (dst+(idx+16))) (s.mem.read128 (addr (src+(idx+16))))
  have pair16 := vector16 ha he v (idx:=idx) (n:=16) (by omega) (b:=s.mem) (c:=m16) st16 mv16
  have st32 : Protected e m a m32 := pair16.1
  have mv32 : Moved s.mem.read8 m32.read8 (src+idx) (dst+idx) 32 := pair16.2
  let s3 := (s2a.setMem m32).advancePC
  have loc2 : s2a.readReg64 (argReg 11) + 0 = addr (dst+(idx+0)) := by
    change get s 11 + 0#64 = _
    rw [rd];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have next2 : addr (dst+(idx+0)) + 16#64 = addr (dst+(idx+16)) := plusAddr _ 16 _ (by omega)
  have perm2_0 : s2a.mem.canWrite (addr (dst+(idx+0))) 16 = true := write16 h2a (dest v he (by omega) (by omega))
  have perm2_16 : s2a.mem.canWrite (addr (dst+(idx+16))) 16 = true := write16 h2a (dest v he (by omega) (by omega))
  have val2_0 : s2a.readVReg128 0#5 = s.mem.read128 (addr (src+(idx+0))) := by rfl
  have val2_1 : s2a.readVReg128 1#5 = s.mem.read128 (addr (src+(idx+16))) := by rfl
  have cpu2 : e.prog.evalInst (.stpSimd .Q128 0 1 (.Offset (r 11) 0)) s2a = s3 := by
    have ok : checkAddrSPAligned s2a (.Offset (argReg 11) 0) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc2,next2,
      perm2_0,perm2_16,Bool.and_self,SimdMemSize.bytes,val2_0,val2_1]
    rw [show s2a.mem = m0 from rfl]
    rfl
  have p2 := one ha h2a (by decide)
    (op:=.stpSimd .Q128 0 1 (.Offset (r 11) 0)) (by rfl) rfl rfl cpu2
    (.pair true (dst+(idx+0))) (Event.mk.injEq .. |>.mpr ⟨h2a.pc,h2a.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc2,next2,SimdMemSize.bytes]
      rw [show addr (dst+(idx+16)) = addr (dst+(idx+0)+16) from congrArg addr (by omega)]
      rfl,rfl⟩)
  have h3 : Ready e m a 49 s3 := h2a.changeMem st32
  let m48 := m32.write128 (addr (dst+(idx+32))) (s.mem.read128 (addr (src+(idx+32))))
  have pair32 := vector16 ha he v (idx:=idx) (n:=32) (by omega) (b:=s.mem) (c:=m32) st32 mv32
  have st48 : Protected e m a m48 := pair32.1
  have mv48 : Moved s.mem.read8 m48.read8 (src+idx) (dst+idx) 48 := pair32.2
  let m64 := m48.write128 (addr (dst+(idx+48))) (s.mem.read128 (addr (src+(idx+48))))
  have pair48 := vector16 ha he v (idx:=idx) (n:=48) (by omega) (b:=s.mem) (c:=m48) st48 mv48
  have st64 : Protected e m a m64 := pair48.1
  have mv64 : Moved s.mem.read8 m64.read8 (src+idx) (dst+idx) 64 := pair48.2
  let s4 := (s3.setMem m64).advancePC
  have loc3 : s3.readReg64 (argReg 11) + 32 = addr (dst+(idx+32)) := by
    change get s 11 + 32#64 = _
    rw [rd];exact plusAddr _ 32 _ (Nat.add_assoc ..)
  have next3 : addr (dst+(idx+32)) + 16#64 = addr (dst+(idx+48)) := plusAddr _ 16 _ (by omega)
  have perm3_32 : s3.mem.canWrite (addr (dst+(idx+32))) 16 = true := write16 h3 (dest v he (by omega) (by omega))
  have perm3_48 : s3.mem.canWrite (addr (dst+(idx+48))) 16 = true := write16 h3 (dest v he (by omega) (by omega))
  have val3_0 : s3.readVReg128 2#5 = s.mem.read128 (addr (src+(idx+32))) := by rfl
  have val3_1 : s3.readVReg128 3#5 = s.mem.read128 (addr (src+(idx+48))) := by rfl
  have cpu3 : e.prog.evalInst (.stpSimd .Q128 2 3 (.Offset (r 11) 32)) s3 = s4 := by
    have ok : checkAddrSPAligned s3 (.Offset (argReg 11) 32) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc3,next3,
      perm3_32,perm3_48,Bool.and_self,SimdMemSize.bytes,val3_0,val3_1]
    rw [show s3.mem = m32 from rfl]
    rfl
  have p3 := one ha h3 (by decide)
    (op:=.stpSimd .Q128 2 3 (.Offset (r 11) 32)) (by rfl) rfl rfl cpu3
    (.pair true (dst+(idx+32))) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc3,next3,SimdMemSize.bytes]
      rw [show addr (dst+(idx+48)) = addr (dst+(idx+32)+16) from congrArg addr (by omega)]
      rfl,rfl⟩)
  have h4 : Ready e m a 50 s4 := h3.changeMem st64

  refine ⟨s4,h4,p0.join (p1.join (p2a.join (p2.join p3))),mv64,?_,?_⟩
  · exact getPutSame s2 10 _ (by decide)
  · intro j hj hn
    exact getPutOther s2 j 10 (addr (src+(idx+64))) (by intro eq;have ee := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at ee;omega)

end Lantern.ARM64.BeaconStateCopy
