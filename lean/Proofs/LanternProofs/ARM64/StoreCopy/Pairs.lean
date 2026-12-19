import LanternProofs.StoreResizeSchedule
import LanternProofs.ARM64.StoreCopy.Vector

namespace Lantern.Proofs.ARM64.StoreCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.StoreCopy
open Lantern.Proofs.StoreCopy
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.StoreSize (nodeStride)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

variable {site : Site}

theorem transfer (ha : admitted e m a) (he : Entry m a) (v : Valid a (region a site))
    (hi : idx+64 ≤ (region a site).len) (h : Ready e (baseOf site+2) s)
    (ptr : Pointers s (region a site) idx) :
    ∃ t, Ready e (baseOf site+6) t ∧ Segment e s t [
ev e (baseOf site+2) [⟨false,addr ((region a site).src + idx),16⟩, ⟨false,addr ((region a site).src+(idx+16)),16⟩],
      ev e (baseOf site+3) [⟨false,addr ((region a site).src+(idx+32)),16⟩, ⟨false,addr ((region a site).src+(idx+48)),16⟩],
      ev e (baseOf site+4) [⟨true,addr ((region a site).dst + idx),16⟩, ⟨true,addr ((region a site).dst+(idx+16)),16⟩],
      ev e (baseOf site+5) [⟨true,addr ((region a site).dst+(idx+32)),16⟩, ⟨true,addr ((region a site).dst+(idx+48)),16⟩]] ∧
      Moved s.mem.read8 t.mem.read8 ((region a site).src + idx) ((region a site).dst + idx) 64 ∧
      ∀ j, get t j = get s j := by
  let q := region a site
  have hq : idx+64 ≤ q.len := hi
  let s0 := s
  have h0 : Ready e (baseOf site+2) s0 := h
  have mv0 := Moved.empty s.mem.read8 (q.src + idx) (q.dst + idx)
  have st0 := h.stable
  let m0 := s.mem
  let s1 := ((s0.writeVReg128 0#5 (s.mem.read128 (addr (q.src+(idx+0))))).writeVReg128 1#5 (s.mem.read128 (addr (q.src+(idx+16))))).advancePC
  have loc0 : s0.readReg64 (argReg 1) + 0 = addr (q.src+(idx+0)) := by
    change get s 1 + 0#64 = _
    rw [ptr.src];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have next0 : addr (q.src+(idx+0)) + 16#64 = addr (q.src+(idx+16)) := plusAddr _ 16 _ (by omega)
  have perm0_0 : s0.mem.canRead (addr (q.src+(idx+0))) 16 = true := read16 ha h0 (v.source he (i:=idx+0) (n:=16) (by omega))
  have perm0_16 : s0.mem.canRead (addr (q.src+(idx+16))) 16 = true := read16 ha h0 (v.source he (i:=idx+16) (n:=16) (by omega))
  have cpu0 : e.prog.evalInst (.ldpSimd .Q128 0 1 (.Offset (r 1) 0)) s0 = s1 := by
    have ok : checkAddrSPAligned s0 (.Offset (argReg 1) 0) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc0,next0,
      perm0_0,perm0_16,Bool.and_self,SimdMemSize.bytes]

    rfl
  have p0 := one ha h0 (by cases site <;> decide)
    (op:=.ldpSimd .Q128 0 1 (.Offset (r 1) 0)) (by cases site <;> rfl) rfl rfl cpu0
    [⟨false,addr ((region a site).src + idx),16⟩, ⟨false,addr ((region a site).src+(idx+16)),16⟩] (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc0,next0,SimdMemSize.bytes]
      rfl,rfl⟩)
  have h1 : Ready e (baseOf site+3) s1 :=
    ⟨forward (s:=((s0.writeVReg128 0#5 (s.mem.read128 (addr (q.src+(idx+0))))).writeVReg128 1#5 (s.mem.read128 (addr (q.src+(idx+16)))))) h0.pc,h.running,h.sp,h0.vectors.pair 0 1 (by decide) (by decide) _ _,h.saved,st0⟩
  let s2 := ((s1.writeVReg128 2#5 (s.mem.read128 (addr (q.src+(idx+32))))).writeVReg128 3#5 (s.mem.read128 (addr (q.src+(idx+48))))).advancePC
  have loc1 : s1.readReg64 (argReg 1) + 32 = addr (q.src+(idx+32)) := by
    change get s 1 + 32#64 = _
    rw [ptr.src];exact plusAddr _ 32 _ (Nat.add_assoc ..)
  have next1 : addr (q.src+(idx+32)) + 16#64 = addr (q.src+(idx+48)) := plusAddr _ 16 _ (by omega)
  have perm1_32 : s1.mem.canRead (addr (q.src+(idx+32))) 16 = true := read16 ha h1 (v.source he (i:=idx+32) (n:=16) (by omega))
  have perm1_48 : s1.mem.canRead (addr (q.src+(idx+48))) 16 = true := read16 ha h1 (v.source he (i:=idx+48) (n:=16) (by omega))
  have cpu1 : e.prog.evalInst (.ldpSimd .Q128 2 3 (.Offset (r 1) 32)) s1 = s2 := by
    have ok : checkAddrSPAligned s1 (.Offset (argReg 1) 32) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc1,next1,
      perm1_32,perm1_48,Bool.and_self,SimdMemSize.bytes]

    rfl
  have p1 := one ha h1 (by cases site <;> decide)
    (op:=.ldpSimd .Q128 2 3 (.Offset (r 1) 32)) (by cases site <;> rfl) rfl rfl cpu1
    [⟨false,addr ((region a site).src+(idx+32)),16⟩, ⟨false,addr ((region a site).src+(idx+48)),16⟩] (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc1,next1,SimdMemSize.bytes]
      rfl,rfl⟩)
  have h2 : Ready e (baseOf site+4) s2 :=
    ⟨forward (s:=((s1.writeVReg128 2#5 (s.mem.read128 (addr (q.src+(idx+32))))).writeVReg128 3#5 (s.mem.read128 (addr (q.src+(idx+48)))))) h1.pc,h.running,h.sp,h1.vectors.pair 2 3 (by decide) (by decide) _ _,h.saved,st0⟩
  let m16 := m0.write128 (addr (q.dst+(idx+0))) (s.mem.read128 (addr (q.src+(idx+0))))
  have pair0 := vector16 ha he v (idx:=idx) (n:=0) (by omega) (b:=s.mem) (c:=m0) st0 mv0
  have st16 : Stable e m16 := pair0.1
  have mv16 : Moved s.mem.read8 m16.read8 (q.src + idx) (q.dst + idx) 16 := pair0.2
  let m32 := m16.write128 (addr (q.dst+(idx+16))) (s.mem.read128 (addr (q.src+(idx+16))))
  have pair16 := vector16 ha he v (idx:=idx) (n:=16) (by omega) (b:=s.mem) (c:=m16) st16 mv16
  have st32 : Stable e m32 := pair16.1
  have mv32 : Moved s.mem.read8 m32.read8 (q.src + idx) (q.dst + idx) 32 := pair16.2
  let s3 := (s2.setMem m32).advancePC
  have loc2 : s2.readReg64 (argReg 7) + 0 = addr (q.dst+(idx+0)) := by
    change get s 7 + 0#64 = _
    rw [ptr.dst];exact plusAddr _ 0 _ (Nat.add_assoc ..)
  have next2 : addr (q.dst+(idx+0)) + 16#64 = addr (q.dst+(idx+16)) := plusAddr _ 16 _ (by omega)
  have perm2_0 : s2.mem.canWrite (addr (q.dst+(idx+0))) 16 = true := write16 ha h2 (v.destRange he (i:=idx+0) (n:=16) (by omega))
  have perm2_16 : s2.mem.canWrite (addr (q.dst+(idx+16))) 16 = true := write16 ha h2 (v.destRange he (i:=idx+16) (n:=16) (by omega))
  have val2_0 : s2.readVReg128 0#5 = s.mem.read128 (addr (q.src+(idx+0))) := by rfl
  have val2_1 : s2.readVReg128 1#5 = s.mem.read128 (addr (q.src+(idx+16))) := by rfl
  have cpu2 : e.prog.evalInst (.stpSimd .Q128 0 1 (.Offset (r 7) 0)) s2 = s3 := by
    have ok : checkAddrSPAligned s2 (.Offset (argReg 7) 0) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc2,next2,
      perm2_0,perm2_16,Bool.and_self,SimdMemSize.bytes,val2_0,val2_1]
    rw [show s2.mem = m0 from rfl]
    rfl
  have p2 := one ha h2 (by cases site <;> decide)
    (op:=.stpSimd .Q128 0 1 (.Offset (r 7) 0)) (by cases site <;> rfl) rfl rfl cpu2
    [⟨true,addr ((region a site).dst + idx),16⟩, ⟨true,addr ((region a site).dst+(idx+16)),16⟩] (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc2,next2,SimdMemSize.bytes]
      rfl,rfl⟩)
  have h3 : Ready e (baseOf site+5) s3 :=
    ⟨forward (s:=(s2.setMem m32)) h2.pc,h.running,h.sp,⟨h2.vectors.1,h2.vectors.2⟩,h.saved,st32⟩
  let m48 := m32.write128 (addr (q.dst+(idx+32))) (s.mem.read128 (addr (q.src+(idx+32))))
  have pair32 := vector16 ha he v (idx:=idx) (n:=32) (by omega) (b:=s.mem) (c:=m32) st32 mv32
  have st48 : Stable e m48 := pair32.1
  have mv48 : Moved s.mem.read8 m48.read8 (q.src + idx) (q.dst + idx) 48 := pair32.2
  let m64 := m48.write128 (addr (q.dst+(idx+48))) (s.mem.read128 (addr (q.src+(idx+48))))
  have pair48 := vector16 ha he v (idx:=idx) (n:=48) (by omega) (b:=s.mem) (c:=m48) st48 mv48
  have st64 : Stable e m64 := pair48.1
  have mv64 : Moved s.mem.read8 m64.read8 (q.src + idx) (q.dst + idx) 64 := pair48.2
  let s4 := (s3.setMem m64).advancePC
  have loc3 : s3.readReg64 (argReg 7) + 32 = addr (q.dst+(idx+32)) := by
    change get s 7 + 32#64 = _
    rw [ptr.dst];exact plusAddr _ 32 _ (Nat.add_assoc ..)
  have next3 : addr (q.dst+(idx+32)) + 16#64 = addr (q.dst+(idx+48)) := plusAddr _ 16 _ (by omega)
  have perm3_32 : s3.mem.canWrite (addr (q.dst+(idx+32))) 16 = true := write16 ha h3 (v.destRange he (i:=idx+32) (n:=16) (by omega))
  have perm3_48 : s3.mem.canWrite (addr (q.dst+(idx+48))) 16 = true := write16 ha h3 (v.destRange he (i:=idx+48) (n:=16) (by omega))
  have val3_0 : s3.readVReg128 2#5 = s.mem.read128 (addr (q.src+(idx+32))) := by rfl
  have val3_1 : s3.readVReg128 3#5 = s.mem.read128 (addr (q.src+(idx+48))) := by rfl
  have cpu3 : e.prog.evalInst (.stpSimd .Q128 2 3 (.Offset (r 7) 32)) s3 = s4 := by
    have ok : checkAddrSPAligned s3 (.Offset (argReg 7) 32) = true := by
      simp [checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,argReg]
    dsimp only [Program.evalInst,execInstWithSvc,evalAddrMode,r]
    simp only [ok,Bool.not_true,Bool.false_eq_true,↓reduceIte,loc3,next3,
      perm3_32,perm3_48,Bool.and_self,SimdMemSize.bytes,val3_0,val3_1]
    rw [show s3.mem = m32 from rfl]
    rfl
  have p3 := one ha h3 (by cases site <;> decide)
    (op:=.stpSimd .Q128 2 3 (.Offset (r 7) 32)) (by cases site <;> rfl) rfl rfl cpu3
    [⟨true,addr ((region a site).dst+(idx+32)),16⟩, ⟨true,addr ((region a site).dst+(idx+48)),16⟩] (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,by
      simp only [dataAccesses,evalAddrMode,r,loc3,next3,SimdMemSize.bytes]
      rfl,rfl⟩)
  have h4 : Ready e (baseOf site+6) s4 :=
    ⟨forward (s:=(s3.setMem m64)) h3.pc,h.running,h.sp,⟨h3.vectors.1,h3.vectors.2⟩,h.saved,st64⟩
  exact ⟨s4,h4,p0.join (p1.join (p2.join p3)),mv64,fun _ => rfl⟩

end Lantern.Proofs.ARM64.StoreCopy
