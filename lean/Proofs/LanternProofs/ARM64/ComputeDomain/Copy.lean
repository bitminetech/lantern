import LanternProofs.ARM64.SeenIndex.Store
import LanternProofs.ARM64.ComputeDomain.Steps

namespace Lantern.ARM64.ComputeDomain

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem perm_write32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write32, perm_write8]

private theorem isLazyFree_write32_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write32]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))


private theorem load4 (prog : Program) (s : State) (d b off : Nat)
    (hc : s.mem.canRead (get s b + addr off) 4 = true) :
    prog.evalInst (short d b off) s =
      (put s d ((s.mem.read32 (get s b + addr off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 b)) + addr off) 4 = true at hc
  simp [Program.evalInst,short,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]; rfl

private theorem store4 (prog : Program) (s : State) (d off : Nat)
    (hc : s.mem.canWrite (get s 10 + addr off) 4 = true) :
    prog.evalInst (put32 d off) s =
      (s.setMem (s.mem.write32 (get s 10 + addr off) ((get s d).setWidth 32))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 10)) + addr off) 4 = true at hc
  simp [Program.evalInst,put32,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc]; rfl

private theorem store8 (prog : Program) (s : State) (off : Nat)
    (hc : s.mem.canWrite (get s 10 + addr off) 8 = true) :
    prog.evalInst (unscaled off) s =
      (s.setMem (s.mem.write64 (get s 10 + addr off) (get s 12))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 10)) + addr off) 8 = true at hc
  simp [Program.evalInst,unscaled,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc]; rfl

theorem output (he : Entry m a) (hi : k+n ≤ 32) :
    Fits (a.out+k) n ∧ ∀ q, Within (a.out+k) n q → Writable a q := by
  have := he.outFit
  unfold Fits at *
  exact ⟨by omega,fun q hq => .inr (by unfold Within at *;omega)⟩


theorem copy4 (he : Entry m a) (ha : admitted e m a) (h : Ready e i s)
    (hi : i+1 < 24) (d : Nat) (hd : d = 11 ∨ d = 12) (b : Nat) (off : Nat) (p k : Nat)
    (c1 : ops[i]! = short d b off) (c2 : ops[i+1]! = put32 d k)
    (src : get s b + addr off = addr p) (fit : Fits p 4)
    (can : ∀ q, Within p 4 q → e.state.mem.canRead q 1 = true)
    (dest : get s 10 = addr a.out) (lim : k+4 ≤ 32) :
    ∃ t, Ready e (i+2) t ∧ Segment e s t [ev e i (rd p 4),ev e (i+1) (wr (a.out+k) 4)] ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+k) 4 (readLE s.mem.read8 p 4) ∧
      get t 10 = addr a.out ∧ (d ≠ 11 → get t 11 = get s 11) := by
  have perm : s.mem.canRead (get s b + addr off) 4 = true := by
    rw [src]
    exact SeenFindKey.canRead4_of_canRead1 _ _ (fun _ hj =>
      h.stable.read (can _ (ForkDataRoot.byteIn fit hj)))
  let val := readLE s.mem.read8 p 4
  have small : val < 2^32 := GetMaxPayloadGasLimit.readLE_lt _ _ _
  have cpu : e.prog.evalInst (short d b off) s = (put s d (addr val)).advancePC := by

    rw [load4 _ _ _ _ _ perm,src]
    have eq : (s.mem.read32 (addr p)).zeroExtend 64 = addr val := by
      change _ = addr (u32At s.mem.read8 p)
      rw [← SeenFindKey.read32_toNat_eq_u32At s.mem _ (fun _ => rfl)]
      apply BitVec.eq_of_toNat_eq
      simp [addr]
    rw [eq]
  obtain ⟨u,hu,x,v,other,mem⟩ := register ha h (by omega) c1 rfl rfl d (by omega)
    _ cpu _ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 4]) src,rfl⟩)
  have out := (other 10 (by decide) (by omega)).trans dest
  have loc : get u 10 + addr k = addr (a.out+k) := by rw [out,← BitVec.ofNat_add]
  obtain ⟨hf,ok⟩ := output (k := k) (n := 4) he lim
  have pw : u.mem.canWrite (get u 10 + addr k) 4 = true := by
    rw [loc]
    exact SeenIndex.canWrite4_of_canWrite1 _ _ (fun _ hj =>
      hu.stable.write (ha.2.writePerm _ (ok _ (ForkDataRoot.byteIn hf hj))).2)
  let post := u.mem.write32 (addr (a.out+k)) ((addr val).setWidth 32)
  let t := (u.setMem post).advancePC
  have storeEq : e.prog.evalInst (put32 d k) u = t := by
    rw [store4 _ _ _ _ pw,v,loc]
  have wrote : Wrote u.mem.read8 post.read8 (a.out+k) 4 val := by

    have z := SeenIndex.indexWrite u.mem _ val hf small
    exact ⟨z.value,z.frame⟩
  have stable : Stable e post :=
    ⟨fun q im => (wrote.frame _ (fun w => ha.2.dataApart q (ok q w) im)).trans (hu.stable.unchanged q im),
      fun q => (perm_write32 u.mem _ q _).trans (hu.stable.perm q),
      fun q z => isLazyFree_write32_false u.mem _ q _ (hu.stable.lazy q z)⟩
  have y := one ha hu hi c2 rfl rfl storeEq _ (Event.mk.injEq .. |>.mpr
    ⟨hu.pc,hu.sp,congrArg (fun q => [DataAccess.mk true q 4]) loc,rfl⟩)
  refine ⟨t,⟨forward (s := u.setMem post) hu.pc,hu.running,hu.sp,hu.fp,hu.saved,stable⟩,
    x.join y,?_,out,fun ne => other 11 (by decide) (Ne.symm ne)⟩
  change Wrote s.mem.read8 post.read8 (a.out+k) 4 val
  rw [mem] at wrote
  exact wrote

theorem copy8 (he : Entry m a) (ha : admitted e m a) (h : Ready e i s)
    (hi : i+1 < 24) (b : Nat) (off : Nat) (p k : Nat)
    (c1 : ops[i]! = field 12 b (addr off)) (c2 : ops[i+1]! = unscaled k)
    (src : get s b + addr off = addr p) (fit : Fits p 8)
    (can : ∀ q, Within p 8 q → e.state.mem.canRead q 1 = true)
    (dest : get s 10 = addr a.out) (lim : k+8 ≤ 32) :
    ∃ t, Ready e (i+2) t ∧ Segment e s t [ev e i (rd p 8),ev e (i+1) (wr (a.out+k) 8)] ∧
      Wrote s.mem.read8 t.mem.read8 (a.out+k) 8 (readLE s.mem.read8 p 8) ∧
      get t 10 = addr a.out ∧ (12 ≠ 11 → get t 11 = get s 11) := by
  have perm : s.mem.canRead (get s b + addr off) 8 = true := by
    rw [src]
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      h.stable.read (can _ (ForkDataRoot.byteIn fit hj)))
  let val := readLE s.mem.read8 p 8
  have small : val < 2^64 := GetMaxPayloadGasLimit.readLE_lt _ _ _
  have cpu : e.prog.evalInst (field 12 b (addr off)) s = (put s 12 (addr val)).advancePC := by

    rw [loadField _ _ _ _ _ perm,src,readWord (x := addr val) (by exact (Nat.mod_eq_of_lt small).symm)]
  obtain ⟨u,hu,x,v,other,mem⟩ := register ha h (by omega) c1 rfl rfl 12 (by omega)
    _ cpu _ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) src,rfl⟩)
  have out := (other 10 (by decide) (by omega)).trans dest
  have loc : get u 10 + addr k = addr (a.out+k) := by rw [out,← BitVec.ofNat_add]
  obtain ⟨hf,ok⟩ := output (k := k) (n := 8) he lim
  have pw : u.mem.canWrite (get u 10 + addr k) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj =>
      hu.stable.write (ha.2.writePerm _ (ok _ (ForkDataRoot.byteIn hf hj))).2)
  let post := u.mem.write64 (addr (a.out+k)) (addr val)
  let t := (u.setMem post).advancePC
  have storeEq : e.prog.evalInst (unscaled k) u = t := by
    rw [store8 _ _ _ pw,v,loc]
  have wrote : Wrote u.mem.read8 post.read8 (a.out+k) 8 val := by

    exact ⟨(readLE_write64 _ _ _ hf).trans (Nat.mod_eq_of_lt small),read8_write64_outside _ _ hf _⟩
  have stable : Stable e post := stableWrite hu.stable hf (fun q w => ha.2.dataApart q (ok q w)) _
  have y := one ha hu hi c2 rfl rfl storeEq _ (Event.mk.injEq .. |>.mpr
    ⟨hu.pc,hu.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
  refine ⟨t,⟨forward (s := u.setMem post) hu.pc,hu.running,hu.sp,hu.fp,hu.saved,stable⟩,
    x.join y,?_,out,fun ne => other 11 (by decide) (Ne.symm ne)⟩
  change Wrote s.mem.read8 post.read8 (a.out+k) 8 val
  rw [mem] at wrote
  exact wrote

end Lantern.ARM64.ComputeDomain
