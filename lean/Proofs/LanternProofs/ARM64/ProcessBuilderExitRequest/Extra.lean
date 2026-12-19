import LanternProofs.AddBuilderScan
import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Branches

namespace Lantern.Proofs.ARM64.ProcessBuilderExitRequest

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.ProcessBuilderExitRequest
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64



variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (first byte64 addrVal addrZero)
abbrev loadOne (dst base off : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) (addr off))
abbrev storeOne (src base off : Nat) : Instr :=
  .str .B8 (r src) (.Offset (r base) (addr off))

private theorem loadStep1 (p : Program) (s : State) (dst base off : Nat)
    (hc : s.mem.canRead (get s base + addr off) 1 = true) :
    p.evalInst (loadOne dst base off) s =
      (put s dst ((s.mem.read8 (get s base + addr off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + addr off) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

theorem readOne (ha : admitted e m a) (h : Ready e i s) (hi : i < 87)
    (d base off : Nat) (small : d < 18) (code : inst a i = loadOne d base off)
    (fit : Fits p 1) (read : ∀ q, Within p 1 q → Readable a q)
    (loc : get s base + addr off = addr p) (v : Nat) (val : readLE s.mem.read8 p 1 = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 1)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem := by
  have perm := h.stable.read (ha.2.readPerm _ (read _ (first fit)))
  refine register ha h hi code rfl rfl d small _ ?_ _ ?_
  · rw [loadStep1 _ _ _ _ _ (loc.symm ▸ perm),loc,byte64 s.mem.read8,val]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc,rfl⟩

private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega


abbrev shortField8 : Instr := .ldr .W32 .W32 false (r 8) (.Offset (r 8) 0)
private theorem loadLast8 (p : Program) (s : State)
    (hc : s.mem.canRead (get s 8 + addr 0) 4 = true) :
    p.evalInst (shortField8) s =
      (put s 8 ((s.mem.read32 (get s 8 + addr 0)).zeroExtend 64)).advancePC := by
  rw [show addr 0 = 0#64 from rfl,BitVec.add_zero] at hc
  change s.mem.canRead (s.readReg64 (.gpr 8#5)) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,shortField8,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,put,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  rfl


theorem readPart8 (ha : admitted e m a) (h : Ready e i s) (hi : i < 87)
    (code : inst a i = shortField8) (f : Input a p 4)
    (loc : get s 8 + addr 0 = addr p) (v : Nat) (val : readLE s.mem.read8 p 4 = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 4)] ∧ get t 8 = addr v ∧
      (∀ k, k < 31 → k ≠ 8 → get t k = get s k) ∧ t.mem = s.mem := by
  have data : (s.mem.read32 (addr p)).zeroExtend 64 = addr v := by
    apply BitVec.eq_of_toNat_eq
    unfold BitVec.zeroExtend
    rw [BitVec.toNat_setWidth,read32_toNat_eq_u32At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat]
    exact congrArg (· % 2^64) val
  have perm : s.mem.canRead (addr p) 4 = true := by
    apply canRead4_of_canRead1
    intro j hj
    rw [← BitVec.ofNat_add]
    exact h.stable.read (ha.2.readPerm _ (f.rd _ (AddBuilderToRegistry.atByte f.fit hj)))
  refine register ha h hi code rfl rfl 8 (by decide) _ ?_ _ ?_
  · rw [loadLast8 _ _ (loc.symm ▸ perm),loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩

abbrev shortField9 : Instr := .ldr .W32 .W32 false (r 9) (.Offset (r 9) 20)
private theorem loadLast9 (p : Program) (s : State)
    (hc : s.mem.canRead (get s 9 + addr 20) 4 = true) :
    p.evalInst (shortField9) s =
      (put s 9 ((s.mem.read32 (get s 9 + addr 20)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 9#5) + addr 20) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,shortField9,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,put,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  rfl


theorem readPart9 (ha : admitted e m a) (h : Ready e i s) (hi : i < 87)
    (code : inst a i = shortField9) (f : Input a p 4)
    (loc : get s 9 + addr 20 = addr p) (v : Nat) (val : readLE s.mem.read8 p 4 = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 4)] ∧ get t 9 = addr v ∧
      (∀ k, k < 31 → k ≠ 9 → get t k = get s k) ∧ t.mem = s.mem := by
  have data : (s.mem.read32 (addr p)).zeroExtend 64 = addr v := by
    apply BitVec.eq_of_toNat_eq
    unfold BitVec.zeroExtend
    rw [BitVec.toNat_setWidth,read32_toNat_eq_u32At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat]
    exact congrArg (· % 2^64) val
  have perm : s.mem.canRead (addr p) 4 = true := by
    apply canRead4_of_canRead1
    intro j hj
    rw [← BitVec.ofNat_add]
    exact h.stable.read (ha.2.readPerm _ (f.rd _ (AddBuilderToRegistry.atByte f.fit hj)))
  refine register ha h hi code rfl rfl 9 (by decide) _ ?_ _ ?_
  · rw [loadLast9 _ _ (loc.symm ▸ perm),loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩

private theorem addWithCarry64_false_sum (x y : BitVec 64) :
    (0#65 + (y.setWidth 65 + x.setWidth 65)).toNat = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hy65 : (y.setWidth 65).toNat = y.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : (y.setWidth 65 + x.setWidth 65).toNat = y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, show (0#65 : BitVec 65).toNat = 0 from rfl, hinner, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem addWithCarry64_false_c (x y : BitVec 64) :
    (AddWithCarry64 x y false).2.c = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  unfold AddWithCarry64; dsimp only
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).msb = decide (2 ^ 64 ≤ x.toNat + y.toNat)
  rw [BitVec.msb_eq_decide, addWithCarry64_false_sum]


theorem compare48 (ha : admitted e m a) (h : Ready e i s) (hi : i < 87)
    (code : inst a i = .addSubImm .W64 .SUBS .xzr (r 7) 48 false) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s 7) (~~~48) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s 7) (~~~48) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl rfl [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩


theorem compare20 (ha : admitted e m a) (h : Ready e i s) (hi : i < 87)
    (code : inst a i = .addSubImm .W64 .SUBS .xzr (r 7) 20 false) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i] ∧
      t.pstate = (AddWithCarry64 (get s 7) (~~~20) true).2 ∧
      t.mem = s.mem ∧ ∀ d, get t d = get s d := by
  let v := s.setPState (AddWithCarry64 (get s 7) (~~~20) true).2
  refine ⟨v.advancePC,⟨?_,h.running,h.sp,h.saved,h.stable⟩,
    one ha h hi code rfl rfl rfl [] ?_,rfl,rfl,fun _ => rfl⟩
  · exact forward (s := v) h.pc
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩



end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
