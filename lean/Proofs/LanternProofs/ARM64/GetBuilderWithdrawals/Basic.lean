import LanternProofs.GetBuilderWithdrawals
import LanternProofs.ARM64.GetBuilderWithdrawals.Frame

namespace Lantern.Proofs.ARM64.GetBuilderWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuilderWithdrawals hiding field
open Lantern.Proofs.GetBuilderWithdrawals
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

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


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


abbrev shortField : Instr := .ldr .W32 .W32 false (r 4) (.Offset (r 0) 16)
private theorem loadLast (p : Program) (s : State)
    (hc : s.mem.canRead (get s 0 + addr 16) 4 = true) :
    p.evalInst (shortField) s =
      (put s 4 ((s.mem.read32 (get s 0 + addr 16)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + addr 16) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,shortField,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,put,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  rfl


theorem readPart (ha : admitted e m a) (h : Ready e i s) (hi : i < 51)
    (code : inst a i = shortField) (f : Input a p 4)
    (loc : get s 0 + addr 16 = addr p) (v : Nat) (val : readLE s.mem.read8 p 4 = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 4)] ∧ get t 4 = addr v ∧
      (∀ k, k < 31 → k ≠ 4 → get t k = get s k) ∧ t.mem = s.mem := by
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
  refine register ha h hi code rfl rfl 4 (by decide) _ ?_ _ ?_
  · rw [loadLast _ _ (loc.symm ▸ perm),loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩

end Lantern.Proofs.ARM64.GetBuilderWithdrawals
