import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open ForkDataRoot (Put)
theorem load4 (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 236)
     (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (lwu d rs imm))
    (p : Nat) (fit : Fits p 4) (al : p%4 = 0) (can : ∀ q, Within p 4 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 4] ∧
      Put s t d (addr (readLE s.mem p 4)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (lwu d rs imm) :=
    lantern_node_aggregate.retire_load_4 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 4]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat s.mem p fit,BitVec.toNat_ofNat]
    rfl

open Lantern.Reference.ForkDataRoot (Wrote)
variable {x : Nat}
theorem storeOutput (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 236)
    (d base : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (sd d base off))
    (fit : Fits p 8) (al : p%8 = 0) (ptr : s.reg base + off.signExtend 64 = addr p)
    (out : ∀ q, Within p 8 q → Writable a q)
    (val : s.reg d = addr x) (bound : x < 2^64) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 8 x := by
  have can (q : Addr) (z : Within p 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (out q z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (sd d base off) :=
    lantern_validator_room.retire_store_8 _ _ h.agree h.board 4 d base off win align
  let c := store64Mem s.mem (addr p) (s.reg d)
  have eq : effect s (sd d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  have wr : Wrote s.mem c p 8 x := by
    have value : (s.reg d).toNat = x := by rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact ⟨(u64At_store64Mem _ _ _ fit).trans value,store64Mem_outside _ _ _ fit⟩
  obtain ⟨v,t,ht,path,regs,w⟩ := putWord ha h even lim _
    wide dec rt rfl eq (fun q hq => ha.2.dataApart q (out q hq)) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩)

  exact ⟨v,t,ht,path,regs,w⟩

theorem run_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (d : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d ((imm ++ 0#12).signExtend 64)) := by
  dsimp only [executeSupported, executeScalar, Option.getD, execute_UTYPE, sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]
  simp only [↓run_bind, ↓run_pure, run_writeGpr]


theorem load1 (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 236)
     (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (getByte d rs imm))
    (p : Nat) (fit : Fits p 1) (can : ∀ q, Within p 1 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 1] ∧
      Put s t d (addr (readLE s.mem p 1)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) (Nat.mod_one p) ptr
  have rt : Retired u s (getByte d rs imm) :=
    lantern_rlp_uint256.retire_load_1 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 1]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr,byte64]

theorem publishByte (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 236)
    (d base : Reg) (off : BitVec 12) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (putByte d base off))
    (fit : Fits p 1) (ptr : s.reg base + off.signExtend 64 = addr p)
    (out : ∀ q, Within p 1 q → Writable a q)
    (val : s.reg d = addr x) (bound : x < 256) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 1] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 1 x := by
  have can (q : Addr) (z : Within p 1 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (out q z)).1
  obtain ⟨win,_,_⟩ := span fit can (by decide) (Nat.mod_one p) ptr
  have rt : Retired u s (putByte d base off) :=
    lantern_rlp_uint256.retireByte u s h.agree h.board base d off win
  let c := writeMem1 s.mem (addr p) ((s.reg d).setWidth 8)
  have eq : effect s (putByte d base off) = {cpuAdvance s 4 with mem := c} := by
    change {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg base + off.signExtend 64) ((s.reg d).setWidth 8)} = _
    rw [ptr]
  have wr : Wrote s.mem c p 1 x := by
    exact ⟨written bound (by simp [c,writeMem1,val]),fun q nq => by simp [c,writeMem1,diff fit nq]⟩
  obtain ⟨v,t,ht,path,regs,w⟩ := putWord ha h even lim _
    wide dec rt rfl eq (fun q hq => ha.2.dataApart q (out q hq)) wr
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 1]) ptr,rfl⟩)

  exact ⟨v,t,ht,path,regs,w⟩



theorem retireShift (m : SailMachine) (s : CPU) (h : StateAgrees ramWindowPred m s) (b : ScalarBoard m) :
    Retired m s (alu 5 5 13 .SRL) :=
  lantern_validator_room.retireGpr h b 4 _ 5 _ (exec_RTYPE _ s (h.regs.next _) 13 5 5 .SRL)

theorem retireMask (m : SailMachine) (s : CPU) (h : StateAgrees ramWindowPred m s) (b : ScalarBoard m) :
    Retired m s (.Make_instruction_I (.ITYPE (1,.Regidx 5,.Regidx 5,.ANDI))) :=
  lantern_validator_room.retireGpr h b 4 _ 5 _ (exec_ITYPE _ s (h.regs.next _) 1 5 5 .ANDI)

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
