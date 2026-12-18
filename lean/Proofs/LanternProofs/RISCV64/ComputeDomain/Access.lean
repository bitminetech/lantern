import LanternProofs.RISCV64.ComputeDomain.Memory

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
open Lantern.Reference.ForkDataRoot (Wrote)
open ForkDataRoot (Put)

theorem save (ha : admitted e m a)
    (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 < 128) (lt : 0 < i)
    (d : Reg) (off : BitVec 12) (wide : isRVC (half i) = false) (dec : Dec32 u i (publish d 2 off))
    (j : Nat) (hi : j+8 ≤ 64) (al : j%8 = 0) (ptr : s.reg 2 + off.signExtend 64 = addr (low e+j)) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i true (low e+j) 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem (low e+j) 8 (s.reg d).toNat := by
  have fit := localFit ha hi
  have can (q : Addr) (z : Within (low e+j) 8 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.stackPerm q (localByte ha hi z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) (by have := lowAligned ha;omega) ptr
  have rt : Retired u s (publish d 2 off) :=
    lantern_validator_room.retire_store_8 u s h.agree h.board 4 d 2 off win align
  let b := store64Mem s.mem (addr (low e+j)) (s.reg d)
  have eq : effect s (publish d 2 off) = {cpuAdvance s 4 with mem := b} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 2 + off.signExtend 64) (s.reg d)} = _
    rw [ptr]
  apply putWord ha h even lim lt _ wide dec rt rfl eq (fun q z => (ha.2.stackApart q (localByte ha hi z)).1) _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) ptr,rfl⟩
  · exact ⟨u64At_store64Mem _ _ _ fit,store64Mem_outside _ _ _ fit⟩

theorem store4 (he : Entry m a) (ha : admitted e m a)
    (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 < 128) (lt : 0 < i)
    (off : BitVec 12) (wide : isRVC (half i) = false) (dec : Dec32 u i (sw off))
    (j : Nat) (hi : j+4 ≤ 32) (al : j%4 = 0) (ptr : s.reg 6 + off.signExtend 64 = addr (a.out+j))
    (k : Nat) (small : k < 2^32) (val : s.reg 7 = addr k) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i true (a.out+j) 4] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem (a.out+j) 4 k := by
  have fit : Fits (a.out+j) 4 := by have := he.outFit;unfold Fits at *;omega
  have out (q : Addr) (z : Within (a.out+j) 4 q) : Writable a q := .inr (by unfold Within at *;omega)
  have can (q : Addr) (z : Within (a.out+j) 4 q) : ramWindowPred q 1 = true := by
    rw [← ha.1.read];exact (ha.2.writePerm q (out q z)).1
  obtain ⟨win,align,_⟩ := span fit can (by decide) (by have := he.outAlign;omega) ptr
  have rt : Retired u s (sw off) := SeenIndex.retire_store_4 u s h.agree h.board 4 7 6 off win align
  let b := store32Mem s.mem (addr (a.out+j)) ((addr k).setWidth 32)
  have eq : effect s (sw off) = {cpuAdvance s 4 with mem := b} := by
    change {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg 6 + off.signExtend 64) ((s.reg 7).setWidth 32)} = _
    rw [ptr,val]
  apply putWord ha h even lim lt _ wide dec rt rfl eq (fun q z => ha.2.dataApart q (out q z)) _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 4]) ptr,rfl⟩
  · have wr := SeenIndex.indexWrite s.mem (a.out+j) k fit small
    exact ⟨wr.value,wr.frame⟩

theorem load4 (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 < 128) (lt : 0 < i)
     (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (lwu 7 rs imm))
    (p : Nat) (fit : Fits p 4) (al : p%4 = 0) (can : ∀ q, Within p 4 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 4] ∧
      Put s t 7 (addr (readLE s.mem p 4)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (lwu 7 rs imm) :=
    lantern_node_aggregate.retire_load_4 u s h.agree h.board 4 rs 7 imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl 7 (by decide) _ _
  · rw [ite_eq_right (by decide)];exact keepSP lt lim
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 4]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) 7 ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64) = _
    rw [ptr]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat s.mem p fit,BitVec.toNat_ofNat]
    rfl

theorem load8 (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 < 128) (lt : 0 < i)
    (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half i) = false) (dec : Dec32 u i (readAt d rs imm))
    (p : Nat) (fit : Fits p 8) (al : p%8 = 0) (can : ∀ q, Within p 8 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 8] ∧
      Put s t d (addr (readLE s.mem p 8)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (readAt d rs imm) :=
    lantern_node_aggregate.retire_load_8 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];exact keepSP lt lim
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d (read64Mem s.mem (s.reg rs + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit];rfl

end Lantern.Proofs.RISCV64.ComputeDomain
