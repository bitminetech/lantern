import LanternProofs.BuilderSweepArithmetic
import LanternProofs.GetBuildersSweepWithdrawals
import LanternProofs.ARM64.GetBuildersSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetBuildersSweepWithdrawals
open Lantern.Proofs.GetBuildersSweepWithdrawals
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


open Lantern.Reference.GetBuilderWithdrawals (listBytes maxCount)
open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.GetIndexForNewBuilder (buildersOffset u64At_lt)
open EthLib.Consensus (Withdrawal)
variable {ws : Array Withdrawal} {next : UInt64} {sum : UInt64} {j : Nat}

def prepLog (e : Env) (a : Args) : List Event := [
    ev e 14,
    ev e 15,
    ev e 16,
    ev e 17 (rd (field a+16) 8),
    ev e 18 (rd (field a+8) 8),
    ev e 19,
    ev e 20 (rd (a.state+48) 8),
    ev e 21]


theorem runPrep (ha : admitted e m a) (he : Entry m a)
    (pub : Published m a s.mem.read8 ws next k) (small : ws.size ≤ limit a)
    (h : Ready e 14 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used)) :
    ∃ t, Ready e 22 t ∧
      Segment e s t (prepLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) ∧
      get t 9 = addr (field a) ∧
      get t 10 = addr (a.builders) ∧
      get t 12 = addr (maximum a) ∧
      get t 13 = addr (epoch a) ∧
      get t 5 = addr (a.start) := by
  let s14 := s
  have h14 : Ready e 14 s14 := h
  have b14 : s14.mem.read8 = s.mem.read8 := rfl
  have hk := pub.done.1
  have read := frame pub small
  have cpu14 : e.prog.evalInst (movZ 9 (if a.preset = .mainnet then 0xc4f8 else 10616)) s14 = (put s14 9 (addr (if a.preset = .mainnet then 0xc4f8 else 10616))).advancePC := by
    rw [movZStep];cases a.preset <;> rfl
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := register ha h14 (by decide)
    (op:=movZ 9 (if a.preset = .mainnet then 0xc4f8 else 10616)) rfl rfl rfl 9 (by decide) _ cpu14 [] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14]
  have cpu15 : e.prog.evalInst (.moveWide .W64 .MOVK (r 9) (if a.preset = .mainnet then 41 else 0) 16) s15 = (put s15 9 (addr (buildersOffset a.preset))).advancePC := by
    change (put s15 9 ((get s15 9 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x14];cases a.preset <;> rfl
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=.moveWide .W64 .MOVK (r 9) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 9 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15];exact b15
  have cpu16 : e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0) s16 = (put s16 9 (addr (field a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 9) (r 0) (r 9)) s16 = _
    rw [addRegStep,r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),g0,x15]
    exact congrArg (fun w => (put s16 9 w).advancePC) ((BitVec.ofNat_add (a.state) (buildersOffset a.preset)).symm)
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.addSubShift .W64 .ADD (r 9) (r 0) (r 9) .LSL 0) rfl rfl rfl 9 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := readAt ha h17 (by decide) 5 9 16 (by decide) rfl
    (inRead ha h17 (fieldSpan he (off:=16) (by decide) (by decide)).fit (fieldSpan he (off:=16) (by decide) (by decide)).rd)
    (by rw [x16];exact (BitVec.ofNat_add (field a) 16).symm) (a.start) (by rw [b17];exact (read.read he (fieldSpan he (off:=16) (by decide) (by decide)).toInput).trans he.cursor)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  obtain ⟨s19,h19,p18,x18,r18,m18⟩ := readAt ha h18 (by decide) 10 9 8 (by decide) rfl
    (inRead ha h18 (fieldSpan he (off:=8) (by decide) (by decide)).fit (fieldSpan he (off:=8) (by decide) (by decide)).rd)
    (by rw [r17 9 (by decide) (by decide),x16];exact (BitVec.ofNat_add (field a) 8).symm) (a.builders) (by rw [b18];exact (read.read he (fieldSpan he (off:=8) (by decide) (by decide)).toInput).trans he.length)
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  have cpu19 : e.prog.evalInst (movZ 12 (if a.preset = .mainnet then 0x4000 else 16)) s19 = (put s19 12 (addr (maximum a))).advancePC := by
    rw [movZStep];unfold maximum;cases a.preset <;> rfl
  obtain ⟨s20,h20,p19,x19,r19,m19⟩ := register ha h19 (by decide)
    (op:=movZ 12 (if a.preset = .mainnet then 0x4000 else 16)) rfl rfl rfl 12 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  obtain ⟨s21,h21,p20,x20,r20,m20⟩ := readAt ha h20 (by decide) 13 0 48 (by decide) rfl
    (inRead ha h20 (slotSpan he).fit (slotSpan he).rd)
    (by rw [r19 0 (by decide) (by decide),r18 0 (by decide) (by decide),r17 0 (by decide) (by decide),r16 0 (by decide) (by decide),r15 0 (by decide) (by decide),r14 0 (by decide) (by decide),g0];exact (BitVec.ofNat_add (a.state) 48).symm) (a.slot) (by rw [b20];exact (read.read he (slotSpan he).toInput).trans he.clock)
  have b21 : s21.mem.read8 = s.mem.read8 := by rw [m20];exact b20
  have cpu21 : e.prog.evalInst (.bitfield .W64 .UBFM (r 13) (r 13) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s21 = (put s21 13 (addr (epoch a))).advancePC := by
    rw [shiftSlot,x20,clockShift he]
  obtain ⟨s22,h22,p21,x21,r21,m21⟩ := register ha h21 (by decide)
    (op:=.bitfield .W64 .UBFM (r 13) (r 13) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 13 (by decide) _ cpu21 [] (Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩)
  have b22 : s22.mem.read8 = s.mem.read8 := by rw [m21];exact b21
  exact ⟨_,
    h22,
    (((((((p14.join p15).join p16).join p17).join p18).join p19).join p20).join p21),
    b22,
    (by rw [r21 0 (by decide) (by decide), r20 0 (by decide) (by decide), r19 0 (by decide) (by decide), r18 0 (by decide) (by decide), r17 0 (by decide) (by decide), r16 0 (by decide) (by decide), r15 0 (by decide) (by decide), r14 0 (by decide) (by decide), g0]),
    (by rw [r21 2 (by decide) (by decide), r20 2 (by decide) (by decide), r19 2 (by decide) (by decide), r18 2 (by decide) (by decide), r17 2 (by decide) (by decide), r16 2 (by decide) (by decide), r15 2 (by decide) (by decide), r14 2 (by decide) (by decide), g2]),
    (by rw [r21 4 (by decide) (by decide), r20 4 (by decide) (by decide), r19 4 (by decide) (by decide), r18 4 (by decide) (by decide), r17 4 (by decide) (by decide), r16 4 (by decide) (by decide), r15 4 (by decide) (by decide), r14 4 (by decide) (by decide), g4]),
    (by rw [r21 11 (by decide) (by decide), r20 11 (by decide) (by decide), r19 11 (by decide) (by decide), r18 11 (by decide) (by decide), r17 11 (by decide) (by decide), r16 11 (by decide) (by decide), r15 11 (by decide) (by decide), r14 11 (by decide) (by decide), g11]),
    (by rw [r21 9 (by decide) (by decide), r20 9 (by decide) (by decide), r19 9 (by decide) (by decide), r18 9 (by decide) (by decide), r17 9 (by decide) (by decide), x16]),
    (by rw [r21 10 (by decide) (by decide), r20 10 (by decide) (by decide), r19 10 (by decide) (by decide), x18]),
    (by rw [r21 12 (by decide) (by decide), r20 12 (by decide) (by decide), x19]),
    x21,
    (by rw [r21 5 (by decide) (by decide), r20 5 (by decide) (by decide), r19 5 (by decide) (by decide), r18 5 (by decide) (by decide), x17])⟩

end Lantern.Proofs.ARM64.GetBuildersSweepWithdrawals
