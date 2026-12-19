import LanternProofs.JustificationSpans
import LanternProofs.ARM64.WeighJustificationAndFinalization.CpuLemmas

namespace Lantern.Proofs.ARM64.WeighJustificationAndFinalization

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.WeighJustificationAndFinalization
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



open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def thresholdLog (e : Env) (a : Args) : List Event := [
    ev e 9 (rd (a.state+48) 8),
    ev e 10,
    ev e 11,
    ev e 12,
    ev e 13,
    ev e 14 (rd (cell a 0) 8),
    ev e 15,
    ev e 16,
    ev e 17,
    ev e 18,
    ev e 19]


theorem runThreshold (ha : admitted e m a) (he : Entry m a)
    (ok : (a.left.toNat+a.left.toNat)+a.left.toNat < 2^64 ∧ (a.total.toNat+a.total.toNat) < 2^64)
    (orig : s.mem.read8 = m)
    (h : Ready e 9 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr ((a.total.toNat+a.total.toNat)))
    (g3 : get s 3 = addr (a.currPtr))
    (g4 : get s 4 = addr (a.out))
    (g8 : get s 8 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ t, Ready e (if (a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat) then 34 else 20) t ∧
      Segment e s t (thresholdLog e a) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr ((a.total.toNat+a.total.toNat)) ∧
      get t 2 = addr (0) ∧
      get t 3 = addr (a.currPtr) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (current a) ∧
      get t 6 = addr (shifted a) ∧
      get t 7 = addr (header a) := by
  let s9 := s
  have h9 : Ready e 9 s9 := h
  have b9 : s9.mem.read8 = s.mem.read8 := rfl
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 5 0 48 (by decide) rfl
    (inRead ha h9 (slotSpan he).fit (slotSpan he).rd)
    (by rw [g0];apply plusAddr (y:=48);omega) (a.slot.toNat) (by rw [b9,orig];exact he.slot)
  have b10 : s10.mem.read8 = s.mem.read8 := by rw [m9]
  have cpu10 : e.prog.evalInst (.bitfield .W64 .UBFM (r 5) (r 5) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s10 = (put s10 5 (addr (current a))).advancePC := by
    rw [shiftSlot,x9,slotShift]
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide)
    (op:=.bitfield .W64 .UBFM (r 5) (r 5) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 5 (by decide) _ cpu10 [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  have b11 : s11.mem.read8 = s.mem.read8 := by rw [m10];exact b10
  have cpu11 : e.prog.evalInst (movZ 7 (if a.preset = .mainnet then 360 else 7016)) s11 = (put s11 7 (addr ((offset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=movZ 7 (if a.preset = .mainnet then 360 else 7016)) rfl rfl rfl 7 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 : s12.mem.read8 = s.mem.read8 := by rw [m11];exact b11
  have cpu12 : e.prog.evalInst (.moveWide .W64 .MOVK (r 7) (if a.preset = .mainnet then 41 else 0) 16) s12 = (put s12 7 (addr (offset a.preset))).advancePC := by
    change (put s12 7 ((get s12 7 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x11];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := register ha h12 (by decide)
    (op:=.moveWide .W64 .MOVK (r 7) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 7 (by decide) _ cpu12 [] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have b13 : s13.mem.read8 = s.mem.read8 := by rw [m12];exact b12
  have cpu13 : e.prog.evalInst (.addSubShift .W64 .ADD (r 7) (r 7) (r 0) .LSL 0) s13 = (put s13 7 (addr (header a))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 7) (r 7) (r 0)) s13 = _
    rw [addRegStep,x12,r12 0 (by decide) (by decide),r11 0 (by decide) (by decide),r10 0 (by decide) (by decide),r9 0 (by decide) (by decide),g0]
    exact congrArg (fun w => (put s13 7 w).advancePC) (plusAddr (offset a.preset) (a.state) (header a) (by unfold header;omega))
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := register ha h13 (by decide)
    (op:=.addSubShift .W64 .ADD (r 7) (r 7) (r 0) .LSL 0) rfl rfl rfl 7 (by decide) _ cpu13 [] (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
  have b14 : s14.mem.read8 = s.mem.read8 := by rw [m13];exact b13
  obtain ⟨s15,h15,p14,x14,r14,m14⟩ := readAt ha h14 (by decide) 6 7 0 (by decide) rfl
    (inRead ha h14 (cellSpan he 0 (by decide)).fit (cellSpan he 0 (by decide)).rd)
    (by rw [x13];apply plusAddr (y:=0);unfold cell;omega) ((a.words 0).toNat) (by rw [b14,orig];exact he.words 0 (by decide))
  have b15 : s15.mem.read8 = s.mem.read8 := by rw [m14];exact b14
  have cpu15 : e.prog.evalInst (.bitfield .W64 .UBFM (r 6) (r 6) 63 62) s15 = (put s15 6 (addr ((a.words 0).toNat*2))).advancePC := by
    change (put s15 6 (get s15 6 <<< (1:Nat))).advancePC = _
    rw [x14,leftShift]
  obtain ⟨s16,h16,p15,x15,r15,m15⟩ := register ha h15 (by decide)
    (op:=.bitfield .W64 .UBFM (r 6) (r 6) 63 62) rfl rfl rfl 6 (by decide) _ cpu15 [] (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have b16 : s16.mem.read8 = s.mem.read8 := by rw [m15];exact b15
  have cpu16 : e.prog.evalInst (.logicalImm .W64 .AND (r 6) (r 6) 0xe) s16 = (put s16 6 (addr (shifted a))).advancePC := by
    have mv : e.prog.evalInst (.logicalImm .W64 .AND (r 6) (r 6) 0xe) s16 =
        (put s16 6 (get s16 6 &&& addr (14))).advancePC := by
      rfl
    rw [mv,x15]
    exact congrArg (fun w => (put s16 6 w).advancePC) (andAddr ((a.words 0).toNat*2) 14)
  obtain ⟨s17,h17,p16,x16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.logicalImm .W64 .AND (r 6) (r 6) 0xe) rfl rfl rfl 6 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have b17 : s17.mem.read8 = s.mem.read8 := by rw [m16];exact b16
  have cpu17 : e.prog.evalInst (movZ 2 0x0) s17 = (put s17 2 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s18,h18,p17,x17,r17,m17⟩ := register ha h17 (by decide)
    (op:=movZ 2 0x0) rfl rfl rfl 2 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  have b18 : s18.mem.read8 = s.mem.read8 := by rw [m17];exact b17
  obtain ⟨s19,h19,p18,flags18,m18,r18⟩ := compareStep ha h18 (by decide) 8 1 rfl
  have b19 : s19.mem.read8 = s.mem.read8 := by rw [m18];exact b18
  obtain ⟨s20,h20,p19,m19,r19⟩ := branch ha h19 (by decide) (j:=34) .CC 60
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl ((a.left.toNat+a.left.toNat)+a.left.toNat < (a.total.toNat+a.total.toNat))
    (by rw [flags18,subZero,r17 8 (by decide) (by decide),r16 8 (by decide) (by decide),r15 8 (by decide) (by decide),r14 8 (by decide) (by decide),r13 8 (by decide) (by decide),r12 8 (by decide) (by decide),r11 8 (by decide) (by decide),r10 8 (by decide) (by decide),r9 8 (by decide) (by decide),g8,r17 1 (by decide) (by decide),r16 1 (by decide) (by decide),r15 1 (by decide) (by decide),r14 1 (by decide) (by decide),r13 1 (by decide) (by decide),r12 1 (by decide) (by decide),r11 1 (by decide) (by decide),r10 1 (by decide) (by decide),r9 1 (by decide) (by decide),g1,addrVal ok.1,addrVal ok.2])
  have b20 : s20.mem.read8 = s.mem.read8 := by rw [m19];exact b19
  exact ⟨_,
    h20,
    ((((((((((p9.join p10).join p11).join p12).join p13).join p14).join p15).join p16).join p17).join p18).join p19),
    b20,
    (by rw [r19 0, r18 0, r17 0 (by decide) (by decide), r16 0 (by decide) (by decide), r15 0 (by decide) (by decide), r14 0 (by decide) (by decide), r13 0 (by decide) (by decide), r12 0 (by decide) (by decide), r11 0 (by decide) (by decide), r10 0 (by decide) (by decide), r9 0 (by decide) (by decide), g0]),
    (by rw [r19 1, r18 1, r17 1 (by decide) (by decide), r16 1 (by decide) (by decide), r15 1 (by decide) (by decide), r14 1 (by decide) (by decide), r13 1 (by decide) (by decide), r12 1 (by decide) (by decide), r11 1 (by decide) (by decide), r10 1 (by decide) (by decide), r9 1 (by decide) (by decide), g1]),
    (by rw [r19 2, r18 2, x17]),
    (by rw [r19 3, r18 3, r17 3 (by decide) (by decide), r16 3 (by decide) (by decide), r15 3 (by decide) (by decide), r14 3 (by decide) (by decide), r13 3 (by decide) (by decide), r12 3 (by decide) (by decide), r11 3 (by decide) (by decide), r10 3 (by decide) (by decide), r9 3 (by decide) (by decide), g3]),
    (by rw [r19 4, r18 4, r17 4 (by decide) (by decide), r16 4 (by decide) (by decide), r15 4 (by decide) (by decide), r14 4 (by decide) (by decide), r13 4 (by decide) (by decide), r12 4 (by decide) (by decide), r11 4 (by decide) (by decide), r10 4 (by decide) (by decide), r9 4 (by decide) (by decide), g4]),
    (by rw [r19 5, r18 5, r17 5 (by decide) (by decide), r16 5 (by decide) (by decide), r15 5 (by decide) (by decide), r14 5 (by decide) (by decide), r13 5 (by decide) (by decide), r12 5 (by decide) (by decide), r11 5 (by decide) (by decide), x10]),
    (by rw [r19 6, r18 6, r17 6 (by decide) (by decide), x16]),
    (by rw [r19 7, r18 7, r17 7 (by decide) (by decide), r16 7 (by decide) (by decide), r15 7 (by decide) (by decide), r14 7 (by decide) (by decide), x13])⟩

end Lantern.Proofs.ARM64.WeighJustificationAndFinalization
