import LanternProofs.GetValidatorsSweepWithdrawals
import LanternProofs.ARM64.GetValidatorsSweepWithdrawals.Flags

namespace Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.GetValidatorsSweepWithdrawals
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

def initLog (e : Env) (a : Args) : List Event := [
    ev e 6 (rd (a.number) 8),
    ev e 7 (wr (a.out+0) 8),
    ev e 8 (wr (a.out+8) 8),
    ev e 9,
    ev e 10 (wr (a.out+16) 8),
    ev e 11,
    ev e 12 (wr (a.out+24) 8),
    ev e 13 (wr (a.out+32) 8)]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 6 s) (orig : s.mem.read8 = m)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.number))
    (g2 : get s 2 = addr (a.prior))
    (g4 : get s 4 = addr (a.out))
    (g11 : get s 11 = addr (a.used)) :
    ∃ t, Ready e 14 t ∧
      Segment e s t (initLog e a) ∧
      Published m a t.mem.read8 #[] (UInt64.ofNat a.first) 0 ∧
      get t 0 = addr (a.state) ∧
      get t 2 = addr (a.prior) ∧
      get t 4 = addr (a.out) ∧
      get t 11 = addr (a.used) := by
  let s6 := s
  have h6 : Ready e 6 s6 := h
  have b6 : s6.mem.read8 = m := orig
  obtain ⟨s7,h7,p6,x6,r6,m6⟩ := readAt ha h6 (by decide) 8 1 0 (by decide) rfl
    (inRead ha h6 (indexSpan he).fit (indexSpan he).rd)
    (by rw [g1];exact BitVec.add_zero _) (a.first) (by rw [b6];exact he.index)
  have b7 : s7.mem.read8 = m := by rw [m6];exact b6
  obtain ⟨s8,h8,p7,wr7,r7⟩ := publish ha h7 (by decide)
    (outSpan he (off:=0) (by decide) (by decide)).fit (outSpan he (off:=0) (by decide) (by decide)).wr 8 4 0 rfl
    (by rw [r6 4 (by decide) (by decide),g4];exact BitVec.add_zero _) (v:=a.first) he.firstLt x6
  rw [b7] at wr7
  have b8 := (beginChange m).push wr7 (by simp) (by simp)
  obtain ⟨s9,h9,p8,wr8,r8⟩ := publish ha h8 (by decide)
    (outSpan he (off:=8) (by decide) (by decide)).fit (outSpan he (off:=8) (by decide) (by decide)).wr 31 4 8 rfl
    (by rw [r7 4,r6 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 8).symm) (v:=0) (by decide) (by rfl)
  have b9 := b8.push wr8 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  have cpu9 : e.prog.evalInst (movZ 8 (if a.mode.preset = .mainnet then 792 else 216)) s9 = (put s9 8 (addr (listBytes a.preset))).advancePC := by
    rw [movZStep];unfold listBytes maxCount;unfold Args.mode;cases a.preset <;> cases a.era <;> rfl
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op:=movZ 8 (if a.mode.preset = .mainnet then 792 else 216)) rfl rfl rfl 8 (by decide) _ cpu9 [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have b10 := b9
  rw [← show s10.mem.read8 = s9.mem.read8 by rw [m9]] at b10
  obtain ⟨s11,h11,p10,wr10,r10⟩ := publish ha h10 (by decide)
    (outSpan he (off:=16) (by decide) (by decide)).fit (outSpan he (off:=16) (by decide) (by decide)).wr 8 4 16 rfl
    (by rw [r9 4 (by decide) (by decide),r8 4,r7 4,r6 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 16).symm) (v:=listBytes a.preset) (sizeLt a) x9
  have b11 := b10.push wr10 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  have cpu11 : e.prog.evalInst (movZ 8 0x18) s11 = (put s11 8 (addr (24))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op:=movZ 8 0x18) rfl rfl rfl 8 (by decide) _ cpu11 [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  have b12 := b11
  rw [← show s12.mem.read8 = s11.mem.read8 by rw [m11]] at b12
  obtain ⟨s13,h13,p12,wr12,r12⟩ := publish ha h12 (by decide)
    (outSpan he (off:=24) (by decide) (by decide)).fit (outSpan he (off:=24) (by decide) (by decide)).wr 8 4 24 rfl
    (by rw [r11 4 (by decide) (by decide),r10 4,r9 4 (by decide) (by decide),r8 4,r7 4,r6 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 24).symm) (v:=24) (by decide) x11
  have b13 := b12.push wr12 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  obtain ⟨s14,h14,p13,wr13,r13⟩ := publish ha h13 (by decide)
    (outSpan he (off:=32) (by decide) (by decide)).fit (outSpan he (off:=32) (by decide) (by decide)).wr 31 4 32 rfl
    (by rw [r12 4,r11 4 (by decide) (by decide),r10 4,r9 4 (by decide) (by decide),r8 4,r7 4,r6 4 (by decide) (by decide),g4];exact (BitVec.ofNat_add (a.out) 32).symm) (v:=0) (by decide) (by rfl)
  have b14 := b13.push wr13 (by simp) (by have := he.outFit;have := inside a;simp only [Fits] at *;simp;omega)
  exact ⟨_,
    h14,
    (((((((p6.join p7).join p8).join p9).join p10).join p11).join p12).join p13),
    initial he b14,
    (by rw [r13 0, r12 0, r11 0 (by decide) (by decide), r10 0, r9 0 (by decide) (by decide), r8 0, r7 0, r6 0 (by decide) (by decide), g0]),
    (by rw [r13 2, r12 2, r11 2 (by decide) (by decide), r10 2, r9 2 (by decide) (by decide), r8 2, r7 2, r6 2 (by decide) (by decide), g2]),
    (by rw [r13 4, r12 4, r11 4 (by decide) (by decide), r10 4, r9 4 (by decide) (by decide), r8 4, r7 4, r6 4 (by decide) (by decide), g4]),
    (by rw [r13 11, r12 11, r11 11 (by decide) (by decide), r10 11, r9 11 (by decide) (by decide), r8 11, r7 11, r6 11 (by decide) (by decide), g11])⟩

end Lantern.Proofs.ARM64.GetValidatorsSweepWithdrawals
