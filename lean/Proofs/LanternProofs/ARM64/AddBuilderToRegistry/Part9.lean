import LanternProofs.AddBuilderToRegistry
import LanternProofs.ARM64.AddBuilderToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddBuilderToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry hiding field
open Lantern.Proofs.AddBuilderToRegistry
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


def log9 (e : Env) (m : Lantern.Reference.Memory) (a : Args) := [
    ev e 85 (rd (a.slot+0) 8),
    ev e 86,
    ev e 87 (wr (target m a+80) 8),
    ev e 88,
    ev e 89 (wr (target m a+88) 8),
    ev e 90]

theorem run9 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e 85 s) (bank : Bank m a 29 s.mem.read8)
    (g5 : get s 5 = addr (a.slot))
    (g8 : get s 8 = addr (target m a)) :
    ∃ t, Ready e 91 t ∧
      Segment e s t (log9 e m a) ∧
      Bank m a 31 t.mem.read8 ∧
      get t 0 = addr (0) := by
  let s85 := s
  have h85 : Ready e 85 s85 := h
  have b85 : Bank m a 29 s85.mem.read8 := bank
  have fit85 : Fits (a.slot+0) 8 := by
    have := he.slotFit
    unfold Fits at *
    omega
  have span85 (q : Reference.Address) (hq : Within (a.slot+0) 8 q) : Input a q := by
    right; right; right; right; unfold Within at *;omega
  obtain ⟨s86,h86,p85,x85,r85,m85⟩ := readAt ha h85 (by decide) 9 5 0 (by decide) rfl
    (inRead ha h85 fit85 (fun q hq => Or.inr (span85 q hq)))
    (by rw [g5];exact BitVec.add_zero _) (u64At m (a.slot+0)) ((b85.input he fit85 span85))
  have b86 : Bank m a 29 s86.mem.read8 := by rw [m85]; exact b85
  have cpu86 : e.prog.evalInst (.bitfield .W64 .UBFM (r 9) (r 9) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) s86 = (put s86 9 (addr (u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset))).advancePC := by
    rw [shiftSlot,x85,shiftWord]
  obtain ⟨s87,h87,p86,x86,r86,m86⟩ := register ha h86 (by decide)
    (op:=.bitfield .W64 .UBFM (r 9) (r 9) (GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 9 (by decide) _ cpu86 [] (Event.mk.injEq .. |>.mpr ⟨h86.pc,h86.sp,rfl,rfl⟩)
  have b87 : Bank m a 29 s87.mem.read8 := by rw [m86]; exact b86
  obtain ⟨s88,h88,p87,wr87,r87⟩ := publish ha h87 (by decide)
    (fit he b87.ready (off:=80) (n:=8) (by decide)) (output he b87.ready (by decide)) 9 8 80 rfl
    (by rw [r86 8 (by decide) (by decide),r85 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 80).symm) (v:=u64At m (a.slot+0) >>> GetIndexForNewBuilder.log2SlotsPerEpoch a.preset) (shBound _ _ _) x86
  have b88 := record b87 he (by decide) wr87
  have cpu88 : e.prog.evalInst (.moveWide .W64 .MOVN (r 9) 0 0) s88 = (put s88 9 (addr (18446744073709551615))).advancePC := by
    rfl
  obtain ⟨s89,h89,p88,x88,r88,m88⟩ := register ha h88 (by decide)
    (op:=.moveWide .W64 .MOVN (r 9) 0 0) rfl rfl rfl 9 (by decide) _ cpu88 [] (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  have b89 : Bank m a 30 s89.mem.read8 := by rw [m88]; exact b88
  obtain ⟨s90,h90,p89,wr89,r89⟩ := publish ha h89 (by decide)
    (fit he b89.ready (off:=88) (n:=8) (by decide)) (output he b89.ready (by decide)) 9 8 88 rfl
    (by rw [r88 8 (by decide) (by decide),r87 8,r86 8 (by decide) (by decide),r85 8 (by decide) (by decide),g8];exact (BitVec.ofNat_add (target m a) 88).symm) (v:=18446744073709551615) (by decide) x88
  have b90 := record b89 he (by decide) wr89
  have cpu90 : e.prog.evalInst (movZ 0 0x0) s90 = (put s90 0 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s91,h91,p90,x90,r90,m90⟩ := register ha h90 (by decide)
    (op:=movZ 0 0x0) rfl rfl rfl 0 (by decide) _ cpu90 [] (Event.mk.injEq .. |>.mpr ⟨h90.pc,h90.sp,rfl,rfl⟩)
  have b91 : Bank m a 31 s91.mem.read8 := by rw [m90]; exact b90
  exact ⟨_,
    h91,
    (((((p85.join p86).join p87).join p88).join p89).join p90),
    b91,
    x90⟩

end Lantern.Proofs.ARM64.AddBuilderToRegistry
