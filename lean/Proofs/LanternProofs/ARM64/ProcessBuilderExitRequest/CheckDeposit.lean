import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.ARM64.ProcessBuilderExitRequest.Extra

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


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def checkdepositLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    ev e 23,
    ev e 24,
    ev e 25,
    ev e 26 (rd (finalizedAt a) 8),
    ev e 27 (rd (record a idx+80) 8),
    ev e 28,
    ev e 29]


theorem runCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx))
    (orig : s.mem.read8 = m)
    (h : Ready e 23 s)
    (g0 : get s 0 = addr (a.state))
    (g1 : get s 1 = addr (a.request))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e (if ¬active a idx then 80 else 30) t ∧
      Segment e s t (checkdepositLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.request) ∧
      get t 2 = addr (a.config) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) := by
  let s23 := s
  have h23 : Ready e 23 s23 := h
  have b23 : s23.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  have cpu23 : e.prog.evalInst (movZ 11 (if a.preset = .mainnet then 448 else 7104)) s23 = (put s23 11 (addr ((IsActiveBuilder.finalizedCheckpointEpochOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s24,h24,p23,x23,r23,m23⟩ := register ha h23 (by decide)
    (op:=movZ 11 (if a.preset = .mainnet then 448 else 7104)) rfl rfl rfl 11 (by decide) _ cpu23 [] (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩)
  have b24 : s24.mem.read8 = s.mem.read8 := by rw [m23]
  have cpu24 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) s24 = (put s24 11 (addr (IsActiveBuilder.finalizedCheckpointEpochOffset a.preset))).advancePC := by
    change (put s24 11 ((get s24 11 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x23];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s25,h25,p24,x24,r24,m24⟩ := register ha h24 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 11 (by decide) _ cpu24 [] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have b25 : s25.mem.read8 = s.mem.read8 := by rw [m24];exact b24
  have cpu25 : e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) s25 = (put s25 11 (addr (a.state+IsActiveBuilder.finalizedCheckpointEpochOffset a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 11)) s25 = _
    rw [addRegStep,r24 0 (by decide) (by decide),r23 0 (by decide) (by decide),g0,x24]
    exact congrArg (fun w => (put s25 11 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s26,h26,p25,x25,r25,m25⟩ := register ha h25 (by decide)
    (op:=.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) rfl rfl rfl 11 (by decide) _ cpu25 [] (Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩)
  have b26 : s26.mem.read8 = s.mem.read8 := by rw [m25];exact b25
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := readAt ha h26 (by decide) 9 11 0 (by decide) rfl
    (inRead ha h26 (finalSpan he).fit (finalSpan he).rd)
    (by rw [x25];exact plusAddr _ 0 _ rfl) (a.finalized.toNat) (by rw [b26,orig];exact he.finalized)
  have b27 : s27.mem.read8 = s.mem.read8 := by rw [m26];exact b26
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := readAt ha h27 (by decide) 8 5 80 (by decide) rfl
    (inRead ha h27 (depositSpan he hi).fit (depositSpan he hi).rd)
    (by rw [r26 5 (by decide) (by decide),r25 5 (by decide) (by decide),r24 5 (by decide) (by decide),r23 5 (by decide) (by decide),g5];exact plusAddr _ 80 _ rfl) ((a.builder idx).depositEpoch.toNat) (by rw [b27,orig];exact he.deposits idx hi)
  have b28 : s28.mem.read8 = s.mem.read8 := by rw [m27];exact b27
  obtain ⟨s29,h29,p28,flags28,m28,r28⟩ := compareStep ha h28 (by decide) 8 9 rfl
  have b29 : s29.mem.read8 = s.mem.read8 := by rw [m28];exact b28
  obtain ⟨s30,h30,p29,m29,r29⟩ := branch ha h29 (by decide) (j:=80) .CS (204)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) rfl (¬active a idx)
    (by simp only [flags28,ConditionHolds,subC,decide_eq_true_eq];rw [x27,r27 9 (by decide) (by decide),x26,addrVal (UInt64.toNat_lt _),addrVal (UInt64.toNat_lt _)];exact Nat.not_lt.symm)
  have b30 : s30.mem.read8 = s.mem.read8 := by rw [m29];exact b29
  exact ⟨_,
    h30,
    ((((((p23.join p24).join p25).join p26).join p27).join p28).join p29),
    b30,
    (by rw [r29 0, r28 0, r27 0 (by decide) (by decide), r26 0 (by decide) (by decide), r25 0 (by decide) (by decide), r24 0 (by decide) (by decide), r23 0 (by decide) (by decide), g0]),
    (by rw [r29 1, r28 1, r27 1 (by decide) (by decide), r26 1 (by decide) (by decide), r25 1 (by decide) (by decide), r24 1 (by decide) (by decide), r23 1 (by decide) (by decide), g1]),
    (by rw [r29 2, r28 2, r27 2 (by decide) (by decide), r26 2 (by decide) (by decide), r25 2 (by decide) (by decide), r24 2 (by decide) (by decide), r23 2 (by decide) (by decide), g2]),
    (by rw [r29 4, r28 4, r27 4 (by decide) (by decide), r26 4 (by decide) (by decide), r25 4 (by decide) (by decide), r24 4 (by decide) (by decide), r23 4 (by decide) (by decide), g4]),
    (by rw [r29 5, r28 5, r27 5 (by decide) (by decide), r26 5 (by decide) (by decide), r25 5 (by decide) (by decide), r24 5 (by decide) (by decide), r23 5 (by decide) (by decide), g5]),
    (by rw [r29 6, r28 6, r27 6 (by decide) (by decide), r26 6 (by decide) (by decide), r25 6 (by decide) (by decide), r24 6 (by decide) (by decide), r23 6 (by decide) (by decide), g6])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
