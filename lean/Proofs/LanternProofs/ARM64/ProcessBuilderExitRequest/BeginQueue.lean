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

def beginqueueLog (e : Env) (a : Args) (_idx : Nat) : List Event := [
    ev e 43,
    ev e 44,
    ev e 45,
    ev e 46,
    ev e 47 (rd (header a) 8),
    ev e 48,
    ev e 49 (rd (header a+8) 8)]


theorem runBeginQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginQueue idx))
    (orig : s.mem.read8 = m)
    (h : Ready e 43 s)
    (g0 : get s 0 = addr (a.state))
    (g2 : get s 2 = addr (a.config))
    (g4 : get s 4 = addr (a.out))
    (g5 : get s 5 = addr (record a idx))
    (g6 : get s 6 = addr (idx)) :
    ∃ t, Ready e 50 t ∧
      Segment e s t (beginqueueLog e a idx) ∧
      t.mem.read8 = s.mem.read8 ∧
      get t 0 = addr (a.state) ∧
      get t 1 = addr (a.state+a.start+40*0) ∧
      get t 2 = addr (a.config) ∧
      get t 3 = addr (a.count-0) ∧
      get t 4 = addr (a.out) ∧
      get t 5 = addr (record a idx) ∧
      get t 6 = addr (idx) ∧
      get t 7 = addr (0) := by
  let s43 := s
  have h43 : Ready e 43 s43 := h
  have b43 : s43.mem.read8 = s.mem.read8 := rfl
  have hi : idx < a.size := hp
  have cpu43 : e.prog.evalInst (movZ 7 0x0) s43 = (put s43 7 (addr (0))).advancePC := by
    rw [movZStep];rfl
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op:=movZ 7 0x0) rfl rfl rfl 7 (by decide) _ cpu43 [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  have b44 : s44.mem.read8 = s.mem.read8 := by rw [m43]
  have cpu44 : e.prog.evalInst (movZ 11 (if a.preset = .mainnet then 55056 else 11544)) s44 = (put s44 11 (addr ((GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset) % 65536))).advancePC := by
    rw [movZStep];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op:=movZ 11 (if a.preset = .mainnet then 55056 else 11544)) rfl rfl rfl 11 (by decide) _ cpu44 [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have b45 : s45.mem.read8 = s.mem.read8 := by rw [m44];exact b44
  have cpu45 : e.prog.evalInst (.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) s45 = (put s45 11 (addr (GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset))).advancePC := by
    change (put s45 11 ((get s45 11 &&& ~~~((0xffff#64) <<< 16)) |||
      (((if a.preset = .mainnet then 41 else 0) : BitVec 16).zeroExtend 64 <<< 16))).advancePC = _
    rw [x44];generalize a.preset = pr;cases pr <;> rfl
  obtain ⟨s46,h46,p45,x45,r45,m45⟩ := register ha h45 (by decide)
    (op:=.moveWide .W64 .MOVK (r 11) (if a.preset = .mainnet then 41 else 0) 16) rfl rfl rfl 11 (by decide) _ cpu45 [] (Event.mk.injEq .. |>.mpr ⟨h45.pc,h45.sp,rfl,rfl⟩)
  have b46 : s46.mem.read8 = s.mem.read8 := by rw [m45];exact b45
  have cpu46 : e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) s46 = (put s46 11 (addr (a.state+GetPendingBalanceToWithdrawForBuilder.builderPendingWithdrawalsOffset a.preset))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 11)) s46 = _
    rw [addRegStep,r45 0 (by decide) (by decide),r44 0 (by decide) (by decide),r43 0 (by decide) (by decide),g0,x45]
    exact congrArg (fun w => (put s46 11 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s47,h47,p46,x46,r46,m46⟩ := register ha h46 (by decide)
    (op:=.addSubShift .W64 .ADD (r 11) (r 0) (r 11) .LSL 0) rfl rfl rfl 11 (by decide) _ cpu46 [] (Event.mk.injEq .. |>.mpr ⟨h46.pc,h46.sp,rfl,rfl⟩)
  have b47 : s47.mem.read8 = s.mem.read8 := by rw [m46];exact b46
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := readAt ha h47 (by decide) 1 11 0 (by decide) rfl
    (inRead ha h47 (headerSpan he).fit (headerSpan he).rd)
    (by rw [x46];exact plusAddr _ 0 _ rfl) (a.start) (by rw [b47,orig];exact he.start)
  have b48 : s48.mem.read8 = s.mem.read8 := by rw [m47];exact b47
  have cpu48 : e.prog.evalInst (.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) s48 = (put s48 1 (addr (a.state+a.start))).advancePC := by
    change e.prog.evalInst (regOp .ADD (r 1) (r 0) (r 1)) s48 = _
    rw [addRegStep,r47 0 (by decide) (by decide),r46 0 (by decide) (by decide),r45 0 (by decide) (by decide),r44 0 (by decide) (by decide),r43 0 (by decide) (by decide),g0,x47]
    exact congrArg (fun w => (put s48 1 w).advancePC) ((plusAddr _ _ _ rfl))
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := register ha h48 (by decide)
    (op:=.addSubShift .W64 .ADD (r 1) (r 0) (r 1) .LSL 0) rfl rfl rfl 1 (by decide) _ cpu48 [] (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have b49 : s49.mem.read8 = s.mem.read8 := by rw [m48];exact b48
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := readAt ha h49 (by decide) 3 11 8 (by decide) rfl
    (inRead ha h49 (countSpan he).fit (countSpan he).rd)
    (by rw [r48 11 (by decide) (by decide),r47 11 (by decide) (by decide),x46];exact plusAddr _ 8 _ rfl) (a.count) (by rw [b49,orig];exact he.count)
  have b50 : s50.mem.read8 = s.mem.read8 := by rw [m49];exact b49
  exact ⟨_,
    h50,
    ((((((p43.join p44).join p45).join p46).join p47).join p48).join p49),
    b50,
    (by rw [r49 0 (by decide) (by decide), r48 0 (by decide) (by decide), r47 0 (by decide) (by decide), r46 0 (by decide) (by decide), r45 0 (by decide) (by decide), r44 0 (by decide) (by decide), r43 0 (by decide) (by decide), g0]),
    (by rw [r49 1 (by decide) (by decide),x48];rfl),
    (by rw [r49 2 (by decide) (by decide), r48 2 (by decide) (by decide), r47 2 (by decide) (by decide), r46 2 (by decide) (by decide), r45 2 (by decide) (by decide), r44 2 (by decide) (by decide), r43 2 (by decide) (by decide), g2]),
    x49,
    (by rw [r49 4 (by decide) (by decide), r48 4 (by decide) (by decide), r47 4 (by decide) (by decide), r46 4 (by decide) (by decide), r45 4 (by decide) (by decide), r44 4 (by decide) (by decide), r43 4 (by decide) (by decide), g4]),
    (by rw [r49 5 (by decide) (by decide), r48 5 (by decide) (by decide), r47 5 (by decide) (by decide), r46 5 (by decide) (by decide), r45 5 (by decide) (by decide), r44 5 (by decide) (by decide), r43 5 (by decide) (by decide), g5]),
    (by rw [r49 6 (by decide) (by decide), r48 6 (by decide) (by decide), r47 6 (by decide) (by decide), r46 6 (by decide) (by decide), r45 6 (by decide) (by decide), r44 6 (by decide) (by decide), r43 6 (by decide) (by decide), g6]),
    (by rw [r49 7 (by decide) (by decide), r48 7 (by decide) (by decide), r47 7 (by decide) (by decide), r46 7 (by decide) (by decide), r45 7 (by decide) (by decide), r44 7 (by decide) (by decide), x43])⟩

end Lantern.Proofs.ARM64.ProcessBuilderExitRequest
