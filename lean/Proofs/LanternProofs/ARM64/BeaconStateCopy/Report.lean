import LanternProofs.ARM64.BeaconStateCopy.Tail
import LanternProofs.ARM64.BeaconStateCopy.Copy

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}


theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos}, Stable m a b → Cursor m a.plan h [] → pos < cap →
      (backend e m a).row b h pos s → ∃ t, (backend e m a).done (status pos a.capacity) t ∧
      (backend e m a).mem t = b ∧ (backend e m a).segment s t
        (Lantern.Proofs.BeaconStateCopy.fetch a h .arm64 ++ Lantern.Proofs.BeaconStateCopy.report a pos .arm64) := by
  intro b s h pos _stable cur hp hs
  obtain ⟨h0,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨s52,h52,p48,v48,k48,m48⟩ := readAt ha he h0 (by decide) 5 3 0 (by decide) rfl
    (cur.firstWord he.layout) (by rw [r3];exact BitVec.add_zero _) 0 cur.stop
  let s368 := s52.setPC (s52.pc+(316))
  have h368 : Ready e m a 92 s368 := h52.hop (316) (j:=92) rfl
  have p52 := one (t:=s368) ha h52 (by decide) (show (ops e a)[13]! = .cbz .W64 false (r 5) (316) from rfl) rfl rfl
    (by rw [cbz,ite_eq_left (show get s52 5 = 0 from v48)]) .none (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have k52 : ∀ d, get s368 d = get s52 d := fun d => getPc s52 d _
  have m52 : s368.mem = s52.mem := memPC s52 _
  obtain ⟨s372,h372,p368,v368,k368,m368⟩ := readAtSpan ha he h368 (by decide) 9 2 0 (by decide) rfl
    (header he) (by rw [((k52 2).trans ((k48 2 (by decide) (by decide)).trans r2))];exact BitVec.add_zero _) a.capacity he.capacity
  by_cases fits : pos ≤ a.capacity
  · rw [status,ite_eq_right (Nat.not_le.mpr hp),ite_eq_right (Nat.not_lt.mpr fits),Lantern.Proofs.BeaconStateCopy.report,ite_eq_left fits]
    let s376 := flags s372 (addr (a.capacity)) (addr (pos))
    have h376 : Ready e m a 94 s376 := h372.flags _ _
    have p372 := one (t:=s376) ha h372 (by decide) (show (ops e a)[93]! = regOp .SUBS .xzr (r 9) (r 4) from rfl) rfl rfl
      (by rw [cmpStep,v368,((k368 4 (by decide) (by decide)).trans ((k52 4).trans ((k48 4 (by decide) (by decide)).trans r4)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h372.pc,h372.sp,rfl,rfl⟩)
    let s380 := s376.advancePC
    have h380 : Ready e m a 95 s380 := h376.inc
    have p376 := one (t:=s380) ha h376 (by decide) (show (ops e a)[94]! = .bCond .CC (12) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s376.pstate = false from (lowerCC (x:=a.capacity) (y:=pos) (capLt he) (hp)).trans (decide_eq_false (Nat.not_lt.mpr fits)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
    have k376 : ∀ d, get s380 d = get s376 d := fun d => getPc s376 d _
    have m376 : s380.mem = s376.mem := memPC s376 _
    obtain ⟨s384,h384,p380,v380,k380,m380⟩ := register ha h380 (by decide) (show (ops e a)[95]! = movZ 0 0x0 from rfl) rfl rfl
      0 (by decide) (addr 0) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h380.pc,h380.sp,rfl,rfl⟩)
    exact ⟨s384,⟨h384,v380⟩,((congrArg (fun c : Arm64.Memory => c.read8) (m380.trans (m376.trans (m368.trans (m52.trans m48))))).trans mem),(p48.join (p52.join (p368.join (p372.join (p376.join p380)))))⟩
  · rw [status,ite_eq_right (Nat.not_le.mpr hp),ite_eq_left (Nat.lt_of_not_ge fits),Lantern.Proofs.BeaconStateCopy.report,ite_eq_right fits]
    let s376 := flags s372 (addr (a.capacity)) (addr (pos))
    have h376 : Ready e m a 94 s376 := h372.flags _ _
    have p372 := one (t:=s376) ha h372 (by decide) (show (ops e a)[93]! = regOp .SUBS .xzr (r 9) (r 4) from rfl) rfl rfl
      (by rw [cmpStep,v368,((k368 4 (by decide) (by decide)).trans ((k52 4).trans ((k48 4 (by decide) (by decide)).trans r4)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h372.pc,h372.sp,rfl,rfl⟩)
    let s388 := s376.setPC (s376.pc+(12))
    have h388 : Ready e m a 97 s388 := h376.hop (12) (j:=97) rfl
    have p376 := one (t:=s388) ha h376 (by decide) (show (ops e a)[94]! = .bCond .CC (12) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s376.pstate = true from (lowerCC (x:=a.capacity) (y:=pos) (capLt he) (hp)).trans (decide_eq_true (Nat.lt_of_not_ge fits)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
    have k376 : ∀ d, get s388 d = get s376 d := fun d => getPc s376 d _
    have m376 : s388.mem = s376.mem := memPC s376 _
    obtain ⟨s392,h392,p388,v388,k388,m388⟩ := register ha h388 (by decide) (show (ops e a)[97]! = movZ 0 0x1 from rfl) rfl rfl
      0 (by decide) (addr 1) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h388.pc,h388.sp,rfl,rfl⟩)
    exact ⟨s392,⟨h392,v388⟩,((congrArg (fun c : Arm64.Memory => c.read8) (m388.trans (m376.trans (m368.trans (m52.trans m48))))).trans mem),(p48.join (p52.join (p368.join (p372.join (p376.join p388)))))⟩

theorem blockError (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s}, Stable m a b → (backend e m a).failed b s →
      ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = b ∧
        (backend e m a).segment s t (overflow .arm64) := by
  intro b s _stable hs
  obtain ⟨h0,mem⟩ := hs
  obtain ⟨s400,h400,p396,v396,k396,m396⟩ := register ha h0 (by decide) (show (ops e a)[99]! = movZ 0 0x4 from rfl) rfl rfl
    0 (by decide) (addr 4) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  exact ⟨s400,⟨h400,v396⟩,((congrArg (fun c : Arm64.Memory => c.read8) m396).trans mem),p396⟩

end Lantern.ARM64.BeaconStateCopy
