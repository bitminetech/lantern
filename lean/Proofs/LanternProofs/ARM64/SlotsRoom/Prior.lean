import LanternProofs.SlotsRoom
import LanternProofs.ARM64.SlotsRoom.Frame

namespace Lantern.ARM64.SlotsRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SlotsRoom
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

theorem blockPrior (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h}, Cursor m a h [] → (backend e m a).pendingAt h s →
    ∃ t, (if a.prev = 0 then (backend e m a).publishAt t else (backend e m a).pending t) ∧ (backend e m a).segment s t (pendingTest a h .arm64) := by
  intro s h cur hs
  let s216 := s
  obtain ⟨h216,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨s220,h220,p216,v216,k216,m216⟩ := readAt ha he h216 (by decide) 7 5 40 (by decide) rfl
    (cur.endWord he (by decide) (by decide)) (by rw [arg1];exact addrPlus _ 40) (a.prev) (cur.trailer.previousEq)
  by_cases ok : a.prev = 0
  · simp only [ite_eq_left ok]
    let s280 := s220.setPC (s220.pc+(60))
    have h280 : Ready e m a 70 s280 := h220.hop (60) (j:=70) rfl
    have p220 := one (t:=s280) ha h220 (by decide) (show (ops e a)[55]! = .cbz .W64 false (r 7) (60) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v216,ok];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    have k220 : ∀ d, get s280 d = get s220 d := fun d => getPc s220 d _
    have m220 : s280.mem = s220.mem := memPC s220 _
    exact ⟨s280,⟨h280,
        ((k220 4).trans ((k216 4 (by decide) (by decide)).trans arg3)),
        ((k220 6).trans ((k216 6 (by decide) (by decide)).trans arg2)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m220.trans m216)).trans mem⟩,
      (p216.join p220)⟩
  · simp only [ite_eq_right ok]
    let s224 := s220.advancePC
    have h224 : Ready e m a 56 s224 := h220.inc
    have p220 := one (t:=s224) ha h220 (by decide) (show (ops e a)[55]! = .cbz .W64 false (r 7) (60) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v216];exact notZero (Nat.pos_of_ne_zero ok) (cur.trailer.previousEq ▸ SaturatingSub.u64At_lt m _))]) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    have k220 : ∀ d, get s224 d = get s220 d := fun d => getPc s220 d _
    have m220 : s224.mem = s220.mem := memPC s220 _
    exact ⟨s224,⟨h224,
        ((k220 0).trans ((k216 0 (by decide) (by decide)).trans arg0)),
        ((k220 7).trans v216),
        ((k220 6).trans ((k216 6 (by decide) (by decide)).trans arg2)),
        ((k220 4).trans ((k216 4 (by decide) (by decide)).trans arg3)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m220.trans m216)).trans mem⟩,
      (p216.join p220)⟩

end Lantern.ARM64.SlotsRoom
