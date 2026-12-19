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

theorem blockItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → left < cap → (backend e m a).probe p (n::ns).length left s →
    ∃ t, (if n ≤ left then (backend e m a).advance p ns.length left n t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.SlotsRoom.item p .arm64) := by
  intro s p n ns left w hl hs
  let s252 := s
  obtain ⟨h252,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s256,h256,p252,v252,k252,m252⟩ := readAt ha he h252 (by decide) 7 1 0 (by decide) rfl
    (w.word he) (by rw [arg2];exact BitVec.add_zero _) (n) (w.read)
  let s260 := flags s256 (addr (left)) (addr (n))
  have h260 : Ready e m a 65 s260 := h256.flags _ _
  have p256 := one (t:=s260) ha h256 (by decide) (show (ops e a)[64]! = regOp .SUBS .xzr (r 9) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k252 9 (by decide) (by decide)).trans arg4),v252] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
  by_cases ok : n ≤ left
  · simp only [ite_eq_left ok]
    let s264 := s260.advancePC
    have h264 : Ready e m a 66 s264 := h260.inc
    have p260 := one (t:=s264) ha h260 (by decide) (show (ops e a)[65]! = .bCond .CC (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s260.pstate = false from (condCC (addr (left)) (addr (n))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (hl),addrNat (w.read ▸ SaturatingSub.u64At_lt m _)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
    have k260 : ∀ d, get s264 d = get s260 d := fun d => getPc s260 d _
    have m260 : s264.mem = s260.mem := memPC s260 _
    exact ⟨s264,⟨h264,
        ((k260 4).trans ((k252 4 (by decide) (by decide)).trans arg0)),
        ((k260 6).trans ((k252 6 (by decide) (by decide)).trans arg1)),
        ((k260 1).trans ((k252 1 (by decide) (by decide)).trans arg2)),
        ((k260 2).trans ((k252 2 (by decide) (by decide)).trans arg3)),
        ((k260 9).trans ((k252 9 (by decide) (by decide)).trans arg4)),
        ((k260 7).trans v252),
        (congrArg (fun b : Arm64.Memory => b.read8) (m260.trans m252)).trans mem⟩,
      (p252.join (p256.join p260))⟩
  · simp only [ite_eq_right ok]
    let s292 := s260.setPC (s260.pc+(32))
    have h292 : Ready e m a 73 s292 := h260.hop (32) (j:=73) rfl
    have p260 := one (t:=s292) ha h260 (by decide) (show (ops e a)[65]! = .bCond .CC (32) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s260.pstate = true from (condCC (addr (left)) (addr (n))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (hl),addrNat (w.read ▸ SaturatingSub.u64At_lt m _)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
    have k260 : ∀ d, get s292 d = get s260 d := fun d => getPc s260 d _
    have m260 : s292.mem = s260.mem := memPC s260 _
    exact ⟨s292,⟨h292,
        (congrArg (fun b : Arm64.Memory => b.read8) (m260.trans m252)).trans mem⟩,
      (p252.join (p256.join p260))⟩

end Lantern.ARM64.SlotsRoom
