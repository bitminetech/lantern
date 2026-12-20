import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockCurrentFlags (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).currentFlags s →
    ∃ t, (if a.room 32 1 a.extra then (backend e m a).inactivity t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksCurrentFlags a .arm64) := by
  intro s hl hp hs
  let s240 := s
  obtain ⟨h240,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.currentFlags hp)
  have capacity : a.room 32 1 a.extra ↔ a.count 32+a.extra ≤ a.space 32 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s244,h244,p240,v240,k240,m240⟩ := readAt ha he h240 (by decide) 4 5 32 (by decide) rfl
    (he.tableWord 32 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨s248,h248,p244,v244,k244,m244⟩ := register ha h244 (by decide) (show (ops e a)[61]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 32)) (by rw [addRegStep,v240,((k240 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  obtain ⟨s252,h252,p248,v248,k248,m248⟩ := readAt ha he h248 (by decide) 6 5 40 (by decide) rfl
    (he.tableWord 40 (by decide) (by decide)) (by rw [((k244 5 (by decide) (by decide)).trans ((k240 5 (by decide) (by decide)).trans arg2))];exact addrPlus _ 40) (a.field 40) (he.layout 40 (by decide) (by decide))
  obtain ⟨s256,h256,p252,v252,k252,m252⟩ := register ha h252 (by decide) (show (ops e a)[63]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 40)) (by rw [addRegStep,v248,((k248 0 (by decide) (by decide)).trans ((k244 0 (by decide) (by decide)).trans ((k240 0 (by decide) (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  obtain ⟨s260,h260,p256,v256,k256,m256⟩ := readAt ha he h256 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v252];exact BitVec.add_zero _) (a.first 40) (vp.stop.value)
  obtain ⟨s264,h264,p260,v260,k260,m260⟩ := readAt ha he h260 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k256 4 (by decide) (by decide)).trans ((k252 4 (by decide) (by decide)).trans ((k248 4 (by decide) (by decide)).trans v244)))];exact BitVec.add_zero _) (a.first 32) (vp.start.value)
  obtain ⟨s268,h268,p264,v264,k264,m264⟩ := register ha h264 (by decide) (show (ops e a)[66]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 32)) (by rw [subRegStep,((k260 6 (by decide) (by decide)).trans v256),v260,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
  obtain ⟨s272,h272,p268,v268,k268,m268⟩ := readAt ha he h268 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k264 4 (by decide) (by decide)).trans ((k260 4 (by decide) (by decide)).trans ((k256 4 (by decide) (by decide)).trans ((k252 4 (by decide) (by decide)).trans ((k248 4 (by decide) (by decide)).trans v244)))))];exact addrPlus _ 8) (a.count 32) (vp.count)
  obtain ⟨s276,h276,p272,v272,k272,m272⟩ := register ha h272 (by decide) (show (ops e a)[68]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 32+a.extra)) (by rw [addRegStep,v268,((k268 3 (by decide) (by decide)).trans ((k264 3 (by decide) (by decide)).trans ((k260 3 (by decide) (by decide)).trans ((k256 3 (by decide) (by decide)).trans ((k252 3 (by decide) (by decide)).trans ((k248 3 (by decide) (by decide)).trans ((k244 3 (by decide) (by decide)).trans ((k240 3 (by decide) (by decide)).trans arg3)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  let s280 := flags s276 (addr (a.space 32)) (addr (a.count 32+a.extra))
  have h280 : Ready e m a 70 s280 := h276.flags _ _
  have p276 := one (t:=s280) ha h276 (by decide) (show (ops e a)[69]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k272 6 (by decide) (by decide)).trans ((k268 6 (by decide) (by decide)).trans v264)),v272] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  by_cases ok : a.count 32+a.extra ≤ a.space 32
  · simp only [ite_eq_left ok]
    let s284 := s280.advancePC
    have h284 : Ready e m a 71 s284 := h280.inc
    have p280 := one (t:=s284) ha h280 (by decide) (show (ops e a)[70]! = .bCond .CC (644) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s280.pstate = false from (condCC (addr (a.space 32)) (addr (a.count 32+a.extra))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=32) (n:=1) (by decide) (Or.inr hp) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
    have k280 : ∀ d, get s284 d = get s280 d := fun d => getPc s280 d _
    have m280 : s284.mem = s280.mem := memPC s280 _
    exact ⟨s284,⟨h284,
        ((k280 0).trans ((k272 0 (by decide) (by decide)).trans ((k268 0 (by decide) (by decide)).trans ((k264 0 (by decide) (by decide)).trans ((k260 0 (by decide) (by decide)).trans ((k256 0 (by decide) (by decide)).trans ((k252 0 (by decide) (by decide)).trans ((k248 0 (by decide) (by decide)).trans ((k244 0 (by decide) (by decide)).trans ((k240 0 (by decide) (by decide)).trans arg0)))))))))),
        ((k280 1).trans ((k272 1 (by decide) (by decide)).trans ((k268 1 (by decide) (by decide)).trans ((k264 1 (by decide) (by decide)).trans ((k260 1 (by decide) (by decide)).trans ((k256 1 (by decide) (by decide)).trans ((k252 1 (by decide) (by decide)).trans ((k248 1 (by decide) (by decide)).trans ((k244 1 (by decide) (by decide)).trans ((k240 1 (by decide) (by decide)).trans arg1)))))))))),
        ((k280 5).trans ((k272 5 (by decide) (by decide)).trans ((k268 5 (by decide) (by decide)).trans ((k264 5 (by decide) (by decide)).trans ((k260 5 (by decide) (by decide)).trans ((k256 5 (by decide) (by decide)).trans ((k252 5 (by decide) (by decide)).trans ((k248 5 (by decide) (by decide)).trans ((k244 5 (by decide) (by decide)).trans ((k240 5 (by decide) (by decide)).trans arg2)))))))))),
        ((k280 3).trans ((k272 3 (by decide) (by decide)).trans ((k268 3 (by decide) (by decide)).trans ((k264 3 (by decide) (by decide)).trans ((k260 3 (by decide) (by decide)).trans ((k256 3 (by decide) (by decide)).trans ((k252 3 (by decide) (by decide)).trans ((k248 3 (by decide) (by decide)).trans ((k244 3 (by decide) (by decide)).trans ((k240 3 (by decide) (by decide)).trans arg3)))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m280.trans (m272.trans (m268.trans (m264.trans (m260.trans (m256.trans (m252.trans (m248.trans (m244.trans m240)))))))))).trans mem⟩,
      (p240.join (p244.join (p248.join (p252.join (p256.join (p260.join (p264.join (p268.join (p272.join (p276.join p280))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s280.setPC (s280.pc+(644))
    have h924 : Ready e m a 231 s924 := h280.hop (644) (j:=231) rfl
    have p280 := one (t:=s924) ha h280 (by decide) (show (ops e a)[70]! = .bCond .CC (644) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s280.pstate = true from (condCC (addr (a.space 32)) (addr (a.count 32+a.extra))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=32) (n:=1) (by decide) (Or.inr hp) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h280.pc,h280.sp,rfl,rfl⟩)
    have k280 : ∀ d, get s924 d = get s280 d := fun d => getPc s280 d _
    have m280 : s924.mem = s280.mem := memPC s280 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m280.trans (m272.trans (m268.trans (m264.trans (m260.trans (m256.trans (m252.trans (m248.trans (m244.trans m240)))))))))).trans mem⟩,
      (p240.join (p244.join (p248.join (p252.join (p256.join (p260.join (p264.join (p268.join (p272.join (p276.join p280))))))))))⟩

end Lantern.ARM64.BlockRoom
