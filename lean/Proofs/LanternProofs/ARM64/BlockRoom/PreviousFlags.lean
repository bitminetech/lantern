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

theorem blockPreviousFlags (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).previousFlags s →
    ∃ t, (if a.room 24 1 a.extra then (backend e m a).currentFlags t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPreviousFlags a .arm64) := by
  intro s hl hp hs
  let s196 := s
  obtain ⟨h196,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.previousFlags hp)
  have capacity : a.room 24 1 a.extra ↔ a.count 24+a.extra ≤ a.space 24 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s200,h200,p196,v196,k196,m196⟩ := readAt ha he h196 (by decide) 4 5 24 (by decide) rfl
    (he.tableWord 24 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 24) (a.field 24) (he.layout 24 (by decide) (by decide))
  obtain ⟨s204,h204,p200,v200,k200,m200⟩ := register ha h200 (by decide) (show (ops e a)[50]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 24)) (by rw [addRegStep,v196,((k196 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  obtain ⟨s208,h208,p204,v204,k204,m204⟩ := readAt ha he h204 (by decide) 6 5 32 (by decide) rfl
    (he.tableWord 32 (by decide) (by decide)) (by rw [((k200 5 (by decide) (by decide)).trans ((k196 5 (by decide) (by decide)).trans arg2))];exact addrPlus _ 32) (a.field 32) (he.layout 32 (by decide) (by decide))
  obtain ⟨s212,h212,p208,v208,k208,m208⟩ := register ha h208 (by decide) (show (ops e a)[52]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 32)) (by rw [addRegStep,v204,((k204 0 (by decide) (by decide)).trans ((k200 0 (by decide) (by decide)).trans ((k196 0 (by decide) (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  obtain ⟨s216,h216,p212,v212,k212,m212⟩ := readAt ha he h212 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v208];exact BitVec.add_zero _) (a.first 32) (vp.stop.value)
  obtain ⟨s220,h220,p216,v216,k216,m216⟩ := readAt ha he h216 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k212 4 (by decide) (by decide)).trans ((k208 4 (by decide) (by decide)).trans ((k204 4 (by decide) (by decide)).trans v200)))];exact BitVec.add_zero _) (a.first 24) (vp.start.value)
  obtain ⟨s224,h224,p220,v220,k220,m220⟩ := register ha h220 (by decide) (show (ops e a)[55]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 24)) (by rw [subRegStep,((k216 6 (by decide) (by decide)).trans v212),v216,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  obtain ⟨s228,h228,p224,v224,k224,m224⟩ := readAt ha he h224 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k220 4 (by decide) (by decide)).trans ((k216 4 (by decide) (by decide)).trans ((k212 4 (by decide) (by decide)).trans ((k208 4 (by decide) (by decide)).trans ((k204 4 (by decide) (by decide)).trans v200)))))];exact addrPlus _ 8) (a.count 24) (vp.count)
  obtain ⟨s232,h232,p228,v228,k228,m228⟩ := register ha h228 (by decide) (show (ops e a)[57]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 24+a.extra)) (by rw [addRegStep,v224,((k224 3 (by decide) (by decide)).trans ((k220 3 (by decide) (by decide)).trans ((k216 3 (by decide) (by decide)).trans ((k212 3 (by decide) (by decide)).trans ((k208 3 (by decide) (by decide)).trans ((k204 3 (by decide) (by decide)).trans ((k200 3 (by decide) (by decide)).trans ((k196 3 (by decide) (by decide)).trans arg3)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
  let s236 := flags s232 (addr (a.space 24)) (addr (a.count 24+a.extra))
  have h236 : Ready e m a 59 s236 := h232.flags _ _
  have p232 := one (t:=s236) ha h232 (by decide) (show (ops e a)[58]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k228 6 (by decide) (by decide)).trans ((k224 6 (by decide) (by decide)).trans v220)),v228] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
  by_cases ok : a.count 24+a.extra ≤ a.space 24
  · simp only [ite_eq_left ok]
    let s240 := s236.advancePC
    have h240 : Ready e m a 60 s240 := h236.inc
    have p236 := one (t:=s240) ha h236 (by decide) (show (ops e a)[59]! = .bCond .CC (688) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s236.pstate = false from (condCC (addr (a.space 24)) (addr (a.count 24+a.extra))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=24) (n:=1) (by decide) (Or.inr hp) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
    have k236 : ∀ d, get s240 d = get s236 d := fun d => getPc s236 d _
    have m236 : s240.mem = s236.mem := memPC s236 _
    exact ⟨s240,⟨h240,
        ((k236 0).trans ((k228 0 (by decide) (by decide)).trans ((k224 0 (by decide) (by decide)).trans ((k220 0 (by decide) (by decide)).trans ((k216 0 (by decide) (by decide)).trans ((k212 0 (by decide) (by decide)).trans ((k208 0 (by decide) (by decide)).trans ((k204 0 (by decide) (by decide)).trans ((k200 0 (by decide) (by decide)).trans ((k196 0 (by decide) (by decide)).trans arg0)))))))))),
        ((k236 1).trans ((k228 1 (by decide) (by decide)).trans ((k224 1 (by decide) (by decide)).trans ((k220 1 (by decide) (by decide)).trans ((k216 1 (by decide) (by decide)).trans ((k212 1 (by decide) (by decide)).trans ((k208 1 (by decide) (by decide)).trans ((k204 1 (by decide) (by decide)).trans ((k200 1 (by decide) (by decide)).trans ((k196 1 (by decide) (by decide)).trans arg1)))))))))),
        ((k236 5).trans ((k228 5 (by decide) (by decide)).trans ((k224 5 (by decide) (by decide)).trans ((k220 5 (by decide) (by decide)).trans ((k216 5 (by decide) (by decide)).trans ((k212 5 (by decide) (by decide)).trans ((k208 5 (by decide) (by decide)).trans ((k204 5 (by decide) (by decide)).trans ((k200 5 (by decide) (by decide)).trans ((k196 5 (by decide) (by decide)).trans arg2)))))))))),
        ((k236 3).trans ((k228 3 (by decide) (by decide)).trans ((k224 3 (by decide) (by decide)).trans ((k220 3 (by decide) (by decide)).trans ((k216 3 (by decide) (by decide)).trans ((k212 3 (by decide) (by decide)).trans ((k208 3 (by decide) (by decide)).trans ((k204 3 (by decide) (by decide)).trans ((k200 3 (by decide) (by decide)).trans ((k196 3 (by decide) (by decide)).trans arg3)))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m236.trans (m228.trans (m224.trans (m220.trans (m216.trans (m212.trans (m208.trans (m204.trans (m200.trans m196)))))))))).trans mem⟩,
      (p196.join (p200.join (p204.join (p208.join (p212.join (p216.join (p220.join (p224.join (p228.join (p232.join p236))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s236.setPC (s236.pc+(688))
    have h924 : Ready e m a 231 s924 := h236.hop (688) (j:=231) rfl
    have p236 := one (t:=s924) ha h236 (by decide) (show (ops e a)[59]! = .bCond .CC (688) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s236.pstate = true from (condCC (addr (a.space 24)) (addr (a.count 24+a.extra))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (by simpa using vr.needLt (i:=24) (n:=1) (by decide) (Or.inr hp) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
    have k236 : ∀ d, get s924 d = get s236 d := fun d => getPc s236 d _
    have m236 : s924.mem = s236.mem := memPC s236 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m236.trans (m228.trans (m224.trans (m220.trans (m216.trans (m212.trans (m208.trans (m204.trans (m200.trans m196)))))))))).trans mem⟩,
      (p196.join (p200.join (p204.join (p208.join (p212.join (p216.join (p220.join (p224.join (p228.join (p232.join p236))))))))))⟩

end Lantern.ARM64.BlockRoom
