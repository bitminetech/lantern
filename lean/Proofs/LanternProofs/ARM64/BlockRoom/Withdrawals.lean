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

theorem blockWithdrawals (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).withdrawals s →
    ∃ t, (if a.room 72 24 a.growth.withdrawals then (backend e m a).consolidations t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksWithdrawals a .arm64) := by
  intro s hq hs
  let s428 := s
  obtain ⟨h428,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.withdrawals
  have capacity : a.room 72 24 a.growth.withdrawals ↔ (a.count 72+a.growth.withdrawals)*3 ≤ a.space 72 / 8 := (wordCapacity a 72 3 a.growth.withdrawals).symm
  simp only [capacity]
  obtain ⟨s432,h432,p428,v428,k428,m428⟩ := readAt ha he h428 (by decide) 3 2 32 (by decide) rfl
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [arg3];exact addrPlus _ 32) (a.growth.withdrawals) (vq.withdraw)
  obtain ⟨s436,h436,p432,v432,k432,m432⟩ := readAt ha he h432 (by decide) 4 5 72 (by decide) rfl
    (he.tableWord 72 (by decide) (by decide)) (by rw [((k428 5 (by decide) (by decide)).trans arg2)];exact addrPlus _ 72) (a.field 72) (he.layout 72 (by decide) (by decide))
  obtain ⟨s440,h440,p436,v436,k436,m436⟩ := register ha h436 (by decide) (show (ops e a)[109]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 72)) (by rw [addRegStep,v432,((k432 0 (by decide) (by decide)).trans ((k428 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h436.pc,h436.sp,rfl,rfl⟩)
  obtain ⟨s444,h444,p440,v440,k440,m440⟩ := readAt ha he h440 (by decide) 6 5 80 (by decide) rfl
    (he.tableWord 80 (by decide) (by decide)) (by rw [((k436 5 (by decide) (by decide)).trans ((k432 5 (by decide) (by decide)).trans ((k428 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 80) (a.field 80) (he.layout 80 (by decide) (by decide))
  obtain ⟨s448,h448,p444,v444,k444,m444⟩ := register ha h444 (by decide) (show (ops e a)[111]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 80)) (by rw [addRegStep,v440,((k440 0 (by decide) (by decide)).trans ((k436 0 (by decide) (by decide)).trans ((k432 0 (by decide) (by decide)).trans ((k428 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h444.pc,h444.sp,rfl,rfl⟩)
  obtain ⟨s452,h452,p448,v448,k448,m448⟩ := readAt ha he h448 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v444];exact BitVec.add_zero _) (a.first 80) (vp.stop.value)
  obtain ⟨s456,h456,p452,v452,k452,m452⟩ := readAt ha he h452 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k448 4 (by decide) (by decide)).trans ((k444 4 (by decide) (by decide)).trans ((k440 4 (by decide) (by decide)).trans v436)))];exact BitVec.add_zero _) (a.first 72) (vp.start.value)
  obtain ⟨s460,h460,p456,v456,k456,m456⟩ := register ha h456 (by decide) (show (ops e a)[114]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 72)) (by rw [subRegStep,((k452 6 (by decide) (by decide)).trans v448),v452,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h456.pc,h456.sp,rfl,rfl⟩)
  obtain ⟨s464,h464,p460,v460,k460,m460⟩ := readAt ha he h460 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k456 4 (by decide) (by decide)).trans ((k452 4 (by decide) (by decide)).trans ((k448 4 (by decide) (by decide)).trans ((k444 4 (by decide) (by decide)).trans ((k440 4 (by decide) (by decide)).trans v436)))))];exact addrPlus _ 8) (a.count 72) (vp.count)
  obtain ⟨s468,h468,p464,v464,k464,m464⟩ := register ha h464 (by decide) (show (ops e a)[116]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 72+a.growth.withdrawals)) (by rw [addRegStep,v460,((k460 3 (by decide) (by decide)).trans ((k456 3 (by decide) (by decide)).trans ((k452 3 (by decide) (by decide)).trans ((k448 3 (by decide) (by decide)).trans ((k444 3 (by decide) (by decide)).trans ((k440 3 (by decide) (by decide)).trans ((k436 3 (by decide) (by decide)).trans ((k432 3 (by decide) (by decide)).trans v428)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h464.pc,h464.sp,rfl,rfl⟩)
  obtain ⟨s472,h472,p468,v468,k468,m468⟩ := register ha h468 (by decide) (show (ops e a)[117]! = .bitfield .W64 .UBFM (r 6) (r 6) 3 63 from rfl) rfl rfl
    6 (by decide) (addr (a.space 72 / 8)) (by have hh : e.prog.evalInst (shr 6 6 3) s468 = (put s468 6 (get s468 6 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s468 6 6 3 (by decide);rw [hh,((k464 6 (by decide) (by decide)).trans ((k460 6 (by decide) (by decide)).trans v456)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h468.pc,h468.sp,rfl,rfl⟩)
  obtain ⟨s476,h476,p472,v472,k472,m472⟩ := register ha h472 (by decide) (show (ops e a)[118]! = movZ 4 0x3 from rfl) rfl rfl
    4 (by decide) (addr 3) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h472.pc,h472.sp,rfl,rfl⟩)
  obtain ⟨s480,h480,p476,v476,k476,m476⟩ := register ha h476 (by decide) (show (ops e a)[119]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 72+a.growth.withdrawals)*3)) (by rw [product,((k472 7 (by decide) (by decide)).trans ((k468 7 (by decide) (by decide)).trans v464)),v472,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h476.pc,h476.sp,rfl,rfl⟩)
  let s484 := flags s480 (addr (a.space 72 / 8)) (addr ((a.count 72+a.growth.withdrawals)*3))
  have h484 : Ready e m a 121 s484 := h480.flags _ _
  have p480 := one (t:=s484) ha h480 (by decide) (show (ops e a)[120]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k476 6 (by decide) (by decide)).trans ((k472 6 (by decide) (by decide)).trans v468)),v476] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h480.pc,h480.sp,rfl,rfl⟩)
  by_cases ok : (a.count 72+a.growth.withdrawals)*3 ≤ a.space 72 / 8
  · simp only [ite_eq_left ok]
    let s488 := s484.advancePC
    have h488 : Ready e m a 122 s488 := h484.inc
    have p484 := one (t:=s488) ha h484 (by decide) (show (ops e a)[121]! = .bCond .CC (440) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s484.pstate = false from (condCC (addr (a.space 72 / 8)) (addr ((a.count 72+a.growth.withdrawals)*3))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need72 he vp vq.sizes.2)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h484.pc,h484.sp,rfl,rfl⟩)
    have k484 : ∀ d, get s488 d = get s484 d := fun d => getPc s484 d _
    have m484 : s488.mem = s484.mem := memPC s484 _
    exact ⟨s488,⟨h488,
        ((k484 0).trans ((k476 0 (by decide) (by decide)).trans ((k472 0 (by decide) (by decide)).trans ((k468 0 (by decide) (by decide)).trans ((k464 0 (by decide) (by decide)).trans ((k460 0 (by decide) (by decide)).trans ((k456 0 (by decide) (by decide)).trans ((k452 0 (by decide) (by decide)).trans ((k448 0 (by decide) (by decide)).trans ((k444 0 (by decide) (by decide)).trans ((k440 0 (by decide) (by decide)).trans ((k436 0 (by decide) (by decide)).trans ((k432 0 (by decide) (by decide)).trans ((k428 0 (by decide) (by decide)).trans arg0)))))))))))))),
        ((k484 1).trans ((k476 1 (by decide) (by decide)).trans ((k472 1 (by decide) (by decide)).trans ((k468 1 (by decide) (by decide)).trans ((k464 1 (by decide) (by decide)).trans ((k460 1 (by decide) (by decide)).trans ((k456 1 (by decide) (by decide)).trans ((k452 1 (by decide) (by decide)).trans ((k448 1 (by decide) (by decide)).trans ((k444 1 (by decide) (by decide)).trans ((k440 1 (by decide) (by decide)).trans ((k436 1 (by decide) (by decide)).trans ((k432 1 (by decide) (by decide)).trans ((k428 1 (by decide) (by decide)).trans arg1)))))))))))))),
        ((k484 5).trans ((k476 5 (by decide) (by decide)).trans ((k472 5 (by decide) (by decide)).trans ((k468 5 (by decide) (by decide)).trans ((k464 5 (by decide) (by decide)).trans ((k460 5 (by decide) (by decide)).trans ((k456 5 (by decide) (by decide)).trans ((k452 5 (by decide) (by decide)).trans ((k448 5 (by decide) (by decide)).trans ((k444 5 (by decide) (by decide)).trans ((k440 5 (by decide) (by decide)).trans ((k436 5 (by decide) (by decide)).trans ((k432 5 (by decide) (by decide)).trans ((k428 5 (by decide) (by decide)).trans arg2)))))))))))))),
        ((k484 2).trans ((k476 2 (by decide) (by decide)).trans ((k472 2 (by decide) (by decide)).trans ((k468 2 (by decide) (by decide)).trans ((k464 2 (by decide) (by decide)).trans ((k460 2 (by decide) (by decide)).trans ((k456 2 (by decide) (by decide)).trans ((k452 2 (by decide) (by decide)).trans ((k448 2 (by decide) (by decide)).trans ((k444 2 (by decide) (by decide)).trans ((k440 2 (by decide) (by decide)).trans ((k436 2 (by decide) (by decide)).trans ((k432 2 (by decide) (by decide)).trans ((k428 2 (by decide) (by decide)).trans arg3)))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m484.trans (m476.trans (m472.trans (m468.trans (m464.trans (m460.trans (m456.trans (m452.trans (m448.trans (m444.trans (m440.trans (m436.trans (m432.trans m428)))))))))))))).trans mem⟩,
      (p428.join (p432.join (p436.join (p440.join (p444.join (p448.join (p452.join (p456.join (p460.join (p464.join (p468.join (p472.join (p476.join (p480.join p484))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s484.setPC (s484.pc+(440))
    have h924 : Ready e m a 231 s924 := h484.hop (440) (j:=231) rfl
    have p484 := one (t:=s924) ha h484 (by decide) (show (ops e a)[121]! = .bCond .CC (440) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s484.pstate = true from (condCC (addr (a.space 72 / 8)) (addr ((a.count 72+a.growth.withdrawals)*3))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need72 he vp vq.sizes.2)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h484.pc,h484.sp,rfl,rfl⟩)
    have k484 : ∀ d, get s924 d = get s484 d := fun d => getPc s484 d _
    have m484 : s924.mem = s484.mem := memPC s484 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m484.trans (m476.trans (m472.trans (m468.trans (m464.trans (m460.trans (m456.trans (m452.trans (m448.trans (m444.trans (m440.trans (m436.trans (m432.trans m428)))))))))))))).trans mem⟩,
      (p428.join (p432.join (p436.join (p440.join (p444.join (p448.join (p452.join (p456.join (p460.join (p464.join (p468.join (p472.join (p476.join (p480.join p484))))))))))))))⟩

end Lantern.ARM64.BlockRoom
