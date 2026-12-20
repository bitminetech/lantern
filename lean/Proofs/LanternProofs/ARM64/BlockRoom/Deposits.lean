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

theorem blockDeposits (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).deposits s →
    ∃ t, (if a.room 64 192 a.pending then (backend e m a).withdrawals t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksDeposits a .arm64) := by
  intro s hq hs
  let s344 := s
  obtain ⟨h344,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.deposits
  have capacity : a.room 64 192 a.pending ↔ (a.count 64+a.pending)*24 ≤ a.space 64 / 8 := (wordCapacity a 64 24 a.pending).symm
  simp only [capacity]
  obtain ⟨s348,h348,p344,v344,k344,m344⟩ := register ha h344 (by decide) (show (ops e a)[86]! = regOp .ADD (r 2) (r 2) (r 1) from rfl) rfl rfl
    2 (by decide) (addr (a.body+a.field 56)) (by rw [addRegStep,arg4,arg1,BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h344.pc,h344.sp,rfl,rfl⟩)
  obtain ⟨s352,h352,p348,v348,k348,m348⟩ := readAt ha he h348 (by decide) 2 2 0 (by decide) rfl
    (he.bodyWord (by omega) (by have := vq.field;omega) (by have := he.bodyAligned;have := vq.aligned;omega)) (by rw [v344];exact BitVec.add_zero _) (a.requestOffset) (vq.offset)
  obtain ⟨s356,h356,p352,v352,k352,m352⟩ := register ha h352 (by decide) (show (ops e a)[88]! = regOp .ADD (r 2) (r 2) (r 1) from rfl) rfl rfl
    2 (by decide) (addr (a.query)) (by rw [addRegStep,v348,((k348 1 (by decide) (by decide)).trans ((k344 1 (by decide) (by decide)).trans arg1)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h352.pc,h352.sp,rfl,rfl⟩)
  obtain ⟨s360,h360,p356,v356,k356,m356⟩ := readAt ha he h356 (by decide) 4 2 16 (by decide) rfl
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [v352];exact addrPlus _ 16) (a.growth.requests) (vq.dep)
  obtain ⟨s364,h364,p360,v360,k360,m360⟩ := register ha h360 (by decide) (show (ops e a)[90]! = regOp .ADD (r 3) (r 3) (r 4) from rfl) rfl rfl
    3 (by decide) (addr (a.extra+a.growth.requests)) (by rw [addRegStep,((k356 3 (by decide) (by decide)).trans ((k352 3 (by decide) (by decide)).trans ((k348 3 (by decide) (by decide)).trans ((k344 3 (by decide) (by decide)).trans arg3)))),v356,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h360.pc,h360.sp,rfl,rfl⟩)
  obtain ⟨s368,h368,p364,v364,k364,m364⟩ := readAt ha he h364 (by decide) 4 2 48 (by decide) rfl
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [((k360 2 (by decide) (by decide)).trans ((k356 2 (by decide) (by decide)).trans v352))];exact addrPlus _ 48) (a.growth.consolidations) (vq.cons)
  obtain ⟨s372,h372,p368,v368,k368,m368⟩ := register ha h368 (by decide) (show (ops e a)[92]! = regOp .ADD (r 3) (r 3) (r 4) from rfl) rfl rfl
    3 (by decide) (addr (a.pending)) (by rw [addRegStep,((k364 3 (by decide) (by decide)).trans v360),v364,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h368.pc,h368.sp,rfl,rfl⟩)
  obtain ⟨s376,h376,p372,v372,k372,m372⟩ := readAt ha he h372 (by decide) 4 5 64 (by decide) rfl
    (he.tableWord 64 (by decide) (by decide)) (by rw [((k368 5 (by decide) (by decide)).trans ((k364 5 (by decide) (by decide)).trans ((k360 5 (by decide) (by decide)).trans ((k356 5 (by decide) (by decide)).trans ((k352 5 (by decide) (by decide)).trans ((k348 5 (by decide) (by decide)).trans ((k344 5 (by decide) (by decide)).trans arg2)))))))];exact addrPlus _ 64) (a.field 64) (he.layout 64 (by decide) (by decide))
  obtain ⟨s380,h380,p376,v376,k376,m376⟩ := register ha h376 (by decide) (show (ops e a)[94]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 64)) (by rw [addRegStep,v372,((k372 0 (by decide) (by decide)).trans ((k368 0 (by decide) (by decide)).trans ((k364 0 (by decide) (by decide)).trans ((k360 0 (by decide) (by decide)).trans ((k356 0 (by decide) (by decide)).trans ((k352 0 (by decide) (by decide)).trans ((k348 0 (by decide) (by decide)).trans ((k344 0 (by decide) (by decide)).trans arg0)))))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h376.pc,h376.sp,rfl,rfl⟩)
  obtain ⟨s384,h384,p380,v380,k380,m380⟩ := readAt ha he h380 (by decide) 6 5 72 (by decide) rfl
    (he.tableWord 72 (by decide) (by decide)) (by rw [((k376 5 (by decide) (by decide)).trans ((k372 5 (by decide) (by decide)).trans ((k368 5 (by decide) (by decide)).trans ((k364 5 (by decide) (by decide)).trans ((k360 5 (by decide) (by decide)).trans ((k356 5 (by decide) (by decide)).trans ((k352 5 (by decide) (by decide)).trans ((k348 5 (by decide) (by decide)).trans ((k344 5 (by decide) (by decide)).trans arg2)))))))))];exact addrPlus _ 72) (a.field 72) (he.layout 72 (by decide) (by decide))
  obtain ⟨s388,h388,p384,v384,k384,m384⟩ := register ha h384 (by decide) (show (ops e a)[96]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 72)) (by rw [addRegStep,v380,((k380 0 (by decide) (by decide)).trans ((k376 0 (by decide) (by decide)).trans ((k372 0 (by decide) (by decide)).trans ((k368 0 (by decide) (by decide)).trans ((k364 0 (by decide) (by decide)).trans ((k360 0 (by decide) (by decide)).trans ((k356 0 (by decide) (by decide)).trans ((k352 0 (by decide) (by decide)).trans ((k348 0 (by decide) (by decide)).trans ((k344 0 (by decide) (by decide)).trans arg0)))))))))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h384.pc,h384.sp,rfl,rfl⟩)
  obtain ⟨s392,h392,p388,v388,k388,m388⟩ := readAt ha he h388 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v384];exact BitVec.add_zero _) (a.first 72) (vp.stop.value)
  obtain ⟨s396,h396,p392,v392,k392,m392⟩ := readAt ha he h392 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k388 4 (by decide) (by decide)).trans ((k384 4 (by decide) (by decide)).trans ((k380 4 (by decide) (by decide)).trans v376)))];exact BitVec.add_zero _) (a.first 64) (vp.start.value)
  obtain ⟨s400,h400,p396,v396,k396,m396⟩ := register ha h396 (by decide) (show (ops e a)[99]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 64)) (by rw [subRegStep,((k392 6 (by decide) (by decide)).trans v388),v392,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h396.pc,h396.sp,rfl,rfl⟩)
  obtain ⟨s404,h404,p400,v400,k400,m400⟩ := readAt ha he h400 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k396 4 (by decide) (by decide)).trans ((k392 4 (by decide) (by decide)).trans ((k388 4 (by decide) (by decide)).trans ((k384 4 (by decide) (by decide)).trans ((k380 4 (by decide) (by decide)).trans v376)))))];exact addrPlus _ 8) (a.count 64) (vp.count)
  obtain ⟨s408,h408,p404,v404,k404,m404⟩ := register ha h404 (by decide) (show (ops e a)[101]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 64+a.pending)) (by rw [addRegStep,v400,((k400 3 (by decide) (by decide)).trans ((k396 3 (by decide) (by decide)).trans ((k392 3 (by decide) (by decide)).trans ((k388 3 (by decide) (by decide)).trans ((k384 3 (by decide) (by decide)).trans ((k380 3 (by decide) (by decide)).trans ((k376 3 (by decide) (by decide)).trans ((k372 3 (by decide) (by decide)).trans v368)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h404.pc,h404.sp,rfl,rfl⟩)
  obtain ⟨s412,h412,p408,v408,k408,m408⟩ := register ha h408 (by decide) (show (ops e a)[102]! = .bitfield .W64 .UBFM (r 6) (r 6) 3 63 from rfl) rfl rfl
    6 (by decide) (addr (a.space 64 / 8)) (by have hh : e.prog.evalInst (shr 6 6 3) s408 = (put s408 6 (get s408 6 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s408 6 6 3 (by decide);rw [hh,((k404 6 (by decide) (by decide)).trans ((k400 6 (by decide) (by decide)).trans v396)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h408.pc,h408.sp,rfl,rfl⟩)
  obtain ⟨s416,h416,p412,v412,k412,m412⟩ := register ha h412 (by decide) (show (ops e a)[103]! = movZ 4 0x18 from rfl) rfl rfl
    4 (by decide) (addr 24) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h412.pc,h412.sp,rfl,rfl⟩)
  obtain ⟨s420,h420,p416,v416,k416,m416⟩ := register ha h416 (by decide) (show (ops e a)[104]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 64+a.pending)*24)) (by rw [product,((k412 7 (by decide) (by decide)).trans ((k408 7 (by decide) (by decide)).trans v404)),v412,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h416.pc,h416.sp,rfl,rfl⟩)
  let s424 := flags s420 (addr (a.space 64 / 8)) (addr ((a.count 64+a.pending)*24))
  have h424 : Ready e m a 106 s424 := h420.flags _ _
  have p420 := one (t:=s424) ha h420 (by decide) (show (ops e a)[105]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k416 6 (by decide) (by decide)).trans ((k412 6 (by decide) (by decide)).trans v408)),v416] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h420.pc,h420.sp,rfl,rfl⟩)
  by_cases ok : (a.count 64+a.pending)*24 ≤ a.space 64 / 8
  · simp only [ite_eq_left ok]
    let s428 := s424.advancePC
    have h428 : Ready e m a 107 s428 := h424.inc
    have p424 := one (t:=s428) ha h424 (by decide) (show (ops e a)[106]! = .bCond .CC (500) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s424.pstate = false from (condCC (addr (a.space 64 / 8)) (addr ((a.count 64+a.pending)*24))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need64 he vp vq.sizes.1)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h424.pc,h424.sp,rfl,rfl⟩)
    have k424 : ∀ d, get s428 d = get s424 d := fun d => getPc s424 d _
    have m424 : s428.mem = s424.mem := memPC s424 _
    exact ⟨s428,⟨h428,
        ((k424 0).trans ((k416 0 (by decide) (by decide)).trans ((k412 0 (by decide) (by decide)).trans ((k408 0 (by decide) (by decide)).trans ((k404 0 (by decide) (by decide)).trans ((k400 0 (by decide) (by decide)).trans ((k396 0 (by decide) (by decide)).trans ((k392 0 (by decide) (by decide)).trans ((k388 0 (by decide) (by decide)).trans ((k384 0 (by decide) (by decide)).trans ((k380 0 (by decide) (by decide)).trans ((k376 0 (by decide) (by decide)).trans ((k372 0 (by decide) (by decide)).trans ((k368 0 (by decide) (by decide)).trans ((k364 0 (by decide) (by decide)).trans ((k360 0 (by decide) (by decide)).trans ((k356 0 (by decide) (by decide)).trans ((k352 0 (by decide) (by decide)).trans ((k348 0 (by decide) (by decide)).trans ((k344 0 (by decide) (by decide)).trans arg0)))))))))))))))))))),
        ((k424 1).trans ((k416 1 (by decide) (by decide)).trans ((k412 1 (by decide) (by decide)).trans ((k408 1 (by decide) (by decide)).trans ((k404 1 (by decide) (by decide)).trans ((k400 1 (by decide) (by decide)).trans ((k396 1 (by decide) (by decide)).trans ((k392 1 (by decide) (by decide)).trans ((k388 1 (by decide) (by decide)).trans ((k384 1 (by decide) (by decide)).trans ((k380 1 (by decide) (by decide)).trans ((k376 1 (by decide) (by decide)).trans ((k372 1 (by decide) (by decide)).trans ((k368 1 (by decide) (by decide)).trans ((k364 1 (by decide) (by decide)).trans ((k360 1 (by decide) (by decide)).trans ((k356 1 (by decide) (by decide)).trans ((k352 1 (by decide) (by decide)).trans ((k348 1 (by decide) (by decide)).trans ((k344 1 (by decide) (by decide)).trans arg1)))))))))))))))))))),
        ((k424 5).trans ((k416 5 (by decide) (by decide)).trans ((k412 5 (by decide) (by decide)).trans ((k408 5 (by decide) (by decide)).trans ((k404 5 (by decide) (by decide)).trans ((k400 5 (by decide) (by decide)).trans ((k396 5 (by decide) (by decide)).trans ((k392 5 (by decide) (by decide)).trans ((k388 5 (by decide) (by decide)).trans ((k384 5 (by decide) (by decide)).trans ((k380 5 (by decide) (by decide)).trans ((k376 5 (by decide) (by decide)).trans ((k372 5 (by decide) (by decide)).trans ((k368 5 (by decide) (by decide)).trans ((k364 5 (by decide) (by decide)).trans ((k360 5 (by decide) (by decide)).trans ((k356 5 (by decide) (by decide)).trans ((k352 5 (by decide) (by decide)).trans ((k348 5 (by decide) (by decide)).trans ((k344 5 (by decide) (by decide)).trans arg2)))))))))))))))))))),
        ((k424 2).trans ((k416 2 (by decide) (by decide)).trans ((k412 2 (by decide) (by decide)).trans ((k408 2 (by decide) (by decide)).trans ((k404 2 (by decide) (by decide)).trans ((k400 2 (by decide) (by decide)).trans ((k396 2 (by decide) (by decide)).trans ((k392 2 (by decide) (by decide)).trans ((k388 2 (by decide) (by decide)).trans ((k384 2 (by decide) (by decide)).trans ((k380 2 (by decide) (by decide)).trans ((k376 2 (by decide) (by decide)).trans ((k372 2 (by decide) (by decide)).trans ((k368 2 (by decide) (by decide)).trans ((k364 2 (by decide) (by decide)).trans ((k360 2 (by decide) (by decide)).trans ((k356 2 (by decide) (by decide)).trans v352))))))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m424.trans (m416.trans (m412.trans (m408.trans (m404.trans (m400.trans (m396.trans (m392.trans (m388.trans (m384.trans (m380.trans (m376.trans (m372.trans (m368.trans (m364.trans (m360.trans (m356.trans (m352.trans (m348.trans m344)))))))))))))))))))).trans mem⟩,
      (p344.join (p348.join (p352.join (p356.join (p360.join (p364.join (p368.join (p372.join (p376.join (p380.join (p384.join (p388.join (p392.join (p396.join (p400.join (p404.join (p408.join (p412.join (p416.join (p420.join p424))))))))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s424.setPC (s424.pc+(500))
    have h924 : Ready e m a 231 s924 := h424.hop (500) (j:=231) rfl
    have p424 := one (t:=s924) ha h424 (by decide) (show (ops e a)[106]! = .bCond .CC (500) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s424.pstate = true from (condCC (addr (a.space 64 / 8)) (addr ((a.count 64+a.pending)*24))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need64 he vp vq.sizes.1)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h424.pc,h424.sp,rfl,rfl⟩)
    have k424 : ∀ d, get s924 d = get s424 d := fun d => getPc s424 d _
    have m424 : s924.mem = s424.mem := memPC s424 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m424.trans (m416.trans (m412.trans (m408.trans (m404.trans (m400.trans (m396.trans (m392.trans (m388.trans (m384.trans (m380.trans (m376.trans (m372.trans (m368.trans (m364.trans (m360.trans (m356.trans (m352.trans (m348.trans m344)))))))))))))))))))).trans mem⟩,
      (p344.join (p348.join (p352.join (p356.join (p360.join (p364.join (p368.join (p372.join (p376.join (p380.join (p384.join (p388.join (p392.join (p396.join (p400.join (p404.join (p408.join (p412.join (p416.join (p420.join p424))))))))))))))))))))⟩

end Lantern.ARM64.BlockRoom
