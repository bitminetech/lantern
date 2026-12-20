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

theorem blockConsolidations (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).consolidations s →
    ∃ t, (if a.room 80 16 a.growth.consolidations then (backend e m a).builders t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksConsolidations a .arm64) := by
  intro s hq hs
  let s488 := s
  obtain ⟨h488,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.consolidations
  have capacity : a.room 80 16 a.growth.consolidations ↔ (a.count 80+a.growth.consolidations)*2 ≤ a.space 80 / 8 := (wordCapacity a 80 2 a.growth.consolidations).symm
  simp only [capacity]
  obtain ⟨s492,h492,p488,v488,k488,m488⟩ := readAt ha he h488 (by decide) 3 2 48 (by decide) rfl
    (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (by rw [arg3];exact addrPlus _ 48) (a.growth.consolidations) (vq.cons)
  obtain ⟨s496,h496,p492,v492,k492,m492⟩ := readAt ha he h492 (by decide) 4 5 80 (by decide) rfl
    (he.tableWord 80 (by decide) (by decide)) (by rw [((k488 5 (by decide) (by decide)).trans arg2)];exact addrPlus _ 80) (a.field 80) (he.layout 80 (by decide) (by decide))
  obtain ⟨s500,h500,p496,v496,k496,m496⟩ := register ha h496 (by decide) (show (ops e a)[124]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 80)) (by rw [addRegStep,v492,((k492 0 (by decide) (by decide)).trans ((k488 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h496.pc,h496.sp,rfl,rfl⟩)
  obtain ⟨s504,h504,p500,v500,k500,m500⟩ := readAt ha he h500 (by decide) 6 5 88 (by decide) rfl
    (he.tableWord 88 (by decide) (by decide)) (by rw [((k496 5 (by decide) (by decide)).trans ((k492 5 (by decide) (by decide)).trans ((k488 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 88) (a.field 88) (he.layout 88 (by decide) (by decide))
  obtain ⟨s508,h508,p504,v504,k504,m504⟩ := register ha h504 (by decide) (show (ops e a)[126]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 88)) (by rw [addRegStep,v500,((k500 0 (by decide) (by decide)).trans ((k496 0 (by decide) (by decide)).trans ((k492 0 (by decide) (by decide)).trans ((k488 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h504.pc,h504.sp,rfl,rfl⟩)
  obtain ⟨s512,h512,p508,v508,k508,m508⟩ := readAt ha he h508 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v504];exact BitVec.add_zero _) (a.first 88) (vp.stop.value)
  obtain ⟨s516,h516,p512,v512,k512,m512⟩ := readAt ha he h512 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k508 4 (by decide) (by decide)).trans ((k504 4 (by decide) (by decide)).trans ((k500 4 (by decide) (by decide)).trans v496)))];exact BitVec.add_zero _) (a.first 80) (vp.start.value)
  obtain ⟨s520,h520,p516,v516,k516,m516⟩ := register ha h516 (by decide) (show (ops e a)[129]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 80)) (by rw [subRegStep,((k512 6 (by decide) (by decide)).trans v508),v512,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h516.pc,h516.sp,rfl,rfl⟩)
  obtain ⟨s524,h524,p520,v520,k520,m520⟩ := readAt ha he h520 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k516 4 (by decide) (by decide)).trans ((k512 4 (by decide) (by decide)).trans ((k508 4 (by decide) (by decide)).trans ((k504 4 (by decide) (by decide)).trans ((k500 4 (by decide) (by decide)).trans v496)))))];exact addrPlus _ 8) (a.count 80) (vp.count)
  obtain ⟨s528,h528,p524,v524,k524,m524⟩ := register ha h524 (by decide) (show (ops e a)[131]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 80+a.growth.consolidations)) (by rw [addRegStep,v520,((k520 3 (by decide) (by decide)).trans ((k516 3 (by decide) (by decide)).trans ((k512 3 (by decide) (by decide)).trans ((k508 3 (by decide) (by decide)).trans ((k504 3 (by decide) (by decide)).trans ((k500 3 (by decide) (by decide)).trans ((k496 3 (by decide) (by decide)).trans ((k492 3 (by decide) (by decide)).trans v488)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h524.pc,h524.sp,rfl,rfl⟩)
  obtain ⟨s532,h532,p528,v528,k528,m528⟩ := register ha h528 (by decide) (show (ops e a)[132]! = .bitfield .W64 .UBFM (r 6) (r 6) 3 63 from rfl) rfl rfl
    6 (by decide) (addr (a.space 80 / 8)) (by have hh : e.prog.evalInst (shr 6 6 3) s528 = (put s528 6 (get s528 6 >>> 3)).advancePC := Lantern.Proofs.ARM64.lantern_seen_size.lsrStep e.prog s528 6 6 3 (by decide);rw [hh,((k524 6 (by decide) (by decide)).trans ((k520 6 (by decide) (by decide)).trans v516)),rightShift _ 3 (vp.spaceLt he)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h528.pc,h528.sp,rfl,rfl⟩)
  obtain ⟨s536,h536,p532,v532,k532,m532⟩ := register ha h532 (by decide) (show (ops e a)[133]! = movZ 4 0x2 from rfl) rfl rfl
    4 (by decide) (addr 2) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h532.pc,h532.sp,rfl,rfl⟩)
  obtain ⟨s540,h540,p536,v536,k536,m536⟩ := register ha h536 (by decide) (show (ops e a)[134]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 80+a.growth.consolidations)*2)) (by rw [product,((k532 7 (by decide) (by decide)).trans ((k528 7 (by decide) (by decide)).trans v524)),v532,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h536.pc,h536.sp,rfl,rfl⟩)
  let s544 := flags s540 (addr (a.space 80 / 8)) (addr ((a.count 80+a.growth.consolidations)*2))
  have h544 : Ready e m a 136 s544 := h540.flags _ _
  have p540 := one (t:=s544) ha h540 (by decide) (show (ops e a)[135]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k536 6 (by decide) (by decide)).trans ((k532 6 (by decide) (by decide)).trans v528)),v536] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h540.pc,h540.sp,rfl,rfl⟩)
  by_cases ok : (a.count 80+a.growth.consolidations)*2 ≤ a.space 80 / 8
  · simp only [ite_eq_left ok]
    let s548 := s544.advancePC
    have h548 : Ready e m a 137 s548 := h544.inc
    have p544 := one (t:=s548) ha h544 (by decide) (show (ops e a)[136]! = .bCond .CC (380) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s544.pstate = false from (condCC (addr (a.space 80 / 8)) (addr ((a.count 80+a.growth.consolidations)*2))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need80 he vp (by have := vq.sizes.1;unfold Args.pending at this;omega))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h544.pc,h544.sp,rfl,rfl⟩)
    have k544 : ∀ d, get s548 d = get s544 d := fun d => getPc s544 d _
    have m544 : s548.mem = s544.mem := memPC s544 _
    exact ⟨s548,⟨h548,
        ((k544 0).trans ((k536 0 (by decide) (by decide)).trans ((k532 0 (by decide) (by decide)).trans ((k528 0 (by decide) (by decide)).trans ((k524 0 (by decide) (by decide)).trans ((k520 0 (by decide) (by decide)).trans ((k516 0 (by decide) (by decide)).trans ((k512 0 (by decide) (by decide)).trans ((k508 0 (by decide) (by decide)).trans ((k504 0 (by decide) (by decide)).trans ((k500 0 (by decide) (by decide)).trans ((k496 0 (by decide) (by decide)).trans ((k492 0 (by decide) (by decide)).trans ((k488 0 (by decide) (by decide)).trans arg0)))))))))))))),
        ((k544 1).trans ((k536 1 (by decide) (by decide)).trans ((k532 1 (by decide) (by decide)).trans ((k528 1 (by decide) (by decide)).trans ((k524 1 (by decide) (by decide)).trans ((k520 1 (by decide) (by decide)).trans ((k516 1 (by decide) (by decide)).trans ((k512 1 (by decide) (by decide)).trans ((k508 1 (by decide) (by decide)).trans ((k504 1 (by decide) (by decide)).trans ((k500 1 (by decide) (by decide)).trans ((k496 1 (by decide) (by decide)).trans ((k492 1 (by decide) (by decide)).trans ((k488 1 (by decide) (by decide)).trans arg1)))))))))))))),
        ((k544 5).trans ((k536 5 (by decide) (by decide)).trans ((k532 5 (by decide) (by decide)).trans ((k528 5 (by decide) (by decide)).trans ((k524 5 (by decide) (by decide)).trans ((k520 5 (by decide) (by decide)).trans ((k516 5 (by decide) (by decide)).trans ((k512 5 (by decide) (by decide)).trans ((k508 5 (by decide) (by decide)).trans ((k504 5 (by decide) (by decide)).trans ((k500 5 (by decide) (by decide)).trans ((k496 5 (by decide) (by decide)).trans ((k492 5 (by decide) (by decide)).trans ((k488 5 (by decide) (by decide)).trans arg2)))))))))))))),
        ((k544 2).trans ((k536 2 (by decide) (by decide)).trans ((k532 2 (by decide) (by decide)).trans ((k528 2 (by decide) (by decide)).trans ((k524 2 (by decide) (by decide)).trans ((k520 2 (by decide) (by decide)).trans ((k516 2 (by decide) (by decide)).trans ((k512 2 (by decide) (by decide)).trans ((k508 2 (by decide) (by decide)).trans ((k504 2 (by decide) (by decide)).trans ((k500 2 (by decide) (by decide)).trans ((k496 2 (by decide) (by decide)).trans ((k492 2 (by decide) (by decide)).trans ((k488 2 (by decide) (by decide)).trans arg3)))))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m544.trans (m536.trans (m532.trans (m528.trans (m524.trans (m520.trans (m516.trans (m512.trans (m508.trans (m504.trans (m500.trans (m496.trans (m492.trans m488)))))))))))))).trans mem⟩,
      (p488.join (p492.join (p496.join (p500.join (p504.join (p508.join (p512.join (p516.join (p520.join (p524.join (p528.join (p532.join (p536.join (p540.join p544))))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s544.setPC (s544.pc+(380))
    have h924 : Ready e m a 231 s924 := h544.hop (380) (j:=231) rfl
    have p544 := one (t:=s924) ha h544 (by decide) (show (ops e a)[136]! = .bCond .CC (380) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s544.pstate = true from (condCC (addr (a.space 80 / 8)) (addr ((a.count 80+a.growth.consolidations)*2))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.wordsLt he),addrNat (need80 he vp (by have := vq.sizes.1;unfold Args.pending at this;omega))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h544.pc,h544.sp,rfl,rfl⟩)
    have k544 : ∀ d, get s924 d = get s544 d := fun d => getPc s544 d _
    have m544 : s924.mem = s544.mem := memPC s544 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m544.trans (m536.trans (m532.trans (m528.trans (m524.trans (m520.trans (m516.trans (m512.trans (m508.trans (m504.trans (m500.trans (m496.trans (m492.trans m488)))))))))))))).trans mem⟩,
      (p488.join (p492.join (p496.join (p500.join (p504.join (p508.join (p512.join (p516.join (p520.join (p524.join (p528.join (p532.join (p536.join (p540.join p544))))))))))))))⟩

end Lantern.ARM64.BlockRoom
