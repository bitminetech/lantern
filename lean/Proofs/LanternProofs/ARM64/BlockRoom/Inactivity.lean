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

theorem blockInactivity (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → a.fork ≠ .phase0 → (backend e m a).inactivity s →
    ∃ t, (if a.room 40 8 a.extra then (backend e m a).execution t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksInactivity a .arm64) := by
  intro s hl hp hs
  let s284 := s
  obtain ⟨h284,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := (vr.inactivity hp)
  have capacity : a.room 40 8 a.extra ↔ (a.count 40+a.extra)*8 ≤ a.space 40 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s288,h288,p284,v284,k284,m284⟩ := readAt ha he h284 (by decide) 4 5 40 (by decide) rfl
    (he.tableWord 40 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 40) (a.field 40) (he.layout 40 (by decide) (by decide))
  obtain ⟨s292,h292,p288,v288,k288,m288⟩ := register ha h288 (by decide) (show (ops e a)[72]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 40)) (by rw [addRegStep,v284,((k284 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h288.pc,h288.sp,rfl,rfl⟩)
  obtain ⟨s296,h296,p292,v292,k292,m292⟩ := readAt ha he h292 (by decide) 6 5 48 (by decide) rfl
    (he.tableWord 48 (by decide) (by decide)) (by rw [((k288 5 (by decide) (by decide)).trans ((k284 5 (by decide) (by decide)).trans arg2))];exact addrPlus _ 48) (a.field 48) (he.layout 48 (by decide) (by decide))
  obtain ⟨s300,h300,p296,v296,k296,m296⟩ := register ha h296 (by decide) (show (ops e a)[74]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 48)) (by rw [addRegStep,v292,((k292 0 (by decide) (by decide)).trans ((k288 0 (by decide) (by decide)).trans ((k284 0 (by decide) (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  obtain ⟨s304,h304,p300,v300,k300,m300⟩ := readAt ha he h300 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v296];exact BitVec.add_zero _) (a.first 48) (vp.stop.value)
  obtain ⟨s308,h308,p304,v304,k304,m304⟩ := readAt ha he h304 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k300 4 (by decide) (by decide)).trans ((k296 4 (by decide) (by decide)).trans ((k292 4 (by decide) (by decide)).trans v288)))];exact BitVec.add_zero _) (a.first 40) (vp.start.value)
  obtain ⟨s312,h312,p308,v308,k308,m308⟩ := register ha h308 (by decide) (show (ops e a)[77]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 40)) (by rw [subRegStep,((k304 6 (by decide) (by decide)).trans v300),v304,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h308.pc,h308.sp,rfl,rfl⟩)
  obtain ⟨s316,h316,p312,v312,k312,m312⟩ := readAt ha he h312 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k308 4 (by decide) (by decide)).trans ((k304 4 (by decide) (by decide)).trans ((k300 4 (by decide) (by decide)).trans ((k296 4 (by decide) (by decide)).trans ((k292 4 (by decide) (by decide)).trans v288)))))];exact addrPlus _ 8) (a.count 40) (vp.count)
  obtain ⟨s320,h320,p316,v316,k316,m316⟩ := register ha h316 (by decide) (show (ops e a)[79]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 40+a.extra)) (by rw [addRegStep,v312,((k312 3 (by decide) (by decide)).trans ((k308 3 (by decide) (by decide)).trans ((k304 3 (by decide) (by decide)).trans ((k300 3 (by decide) (by decide)).trans ((k296 3 (by decide) (by decide)).trans ((k292 3 (by decide) (by decide)).trans ((k288 3 (by decide) (by decide)).trans ((k284 3 (by decide) (by decide)).trans arg3)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h316.pc,h316.sp,rfl,rfl⟩)
  obtain ⟨s324,h324,p320,v320,k320,m320⟩ := register ha h320 (by decide) (show (ops e a)[80]! = movZ 4 0x8 from rfl) rfl rfl
    4 (by decide) (addr 8) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h320.pc,h320.sp,rfl,rfl⟩)
  obtain ⟨s328,h328,p324,v324,k324,m324⟩ := register ha h324 (by decide) (show (ops e a)[81]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 40+a.extra)*8)) (by rw [product,((k320 7 (by decide) (by decide)).trans v316),v320,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h324.pc,h324.sp,rfl,rfl⟩)
  let s332 := flags s328 (addr (a.space 40)) (addr ((a.count 40+a.extra)*8))
  have h332 : Ready e m a 83 s332 := h328.flags _ _
  have p328 := one (t:=s332) ha h328 (by decide) (show (ops e a)[82]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k324 6 (by decide) (by decide)).trans ((k320 6 (by decide) (by decide)).trans ((k316 6 (by decide) (by decide)).trans ((k312 6 (by decide) (by decide)).trans v308)))),v324] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h328.pc,h328.sp,rfl,rfl⟩)
  by_cases ok : (a.count 40+a.extra)*8 ≤ a.space 40
  · simp only [ite_eq_left ok]
    let s336 := s332.advancePC
    have h336 : Ready e m a 84 s336 := h332.inc
    have p332 := one (t:=s336) ha h332 (by decide) (show (ops e a)[83]! = .bCond .CC (592) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s332.pstate = false from (condCC (addr (a.space 40)) (addr ((a.count 40+a.extra)*8))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=40) (n:=8) (by decide) (Or.inr hp) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h332.pc,h332.sp,rfl,rfl⟩)
    have k332 : ∀ d, get s336 d = get s332 d := fun d => getPc s332 d _
    have m332 : s336.mem = s332.mem := memPC s332 _
    exact ⟨s336,⟨h336,
        ((k332 0).trans ((k324 0 (by decide) (by decide)).trans ((k320 0 (by decide) (by decide)).trans ((k316 0 (by decide) (by decide)).trans ((k312 0 (by decide) (by decide)).trans ((k308 0 (by decide) (by decide)).trans ((k304 0 (by decide) (by decide)).trans ((k300 0 (by decide) (by decide)).trans ((k296 0 (by decide) (by decide)).trans ((k292 0 (by decide) (by decide)).trans ((k288 0 (by decide) (by decide)).trans ((k284 0 (by decide) (by decide)).trans arg0)))))))))))),
        ((k332 1).trans ((k324 1 (by decide) (by decide)).trans ((k320 1 (by decide) (by decide)).trans ((k316 1 (by decide) (by decide)).trans ((k312 1 (by decide) (by decide)).trans ((k308 1 (by decide) (by decide)).trans ((k304 1 (by decide) (by decide)).trans ((k300 1 (by decide) (by decide)).trans ((k296 1 (by decide) (by decide)).trans ((k292 1 (by decide) (by decide)).trans ((k288 1 (by decide) (by decide)).trans ((k284 1 (by decide) (by decide)).trans arg1)))))))))))),
        ((k332 5).trans ((k324 5 (by decide) (by decide)).trans ((k320 5 (by decide) (by decide)).trans ((k316 5 (by decide) (by decide)).trans ((k312 5 (by decide) (by decide)).trans ((k308 5 (by decide) (by decide)).trans ((k304 5 (by decide) (by decide)).trans ((k300 5 (by decide) (by decide)).trans ((k296 5 (by decide) (by decide)).trans ((k292 5 (by decide) (by decide)).trans ((k288 5 (by decide) (by decide)).trans ((k284 5 (by decide) (by decide)).trans arg2)))))))))))),
        ((k332 3).trans ((k324 3 (by decide) (by decide)).trans ((k320 3 (by decide) (by decide)).trans ((k316 3 (by decide) (by decide)).trans ((k312 3 (by decide) (by decide)).trans ((k308 3 (by decide) (by decide)).trans ((k304 3 (by decide) (by decide)).trans ((k300 3 (by decide) (by decide)).trans ((k296 3 (by decide) (by decide)).trans ((k292 3 (by decide) (by decide)).trans ((k288 3 (by decide) (by decide)).trans ((k284 3 (by decide) (by decide)).trans arg3)))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m332.trans (m324.trans (m320.trans (m316.trans (m312.trans (m308.trans (m304.trans (m300.trans (m296.trans (m292.trans (m288.trans m284)))))))))))).trans mem⟩,
      (p284.join (p288.join (p292.join (p296.join (p300.join (p304.join (p308.join (p312.join (p316.join (p320.join (p324.join (p328.join p332))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s332.setPC (s332.pc+(592))
    have h924 : Ready e m a 231 s924 := h332.hop (592) (j:=231) rfl
    have p332 := one (t:=s924) ha h332 (by decide) (show (ops e a)[83]! = .bCond .CC (592) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s332.pstate = true from (condCC (addr (a.space 40)) (addr ((a.count 40+a.extra)*8))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=40) (n:=8) (by decide) (Or.inr hp) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h332.pc,h332.sp,rfl,rfl⟩)
    have k332 : ∀ d, get s924 d = get s332 d := fun d => getPc s332 d _
    have m332 : s924.mem = s332.mem := memPC s332 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m332.trans (m324.trans (m320.trans (m316.trans (m312.trans (m308.trans (m304.trans (m300.trans (m296.trans (m292.trans (m288.trans m284)))))))))))).trans mem⟩,
      (p284.join (p288.join (p292.join (p296.join (p300.join (p304.join (p308.join (p312.join (p316.join (p320.join (p324.join (p328.join p332))))))))))))⟩

end Lantern.ARM64.BlockRoom
