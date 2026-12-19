import LanternProofs.ARM64.UpgradeSize.Select

namespace Lantern.ARM64.UpgradeSize

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeSize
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

theorem blockAdvanceScan (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n pos}, (backend e m a).advanceAt pos i (n+1) s →
    ∃ t, (backend e m a).scan pos (i+1) n t ∧ (backend e m a).segment s t (scanNext .arm64 a) := by
  intro s i n pos hs
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [scanNext,ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s260 := s
    have h260 := cur
    have next : addr (a.item i) + addr 192 = addr (a.item (i+1)) := by
      rw [addrPlus,Args.item,Args.item,Nat.succ_mul,Nat.add_assoc,Args.stride,ite_eq_left hz]
    have sub : addr (n+1) - addr 1 = addr n := by rw [← addrPlus,BitVec.add_sub_cancel]
    obtain ⟨s264,h264,p260,v260,k260,m260⟩ := register ha h260 (by decide) (show (ops e a)[65]! = immOp .ADD 7 7 0xc0 from rfl) rfl rfl
      7 (by decide) (addr (a.item (i+1))) (by rw [addImm,arg2];exact congrArg (fun x => (put s260 7 x).advancePC) (next)) .none (Event.mk.injEq .. |>.mpr ⟨h260.pc,h260.sp,rfl,rfl⟩)
    obtain ⟨s268,h268,p264,v264,k264,m264⟩ := register ha h264 (by decide) (show (ops e a)[66]! = immOp .SUB 6 6 0x1 from rfl) rfl rfl
      6 (by decide) (addr (n)) (by rw [subImm,((k260 6 (by decide) (by decide)).trans arg3)];exact congrArg (fun x => (put s264 6 x).advancePC) (sub)) .none (Event.mk.injEq .. |>.mpr ⟨h264.pc,h264.sp,rfl,rfl⟩)
    let s236 := s268.setPC (s268.pc+(-32))
    have h236 : Ready e m a 59 s236 := h268.hop (-32) (j:=59) rfl
    have p268 := one (t:=s236) ha h268 (by decide) (show (ops e a)[67]! = .b (-32) from rfl) rfl rfl
      (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h268.pc,h268.sp,rfl,rfl⟩)
    have k268 : ∀ d, get s236 d = get s268 d := fun d => getPc s268 d _
    have m268 : s236.mem = s268.mem := memPC s268 _
    exact ⟨s236,⟨by rw [ite_eq_left hz];exact h236,
        ((k268 2).trans ((k264 2 (by decide) (by decide)).trans ((k260 2 (by decide) (by decide)).trans arg0))),
        ((k268 4).trans ((k264 4 (by decide) (by decide)).trans ((k260 4 (by decide) (by decide)).trans arg1))),
        ((k268 7).trans ((k264 7 (by decide) (by decide)).trans v260)),
        ((k268 6).trans v264),
        (fun ne => False.elim (ne hz)),
        (fun ne => False.elim (ne hz)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m268.trans (m264.trans m260))).trans mem⟩,
      (p260.join (p264.join p268))⟩
  · simp only [scanNext,ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s220 := s
    have h220 := cur
    have next : addr (a.item i) + addr 128 = addr (a.item (i+1)) := by
      rw [addrPlus,Args.item,Args.item,Nat.succ_mul,Nat.add_assoc,Args.stride,ite_eq_right hz]
    have sub : addr (n+1) - addr 1 = addr n := by rw [← addrPlus,BitVec.add_sub_cancel]
    have nextPay : addr (a.pay i) + addr 8 = addr (a.pay (i+1)) := by rw [addrPlus,Args.pay,Args.pay,Nat.succ_mul,Nat.add_assoc]
    obtain ⟨s224,h224,p220,v220,k220,m220⟩ := register ha h220 (by decide) (show (ops e a)[55]! = immOp .ADD 7 7 0x80 from rfl) rfl rfl
      7 (by decide) (addr (a.item (i+1))) (by rw [addImm,arg2];exact congrArg (fun x => (put s220 7 x).advancePC) (next)) .none (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
    obtain ⟨s228,h228,p224,v224,k224,m224⟩ := register ha h224 (by decide) (show (ops e a)[56]! = immOp .ADD 5 5 0x8 from rfl) rfl rfl
      5 (by decide) (addr (a.pay (i+1))) (by rw [addImm,((k220 5 (by decide) (by decide)).trans (arg4 hz))];exact congrArg (fun x => (put s224 5 x).advancePC) (nextPay)) .none (Event.mk.injEq .. |>.mpr ⟨h224.pc,h224.sp,rfl,rfl⟩)
    obtain ⟨s232,h232,p228,v228,k228,m228⟩ := register ha h228 (by decide) (show (ops e a)[57]! = immOp .SUB 6 6 0x1 from rfl) rfl rfl
      6 (by decide) (addr (n)) (by rw [subImm,((k224 6 (by decide) (by decide)).trans ((k220 6 (by decide) (by decide)).trans arg3))];exact congrArg (fun x => (put s228 6 x).advancePC) (sub)) .none (Event.mk.injEq .. |>.mpr ⟨h228.pc,h228.sp,rfl,rfl⟩)
    let s172 := s232.setPC (s232.pc+(-60))
    have h172 : Ready e m a 43 s172 := h232.hop (-60) (j:=43) rfl
    have p232 := one (t:=s172) ha h232 (by decide) (show (ops e a)[58]! = .b (-60) from rfl) rfl rfl
      (by simp [Program.evalInst,execInstWithSvc];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h232.pc,h232.sp,rfl,rfl⟩)
    have k232 : ∀ d, get s172 d = get s232 d := fun d => getPc s232 d _
    have m232 : s172.mem = s232.mem := memPC s232 _
    exact ⟨s172,⟨by rw [ite_eq_right hz];exact h172,
        ((k232 2).trans ((k228 2 (by decide) (by decide)).trans ((k224 2 (by decide) (by decide)).trans ((k220 2 (by decide) (by decide)).trans arg0)))),
        ((k232 4).trans ((k228 4 (by decide) (by decide)).trans ((k224 4 (by decide) (by decide)).trans ((k220 4 (by decide) (by decide)).trans arg1)))),
        ((k232 7).trans ((k228 7 (by decide) (by decide)).trans ((k224 7 (by decide) (by decide)).trans v220))),
        ((k232 6).trans v228),
        (fun _ => ((k232 5).trans ((k228 5 (by decide) (by decide)).trans v224))),
        (fun _ => ((k232 8).trans ((k228 8 (by decide) (by decide)).trans ((k224 8 (by decide) (by decide)).trans ((k220 8 (by decide) (by decide)).trans (arg5 hz)))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m232.trans (m228.trans (m224.trans m220)))).trans mem⟩,
      (p220.join (p224.join (p228.join p232)))⟩

end Lantern.ARM64.UpgradeSize
