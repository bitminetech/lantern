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

theorem blockRegistry (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).registry s →
    ∃ t, (if a.room 8 128 a.extra then (backend e m a).balances t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksRegistry a .arm64) := by
  intro s hl hs
  let s80 := s
  obtain ⟨h80,arg0,arg1,arg2,mem⟩ := hs
  have vr := he.registry hl
  have vp := vr.validators
  have capacity : a.room 8 128 a.extra ↔ (a.count 8+a.extra)*128 ≤ a.space 8 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s84,h84,p80,v80,k80,m80⟩ := readAt ha he h80 (by decide) 3 1 264 (by decide) rfl
    (he.bodyWord (p:=a.body+264) (by omega) (by have := he.bodyHeader;omega) (by have := he.bodyAligned;omega)) (by rw [arg1];exact addrPlus _ 264) (a.extra) (show u64At m (a.body+264) = a.extra from (by rw [Args.extra,ite_eq_left hl];exact vr.deposits))
  obtain ⟨s88,h88,p84,v84,k84,m84⟩ := readAt ha he h84 (by decide) 4 5 8 (by decide) rfl
    (he.tableWord 8 (by decide) (by decide)) (by rw [((k80 5 (by decide) (by decide)).trans arg2)];exact addrPlus _ 8) (a.field 8) (he.layout 8 (by decide) (by decide))
  obtain ⟨s92,h92,p88,v88,k88,m88⟩ := register ha h88 (by decide) (show (ops e a)[22]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 8)) (by rw [addRegStep,v84,((k84 0 (by decide) (by decide)).trans ((k80 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h88.pc,h88.sp,rfl,rfl⟩)
  obtain ⟨s96,h96,p92,v92,k92,m92⟩ := readAt ha he h92 (by decide) 6 5 16 (by decide) rfl
    (he.tableWord 16 (by decide) (by decide)) (by rw [((k88 5 (by decide) (by decide)).trans ((k84 5 (by decide) (by decide)).trans ((k80 5 (by decide) (by decide)).trans arg2)))];exact addrPlus _ 16) (a.field 16) (he.layout 16 (by decide) (by decide))
  obtain ⟨s100,h100,p96,v96,k96,m96⟩ := register ha h96 (by decide) (show (ops e a)[24]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 16)) (by rw [addRegStep,v92,((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans ((k80 0 (by decide) (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h96.pc,h96.sp,rfl,rfl⟩)
  obtain ⟨s104,h104,p100,v100,k100,m100⟩ := readAt ha he h100 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v96];exact BitVec.add_zero _) (a.first 16) (vp.stop.value)
  obtain ⟨s108,h108,p104,v104,k104,m104⟩ := readAt ha he h104 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k100 4 (by decide) (by decide)).trans ((k96 4 (by decide) (by decide)).trans ((k92 4 (by decide) (by decide)).trans v88)))];exact BitVec.add_zero _) (a.first 8) (vp.start.value)
  obtain ⟨s112,h112,p108,v108,k108,m108⟩ := register ha h108 (by decide) (show (ops e a)[27]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 8)) (by rw [subRegStep,((k104 6 (by decide) (by decide)).trans v100),v104,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  obtain ⟨s116,h116,p112,v112,k112,m112⟩ := readAt ha he h112 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k108 4 (by decide) (by decide)).trans ((k104 4 (by decide) (by decide)).trans ((k100 4 (by decide) (by decide)).trans ((k96 4 (by decide) (by decide)).trans ((k92 4 (by decide) (by decide)).trans v88)))))];exact addrPlus _ 8) (a.count 8) (vp.count)
  obtain ⟨s120,h120,p116,v116,k116,m116⟩ := register ha h116 (by decide) (show (ops e a)[29]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 8+a.extra)) (by rw [addRegStep,v112,((k112 3 (by decide) (by decide)).trans ((k108 3 (by decide) (by decide)).trans ((k104 3 (by decide) (by decide)).trans ((k100 3 (by decide) (by decide)).trans ((k96 3 (by decide) (by decide)).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans v80)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  obtain ⟨s124,h124,p120,v120,k120,m120⟩ := register ha h120 (by decide) (show (ops e a)[30]! = movZ 4 0x80 from rfl) rfl rfl
    4 (by decide) (addr 128) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  obtain ⟨s128,h128,p124,v124,k124,m124⟩ := register ha h124 (by decide) (show (ops e a)[31]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 8+a.extra)*128)) (by rw [product,((k120 7 (by decide) (by decide)).trans v116),v120,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  let s132 := flags s128 (addr (a.space 8)) (addr ((a.count 8+a.extra)*128))
  have h132 : Ready e m a 33 s132 := h128.flags _ _
  have p128 := one (t:=s132) ha h128 (by decide) (show (ops e a)[32]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k124 6 (by decide) (by decide)).trans ((k120 6 (by decide) (by decide)).trans ((k116 6 (by decide) (by decide)).trans ((k112 6 (by decide) (by decide)).trans v108)))),v124] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  by_cases ok : (a.count 8+a.extra)*128 ≤ a.space 8
  · simp only [ite_eq_left ok]
    let s136 := s132.advancePC
    have h136 : Ready e m a 34 s136 := h132.inc
    have p132 := one (t:=s136) ha h132 (by decide) (show (ops e a)[33]! = .bCond .CC (792) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s132.pstate = false from (condCC (addr (a.space 8)) (addr ((a.count 8+a.extra)*128))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=8) (n:=128) (by decide) (Or.inl (by decide)) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
    have k132 : ∀ d, get s136 d = get s132 d := fun d => getPc s132 d _
    have m132 : s136.mem = s132.mem := memPC s132 _
    exact ⟨s136,⟨h136,
        ((k132 0).trans ((k124 0 (by decide) (by decide)).trans ((k120 0 (by decide) (by decide)).trans ((k116 0 (by decide) (by decide)).trans ((k112 0 (by decide) (by decide)).trans ((k108 0 (by decide) (by decide)).trans ((k104 0 (by decide) (by decide)).trans ((k100 0 (by decide) (by decide)).trans ((k96 0 (by decide) (by decide)).trans ((k92 0 (by decide) (by decide)).trans ((k88 0 (by decide) (by decide)).trans ((k84 0 (by decide) (by decide)).trans ((k80 0 (by decide) (by decide)).trans arg0))))))))))))),
        ((k132 1).trans ((k124 1 (by decide) (by decide)).trans ((k120 1 (by decide) (by decide)).trans ((k116 1 (by decide) (by decide)).trans ((k112 1 (by decide) (by decide)).trans ((k108 1 (by decide) (by decide)).trans ((k104 1 (by decide) (by decide)).trans ((k100 1 (by decide) (by decide)).trans ((k96 1 (by decide) (by decide)).trans ((k92 1 (by decide) (by decide)).trans ((k88 1 (by decide) (by decide)).trans ((k84 1 (by decide) (by decide)).trans ((k80 1 (by decide) (by decide)).trans arg1))))))))))))),
        ((k132 5).trans ((k124 5 (by decide) (by decide)).trans ((k120 5 (by decide) (by decide)).trans ((k116 5 (by decide) (by decide)).trans ((k112 5 (by decide) (by decide)).trans ((k108 5 (by decide) (by decide)).trans ((k104 5 (by decide) (by decide)).trans ((k100 5 (by decide) (by decide)).trans ((k96 5 (by decide) (by decide)).trans ((k92 5 (by decide) (by decide)).trans ((k88 5 (by decide) (by decide)).trans ((k84 5 (by decide) (by decide)).trans ((k80 5 (by decide) (by decide)).trans arg2))))))))))))),
        ((k132 3).trans ((k124 3 (by decide) (by decide)).trans ((k120 3 (by decide) (by decide)).trans ((k116 3 (by decide) (by decide)).trans ((k112 3 (by decide) (by decide)).trans ((k108 3 (by decide) (by decide)).trans ((k104 3 (by decide) (by decide)).trans ((k100 3 (by decide) (by decide)).trans ((k96 3 (by decide) (by decide)).trans ((k92 3 (by decide) (by decide)).trans ((k88 3 (by decide) (by decide)).trans ((k84 3 (by decide) (by decide)).trans v80)))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m132.trans (m124.trans (m120.trans (m116.trans (m112.trans (m108.trans (m104.trans (m100.trans (m96.trans (m92.trans (m88.trans (m84.trans m80))))))))))))).trans mem⟩,
      (p80.join (p84.join (p88.join (p92.join (p96.join (p100.join (p104.join (p108.join (p112.join (p116.join (p120.join (p124.join (p128.join p132)))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s132.setPC (s132.pc+(792))
    have h924 : Ready e m a 231 s924 := h132.hop (792) (j:=231) rfl
    have p132 := one (t:=s924) ha h132 (by decide) (show (ops e a)[33]! = .bCond .CC (792) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s132.pstate = true from (condCC (addr (a.space 8)) (addr ((a.count 8+a.extra)*128))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=8) (n:=128) (by decide) (Or.inl (by decide)) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
    have k132 : ∀ d, get s924 d = get s132 d := fun d => getPc s132 d _
    have m132 : s924.mem = s132.mem := memPC s132 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m132.trans (m124.trans (m120.trans (m116.trans (m112.trans (m108.trans (m104.trans (m100.trans (m96.trans (m92.trans (m88.trans (m84.trans m80))))))))))))).trans mem⟩,
      (p80.join (p84.join (p88.join (p92.join (p96.join (p100.join (p104.join (p108.join (p112.join (p116.join (p120.join (p124.join (p128.join p132)))))))))))))⟩

end Lantern.ARM64.BlockRoom
