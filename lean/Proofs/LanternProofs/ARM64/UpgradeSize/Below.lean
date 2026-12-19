import LanternProofs.ARM64.UpgradeSize.Inspect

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

theorem inspectBelow (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other ≠ 0) (ac : (a.record i).activation ≠ 18446744073709551615) (cr : (a.record i).credential = 2#8) (bal : (a.record i).balance ≤ a.threshold)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .arm64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,ac,cr,Nat.not_lt.mpr bal]
  rw [ite_eq_right hz] at cur
  let s172 := s
  have h172 := cur
  let s176 := s172.advancePC
  have h176 : Ready e m a 44 s176 := h172.inc
  have p172 := one (t:=s176) ha h172 (by decide) (show (ops e a)[43]! = .cbz .W64 false (r 6) (100) from rfl) rfl rfl
    (by rw [cbz,ite_eq_right (by rw [arg3];exact notZero (by omega) (boundedCount he total))]) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have k172 : ∀ d, get s176 d = get s172 d := fun d => getPc s172 d _
  have m172 : s176.mem = s172.mem := memPC s172 _
  have hi := actBound he hz lt
  have flag : ¬addr (a.record i).activation = 18446744073709551615 := fun q => ac ((activeEq _ hi).mp q)
  obtain ⟨s180,h180,p176,v176,k176,m176⟩ := readAt ha he h176 (by decide) 9 7 104 (by decide) rfl
    (he.source.actWord he lt hz) (by rw [((k172 7).trans arg2)];exact addrPlus _ 104) ((a.record i).activation) (he.source.activation hz i lt)
  let s184 := increment s180 (addr (a.record i).activation)
  have h184 : Ready e m a 46 s184 := ⟨advancePcAt (s:=s180.setPState _) h180.pc,h180.running,h180.sp,h180.fp,h180.saved,h180.loaded,h180.read,h180.write,h180.outside,h180.perms,h180.lazy,h180.cells⟩
  have p180 := one (t:=s184) ha h180 (by decide) (show (ops e a)[45]! = .addSubImm .W64 .ADDS .xzr (r 9) 1 false from rfl) rfl rfl
    (by rw [cmn,v176]) .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  let s188 := s184.advancePC
  have h188 : Ready e m a 47 s188 := h184.inc
  have p184 := one (t:=s188) ha h184 (by decide) (show (ops e a)[46]! = .bCond .EQ (28) from rfl) rfl rfl
    (by rw [branch _ _ _ _ false (show ConditionHolds .EQ s184.pstate = false from (incFlag s180 (addr (a.record i).activation)).trans (decide_eq_false flag))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have k184 : ∀ d, get s188 d = get s184 d := fun d => getPc s184 d _
  have m184 : s188.mem = s184.mem := memPC s184 _
  obtain ⟨s192,h192,p188,v188,k188,m188⟩ := loadOne ha h188 (by decide) rfl (he.source.credWord he lt) (by rw [((k184 7).trans ((k176 7 (by decide) (by decide)).trans ((k172 7).trans arg2)))];exact addrPlus _ 48)
  rw [(congrArg (fun b : Arm64.Memory => b.read8) (m184.trans (m176.trans m172))).trans mem,he.source.credential i lt] at v188
  let s196 := flags s192 ((a.record i).credential.zeroExtend 64) (addr (2))
  have h196 : Ready e m a 49 s196 := h192.flags _ _
  have p192 := one (t:=s196) ha h192 (by decide) (show (ops e a)[48]! = .addSubImm .W64 .SUBS .xzr (r 9) 0x2 false from rfl) rfl rfl
    (by rw [cmpCount,v188] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  let s200 := s196.advancePC
  have h200 : Ready e m a 50 s200 := h196.inc
  have p196 := one (t:=s200) ha h196 (by decide) (show (ops e a)[49]! = .bCond .NE (24) from rfl) rfl rfl
    (by rw [branch _ _ _ _ false (show ConditionHolds .NE s196.pstate = false from (neFlag ((a.record i).credential.zeroExtend 64) ((2#8).zeroExtend 64)).trans (decide_eq_false (by rw [byteNe];exact (fun h => h cr))))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have k196 : ∀ d, get s200 d = get s196 d := fun d => getPc s196 d _
  have m196 : s200.mem = s196.mem := memPC s196 _
  have bh := amountBound he hz lt
  have th := thresholdBound a
  obtain ⟨s204,h204,p200,v200,k200,m200⟩ := readAt ha he h200 (by decide) 9 5 0 (by decide) rfl
    (he.source.payWord he lt hz) (by rw [((k196 5).trans ((k188 5 (by decide) (by decide)).trans ((k184 5).trans ((k176 5 (by decide) (by decide)).trans ((k172 5).trans (arg4 hz))))))];exact BitVec.add_zero _) ((a.record i).balance) (he.source.balance hz i lt)
  let s208 := flags s204 (addr ((a.record i).balance)) (addr (a.threshold))
  have h208 : Ready e m a 52 s208 := h204.flags _ _
  have p204 := one (t:=s208) ha h204 (by decide) (show (ops e a)[51]! = regOp .SUBS .xzr (r 9) (r 8) from rfl) rfl rfl
    (by rw [cmpStep,v200,((k200 8 (by decide) (by decide)).trans ((k196 8).trans ((k188 8 (by decide) (by decide)).trans ((k184 8).trans ((k176 8 (by decide) (by decide)).trans ((k172 8).trans (arg5 hz)))))))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  let s220 := s208.setPC (s208.pc+(12))
  have h220 : Ready e m a 55 s220 := h208.hop (12) (j:=55) rfl
  have p208 := one (t:=s220) ha h208 (by decide) (show (ops e a)[52]! = .bCond .LS (12) from rfl) rfl rfl
    (by rw [branch _ _ _ _ true (show ConditionHolds .LS s208.pstate = true from (leFlag (addr (a.record i).balance) (addr a.threshold)).trans (by rw [addrNat bh,addrNat th];simp [bal]))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  have k208 : ∀ d, get s220 d = get s208 d := fun d => getPc s208 d _
  have m208 : s220.mem = s208.mem := memPC s208 _
  exact ⟨s220,⟨by rw [ite_eq_right hz];exact h220,
      ((k208 2).trans ((k200 2 (by decide) (by decide)).trans ((k196 2).trans ((k188 2 (by decide) (by decide)).trans ((k184 2).trans ((k176 2 (by decide) (by decide)).trans ((k172 2).trans arg0))))))),
      ((k208 4).trans ((k200 4 (by decide) (by decide)).trans ((k196 4).trans ((k188 4 (by decide) (by decide)).trans ((k184 4).trans ((k176 4 (by decide) (by decide)).trans ((k172 4).trans arg1))))))),
      ((k208 7).trans ((k200 7 (by decide) (by decide)).trans ((k196 7).trans ((k188 7 (by decide) (by decide)).trans ((k184 7).trans ((k176 7 (by decide) (by decide)).trans ((k172 7).trans arg2))))))),
      ((k208 6).trans ((k200 6 (by decide) (by decide)).trans ((k196 6).trans ((k188 6 (by decide) (by decide)).trans ((k184 6).trans ((k176 6 (by decide) (by decide)).trans ((k172 6).trans arg3))))))),
      (fun _ => ((k208 5).trans ((k200 5 (by decide) (by decide)).trans ((k196 5).trans ((k188 5 (by decide) (by decide)).trans ((k184 5).trans ((k176 5 (by decide) (by decide)).trans ((k172 5).trans (arg4 hz))))))))),
      (fun _ => ((k208 8).trans ((k200 8 (by decide) (by decide)).trans ((k196 8).trans ((k188 8 (by decide) (by decide)).trans ((k184 8).trans ((k176 8 (by decide) (by decide)).trans ((k172 8).trans (arg5 hz))))))))),
      (congrArg (fun b : Arm64.Memory => b.read8) (m208.trans (m200.trans (m196.trans (m188.trans (m184.trans (m176.trans m172))))))).trans mem⟩,
    (p172.join (p176.join (p180.join (p184.join (p188.join (p192.join (p196.join (p200.join (p204.join p208)))))))))⟩

end Lantern.ARM64.UpgradeSize
