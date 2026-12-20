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

theorem blockBalances (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).balances s →
    ∃ t, (if a.room 16 8 a.extra then (backend e m a).phase t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBalances a .arm64) := by
  intro s hl hs
  let s136 := s
  obtain ⟨h136,arg0,arg1,arg2,arg3,mem⟩ := hs
  have vr := he.registry hl
  have vp := vr.balances
  have capacity : a.room 16 8 a.extra ↔ (a.count 16+a.extra)*8 ≤ a.space 16 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s140,h140,p136,v136,k136,m136⟩ := readAt ha he h136 (by decide) 4 5 16 (by decide) rfl
    (he.tableWord 16 (by decide) (by decide)) (by rw [arg2];exact addrPlus _ 16) (a.field 16) (he.layout 16 (by decide) (by decide))
  obtain ⟨s144,h144,p140,v140,k140,m140⟩ := register ha h140 (by decide) (show (ops e a)[35]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 16)) (by rw [addRegStep,v136,((k136 0 (by decide) (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h140.pc,h140.sp,rfl,rfl⟩)
  obtain ⟨s148,h148,p144,v144,k144,m144⟩ := readAt ha he h144 (by decide) 6 5 24 (by decide) rfl
    (he.tableWord 24 (by decide) (by decide)) (by rw [((k140 5 (by decide) (by decide)).trans ((k136 5 (by decide) (by decide)).trans arg2))];exact addrPlus _ 24) (a.field 24) (he.layout 24 (by decide) (by decide))
  obtain ⟨s152,h152,p148,v148,k148,m148⟩ := register ha h148 (by decide) (show (ops e a)[37]! = regOp .ADD (r 6) (r 6) (r 0) from rfl) rfl rfl
    6 (by decide) (addr (a.slot 24)) (by rw [addRegStep,v144,((k144 0 (by decide) (by decide)).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  obtain ⟨s156,h156,p152,v152,k152,m152⟩ := readAt ha he h152 (by decide) 6 6 0 (by decide) rfl
    (vp.stop.word he) (by rw [v148];exact BitVec.add_zero _) (a.first 24) (vp.stop.value)
  obtain ⟨s160,h160,p156,v156,k156,m156⟩ := readAt ha he h156 (by decide) 7 4 0 (by decide) rfl
    (vp.start.word he) (by rw [((k152 4 (by decide) (by decide)).trans ((k148 4 (by decide) (by decide)).trans ((k144 4 (by decide) (by decide)).trans v140)))];exact BitVec.add_zero _) (a.first 16) (vp.start.value)
  obtain ⟨s164,h164,p160,v160,k160,m160⟩ := register ha h160 (by decide) (show (ops e a)[40]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.space 16)) (by rw [subRegStep,((k156 6 (by decide) (by decide)).trans v152),v156,addrMinus (vp.ordered)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h160.pc,h160.sp,rfl,rfl⟩)
  obtain ⟨s168,h168,p164,v164,k164,m164⟩ := readAt ha he h164 (by decide) 7 4 8 (by decide) rfl
    (vp.word he) (by rw [((k160 4 (by decide) (by decide)).trans ((k156 4 (by decide) (by decide)).trans ((k152 4 (by decide) (by decide)).trans ((k148 4 (by decide) (by decide)).trans ((k144 4 (by decide) (by decide)).trans v140)))))];exact addrPlus _ 8) (a.count 16) (vp.count)
  obtain ⟨s172,h172,p168,v168,k168,m168⟩ := register ha h168 (by decide) (show (ops e a)[42]! = regOp .ADD (r 7) (r 7) (r 3) from rfl) rfl rfl
    7 (by decide) (addr (a.count 16+a.extra)) (by rw [addRegStep,v164,((k164 3 (by decide) (by decide)).trans ((k160 3 (by decide) (by decide)).trans ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans ((k148 3 (by decide) (by decide)).trans ((k144 3 (by decide) (by decide)).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans arg3)))))))),addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  obtain ⟨s176,h176,p172,v172,k172,m172⟩ := register ha h172 (by decide) (show (ops e a)[43]! = movZ 4 0x8 from rfl) rfl rfl
    4 (by decide) (addr 8) (by exact movZStep ..) .none (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  obtain ⟨s180,h180,p176,v176,k176,m176⟩ := register ha h176 (by decide) (show (ops e a)[44]! = .dataProc3 .W64 .MADD (r 7) (r 7) (r 4) .xzr from rfl) rfl rfl
    7 (by decide) (addr ((a.count 16+a.extra)*8)) (by rw [product,((k172 7 (by decide) (by decide)).trans v168),v172,addrMul] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h176.pc,h176.sp,rfl,rfl⟩)
  let s184 := flags s180 (addr (a.space 16)) (addr ((a.count 16+a.extra)*8))
  have h184 : Ready e m a 46 s184 := h180.flags _ _
  have p180 := one (t:=s184) ha h180 (by decide) (show (ops e a)[45]! = regOp .SUBS .xzr (r 6) (r 7) from rfl) rfl rfl
    (by rw [cmpStep,((k176 6 (by decide) (by decide)).trans ((k172 6 (by decide) (by decide)).trans ((k168 6 (by decide) (by decide)).trans ((k164 6 (by decide) (by decide)).trans v160)))),v176] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  by_cases ok : (a.count 16+a.extra)*8 ≤ a.space 16
  · simp only [ite_eq_left ok]
    let s188 := s184.advancePC
    have h188 : Ready e m a 47 s188 := h184.inc
    have p184 := one (t:=s188) ha h184 (by decide) (show (ops e a)[46]! = .bCond .CC (740) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s184.pstate = false from (condCC (addr (a.space 16)) (addr ((a.count 16+a.extra)*8))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=16) (n:=8) (by decide) (Or.inl (by decide)) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
    have k184 : ∀ d, get s188 d = get s184 d := fun d => getPc s184 d _
    have m184 : s188.mem = s184.mem := memPC s184 _
    exact ⟨s188,⟨h188,
        ((k184 0).trans ((k176 0 (by decide) (by decide)).trans ((k172 0 (by decide) (by decide)).trans ((k168 0 (by decide) (by decide)).trans ((k164 0 (by decide) (by decide)).trans ((k160 0 (by decide) (by decide)).trans ((k156 0 (by decide) (by decide)).trans ((k152 0 (by decide) (by decide)).trans ((k148 0 (by decide) (by decide)).trans ((k144 0 (by decide) (by decide)).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans arg0)))))))))))),
        ((k184 1).trans ((k176 1 (by decide) (by decide)).trans ((k172 1 (by decide) (by decide)).trans ((k168 1 (by decide) (by decide)).trans ((k164 1 (by decide) (by decide)).trans ((k160 1 (by decide) (by decide)).trans ((k156 1 (by decide) (by decide)).trans ((k152 1 (by decide) (by decide)).trans ((k148 1 (by decide) (by decide)).trans ((k144 1 (by decide) (by decide)).trans ((k140 1 (by decide) (by decide)).trans ((k136 1 (by decide) (by decide)).trans arg1)))))))))))),
        ((k184 5).trans ((k176 5 (by decide) (by decide)).trans ((k172 5 (by decide) (by decide)).trans ((k168 5 (by decide) (by decide)).trans ((k164 5 (by decide) (by decide)).trans ((k160 5 (by decide) (by decide)).trans ((k156 5 (by decide) (by decide)).trans ((k152 5 (by decide) (by decide)).trans ((k148 5 (by decide) (by decide)).trans ((k144 5 (by decide) (by decide)).trans ((k140 5 (by decide) (by decide)).trans ((k136 5 (by decide) (by decide)).trans arg2)))))))))))),
        ((k184 3).trans ((k176 3 (by decide) (by decide)).trans ((k172 3 (by decide) (by decide)).trans ((k168 3 (by decide) (by decide)).trans ((k164 3 (by decide) (by decide)).trans ((k160 3 (by decide) (by decide)).trans ((k156 3 (by decide) (by decide)).trans ((k152 3 (by decide) (by decide)).trans ((k148 3 (by decide) (by decide)).trans ((k144 3 (by decide) (by decide)).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans arg3)))))))))))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m184.trans (m176.trans (m172.trans (m168.trans (m164.trans (m160.trans (m156.trans (m152.trans (m148.trans (m144.trans (m140.trans m136)))))))))))).trans mem⟩,
      (p136.join (p140.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join (p168.join (p172.join (p176.join (p180.join p184))))))))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s184.setPC (s184.pc+(740))
    have h924 : Ready e m a 231 s924 := h184.hop (740) (j:=231) rfl
    have p184 := one (t:=s924) ha h184 (by decide) (show (ops e a)[46]! = .bCond .CC (740) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s184.pstate = true from (condCC (addr (a.space 16)) (addr ((a.count 16+a.extra)*8))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (vp.spaceLt he),addrNat (vr.needLt (i:=16) (n:=8) (by decide) (Or.inl (by decide)) (by decide))];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
    have k184 : ∀ d, get s924 d = get s184 d := fun d => getPc s184 d _
    have m184 : s924.mem = s184.mem := memPC s184 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m184.trans (m176.trans (m172.trans (m168.trans (m164.trans (m160.trans (m156.trans (m152.trans (m148.trans (m144.trans (m140.trans m136)))))))))))).trans mem⟩,
      (p136.join (p140.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join (p168.join (p172.join (p176.join (p180.join p184))))))))))))⟩

end Lantern.ARM64.BlockRoom
