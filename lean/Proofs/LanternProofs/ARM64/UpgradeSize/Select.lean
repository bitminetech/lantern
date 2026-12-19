import LanternProofs.ARM64.UpgradeSize.Report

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

theorem blockSelectList (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → (backend e m a).row h pos s →
    ∃ t, (if a.field = 0 then (backend e m a).publishAt pos t else (backend e m a).choose h pos t) ∧
      (backend e m a).segment s t (Lantern.Reference.UpgradeSize.fetch a h .arm64 ++ Lantern.Reference.UpgradeSize.selectList a h .arm64) := by
  intro s h pos cur hs
  let s16 := s
  obtain ⟨h16,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨s20,h20,p16,v16,k16,m16⟩ := readAt ha he h16 (by decide) 5 3 0 (by decide) rfl
    (cur.firstWord he) (by rw [arg3];exact BitVec.add_zero _) (0) cur.stop
  let s124 := s20.setPC (s20.pc+(104))
  have h124 : Ready e m a 31 s124 := h20.hop (104) (j:=31) rfl
  have p20 := one (t:=s124) ha h20 (by decide) (show (ops e a)[5]! = .cbz .W64 false (r 5) (104) from rfl) rfl rfl
    (by rw [cbz,ite_eq_left (by rw [v16];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  have k20 : ∀ d, get s124 d = get s20 d := fun d => getPc s20 d _
  have m20 : s124.mem = s20.mem := memPC s20 _
  obtain ⟨s128,h128,p124,v124,k124,m124⟩ := readAt ha he h124 (by decide) 5 3 8 (by decide) rfl
    (cur.endWord (i:=8) he (by decide) (by decide)) (by rw [((k20 3).trans ((k16 3 (by decide) (by decide)).trans arg3))];exact addrPlus _ 8) (a.field) cur.trailer.field
  by_cases hz : a.field = 0
  · simp only [ite_eq_left hz]
    let s272 := s128.setPC (s128.pc+(144))
    have h272 : Ready e m a 68 s272 := h128.hop (144) (j:=68) rfl
    have p128 := one (t:=s272) ha h128 (by decide) (show (ops e a)[32]! = .cbz .W64 false (r 5) (144) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v124,hz];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
    have k128 : ∀ d, get s272 d = get s128 d := fun d => getPc s128 d _
    have m128 : s272.mem = s128.mem := memPC s128 _
    exact ⟨s272,⟨h272,
        ((k128 2).trans ((k124 2 (by decide) (by decide)).trans ((k20 2).trans ((k16 2 (by decide) (by decide)).trans arg2)))),
        ((k128 4).trans ((k124 4 (by decide) (by decide)).trans ((k20 4).trans ((k16 4 (by decide) (by decide)).trans arg4)))),
        (congrArg (fun b : Arm64.Memory => b.read8) (m128.trans (m124.trans (m20.trans m16)))).trans mem⟩,
      (p16.join (p20.join (p124.join p128)))⟩
  · simp only [ite_eq_right hz]
    let s132 := s128.advancePC
    have h132 : Ready e m a 33 s132 := h128.inc
    have p128 := one (t:=s132) ha h128 (by decide) (show (ops e a)[32]! = .cbz .W64 false (r 5) (144) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v124];exact notZero (Nat.pos_of_ne_zero hz) (cur.trailer.field ▸ SaturatingSub.u64At_lt m _))]) .none (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
    have k128 : ∀ d, get s132 d = get s128 d := fun d => getPc s128 d _
    have m128 : s132.mem = s128.mem := memPC s128 _
    exact ⟨s132,⟨h132,
        ((k128 2).trans ((k124 2 (by decide) (by decide)).trans ((k20 2).trans ((k16 2 (by decide) (by decide)).trans arg2)))),
        ((k128 4).trans ((k124 4 (by decide) (by decide)).trans ((k20 4).trans ((k16 4 (by decide) (by decide)).trans arg4)))),
        ((k128 0).trans ((k124 0 (by decide) (by decide)).trans ((k20 0).trans ((k16 0 (by decide) (by decide)).trans arg0)))),
        ((k128 3).trans ((k124 3 (by decide) (by decide)).trans ((k20 3).trans ((k16 3 (by decide) (by decide)).trans arg3)))),
        ((k128 5).trans v124),
        (congrArg (fun b : Arm64.Memory => b.read8) (m128.trans (m124.trans (m20.trans m16)))).trans mem⟩,
      (p16.join (p20.join (p124.join p128)))⟩

theorem blockBeginScan (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → a.field ≠ 0 → (backend e m a).choose h pos s →
    ∃ t, (backend e m a).scan pos 0 a.count t ∧ (backend e m a).segment s t
      (source a h .arm64 ++ if a.other = 0 then [] else balances a h .arm64) := by
  intro s h pos cur ne hs
  let s132 := s
  obtain ⟨h132,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  have := he.stateAligned
  have := he.source.fit
  have := he.source.aligned
  have := he.source.otherFit
  have := he.source.otherAligned
  have ptr := he.stateWord (p:=a.state+a.field) (by omega) (by omega) (by omega)
  have len := he.stateWord (p:=a.state+a.field+8) (by omega) (by omega) (by omega)
  have funds := he.stateWord (p:=a.state+a.other) (by omega) (by omega) (by omega)
  obtain ⟨s136,h136,p132,v132,k132,m132⟩ := register ha h132 (by decide) (show (ops e a)[33]! = sumReg 5 0 5 from rfl) rfl rfl
    5 (by decide) (addr (a.state+a.field)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _;rw [addRegStep,arg2,arg4,addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  obtain ⟨s140,h140,p136,v136,k136,m136⟩ := readAt ha he h136 (by decide) 6 5 8 (by decide) rfl
    (len) (by rw [v132];exact addrPlus _ 8) (a.count) (he.source.length ne)
  obtain ⟨s144,h144,p140,v140,k140,m140⟩ := readAt ha he h140 (by decide) 7 5 0 (by decide) rfl
    (ptr) (by rw [((k136 5 (by decide) (by decide)).trans v132)];exact BitVec.add_zero _) (a.offset) (he.source.pointer ne)
  obtain ⟨s148,h148,p144,v144,k144,m144⟩ := register ha h144 (by decide) (show (ops e a)[36]! = sumReg 7 0 7 from rfl) rfl rfl
    7 (by decide) (addr (a.state+a.offset)) (by change e.prog.evalInst (regOp .ADD (r 7) (r 0) (r 7)) _ = _;rw [addRegStep,((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0 (by decide) (by decide)).trans arg2))),v140,addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  obtain ⟨s152,h152,p148,v148,k148,m148⟩ := readAt ha he h148 (by decide) 5 3 16 (by decide) rfl
    (cur.endWord (i:=16) he (by decide) (by decide)) (by rw [((k144 3 (by decide) (by decide)).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans ((k132 3 (by decide) (by decide)).trans arg3))))];exact addrPlus _ 16) (a.other) cur.trailer.other
  by_cases hz : a.other = 0
  · simp only [ite_eq_left hz]
    let s236 := s152.setPC (s152.pc+(84))
    have h236 : Ready e m a 59 s236 := h152.hop (84) (j:=59) rfl
    have p152 := one (t:=s236) ha h152 (by decide) (show (ops e a)[38]! = .cbz .W64 false (r 5) (84) from rfl) rfl rfl
      (by rw [cbz,ite_eq_left (by rw [v148,hz];rfl)]) .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
    have k152 : ∀ d, get s236 d = get s152 d := fun d => getPc s152 d _
    have m152 : s236.mem = s152.mem := memPC s152 _
    exact ⟨s236,⟨by rw [ite_eq_left hz];exact h236,
        ((k152 2).trans ((k148 2 (by decide) (by decide)).trans ((k144 2 (by decide) (by decide)).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2 (by decide) (by decide)).trans arg0)))))),
        ((k152 4).trans ((k148 4 (by decide) (by decide)).trans ((k144 4 (by decide) (by decide)).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans ((k132 4 (by decide) (by decide)).trans arg1)))))),
        (by rw [Args.item,Nat.zero_mul,Nat.add_zero];exact ((k152 7).trans ((k148 7 (by decide) (by decide)).trans v144))),
        ((k152 6).trans ((k148 6 (by decide) (by decide)).trans ((k144 6 (by decide) (by decide)).trans ((k140 6 (by decide) (by decide)).trans v136)))),
        (fun ne => False.elim (ne hz)),
        (fun ne => False.elim (ne hz)),
        (congrArg (fun b : Arm64.Memory => b.read8) (m152.trans (m148.trans (m144.trans (m140.trans (m136.trans m132)))))).trans mem⟩,
      (p132.join (p136.join (p140.join (p144.join (p148.join p152)))))⟩
  · simp only [ite_eq_right hz]
    let s156 := s152.advancePC
    have h156 : Ready e m a 39 s156 := h152.inc
    have p152 := one (t:=s156) ha h152 (by decide) (show (ops e a)[38]! = .cbz .W64 false (r 5) (84) from rfl) rfl rfl
      (by rw [cbz,ite_eq_right (by rw [v148];exact notZero (Nat.pos_of_ne_zero hz) (cur.trailer.other ▸ SaturatingSub.u64At_lt m _))]) .none (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
    have k152 : ∀ d, get s156 d = get s152 d := fun d => getPc s152 d _
    have m152 : s156.mem = s152.mem := memPC s152 _
    obtain ⟨s160,h160,p156,v156,k156,m156⟩ := register ha h156 (by decide) (show (ops e a)[39]! = sumReg 5 0 5 from rfl) rfl rfl
      5 (by decide) (addr (a.state+a.other)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _;rw [addRegStep,((k152 0).trans ((k148 0 (by decide) (by decide)).trans ((k144 0 (by decide) (by decide)).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0 (by decide) (by decide)).trans arg2)))))),((k152 5).trans v148),addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
    obtain ⟨s164,h164,p160,v160,k160,m160⟩ := readAt ha he h160 (by decide) 5 5 0 (by decide) rfl
      (funds) (by rw [v156];exact BitVec.add_zero _) (a.balances) (he.source.funds hz)
    obtain ⟨s168,h168,p164,v164,k164,m164⟩ := register ha h164 (by decide) (show (ops e a)[41]! = sumReg 5 0 5 from rfl) rfl rfl
      5 (by decide) (addr (a.state+a.balances)) (by change e.prog.evalInst (regOp .ADD (r 5) (r 0) (r 5)) _ = _;rw [addRegStep,((k160 0 (by decide) (by decide)).trans ((k156 0 (by decide) (by decide)).trans ((k152 0).trans ((k148 0 (by decide) (by decide)).trans ((k144 0 (by decide) (by decide)).trans ((k140 0 (by decide) (by decide)).trans ((k136 0 (by decide) (by decide)).trans ((k132 0 (by decide) (by decide)).trans arg2)))))))),v160,addrPlus]) .none (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
    obtain ⟨s172,h172,p168,v168,k168,m168⟩ := readAt ha he h168 (by decide) 8 3 24 (by decide) rfl
      (cur.endWord (i:=24) he (by decide) (by decide)) (by rw [((k164 3 (by decide) (by decide)).trans ((k160 3 (by decide) (by decide)).trans ((k156 3 (by decide) (by decide)).trans ((k152 3).trans ((k148 3 (by decide) (by decide)).trans ((k144 3 (by decide) (by decide)).trans ((k140 3 (by decide) (by decide)).trans ((k136 3 (by decide) (by decide)).trans ((k132 3 (by decide) (by decide)).trans arg3)))))))))];exact addrPlus _ 24) (a.threshold) cur.trailer.threshold
    exact ⟨s172,⟨by rw [ite_eq_right hz];exact h172,
        ((k168 2 (by decide) (by decide)).trans ((k164 2 (by decide) (by decide)).trans ((k160 2 (by decide) (by decide)).trans ((k156 2 (by decide) (by decide)).trans ((k152 2).trans ((k148 2 (by decide) (by decide)).trans ((k144 2 (by decide) (by decide)).trans ((k140 2 (by decide) (by decide)).trans ((k136 2 (by decide) (by decide)).trans ((k132 2 (by decide) (by decide)).trans arg0)))))))))),
        ((k168 4 (by decide) (by decide)).trans ((k164 4 (by decide) (by decide)).trans ((k160 4 (by decide) (by decide)).trans ((k156 4 (by decide) (by decide)).trans ((k152 4).trans ((k148 4 (by decide) (by decide)).trans ((k144 4 (by decide) (by decide)).trans ((k140 4 (by decide) (by decide)).trans ((k136 4 (by decide) (by decide)).trans ((k132 4 (by decide) (by decide)).trans arg1)))))))))),
        (by rw [Args.item,Nat.zero_mul,Nat.add_zero];exact ((k168 7 (by decide) (by decide)).trans ((k164 7 (by decide) (by decide)).trans ((k160 7 (by decide) (by decide)).trans ((k156 7 (by decide) (by decide)).trans ((k152 7).trans ((k148 7 (by decide) (by decide)).trans v144))))))),
        ((k168 6 (by decide) (by decide)).trans ((k164 6 (by decide) (by decide)).trans ((k160 6 (by decide) (by decide)).trans ((k156 6 (by decide) (by decide)).trans ((k152 6).trans ((k148 6 (by decide) (by decide)).trans ((k144 6 (by decide) (by decide)).trans ((k140 6 (by decide) (by decide)).trans v136)))))))),
        (fun _ => ((k168 5 (by decide) (by decide)).trans v164)),
        (fun _ => v168),
        (congrArg (fun b : Arm64.Memory => b.read8) (m168.trans (m164.trans (m160.trans (m156.trans (m152.trans (m148.trans (m144.trans (m140.trans (m136.trans m132)))))))))).trans mem⟩,
      (p132.join (p136.join (p140.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join p168)))))))))⟩

end Lantern.ARM64.UpgradeSize
