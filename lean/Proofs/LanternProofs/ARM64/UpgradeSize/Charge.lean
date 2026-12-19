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

theorem addQueued (ha : admitted e m a) {s i n pos} (hp : pos < cap) (hs : charge e m a pos i n s) :
    ∃ t, (if pos+a.width < cap then (backend e m a).advanceAt (pos+a.width) i n t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (if a.other = 0 then addB .arm64 else addD .arm64) := by
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  by_cases hz : a.other = 0
  · simp only [Args.width,ite_eq_left hz]
    rw [ite_eq_left hz] at cur
    let s252 := s
    have h252 := cur
    let s256 := adds s252 4 (addr pos) (addr 96)
    have h256 : Ready e m a 64 s256 := h252.adds 4 (by decide) (addr pos) (addr 96)
    have p252 := one (t:=s256) ha h252 (by decide) (show (ops e a)[63]! = .addSubImm .W64 .ADDS (r 4) (r 4) 0x60 false from rfl) rfl rfl
      (by rw [addRecord,arg1];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
    have v252 : get s256 4 = addr (pos+96) := by
      change get (put s252 4 (addr pos+addr 96)) 4 = _
      rw [getPutSame _ _ _ (by decide),addrPlus]
    have k252 (b : Nat) (hb : b < 31) (hne : b ≠ 4) : get s256 b = get s252 b := by
      change get (put s252 4 _) b = _
      rw [getPutOther _ _ _ _ (by intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega)]
    have m252 : s256.mem = s252.mem := rfl
    by_cases ok : pos+96 < cap
    · simp only [ite_eq_left ok]
      let s260 := s256.advancePC
      have h260 : Ready e m a 65 s260 := h256.inc
      have p256 := one (t:=s260) ha h256 (by decide) (show (ops e a)[64]! = .bCond .CS (28) from rfl) rfl rfl
        (by rw [branch _ _ _ _ false (show ConditionHolds .CS s256.pstate = false from (carry s252 4 pos 96 hp (by decide)).trans (decide_eq_false (Nat.not_le.mpr ok)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
      have k256 : ∀ d, get s260 d = get s256 d := fun d => getPc s256 d _
      have m256 : s260.mem = s256.mem := memPC s256 _
      exact ⟨s260,⟨by rw [ite_eq_left hz];exact h260,
          ((k256 2).trans ((k252 2 (by decide) (by decide)).trans arg0)),
          ((k256 4).trans v252),
          ((k256 7).trans ((k252 7 (by decide) (by decide)).trans arg2)),
          ((k256 6).trans ((k252 6 (by decide) (by decide)).trans arg3)),
          (fun ne => False.elim (ne hz)),
          (fun ne => False.elim (ne hz)),
          (congrArg (fun b : Arm64.Memory => b.read8) (m256.trans m252)).trans mem⟩,
        (p252.join p256)⟩
    · simp only [ite_eq_right ok]
      let s284 := s256.setPC (s256.pc+(28))
      have h284 : Ready e m a 71 s284 := h256.hop (28) (j:=71) rfl
      have p256 := one (t:=s284) ha h256 (by decide) (show (ops e a)[64]! = .bCond .CS (28) from rfl) rfl rfl
        (by rw [branch _ _ _ _ true (show ConditionHolds .CS s256.pstate = true from (carry s252 4 pos 96 hp (by decide)).trans (decide_eq_true (Nat.le_of_not_gt ok)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
      have k256 : ∀ d, get s284 d = get s256 d := fun d => getPc s256 d _
      have m256 : s284.mem = s256.mem := memPC s256 _
      exact ⟨s284,⟨h284,
          (congrArg (fun b : Arm64.Memory => b.read8) (m256.trans m252)).trans mem⟩,
        (p252.join p256)⟩
  · simp only [Args.width,ite_eq_right hz]
    rw [ite_eq_right hz] at cur
    let s212 := s
    have h212 := cur
    let s216 := adds s212 4 (addr pos) (addr 192)
    have h216 : Ready e m a 54 s216 := h212.adds 4 (by decide) (addr pos) (addr 192)
    have p212 := one (t:=s216) ha h212 (by decide) (show (ops e a)[53]! = .addSubImm .W64 .ADDS (r 4) (r 4) 0xc0 false from rfl) rfl rfl
      (by rw [addRecord,arg1];rfl) .none (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
    have v212 : get s216 4 = addr (pos+192) := by
      change get (put s212 4 (addr pos+addr 192)) 4 = _
      rw [getPutSame _ _ _ (by decide),addrPlus]
    have k212 (b : Nat) (hb : b < 31) (hne : b ≠ 4) : get s216 b = get s212 b := by
      change get (put s212 4 _) b = _
      rw [getPutOther _ _ _ _ (by intro e;have := congrArg BitVec.toNat e;simp only [BitVec.toNat_ofNat] at this;omega)]
    have m212 : s216.mem = s212.mem := rfl
    by_cases ok : pos+192 < cap
    · simp only [ite_eq_left ok]
      let s220 := s216.advancePC
      have h220 : Ready e m a 55 s220 := h216.inc
      have p216 := one (t:=s220) ha h216 (by decide) (show (ops e a)[54]! = .bCond .CS (68) from rfl) rfl rfl
        (by rw [branch _ _ _ _ false (show ConditionHolds .CS s216.pstate = false from (carry s212 4 pos 192 hp (by decide)).trans (decide_eq_false (Nat.not_le.mpr ok)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
      have k216 : ∀ d, get s220 d = get s216 d := fun d => getPc s216 d _
      have m216 : s220.mem = s216.mem := memPC s216 _
      exact ⟨s220,⟨by rw [ite_eq_right hz];exact h220,
          ((k216 2).trans ((k212 2 (by decide) (by decide)).trans arg0)),
          ((k216 4).trans v212),
          ((k216 7).trans ((k212 7 (by decide) (by decide)).trans arg2)),
          ((k216 6).trans ((k212 6 (by decide) (by decide)).trans arg3)),
          (fun _ => ((k216 5).trans ((k212 5 (by decide) (by decide)).trans (arg4 hz)))),
          (fun _ => ((k216 8).trans ((k212 8 (by decide) (by decide)).trans (arg5 hz)))),
          (congrArg (fun b : Arm64.Memory => b.read8) (m216.trans m212)).trans mem⟩,
        (p212.join p216)⟩
    · simp only [ite_eq_right ok]
      let s284 := s216.setPC (s216.pc+(68))
      have h284 : Ready e m a 71 s284 := h216.hop (68) (j:=71) rfl
      have p216 := one (t:=s284) ha h216 (by decide) (show (ops e a)[54]! = .bCond .CS (68) from rfl) rfl rfl
        (by rw [branch _ _ _ _ true (show ConditionHolds .CS s216.pstate = true from (carry s212 4 pos 192 hp (by decide)).trans (decide_eq_true (Nat.le_of_not_gt ok)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
      have k216 : ∀ d, get s284 d = get s216 d := fun d => getPc s216 d _
      have m216 : s284.mem = s216.mem := memPC s216 _
      exact ⟨s284,⟨h284,
          (congrArg (fun b : Arm64.Memory => b.read8) (m216.trans m212)).trans mem⟩,
        (p212.join p216)⟩

end Lantern.ARM64.UpgradeSize
