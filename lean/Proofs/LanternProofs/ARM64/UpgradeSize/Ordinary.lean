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

theorem inspectOrdinary (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other = 0) (cr : (a.record i).credential ≠ 176#8)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .arm64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,cr]
  rw [ite_eq_left hz] at cur
  let s236 := s
  have h236 := cur
  let s240 := s236.advancePC
  have h240 : Ready e m a 60 s240 := h236.inc
  have p236 := one (t:=s240) ha h236 (by decide) (show (ops e a)[59]! = .cbz .W64 false (r 6) (36) from rfl) rfl rfl
    (by rw [cbz,ite_eq_right (by rw [arg3];exact notZero (by omega) (boundedCount he total))]) .none (Event.mk.injEq .. |>.mpr ⟨h236.pc,h236.sp,rfl,rfl⟩)
  have k236 : ∀ d, get s240 d = get s236 d := fun d => getPc s236 d _
  have m236 : s240.mem = s236.mem := memPC s236 _
  obtain ⟨s244,h244,p240,v240,k240,m240⟩ := loadOne ha h240 (by decide) rfl (he.source.credWord he lt) (by rw [((k236 7).trans arg2)];exact addrPlus _ 48)
  rw [(congrArg (fun b : Arm64.Memory => b.read8) m236).trans mem,he.source.credential i lt] at v240
  let s248 := flags s244 ((a.record i).credential.zeroExtend 64) (addr (176))
  have h248 : Ready e m a 62 s248 := h244.flags _ _
  have p244 := one (t:=s248) ha h244 (by decide) (show (ops e a)[61]! = .addSubImm .W64 .SUBS .xzr (r 9) 0xb0 false from rfl) rfl rfl
    (by rw [cmpCount,v240] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h244.pc,h244.sp,rfl,rfl⟩)
  let s260 := s248.setPC (s248.pc+(12))
  have h260 : Ready e m a 65 s260 := h248.hop (12) (j:=65) rfl
  have p248 := one (t:=s260) ha h248 (by decide) (show (ops e a)[62]! = .bCond .NE (12) from rfl) rfl rfl
    (by rw [branch _ _ _ _ true (show ConditionHolds .NE s248.pstate = true from (neFlag ((a.record i).credential.zeroExtend 64) ((176#8).zeroExtend 64)).trans (decide_eq_true (by rw [byteNe];exact cr)))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h248.pc,h248.sp,rfl,rfl⟩)
  have k248 : ∀ d, get s260 d = get s248 d := fun d => getPc s248 d _
  have m248 : s260.mem = s248.mem := memPC s248 _
  exact ⟨s260,⟨by rw [ite_eq_left hz];exact h260,
      ((k248 2).trans ((k240 2 (by decide) (by decide)).trans ((k236 2).trans arg0))),
      ((k248 4).trans ((k240 4 (by decide) (by decide)).trans ((k236 4).trans arg1))),
      ((k248 7).trans ((k240 7 (by decide) (by decide)).trans ((k236 7).trans arg2))),
      ((k248 6).trans ((k240 6 (by decide) (by decide)).trans ((k236 6).trans arg3))),
      (fun ne => False.elim (ne hz)),
      (fun ne => False.elim (ne hz)),
      (congrArg (fun b : Arm64.Memory => b.read8) (m248.trans (m240.trans m236))).trans mem⟩,
    (p236.join (p240.join (p244.join p248)))⟩

end Lantern.ARM64.UpgradeSize
