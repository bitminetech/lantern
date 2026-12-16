import LanternProofs.ARM64.AppLineIp4.Send

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

theorem widenByte (x : Byte) : x.zeroExtend 64 = addr x.toNat := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat]

theorem readPart (he : Entry m a) (ha : admitted e m a) (lt : i < 4) (H : Core e a 3 i n s)
    (pr : Progress m a s.mem.read8 n bs) (tail : Trail)
    (next : ∀ s, Core e a 10 (i+1) n s → get s 9 = addr a.ip[i]!.toNat →
      get s 13 = addr (pack (sep i)) →
      Progress m a s.mem.read8 n bs → Play e m a s tail) :
    Play e m a s (beginLog e a i tail) := by
  unfold beginLog
  have read : Readable a (addr (a.value + i)) :=
    .inl (inRange he.valueFit (by omega))
  refine applyStep ha H.pc (regOp .ADD (r 13) (r 0) (r 12)) (by decide) rfl rfl 13 (by decide) (addr (a.value + i)) (quiet e 3) ?_
    (Event.mk.injEq .. |>.mpr ⟨H.pc.pc,H.pc.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,H.ptr,H.pos,← BitVec.ofNat_add]
  intro s1 h1 m1 v1 r1
  refine applyStep ha h1 (octet 9 13) (by decide) rfl rfl 9 (by decide) (addr a.ip[i]!.toNat) (⟨pcAt e 4,e.state.sp,[⟨false,addr (a.value + i),1⟩],none⟩) ?_
    (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,(congrArg (fun q => [DataAccess.mk false q 1]) ((BitVec.add_zero _).trans v1)),rfl⟩) _ ?_
  · rw [loadOctet _ _ _ _ (by rw [v1];exact h1.read _ read),v1,m1,pr.readOctet he lt,widenByte]
  intro s2 h2 m2 v2 r2
  refine applyStep ha h2 (immOp .ADD 12 12 1) (by decide) rfl rfl 12 (by decide) (addr (i+1)) (quiet e 5) ?_
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · rw [stepPtr,show get s2 12 = _ from ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.pos)),show (1 : BitVec 12).zeroExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
  intro s3 h3 m3 v3 r3
  refine applyStep ha h3 (movZ 13 0) (by decide) rfl rfl 13 (by decide) (addr 0) (quiet e 6) ?_
    (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 13 0
  intro s4 h4 m4 v4 r4
  by_cases last : i+1 = 4
  · rw [ite_eq_left last]
    refine finalOctet ha h4 (i+1) (by omega) ((r4 12 (by decide)).trans v3)  10 (by simp [last]) _ ?_
    intro s5 h5 m5 r5
    refine next s5 ⟨h5,
      ((r5 0).trans ((r4 0 (by decide)).trans ((r3 0 (by decide)).trans ((r2 0 (by decide)).trans ((r1 0 (by decide)).trans H.ptr))))),
      ((r5 1).trans ((r4 1 (by decide)).trans ((r3 1 (by decide)).trans ((r2 1 (by decide)).trans ((r1 1 (by decide)).trans H.line))))),
      ((r5 10).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans H.ten))))),
      ((r5 11).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans H.used))))),
      ((r5 12).trans ((r4 12 (by decide)).trans v3))⟩ ((r5 9).trans ((r4 9 (by decide)).trans ((r3 9 (by decide)).trans v2))) ?_ ?_
    · rw [sep,ite_eq_left last];exact ((r5 13).trans v4)
    · rw [(m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem))))))];exact pr
  · rw [ite_eq_right last]
    refine finalOctet ha h4 (i+1) (by omega) ((r4 12 (by decide)).trans v3)  9 (by simp [last]) _ ?_
    intro s5 h5 m5 r5
    refine applyStep ha h5 (movZ 13 46) (by decide) rfl rfl 13 (by decide) (addr 46) (quiet e 9) ?_
      (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩) _ ?_
    · exact movZStep _ _ 13 46
    intro s6 h6 m6 v6 r6
    refine next s6 ⟨h6,
      ((r6 0 (by decide)).trans ((r5 0).trans ((r4 0 (by decide)).trans ((r3 0 (by decide)).trans ((r2 0 (by decide)).trans ((r1 0 (by decide)).trans H.ptr)))))),
      ((r6 1 (by decide)).trans ((r5 1).trans ((r4 1 (by decide)).trans ((r3 1 (by decide)).trans ((r2 1 (by decide)).trans ((r1 1 (by decide)).trans H.line)))))),
      ((r6 10 (by decide)).trans ((r5 10).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans H.ten)))))),
      ((r6 11 (by decide)).trans ((r5 11).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans H.used)))))),
      ((r6 12 (by decide)).trans ((r5 12).trans ((r4 12 (by decide)).trans v3)))⟩ ((r6 9 (by decide)).trans ((r5 9).trans ((r4 9 (by decide)).trans ((r3 9 (by decide)).trans v2)))) ?_ ?_
    · rw [sep,ite_eq_right last];exact v6
    · rw [(m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))))))];exact pr

end Lantern.ARM64.AppLineIp4
