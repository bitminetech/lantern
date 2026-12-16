import LanternProofs.ARM64.AppLineIp4.Publish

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

theorem round (ha : admitted e m a) (H : Core e a 10 i n s) (v : Nat) (hv : v < 256)
    (acc : List Byte) (val : get s 9 = addr v) (packed : get s 13 = addr (pack acc))
    (original : Arm64.Memory) (same : s.mem = original) (tail : Trail)
    (next : ∀ s, Core e a (if v/10 ≠ 0 then 10 else 17) i n s →
      get s 9 = addr (v/10) → get s 13 = addr (pack (ascii v :: acc)) →
      s.mem = original → Play e m a s tail) :
    Play e m a s (quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: tail) := by
  refine applyStep ha H.pc (divOp) (by decide) rfl rfl 14 (by decide) (addr (v/10)) (quiet e 10) ?_
    (Event.mk.injEq .. |>.mpr ⟨H.pc.pc,H.pc.sp,rfl,rfl⟩) _ ?_
  · rw [divStep,H.ten,val];change (put s 14 (addr v / addr 10)).advancePC = _;rw [divTen v (by omega)]
  intro s1 h1 m1 v1 r1
  refine applyStep ha h1 (remOp) (by decide) rfl rfl 15 (by decide) (addr (v%10)) (quiet e 11) ?_
    (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) _ ?_
  · rw [remStep,show get s1 9 = _ from ((r1 9 (by decide)).trans val),show get s1 14 = _ from v1,show get s1 10 = _ from ((r1 10 (by decide)).trans H.ten),remainder]
  intro s2 h2 m2 v2 r2
  refine applyStep ha h2 (immOp .ADD 15 15 48) (by decide) rfl rfl 15 (by decide) (addr (v%10+48)) (quiet e 12) ?_
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · rw [stepPtr,show get s2 15 = _ from v2,show (48 : BitVec 12).zeroExtend 64 = addr 48 from rfl,← BitVec.ofNat_add]
  intro s3 h3 m3 v3 r3
  refine applyStep ha h3 (lsl 13 13 8) (by decide) rfl rfl 13 (by decide) (addr (pack acc) <<< 8) (quiet e 13) ?_
    (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩) _ ?_
  · rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s3 13 (get s3 13 <<< 8)).advancePC = _
    rw [show get s3 13 = _ from ((r3 13 (by decide)).trans ((r2 13 (by decide)).trans ((r1 13 (by decide)).trans packed)))]
  intro s4 h4 m4 v4 r4
  refine applyStep ha h4 (regOp .ADD (r 13) (r 13) (r 15)) (by decide) rfl rfl 13 (by decide) (addr (pack (ascii v :: acc))) (quiet e 14) ?_
    (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,show get s4 13 = _ from v4,show get s4 15 = _ from ((r4 15 (by decide)).trans v3),pushDigit]
  intro s5 h5 m5 v5 r5
  refine applyStep ha h5 (immOp .ADD 9 14 0) (by decide) rfl rfl 9 (by decide) (addr (v/10)) (quiet e 15) ?_
    (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩) _ ?_
  · rw [stepPtr,show get s5 14 = _ from ((r5 14 (by decide)).trans ((r4 14 (by decide)).trans ((r3 14 (by decide)).trans ((r2 14 (by decide)).trans v1)))),show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
  intro s6 h6 m6 v6 r6
  refine moreDigits ha h6 (v/10) (by omega) v6  (if v/10 ≠ 0 then 10 else 17) (rfl) _ ?_
  intro s7 h7 m7 r7
  exact next s7 ⟨h7,
    ((r7 0).trans ((r6 0 (by decide)).trans ((r5 0 (by decide)).trans ((r4 0 (by decide)).trans ((r3 0 (by decide)).trans ((r2 0 (by decide)).trans ((r1 0 (by decide)).trans H.ptr))))))),
    ((r7 1).trans ((r6 1 (by decide)).trans ((r5 1 (by decide)).trans ((r4 1 (by decide)).trans ((r3 1 (by decide)).trans ((r2 1 (by decide)).trans ((r1 1 (by decide)).trans H.line))))))),
    ((r7 10).trans ((r6 10 (by decide)).trans ((r5 10 (by decide)).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10 (by decide)).trans ((r1 10 (by decide)).trans H.ten))))))),
    ((r7 11).trans ((r6 11 (by decide)).trans ((r5 11 (by decide)).trans ((r4 11 (by decide)).trans ((r3 11 (by decide)).trans ((r2 11 (by decide)).trans ((r1 11 (by decide)).trans H.used))))))),
    ((r7 12).trans ((r6 12 (by decide)).trans ((r5 12 (by decide)).trans ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12 (by decide)).trans ((r1 12 (by decide)).trans H.pos)))))))⟩ ((r7 9).trans v6) ((r7 13).trans ((r6 13 (by decide)).trans v5)) ((m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans (Eq.refl s.mem)))))))).trans same)


theorem divideAll (ha : admitted e m a) {s : State} (H : Core e a 10 i n s) (v : Nat) (hv : v < 256)
    (acc : List Byte) (val : get s 9 = addr v) (packed : get s 13 = addr (pack acc))
    (tail : Trail)
    (next : ∀ b, Core e a 17 i n b →
      get b 13 = addr (pack (digits v ++ acc)) → b.mem = s.mem →
      Play e m a b tail) :
    Play e m a s (divLog e (digits v).length tail) := by
  have len := congrArg List.length (digitsDiv v)
  rw [List.length_append,List.length_singleton] at len
  rw [len,divLog]
  refine round ha H v hv acc val packed s.mem rfl _ ?_
  intro b hb quo bytes same
  by_cases eq : v/10 = 0
  · rw [ite_eq_right (fun h => h eq)] at hb
    rw [ite_eq_left eq]
    apply next _ hb _ same
    rw [digitsDiv,ite_eq_left eq];exact bytes
  · rw [ite_eq_left eq] at hb
    rw [ite_eq_right eq]
    refine divideAll ha hb (v/10) (by omega) (ascii v :: acc) quo bytes tail ?_
    intro c hc digitsOut mem
    apply next _ hc _ (mem.trans same)
    rw [digitsDiv v,ite_eq_right eq,List.append_assoc]
    exact digitsOut
termination_by v
decreasing_by omega

end Lantern.ARM64.AppLineIp4
