import LanternProofs.ARM64.AppLineIp4.ByteStore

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

theorem writeOne (he : Entry m a) (ha : admitted e m a) (H : Core e a 19 i n s)
    (x : Byte) (xs : List Byte) (len : (x::xs).length ≤ 4)
    (hi : n < count a) (pr : Progress m a s.mem.read8 n (x::bs))
    (val : get s 13 = addr (pack (x::xs))) (tail : Trail)
    (next : ∀ s, Core e a (if pack xs ≠ 0 then 17 else 24) i (n+1) s → get s 13 = addr (pack xs) →
      Progress m a s.mem.read8 (n+1) bs → Play e m a s tail) :
    Play e m a s (quiet e 19 :: ⟨pcAt e 20,e.state.sp,[⟨true,addr (dst a+n),1⟩],none⟩ :: quiet e 21 :: quiet e 22 :: quiet e 23 :: tail) := by
  refine applyStep ha H.pc (regOp .ADD (r 14) (r 1) (r 11)) (by decide) rfl rfl 14 (by decide) (addr (a.line+(a.used+n))) (quiet e 19) ?_
    (Event.mk.injEq .. |>.mpr ⟨H.pc.pc,H.pc.sp,rfl,rfl⟩) _ ?_
  · rw [addRegStep,H.line,H.used,← BitVec.ofNat_add]
  intro s1 h1 m1 v1 r1
  refine storeByte he ha h1 x xs hi (by rw [m1];exact pr) ?_ ((r1 13 (by decide)).trans val) _ ?_
  · rw [v1,show (8 : BitVec 64) = addr 8 from rfl,← BitVec.ofNat_add,show a.line+(a.used+n)+8 = dst a+n by unfold dst;omega]
  intro s2 h2 r2 done
  refine applyStep ha h2 (immOp .ADD 11 11 1) (by decide) rfl rfl 11 (by decide) (addr (a.used+n+1)) (quiet e 21) ?_
    (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩) _ ?_
  · rw [stepPtr,show get s2 11 = _ from ((r2 11).trans ((r1 11 (by decide)).trans H.used)),show (1 : BitVec 12).zeroExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
  intro s3 h3 m3 v3 r3
  refine applyStep ha h3 (lsr 13 13 8) (by decide) rfl rfl 13 (by decide) (addr (pack xs)) (quiet e 22) ?_
    (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩) _ ?_
  · rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s3 13 (get s3 13 >>> 8)).advancePC = _
    rw [show get s3 13 = _ from ((r3 13 (by decide)).trans ((r2 13).trans ((r1 13 (by decide)).trans val))),shiftPack _ len]
  intro s4 h4 m4 v4 r4
  refine moreBytes ha h4 (pack xs) (packSmall (by simp at len;omega)) v4  (if pack xs ≠ 0 then 17 else 24) (rfl) _ ?_
  intro s5 h5 m5 r5
  refine next s5 ⟨h5,
    ((r5 0).trans ((r4 0 (by decide)).trans ((r3 0 (by decide)).trans ((r2 0).trans ((r1 0 (by decide)).trans H.ptr))))),
    ((r5 1).trans ((r4 1 (by decide)).trans ((r3 1 (by decide)).trans ((r2 1).trans ((r1 1 (by decide)).trans H.line))))),
    ((r5 10).trans ((r4 10 (by decide)).trans ((r3 10 (by decide)).trans ((r2 10).trans ((r1 10 (by decide)).trans H.ten))))),
    ((r5 11).trans ((r4 11 (by decide)).trans v3)),
    ((r5 12).trans ((r4 12 (by decide)).trans ((r3 12 (by decide)).trans ((r2 12).trans ((r1 12 (by decide)).trans H.pos)))))⟩ ((r5 13).trans v4) ?_
  rw [(m5.trans (m4.trans (m3.trans (Eq.refl s2.mem))))]
  exact done

end Lantern.ARM64.AppLineIp4
