import LanternProofs.ARM64.DbDiffer.Fast

namespace Lantern.ARM64.DbDiffer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDiffer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def mergeLog (e : Env) (a : Args) (i : Nat) (log : List Event) :=
  quiet e 21 :: quiet e 22 :: quiet e 23 :: quiet e 24 ::
  (if i+1 < a.size then quiet e 25 :: quiet e 26 :: log else log)

theorem merge (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i < a.stop) (v : BitVec 64)
    (h : Ready e a 21 s)
    (state : get s 1 = addr a.state)
    (base : get s 0 = addr a.base)
    (common : get s 9 = addr a.common)
    (size : get s 10 = addr a.size)
    (ix : get s 11 = addr (i))
    (lim : get s 12 = addr (a.start+8))
    (acc : get s 13 = v) (byte : get s 14 = delta m a i)
    (log : List Event)
    (next : ∀ t, Ready e a (if i+1 < a.stop then 14 else 27) t →
      get t 1 = addr a.state →
      get t 0 = addr a.base →
      get t 9 = addr a.common →
      get t 10 = addr a.size →
      get t 11 = addr (i+1) →
      get t 12 = addr (a.start+8) →
      get t 13 = v ||| delta m a i →
      Runs e m a t (ref m a) log) :
    Runs e m a s (ref m a) (mergeLog e a i log) := by
  have bounds := he.bounds
  have stop : a.stop = min a.size (a.start+8) := rfl
  refine putStep ha h (combine) (by decide) rfl rfl rfl 13 (by decide) (by decide)
    (v ||| delta m a i) (quiet e 21) ?_ (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · rw [orStep,acc,byte]
  intro s1 h1 val1 keep1
  refine putStep ha h1 (immOp .ADD 11 11 1) (by decide) rfl rfl rfl 11 (by decide) (by decide)
    (addr (i+1)) (quiet e 22) ?_ (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩) _ ?_
  · rw [addStep,show get s1 11 = _ from ((keep1 11 (by decide)).trans ix),show (1 : BitVec 12).zeroExtend 64 = addr 1 from rfl,← BitVec.ofNat_add]
  intro s2 h2 val2 keep2
  by_cases more : i+1 < a.size
  · rw [ite_eq_left more]
    refine cmpBranch ha h2 11 10 (by decide) rfl (.bCond .CS (12)) (12) 27 (25)
      rfl ?_ rfl _ ?_
    · right
      refine ⟨rfl,?_⟩
      rw [show get s2 11 = _ from val2,show get s2 10 = _ from ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans size)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.size < 2^64)] <;>
        split <;> first | rfl | omega
    intro s3 h3 same3
    have dest : (if i+1 < a.stop then 14 else 27) = (if i+1 < a.start+8 then 14 else 27) := by split <;> split <;> omega
    rw [dest] at next
    refine cmpBranch ha h3 11 12 (by decide) rfl (.bCond .CC (-48)) (-48) 14 (if i+1 < a.start+8 then 14 else 27)
      rfl ?_ rfl _ ?_
    · left
      refine ⟨rfl,?_⟩
      rw [show get s3 11 = _ from ((same3 11).trans val2),show get s3 12 = _ from ((same3 12).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans lim))),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.start+8 < 2^64)] <;>
        split <;> first | rfl | omega
    intro s4 h4 same4
    exact next  _ h4
      ((same4 1).trans ((same3 1).trans ((keep2 1 (by decide)).trans ((keep1 1 (by decide)).trans state))))
      ((same4 0).trans ((same3 0).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base))))
      ((same4 9).trans ((same3 9).trans ((keep2 9 (by decide)).trans ((keep1 9 (by decide)).trans common))))
      ((same4 10).trans ((same3 10).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans size))))
      ((same4 11).trans ((same3 11).trans val2))
      ((same4 12).trans ((same3 12).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans lim))))
      ((same4 13).trans ((same3 13).trans ((keep2 13 (by decide)).trans val1)))
  · rw [ite_eq_right more]
    refine cmpBranch ha h2 11 10 (by decide) rfl (.bCond .CS (12)) (12) 27 (27)
      rfl ?_ rfl _ ?_
    · right
      refine ⟨rfl,?_⟩
      rw [show get s2 11 = _ from val2,show get s2 10 = _ from ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans size)),BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i+1 < 2^64),Nat.mod_eq_of_lt (by omega : a.size < 2^64)] <;>
        split <;> first | rfl | omega
    intro s3 h3 same3
    rw [ite_eq_right (by omega : ¬i+1 < a.stop)] at next
    exact next  _ h3
      ((same3 1).trans ((keep2 1 (by decide)).trans ((keep1 1 (by decide)).trans state)))
      ((same3 0).trans ((keep2 0 (by decide)).trans ((keep1 0 (by decide)).trans base)))
      ((same3 9).trans ((keep2 9 (by decide)).trans ((keep1 9 (by decide)).trans common)))
      ((same3 10).trans ((keep2 10 (by decide)).trans ((keep1 10 (by decide)).trans size)))
      ((same3 11).trans val2)
      ((same3 12).trans ((keep2 12 (by decide)).trans ((keep1 12 (by decide)).trans lim)))
      ((same3 13).trans ((keep2 13 (by decide)).trans val1))

end Lantern.ARM64.DbDiffer
