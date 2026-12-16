import LanternProofs.ARM64.SeenSuperset.Access

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}

variable {ans : Nat} {xs : List Nat}

variable {fuel : Nat} {l : List Event}

theorem bitsSafe (he : Entry m a) (hi : i < count m a) (hm : Matches m a i)
    (p : Check m a i j k ans) (ok : Safe e a l fuel) :
    Safe e a (byteLog e m a i ans j k ++ l) (fuel+10*k+8) := by
  induction p with
  | done => exact ((ok.skip 41).skip 40).extendFuel (by omega)
  | fail hj _ => exact (((((((ok.skip 46).skip 45).octet 44 _ (he.bitsByte hj)).octet 43 _ (he.priorByte hi hm hj)).skip 42).skip 41).skip 40).extendFuel (by omega)
  | more hj _ _ ih =>
    simp only [byteLog,List.append_assoc]
    have h := ih
    exact (((((((((h.skip 48).skip 47).skip 46).skip 45).octet 44 _ (he.bitsByte hj)).octet 43 _ (he.priorByte hi hm hj)).skip 42).skip 41).skip 40).extendFuel (by omega)

attribute [local irreducible] u64At readLE same Matches in
theorem loopSafe (e : Env) (he : Entry m a) (p : Scan m a i xs ans) :
    Safe e a (loopLog e m a ans i xs) (8 + (48 + 12 * span a) * (count m a - i)) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have out : Access a true (addr a.out) :=
    fun _ hj => cwWithin he.outFit (by decide : 0+8 ≤ 8) hj
  induction p with
  | done =>
    exact ((((nil.skip 54).skip 53).store 52 _ out).skip 3).extendFuel (by omega)
  | @skip i t v hi hm next ih =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((ih.skip 51).skip 50).skip 49)
    have h := compareSafe he hi h
    exact (h.skip 3).extendFuel (by omega)
  | @fail i t v k hi hm chk next ih =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((ih.skip 51).skip 50).skip 49)
    have bound : k ≤ span a := by simpa using chk.correct.1
    have h := bitsSafe he hi hm chk h
    have h := ((((h.skip 39).skip 38).skip 37).load 36 _ (selAccess he 24 (by decide)))
    have h := compareSafe he hi h
    exact (h.skip 3).extendFuel (by omega)
  | @hit i k hi hm chk =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,hm,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := ((((nil.skip 58).skip 57).store 56 _ out).skip 55)
    have bound : k ≤ span a := by simpa using chk.correct.1
    have h := bitsSafe he hi hm chk h
    have h := ((((h.skip 39).skip 38).skip 37).load 36 _ (selAccess he 24 (by decide)))
    have h := compareSafe he hi h
    exact (h.skip 3).extendFuel (by omega)

theorem safety (e : Env) (he : Entry m a) (p : Scan m a 0 xs ans) :
    Safe e a (footprint e m a xs ans) (stepBound m a) := by
  have h := loopSafe e he p
  exact (((h.skip 2).load 1 _ (headerAccess he 32 (by decide))).load 0 _ (headerAccess he 24 (by decide))).extendFuel (by unfold stepBound;rw [Nat.sub_zero];omega)

end Lantern.ARM64.SeenSuperset
