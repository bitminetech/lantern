import LanternProofs.RISCV64.SeenSuperset.Access

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000
variable {ans : Nat} {xs : List Nat}

variable {fuel : Nat} {l : List Event}

theorem bitsSafe (he : Entry m a) (hi : i < count m a) (hm : Matches m a i)
    (p : Check m a i j k ans) (ok : Safe e a l fuel) :
    Safe e a (byteLog e m a i ans j k ++ l) (fuel+10*k+8) := by
  induction p with
  | done => exact (ok.skip 122).extendFuel (by omega)
  | fail hj _ => exact ((((((((ok.skip 150).skip 146).skip 142).octet 138 _ (he.bitsByte hj)).skip 134).octet 130 _ (he.priorByte hi hm hj)).skip 126).skip 122).extendFuel (by omega)
  | more hj _ _ ih =>
    simp only [byteLog,List.append_assoc]
    have h := ih
    exact ((((((((((h.skip 156).skip 154).skip 150).skip 146).skip 142).octet 138 _ (he.bitsByte hj)).skip 134).octet 130 _ (he.priorByte hi hm hj)).skip 126).skip 122).extendFuel (by omega)

attribute [local irreducible] u64At readLE same Matches in
theorem loopSafe (e : Env) (he : Entry m a) (p : Scan m a i xs ans) :
    Safe e a (loopLog e m a ans i xs) (8 + (48 + 12 * span a) * (count m a - i)) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have out : Access a true (addr a.out) :=
    fun _ hj => cwWithin he.outFit (by decide : 0+8 ≤ 8) hj
  induction p with
  | done =>
    exact ((((nil.skip 172).skip 170).store 166 _ out).skip 10).extendFuel (by omega)
  | @skip i t v hi hm next ih =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((ih.skip 164).skip 162).skip 158)
    have h := compareSafe he hi h
    exact (h.skip 10).extendFuel (by omega)
  | @fail i t v k hi hm chk next ih =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((ih.skip 164).skip 162).skip 158)
    have bound : k ≤ span a := by simpa using chk.correct.1
    have h := bitsSafe he hi hm chk h
    have h := ((((h.skip 120).skip 116).skip 114).load 110 _ (selAccess he 24 (by decide)))
    have h := compareSafe he hi h
    exact (h.skip 10).extendFuel (by omega)
  | @hit i k hi hm chk =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,hm,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := ((((nil.skip 182).skip 180).store 176 _ out).skip 174)
    have bound : k ≤ span a := by simpa using chk.correct.1
    have h := bitsSafe he hi hm chk h
    have h := ((((h.skip 120).skip 116).skip 114).load 110 _ (selAccess he 24 (by decide)))
    have h := compareSafe he hi h
    exact (h.skip 10).extendFuel (by omega)

theorem safety (e : Env) (he : Entry m a) (p : Scan m a 0 xs ans) :
    Safe e a (footprint e m a xs ans) (stepBound m a) := by
  have h := loopSafe e he p
  exact (((h.skip 8).load 4 _ (headerAccess he 24 (by decide))).load 0 _ (headerAccess he 32 (by decide))).extendFuel (by unfold stepBound;rw [Nat.sub_zero];omega)

end Lantern.Proofs.RISCV64.SeenSuperset
