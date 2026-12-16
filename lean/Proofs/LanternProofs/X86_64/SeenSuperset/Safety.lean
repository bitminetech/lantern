import LanternProofs.X86_64.SeenSuperset.Access

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
variable {ans : Nat} {xs : List Nat}

variable {fuel : Nat} {l : Log} {acc : List DataAccess}

theorem bitsSafe (he : Entry m a) (hi : i < count m a) (hm : Matches m a i)
    (p : Check m a i j k ans) (ok : Safe e a l acc fuel) :
    Safe e a (byteLog e m a i ans j k ++ l) (byteData m a i ans j k ++ acc) (fuel+10*k+8) := by
  induction p with
  | done => exact ((ok.skip 115).skip 112).extendFuel (by omega)
  | fail hj _ => exact ((((((ok.skip 129).octet 125 _ (he.bitsByte hj)).skip 123).octet 117 _ (he.priorByte hi hm hj)).skip 115).skip 112).extendFuel (by omega)
  | more hj _ _ ih =>
    simp only [byteLog,byteData,List.append_assoc]
    have h := ih
    exact ((((((((h.skip 134).skip 131).skip 129).octet 125 _ (he.bitsByte hj)).skip 123).octet 117 _ (he.priorByte hi hm hj)).skip 115).skip 112).extendFuel (by omega)

attribute [local irreducible] u64At readLE same Matches in
theorem loopSafe (e : Env) (he : Entry m a) (p : Scan m a i xs ans) :
    Safe e a (loopLog e m a ans i xs) (loopData e m a ans i xs) (8 + (48 + 12 * span a) * (count m a - i)) := by
  have nil : Safe e a [] [] 0 := ⟨by simp,by simp⟩
  have out : Access a true (addr a.out) :=
    fun _ hj => cwWithin he.outFit (by decide : 0+8 ≤ 8) hj
  induction p with
  | done =>
    exact (((((nil.take 160 ⟨false,e.cpu.regs.get .rsp,8⟩ (.inl rfl)).skip 158).store 151 _ out).skip 14).skip 11).extendFuel (by omega)
  | @skip i t v hi hm next ih =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,loopData,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((ih.skip 146).skip 143).skip 136)
    have h := compareSafe he hi h
    exact ((h.skip 14).skip 11).extendFuel (by omega)
  | @fail i t v k hi hm chk next ih =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,loopData,hm,(tailZero next).1,(tailZero next).2,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((ih.skip 146).skip 143).skip 136)
    have bound : k ≤ span a := by simpa using chk.correct.1
    have h := bitsSafe he hi hm chk h
    have h := ((((h.skip 109).skip 105).skip 101).load 97 _ (selAccess he 24 (by decide)))
    have h := compareSafe he hi h
    exact ((h.skip 14).skip 11).extendFuel (by omega)
  | @hit i k hi hm chk =>
    have eq : count m a - i = count m a - (i+1)+1 := by omega
    simp only [loopLog,loopData,hm,↓reduceIte,
      List.nil_append,List.append_assoc,true_and]
    rw [eq,Nat.mul_add,Nat.mul_one]
    have h := (((nil.take 170 ⟨false,e.cpu.regs.get .rsp,8⟩ (.inl rfl)).skip 168).store 161 _ out)
    have bound : k ≤ span a := by simpa using chk.correct.1
    have h := bitsSafe he hi hm chk h
    have h := ((((h.skip 109).skip 105).skip 101).load 97 _ (selAccess he 24 (by decide)))
    have h := compareSafe he hi h
    exact ((h.skip 14).skip 11).extendFuel (by omega)

theorem safety (e : Env) (he : Entry m a) (p : Scan m a 0 xs ans) :
    Safe e a (footprint e m a xs ans) (footprintData e m a xs ans) (stepBound m a) := by
  have h := loopSafe e he p
  exact (((h.skip 8).load 4 _ (headerAccess he 24 (by decide))).load 0 _ (headerAccess he 32 (by decide))).extendFuel (by unfold stepBound;rw [Nat.sub_zero];omega)

end Lantern.X86_64.SeenSuperset
