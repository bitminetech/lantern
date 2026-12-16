import LanternProofs.X86_64.SeenAddBits.Access

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

theorem loopSafe (e : Env) (he : Entry m a) (len : i+n = 256) :
    Safe e a (loopLog e m a i n) (loopData e m a i n) (8*n+2) := by
  induction n generalizing i with
  | zero =>
    have nil : Safe e a [] [] 0 := ⟨by simp,by simp⟩
    exact (nil.take 131 _ (.inl rfl)).skip 129
  | succ n ih =>
    have hi : i < 256 := by omega
    have h := ih (i := i+1) (by omega)
    by_cases lt : i < span a
    · rw [loopLog,loopData];simp only [lt,↓reduceIte]
      exact ((((((((h.skip 127).skip 120).skip 117).emit 112 _ (he.byteOut hi)).octet 107 _ (he.bitsByte lt)).skip 105).skip 102).skip 100).extendFuel (by omega)
    · rw [loopLog,loopData];simp only [lt,↓reduceIte]
      exact (((((((h.skip 127).skip 120).skip 117).emit 112 _ (he.byteOut hi)).skip 105).skip 102).skip 100).extendFuel (by omega)

attribute [local irreducible] loopLog loopData in
theorem safety (e : Env) (he : Entry m a) :
    Safe e a (footprint e m a) (footprintData e m a) (stepBound m a) := by
  have h := loopSafe e he (i := 0) (n := 256) (by decide)
  have h := (((h.skip 97).skip 93).skip 89)
  have h := (h.store 85 _ (wordAccess he 56 (by decide))).load 81 _ (sourceAccess he 56 (by decide) (by decide))
  have h := (h.store 77 _ (wordAccess he 48 (by decide))).load 73 _ (sourceAccess he 48 (by decide) (by decide))
  have h := (h.store 69 _ (wordAccess he 40 (by decide))).load 65 _ (sourceAccess he 40 (by decide) (by decide))
  have h := (h.store 61 _ (wordAccess he 32 (by decide))).load 57 _ (sourceAccess he 32 (by decide) (by decide))
  have h := (h.store 53 _ (wordAccess he 24 (by decide))).load 49 _ (sourceAccess he 24 (by decide) (by decide))
  have h := (h.store 45 _ (wordAccess he 16 (by decide))).load 41 _ (sourceAccess he 16 (by decide) (by decide))
  have h := (h.store 37 _ (wordAccess he 8 (by decide))).load 34 _ (sourceAccess he 8 (by decide) (by decide))
  have h := (h.store 31 _ (wordAccess he 0 (by decide))).load 28 _ (sourceAccess he 0 (by decide) (by decide))
  exact (((((((h.store 24 _ (countAccess he)).skip 21).skip 18).skip 11).skip 8).load 4 _ (headerAccess he 24 (by decide))).load 0 _ (headerAccess he 32 (by decide))).extendFuel (by unfold stepBound;decide)

end Lantern.X86_64.SeenAddBits
