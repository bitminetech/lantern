import LanternProofs.ARM64.SeenAddBits.Access

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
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


theorem loopSafe (e : Env) (he : Entry m a) (len : i+n = 256) :
    Safe e a (loopLog e m a i n) (8*n+2) := by
  induction n generalizing i with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((nil.skip 36).skip 35)
  | succ n ih =>
    have hi : i < 256 := by omega
    have h := ih (i := i+1) (by omega)
    by_cases lt : i < span a
    · rw [loopLog];simp only [lt,↓reduceIte]
      exact ((((((((h.skip 34).skip 33).skip 32).emit 31 _ (he.byteOut hi)).octet 30 _ (he.bitsByte lt)).skip 29).skip 28).skip 27).extendFuel (by omega)
    · rw [loopLog];simp only [lt,↓reduceIte]
      exact (((((((h.skip 34).skip 33).skip 32).emit 31 _ (he.byteOut hi)).skip 29).skip 28).skip 27).extendFuel (by omega)

attribute [local irreducible] loopLog in
theorem safety (e : Env) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have h := loopSafe e he (i := 0) (n := 256) (by decide)
  have h := ((((h.skip 26).skip 25).skip 24).skip 23)
  have h := (h.store 22 _ (wordAccess he 56 (by decide))).load 21 _ (sourceAccess he 56 (by decide) (by decide))
  have h := (h.store 20 _ (wordAccess he 48 (by decide))).load 19 _ (sourceAccess he 48 (by decide) (by decide))
  have h := (h.store 18 _ (wordAccess he 40 (by decide))).load 17 _ (sourceAccess he 40 (by decide) (by decide))
  have h := (h.store 16 _ (wordAccess he 32 (by decide))).load 15 _ (sourceAccess he 32 (by decide) (by decide))
  have h := (h.store 14 _ (wordAccess he 24 (by decide))).load 13 _ (sourceAccess he 24 (by decide) (by decide))
  have h := (h.store 12 _ (wordAccess he 16 (by decide))).load 11 _ (sourceAccess he 16 (by decide) (by decide))
  have h := (h.store 10 _ (wordAccess he 8 (by decide))).load 9 _ (sourceAccess he 8 (by decide) (by decide))
  have h := (h.store 8 _ (wordAccess he 0 (by decide))).load 7 _ (sourceAccess he 0 (by decide) (by decide))
  exact (((((((h.store 6 _ (countAccess he)).skip 5).skip 4).skip 3).skip 2).load 1 _ (headerAccess he 32 (by decide))).load 0 _ (headerAccess he 24 (by decide))).extendFuel (by unfold stepBound;decide)

end Lantern.ARM64.SeenAddBits
