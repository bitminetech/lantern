import LanternProofs.RISCV64.SeenAddBits.Access

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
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

theorem loopSafe (e : Env) (he : Entry m a) (len : i+n = 256) :
    Safe e a (loopLog e m a i n) (8*n+2) := by
  induction n generalizing i with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((nil.skip 132).skip 130)
  | succ n ih =>
    have hi : i < 256 := by omega
    have h := ih (i := i+1) (by omega)
    by_cases lt : i < span a
    · rw [loopLog];simp only [lt,↓reduceIte]
      exact ((((((((h.skip 126).skip 124).emit 120 _ (he.byteOut hi)).skip 116).octet 112 _ (he.bitsByte lt)).skip 108).skip 104).skip 102).extendFuel (by omega)
    · rw [loopLog];simp only [lt,↓reduceIte]
      exact ((((((h.skip 126).skip 124).emit 120 _ (he.byteOut hi)).skip 116).skip 104).skip 102).extendFuel (by omega)

attribute [local irreducible] loopLog in
theorem safety (e : Env) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have h := loopSafe e he (i := 0) (n := 256) (by decide)
  have h := ((((h.skip 98).skip 96).skip 92).skip 90)
  have h := (h.store 86 _ (wordAccess he 56 (by decide))).load 82 _ (sourceAccess he 56 (by decide) (by decide))
  have h := (h.store 78 _ (wordAccess he 48 (by decide))).load 74 _ (sourceAccess he 48 (by decide) (by decide))
  have h := (h.store 70 _ (wordAccess he 40 (by decide))).load 66 _ (sourceAccess he 40 (by decide) (by decide))
  have h := (h.store 62 _ (wordAccess he 32 (by decide))).load 58 _ (sourceAccess he 32 (by decide) (by decide))
  have h := (h.store 54 _ (wordAccess he 24 (by decide))).load 50 _ (sourceAccess he 24 (by decide) (by decide))
  have h := (h.store 46 _ (wordAccess he 16 (by decide))).load 42 _ (sourceAccess he 16 (by decide) (by decide))
  have h := (h.store 38 _ (wordAccess he 8 (by decide))).load 34 _ (sourceAccess he 8 (by decide) (by decide))
  have h := (h.store 30 _ (wordAccess he 0 (by decide))).load 26 _ (sourceAccess he 0 (by decide) (by decide))
  exact ((((((((h.store 22 _ (countAccess he)).skip 20).skip 18).skip 14).skip 10).skip 8).load 4 _ (headerAccess he 24 (by decide))).load 0 _ (headerAccess he 32 (by decide))).extendFuel (by unfold stepBound;decide)

end Lantern.Proofs.RISCV64.SeenAddBits
