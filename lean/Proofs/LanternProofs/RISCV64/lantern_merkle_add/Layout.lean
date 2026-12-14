import LanternProofs.RISCV64.lantern_merkle_add.Copy

/-! Bind the caller and both reachable callees to the same loaded Sail machine. -/
noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_merkle_add

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

abbrev SHA := Lantern.RISCV64.lantern_sha256_short.shaAddress

def caller (e : Env) : Addr := e.base + BitVec.ofNat 64 e.entryOffset

structure HasLinkedCode (e : Env) : Prop where
  entryAfterShort : 60 ≤ e.entryOffset
  cryptoAfterEntry : e.entryOffset + 274 + 1344 ≤ e.textBytes
  entryEven : e.entryOffset % 2 = 0
  baseAligned : e.base.toNat % 8 = 0
  callEncodes : computedDisp (displacement (caller e) e.base) = displacement (caller e) e.base
  cryptoAligned : Lantern.RISCV64.lantern_sha256_short.shaOffset e.textBytes % 8 = 0
  cryptoEncodes : 44#64 + Lantern.RISCV64.lantern_sha256_short.callDisp e.textBytes =
    BitVec.ofNat 64 (Lantern.RISCV64.lantern_sha256_short.shaOffset e.textBytes)
  shortName : e.calleeName e.base = "lantern_sha256_short"
  cryptoName : e.calleeName (SHA e) = "crypto_sha256"
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = RAMWindow e.base e.textBytes
  imageRead : e.imageRead =
    (CallerLoaded (caller e) e.base e.cpu.mem ∧
      Lantern.RISCV64.lantern_sha256_short.CodeLoaded e.base e.textBytes e.cpu.mem)
  read : e.canRead = ramWindowPred
  write : e.canWrite = ramWindowPred
  exec : e.execRun = SailWalk e.textBytes (SHA e) e.base

structure RunEnv (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  layout : HasLinkedCode e
  hadm : Admissible (argsList a) 832 (spec.readable m a) (spec.writable m a) e m
  hentry : spec.entry m a

theorem RunEnv.placed {e : Env} {m a} (hr : RunEnv e m a) : RAMWindow e.base e.textBytes :=
  hr.layout.placed ▸ hr.hadm.placed

theorem RunEnv.callerPlaced {e : Env} {m a} (hr : RunEnv e m a) : RAMWindow (caller e) 274 :=
  hr.placed.offset (by have := hr.layout.cryptoAfterEntry; omega)

theorem RunEnv.callerNat {e : Env} {m a} (hr : RunEnv e m a) :
    (caller e).toNat = e.base.toNat + e.entryOffset := by
  have hfit := hr.placed.noWrap
  have hsz := hr.layout.cryptoAfterEntry
  unfold caller
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem RunEnv.callerEven {e : Env} {m a} (hr : RunEnv e m a) :
    (caller e).toNat % 2 = 0 := by
  have ha := hr.layout.baseAligned
  rw [hr.callerNat, Nat.add_mod, hr.layout.entryEven, show e.base.toNat % 2 = 0 by omega]

theorem RunEnv.callerImage {e : Env} {m a} (hr : RunEnv e m a) {p : Addr}
    (hp : Within (caller e).toNat 272 p) : image e p := by
  have ho := hr.layout.cryptoAfterEntry
  unfold image Within at *
  rw [hr.callerNat] at hp
  omega

theorem RunEnv.notShort {e : Env} {m a} (hr : RunEnv e m a) (off : Nat) (ho : off < 272) :
    caller e + BitVec.ofNat 64 off ≠ e.base := by
  have fit := hr.callerPlaced.noWrap
  have hn := hr.callerNat
  have hw := hr.layout.entryAfterShort
  intro he
  have h := congrArg BitVec.toNat he
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hn] at h
  omega

end Lantern.Proofs.RISCV64.lantern_merkle_add
