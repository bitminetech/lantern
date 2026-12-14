import LanternModels.ARM64.lantern_sha256_atImage
import LanternModels.ARM64

/-! Signed BL relocation of the Gloas SHA-at instruction image. -/

namespace Lantern.Proofs.ARM64.lantern_sha256_at.Linked

open Lantern.Models.ARM64.lantern_sha256_at

def relocatedWords (d : BitVec 64) : Array (BitVec 32) :=
  words0.set! 14 (0x94000000#32 ||| ((d >>> 2).setWidth 26).zeroExtend 32)

def displacement (w : BitVec 32) : BitVec 64 :=
  (w.setWidth 26).signExtend 64 <<< 2

theorem callTarget_eq (base target : BitVec 64)
    (h : displacement (relocatedWords (target - (base + 56#64)))[14]! =
      target - (base + 56#64)) :
    base + 56#64 + displacement (relocatedWords (target - (base + 56#64)))[14]! =
      target := by rw [h]; bv_omega

theorem relocationTable :
    relocations0 = [⟨56, "crypto_sha256", "call"⟩] := rfl

theorem bodySize : words0.size = 19 := by decide

theorem branches :
    Arm64.decode words0[7]! = some (.cbz .W64 true (.gpr 4#5) 36#64) ∧
    Arm64.decode words0[10]! = some (.bCond .CS 24#64) ∧
    Arm64.decode words0[15]! = some (.b 8#64) := by decide

end Lantern.Proofs.ARM64.lantern_sha256_at.Linked
