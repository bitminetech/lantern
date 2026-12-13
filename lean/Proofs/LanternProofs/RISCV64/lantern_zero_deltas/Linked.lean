import LanternModels.RISCV64.lantern_zero_deltasImage
import LanternProofs.RISCV64.lantern_zero.Equal

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open Lantern.Models.RISCV64.lantern_zero_deltas

/-- The signed two-instruction transfer uses ra as the temporary register and
sets ra to the instruction following the pair. -/
def auipc (hi : BitVec 20) : BitVec 32 := hi ++ 0x097#12

def jalr (lo : BitVec 12) : BitVec 32 := lo ++ 0x080e7#20

def destination (entry : BitVec 64) (hi : BitVec 20) (lo : BitVec 12) : BitVec 64 :=
  entry + 40#64 + (hi.signExtend 64 <<< 12) + lo.signExtend 64

def wordByte (word : BitVec 32) (i : Nat) : UInt8 :=
  UInt8.ofNat (word.toNat >>> (8 * i))

def linkedByte (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : UInt8 :=
  if i = 0x0b then 0xe4
  else if i = 0x0d then 0x02
  else if i = 0x1b then 0x02
  else if 40 ≤ i ∧ i < 44 then wordByte (auipc hi) (i - 40)
  else if 44 ≤ i ∧ i < 48 then wordByte (jalr lo) (i - 44)
  else if i = 0x30 then 0x29
  else if i = 0x36 then 0x11
  else bytes0[i]!

def linkedBody (hi : BitVec 20) (lo : BitVec 12) : List UInt8 :=
  (List.range 64).map (linkedByte hi lo)

def calleeBody : List UInt8 :=
  (List.range 32).map (fun i => ⟨Lantern.RISCV64.lantern_zero.linkedByte i⟩)

/-- Code footprints must sit in the Sail scalar RAM window at their uniform
rebase and retain four-byte fetch alignment. The relocation names the aligned start of the verified zero code,
so clearing the target low bit at JALR preserves the linked destination. -/
def Placed (entry callee : BitVec 64) (hi : BitVec 20) (lo : BitVec 12) : Prop :=
  destination entry hi lo = callee ∧ entry.toNat % 4 = 0 ∧ callee.toNat % 4 = 0 ∧
  0x80000000 ≤ entry.toNat ∧ entry.toNat + 64 ≤ 0x100000000 ∧
  0x80000000 ≤ callee.toNat ∧ callee.toNat + 32 ≤ 0x100000000 ∧
  (entry.toNat + 64 ≤ callee.toNat ∨ callee.toNat + 32 ≤ entry.toNat)

theorem objectLayout : bytes0.size = 64 ∧
    relocations0 = [⟨10, ".local+0x32", "R_RISCV_BRANCH"⟩,
      ⟨24, ".local+0x38", "R_RISCV_BRANCH"⟩, ⟨40, "lantern_zero", "R_RISCV_CALL_PLT"⟩,
      ⟨48, ".local+0x3a", "R_RISCV_RVC_JUMP"⟩, ⟨54, ".local+0x3a", "R_RISCV_RVC_JUMP"⟩] := by
  decide

end Lantern.Proofs.RISCV64.lantern_zero_deltas
