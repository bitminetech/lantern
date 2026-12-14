import LanternModels.X86_64.lantern_sha256_atImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.CryptoCall

/-! Linked instruction and relocation definitions for the Gloas SHA-at wrapper. -/

namespace Lantern.Proofs.X86_64.lantern_sha256_at.Linked

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sha256_at
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.CryptoCall

def codeSize : Nat := 70

def callSite : Nat := 53

def callResume : Nat := 58

def rel32 (target base : Val) : Val :=
  (target - (base + BitVec.ofNat 64 callResume)).setWidth 32 |>.signExtend 64

/-- Decode the direct call's four little-endian bytes as a signed displacement. -/
def dispFromBytes (body : ByteArray) : Val :=
  (body[57]!.toBitVec ++ body[56]!.toBitVec ++ body[55]!.toBitVec ++
    body[54]!.toBitVec).signExtend 64

def relocatedBytes (d : Val) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := codeSize) fun k : Fin codeSize =>
    if 54 ≤ k.val ∧ k.val < 58 then UInt8.ofNat (d.toNat >>> (8 * (k.val - 54)))
    else bytes0[k.val]!)

abbrev asmRR (dst src : GPR) : Instr :=
  ⟨.mov .q (.reg dst false) (.reg src false), 3⟩

def instrAt (d : Val) : Nat → Option Instr
  | 0 => some ⟨.bin .sub .q (.reg .rsp false) (.imm 8#64), 4⟩
  | 4 => some (asmRR .r8 .rdi)
  | 7 => some (asmRR .rdi .rdx)
  | 10 => some ⟨.mov .q (.reg .rdx false) (.mem {base := some .rsi}), 3⟩
  | 13 => some (asmRR .rsi .r8)
  | 16 => some (asmRR .r8 .rdx)
  | 19 => some ⟨.shift .shr .q (.reg .r8 false) (.imm8 61#8), 4⟩
  | 23 => some ⟨.jcc .ne 35#64, 2⟩
  | 25 => some (asmRR .rax .rsi)
  | 28 => some ⟨.bin .sub .q (.reg .rax false) (.reg .rdi false), 3⟩
  | 31 => some (asmRR .r8 .rax)
  | 34 => some ⟨.bin .add .q (.reg .r8 false) (.reg .rdx false), 3⟩
  | 37 => some ⟨.jcc .b 21#64, 2⟩
  | 39 => some ⟨.mov .q (.mem {base := some .rdi}) (.reg .r8 false), 3⟩
  | 42 => some ⟨.mov .q (.mem {base := some .rdi, disp := 8#64}) (.reg .rax false), 4⟩
  | 46 => some ⟨.mov .q (.mem {base := some .rdi, disp := 16#64}) (.reg .rdx false), 4⟩
  | 50 => some (asmRR .rsi .rcx)
  | 53 => some ⟨.call (.rel d), 5⟩
  | 58 => some ⟨.jmp (.rel 5#64), 2⟩
  | 60 => some ⟨.mov .d (.reg .rax false) (.imm 4#64), 5⟩
  | 65 => some ⟨.bin .add .q (.reg .rsp false) (.imm 8#64), 4⟩
  | 69 => some ⟨.ret, 1⟩
  | _ => none

theorem callTarget_eq (base target : Val)
    (h : rel32 target base = target - (base + BitVec.ofNat 64 callResume)) :
    base + BitVec.ofNat 64 callSite + 5#64 + rel32 target base = target := by
  rw [h]
  unfold callSite callResume
  bv_omega

theorem relocationTable :
    relocations0 = [⟨54, "crypto_sha256", "rel32"⟩] := rfl

theorem bodySize : bytes0.size = codeSize := by decide

theorem localBranches :
    (23#64 + 2#64 + 35#64 = 60#64) ∧
    (37#64 + 2#64 + 21#64 = 60#64) ∧
    (58#64 + 2#64 + 5#64 = 65#64) := by decide

end Lantern.Proofs.X86_64.lantern_sha256_at.Linked
