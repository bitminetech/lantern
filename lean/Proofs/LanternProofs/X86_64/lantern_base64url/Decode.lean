import LanternModels.X86_64
import LanternModels.X86_64.lantern_base64urlImage
import LanternReference.Base64Url

/-!
Byte-level x86-64 decoder and relocated image definition for `lantern_base64url`.
Decodes directly from `Lantern.Models.X86_64.lantern_base64url.bytes0` with the
`base64url_alphabet` RIP-relative relocation resolved to offset `192`.
-/
namespace Lantern.Proofs.X86_64.lantern_base64url

open X86
open Lantern.Models.X86_64

def codeSize : Nat := 191
def rodataOff : Nat := 192
def textSize : Nat := 256

theorem bytes0_size : Lantern.Models.X86_64.lantern_base64url.bytes0.size = 191 := by decide +kernel

/-- Relocated byte at offset `off < textSize`: `bytes0` with `rel32` at `3..6` resolved to
`rodataOff - 7`, followed by padding `0x90` at `191` and `base64url_alphabet` at `192..255`. -/
def imageByte (off : Nat) : BitVec 8 :=
  if off < codeSize then
    if 3 ≤ off ∧ off < 7 then
      let disp : BitVec 32 := BitVec.ofNat 32 (rodataOff - 7)
      disp.extractLsb' (8 * (off - 3)) 8
    else
      (Lantern.Models.X86_64.lantern_base64url.bytes0.data[off]!).toBitVec
  else if off = codeSize then
    0x90#8
  else if rodataOff ≤ off ∧ off < textSize then
    (Lantern.Reference.Base64Url.alphabet.data[off - rodataOff]!).toBitVec
  else
    0#8

def codeBytes : Array UInt8 :=
  Array.ofFn (n := codeSize) fun i => ⟨imageByte i.val⟩

abbrev Reader := StateT Nat Option

def byte (bytes : Array UInt8) : Reader Nat := do
  let pos ← get
  let some value := bytes[pos]? | failure
  set (pos + 1)
  return value.toNat

def immediate (bytes : Array UInt8) (count : Nat) : Reader Val := do
  let mut v := 0
  for i in [:count] do
    v := v + (← byte bytes) * 256 ^ i
  return (BitVec.ofNat (8 * count) v).signExtend 64

def gpr (n : Nat) : GPR := GPR.ofIndex (Fin.ofNat 16 n)

def regOperand (sz : Size) (rex : Option Nat) (n : Nat) : Operand :=
  if sz = .b ∧ rex = none ∧ 4 ≤ n ∧ n < 8 then .reg (gpr (n - 4)) true else .reg (gpr n)

structure ModRM where
  reg : Nat
  rm : Operand

def modrm (bytes : Array UInt8) (rex : Option Nat) (sz : Size) : Reader ModRM := do
  let r := rex.getD 0
  let m ← byte bytes
  let mode := m / 64
  let reg := m / 8 % 8 + (r / 4 % 2) * 8
  let rm := m % 8
  let b := r % 2 * 8
  if mode == 3 then return ⟨reg, regOperand sz rex (rm + b)⟩
  if mode == 0 && rm == 5 then
    return ⟨reg, .mem { ripRel := true, disp := ← immediate bytes 4 }⟩
  let mut ea : Ea := { base := some (gpr (rm + b)) }
  if rm == 4 then
    let sib ← byte bytes
    let idx := sib / 8 % 8 + r / 2 % 2 * 8
    let scale := #[Scale.s1, .s2, .s4, .s8][sib / 64]!
    guard (!(mode == 0 && sib % 8 == 5))
    ea := { base := some (gpr (sib % 8 + b)), index := if idx == 4 then none else some (gpr idx), scale }
  let disp ← immediate bytes (if mode == 1 then 1 else if mode == 2 then 4 else 0)
  return ⟨reg, .mem { ea with disp }⟩

def conditions : Array Cc := #[.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]
def cc (n : Nat) : Cc := conditions[n % 16]!
def aluKinds : Array BinKind := #[.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp]
def alu (n : Nat) : BinKind := aluKinds[n % 8]!

def operation (bytes : Array UInt8) : Reader Op := do
  let first ← byte bytes
  let rex : Option Nat := if 0x40 ≤ first && first ≤ 0x4f then some (first - 0x40) else none
  let op ← if rex.isSome then byte bytes else pure first
  let r := rex.getD 0
  let sz : Size := if r ≥ 8 then .q else .d
  if 0x70 ≤ op && op < 0x80 then return .jcc (cc op) (← immediate bytes 1)
  if op < 0x40 && op % 8 < 6 then
    let kind := alu (op / 8)
    match op % 8 with
    | 1 => let f ← modrm bytes rex sz; return .bin kind sz f.rm (.reg (gpr f.reg))
    | 3 => let f ← modrm bytes rex sz; return .bin kind sz (.reg (gpr f.reg)) f.rm
    | _ => failure
  match op with
  | 0xc3 => return .ret
  | 0xeb => return .jmp (.rel (← immediate bytes 1))
  | 0x0f =>
    let second ← byte bytes
    match second with
    | 0xb6 => let f ← modrm bytes rex .b; return .movx .zero sz .b (gpr f.reg) f.rm
    | _ => failure
  | 0x83 =>
    let f ← modrm bytes rex sz
    return .bin (alu f.reg) sz f.rm (.imm (← immediate bytes 1))
  | 0x85 => let f ← modrm bytes rex sz; return .bin .test sz f.rm (.reg (gpr f.reg))
  | 0x88 => let f ← modrm bytes rex .b; return .mov .b f.rm (regOperand .b rex f.reg)
  | 0x89 => let f ← modrm bytes rex sz; return .mov sz f.rm (.reg (gpr f.reg))
  | 0x8d =>
    let f ← modrm bytes rex sz
    let .mem ea := f.rm | failure
    return .lea sz (gpr f.reg) ea
  | 0xc1 =>
    let f ← modrm bytes rex sz
    let amount := ShiftAmt.imm8 (BitVec.ofNat 8 (← byte bytes))
    match f.reg % 8 with
    | 4 => return .shift .shl sz f.rm amount
    | 5 => return .shift .shr sz f.rm amount
    | _ => failure
  | 0xff =>
    let f ← modrm bytes rex sz
    match f.reg % 8 with
    | 0 => return .un .inc sz f.rm
    | _ => failure
  | _ => failure

def decodeAt (bytes : Array UInt8) (offset : Nat) : Option Instr := do
  let (op, stop) ← (operation bytes).run offset
  guard (offset < stop && stop - offset ≤ 15)
  return ⟨op, stop - offset⟩

def fetch (base : Val) (s : Cpu) : Option Instr := do
  let off := (s.rip - base).toNat
  guard (off < codeSize)
  let i ← decodeAt codeBytes off
  guard (off + i.len ≤ codeSize)
  guard ((List.range i.len).all fun k =>
    s.mem.read (s.rip + BitVec.ofNat 64 k) == imageByte (off + k))
  return i

theorem decode_all_verify :
    (decodeAt codeBytes 0x00).isSome &&
    (decodeAt codeBytes 0x07).isSome &&
    (decodeAt codeBytes 0x0b).isSome &&
    (decodeAt codeBytes 0x0d).isSome &&
    (decodeAt codeBytes 0x10).isSome &&
    (decodeAt codeBytes 0x13).isSome &&
    (decodeAt codeBytes 0x17).isSome &&
    (decodeAt codeBytes 0x1a).isSome &&
    (decodeAt codeBytes 0x1c).isSome &&
    (decodeAt codeBytes 0x20).isSome &&
    (decodeAt codeBytes 0x22).isSome &&
    (decodeAt codeBytes 0x26).isSome &&
    (decodeAt codeBytes 0x2a).isSome &&
    (decodeAt codeBytes 0x2c).isSome &&
    (decodeAt codeBytes 0x2f).isSome &&
    (decodeAt codeBytes 0x34).isSome &&
    (decodeAt codeBytes 0x37).isSome &&
    (decodeAt codeBytes 0x39).isSome &&
    (decodeAt codeBytes 0x3c).isSome &&
    (decodeAt codeBytes 0x3f).isSome &&
    (decodeAt codeBytes 0x44).isSome &&
    (decodeAt codeBytes 0x48).isSome &&
    (decodeAt codeBytes 0x4a).isSome &&
    (decodeAt codeBytes 0x4d).isSome &&
    (decodeAt codeBytes 0x50).isSome &&
    (decodeAt codeBytes 0x55).isSome &&
    (decodeAt codeBytes 0x59).isSome &&
    (decodeAt codeBytes 0x5c).isSome &&
    (decodeAt codeBytes 0x61).isSome &&
    (decodeAt codeBytes 0x65).isSome &&
    (decodeAt codeBytes 0x69).isSome &&
    (decodeAt codeBytes 0x6b).isSome &&
    (decodeAt codeBytes 0x6e).isSome &&
    (decodeAt codeBytes 0x70).isSome &&
    (decodeAt codeBytes 0x73).isSome &&
    (decodeAt codeBytes 0x76).isSome &&
    (decodeAt codeBytes 0x7a).isSome &&
    (decodeAt codeBytes 0x7c).isSome &&
    (decodeAt codeBytes 0x80).isSome &&
    (decodeAt codeBytes 0x83).isSome &&
    (decodeAt codeBytes 0x85).isSome &&
    (decodeAt codeBytes 0x87).isSome &&
    (decodeAt codeBytes 0x8a).isSome &&
    (decodeAt codeBytes 0x8f).isSome &&
    (decodeAt codeBytes 0x92).isSome &&
    (decodeAt codeBytes 0x94).isSome &&
    (decodeAt codeBytes 0x97).isSome &&
    (decodeAt codeBytes 0x9a).isSome &&
    (decodeAt codeBytes 0x9f).isSome &&
    (decodeAt codeBytes 0xa3).isSome &&
    (decodeAt codeBytes 0xa7).isSome &&
    (decodeAt codeBytes 0xab).isSome &&
    (decodeAt codeBytes 0xad).isSome &&
    (decodeAt codeBytes 0xb0).isSome &&
    (decodeAt codeBytes 0xb3).isSome &&
    (decodeAt codeBytes 0xb8).isSome &&
    (decodeAt codeBytes 0xbb).isSome &&
    (decodeAt codeBytes 0xbe).isSome = true := by decide +kernel

end Lantern.Proofs.X86_64.lantern_base64url
