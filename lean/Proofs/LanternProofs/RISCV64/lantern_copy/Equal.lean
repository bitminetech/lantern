import LanternReference.Copy
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_copyImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
Formal verification of `lantern_copy` on RISC-V (`RV64GC`, LP64D)
across forks `phase0`..`gloas` and presets `mainnet`/`minimal` over the pinned
`LeanRV64D` Sail model, covering all 7 guarantee groups of `ARCHITECTURE.md` §8.

Linked code image (`bytes0`, 90 bytes, 7 relocations resolved):
- `0x00` (4B): `0x00b566b3` — `or a3, a0, a1`
- `0x04` (2B): `0x8a9d`     — `c.andi a3, 7`
- `0x06` (2B): `0xe2a1`     — `c.bnez a3, +64` (`R_RISCV_RVC_JUMP` -> `0x46`)
- `0x08` (4B): `0x02000693` — `addi a3, zero, 32`
- `0x0c` (4B): `0x02d66463` — `bltu a2, a3, +40` (`R_RISCV_BRANCH` -> `0x34`)
- `0x10` (2B): `0x6198`     — `c.ld a4, 0(a1)`
- `0x12` (2B): `0x659c`     — `c.ld a5, 8(a1)`
- `0x14` (4B): `0x0105b803` — `ld a6, 16(a1)`
- `0x18` (4B): `0x0185b883` — `ld a7, 24(a1)`
- `0x1c` (2B): `0xe118`     — `c.sd a4, 0(a0)`
- `0x1e` (2B): `0xe51c`     — `c.sd a5, 8(a0)`
- `0x20` (4B): `0x01053823` — `sd a6, 16(a0)`
- `0x24` (4B): `0x01153c23` — `sd a7, 24(a0)`
- `0x28` (4B): `0x02058593` — `addi a1, a1, 32`
- `0x2c` (4B): `0x02050513` — `addi a0, a0, 32`
- `0x30` (2B): `0x1601`     — `c.addi a2, -32`
- `0x32` (2B): `0xbfe9`     — `c.j -38` (`R_RISCV_RVC_BRANCH` -> `0x0c`)
- `0x34` (2B): `0x46a1`     — `c.li a3, 8`
- `0x36` (4B): `0x00d66863` — `bltu a2, a3, +16` (`R_RISCV_BRANCH` -> `0x46`)
- `0x3a` (2B): `0x6198`     — `c.ld a4, 0(a1)`
- `0x3c` (2B): `0xe118`     — `c.sd a4, 0(a0)`
- `0x3e` (2B): `0x05a1`     — `c.addi a1, 8`
- `0x40` (2B): `0x0521`     — `c.addi a0, 8`
- `0x42` (2B): `0x1661`     — `c.addi a2, -8`
- `0x44` (2B): `0xbfcd`     — `c.j -14` (`R_RISCV_RVC_BRANCH` -> `0x36`)
- `0x46` (2B): `0xca09`     — `c.beqz a2, +18` (`R_RISCV_RVC_JUMP` -> `0x58`)
- `0x48` (4B): `0x0005c703` — `lbu a4, 0(a1)`
- `0x4c` (4B): `0x00e50023` — `sb a4, 0(a0)`
- `0x50` (2B): `0x0585`     — `c.addi a1, 1`
- `0x52` (2B): `0x0505`     — `c.addi a0, 1`
- `0x54` (2B): `0x167d`     — `c.addi a2, -1`
- `0x56` (2B): `0xbfc5`     — `c.j -16` (`R_RISCV_RVC_BRANCH` -> `0x46`)
- `0x58` (2B): `0x8082`     — `c.jr ra`
-/
noncomputable section

namespace Lantern.RISCV64.lantern_copy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_copy
open Lantern.Reference
open Lantern.Reference.Copy
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.Copy.spec

abbrev argsList := Lantern.Reference.Copy.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  if a.dst % 8 = 0 ∧ a.src % 8 = 0 then
    13 * (a.n / 32) + 7 * ((a.n % 32) / 8) + 7 * (a.n % 8) + 9
  else
    7 * a.n + 5

private theorem bytes0_size : bytes0.size = 90 := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 =
        [⟨0x6, ".local+0x46", "R_RISCV_RVC_JUMP"⟩,
         ⟨0xc, ".local+0x34", "R_RISCV_BRANCH"⟩,
         ⟨0x32, ".local+0xc", "R_RISCV_RVC_BRANCH"⟩,
         ⟨0x36, ".local+0x46", "R_RISCV_BRANCH"⟩,
         ⟨0x44, ".local+0x36", "R_RISCV_RVC_BRANCH"⟩,
         ⟨0x46, ".local+0x58", "R_RISCV_RVC_JUMP"⟩,
         ⟨0x56, ".local+0x46", "R_RISCV_RVC_BRANCH"⟩] then
      if i = 0x6 then 0xa1
      else if i = 0x7 then 0xe2
      else if i = 0xd then 0x64
      else if i = 0xf then 0x02
      else if i = 0x32 then 0xe9
      else if i = 0x33 then 0xbf
      else if i = 0x37 then 0x68
      else if i = 0x44 then 0xcd
      else if i = 0x45 then 0xbf
      else if i = 0x46 then 0x09
      else if i = 0x47 then 0xca
      else if i = 0x56 then 0xc5
      else if i = 0x57 then 0xbf
      else raw
    else
      raw
  BitVec.ofNat 8 patched.toNat

private theorem linkedWord2_0  : ((linkedByte 1).append (linkedByte 0)) = 0x66b3#16 := by decide
private theorem linkedWord4_0  :
    ((((linkedByte 3).append (linkedByte 2)).append (linkedByte 1)).append (linkedByte 0)) = 0x00b566b3#32 := by decide
private theorem linkedWord2_4  : ((linkedByte 5).append (linkedByte 4)) = 0x8a9d#16 := by decide
private theorem linkedWord2_6  : ((linkedByte 7).append (linkedByte 6)) = 0xe2a1#16 := by decide
private theorem linkedWord2_8  : ((linkedByte 9).append (linkedByte 8)) = 0x0693#16 := by decide
private theorem linkedWord4_8  :
    ((((linkedByte 11).append (linkedByte 10)).append (linkedByte 9)).append (linkedByte 8)) = 0x02000693#32 := by decide
private theorem linkedWord2_12 : ((linkedByte 13).append (linkedByte 12)) = 0x6463#16 := by decide
private theorem linkedWord4_12 :
    ((((linkedByte 15).append (linkedByte 14)).append (linkedByte 13)).append (linkedByte 12)) = 0x02d66463#32 := by decide
private theorem linkedWord2_16 : ((linkedByte 17).append (linkedByte 16)) = 0x6198#16 := by decide
private theorem linkedWord2_18 : ((linkedByte 19).append (linkedByte 18)) = 0x659c#16 := by decide
private theorem linkedWord2_20 : ((linkedByte 21).append (linkedByte 20)) = 0xb803#16 := by decide
private theorem linkedWord4_20 :
    ((((linkedByte 23).append (linkedByte 22)).append (linkedByte 21)).append (linkedByte 20)) = 0x0105b803#32 := by decide
private theorem linkedWord2_24 : ((linkedByte 25).append (linkedByte 24)) = 0xb883#16 := by decide
private theorem linkedWord4_24 :
    ((((linkedByte 27).append (linkedByte 26)).append (linkedByte 25)).append (linkedByte 24)) = 0x0185b883#32 := by decide
private theorem linkedWord2_28 : ((linkedByte 29).append (linkedByte 28)) = 0xe118#16 := by decide
private theorem linkedWord2_30 : ((linkedByte 31).append (linkedByte 30)) = 0xe51c#16 := by decide
private theorem linkedWord2_32 : ((linkedByte 33).append (linkedByte 32)) = 0x3823#16 := by decide
private theorem linkedWord4_32 :
    ((((linkedByte 35).append (linkedByte 34)).append (linkedByte 33)).append (linkedByte 32)) = 0x01053823#32 := by decide
private theorem linkedWord2_36 : ((linkedByte 37).append (linkedByte 36)) = 0x3c23#16 := by decide
private theorem linkedWord4_36 :
    ((((linkedByte 39).append (linkedByte 38)).append (linkedByte 37)).append (linkedByte 36)) = 0x01153c23#32 := by decide
private theorem linkedWord2_40 : ((linkedByte 41).append (linkedByte 40)) = 0x8593#16 := by decide
private theorem linkedWord4_40 :
    ((((linkedByte 43).append (linkedByte 42)).append (linkedByte 41)).append (linkedByte 40)) = 0x02058593#32 := by decide
private theorem linkedWord2_44 : ((linkedByte 45).append (linkedByte 44)) = 0x0513#16 := by decide
private theorem linkedWord4_44 :
    ((((linkedByte 47).append (linkedByte 46)).append (linkedByte 45)).append (linkedByte 44)) = 0x02050513#32 := by decide
private theorem linkedWord2_48 : ((linkedByte 49).append (linkedByte 48)) = 0x1601#16 := by decide
private theorem linkedWord2_50 : ((linkedByte 51).append (linkedByte 50)) = 0xbfe9#16 := by decide
private theorem linkedWord2_52 : ((linkedByte 53).append (linkedByte 52)) = 0x46a1#16 := by decide
private theorem linkedWord2_54 : ((linkedByte 55).append (linkedByte 54)) = 0x6863#16 := by decide
private theorem linkedWord4_54 :
    ((((linkedByte 57).append (linkedByte 56)).append (linkedByte 55)).append (linkedByte 54)) = 0x00d66863#32 := by decide
private theorem linkedWord2_58 : ((linkedByte 59).append (linkedByte 58)) = 0x6198#16 := by decide
private theorem linkedWord2_60 : ((linkedByte 61).append (linkedByte 60)) = 0xe118#16 := by decide
private theorem linkedWord2_62 : ((linkedByte 63).append (linkedByte 62)) = 0x05a1#16 := by decide
private theorem linkedWord2_64 : ((linkedByte 65).append (linkedByte 64)) = 0x0521#16 := by decide
private theorem linkedWord2_66 : ((linkedByte 67).append (linkedByte 66)) = 0x1661#16 := by decide
private theorem linkedWord2_68 : ((linkedByte 69).append (linkedByte 68)) = 0xbfcd#16 := by decide
private theorem linkedWord2_70 : ((linkedByte 71).append (linkedByte 70)) = 0xca09#16 := by decide
private theorem linkedWord2_72 : ((linkedByte 73).append (linkedByte 72)) = 0xc703#16 := by decide
private theorem linkedWord4_72 :
    ((((linkedByte 75).append (linkedByte 74)).append (linkedByte 73)).append (linkedByte 72)) = 0x0005c703#32 := by decide
private theorem linkedWord2_76 : ((linkedByte 77).append (linkedByte 76)) = 0x0023#16 := by decide
private theorem linkedWord4_76 :
    ((((linkedByte 79).append (linkedByte 78)).append (linkedByte 77)).append (linkedByte 76)) = 0x00e50023#32 := by decide
private theorem linkedWord2_80 : ((linkedByte 81).append (linkedByte 80)) = 0x0585#16 := by decide
private theorem linkedWord2_82 : ((linkedByte 83).append (linkedByte 82)) = 0x0505#16 := by decide
private theorem linkedWord2_84 : ((linkedByte 85).append (linkedByte 84)) = 0x167d#16 := by decide
private theorem linkedWord2_86 : ((linkedByte 87).append (linkedByte 86)) = 0xbfc5#16 := by decide
private theorem linkedWord2_88 : ((linkedByte 89).append (linkedByte 88)) = 0x8082#16 := by decide

private abbrev i_or    : instruction := .Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 10#5, .Regidx 13#5, .OR))
private abbrev i_andi  : instruction := .Make_instruction_C (.C_ANDI (7#6, .Cregidx 5#3))
private abbrev i_bnez  : instruction := .Make_instruction_C (.C_BNEZ (32#8, .Cregidx 5#3))
private abbrev i_li32  : instruction := .Make_instruction_I (.ITYPE (32#12, .Regidx 0#5, .Regidx 13#5, .ADDI))
private abbrev i_blt32 : instruction := .Make_instruction_B (.BTYPE (40#13, .Regidx 13#5, .Regidx 12#5, .BLTU))
private abbrev i_cld0  : instruction := .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3))
private abbrev i_cld8  : instruction := .Make_instruction_C (.C_LD (1#5, .Cregidx 3#3, .Cregidx 7#3))
private abbrev i_ld16  : instruction := .Make_instruction_L (.LOAD (16#12, .Regidx 11#5, .Regidx 16#5, false, 8))
private abbrev i_ld24  : instruction := .Make_instruction_L (.LOAD (24#12, .Regidx 11#5, .Regidx 17#5, false, 8))
private abbrev i_csd0  : instruction := .Make_instruction_C (.C_SD (0#5, .Cregidx 2#3, .Cregidx 6#3))
private abbrev i_csd8  : instruction := .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 7#3))
private abbrev i_sd16  : instruction := .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 10#5, 8))
private abbrev i_sd24  : instruction := .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 10#5, 8))
private abbrev i_src32 : instruction := .Make_instruction_I (.ITYPE (32#12, .Regidx 11#5, .Regidx 11#5, .ADDI))
private abbrev i_dst32 : instruction := .Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 10#5, .ADDI))
private abbrev i_sub32 : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 12#5))
private abbrev i_j32   : instruction := .Make_instruction_C (.C_J 0x7ed#11)
private abbrev i_li8   : instruction := .Make_instruction_C (.C_LI (8#6, .Regidx 13#5))
private abbrev i_blt8  : instruction := .Make_instruction_B (.BTYPE (16#13, .Regidx 13#5, .Regidx 12#5, .BLTU))
private abbrev i_src8  : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 11#5))
private abbrev i_dst8  : instruction := .Make_instruction_C (.C_ADDI (8#6, .Regidx 10#5))
private abbrev i_sub8  : instruction := .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 12#5))
private abbrev i_j8    : instruction := .Make_instruction_C (.C_J 0x7f9#11)
private abbrev i_beqz  : instruction := .Make_instruction_C (.C_BEQZ (9#8, .Cregidx 4#3))
private abbrev i_lbu   : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, true, 1))
private abbrev i_sb    : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 14#5, .Regidx 10#5, 1))
private abbrev i_src1  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 11#5))
private abbrev i_dst1  : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 10#5))
private abbrev i_sub1  : instruction := .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5))
private abbrev i_j1    : instruction := .Make_instruction_C (.C_J 0x7f8#11)
private abbrev i_jr    : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

abbrev Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base (bytes0.size + 2) ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 11#5, 8⟩]
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      [⟨false, s.reg 11#5 + 8#64, 8⟩]
  | .Make_instruction_L (.LOAD (16#12, .Regidx 11#5, .Regidx 16#5, false, 8)) =>
      [⟨false, s.reg 11#5 + 16#64, 8⟩]
  | .Make_instruction_L (.LOAD (24#12, .Regidx 11#5, .Regidx 17#5, false, 8)) =>
      [⟨false, s.reg 11#5 + 24#64, 8⟩]
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      [⟨true, s.reg 10#5, 8⟩]
  | .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      [⟨true, s.reg 10#5 + 8#64, 8⟩]
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 10#5, 8)) =>
      [⟨true, s.reg 10#5 + 16#64, 8⟩]
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 10#5, 8)) =>
      [⟨true, s.reg 10#5 + 24#64, 8⟩]
  | .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, true, 1)) =>
      [⟨false, s.reg 11#5, 1⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 14#5, .Regidx 10#5, 1)) =>
      [⟨true, s.reg 10#5, 1⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_R (.RTYPE (.Regidx 11#5, .Regidx 10#5, .Regidx 13#5, .OR)) =>
      writeRegCpu (cpuAdvance s 4) 13#5 (s.reg 10#5 ||| s.reg 11#5)
  | .Make_instruction_C (.C_ANDI (7#6, .Cregidx 5#3)) =>
      writeRegCpu (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& 7#64)
  | .Make_instruction_C (.C_BNEZ (32#8, .Cregidx 5#3)) =>
      { s with pc := if s.reg 13#5 ≠ 0#64 then s.pc + 64#64 else s.pc + 2#64 }
  | .Make_instruction_I (.ITYPE (32#12, .Regidx 0#5, .Regidx 13#5, .ADDI)) =>
      writeRegCpu (cpuAdvance s 4) 13#5 32#64
  | .Make_instruction_B (.BTYPE (40#13, .Regidx 13#5, .Regidx 12#5, .BLTU)) =>
      { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 40#64 else s.pc + 4#64 }
  | .Make_instruction_C (.C_LD (0#5, .Cregidx 3#3, .Cregidx 6#3)) =>
      writeRegCpu (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5))
  | .Make_instruction_C (.C_LD (1#5, .Cregidx 3#3, .Cregidx 7#3)) =>
      writeRegCpu (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5 + 8#64))
  | .Make_instruction_L (.LOAD (16#12, .Regidx 11#5, .Regidx 16#5, false, 8)) =>
      writeRegCpu (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 11#5 + 16#64))
  | .Make_instruction_L (.LOAD (24#12, .Regidx 11#5, .Regidx 17#5, false, 8)) =>
      writeRegCpu (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 11#5 + 24#64))
  | .Make_instruction_C (.C_SD (0#5, .Cregidx 2#3, .Cregidx 6#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5) (s.reg 14#5) }
  | .Make_instruction_C (.C_SD (1#5, .Cregidx 2#3, .Cregidx 7#3)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 15#5) }
  | .Make_instruction_S (.STORE (16#12, .Regidx 16#5, .Regidx 10#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 10#5 + 16#64) (s.reg 16#5) }
  | .Make_instruction_S (.STORE (24#12, .Regidx 17#5, .Regidx 10#5, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 10#5 + 24#64) (s.reg 17#5) }
  | .Make_instruction_I (.ITYPE (32#12, .Regidx 11#5, .Regidx 11#5, .ADDI)) =>
      writeRegCpu (cpuAdvance s 4) 11#5 (s.reg 11#5 + 32#64)
  | .Make_instruction_I (.ITYPE (32#12, .Regidx 10#5, .Regidx 10#5, .ADDI)) =>
      writeRegCpu (cpuAdvance s 4) 10#5 (s.reg 10#5 + 32#64)
  | .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 12#5)) =>
      writeRegCpu (cpuAdvance s 2) 12#5 (s.reg 12#5 + (-32#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_J 0x7ed#11) =>
      { s with pc := s.pc + (-38#21 : BitVec 21).signExtend 64 }
  | .Make_instruction_C (.C_LI (8#6, .Regidx 13#5)) =>
      writeRegCpu (cpuAdvance s 2) 13#5 8#64
  | .Make_instruction_B (.BTYPE (16#13, .Regidx 13#5, .Regidx 12#5, .BLTU)) =>
      { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 16#64 else s.pc + 4#64 }
  | .Make_instruction_C (.C_ADDI (8#6, .Regidx 11#5)) =>
      writeRegCpu (cpuAdvance s 2) 11#5 (s.reg 11#5 + 8#64)
  | .Make_instruction_C (.C_ADDI (8#6, .Regidx 10#5)) =>
      writeRegCpu (cpuAdvance s 2) 10#5 (s.reg 10#5 + 8#64)
  | .Make_instruction_C (.C_ADDI (0x38#6, .Regidx 12#5)) =>
      writeRegCpu (cpuAdvance s 2) 12#5 (s.reg 12#5 + (-8#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_J 0x7f9#11) =>
      { s with pc := s.pc + (-14#21 : BitVec 21).signExtend 64 }
  | .Make_instruction_C (.C_BEQZ (9#8, .Cregidx 4#3)) =>
      { s with pc := if s.reg 12#5 = 0#64 then s.pc + 18#64 else s.pc + 2#64 }
  | .Make_instruction_L (.LOAD (0#12, .Regidx 11#5, .Regidx 14#5, true, 1)) =>
      writeRegCpu (cpuAdvance s 4) 14#5 ((s.mem (s.reg 11#5)).zeroExtend 64)
  | .Make_instruction_S (.STORE (0#12, .Regidx 14#5, .Regidx 10#5, 1)) =>
      { cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 10#5) ((s.reg 14#5).setWidth 8) }
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 11#5)) =>
      writeRegCpu (cpuAdvance s 2) 11#5 (s.reg 11#5 + 1#64)
  | .Make_instruction_C (.C_ADDI (1#6, .Regidx 10#5)) =>
      writeRegCpu (cpuAdvance s 2) 10#5 (s.reg 10#5 + 1#64)
  | .Make_instruction_C (.C_ADDI (0x3f#6, .Regidx 12#5)) =>
      writeRegCpu (cpuAdvance s 2) 12#5 (s.reg 12#5 + (-1#12 : BitVec 12).signExtend 64)
  | .Make_instruction_C (.C_J 0x7f8#11) =>
      { s with pc := s.pc + (-16#21 : BitVec 21).signExtend 64 }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 }
  | _ => s

private theorem cpuStep_or    (s : CPU) : cpuStep s i_or    = writeRegCpu (cpuAdvance s 4) 13#5 (s.reg 10#5 ||| s.reg 11#5) := rfl
private theorem cpuStep_andi  (s : CPU) : cpuStep s i_andi  = writeRegCpu (cpuAdvance s 2) 13#5 (s.reg 13#5 &&& 7#64) := rfl
private theorem cpuStep_bnez  (s : CPU) : cpuStep s i_bnez  = { s with pc := if s.reg 13#5 ≠ 0#64 then s.pc + 64#64 else s.pc + 2#64 } := rfl
private theorem cpuStep_li32  (s : CPU) : cpuStep s i_li32  = writeRegCpu (cpuAdvance s 4) 13#5 32#64 := rfl
private theorem cpuStep_blt32 (s : CPU) : cpuStep s i_blt32 = { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 40#64 else s.pc + 4#64 } := rfl
private theorem cpuStep_cld0  (s : CPU) : cpuStep s i_cld0  = writeRegCpu (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5)) := rfl
private theorem cpuStep_cld8  (s : CPU) : cpuStep s i_cld8  = writeRegCpu (cpuAdvance s 2) 15#5 (read64Mem s.mem (s.reg 11#5 + 8#64)) := rfl
private theorem cpuStep_ld16  (s : CPU) : cpuStep s i_ld16  = writeRegCpu (cpuAdvance s 4) 16#5 (read64Mem s.mem (s.reg 11#5 + 16#64)) := rfl
private theorem cpuStep_ld24  (s : CPU) : cpuStep s i_ld24  = writeRegCpu (cpuAdvance s 4) 17#5 (read64Mem s.mem (s.reg 11#5 + 24#64)) := rfl
private theorem cpuStep_csd0  (s : CPU) : cpuStep s i_csd0  = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5) (s.reg 14#5) } := rfl
private theorem cpuStep_csd8  (s : CPU) : cpuStep s i_csd8  = { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 10#5 + 8#64) (s.reg 15#5) } := rfl
private theorem cpuStep_sd16  (s : CPU) : cpuStep s i_sd16  = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 10#5 + 16#64) (s.reg 16#5) } := rfl
private theorem cpuStep_sd24  (s : CPU) : cpuStep s i_sd24  = { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 10#5 + 24#64) (s.reg 17#5) } := rfl
private theorem cpuStep_src32 (s : CPU) : cpuStep s i_src32 = writeRegCpu (cpuAdvance s 4) 11#5 (s.reg 11#5 + 32#64) := rfl
private theorem cpuStep_dst32 (s : CPU) : cpuStep s i_dst32 = writeRegCpu (cpuAdvance s 4) 10#5 (s.reg 10#5 + 32#64) := rfl
private theorem cpuStep_sub32 (s : CPU) : cpuStep s i_sub32 = writeRegCpu (cpuAdvance s 2) 12#5 (s.reg 12#5 + (-32#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_j32   (s : CPU) : cpuStep s i_j32   = { s with pc := s.pc + (-38#21 : BitVec 21).signExtend 64 } := rfl
private theorem cpuStep_li8   (s : CPU) : cpuStep s i_li8   = writeRegCpu (cpuAdvance s 2) 13#5 8#64 := rfl
private theorem cpuStep_blt8  (s : CPU) : cpuStep s i_blt8  = { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 16#64 else s.pc + 4#64 } := rfl
private theorem cpuStep_src8  (s : CPU) : cpuStep s i_src8  = writeRegCpu (cpuAdvance s 2) 11#5 (s.reg 11#5 + 8#64) := rfl
private theorem cpuStep_dst8  (s : CPU) : cpuStep s i_dst8  = writeRegCpu (cpuAdvance s 2) 10#5 (s.reg 10#5 + 8#64) := rfl
private theorem cpuStep_sub8  (s : CPU) : cpuStep s i_sub8  = writeRegCpu (cpuAdvance s 2) 12#5 (s.reg 12#5 + (-8#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_j8    (s : CPU) : cpuStep s i_j8    = { s with pc := s.pc + (-14#21 : BitVec 21).signExtend 64 } := rfl
private theorem cpuStep_beqz  (s : CPU) : cpuStep s i_beqz  = { s with pc := if s.reg 12#5 = 0#64 then s.pc + 18#64 else s.pc + 2#64 } := rfl
private theorem cpuStep_lbu   (s : CPU) : cpuStep s i_lbu   = writeRegCpu (cpuAdvance s 4) 14#5 ((s.mem (s.reg 11#5)).zeroExtend 64) := rfl
private theorem cpuStep_sb    (s : CPU) : cpuStep s i_sb    = { cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg 10#5) ((s.reg 14#5).setWidth 8) } := rfl
private theorem cpuStep_src1  (s : CPU) : cpuStep s i_src1  = writeRegCpu (cpuAdvance s 2) 11#5 (s.reg 11#5 + 1#64) := rfl
private theorem cpuStep_dst1  (s : CPU) : cpuStep s i_dst1  = writeRegCpu (cpuAdvance s 2) 10#5 (s.reg 10#5 + 1#64) := rfl
private theorem cpuStep_sub1  (s : CPU) : cpuStep s i_sub1  = writeRegCpu (cpuAdvance s 2) 12#5 (s.reg 12#5 + (-1#12 : BitVec 12).signExtend 64) := rfl
private theorem cpuStep_j1    (s : CPU) : cpuStep s i_j1    = { s with pc := s.pc + (-16#21 : BitVec 21).signExtend 64 } := rfl
private theorem cpuStep_jr    (s : CPU) : cpuStep s i_jr    = { s with pc := s.reg 1#5 } := rfl

private theorem reg_writeRegCpu_ne {s : CPU} {w r : Reg} {v : Addr} (hne : r ≠ w) :
    (writeRegCpu s w v).reg r = s.reg r := by
  by_cases hw : w = 0#5 <;> simp [writeRegCpu, hw, CPU.reg, hne]

private theorem writeRegCpu_pc (s : CPU) (w : Reg) (v : Addr) :
    (writeRegCpu s w v).pc = s.pc := by
  by_cases hw : w = 0#5 <;> simp [writeRegCpu, hw]

private theorem writeRegCpu_mem (s : CPU) (w : Reg) (v : Addr) :
    (writeRegCpu s w v).mem = s.mem := by
  by_cases hw : w = 0#5 <;> simp [writeRegCpu, hw]

private theorem loaded_of_mem_eq {base : Addr} {s s0 : CPU}
    (hl : Loaded base s0) (hm : s.mem = s0.mem) : Loaded base s :=
  ⟨hl.1, hl.2.1, fun i hi => by rw [hm]; exact hl.2.2 i hi⟩

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def fixEnv (e : Env) : Prop :=
  e.textBytes = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat (bytes0.size + 2) p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Lemmas -/

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_decode_register (word : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem decode_zero_reg : zreg = .Regidx 0#5 := rfl
private theorem decode_reg_bne (r q : BitVec 5) : ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_or (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00b566b3#32).run s = .ok i_or s := by
  unfold ext_decode encdec_backwards i_or
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_andi (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8a9d#16).run s = .ok i_andi s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_andi
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec_bnez (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe2a1#16).run s = .ok i_bnez s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_bnez
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_li32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x02000693#32).run s = .ok i_li32 s := by
  unfold ext_decode encdec_backwards i_li32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_blt32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x02d66463#32).run s = .ok i_blt32 s := by
  unfold ext_decode encdec_backwards i_blt32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_cld0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6198#16).run s = .ok i_cld0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld0
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec_cld8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x659c#16).run s = .ok i_cld8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_cld8
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0105b803#32).run s = .ok i_ld16 s := by
  unfold ext_decode encdec_backwards i_ld16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld24 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0185b883#32).run s = .ok i_ld24 s := by
  unfold ext_decode encdec_backwards i_ld24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_csd0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe118#16).run s = .ok i_csd0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_csd0
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

private theorem dec_csd8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe51c#16).run s = .ok i_csd8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_csd8
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd16 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x01053823#32).run s = .ok i_sd16 s := by
  unfold ext_decode encdec_backwards i_sd16
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd24 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x01153c23#32).run s = .ok i_sd24 s := by
  unfold ext_decode encdec_backwards i_sd24
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_src32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x02058593#32).run s = .ok i_src32 s := by
  unfold ext_decode encdec_backwards i_src32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_dst32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x02050513#32).run s = .ok i_dst32 s := by
  unfold ext_decode encdec_backwards i_dst32
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_sub32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1601#16).run s = .ok i_sub32 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_sub32
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_j32 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xbfe9#16).run s = .ok i_j32 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_j32
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_li8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x46a1#16).run s = .ok i_li8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_li8
  simp (config := {decide := true}) [run_andM, run_decode_register, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_blt8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00d66863#32).run s = .ok i_blt8 s := by
  unfold ext_decode encdec_backwards i_blt8
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_src8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x05a1#16).run s = .ok i_src8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_src8
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_dst8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0521#16).run s = .ok i_dst8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_dst8
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sub8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x1661#16).run s = .ok i_sub8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_sub8
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_j8 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xbfcd#16).run s = .ok i_j8 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_j8
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_beqz (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xca09#16).run s = .ok i_beqz s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_beqz
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare, encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lbu (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x0005c703#32).run s = .ok i_lbu s := by
  unfold ext_decode encdec_backwards i_lbu
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sb (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode 0x00e50023#32).run s = .ok i_sb s := by
  unfold ext_decode encdec_backwards i_sb
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_currentlyEnabled_pause,
    run_zicfilp_off s b.bare, run_decode_register, Sail.BitVec.extractLsb, BitVec.extractLsb,
    ite_false, ite_true]
  congr

private theorem dec_src1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0585#16).run s = .ok i_src1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_src1
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_dst1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x0505#16).run s = .ok i_dst1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_dst1
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sub1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x167d#16).run s = .ok i_sub1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_sub1
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_j1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xbfc5#16).run s = .ok i_j1 s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_j1
  simp (config := {decide := true}) [run_andM, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok i_jr s := by
  unfold ext_decode_compressed encdec_compressed_backwards i_jr
  simp (config := {decide := true}) [run_andM, run_decode_register, decode_zero_reg,
    decode_reg_bne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Generic Step Helpers -/

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} {k : Nat}
    (h : ∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a k = true := by
  induction k generalizing a with
  | zero => rfl
  | succ k' ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨?_, ih ?_⟩
    · simpa using h 0 (Nat.zero_lt_succ k')
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1 + j = j + 1 by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem ramWindow_sub {base : Addr} {len off k : Nat}
    (hwin : RAMWindow base len) (hoff : off + k ≤ len) :
    RAMWindow (base + BitVec.ofNat 64 off) k := by
  unfold RAMWindow at hwin ⊢
  have hbase : base.toNat + off < 2 ^ 64 := by omega
  have heq : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hbase]
  rw [heq]; omega

private theorem within_code_sub {base : Addr} {off k : Nat} (hwin : RAMWindow base 92)
    (hoff : off + k ≤ 92) (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) k = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  unfold RAMWindow at hwin
  have hsum : base.toNat + off + j < 2 ^ 64 := by omega
  have heq : ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 j).toNat = base.toNat + off + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64), ← Nat.add_assoc, Nat.mod_eq_of_lt hsum]
  unfold Within
  rw [heq]; omega

private theorem pc_mod2_at (base : Addr) (off : Nat) (hwin : RAMWindow base 92)
    (h4 : base.toNat % 4 = 0) (hoff : off ≤ 92) (heven : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  unfold RAMWindow at hwin
  have hsum : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hsum]
  omega

private theorem step_rvc_c_ld {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 2 ≤ 90) (hoff2 : off % 2 = 0)
    (hw16 : BitVec 16) (hbytes : ((linkedByte (off + 1)).append (linkedByte off)) = hw16)
    (hrvc : isRVC hw16 = true)
    (uimm : BitVec 5) (crs1 crd : BitVec 3) (rs1 rd : Reg) (imm : BitVec 12)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode_compressed hw16).run ms =
      .ok (.Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd))) ms)
    (hexpand : ∀ ms, (executeSupported (.Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd)))).run ms =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0)
    (hcr : canReadSpan canRead (s.reg rs1 + imm.signExtend 64) 8 = true) :
    let ins := instruction.Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m' (writeRegCpu (cpuAdvance s 2) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))) ∧
      ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 2).pc
  have hexec := execute_LOAD8_RAM (setNextPC m fall) s rs1 rd imm
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) (hagree.regs.next fall)
    (hagree.ram.of_mem_eq rfl) hwin hal hcr
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2
    (.Make_instruction_C (.C_LD (uimm, .Cregidx crs1, .Cregidx crd)))
    (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))
    rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) (hexpand _) hexec
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  have hstep := stepScalar_rvc m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    hw16 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_base_ld {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 4 ≤ 90) (hoff2 : off % 2 = 0)
    (hw32 : BitVec 32)
    (hbytes : ((((linkedByte (off + 3)).append (linkedByte (off + 2))).append (linkedByte (off + 1))).append (linkedByte off)) = hw32)
    (h16 : BitVec 16)
    (hbytes2 : ((linkedByte (off + 1)).append (linkedByte off)) = h16)
    (hnrvc : isRVC h16 = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode hw32).run ms =
      .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0)
    (hcr : canReadSpan canRead (s.reg rs1 + imm.signExtend 64) 8 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m' (writeRegCpu (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))) ∧
      ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, hbytes2]; exact hnrvc
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := execute_LOAD8_RAM (setNextPC m fall) s rs1 rd imm
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) (hagree.regs.next fall)
    (hagree.ram.of_mem_eq rfl) hwin hal hcr
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4
    (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)))
    rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) hexec
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  have hstep := stepScalar_base m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by omega) himg)
    hw32 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_rvc_c_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 2 ≤ 90) (hoff2 : off % 2 = 0)
    (hw16 : BitVec 16) (hbytes : ((linkedByte (off + 1)).append (linkedByte off)) = hw16)
    (hrvc : isRVC hw16 = true)
    (uimm : BitVec 5) (crs1 crs2 : BitVec 3) (rs1 rs2 : Reg) (imm : BitVec 12)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode_compressed hw16).run ms =
      .ok (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2))) ms)
    (hexpand : ∀ ms, (executeSupported (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2)))).run ms =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let ins := instruction.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m' { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) } ∧
      ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 2).pc
  have hboard_next := hboard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hag_next := hagree.regs.next fall
  have hram_next := hagree.ram.of_mem_eq rfl
  obtain ⟨m_s, hexec, hms_regs, hms_ram⟩ := execute_STORE8_RAM (setNextPC m fall) s rs2 rs1 imm
    hboard_next hag_next hram_next hwin hal
  have hboard_s : ScalarBoard m_s := hboard_next.of_regs_eq hms_regs
  have hregs_s : RegistersAgree m_s s := SailData.RegistersAgree.of_regs_eq hag_next hms_regs
  have hs_next : RegistersAgree (setPC m_s fall) { s with pc := fall } := hregs_s.setPC fall
  have hret : (retireScalar 2 (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2)))).run m =
      .ok true (setPC m_s fall) := by
    dsimp only [fall] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, hexec, run_bind, run_pure]
    dsimp only [fall]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hms_regs]; exact lookup_setNextPC m _)]
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  have hstep := stepScalar_rvc m (setPC m_s fall) s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    hw16 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  refine ⟨setPC m_s fall, hstep, ⟨⟨hs_next.pc, hs_next.gprs⟩, ?_⟩,
    hboard_s.of_system (SystemRegistersAgree.setPC m_s fall)⟩
  exact hms_ram.of_mem_eq rfl

private theorem step_base_sd {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 4 ≤ 90) (hoff2 : off % 2 = 0)
    (hw32 : BitVec 32)
    (hbytes : ((((linkedByte (off + 3)).append (linkedByte (off + 2))).append (linkedByte (off + 1))).append (linkedByte off)) = hw32)
    (h16 : BitVec 16)
    (hbytes2 : ((linkedByte (off + 1)).append (linkedByte off)) = h16)
    (hnrvc : isRVC h16 = false)
    (imm : BitVec 12) (rs2 rs1 : Reg)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode hw32).run ms =
      .ok (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let ins := instruction.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m' { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) } ∧
      ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, hbytes2]; exact hnrvc
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  obtain ⟨m', hret, hbd', hag'⟩ := retire_store_8 m s hagree hboard rs2 rs1 imm hwin hal
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  have hstep := stepScalar_base m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by omega) himg)
    hw32 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_rvc_c_addi {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 2 ≤ 90) (hoff2 : off % 2 = 0)
    (hw16 : BitVec 16) (hbytes : ((linkedByte (off + 1)).append (linkedByte off)) = hw16)
    (hrvc : isRVC hw16 = true)
    (imm6 : BitVec 6) (rd : Reg) (imm12 : BitVec 12)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode_compressed hw16).run ms =
      .ok (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))) ms)
    (hexpand : ∀ ms, (executeSupported (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd)))).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (imm12, .Regidx rd, .Regidx rd, .ADDI)))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADDI (imm6, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m' (writeRegCpu (cpuAdvance s 2) rd (s.reg rd + imm12.signExtend 64)) ∧
      ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) imm12 rd rd .ADDI
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2
    (.Make_instruction_C (.C_ADDI (imm6, .Regidx rd)))
    (.Make_instruction_I (.ITYPE (imm12, .Regidx rd, .Regidx rd, .ADDI)))
    rd (s.reg rd + imm12.signExtend 64) (hexpand _) hexec
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  have hstep := stepScalar_rvc m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    hw16 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_rvc_c_j {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 2 ≤ 90) (hoff2 : off % 2 = 0)
    (hw16 : BitVec 16) (hbytes : ((linkedByte (off + 1)).append (linkedByte off)) = hw16)
    (hrvc : isRVC hw16 = true)
    (imm11 : BitVec 11) (imm21 : BitVec 21) (himm2 : (imm21.signExtend 64).toNat % 2 = 0)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode_compressed hw16).run ms =
      .ok (.Make_instruction_C (.C_J imm11)) ms)
    (hexpand : ∀ ms, (executeSupported (.Make_instruction_C (.C_J imm11))).run ms =
      .ok (.ExecuteAs (.Make_instruction_J (.JAL (imm21, .Regidx 0#5)))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_J imm11)
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m' { s with pc := s.pc + imm21.signExtend 64 } ∧
      ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  let fall := (cpuAdvance s 2).pc
  have hexec := run_JAL (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 0#5 imm21 fall
    (lookup_setNextPC m fall) himm2 hpc2
  obtain ⟨m', hret, hbd', hag'⟩ := retire_jump_expanded m s hagree hboard 2
    (.Make_instruction_C (.C_J imm11))
    (.Make_instruction_J (.JAL (imm21, .Regidx 0#5))) (s.pc + imm21.signExtend 64)
    (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    hw16 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_base_bltu {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (off : Nat) (hoff : off + 4 ≤ 90) (hoff2 : off % 2 = 0)
    (hw32 : BitVec 32)
    (hbytes : ((((linkedByte (off + 3)).append (linkedByte (off + 2))).append (linkedByte (off + 1))).append (linkedByte off)) = hw32)
    (h16 : BitVec 16)
    (hbytes2 : ((linkedByte (off + 1)).append (linkedByte off)) = h16)
    (hnrvc : isRVC h16 = false)
    (imm : BitVec 13) (rs2 rs1 : Reg) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : ∀ ms, ScalarBoard ms → (ext_decode hw32).run ms =
      .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) ms)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      StateAgrees canRead m'
        { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat then s.pc + imm.signExtend 64 else s.pc + 4#64 } ∧
      ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte off (by rw [bytes0_size]; omega) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, hbytes2]; exact hnrvc
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hpc2 : s.pc.toNat % 2 = 0 := hpc ▸ pc_mod2_at base off hwinP hload.2.1 (by omega) hoff2
  have halign : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1 := by
    have hmod2 : (s.pc + imm.signExtend 64).toNat % 2 = 0 := by
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
      omega
    dsimp only [Sail.BitVec.access, BitVec.extractLsb, BitVec.extractLsb']
    have h0 : (s.pc + imm.signExtend 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hmod2]
      rfl
    simp [h0]
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_BLTU (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)).bare imm rs2 rs1 halign
  have hcond_rw : (if (s.reg rs1).toNat < (s.reg rs2).toNat
      then setNextPC (setNextPC m fall) (s.pc + imm.signExtend 64) else setNextPC m fall) =
      (if decide ((s.reg rs1).toNat < (s.reg rs2).toNat)
      then setNextPC (setNextPC m fall) (s.pc + imm.signExtend 64) else setNextPC m fall) := by
    by_cases hc : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hc]
  rw [hcond_rw] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_branch m s hagree hboard 4
    (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))
    (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64) hexec
  have hstep := stepScalar_base m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by omega))
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by omega) himg)
    (fun _ => by
      rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact within_code_sub hwinP (by omega) himg)
    hw32 (hpc ▸ hw.trans hbytes) hrvc _ (hdec m hboard) hret
  have hcpu_eq : { s with pc := if (s.reg rs1).toNat < (s.reg rs2).toNat then s.pc + imm.signExtend 64 else s.pc + 4#64 } =
      { s with pc := if decide ((s.reg rs1).toNat < (s.reg rs2).toNat) then s.pc + imm.signExtend 64 else fall } := by
    by_cases hc : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hc, fall]
  exact ⟨m', hstep, hcpu_eq ▸ hag', hbd'⟩

/-! ## Individual Instruction Step Lemmas -/

private theorem step_0 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 0) :
    ∃ m', stepScalar.run m = .ok (some i_or) m' ∧
      StateAgrees canRead m' (cpuStep s i_or) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 0 (by rw [bytes0_size]; decide) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte 0 (by rw [bytes0_size]; decide) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, linkedWord2_0]; decide
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_RTYPE (setNextPC m fall) s (hagree.regs.next fall) 11#5 10#5 13#5 .OR
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i_or 13#5 (s.reg 10#5 ||| s.reg 11#5) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 0 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact within_code_sub hwinP (by decide) himg)
    0x00b566b3#32 (hpc ▸ hw.trans linkedWord4_0) hrvc i_or (dec_or m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 4) :
    ∃ m', stepScalar.run m = .ok (some i_andi) m' ∧
      StateAgrees canRead m' (cpuStep s i_andi) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 4 (by rw [bytes0_size]; decide) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i_andi).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (7#12, .Regidx 13#5, .Regidx 13#5, .ANDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, sign_extend, zero_extend]; decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 7#12 13#5 13#5 .ANDI
  rw [show (7#12 : BitVec 12).signExtend 64 = 7#64 from by decide] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i_andi
    (.Make_instruction_I (.ITYPE (7#12, .Regidx 13#5, .Regidx 13#5, .ANDI)))
    13#5 (s.reg 13#5 &&& 7#64) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 4 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x8a9d#16 (hpc ▸ hw.trans linkedWord2_4) (by decide) i_andi (dec_andi m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_6 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 6) :
    ∃ m', stepScalar.run m = .ok (some i_bnez) m' ∧
      StateAgrees canRead m' (cpuStep s i_bnez) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 6 (by rw [bytes0_size]; decide) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hpc2 := hpc ▸ pc_mod2_at base 6 hwinP hload.2.1 (by decide) (by decide)
  have hexpand : ∀ ms, (executeSupported i_bnez).run ms =
      .ok (.ExecuteAs (.Make_instruction_B (.BTYPE (64#13, .Regidx 0#5, .Regidx 13#5, .BNE)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, sign_extend, zreg]; decide
  let fall := (cpuAdvance s 2).pc
  have hexec := run_BTYPE_BNE (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 13#5 0#5 64#13 (by decide) hpc2
  have h0 : s.reg 0#5 = 0#64 := rfl
  have h64 : (64#13 : BitVec 13).signExtend 64 = 64#64 := rfl
  rw [h0, h64] at hexec
  have hcond_rw : (if s.reg 13#5 ≠ 0#64
      then setNextPC (setNextPC m fall) (s.pc + 64#64) else setNextPC m fall) =
      (if decide (s.reg 13#5 ≠ 0#64)
      then setNextPC (setNextPC m fall) (s.pc + 64#64) else setNextPC m fall) := by
    by_cases hc : s.reg 13#5 ≠ 0#64 <;> simp [hc]
  rw [hcond_rw] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_branch_expanded m s hagree hboard 2 i_bnez
    (.Make_instruction_B (.BTYPE (64#13, .Regidx 0#5, .Regidx 13#5, .BNE)))
    (decide (s.reg 13#5 ≠ 0#64)) (s.pc + 64#64) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0xe2a1#16 (hpc ▸ hw.trans linkedWord2_6) (by decide) i_bnez (dec_bnez m hboard) hret
  have hcpu_eq : cpuStep s i_bnez =
      { s with pc := if decide (s.reg 13#5 ≠ 0#64) then s.pc + 64#64 else fall } := by
    rw [cpuStep_bnez]
    by_cases hc : s.reg 13#5 ≠ 0#64 <;> simp [hc, fall]
  exact ⟨m', hstep, hcpu_eq ▸ hag', hbd'⟩

private theorem step_8 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 8) :
    ∃ m', stepScalar.run m = .ok (some i_li32) m' ∧
      StateAgrees canRead m' (cpuStep s i_li32) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 8 (by rw [bytes0_size]; decide) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte 8 (by rw [bytes0_size]; decide) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, linkedWord2_8]; decide
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 32#12 0#5 13#5 .ADDI
  have h0 : s.reg 0#5 + (32#12 : BitVec 12).signExtend 64 = 32#64 := by simp [CPU.reg]
  dsimp only at hexec; rw [h0] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i_li32 13#5 32#64 hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 8 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact within_code_sub hwinP (by decide) himg)
    0x02000693#32 (hpc ▸ hw.trans linkedWord4_8) hrvc i_li32 (dec_li32 m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_40 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 40) :
    ∃ m', stepScalar.run m = .ok (some i_src32) m' ∧
      StateAgrees canRead m' (cpuStep s i_src32) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 40 (by rw [bytes0_size]; decide) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte 40 (by rw [bytes0_size]; decide) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, linkedWord2_40]; decide
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 32#12 11#5 11#5 .ADDI
  rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i_src32 11#5 (s.reg 11#5 + 32#64) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 40 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact within_code_sub hwinP (by decide) himg)
    0x02058593#32 (hpc ▸ hw.trans linkedWord4_40) hrvc i_src32 (dec_src32 m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_44 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 44) :
    ∃ m', stepScalar.run m = .ok (some i_dst32) m' ∧
      StateAgrees canRead m' (cpuStep s i_dst32) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 44 (by rw [bytes0_size]; decide) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte 44 (by rw [bytes0_size]; decide) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, linkedWord2_44]; decide
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 32#12 10#5 10#5 .ADDI
  rw [show (32#12 : BitVec 12).signExtend 64 = 32#64 from rfl] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i_dst32 10#5 (s.reg 10#5 + 32#64) hexec
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 44 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact within_code_sub hwinP (by decide) himg)
    0x02050513#32 (hpc ▸ hw.trans linkedWord4_44) hrvc i_dst32 (dec_dst32 m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_52 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 52) :
    ∃ m', stepScalar.run m = .ok (some i_li8) m' ∧
      StateAgrees canRead m' (cpuStep s i_li8) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 52 (by rw [bytes0_size]; decide) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i_li8).run ms =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (8#12, .Regidx 0#5, .Regidx 13#5, .ADDI)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [sign_extend, zreg]; decide
  let fall := (cpuAdvance s 2).pc
  have hexec := exec_ITYPE (setNextPC m fall) s (hagree.regs.next fall) 8#12 0#5 13#5 .ADDI
  have h0 : s.reg 0#5 + (8#12 : BitVec 12).signExtend 64 = 8#64 := by simp [CPU.reg]
  dsimp only at hexec; rw [h0] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr_expanded m s hagree hboard 2 i_li8
    (.Make_instruction_I (.ITYPE (8#12, .Regidx 0#5, .Regidx 13#5, .ADDI)))
    13#5 8#64 (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 52 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x46a1#16 (hpc ▸ hw.trans linkedWord2_52) (by decide) i_li8 (dec_li8 m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_70 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 70) :
    ∃ m', stepScalar.run m = .ok (some i_beqz) m' ∧
      StateAgrees canRead m' (cpuStep s i_beqz) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 70 (by rw [bytes0_size]; decide) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hpc2 := hpc ▸ pc_mod2_at base 70 hwinP hload.2.1 (by decide) (by decide)
  have hexpand : ∀ ms, (executeSupported i_beqz).run ms =
      .ok (.ExecuteAs (.Make_instruction_B (.BTYPE (18#13, .Regidx 0#5, .Regidx 12#5, .BEQ)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]
    simp [creg2reg_idx, sign_extend, zreg]; decide
  let fall := (cpuAdvance s 2).pc
  have hexec := run_BTYPE_BEQ (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 12#5 0#5 18#13 (by decide) hpc2
  have h0 : s.reg 0#5 = 0#64 := rfl
  have h18 : (18#13 : BitVec 13).signExtend 64 = 18#64 := rfl
  rw [h0, h18] at hexec
  have hcond_rw : (if s.reg 12#5 = 0#64
      then setNextPC (setNextPC m fall) (s.pc + 18#64) else setNextPC m fall) =
      (if decide (s.reg 12#5 = 0#64)
      then setNextPC (setNextPC m fall) (s.pc + 18#64) else setNextPC m fall) := by
    by_cases hc : s.reg 12#5 = 0#64 <;> simp [hc]
  rw [hcond_rw] at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_branch_expanded m s hagree hboard 2 i_beqz
    (.Make_instruction_B (.BTYPE (18#13, .Regidx 0#5, .Regidx 12#5, .BEQ)))
    (decide (s.reg 12#5 = 0#64)) (s.pc + 18#64) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard hpc2
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0xca09#16 (hpc ▸ hw.trans linkedWord2_70) (by decide) i_beqz (dec_beqz m hboard) hret
  have hcpu_eq : cpuStep s i_beqz =
      { s with pc := if decide (s.reg 12#5 = 0#64) then s.pc + 18#64 else fall } := by
    rw [cpuStep_beqz]
    by_cases hc : s.reg 12#5 = 0#64 <;> simp [hc, fall]
  exact ⟨m', hstep, hcpu_eq ▸ hag', hbd'⟩

private theorem step_72 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 72)
    (hwin : RAMWindow (s.reg 11#5) 1) (hcr : canReadSpan canRead (s.reg 11#5) 1 = true) :
    ∃ m', stepScalar.run m = .ok (some i_lbu) m' ∧
      StateAgrees canRead m' (cpuStep s i_lbu) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 72 (by rw [bytes0_size]; decide) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte 72 (by rw [bytes0_size]; decide) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, linkedWord2_72]; decide
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  let fall := (cpuAdvance s 4).pc
  have hexec := execute_LOAD1_RAM (setNextPC m fall) s 11#5 14#5 0#12 true
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) (hagree.regs.next fall)
    (hagree.ram.of_mem_eq rfl)
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hexec
  dsimp only at hexec
  obtain ⟨m', hret, hbd', hag'⟩ := retire_gpr m s hagree hboard 4 i_lbu 14#5 ((s.mem (s.reg 11#5)).zeroExtend 64)
    (hexec hwin hcr)
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 72 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact within_code_sub hwinP (by decide) himg)
    0x0005c703#32 (hpc ▸ hw.trans linkedWord4_72) hrvc i_lbu (dec_lbu m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_76 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 76)
    (hwin : RAMWindow (s.reg 10#5) 1) :
    ∃ m', stepScalar.run m = .ok (some i_sb) m' ∧
      StateAgrees canRead m' (cpuStep s i_sb) ∧ ScalarBoard m' := by
  have hw := readValue_code_4 s base bytes0.size linkedByte 76 (by rw [bytes0_size]; decide) hload.2.2
  have h2 := readValue_code_2 s base bytes0.size linkedByte 76 (by rw [bytes0_size]; decide) hload.2.2
  have hrvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, h2, linkedWord2_76]; decide
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have h0_12 : (0#12 : BitVec 12).signExtend 64 = 0#64 := rfl
  obtain ⟨m', hret, hbd', hag'⟩ := retire_store_byte m s hagree hboard 10#5 14#5 0#12
    (by simpa [h0_12] using hwin)
  rw [h0_12, BitVec.add_zero] at hag'
  have hstep := stepScalar_base m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 76 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => by rw [hpc, BitVec.add_assoc, ← BitVec.ofNat_add]; exact within_code_sub hwinP (by decide) himg)
    0x00e50023#32 (hpc ▸ hw.trans linkedWord4_76) hrvc i_sb (dec_sb m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

private theorem step_88 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr) (hagree : StateAgrees canRead m s)
    (hboard : ScalarBoard m) (hload : Loaded base s)
    (himg : ∀ p, Within base.toNat 92 p → canRead p 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 88)
    (hra : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some i_jr) m' ∧
      StateAgrees canRead m' (cpuStep s i_jr) ∧ ScalarBoard m' := by
  have hw := readValue_code_2 s base bytes0.size linkedByte 88 (by rw [bytes0_size]; decide) hload.2.2
  have hwinP : RAMWindow base 92 := by simpa [bytes0_size] using hload.1
  have hexpand : ∀ ms, (executeSupported i_jr).run ms =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) ms := by
    intro ms; dsimp only [executeSupported, executeScalar]; rfl
  let fall := (cpuAdvance s 2).pc
  have hexec := run_JALR_zero (setNextPC m fall) s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall
    (lookup_setNextPC m fall) hra
  obtain ⟨m', hret, hbd', hag'⟩ := retire_jump_expanded m s hagree hboard 2 i_jr
    (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))) (s.reg 1#5) (hexpand _) hexec
  have hstep := stepScalar_rvc m m' s hagree hboard
    (hpc ▸ pc_mod2_at base 88 hwinP hload.2.1 (by decide) (by decide))
    (hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ ramWindow_sub hwinP (by decide))
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    (fun _ => hpc ▸ within_code_sub hwinP (by decide) himg)
    0x8082#16 (hpc ▸ hw.trans linkedWord2_88) (by decide) i_jr (dec_jr m hboard) hret
  exact ⟨m', hstep, hag', hbd'⟩

/-! ## Memory, Alignment & Address Helpers -/

private theorem getLsbD_append' {n m : Nat} (x : BitVec n) (y : BitVec m) (i : Nat) :
    (x.append y).getLsbD i = if i < m then y.getLsbD i else x.getLsbD (i - m) :=
  BitVec.getLsbD_append

private theorem addr_add_nat_uncond (x d : Nat) : addr x + BitVec.ofNat 64 d = addr (x + d) := by
  simp only [addr, ← BitVec.ofNat_add]

private theorem read64Mem_extractLsb_byte (m : Lantern.Reference.Memory) (base : Nat)
    (hfit : Fits base 8) (j : Nat) (hj : j < 8) :
    (read64Mem m (addr base)).extractLsb' (8 * j) 8 = m (addr (base + j)) := by
  have hAddr : ∀ k : Nat, k < 8 → addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk =>
    addr_add_nat base k (by unfold Fits at hfit; omega)
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  dsimp only [read64Mem]
  rw [BitVec.getLsbD_extractLsb']
  simp only [hb, decide_true, Bool.true_and]
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hAddr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hAddr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hAddr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hAddr 7 (by omega)]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [getLsbD_append']
  · simp [hb]
  · simp [show ¬(8 * 1 + b < 8) by omega, show 8 * 1 + b - 8 = b by omega, hb]
  · simp [show ¬(8 * 2 + b < 8) by omega, show ¬(8 * 2 + b - 8 < 8) by omega,
      show 8 * 2 + b - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 3 + b < 8) by omega, show ¬(8 * 3 + b - 8 < 8) by omega,
      show ¬(8 * 3 + b - 8 - 8 < 8) by omega, show 8 * 3 + b - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 4 + b < 8) by omega, show ¬(8 * 4 + b - 8 < 8) by omega,
      show ¬(8 * 4 + b - 8 - 8 < 8) by omega, show ¬(8 * 4 + b - 8 - 8 - 8 < 8) by omega,
      show 8 * 4 + b - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 5 + b < 8) by omega, show ¬(8 * 5 + b - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 < 8) by omega, show ¬(8 * 5 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 5 + b - 8 - 8 - 8 - 8 < 8) by omega, show 8 * 5 + b - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 6 + b < 8) by omega, show ¬(8 * 6 + b - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 < 8) by omega, show ¬(8 * 6 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 6 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 6 + b - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]
  · simp [show ¬(8 * 7 + b < 8) by omega, show ¬(8 * 7 + b - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 < 8) by omega, show ¬(8 * 7 + b - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show ¬(8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
      show 8 * 7 + b - 8 - 8 - 8 - 8 - 8 - 8 - 8 = b by omega, hb]

private theorem read64Mem_eq_of_eq (m1 m2 : Lantern.Reference.Memory) (base : Nat) (hfit : Fits base 8)
    (h : ∀ j < 8, m1 (addr (base + j)) = m2 (addr (base + j))) :
    read64Mem m1 (addr base) = read64Mem m2 (addr base) := by
  have hAddr : ∀ k : Nat, k < 8 → addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk =>
    addr_add_nat base k (by unfold Fits at hfit; omega)
  dsimp only [read64Mem]
  have h0 := h 0 (by omega)
  rw [Nat.add_zero] at h0
  rw [h0,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hAddr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hAddr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hAddr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hAddr 7 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem store64Mem_read64Mem_byte (mem m0 : Lantern.Reference.Memory) (dst src : Nat)
    (hfitD : Fits dst 8) (hfitS : Fits src 8) (j : Nat) (hj : j < 8) :
    store64Mem mem (addr dst) (read64Mem m0 (addr src)) (addr (dst + j)) = m0 (addr (src + j)) := by
  rw [store64Mem_byte mem dst _ hfitD j hj, read64Mem_extractLsb_byte m0 src hfitS j hj]

private theorem writeMem1_eq (m : Lantern.Reference.Memory) (p : Addr) (v : BitVec 8) :
    writeMem1 m p v p = v := by
  simp [writeMem1]

private theorem writeMem1_ne (m : Lantern.Reference.Memory) {p q : Addr} (v : BitVec 8) (hne : q ≠ p) :
    writeMem1 m p v q = m q := by
  simp [writeMem1, hne]

private theorem addr_dst_ne_src_of_entry {dst src n j k : Nat}
    (hfitD : Fits dst n) (hfitS : Fits src n)
    (hord : Apart dst n src n ∨ dst ≤ src) (hj : j < k) (hk : k < n) :
    addr (src + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hs : src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
  have hd : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hd] at ht
  rcases hord with (h1 | h2) | h3 <;> omega

private theorem addr_dst_ne_self_of_lt {dst n j k : Nat}
    (hfitD : Fits dst n) (hj : j < k) (hk : k < n) :
    addr (dst + k) ≠ addr (dst + j) := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hklt : dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
  have hjlt : dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hjlt] at ht
  omega

private theorem or_and7_eq_zero_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((addr x ||| addr y) &&& 7#64) = 0#64 ↔ (x % 8 = 0 ∧ y % 8 = 0) := by
  constructor
  · intro h
    have hb : ∀ i < 3, (addr x).getLsbD i = false ∧ (addr y).getLsbD i = false := by
      intro i hi
      have hi64 : i < 64 := by omega
      have hget := congrArg (fun bv => BitVec.getLsbD bv i) h
      have h7 : (7#64 : BitVec 64).getLsbD i = true := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h7, Bool.and_true, BitVec.getLsbD_zero] at hget
      cases hx' : (addr x).getLsbD i <;> cases hy' : (addr y).getLsbD i <;> simp_all
    have hx_bit : ∀ i < 3, Nat.testBit x i = false := fun i hi => by
      have h := (hb i hi).1
      simpa [addr, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] using h
    have hy_bit : ∀ i < 3, Nat.testBit y i = false := fun i hi => by
      have h := (hb i hi).2
      simpa [addr, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy] using h
    have mod8_of_bits : ∀ z : Nat, (∀ i < 3, Nat.testBit z i = false) → z % 8 = 0 := by
      intro z hz
      have h8 : z % 8 < 8 := Nat.mod_lt z (by decide)
      have htb : ∀ i < 3, Nat.testBit (z % 8) i = false := fun i hi => by
        rw [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]; simp [hi, hz i hi]
      exact (by decide : ∀ q < 8, Nat.testBit q 0 = false → Nat.testBit q 1 = false → Nat.testBit q 2 = false → q = 0)
        (z % 8) h8 (htb 0 (by omega)) (htb 1 (by omega)) (htb 2 (by omega))
    exact ⟨mod8_of_bits x hx_bit, mod8_of_bits y hy_bit⟩
  · rintro ⟨hx8, hy8⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
    by_cases hi3 : i < 3
    · have hget_zero : ∀ z : Nat, z < 2 ^ 64 → z % 8 = 0 → (addr z).getLsbD i = false := fun z hz h8 => by
        simp only [addr, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz, Nat.testBit,
          Nat.shiftRight_eq_div_pow]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp <;> omega
      rw [hget_zero x hx hx8, hget_zero y hy hy8]; simp
    · have h7 : (7#64 : BitVec 64).getLsbD i = false := by
        simp only [BitVec.getLsbD, show (7#64 : BitVec 64).toNat = 7 from rfl,
          Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : 7 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      rw [h7, Bool.and_false]

private theorem data_ramWindow_span {canRead : Addr → Nat → Bool}
    (hwin_of : ∀ a, canRead a 1 = true → RAMWindow a 1)
    (hperm : ∀ p, Within base len p → canRead p 1 = true)
    (hfit : Fits base len) (off size : Nat) (hsize : 0 < size) (hoff : off + size ≤ len) :
    RAMWindow (addr (base + off)) size ∧ canReadSpan canRead (addr (base + off)) size = true := by
  have hsum0 : base + off < 2 ^ 64 := by unfold Fits at hfit; omega
  have hw0 : RAMWindow (addr (base + off)) 1 :=
    hwin_of _ (hperm _ (by
      change base ≤ (addr (base + off)).toNat ∧ (addr (base + off)).toNat < base + len
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum0]; omega))
  have hwEnd : RAMWindow (addr (base + off + (size - 1))) 1 :=
    hwin_of _ (hperm _ (by
      have hsumE : base + off + (size - 1) < 2 ^ 64 := by unfold Fits at hfit; omega
      change base ≤ (addr (base + off + (size - 1))).toNat ∧ (addr (base + off + (size - 1))).toNat < base + len
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumE]; omega))
  have hlo : 0x80000000 ≤ (addr (base + off)).toNat := hw0.1
  have hhi : (addr (base + off)).toNat + size ≤ 0x100000000 := by
    have h1 := hwEnd.2
    have hsumE : base + off + (size - 1) < 2 ^ 64 := by unfold Fits at hfit; omega
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum0]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumE] at h1
    omega
  have hlt64 : base + off + size < 2 ^ 64 := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum0] at hhi; omega
  refine ⟨⟨hlo, hhi⟩, ?_⟩
  have hspan : ∀ k j, j + k ≤ size → canReadSpan canRead (addr (base + off + j)) k = true := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro j hjk
      have hsumj : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
      have hcrj : canRead (addr (base + off + j)) 1 = true := hperm _ (by
        change base ≤ (addr (base + off + j)).toNat ∧ (addr (base + off + j)).toNat < base + len
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumj]; omega)
      have hsucc : addr (base + off + j) + 1#64 = addr (base + off + (j + 1)) := by
        rw [addr_add_nat _ 1 (by omega), Nat.add_assoc]
      simp only [canReadSpan, Bool.and_eq_true, hcrj, true_and, hsucc]
      exact ih (j + 1) (by omega)
  simpa using hspan size 0 (by omega)

/-! ## Access Sequences & Within Lemmas -/

private def loop32Accesses (dst src : Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | k, q + 1 =>
    [ ⟨false, addr (src + k), 8⟩,
      ⟨false, addr (src + k + 8), 8⟩,
      ⟨false, addr (src + k + 16), 8⟩,
      ⟨false, addr (src + k + 24), 8⟩,
      ⟨true, addr (dst + k), 8⟩,
      ⟨true, addr (dst + k + 8), 8⟩,
      ⟨true, addr (dst + k + 16), 8⟩,
      ⟨true, addr (dst + k + 24), 8⟩ ] ++ loop32Accesses dst src (k + 32) q

private def loop8Accesses (dst src : Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | k, q + 1 =>
    [ ⟨false, addr (src + k), 8⟩,
      ⟨true, addr (dst + k), 8⟩ ] ++ loop8Accesses dst src (k + 8) q

private def loop1Accesses (dst src : Nat) : Nat → Nat → List DataAccess
  | _, 0 => []
  | k, r + 1 =>
    [ ⟨false, addr (src + k), 1⟩,
      ⟨true, addr (dst + k), 1⟩ ] ++ loop1Accesses dst src (k + 1) r

private theorem span8_within {base a n : Nat} (hfit : Fits base n)
    (hlo : base ≤ a) (hhi : a + 8 ≤ base + n)
    {p : BitVec 64} (hp : p ∈ (⟨w, addr a, 8⟩ : DataAccess).addresses) :
    Within base n p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hsum : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat a j hsum]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

private theorem span1_within {base a n : Nat} (hfit : Fits base n)
    (hlo : base ≤ a) (hhi : a + 1 ≤ base + n)
    {p : BitVec 64} (hp : p ∈ (⟨w, addr a, 1⟩ : DataAccess).addresses) :
    Within base n p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hj0 : j = 0 := by omega
  subst hj0
  have hsum : a < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.add_zero, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  omega

private theorem loop32Accesses_within (dst src n : Nat) (hfitD : Fits dst n) (hfitS : Fits src n) :
    ∀ q k, k + 32 * q ≤ n → ∀ acc ∈ loop32Accesses dst src k q,
      (acc.write = false → ∀ p ∈ acc.addresses, Within src n p) ∧
      (acc.write = true → ∀ p ∈ acc.addresses, Within dst n p)
  | 0, _, _, acc, hacc => by simp [loop32Accesses] at hacc
  | q + 1, k, hle, acc, hacc => by
    simp only [loop32Accesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrec
    · exact ⟨fun _ p hp => span8_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · exact ⟨fun _ p hp => span8_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · exact ⟨fun _ p hp => span8_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · exact ⟨fun _ p hp => span8_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), fun _ p hp => span8_within hfitD (by omega) (by omega) hp⟩
    · exact ⟨(fun h => by cases h), fun _ p hp => span8_within hfitD (by omega) (by omega) hp⟩
    · exact ⟨(fun h => by cases h), fun _ p hp => span8_within hfitD (by omega) (by omega) hp⟩
    · exact ⟨(fun h => by cases h), fun _ p hp => span8_within hfitD (by omega) (by omega) hp⟩
    · exact loop32Accesses_within dst src n hfitD hfitS q (k + 32) (by omega) acc hrec

private theorem loop8Accesses_within (dst src n : Nat) (hfitD : Fits dst n) (hfitS : Fits src n) :
    ∀ q k, k + 8 * q ≤ n → ∀ acc ∈ loop8Accesses dst src k q,
      (acc.write = false → ∀ p ∈ acc.addresses, Within src n p) ∧
      (acc.write = true → ∀ p ∈ acc.addresses, Within dst n p)
  | 0, _, _, acc, hacc => by simp [loop8Accesses] at hacc
  | q + 1, k, hle, acc, hacc => by
    simp only [loop8Accesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with (rfl | rfl) | hrec
    · exact ⟨fun _ p hp => span8_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), fun _ p hp => span8_within hfitD (by omega) (by omega) hp⟩
    · exact loop8Accesses_within dst src n hfitD hfitS q (k + 8) (by omega) acc hrec

private theorem loop1Accesses_within (dst src n : Nat) (hfitD : Fits dst n) (hfitS : Fits src n) :
    ∀ r k, k + r ≤ n → ∀ acc ∈ loop1Accesses dst src k r,
      (acc.write = false → ∀ p ∈ acc.addresses, Within src n p) ∧
      (acc.write = true → ∀ p ∈ acc.addresses, Within dst n p)
  | 0, _, _, acc, hacc => by simp [loop1Accesses] at hacc
  | r + 1, k, hle, acc, hacc => by
    simp only [loop1Accesses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with (rfl | rfl) | hrec
    · exact ⟨fun _ p hp => span1_within hfitS (by omega) (by omega) hp, (fun h => by cases h)⟩
    · exact ⟨(fun h => by cases h), fun _ p hp => span1_within hfitD (by omega) (by omega) hp⟩
    · exact loop1Accesses_within dst src n hfitD hfitS r (k + 1) (by omega) acc hrec

/-! ## Loop Simulations (1B, 8B, 32B) -/

private def regPreserved (s f : CPU) : Prop :=
  ∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
    r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → r ≠ 17#5 → f.reg r = s.reg r

private theorem run_loop1 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = bytes0.size)
    (himg : ∀ p, Within e.base.toNat 92 p → e.canRead p 1 = true)
    (hload0 : Loaded e.base e.cpu)
    (hwinOf : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a) :
    ∀ rem k m_cur s, k + rem = a.n →
      StateAgrees e.canRead m_cur s → ScalarBoard m_cur →
      s.pc = e.base + BitVec.ofNat 64 70 →
      s.reg 10#5 = addr (a.dst + k) →
      s.reg 11#5 = addr (a.src + k) →
      s.reg 12#5 = BitVec.ofNat 64 rem →
      Loaded e.base s →
      (∀ j < k, s.mem (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem p = m p) →
      regPreserved e.cpu s →
      ∃ fSail fCpu evs, SailWalk e.canRead m_cur s fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        (∀ r : Reg, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
          r ≠ 14#5 → r ≠ 15#5 → r ≠ 16#5 → r ≠ 17#5 → fCpu.reg r = e.cpu.reg r) ∧
        (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) ∧
        evs.length = 7 * rem + 2 ∧
        evs.flatMap Event.accesses = loop1Accesses a.dst a.src k rem ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5)
  | 0, k, m_cur, s, hsum, hag, hbd, hpc, ha0, ha1, ha2, hload, hcop, hrest, hkeep => by
    obtain ⟨hfitD, _, _⟩ := hent
    have hk_eq : k = a.n := by omega
    obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_70 m_cur s e.base hag hbd hload himg hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i_beqz := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 88 := by
      rw [hs1_eq]; rw [cpuStep_beqz]; rw [ha2]; simp [hpc, BitVec.add_assoc]
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq, cpuStep_beqz]
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload hmem1
    have hreg1 : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_eq]; rw [cpuStep_beqz]; rfl
    have hra1 : (s1.reg 1#5).toNat % 2 = 0 := by
      rw [hreg1 1#5, hkeep 1#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      exact hadm.raEven
    obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_88 m1 s1 e.base hag1 hbd1 hload1 himg hpc1 hra1
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_jr := ⟨_, rfl⟩
    rw [← hs2_eq] at hag2
    have hpc2 : s2.pc = e.cpu.reg 1#5 := by
      rw [hs2_eq]; rw [cpuStep_jr]; rw [hreg1 1#5]
      exact hkeep 1#5 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hmem2 : s2.mem = s.mem := by rw [hs2_eq, cpuStep_jr]; exact hmem1
    have hreg2 : ∀ r, s2.reg r = s.reg r := fun r => by
      rw [hs2_eq]; rw [cpuStep_jr]; simpa [CPU.reg] using hreg1 r
    let evs : List Event :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i_beqz, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_jr, none⟩]
    have hwalk : SailWalk e.canRead m_cur s m2 s2 evs :=
      .step (by decide) hstep0 hs1_eq hag1
        (.last (by decide) hstep1 hs2_eq hag2)
    refine ⟨m2, s2, evs, hwalk, hpc2, fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
        rw [hreg2 r]; exact hkeep r h10 h11 h12 h13 h14 h15 h16 h17,
      fun j hj => by rw [hmem2]; exact hcop j (hk_eq ▸ hj),
      fun p hp => by
        rw [hmem2]; apply hrest p; intro j hj heq; apply hp; rw [heq]
        have hjlt : a.dst + j < 2 ^ 64 := by unfold Fits at hfitD; omega
        change a.dst ≤ (addr (a.dst + j)).toNat ∧ (addr (a.dst + j)).toNat < a.dst + a.n
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjlt]; omega,
      rfl, by simp [evs, dataAccessesAt, loop1Accesses],
      fun ev hev => by simp [evs] at hev; rcases hev with rfl | rfl <;> rfl,
      fun ev hev => by
        simp [evs] at hev; rcases hev with rfl | rfl
        · exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hreg1 2#5]; exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  | rem + 1, k, m_cur, s, hsum, hag, hbd, hpc, ha0, ha1, ha2, hload, hcop, hrest, hkeep => by
    have ⟨hfitD, hfitS, hord⟩ := hent
    have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList, Copy.argsList])
    have hk_lt : k < a.n := by omega
    have hrem_lt : rem + 1 < 2 ^ 64 := by omega
    obtain ⟨hwinS, hcrS⟩ := data_ramWindow_span hwinOf hadm.readPerm hfitS k 1 (by omega) (by omega)
    obtain ⟨hwinD, _⟩ := data_ramWindow_span hwinOf (fun p hp => (hadm.writePerm p hp).1) hfitD k 1 (by omega) (by omega)
    -- 1. i_beqz (not taken) -> 72
    obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_70 m_cur s e.base hag hbd hload himg hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i_beqz := ⟨_, rfl⟩
    rw [← hs1_eq] at hag1
    have hne0 : s.reg 12#5 ≠ 0#64 := by
      rw [ha2]; intro heq
      have ht := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt] at ht
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 72 := by
      rw [hs1_eq]; rw [cpuStep_beqz]; simp [hne0, hpc, BitVec.add_assoc]
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq, cpuStep_beqz]
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload hmem1
    have hreg1 : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_eq]; rw [cpuStep_beqz]; rfl
    -- 2. i_lbu -> 76
    obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_72 m1 s1 e.base hag1 hbd1 hload1 himg hpc1
      (by simpa [hreg1, ha1] using hwinS) (by simpa [hreg1, ha1] using hcrS)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_lbu := ⟨_, rfl⟩
    rw [← hs2_eq] at hag2
    have hbyte_src : s.mem (addr (a.src + k)) = m (addr (a.src + k)) :=
      hrest _ (fun j hj => addr_dst_ne_src_of_entry hfitD hfitS hord hj hk_lt)
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 76 := by
      rw [hs2_eq]; rw [cpuStep_lbu]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc1, BitVec.add_assoc]
    have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; rw [cpuStep_lbu]; rw [writeRegCpu_mem]; exact hmem1
    have hload2 : Loaded e.base s2 := loaded_of_mem_eq hload hmem2
    have ha0_2 : s2.reg 10#5 = addr (a.dst + k) := by
      rw [hs2_eq]; rw [cpuStep_lbu]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha0]
    have ha1_2 : s2.reg 11#5 = addr (a.src + k) := by
      rw [hs2_eq]; rw [cpuStep_lbu]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha1]
    have ha2_2 : s2.reg 12#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs2_eq]; rw [cpuStep_lbu]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha2]
    have ha4_2 : (s2.reg 14#5).setWidth 8 = m (addr (a.src + k)) := by
      rw [hs2_eq]; rw [cpuStep_lbu]
      have hwr : (writeRegCpu (cpuAdvance s1 4) 14#5 ((s1.mem (s1.reg 11#5)).zeroExtend 64)).reg 14#5 =
          (s1.mem (s1.reg 11#5)).zeroExtend 64 := by simp [writeRegCpu, CPU.reg]
      rw [hwr, hmem1, hreg1, ha1, hbyte_src]
      apply BitVec.eq_of_toNat_eq
      have hm := (m (addr (a.src + k))).isLt
      simp [BitVec.zeroExtend]
    have hkeep2 : regPreserved e.cpu s2 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs2_eq]; rw [cpuStep_lbu]; rw [reg_writeRegCpu_ne h14, cpuAdvance_reg, hreg1]
      exact hkeep r h10 h11 h12 h13 h14 h15 h16 h17
    -- 3. i_sb -> 80
    obtain ⟨m3, hstep2, hag3, hbd3⟩ := step_76 m2 s2 e.base hag2 hbd2 hload2 himg hpc2
      (by simpa [ha0_2] using hwinD)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_sb := ⟨_, rfl⟩
    rw [← hs3_eq] at hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 80 := by
      rw [hs3_eq]; rw [cpuStep_sb]; simp [cpuAdvance, hpc2, BitVec.add_assoc]
    have hmem3 : s3.mem = writeMem1 s.mem (addr (a.dst + k)) (m (addr (a.src + k))) := by
      rw [hs3_eq]; rw [cpuStep_sb]; rw [hmem2, ha0_2, ha4_2]
    have hload3 : Loaded e.base s3 := by
      refine ⟨hload0.1, hload0.2.1, fun i hi => ?_⟩
      rw [hmem3]
      have hne : e.base + BitVec.ofNat 64 i ≠ addr (a.dst + k) := by
        intro heq
        apply hadm.dataApart (addr (a.dst + k))
        · have hsum' : a.dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
          change a.dst ≤ (addr (a.dst + k)).toNat ∧ (addr (a.dst + k)).toNat < a.dst + a.n
          rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum']; omega
        · rw [← heq]
          change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
          have hwinP := hload0.1; unfold RAMWindow at hwinP
          have hlt : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
          have hsum2 : e.base.toNat + i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
          unfold Within
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum2, hText]
          omega
      rw [writeMem1_ne _ _ hne]; exact hload.2.2 i hi
    have hreg3 : ∀ r, s3.reg r = s2.reg r := fun _ => by rw [hs3_eq]; rw [cpuStep_sb]; simp [cpuAdvance, CPU.reg]
    -- 4. i_src1 -> 82
    obtain ⟨m4, hstep3, hag4, hbd4⟩ := step_rvc_c_addi m3 s3 e.base hag3 hbd3 hload3 himg 80 (by decide) (by decide)
      0x0585#16 linkedWord2_80 (by decide) 1#6 11#5 1#12 dec_src1
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc3
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_src1 := ⟨_, rfl⟩
    have h1_se : (1#12 : BitVec 12).signExtend 64 = 1#64 := rfl
    rw [h1_se] at hag4
    have hs4_def : s4 = writeRegCpu (cpuAdvance s3 2) 11#5 (s3.reg 11#5 + 1#64) := by rw [hs4_eq, cpuStep_src1]
    rw [← hs4_def] at hag4
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 82 := by
      rw [hs4_eq]; rw [cpuStep_src1]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc3, BitVec.add_assoc]
    have hmem4 : s4.mem = s3.mem := by rw [hs4_eq]; rw [cpuStep_src1]; rw [writeRegCpu_mem]; rfl
    have hload4 : Loaded e.base s4 := loaded_of_mem_eq hload3 hmem4
    have ha0_4 : s4.reg 10#5 = addr (a.dst + k) := by
      rw [hs4_eq]; rw [cpuStep_src1]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg3, ha0_2]
    have ha1_4 : s4.reg 11#5 = addr (a.src + (k + 1)) := by
      rw [hs4_eq]; rw [cpuStep_src1]
      have hwr : (writeRegCpu (cpuAdvance s3 2) 11#5 (s3.reg 11#5 + 1#64)).reg 11#5 = s3.reg 11#5 + 1#64 := by
        simp [writeRegCpu, CPU.reg]
      rw [hwr, hreg3, ha1_2, addr_add_nat_uncond _ 1, Nat.add_assoc]
    have ha2_4 : s4.reg 12#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs4_eq]; rw [cpuStep_src1]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg3, ha2_2]
    have hkeep4 : regPreserved e.cpu s4 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs4_eq]; rw [cpuStep_src1]; rw [reg_writeRegCpu_ne h11, cpuAdvance_reg, hreg3]
      exact hkeep2 r h10 h11 h12 h13 h14 h15 h16 h17
    -- 5. i_dst1 -> 84
    obtain ⟨m5, hstep4, hag5, hbd5⟩ := step_rvc_c_addi m4 s4 e.base hag4 hbd4 hload4 himg 82 (by decide) (by decide)
      0x0505#16 linkedWord2_82 (by decide) 1#6 10#5 1#12 dec_dst1
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc4
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_dst1 := ⟨_, rfl⟩
    rw [h1_se] at hag5
    have hs5_def : s5 = writeRegCpu (cpuAdvance s4 2) 10#5 (s4.reg 10#5 + 1#64) := by rw [hs5_eq, cpuStep_dst1]
    rw [← hs5_def] at hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 84 := by
      rw [hs5_eq]; rw [cpuStep_dst1]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc4, BitVec.add_assoc]
    have hmem5 : s5.mem = s3.mem := by rw [hs5_eq]; rw [cpuStep_dst1]; rw [writeRegCpu_mem]; exact hmem4
    have hload5 : Loaded e.base s5 := loaded_of_mem_eq hload3 hmem5
    have ha0_5 : s5.reg 10#5 = addr (a.dst + (k + 1)) := by
      rw [hs5_eq]; rw [cpuStep_dst1]
      have hwr : (writeRegCpu (cpuAdvance s4 2) 10#5 (s4.reg 10#5 + 1#64)).reg 10#5 = s4.reg 10#5 + 1#64 := by
        simp [writeRegCpu, CPU.reg]
      rw [hwr, ha0_4, addr_add_nat_uncond _ 1, Nat.add_assoc]
    have ha1_5 : s5.reg 11#5 = addr (a.src + (k + 1)) := by
      rw [hs5_eq]; rw [cpuStep_dst1]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_4]
    have ha2_5 : s5.reg 12#5 = BitVec.ofNat 64 (rem + 1) := by
      rw [hs5_eq]; rw [cpuStep_dst1]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_4]
    have hkeep5 : regPreserved e.cpu s5 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs5_eq]; rw [cpuStep_dst1]; rw [reg_writeRegCpu_ne h10, cpuAdvance_reg]
      exact hkeep4 r h10 h11 h12 h13 h14 h15 h16 h17
    -- 6. i_sub1 -> 86
    obtain ⟨m6, hstep5, hag6, hbd6⟩ := step_rvc_c_addi m5 s5 e.base hag5 hbd5 hload5 himg 84 (by decide) (by decide)
      0x167d#16 linkedWord2_84 (by decide) 0x3f#6 12#5 (-1#12) dec_sub1
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc5
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_sub1 := ⟨_, rfl⟩
    have hs6_def : s6 = writeRegCpu (cpuAdvance s5 2) 12#5 (s5.reg 12#5 + (-1#12 : BitVec 12).signExtend 64) := by rw [hs6_eq, cpuStep_sub1]
    rw [← hs6_def] at hag6
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 86 := by
      rw [hs6_eq]; rw [cpuStep_sub1]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc5, BitVec.add_assoc]
    have hmem6 : s6.mem = s3.mem := by rw [hs6_eq]; rw [cpuStep_sub1]; rw [writeRegCpu_mem]; exact hmem5
    have hload6 : Loaded e.base s6 := loaded_of_mem_eq hload3 hmem6
    have ha0_6 : s6.reg 10#5 = addr (a.dst + (k + 1)) := by
      rw [hs6_eq]; rw [cpuStep_sub1]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_5]
    have ha1_6 : s6.reg 11#5 = addr (a.src + (k + 1)) := by
      rw [hs6_eq]; rw [cpuStep_sub1]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_5]
    have ha2_6 : s6.reg 12#5 = BitVec.ofNat 64 rem := by
      rw [hs6_eq]; rw [cpuStep_sub1]
      have hwr : (writeRegCpu (cpuAdvance s5 2) 12#5 (s5.reg 12#5 + (-1#12 : BitVec 12).signExtend 64)).reg 12#5 =
          s5.reg 12#5 + (-1#12 : BitVec 12).signExtend 64 := by simp [writeRegCpu, CPU.reg]
      rw [hwr, ha2_5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show ((-1#12 : BitVec 12).signExtend 64).toNat = 2 ^ 64 - 1 from by decide,
        Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
      omega
    have hkeep6 : regPreserved e.cpu s6 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs6_eq]; rw [cpuStep_sub1]; rw [reg_writeRegCpu_ne h12, cpuAdvance_reg]
      exact hkeep5 r h10 h11 h12 h13 h14 h15 h16 h17
    -- 7. i_j1 -> 70
    obtain ⟨m7, hstep6, hag7, hbd7⟩ := step_rvc_c_j m6 s6 e.base hag6 hbd6 hload6 himg 86 (by decide) (by decide)
      0xbfc5#16 linkedWord2_86 (by decide) 0x7f8#11 (-16#21) (by decide) dec_j1
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend, zreg]; decide) hpc6
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_j1 := ⟨_, rfl⟩
    have hs7_def : s7 = { s6 with pc := s6.pc + (-16#21 : BitVec 21).signExtend 64 } := by rw [hs7_eq, cpuStep_j1]
    rw [← hs7_def] at hag7
    have hpc7 : s7.pc = e.base + BitVec.ofNat 64 70 := by
      rw [hs7_eq]; rw [cpuStep_j1]; rw [hpc6, BitVec.add_assoc]; congr 1
    have hmem7 : s7.mem = writeMem1 s.mem (addr (a.dst + k)) (m (addr (a.src + k))) := by
      rw [hs7_eq, cpuStep_j1]; exact hmem6.trans hmem3
    have hload7 : Loaded e.base s7 := loaded_of_mem_eq hload3 (by rw [hs7_eq, cpuStep_j1]; exact hmem6)
    have hreg7 : ∀ r, s7.reg r = s6.reg r := fun _ => by rw [hs7_eq, cpuStep_j1]; simp [CPU.reg]
    have hcop7 : ∀ j < k + 1, s7.mem (addr (a.dst + j)) = m (addr (a.src + j)) := fun j hj => by
      rw [hmem7]
      by_cases hjk : j = k
      · subst hjk; exact writeMem1_eq _ _ _
      · rw [writeMem1_ne _ _ (addr_dst_ne_self_of_lt hfitD (by omega) hk_lt).symm]
        exact hcop j (by omega)
    have hrest7 : ∀ p, (∀ j < k + 1, p ≠ addr (a.dst + j)) → s7.mem p = m p := fun p hp => by
      rw [hmem7, writeMem1_ne _ _ (hp k (by omega))]
      exact hrest p (fun j hj => hp j (by omega))
    have hkeep7 : regPreserved e.cpu s7 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hreg7]; exact hkeep6 r h10 h11 h12 h13 h14 h15 h16 h17
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop1 e m a hText himg hload0 hwinOf hadm hent rem (k + 1) m7 s7 (by omega)
        hag7 hbd7 hpc7 ((hreg7 _).trans ha0_6) ((hreg7 _).trans ha1_6) ((hreg7 _).trans ha2_6)
        hload7 hcop7 hrest7 hkeep7
    let evsHead : List Event :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i_beqz, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_lbu, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_sb, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_src1, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_dst1, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_sub1, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_j1, none⟩]
    have hwalk : SailWalk e.canRead m_cur s fSail fCpu (evsHead ++ evsTail) :=
      .step (by decide) hstep0 hs1_eq hag1
        (.step (by decide) hstep1 hs2_eq hag2
          (.step (by decide) hstep2 hs3_eq hag3
            (.step (by decide) hstep3 hs4_eq hag4
              (.step (by decide) hstep4 hs5_eq hag5
                (.step (by decide) hstep5 hs6_eq hag6
                  (.step (by decide) hstep6 hs7_eq hag7 hwalkTail))))))
    refine ⟨fSail, fCpu, evsHead ++ evsTail, hwalk, hf_pc, hf_keep, hf_cop, hf_rest,
      by simp [evsHead, htail_len]; omega,
      by simp [evsHead, dataAccessesAt, hreg1, ha1, ha0_2, htail_acc, loop1Accesses],
      fun ev hev => by
        simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h2
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact htail_tgt ev h2,
      fun ev hev => by
        simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h2
        · exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hreg1]; exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hreg3]; exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep4 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep6 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact htail_sp ev h2⟩

private theorem run_loop8 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = bytes0.size)
    (himg : ∀ p, Within e.base.toNat 92 p → e.canRead p 1 = true)
    (hload0 : Loaded e.base e.cpu)
    (hwinOf : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a) (hdst8 : a.dst % 8 = 0) (hsrc8 : a.src % 8 = 0) :
    ∀ q8 rem k m_cur s, k + 8 * q8 + rem = a.n → rem < 8 → k % 8 = 0 →
      StateAgrees e.canRead m_cur s → ScalarBoard m_cur →
      s.pc = e.base + BitVec.ofNat 64 54 →
      s.reg 10#5 = addr (a.dst + k) →
      s.reg 11#5 = addr (a.src + k) →
      s.reg 12#5 = BitVec.ofNat 64 (8 * q8 + rem) →
      s.reg 13#5 = 8#64 →
      Loaded e.base s →
      (∀ j < k, s.mem (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem p = m p) →
      regPreserved e.cpu s →
      ∃ fSail fCpu evs, SailWalk e.canRead m_cur s fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        regPreserved e.cpu fCpu ∧
        (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) ∧
        evs.length = 7 * q8 + 7 * rem + 3 ∧
        evs.flatMap Event.accesses = loop8Accesses a.dst a.src k q8 ++ loop1Accesses a.dst a.src (k + 8 * q8) rem ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5)
  | 0, rem, k, m_cur, s, hsum, hrem_lt, hk8, hag, hbd, hpc, ha0, ha1, ha2, ha3, hload, hcop, hrest, hkeep => by
    obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_base_bltu m_cur s e.base hag hbd hload himg 54 (by decide) (by decide)
      0x00d66863#32 linkedWord4_54 0x6863#16 linkedWord2_54 (by decide) 16#13 13#5 12#5 (by decide) dec_blt8 hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i_blt8 := ⟨_, rfl⟩
    rw [show (16#13 : BitVec 13).signExtend 64 = 16#64 from rfl] at hag1
    have hs1_def : s1 = { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 16#64 else s.pc + 4#64 } := by rw [hs1_eq, cpuStep_blt8]
    rw [← hs1_def] at hag1
    have hlt : (s.reg 12#5).toNat < (s.reg 13#5).toNat := by
      have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList, Copy.argsList])
      rw [ha2, ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * 0 + rem < 2 ^ 64),
        show (8#64 : Addr).toNat = 8 from rfl]
      omega
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 70 := by
      rw [hs1_eq]; rw [cpuStep_blt8]; simp [hlt, hpc, BitVec.add_assoc]
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq, cpuStep_blt8]
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload hmem1
    have hreg1 : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_eq]; rw [cpuStep_blt8]; rfl
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop1 e m a hText himg hload0 hwinOf hadm hent rem k m1 s1 (by omega)
        hag1 hbd1 hpc1 ((hreg1 _).trans ha0) ((hreg1 _).trans ha1) (by simpa using (hreg1 _).trans ha2)
        hload1 (by simpa [hmem1] using hcop) (by simpa [hmem1] using hrest)
        (fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
          rw [hreg1]; exact hkeep r h10 h11 h12 h13 h14 h15 h16 h17)
    let ev : Event := ⟨s.pc, s.reg 2#5, dataAccessesAt s i_blt8, none⟩
    refine ⟨fSail, fCpu, ev :: evsTail, .step (by decide) hstep0 hs1_eq hag1 hwalkTail,
      hf_pc, hf_keep, hf_cop, hf_rest, by simp [htail_len],
      by simp [ev, dataAccessesAt, htail_acc, loop8Accesses],
      fun ev' hev => by
        simp only [List.mem_cons] at hev
        rcases hev with rfl | h2
        · rfl
        · exact htail_tgt ev' h2,
      fun ev' hev => by
        simp only [List.mem_cons] at hev
        rcases hev with rfl | h2
        · exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact htail_sp ev' h2⟩
  | q8 + 1, rem, k, m_cur, s, hsum, hrem_lt, hk8, hag, hbd, hpc, ha0, ha1, ha2, ha3, hload, hcop, hrest, hkeep => by
    have ⟨hfitD, hfitS, hord⟩ := hent
    have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList, Copy.argsList])
    have hk_lt : k + 8 ≤ a.n := by omega
    have hq8_lt : 8 * (q8 + 1) + rem < 2 ^ 64 := by omega
    obtain ⟨hwinS, hcrS⟩ := data_ramWindow_span hwinOf hadm.readPerm hfitS k 8 (by omega) hk_lt
    obtain ⟨hwinD, _⟩ := data_ramWindow_span hwinOf (fun p hp => (hadm.writePerm p hp).1) hfitD k 8 (by omega) hk_lt
    have halS : (addr (a.src + k)).toNat % 8 = 0 := by
      have hlt : a.src + k < 2 ^ 64 := by unfold Fits at hfitS; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    have halD : (addr (a.dst + k)).toNat % 8 = 0 := by
      have hlt : a.dst + k < 2 ^ 64 := by unfold Fits at hfitD; omega
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega
    -- 1. bltu not taken -> 58
    obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_base_bltu m_cur s e.base hag hbd hload himg 54 (by decide) (by decide)
      0x00d66863#32 linkedWord4_54 0x6863#16 linkedWord2_54 (by decide) 16#13 13#5 12#5 (by decide) dec_blt8 hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i_blt8 := ⟨_, rfl⟩
    rw [show (16#13 : BitVec 13).signExtend 64 = 16#64 from rfl] at hag1
    have hs1_def : s1 = { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 16#64 else s.pc + 4#64 } := by rw [hs1_eq, cpuStep_blt8]
    rw [← hs1_def] at hag1
    have hnlt : ¬((s.reg 12#5).toNat < (s.reg 13#5).toNat) := by
      rw [ha2, ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq8_lt, show (8#64 : Addr).toNat = 8 from rfl]
      omega
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 58 := by
      rw [hs1_eq]; rw [cpuStep_blt8]; simp [hnlt, hpc, BitVec.add_assoc]
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq, cpuStep_blt8]
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload hmem1
    have hreg1 : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_eq]; rw [cpuStep_blt8]; rfl
    -- 2. c.ld a4, 0(a1) -> 60
    obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_rvc_c_ld m1 s1 e.base hag1 hbd1 hload1 himg 58 (by decide) (by decide)
      0x6198#16 linkedWord2_58 (by decide) 0#5 3#3 6#3 11#5 14#5 0#12 dec_cld0
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [creg2reg_idx, zero_extend]; decide)
      hpc1 (by simpa [hreg1, ha1] using hwinS) (by simpa [hreg1, ha1] using halS) (by simpa [hreg1, ha1] using hcrS)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_cld0 := ⟨_, rfl⟩
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hag2
    have hs2_def : s2 = writeRegCpu (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5)) := by rw [hs2_eq, cpuStep_cld0]
    rw [← hs2_def] at hag2
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 60 := by
      rw [hs2_eq]; rw [cpuStep_cld0]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc1, BitVec.add_assoc]
    have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; rw [cpuStep_cld0]; rw [writeRegCpu_mem]; exact hmem1
    have hload2 : Loaded e.base s2 := loaded_of_mem_eq hload hmem2
    have ha0_2 : s2.reg 10#5 = addr (a.dst + k) := by
      rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha0]
    have ha1_2 : s2.reg 11#5 = addr (a.src + k) := by
      rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha1]
    have ha2_2 : s2.reg 12#5 = BitVec.ofNat 64 (8 * (q8 + 1) + rem) := by
      rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha2]
    have ha3_2 : s2.reg 13#5 = 8#64 := by
      rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha3]
    have ha4_2 : s2.reg 14#5 = read64Mem m (addr (a.src + k)) := by
      rw [hs2_eq]; rw [cpuStep_cld0]
      have hwr : (writeRegCpu (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5))).reg 14#5 = read64Mem s1.mem (s1.reg 11#5) := by
        simp [writeRegCpu, CPU.reg]
      rw [hwr, hmem1, hreg1, ha1]
      apply read64Mem_eq_of_eq s.mem m (a.src + k) (by unfold Fits at hfitS ⊢; omega)
      intro j hj
      rw [show a.src + k + j = a.src + (k + j) by omega]
      exact hrest _ (fun i hi => addr_dst_ne_src_of_entry hfitD hfitS hord (by omega) (by omega))
    have hkeep2 : regPreserved e.cpu s2 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne h14, cpuAdvance_reg]
      rw [hreg1]; exact hkeep r h10 h11 h12 h13 h14 h15 h16 h17
    -- 3. c.sd a4, 0(a0) -> 62
    obtain ⟨m3, hstep2, hag3, hbd3⟩ := step_rvc_c_sd m2 s2 e.base hag2 hbd2 hload2 himg 60 (by decide) (by decide)
      0xe118#16 linkedWord2_60 (by decide) 0#5 2#3 6#3 10#5 14#5 0#12 dec_csd0
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [creg2reg_idx, zero_extend]; decide)
      hpc2 (by simpa [ha0_2] using hwinD) (by simpa [ha0_2] using halD)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_csd0 := ⟨_, rfl⟩
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hag3
    have hs3_def : s3 = { cpuAdvance s2 2 with mem := store64Mem s2.mem (s2.reg 10#5) (s2.reg 14#5) } := by rw [hs3_eq, cpuStep_csd0]
    rw [← hs3_def] at hag3
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 62 := by
      rw [hs3_eq]; rw [cpuStep_csd0]; simp [cpuAdvance, hpc2, BitVec.add_assoc]
    have hmem3 : s3.mem = store64Mem s.mem (addr (a.dst + k)) (read64Mem m (addr (a.src + k))) := by
      rw [hs3_eq]; rw [cpuStep_csd0]; simp [hmem2, ha0_2, ha4_2]
    have hload3 : Loaded e.base s3 := by
      refine ⟨hload.1, hload.2.1, fun i hi => ?_⟩
      rw [hmem3, store64Mem_outside _ (a.dst + k) _ (by unfold Fits at hfitD ⊢; omega)]
      · exact hload.2.2 i hi
      · intro hw; apply hadm.dataApart (e.base + BitVec.ofNat 64 i) (show spec.writable m a _ from by dsimp only [spec, Copy.spec, writable, Within] at hw ⊢; omega)
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        rw [bytes0_size] at hi
        have hfitP : RAMWindow e.base 92 := by simpa [bytes0_size] using hload.1
        have hlt : i < 2 ^ 64 := by omega
        have hsum : e.base.toNat + i < 2 ^ 64 := by unfold RAMWindow at hfitP; omega
        rw [hText, bytes0_size]
        change e.base.toNat ≤ (e.base + BitVec.ofNat 64 i).toNat ∧ (e.base + BitVec.ofNat 64 i).toNat < e.base.toNat + 90
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]; omega
    have hreg3 : ∀ r, s3.reg r = s2.reg r := fun _ => by rw [hs3_eq]; rw [cpuStep_csd0]; simp [cpuAdvance, CPU.reg]
    -- 4. c.addi a1, 8 -> 64
    obtain ⟨m4, hstep3, hag4, hbd4⟩ := step_rvc_c_addi m3 s3 e.base hag3 hbd3 hload3 himg 62 (by decide) (by decide)
      0x05a1#16 linkedWord2_62 (by decide) 8#6 11#5 8#12 dec_src8
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc3
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_src8 := ⟨_, rfl⟩
    have h8_se : (8#12 : BitVec 12).signExtend 64 = 8#64 := rfl
    rw [h8_se] at hag4
    have hs4_def : s4 = writeRegCpu (cpuAdvance s3 2) 11#5 (s3.reg 11#5 + 8#64) := by rw [hs4_eq, cpuStep_src8]
    rw [← hs4_def] at hag4
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 64 := by
      rw [hs4_eq]; rw [cpuStep_src8]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc3, BitVec.add_assoc]
    have hmem4 : s4.mem = s3.mem := by rw [hs4_eq]; rw [cpuStep_src8]; rw [writeRegCpu_mem]; rfl
    have hload4 : Loaded e.base s4 := loaded_of_mem_eq hload3 hmem4
    have ha0_4 : s4.reg 10#5 = addr (a.dst + k) := by
      rw [hs4_eq]; rw [cpuStep_src8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg3, ha0_2]
    have ha1_4 : s4.reg 11#5 = addr (a.src + (k + 8)) := by
      rw [hs4_eq]; rw [cpuStep_src8]
      have hwr : (writeRegCpu (cpuAdvance s3 2) 11#5 (s3.reg 11#5 + 8#64)).reg 11#5 = s3.reg 11#5 + 8#64 := by
        simp [writeRegCpu, CPU.reg]
      rw [hwr, hreg3, ha1_2, addr_add_nat_uncond _ 8, Nat.add_assoc]
    have ha2_4 : s4.reg 12#5 = BitVec.ofNat 64 (8 * (q8 + 1) + rem) := by
      rw [hs4_eq]; rw [cpuStep_src8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg3, ha2_2]
    have ha3_4 : s4.reg 13#5 = 8#64 := by
      rw [hs4_eq]; rw [cpuStep_src8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg3, ha3_2]
    have hkeep4 : regPreserved e.cpu s4 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs4_eq]; rw [cpuStep_src8]; rw [reg_writeRegCpu_ne h11, cpuAdvance_reg, hreg3]
      exact hkeep2 r h10 h11 h12 h13 h14 h15 h16 h17
    -- 5. c.addi a0, 8 -> 66
    obtain ⟨m5, hstep4, hag5, hbd5⟩ := step_rvc_c_addi m4 s4 e.base hag4 hbd4 hload4 himg 64 (by decide) (by decide)
      0x0521#16 linkedWord2_64 (by decide) 8#6 10#5 8#12 dec_dst8
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc4
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_dst8 := ⟨_, rfl⟩
    rw [h8_se] at hag5
    have hs5_def : s5 = writeRegCpu (cpuAdvance s4 2) 10#5 (s4.reg 10#5 + 8#64) := by rw [hs5_eq, cpuStep_dst8]
    rw [← hs5_def] at hag5
    have hpc5 : s5.pc = e.base + BitVec.ofNat 64 66 := by
      rw [hs5_eq]; rw [cpuStep_dst8]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc4, BitVec.add_assoc]
    have hmem5 : s5.mem = s3.mem := by rw [hs5_eq]; rw [cpuStep_dst8]; rw [writeRegCpu_mem]; exact hmem4
    have hload5 : Loaded e.base s5 := loaded_of_mem_eq hload3 (by rw [hs5_eq]; rw [cpuStep_dst8]; rw [writeRegCpu_mem]; exact hmem4)
    have ha0_5 : s5.reg 10#5 = addr (a.dst + (k + 8)) := by
      rw [hs5_eq]; rw [cpuStep_dst8]
      have hwr : (writeRegCpu (cpuAdvance s4 2) 10#5 (s4.reg 10#5 + 8#64)).reg 10#5 = s4.reg 10#5 + 8#64 := by
        simp [writeRegCpu, CPU.reg]
      rw [hwr, ha0_4, addr_add_nat_uncond _ 8, Nat.add_assoc]
    have ha1_5 : s5.reg 11#5 = addr (a.src + (k + 8)) := by
      rw [hs5_eq]; rw [cpuStep_dst8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_4]
    have ha2_5 : s5.reg 12#5 = BitVec.ofNat 64 (8 * (q8 + 1) + rem) := by
      rw [hs5_eq]; rw [cpuStep_dst8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_4]
    have ha3_5 : s5.reg 13#5 = 8#64 := by
      rw [hs5_eq]; rw [cpuStep_dst8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_4]
    have hkeep5 : regPreserved e.cpu s5 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs5_eq]; rw [cpuStep_dst8]; rw [reg_writeRegCpu_ne h10, cpuAdvance_reg]
      exact hkeep4 r h10 h11 h12 h13 h14 h15 h16 h17
    -- 6. c.addi a2, -8 -> 68
    obtain ⟨m6, hstep5, hag6, hbd6⟩ := step_rvc_c_addi m5 s5 e.base hag5 hbd5 hload5 himg 66 (by decide) (by decide)
      0x1661#16 linkedWord2_66 (by decide) 0x38#6 12#5 (-8#12) dec_sub8
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc5
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_sub8 := ⟨_, rfl⟩
    have hs6_def : s6 = writeRegCpu (cpuAdvance s5 2) 12#5 (s5.reg 12#5 + (-8#12 : BitVec 12).signExtend 64) := by rw [hs6_eq, cpuStep_sub8]
    rw [← hs6_def] at hag6
    have hpc6 : s6.pc = e.base + BitVec.ofNat 64 68 := by
      rw [hs6_eq]; rw [cpuStep_sub8]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc5, BitVec.add_assoc]
    have hmem6 : s6.mem = s3.mem := by rw [hs6_eq]; rw [cpuStep_sub8]; rw [writeRegCpu_mem]; exact hmem5
    have hload6 : Loaded e.base s6 := loaded_of_mem_eq hload3 (by rw [hs6_eq]; rw [cpuStep_sub8]; rw [writeRegCpu_mem]; exact hmem5)
    have ha0_6 : s6.reg 10#5 = addr (a.dst + (k + 8)) := by
      rw [hs6_eq]; rw [cpuStep_sub8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_5]
    have ha1_6 : s6.reg 11#5 = addr (a.src + (k + 8)) := by
      rw [hs6_eq]; rw [cpuStep_sub8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_5]
    have ha2_6 : s6.reg 12#5 = BitVec.ofNat 64 (8 * q8 + rem) := by
      rw [hs6_eq]; rw [cpuStep_sub8]
      have hwr : (writeRegCpu (cpuAdvance s5 2) 12#5 (s5.reg 12#5 + (-8#12 : BitVec 12).signExtend 64)).reg 12#5 =
          s5.reg 12#5 + (-8#12 : BitVec 12).signExtend 64 := by simp [writeRegCpu, CPU.reg]
      rw [hwr, ha2_5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show ((-8#12 : BitVec 12).signExtend 64).toNat = 2 ^ 64 - 8 from by decide,
        Nat.mod_eq_of_lt hq8_lt, Nat.mod_eq_of_lt (by omega : 8 * q8 + rem < 2 ^ 64)]
      omega
    have ha3_6 : s6.reg 13#5 = 8#64 := by
      rw [hs6_eq]; rw [cpuStep_sub8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_5]
    have hkeep6 : regPreserved e.cpu s6 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs6_eq]; rw [cpuStep_sub8]; rw [reg_writeRegCpu_ne h12, cpuAdvance_reg]
      exact hkeep5 r h10 h11 h12 h13 h14 h15 h16 h17
    -- 7. c.j -14 -> 54
    obtain ⟨m7, hstep6, hag7, hbd7⟩ := step_rvc_c_j m6 s6 e.base hag6 hbd6 hload6 himg 68 (by decide) (by decide)
      0xbfcd#16 linkedWord2_68 (by decide) 0x7f9#11 (-14#21) (by decide) dec_j8
      (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend, zreg]; decide) hpc6
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_j8 := ⟨_, rfl⟩
    have hs7_def : s7 = { s6 with pc := s6.pc + (-14#21 : BitVec 21).signExtend 64 } := by rw [hs7_eq, cpuStep_j8]
    rw [← hs7_def] at hag7
    have hpc7 : s7.pc = e.base + BitVec.ofNat 64 54 := by
      rw [hs7_eq]; rw [cpuStep_j8]; rw [hpc6, BitVec.add_assoc]; congr 1
    have hmem7 : s7.mem = store64Mem s.mem (addr (a.dst + k)) (read64Mem m (addr (a.src + k))) := by
      rw [hs7_eq, cpuStep_j8]; exact hmem6.trans hmem3
    have hload7 : Loaded e.base s7 := loaded_of_mem_eq hload3 (by rw [hs7_eq, cpuStep_j8]; exact hmem6)
    have hreg7 : ∀ r, s7.reg r = s6.reg r := fun _ => by rw [hs7_eq, cpuStep_j8]; simp [CPU.reg]
    have hcop7 : ∀ j < k + 8, s7.mem (addr (a.dst + j)) = m (addr (a.src + j)) := fun j hj => by
      rw [hmem7]
      by_cases hjk : j < k
      · have hout : ¬Within (a.dst + k) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [store64Mem_outside _ (a.dst + k) _ (by unfold Fits at hfitD ⊢; omega) _ hout]
        exact hcop j hjk
      · have hidxD : a.dst + j = (a.dst + k) + (j - k) := by omega
        have hidxS : a.src + j = (a.src + k) + (j - k) := by omega
        rw [hidxD, store64Mem_read64Mem_byte s.mem m (a.dst + k) (a.src + k)
          (by unfold Fits at hfitD ⊢; omega) (by unfold Fits at hfitS ⊢; omega) (j - k) (by omega), ← hidxS]
    have hrest7 : ∀ p, (∀ j < k + 8, p ≠ addr (a.dst + j)) → s7.mem p = m p := fun p hp => by
      rw [hmem7]
      have hout : ¬Within (a.dst + k) 8 p := by
        intro hw; unfold Within at hw
        have hp_lt : p.toNat < 2 ^ 64 := p.isLt
        apply hp (p.toNat - a.dst) (by omega)
        apply BitVec.eq_of_toNat_eq
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]
        omega
      rw [store64Mem_outside _ (a.dst + k) _ (by unfold Fits at hfitD ⊢; omega) _ hout]
      exact hrest p (fun j hj => hp j (by omega))
    have hkeep7 : regPreserved e.cpu s7 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hreg7]; exact hkeep6 r h10 h11 h12 h13 h14 h15 h16 h17
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop8 e m a hText himg hload0 hwinOf hadm hent hdst8 hsrc8 q8 rem (k + 8) m7 s7
        (by omega) hrem_lt (by omega) hag7 hbd7 hpc7
        ((hreg7 _).trans ha0_6) ((hreg7 _).trans ha1_6) ((hreg7 _).trans ha2_6) ((hreg7 _).trans ha3_6)
        hload7 hcop7 hrest7 hkeep7
    let evsHead : List Event :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i_blt8, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld0, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_csd0, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_src8, none⟩,
       ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_dst8, none⟩,
       ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_sub8, none⟩,
       ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_j8, none⟩]
    have hwalk : SailWalk e.canRead m_cur s fSail fCpu (evsHead ++ evsTail) :=
      .step (by decide) hstep0 hs1_eq hag1
        (.step (by decide) hstep1 hs2_eq hag2
          (.step (by decide) hstep2 hs3_eq hag3
            (.step (by decide) hstep3 hs4_eq hag4
              (.step (by decide) hstep4 hs5_eq hag5
                (.step (by decide) hstep5 hs6_eq hag6
                  (.step (by decide) hstep6 hs7_eq hag7 hwalkTail))))))
    refine ⟨fSail, fCpu, evsHead ++ evsTail, hwalk, hf_pc, hf_keep, hf_cop, hf_rest,
      by simp [evsHead, htail_len]; omega,
      by simp [evsHead, dataAccessesAt, hreg1, ha1, ha0_2, htail_acc, loop8Accesses,
        show k + 8 + 8 * q8 = k + 8 * (q8 + 1) by omega],
      fun ev hev => by
        simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h2
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact htail_tgt ev h2,
      fun ev hev => by
        simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | h2
        · exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hreg1]; exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hreg3]; exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep4 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact hkeep6 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact htail_sp ev h2⟩

private theorem step_loop32_loads (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (himg : ∀ p, Within e.base.toNat 92 p → e.canRead p 1 = true)
    (hwinOf : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a) (_hdst8 : a.dst % 8 = 0) (hsrc8 : a.src % 8 = 0)
    (k nrem : Nat) (hk32 : k + 32 ≤ a.n) (hnrem : 32 ≤ nrem) (hnrem_lt : nrem < 2 ^ 64) (hk8 : k % 8 = 0)
    (m_cur : SailMachine) (s : CPU)
    (hag : StateAgrees e.canRead m_cur s) (hbd : ScalarBoard m_cur)
    (hpc : s.pc = e.base + BitVec.ofNat 64 12)
    (ha0 : s.reg 10#5 = addr (a.dst + k))
    (ha1 : s.reg 11#5 = addr (a.src + k))
    (ha2 : s.reg 12#5 = BitVec.ofNat 64 nrem)
    (ha3 : s.reg 13#5 = 32#64)
    (hload : Loaded e.base s)
    (hrest : ∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem p = m p)
    (hkeep : regPreserved e.cpu s) :
    ∃ m5 s5 evsL,
      (∀ fSail fCpu evsTail, SailWalk e.canRead m5 s5 fSail fCpu evsTail →
        SailWalk e.canRead m_cur s fSail fCpu (evsL ++ evsTail)) ∧
      StateAgrees e.canRead m5 s5 ∧ ScalarBoard m5 ∧
      s5.pc = e.base + BitVec.ofNat 64 28 ∧
      s5.mem = s.mem ∧
      s5.reg 10#5 = addr (a.dst + k) ∧
      s5.reg 11#5 = addr (a.src + k) ∧
      s5.reg 12#5 = BitVec.ofNat 64 nrem ∧
      s5.reg 13#5 = 32#64 ∧
      s5.reg 14#5 = read64Mem m (addr (a.src + k)) ∧
      s5.reg 15#5 = read64Mem m (addr (a.src + k + 8)) ∧
      s5.reg 16#5 = read64Mem m (addr (a.src + k + 16)) ∧
      s5.reg 17#5 = read64Mem m (addr (a.src + k + 24)) ∧
      Loaded e.base s5 ∧
      regPreserved e.cpu s5 ∧
      evsL.length = 5 ∧
      evsL.flatMap Event.accesses =
        [ ⟨false, addr (a.src + k), 8⟩, ⟨false, addr (a.src + k + 8), 8⟩,
          ⟨false, addr (a.src + k + 16), 8⟩, ⟨false, addr (a.src + k + 24), 8⟩ ] ∧
      (∀ ev ∈ evsL, ev.target = none) ∧
      (∀ ev ∈ evsL, ev.sp = e.cpu.reg 2#5) := by
  have ⟨hfitD, hfitS, hord⟩ := hent
  have hS0 : RAMWindow (addr (a.src + k)) 8 ∧ canReadSpan e.canRead (addr (a.src + k)) 8 = true :=
    data_ramWindow_span hwinOf hadm.readPerm hfitS k 8 (by omega) (by omega)
  have hS8 : RAMWindow (addr (a.src + k + 8)) 8 ∧ canReadSpan e.canRead (addr (a.src + k + 8)) 8 = true := by
    rw [show a.src + k + 8 = a.src + (k + 8) by omega]
    exact data_ramWindow_span hwinOf hadm.readPerm hfitS (k + 8) 8 (by omega) (by omega)
  have hS16 : RAMWindow (addr (a.src + k + 16)) 8 ∧ canReadSpan e.canRead (addr (a.src + k + 16)) 8 = true := by
    rw [show a.src + k + 16 = a.src + (k + 16) by omega]
    exact data_ramWindow_span hwinOf hadm.readPerm hfitS (k + 16) 8 (by omega) (by omega)
  have hS24 : RAMWindow (addr (a.src + k + 24)) 8 ∧ canReadSpan e.canRead (addr (a.src + k + 24)) 8 = true := by
    rw [show a.src + k + 24 = a.src + (k + 24) by omega]
    exact data_ramWindow_span hwinOf hadm.readPerm hfitS (k + 24) 8 (by omega) (by omega)
  have hs8 : addr (a.src + k) + 8#64 = addr (a.src + k + 8) := addr_add_nat _ 8 (by unfold Fits at hfitS; omega)
  have hs16 : addr (a.src + k) + 16#64 = addr (a.src + k + 16) := addr_add_nat _ 16 (by unfold Fits at hfitS; omega)
  have hs24 : addr (a.src + k) + 24#64 = addr (a.src + k + 24) := addr_add_nat _ 24 (by unfold Fits at hfitS; omega)
  have hltS32 : a.src + k + 32 ≤ 2 ^ 64 := by unfold Fits at hfitS; omega
  have halS0 : (addr (a.src + k)).toNat % 8 = 0 := by
    have h : (addr (a.src + k)).toNat = a.src + k := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have halS8 : (addr (a.src + k + 8)).toNat % 8 = 0 := by
    have h : (addr (a.src + k + 8)).toNat = a.src + k + 8 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have halS16 : (addr (a.src + k + 16)).toNat % 8 = 0 := by
    have h : (addr (a.src + k + 16)).toNat = a.src + k + 16 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have halS24 : (addr (a.src + k + 24)).toNat % 8 = 0 := by
    have h : (addr (a.src + k + 24)).toNat = a.src + k + 24 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have hsrc_eq : ∀ off, off + 8 ≤ 32 → read64Mem s.mem (addr (a.src + k + off)) = read64Mem m (addr (a.src + k + off)) := by
    intro off hoff
    apply read64Mem_eq_of_eq s.mem m (a.src + k + off) (by unfold Fits at hfitS ⊢; omega)
    intro j hj
    rw [show a.src + k + off + j = a.src + (k + off + j) by omega]
    exact hrest _ (fun i hi => addr_dst_ne_src_of_entry hfitD hfitS hord (by omega) (by omega))
  -- 1. bltu a2, a3, +40 (not taken -> 16)
  obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_base_bltu m_cur s e.base hag hbd hload himg 12 (by decide) (by decide)
    0x02d66463#32 linkedWord4_12 0x6463#16 linkedWord2_12 (by decide) 40#13 13#5 12#5 (by decide) dec_blt32 hpc
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i_blt32 := ⟨_, rfl⟩
  rw [show (40#13 : BitVec 13).signExtend 64 = 40#64 from rfl] at hag1
  have hs1_def : s1 = { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 40#64 else s.pc + 4#64 } := by rw [hs1_eq, cpuStep_blt32]
  rw [← hs1_def] at hag1
  have hnlt : ¬((s.reg 12#5).toNat < (s.reg 13#5).toNat) := by
    rw [ha2, ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnrem_lt, show (32#64 : Addr).toNat = 32 from rfl]; omega
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 16 := by
    rw [hs1_eq]; rw [cpuStep_blt32]; simp [hnlt, hpc, BitVec.add_assoc]
  have hmem1 : s1.mem = s.mem := by rw [hs1_eq, cpuStep_blt32]
  have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload hmem1
  have hreg1 : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_eq]; rw [cpuStep_blt32]; rfl
  -- 2. c.ld a4, 0(a1) -> 18
  obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_rvc_c_ld m1 s1 e.base hag1 hbd1 hload1 himg 16 (by decide) (by decide)
    0x6198#16 linkedWord2_16 (by decide) 0#5 3#3 6#3 11#5 14#5 0#12 dec_cld0
    (fun ms => by dsimp only [executeSupported, executeScalar]; simp [creg2reg_idx, zero_extend]; decide)
    hpc1 (by simpa [hreg1, ha1] using hS0.1) (by simpa [hreg1, ha1] using halS0) (by simpa [hreg1, ha1] using hS0.2)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_cld0 := ⟨_, rfl⟩
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hag2
  have hs2_def : s2 = writeRegCpu (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5)) := by rw [hs2_eq, cpuStep_cld0]
  rw [← hs2_def] at hag2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 18 := by
    rw [hs2_eq]; rw [cpuStep_cld0]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc1, BitVec.add_assoc]
  have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; rw [cpuStep_cld0]; rw [writeRegCpu_mem]; exact hmem1
  have hload2 : Loaded e.base s2 := loaded_of_mem_eq hload hmem2
  have ha0_2 : s2.reg 10#5 = addr (a.dst + k) := by rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha0]
  have ha1_2 : s2.reg 11#5 = addr (a.src + k) := by rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha1]
  have ha2_2 : s2.reg 12#5 = BitVec.ofNat 64 nrem := by rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha2]
  have ha3_2 : s2.reg 13#5 = 32#64 := by rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha3]
  have ha4_2 : s2.reg 14#5 = read64Mem m (addr (a.src + k)) := by
    rw [hs2_eq]; rw [cpuStep_cld0]
    have hwr : (writeRegCpu (cpuAdvance s1 2) 14#5 (read64Mem s1.mem (s1.reg 11#5))).reg 14#5 = read64Mem s1.mem (s1.reg 11#5) := by simp [writeRegCpu, CPU.reg]
    rw [hwr, hmem1, hreg1, ha1]; simpa using hsrc_eq 0 (by omega)
  have hkeep2 : regPreserved e.cpu s2 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs2_eq]; rw [cpuStep_cld0]; rw [reg_writeRegCpu_ne h14, cpuAdvance_reg, hreg1]; exact hkeep r h10 h11 h12 h13 h14 h15 h16 h17
  -- 3. c.ld a5, 8(a1) -> 20
  obtain ⟨m3, hstep2, hag3, hbd3⟩ := step_rvc_c_ld m2 s2 e.base hag2 hbd2 hload2 himg 18 (by decide) (by decide)
    0x659c#16 linkedWord2_18 (by decide) 1#5 3#3 7#3 11#5 15#5 8#12 dec_cld8
    (fun ms => by dsimp only [executeSupported, executeScalar]; simp [creg2reg_idx, zero_extend]; decide)
    hpc2 (by simpa [ha1_2, hs8] using hS8.1) (by simpa [ha1_2, hs8] using halS8) (by simpa [ha1_2, hs8] using hS8.2)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_cld8 := ⟨_, rfl⟩
  rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl] at hag3
  have hs3_def : s3 = writeRegCpu (cpuAdvance s2 2) 15#5 (read64Mem s2.mem (s2.reg 11#5 + 8#64)) := by rw [hs3_eq, cpuStep_cld8]
  rw [← hs3_def] at hag3
  have hpc3 : s3.pc = e.base + BitVec.ofNat 64 20 := by
    rw [hs3_eq]; rw [cpuStep_cld8]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc2, BitVec.add_assoc]
  have hmem3 : s3.mem = s.mem := by rw [hs3_eq]; rw [cpuStep_cld8]; rw [writeRegCpu_mem]; exact hmem2
  have hload3 : Loaded e.base s3 := loaded_of_mem_eq hload hmem3
  have ha0_3 : s3.reg 10#5 = addr (a.dst + k) := by rw [hs3_eq]; rw [cpuStep_cld8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_2]
  have ha1_3 : s3.reg 11#5 = addr (a.src + k) := by rw [hs3_eq]; rw [cpuStep_cld8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_2]
  have ha2_3 : s3.reg 12#5 = BitVec.ofNat 64 nrem := by rw [hs3_eq]; rw [cpuStep_cld8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_2]
  have ha3_3 : s3.reg 13#5 = 32#64 := by rw [hs3_eq]; rw [cpuStep_cld8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_2]
  have ha4_3 : s3.reg 14#5 = read64Mem m (addr (a.src + k)) := by rw [hs3_eq]; rw [cpuStep_cld8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha4_2]
  have ha5_3 : s3.reg 15#5 = read64Mem m (addr (a.src + k + 8)) := by
    rw [hs3_eq]; rw [cpuStep_cld8]
    have hwr : (writeRegCpu (cpuAdvance s2 2) 15#5 (read64Mem s2.mem (s2.reg 11#5 + 8#64))).reg 15#5 = read64Mem s2.mem (s2.reg 11#5 + 8#64) := by
      simp [writeRegCpu, CPU.reg]
    rw [hwr, hmem2, ha1_2, hs8]; exact hsrc_eq 8 (by omega)
  have hkeep3 : regPreserved e.cpu s3 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs3_eq]; rw [cpuStep_cld8]; rw [reg_writeRegCpu_ne h15, cpuAdvance_reg]; exact hkeep2 r h10 h11 h12 h13 h14 h15 h16 h17
  -- 4. ld a6, 16(a1) -> 24
  obtain ⟨m4, hstep3, hag4, hbd4⟩ := step_base_ld m3 s3 e.base hag3 hbd3 hload3 himg 20 (by decide) (by decide)
    0x0105b803#32 linkedWord4_20 0xb803#16 linkedWord2_20 (by decide) 16#12 11#5 16#5 dec_ld16
    hpc3 (by simpa [ha1_3, hs16] using hS16.1) (by simpa [ha1_3, hs16] using halS16) (by simpa [ha1_3, hs16] using hS16.2)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_ld16 := ⟨_, rfl⟩
  rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl] at hag4
  have hs4_def : s4 = writeRegCpu (cpuAdvance s3 4) 16#5 (read64Mem s3.mem (s3.reg 11#5 + 16#64)) := by rw [hs4_eq, cpuStep_ld16]
  rw [← hs4_def] at hag4
  have hpc4 : s4.pc = e.base + BitVec.ofNat 64 24 := by
    rw [hs4_eq]; rw [cpuStep_ld16]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc3, BitVec.add_assoc]
  have hmem4 : s4.mem = s.mem := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [writeRegCpu_mem]; exact hmem3
  have hload4 : Loaded e.base s4 := loaded_of_mem_eq hload hmem4
  have ha0_4 : s4.reg 10#5 = addr (a.dst + k) := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_3]
  have ha1_4 : s4.reg 11#5 = addr (a.src + k) := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_3]
  have ha2_4 : s4.reg 12#5 = BitVec.ofNat 64 nrem := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_3]
  have ha3_4 : s4.reg 13#5 = 32#64 := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_3]
  have ha4_4 : s4.reg 14#5 = read64Mem m (addr (a.src + k)) := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha4_3]
  have ha5_4 : s4.reg 15#5 = read64Mem m (addr (a.src + k + 8)) := by rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha5_3]
  have ha6_4 : s4.reg 16#5 = read64Mem m (addr (a.src + k + 16)) := by
    rw [hs4_eq]; rw [cpuStep_ld16]
    have hwr : (writeRegCpu (cpuAdvance s3 4) 16#5 (read64Mem s3.mem (s3.reg 11#5 + 16#64))).reg 16#5 = read64Mem s3.mem (s3.reg 11#5 + 16#64) := by
      simp [writeRegCpu, CPU.reg]
    rw [hwr, hmem3, ha1_3, hs16]; exact hsrc_eq 16 (by omega)
  have hkeep4 : regPreserved e.cpu s4 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs4_eq]; rw [cpuStep_ld16]; rw [reg_writeRegCpu_ne h16, cpuAdvance_reg]; exact hkeep3 r h10 h11 h12 h13 h14 h15 h16 h17
  -- 5. ld a7, 24(a1) -> 28
  obtain ⟨m5, hstep4, hag5, hbd5⟩ := step_base_ld m4 s4 e.base hag4 hbd4 hload4 himg 24 (by decide) (by decide)
    0x0185b883#32 linkedWord4_24 0xb883#16 linkedWord2_24 (by decide) 24#12 11#5 17#5 dec_ld24
    hpc4 (by simpa [ha1_4, hs24] using hS24.1) (by simpa [ha1_4, hs24] using halS24) (by simpa [ha1_4, hs24] using hS24.2)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 i_ld24 := ⟨_, rfl⟩
  rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl] at hag5
  have hs5_def : s5 = writeRegCpu (cpuAdvance s4 4) 17#5 (read64Mem s4.mem (s4.reg 11#5 + 24#64)) := by rw [hs5_eq, cpuStep_ld24]
  rw [← hs5_def] at hag5
  have hpc5 : s5.pc = e.base + BitVec.ofNat 64 28 := by
    rw [hs5_eq]; rw [cpuStep_ld24]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc4, BitVec.add_assoc]
  have hmem5 : s5.mem = s.mem := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [writeRegCpu_mem]; exact hmem4
  have hload5 : Loaded e.base s5 := loaded_of_mem_eq hload hmem5
  have ha0_5 : s5.reg 10#5 = addr (a.dst + k) := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_4]
  have ha1_5 : s5.reg 11#5 = addr (a.src + k) := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_4]
  have ha2_5 : s5.reg 12#5 = BitVec.ofNat 64 nrem := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_4]
  have ha3_5 : s5.reg 13#5 = 32#64 := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_4]
  have ha4_5 : s5.reg 14#5 = read64Mem m (addr (a.src + k)) := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha4_4]
  have ha5_5 : s5.reg 15#5 = read64Mem m (addr (a.src + k + 8)) := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha5_4]
  have ha6_5 : s5.reg 16#5 = read64Mem m (addr (a.src + k + 16)) := by rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha6_4]
  have ha7_5 : s5.reg 17#5 = read64Mem m (addr (a.src + k + 24)) := by
    rw [hs5_eq]; rw [cpuStep_ld24]
    have hwr : (writeRegCpu (cpuAdvance s4 4) 17#5 (read64Mem s4.mem (s4.reg 11#5 + 24#64))).reg 17#5 = read64Mem s4.mem (s4.reg 11#5 + 24#64) := by
      simp [writeRegCpu, CPU.reg]
    rw [hwr, hmem4, ha1_4, hs24]; exact hsrc_eq 24 (by omega)
  have hkeep5 : regPreserved e.cpu s5 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs5_eq]; rw [cpuStep_ld24]; rw [reg_writeRegCpu_ne h17, cpuAdvance_reg]; exact hkeep4 r h10 h11 h12 h13 h14 h15 h16 h17
  let evsL : List Event :=
    [⟨s.pc, s.reg 2#5, dataAccessesAt s i_blt32, none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_cld0, none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_cld8, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_ld16, none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 i_ld24, none⟩]
  refine ⟨m5, s5, evsL, ?_, hag5, hbd5, hpc5, hmem5, ha0_5, ha1_5, ha2_5, ha3_5,
    ha4_5, ha5_5, ha6_5, ha7_5, hload5, hkeep5, rfl, ?_, ?_, ?_⟩
  · intro fSail fCpu evsTail hw
    exact .step (by decide) hstep0 hs1_eq hag1
      (.step (by decide) hstep1 hs2_eq hag2
        (.step (by decide) hstep2 hs3_eq hag3
          (.step (by decide) hstep3 hs4_eq hag4
            (.step (by decide) hstep4 hs5_eq hag5 hw))))
  · simp [evsL, dataAccessesAt, hreg1, ha1, ha1_2, ha1_3, ha1_4, hs8, hs16, hs24]
  · intro ev hev
    simp only [evsL, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro ev hev
    simp only [evsL, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hreg1]; exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep3 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep4 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem step_loop32_stores (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = bytes0.size)
    (himg : ∀ p, Within e.base.toNat 92 p → e.canRead p 1 = true)
    (hwinOf : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a) (hdst8 : a.dst % 8 = 0)
    (k nrem : Nat) (hk32 : k + 32 ≤ a.n) (hnrem : 32 ≤ nrem) (hnrem_lt : nrem < 2 ^ 64) (hk8 : k % 8 = 0)
    (m5 : SailMachine) (s5 : CPU)
    (hag5 : StateAgrees e.canRead m5 s5) (hbd5 : ScalarBoard m5)
    (hpc5 : s5.pc = e.base + BitVec.ofNat 64 28)
    (ha0 : s5.reg 10#5 = addr (a.dst + k))
    (ha1 : s5.reg 11#5 = addr (a.src + k))
    (ha2 : s5.reg 12#5 = BitVec.ofNat 64 nrem)
    (ha3 : s5.reg 13#5 = 32#64)
    (ha4 : s5.reg 14#5 = read64Mem m (addr (a.src + k)))
    (ha5 : s5.reg 15#5 = read64Mem m (addr (a.src + k + 8)))
    (ha6 : s5.reg 16#5 = read64Mem m (addr (a.src + k + 16)))
    (ha7 : s5.reg 17#5 = read64Mem m (addr (a.src + k + 24)))
    (hload5 : Loaded e.base s5)
    (hcop5 : ∀ j < k, s5.mem (addr (a.dst + j)) = m (addr (a.src + j)))
    (hrest5 : ∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s5.mem p = m p)
    (hkeep5 : regPreserved e.cpu s5) :
    ∃ m13 s13 evsS,
      (∀ fSail fCpu evsTail, SailWalk e.canRead m13 s13 fSail fCpu evsTail →
        SailWalk e.canRead m5 s5 fSail fCpu (evsS ++ evsTail)) ∧
      StateAgrees e.canRead m13 s13 ∧ ScalarBoard m13 ∧
      s13.pc = e.base + BitVec.ofNat 64 12 ∧
      s13.reg 10#5 = addr (a.dst + (k + 32)) ∧
      s13.reg 11#5 = addr (a.src + (k + 32)) ∧
      s13.reg 12#5 = BitVec.ofNat 64 (nrem - 32) ∧
      s13.reg 13#5 = 32#64 ∧
      Loaded e.base s13 ∧
      (∀ j < k + 32, s13.mem (addr (a.dst + j)) = m (addr (a.src + j))) ∧
      (∀ p, (∀ j < k + 32, p ≠ addr (a.dst + j)) → s13.mem p = m p) ∧
      regPreserved e.cpu s13 ∧
      evsS.length = 8 ∧
      evsS.flatMap Event.accesses =
        [ ⟨true, addr (a.dst + k), 8⟩, ⟨true, addr (a.dst + k + 8), 8⟩,
          ⟨true, addr (a.dst + k + 16), 8⟩, ⟨true, addr (a.dst + k + 24), 8⟩ ] ∧
      (∀ ev ∈ evsS, ev.target = none) ∧
      (∀ ev ∈ evsS, ev.sp = e.cpu.reg 2#5) := by
  obtain ⟨hfitD, hfitS, _⟩ := hent
  have hD0 : RAMWindow (addr (a.dst + k)) 8 := (data_ramWindow_span hwinOf (fun p hp => (hadm.writePerm p hp).1) hfitD k 8 (by omega) (by omega)).1
  have hD8 : RAMWindow (addr (a.dst + k + 8)) 8 := by
    rw [show a.dst + k + 8 = a.dst + (k + 8) by omega]
    exact (data_ramWindow_span hwinOf (fun p hp => (hadm.writePerm p hp).1) hfitD (k + 8) 8 (by omega) (by omega)).1
  have hD16 : RAMWindow (addr (a.dst + k + 16)) 8 := by
    rw [show a.dst + k + 16 = a.dst + (k + 16) by omega]
    exact (data_ramWindow_span hwinOf (fun p hp => (hadm.writePerm p hp).1) hfitD (k + 16) 8 (by omega) (by omega)).1
  have hD24 : RAMWindow (addr (a.dst + k + 24)) 8 := by
    rw [show a.dst + k + 24 = a.dst + (k + 24) by omega]
    exact (data_ramWindow_span hwinOf (fun p hp => (hadm.writePerm p hp).1) hfitD (k + 24) 8 (by omega) (by omega)).1
  have hd8 : addr (a.dst + k) + 8#64 = addr (a.dst + k + 8) := addr_add_nat _ 8 (by unfold Fits at hfitD; omega)
  have hd16 : addr (a.dst + k) + 16#64 = addr (a.dst + k + 16) := addr_add_nat _ 16 (by unfold Fits at hfitD; omega)
  have hd24 : addr (a.dst + k) + 24#64 = addr (a.dst + k + 24) := addr_add_nat _ 24 (by unfold Fits at hfitD; omega)
  have hltD32 : a.dst + k + 32 ≤ 2 ^ 64 := by unfold Fits at hfitD; omega
  have halD0 : (addr (a.dst + k)).toNat % 8 = 0 := by
    have h : (addr (a.dst + k)).toNat = a.dst + k := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have halD8 : (addr (a.dst + k + 8)).toNat % 8 = 0 := by
    have h : (addr (a.dst + k + 8)).toNat = a.dst + k + 8 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have halD16 : (addr (a.dst + k + 16)).toNat % 8 = 0 := by
    have h : (addr (a.dst + k + 16)).toNat = a.dst + k + 16 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have halD24 : (addr (a.dst + k + 24)).toNat % 8 = 0 := by
    have h : (addr (a.dst + k + 24)).toNat = a.dst + k + 24 := by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
    rw [h]; omega
  have loaded_store8 : ∀ mem0 base0 v, Loaded e.base { s5 with mem := mem0 } → Fits base0 8 → Within a.dst a.n (addr base0) →
      (∀ p, Within base0 8 p → Within a.dst a.n p) →
      Loaded e.base { s5 with mem := store64Mem mem0 (addr base0) v } := by
    intro mem0 base0 v hl hf _ hwA
    refine ⟨hl.1, hl.2.1, fun i hi => ?_⟩
    dsimp only
    rw [store64Mem_outside _ base0 _ hf]
    · exact hl.2.2 i hi
    · intro hw; apply hadm.dataApart _ (hwA _ hw)
      change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      rw [bytes0_size] at hi
      have hfitP : RAMWindow e.base 92 := by simpa [bytes0_size] using hl.1
      have hlt : i < 2 ^ 64 := by omega
      have hsum : e.base.toNat + i < 2 ^ 64 := by unfold RAMWindow at hfitP; omega
      rw [hText, bytes0_size]
      change e.base.toNat ≤ (e.base + BitVec.ofNat 64 i).toNat ∧ (e.base + BitVec.ofNat 64 i).toNat < e.base.toNat + 90
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsum]; omega
  -- 1. c.sd a4, 0(a0) -> 30
  obtain ⟨m6, hstep5, hag6, hbd6⟩ := step_rvc_c_sd m5 s5 e.base hag5 hbd5 hload5 himg 28 (by decide) (by decide)
    0xe118#16 linkedWord2_28 (by decide) 0#5 2#3 6#3 10#5 14#5 0#12 dec_csd0
    (fun ms => by dsimp only [executeSupported, executeScalar]; simp [creg2reg_idx, zero_extend]; decide)
    hpc5 (by simpa [ha0] using hD0) (by simpa [ha0] using halD0)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 i_csd0 := ⟨_, rfl⟩
  rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hag6
  have hs6_def : s6 = { cpuAdvance s5 2 with mem := store64Mem s5.mem (s5.reg 10#5) (s5.reg 14#5) } := by rw [hs6_eq, cpuStep_csd0]
  rw [← hs6_def] at hag6
  have hpc6 : s6.pc = e.base + BitVec.ofNat 64 30 := by
    rw [hs6_eq]; rw [cpuStep_csd0]; simp [cpuAdvance, hpc5, BitVec.add_assoc]
  have hmem6 : s6.mem = store64Mem s5.mem (addr (a.dst + k)) (read64Mem m (addr (a.src + k))) := by
    rw [hs6_eq]; rw [cpuStep_csd0]; simp [ha0, ha4]
  have hload6 : Loaded e.base s6 := loaded_of_mem_eq
    (loaded_store8 s5.mem (a.dst + k) _ hload5 (by unfold Fits at hfitD ⊢; omega)
      (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega)
      (fun p hw => by unfold Within at hw ⊢; omega)) hmem6
  have hreg6 : ∀ r, s6.reg r = s5.reg r := fun _ => by rw [hs6_eq]; rw [cpuStep_csd0]; simp [cpuAdvance, CPU.reg]
  -- 2. c.sd a5, 8(a0) -> 32
  obtain ⟨m7, hstep6, hag7, hbd7⟩ := step_rvc_c_sd m6 s6 e.base hag6 hbd6 hload6 himg 30 (by decide) (by decide)
    0xe51c#16 linkedWord2_30 (by decide) 1#5 2#3 7#3 10#5 15#5 8#12 dec_csd8
    (fun ms => by dsimp only [executeSupported, executeScalar]; simp [creg2reg_idx, zero_extend]; decide)
    hpc6 (by simpa [hreg6, ha0, hd8] using hD8) (by simpa [hreg6, ha0, hd8] using halD8)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 i_csd8 := ⟨_, rfl⟩
  rw [show (8#12 : BitVec 12).signExtend 64 = 8#64 from rfl] at hag7
  have hs7_def : s7 = { cpuAdvance s6 2 with mem := store64Mem s6.mem (s6.reg 10#5 + 8#64) (s6.reg 15#5) } := by rw [hs7_eq, cpuStep_csd8]
  rw [← hs7_def] at hag7
  have hpc7 : s7.pc = e.base + BitVec.ofNat 64 32 := by
    rw [hs7_eq]; rw [cpuStep_csd8]; simp [cpuAdvance, hpc6, BitVec.add_assoc]
  have hmem7 : s7.mem = store64Mem s6.mem (addr (a.dst + k + 8)) (read64Mem m (addr (a.src + k + 8))) := by
    rw [hs7_eq]; rw [cpuStep_csd8]; simp [hreg6, ha0, ha5, hd8]
  have hload7 : Loaded e.base s7 := loaded_of_mem_eq
    (loaded_store8 s6.mem (a.dst + k + 8) _ (loaded_of_mem_eq hload6 rfl) (by unfold Fits at hfitD ⊢; omega)
      (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega)
      (fun p hw => by unfold Within at hw ⊢; omega)) hmem7
  have hreg7 : ∀ r, s7.reg r = s5.reg r := fun r => by rw [hs7_eq]; rw [cpuStep_csd8]; simp [cpuAdvance, CPU.reg]; exact hreg6 r
  -- 3. sd a6, 16(a0) -> 36
  obtain ⟨m8, hstep7, hag8, hbd8⟩ := step_base_sd m7 s7 e.base hag7 hbd7 hload7 himg 32 (by decide) (by decide)
    0x01053823#32 linkedWord4_32 0x3823#16 linkedWord2_32 (by decide) 16#12 16#5 10#5 dec_sd16
    hpc7 (by simpa [hreg7, ha0, hd16] using hD16) (by simpa [hreg7, ha0, hd16] using halD16)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 i_sd16 := ⟨_, rfl⟩
  rw [show (16#12 : BitVec 12).signExtend 64 = 16#64 from rfl] at hag8
  have hs8_def : s8 = { cpuAdvance s7 4 with mem := store64Mem s7.mem (s7.reg 10#5 + 16#64) (s7.reg 16#5) } := by rw [hs8_eq, cpuStep_sd16]
  rw [← hs8_def] at hag8
  have hpc8 : s8.pc = e.base + BitVec.ofNat 64 36 := by
    rw [hs8_eq]; rw [cpuStep_sd16]; simp [cpuAdvance, hpc7, BitVec.add_assoc]
  have hmem8 : s8.mem = store64Mem s7.mem (addr (a.dst + k + 16)) (read64Mem m (addr (a.src + k + 16))) := by
    rw [hs8_eq]; rw [cpuStep_sd16]; simp [hreg7, ha0, ha6, hd16]
  have hload8 : Loaded e.base s8 := loaded_of_mem_eq
    (loaded_store8 s7.mem (a.dst + k + 16) _ (loaded_of_mem_eq hload7 rfl) (by unfold Fits at hfitD ⊢; omega)
      (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega)
      (fun p hw => by unfold Within at hw ⊢; omega)) hmem8
  have hreg8 : ∀ r, s8.reg r = s5.reg r := fun r => by rw [hs8_eq]; rw [cpuStep_sd16]; simp [cpuAdvance, CPU.reg]; exact hreg7 r
  -- 4. sd a7, 24(a0) -> 40
  obtain ⟨m9, hstep8, hag9, hbd9⟩ := step_base_sd m8 s8 e.base hag8 hbd8 hload8 himg 36 (by decide) (by decide)
    0x01153c23#32 linkedWord4_36 0x3c23#16 linkedWord2_36 (by decide) 24#12 17#5 10#5 dec_sd24
    hpc8 (by simpa [hreg8, ha0, hd24] using hD24) (by simpa [hreg8, ha0, hd24] using halD24)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 i_sd24 := ⟨_, rfl⟩
  rw [show (24#12 : BitVec 12).signExtend 64 = 24#64 from rfl] at hag9
  have hs9_def : s9 = { cpuAdvance s8 4 with mem := store64Mem s8.mem (s8.reg 10#5 + 24#64) (s8.reg 17#5) } := by rw [hs9_eq, cpuStep_sd24]
  rw [← hs9_def] at hag9
  have hpc9 : s9.pc = e.base + BitVec.ofNat 64 40 := by
    rw [hs9_eq]; rw [cpuStep_sd24]; simp [cpuAdvance, hpc8, BitVec.add_assoc]
  have hmem9 : s9.mem = store64Mem s8.mem (addr (a.dst + k + 24)) (read64Mem m (addr (a.src + k + 24))) := by
    rw [hs9_eq]; rw [cpuStep_sd24]; simp [hreg8, ha0, ha7, hd24]
  have hload9 : Loaded e.base s9 := loaded_of_mem_eq
    (loaded_store8 s8.mem (a.dst + k + 24) _ (loaded_of_mem_eq hload8 rfl) (by unfold Fits at hfitD ⊢; omega)
      (by unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega)
      (fun p hw => by unfold Within at hw ⊢; omega)) hmem9
  have hreg9 : ∀ r, s9.reg r = s5.reg r := fun r => by rw [hs9_eq]; rw [cpuStep_sd24]; simp [cpuAdvance, CPU.reg]; exact hreg8 r
  -- 5. addi a1, a1, 32 -> 44
  obtain ⟨m10, hstep9, hag10, hbd10⟩ := step_40 m9 s9 e.base hag9 hbd9 hload9 himg hpc9
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 i_src32 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hpc10 : s10.pc = e.base + BitVec.ofNat 64 44 := by
    rw [hs10_eq]; rw [cpuStep_src32]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc9, BitVec.add_assoc]
  have hmem10 : s10.mem = s9.mem := by rw [hs10_eq]; rw [cpuStep_src32]; rw [writeRegCpu_mem]; rfl
  have hload10 : Loaded e.base s10 := loaded_of_mem_eq hload9 hmem10
  have ha0_10 : s10.reg 10#5 = addr (a.dst + k) := by rw [hs10_eq]; rw [cpuStep_src32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg9, ha0]
  have ha1_10 : s10.reg 11#5 = addr (a.src + (k + 32)) := by
    rw [hs10_eq]; rw [cpuStep_src32]
    have hwr : (writeRegCpu (cpuAdvance s9 4) 11#5 (s9.reg 11#5 + 32#64)).reg 11#5 = s9.reg 11#5 + 32#64 := by simp [writeRegCpu, CPU.reg]
    rw [hwr, hreg9, ha1, addr_add_nat_uncond _ 32, Nat.add_assoc]
  have ha2_10 : s10.reg 12#5 = BitVec.ofNat 64 nrem := by rw [hs10_eq]; rw [cpuStep_src32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg9, ha2]
  have ha3_10 : s10.reg 13#5 = 32#64 := by rw [hs10_eq]; rw [cpuStep_src32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg9, ha3]
  have hkeep10 : regPreserved e.cpu s10 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs10_eq]; rw [cpuStep_src32]; rw [reg_writeRegCpu_ne h11, cpuAdvance_reg, hreg9]; exact hkeep5 r h10 h11 h12 h13 h14 h15 h16 h17
  -- 6. addi a0, a0, 32 -> 48
  obtain ⟨m11, hstep10, hag11, hbd11⟩ := step_44 m10 s10 e.base hag10 hbd10 hload10 himg hpc10
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : CPU, s11 = cpuStep s10 i_dst32 := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hpc11 : s11.pc = e.base + BitVec.ofNat 64 48 := by
    rw [hs11_eq]; rw [cpuStep_dst32]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc10, BitVec.add_assoc]
  have hmem11 : s11.mem = s9.mem := by rw [hs11_eq]; rw [cpuStep_dst32]; rw [writeRegCpu_mem]; exact hmem10
  have hload11 : Loaded e.base s11 := loaded_of_mem_eq hload9 hmem11
  have ha0_11 : s11.reg 10#5 = addr (a.dst + (k + 32)) := by
    rw [hs11_eq]; rw [cpuStep_dst32]
    have hwr : (writeRegCpu (cpuAdvance s10 4) 10#5 (s10.reg 10#5 + 32#64)).reg 10#5 = s10.reg 10#5 + 32#64 := by simp [writeRegCpu, CPU.reg]
    rw [hwr, ha0_10, addr_add_nat_uncond _ 32, Nat.add_assoc]
  have ha1_11 : s11.reg 11#5 = addr (a.src + (k + 32)) := by rw [hs11_eq]; rw [cpuStep_dst32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_10]
  have ha2_11 : s11.reg 12#5 = BitVec.ofNat 64 nrem := by rw [hs11_eq]; rw [cpuStep_dst32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_10]
  have ha3_11 : s11.reg 13#5 = 32#64 := by rw [hs11_eq]; rw [cpuStep_dst32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_10]
  have hkeep11 : regPreserved e.cpu s11 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs11_eq]; rw [cpuStep_dst32]; rw [reg_writeRegCpu_ne h10, cpuAdvance_reg]; exact hkeep10 r h10 h11 h12 h13 h14 h15 h16 h17
  -- 7. c.addi a2, -32 -> 50
  obtain ⟨m12, hstep11, hag12, hbd12⟩ := step_rvc_c_addi m11 s11 e.base hag11 hbd11 hload11 himg 48 (by decide) (by decide)
    0x1601#16 linkedWord2_48 (by decide) 0x20#6 12#5 (-32#12) dec_sub32
    (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend]; decide) hpc11
  obtain ⟨s12, hs12_eq⟩ : ∃ s12 : CPU, s12 = cpuStep s11 i_sub32 := ⟨_, rfl⟩
  have hs12_def : s12 = writeRegCpu (cpuAdvance s11 2) 12#5 (s11.reg 12#5 + (-32#12 : BitVec 12).signExtend 64) := by rw [hs12_eq, cpuStep_sub32]
  rw [← hs12_def] at hag12
  have hpc12 : s12.pc = e.base + BitVec.ofNat 64 50 := by
    rw [hs12_eq]; rw [cpuStep_sub32]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc11, BitVec.add_assoc]
  have hmem12 : s12.mem = s9.mem := by rw [hs12_eq]; rw [cpuStep_sub32]; rw [writeRegCpu_mem]; exact hmem11
  have hload12 : Loaded e.base s12 := loaded_of_mem_eq hload9 hmem12
  have ha0_12 : s12.reg 10#5 = addr (a.dst + (k + 32)) := by rw [hs12_eq]; rw [cpuStep_sub32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_11]
  have ha1_12 : s12.reg 11#5 = addr (a.src + (k + 32)) := by rw [hs12_eq]; rw [cpuStep_sub32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_11]
  have ha2_12 : s12.reg 12#5 = BitVec.ofNat 64 (nrem - 32) := by
    rw [hs12_eq]; rw [cpuStep_sub32]
    have hwr : (writeRegCpu (cpuAdvance s11 2) 12#5 (s11.reg 12#5 + (-32#12 : BitVec 12).signExtend 64)).reg 12#5 = s11.reg 12#5 + (-32#12 : BitVec 12).signExtend 64 := by simp [writeRegCpu, CPU.reg]
    rw [hwr, ha2_11]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show ((-32#12 : BitVec 12).signExtend 64).toNat = 2 ^ 64 - 32 from by decide,
      Nat.mod_eq_of_lt hnrem_lt, Nat.mod_eq_of_lt (by omega : nrem - 32 < 2 ^ 64)]
    omega
  have ha3_12 : s12.reg 13#5 = 32#64 := by rw [hs12_eq]; rw [cpuStep_sub32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha3_11]
  have hkeep12 : regPreserved e.cpu s12 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs12_eq]; rw [cpuStep_sub32]; rw [reg_writeRegCpu_ne h12, cpuAdvance_reg]; exact hkeep11 r h10 h11 h12 h13 h14 h15 h16 h17
  -- 8. c.j -38 -> 12
  obtain ⟨m13, hstep12, hag13, hbd13⟩ := step_rvc_c_j m12 s12 e.base hag12 hbd12 hload12 himg 50 (by decide) (by decide)
    0xbfe9#16 linkedWord2_50 (by decide) 0x7ed#11 (-38#21) (by decide) dec_j32
    (fun ms => by dsimp only [executeSupported, executeScalar]; simp [sign_extend, zreg]; decide) hpc12
  obtain ⟨s13, hs13_eq⟩ : ∃ s13 : CPU, s13 = cpuStep s12 i_j32 := ⟨_, rfl⟩
  have hs13_def : s13 = { s12 with pc := s12.pc + (-38#21 : BitVec 21).signExtend 64 } := by rw [hs13_eq, cpuStep_j32]
  rw [← hs13_def] at hag13
  have hpc13 : s13.pc = e.base + BitVec.ofNat 64 12 := by
    rw [hs13_eq]; rw [cpuStep_j32]; rw [hpc12, BitVec.add_assoc]; congr 1
  have hmem13 : s13.mem = s9.mem := by rw [hs13_eq, cpuStep_j32]; exact hmem12
  have hload13 : Loaded e.base s13 := loaded_of_mem_eq hload9 (by rw [hs13_eq, cpuStep_j32]; exact hmem12)
  have hreg13 : ∀ r, s13.reg r = s12.reg r := fun _ => by rw [hs13_eq, cpuStep_j32]; simp [CPU.reg]
  have hcop13 : ∀ j < k + 32, s13.mem (addr (a.dst + j)) = m (addr (a.src + j)) := fun j hj => by
    rw [hmem13, hmem9, hmem8, hmem7, hmem6]
    by_cases hjk : j < k
    · have hout24 : ¬Within (a.dst + k + 24) 8 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      have hout16 : ¬Within (a.dst + k + 16) 8 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      have hout8 : ¬Within (a.dst + k + 8) 8 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      have hout0 : ¬Within (a.dst + k) 8 (addr (a.dst + j)) := by
        unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
      rw [store64Mem_outside _ (a.dst + k + 24) _ (by unfold Fits at hfitD ⊢; omega) _ hout24,
        store64Mem_outside _ (a.dst + k + 16) _ (by unfold Fits at hfitD ⊢; omega) _ hout16,
        store64Mem_outside _ (a.dst + k + 8) _ (by unfold Fits at hfitD ⊢; omega) _ hout8,
        store64Mem_outside _ (a.dst + k) _ (by unfold Fits at hfitD ⊢; omega) _ hout0]
      exact hcop5 j hjk
    · have hsplit : j - k < 8 ∨ (8 ≤ j - k ∧ j - k < 16) ∨ (16 ≤ j - k ∧ j - k < 24) ∨ (24 ≤ j - k ∧ j - k < 32) := by omega
      rcases hsplit with h0 | ⟨_, h1b⟩ | ⟨_, h2b⟩ | ⟨_, h3b⟩
      · have hout24 : ¬Within (a.dst + k + 24) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        have hout16 : ¬Within (a.dst + k + 16) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        have hout8 : ¬Within (a.dst + k + 8) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [store64Mem_outside _ (a.dst + k + 24) _ (by unfold Fits at hfitD ⊢; omega) _ hout24,
          store64Mem_outside _ (a.dst + k + 16) _ (by unfold Fits at hfitD ⊢; omega) _ hout16,
          store64Mem_outside _ (a.dst + k + 8) _ (by unfold Fits at hfitD ⊢; omega) _ hout8]
        have hidxD : a.dst + j = (a.dst + k) + (j - k) := by omega
        have hidxS : a.src + j = (a.src + k) + (j - k) := by omega
        rw [hidxD, store64Mem_read64Mem_byte s5.mem m (a.dst + k) (a.src + k)
          (by unfold Fits at hfitD ⊢; omega) (by unfold Fits at hfitS ⊢; omega) (j - k) h0, ← hidxS]
      · have hout24 : ¬Within (a.dst + k + 24) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        have hout16 : ¬Within (a.dst + k + 16) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [store64Mem_outside _ (a.dst + k + 24) _ (by unfold Fits at hfitD ⊢; omega) _ hout24,
          store64Mem_outside _ (a.dst + k + 16) _ (by unfold Fits at hfitD ⊢; omega) _ hout16]
        have hidxD : a.dst + j = (a.dst + k + 8) + (j - k - 8) := by omega
        have hidxS : a.src + j = (a.src + k + 8) + (j - k - 8) := by omega
        rw [hidxD, store64Mem_read64Mem_byte _ m (a.dst + k + 8) (a.src + k + 8)
          (by unfold Fits at hfitD ⊢; omega) (by unfold Fits at hfitS ⊢; omega) (j - k - 8) (by omega), ← hidxS]
      · have hout24 : ¬Within (a.dst + k + 24) 8 (addr (a.dst + j)) := by
          unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]; omega
        rw [store64Mem_outside _ (a.dst + k + 24) _ (by unfold Fits at hfitD ⊢; omega) _ hout24]
        have hidxD : a.dst + j = (a.dst + k + 16) + (j - k - 16) := by omega
        have hidxS : a.src + j = (a.src + k + 16) + (j - k - 16) := by omega
        rw [hidxD, store64Mem_read64Mem_byte _ m (a.dst + k + 16) (a.src + k + 16)
          (by unfold Fits at hfitD ⊢; omega) (by unfold Fits at hfitS ⊢; omega) (j - k - 16) (by omega), ← hidxS]
      · have hidxD : a.dst + j = (a.dst + k + 24) + (j - k - 24) := by omega
        have hidxS : a.src + j = (a.src + k + 24) + (j - k - 24) := by omega
        rw [hidxD, store64Mem_read64Mem_byte _ m (a.dst + k + 24) (a.src + k + 24)
          (by unfold Fits at hfitD ⊢; omega) (by unfold Fits at hfitS ⊢; omega) (j - k - 24) (by omega), ← hidxS]
  have hrest13 : ∀ p, (∀ j < k + 32, p ≠ addr (a.dst + j)) → s13.mem p = m p := fun p hp => by
    rw [hmem13, hmem9, hmem8, hmem7, hmem6]
    have hnot : ∀ off, off + 8 ≤ 32 → ¬Within (a.dst + k + off) 8 p := by
      intro off hoff hw; unfold Within at hw
      have hp_lt : p.toNat < 2 ^ 64 := p.isLt
      apply hp (p.toNat - a.dst) (by omega)
      apply BitVec.eq_of_toNat_eq
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitD; omega)]
      omega
    rw [store64Mem_outside _ (a.dst + k + 24) _ (by unfold Fits at hfitD ⊢; omega) _ (hnot 24 (by omega)),
      store64Mem_outside _ (a.dst + k + 16) _ (by unfold Fits at hfitD ⊢; omega) _ (hnot 16 (by omega)),
      store64Mem_outside _ (a.dst + k + 8) _ (by unfold Fits at hfitD ⊢; omega) _ (hnot 8 (by omega)),
      store64Mem_outside _ (a.dst + k) _ (by unfold Fits at hfitD ⊢; omega) _ (by simpa using hnot 0 (by omega))]
    exact hrest5 p (fun j hj => hp j (by omega))
  let evsS : List Event :=
    [⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 i_csd0, none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 i_csd8, none⟩,
     ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 i_sd16, none⟩,
     ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 i_sd24, none⟩,
     ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 i_src32, none⟩,
     ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 i_dst32, none⟩,
     ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 i_sub32, none⟩,
     ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 i_j32, none⟩]
  refine ⟨m13, s13, evsS, ?_, hag13, hbd13, hpc13,
    (hreg13 _).trans ha0_12, (hreg13 _).trans ha1_12, (hreg13 _).trans ha2_12, (hreg13 _).trans ha3_12,
    hload13, hcop13, hrest13, fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hreg13]; exact hkeep12 r h10 h11 h12 h13 h14 h15 h16 h17,
    rfl, ?_, ?_, ?_⟩
  · intro fSail fCpu evsTail hw
    exact .step (by decide) hstep5 hs6_eq hag6
      (.step (by decide) hstep6 hs7_eq hag7
        (.step (by decide) hstep7 hs8_eq hag8
          (.step (by decide) hstep8 hs9_eq hag9
            (.step (by decide) hstep9 hs10_eq hag10
              (.step (by decide) hstep10 hs11_eq hag11
                (.step (by decide) hstep11 hs12_eq hag12
                  (.step (by decide) hstep12 hs13_eq hag13 hw)))))))
  · simp [evsS, dataAccessesAt, ha0, hreg6, hreg7, hreg8, hd8, hd16, hd24]
  · intro ev hev
    simp only [evsS, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro ev hev
    simp only [evsS, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hreg6]; exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hreg7]; exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hreg8]; exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hreg9]; exact hkeep5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep10 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep11 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hkeep12 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem run_loop32 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hText : e.textBytes = bytes0.size)
    (himg : ∀ p, Within e.base.toNat 92 p → e.canRead p 1 = true)
    (hload0 : Loaded e.base e.cpu)
    (hwinOf : ∀ p, e.canRead p 1 = true → RAMWindow p 1)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m)
    (hent : spec.entry m a) (hdst8 : a.dst % 8 = 0) (hsrc8 : a.src % 8 = 0) :
    ∀ q32 q8 rem k m_cur s,
      k + 32 * q32 + 8 * q8 + rem = a.n → rem < 8 → q8 < 4 → k % 8 = 0 →
      StateAgrees e.canRead m_cur s → ScalarBoard m_cur →
      s.pc = e.base + BitVec.ofNat 64 12 →
      s.reg 10#5 = addr (a.dst + k) →
      s.reg 11#5 = addr (a.src + k) →
      s.reg 12#5 = BitVec.ofNat 64 (32 * q32 + 8 * q8 + rem) →
      s.reg 13#5 = 32#64 →
      Loaded e.base s →
      (∀ j < k, s.mem (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, (∀ j < k, p ≠ addr (a.dst + j)) → s.mem p = m p) →
      regPreserved e.cpu s →
      ∃ fSail fCpu evs, SailWalk e.canRead m_cur s fSail fCpu evs ∧
        fCpu.pc = e.cpu.reg 1#5 ∧
        regPreserved e.cpu fCpu ∧
        (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = m (addr (a.src + j))) ∧
        (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) ∧
        evs.length = 13 * q32 + 7 * q8 + 7 * rem + 5 ∧
        evs.flatMap Event.accesses =
          loop32Accesses a.dst a.src k q32 ++
          loop8Accesses a.dst a.src (k + 32 * q32) q8 ++
          loop1Accesses a.dst a.src (k + 32 * q32 + 8 * q8) rem ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5)
  | 0, q8, rem, k, m_cur, s, hsum, hrem_lt, hq8_lt, hk8, hag, hbd, hpc, ha0, ha1, ha2, ha3, hload, hcop, hrest, hkeep => by
    obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_base_bltu m_cur s e.base hag hbd hload himg 12 (by decide) (by decide)
      0x02d66463#32 linkedWord4_12 0x6463#16 linkedWord2_12 (by decide) 40#13 13#5 12#5 (by decide) dec_blt32 hpc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep s i_blt32 := ⟨_, rfl⟩
    rw [show (40#13 : BitVec 13).signExtend 64 = 40#64 from rfl] at hag1
    have hs1_def : s1 = { s with pc := if (s.reg 12#5).toNat < (s.reg 13#5).toNat then s.pc + 40#64 else s.pc + 4#64 } := by rw [hs1_eq, cpuStep_blt32]
    rw [← hs1_def] at hag1
    have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList, Copy.argsList])
    have hlt : (s.reg 12#5).toNat < (s.reg 13#5).toNat := by
      rw [ha2, ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * 0 + 8 * q8 + rem < 2 ^ 64)]
      change _ < 32; omega
    have hpc1 : s1.pc = e.base + BitVec.ofNat 64 52 := by
      rw [hs1_eq]; rw [cpuStep_blt32]; simp [hlt, hpc, BitVec.add_assoc]
    have hmem1 : s1.mem = s.mem := by rw [hs1_eq, cpuStep_blt32]
    have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload hmem1
    have hreg1 : ∀ r, s1.reg r = s.reg r := fun _ => by rw [hs1_eq]; rw [cpuStep_blt32]; rfl
    -- 2. c.li a3, 8 -> 54
    obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_52 m1 s1 e.base hag1 hbd1 hload1 himg hpc1
    obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_li8 := ⟨_, rfl⟩
    rw [← hs2_eq] at hag2
    have hpc2 : s2.pc = e.base + BitVec.ofNat 64 54 := by
      rw [hs2_eq]; rw [cpuStep_li8]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc1, BitVec.add_assoc]
    have hmem2 : s2.mem = s.mem := by rw [hs2_eq]; rw [cpuStep_li8]; rw [writeRegCpu_mem]; exact hmem1
    have hload2 : Loaded e.base s2 := loaded_of_mem_eq hload hmem2
    have ha0_2 : s2.reg 10#5 = addr (a.dst + k) := by rw [hs2_eq]; rw [cpuStep_li8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha0]
    have ha1_2 : s2.reg 11#5 = addr (a.src + k) := by rw [hs2_eq]; rw [cpuStep_li8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha1]
    have ha2_2 : s2.reg 12#5 = BitVec.ofNat 64 (8 * q8 + rem) := by
      rw [hs2_eq]; rw [cpuStep_li8]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, hreg1, ha2]; simp
    have ha3_2 : s2.reg 13#5 = 8#64 := by rw [hs2_eq]; rw [cpuStep_li8]; simp [writeRegCpu, CPU.reg]
    have hkeep2 : regPreserved e.cpu s2 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs2_eq]; rw [cpuStep_li8]; rw [reg_writeRegCpu_ne h13, cpuAdvance_reg, hreg1]; exact hkeep r h10 h11 h12 h13 h14 h15 h16 h17
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop8 e m a hText himg hload0 hwinOf hadm hent hdst8 hsrc8 q8 rem k m2 s2
        (by omega) hrem_lt hk8 hag2 hbd2 hpc2 ha0_2 ha1_2 ha2_2 ha3_2 hload2
        (by simpa [hmem2] using hcop) (by simpa [hmem2] using hrest) hkeep2
    let evsHead : List Event :=
      [⟨s.pc, s.reg 2#5, dataAccessesAt s i_blt32, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_li8, none⟩]
    refine ⟨fSail, fCpu, evsHead ++ evsTail,
      .step (by decide) hstep0 hs1_eq hag1 (.step (by decide) hstep1 hs2_eq hag2 hwalkTail),
      hf_pc, hf_keep, hf_cop, hf_rest, by simp [evsHead, htail_len],
      by simp [evsHead, dataAccessesAt, htail_acc, loop32Accesses],
      fun ev hev => by
        simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with (rfl | rfl) | h2
        · rfl
        · rfl
        · exact htail_tgt ev h2,
      fun ev hev => by
        simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
        rcases hev with (rfl | rfl) | h2
        · exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · rw [hreg1]; exact hkeep 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        · exact htail_sp ev h2⟩
  | q32 + 1, q8, rem, k, m_cur, s, hsum, hrem_lt, hq8_lt, hk8, hag, hbd, hpc, ha0, ha1, ha2, ha3, hload, hcop, hrest, hkeep => by
    have hn_lt : a.n < 2 ^ 64 := hadm.argFit a.n (by simp [argsList, Copy.argsList])
    have hk32 : k + 32 ≤ a.n := by omega
    have hnrem : 32 ≤ 32 * (q32 + 1) + 8 * q8 + rem := by omega
    have hnrem_lt : 32 * (q32 + 1) + 8 * q8 + rem < 2 ^ 64 := by omega
    obtain ⟨m5, s5, evsL, hwL, hag5, hbd5, hpc5, hmem5, ha0_5, ha1_5, ha2_5, ha3_5,
        ha4_5, ha5_5, ha6_5, ha7_5, hload5, hkeep5, hevsL_len, hevsL_acc, hevsL_tgt, hevsL_sp⟩ :=
      step_loop32_loads e m a himg hwinOf hadm hent hdst8 hsrc8 k (32 * (q32 + 1) + 8 * q8 + rem)
        hk32 hnrem hnrem_lt hk8 m_cur s hag hbd hpc ha0 ha1 ha2 ha3 hload hrest hkeep
    obtain ⟨m13, s13, evsS, hwS, hag13, hbd13, hpc13, ha0_13, ha1_13, ha2_13, ha3_13,
        hload13, hcop13, hrest13, hkeep13, hevsS_len, hevsS_acc, hevsS_tgt, hevsS_sp⟩ :=
      step_loop32_stores e m a hText himg hwinOf hadm hent hdst8 k (32 * (q32 + 1) + 8 * q8 + rem)
        hk32 hnrem hnrem_lt hk8 m5 s5 hag5 hbd5 hpc5 ha0_5 ha1_5 ha2_5 ha3_5
        ha4_5 ha5_5 ha6_5 ha7_5 hload5 (by simpa [hmem5] using hcop) (by simpa [hmem5] using hrest) hkeep5
    have ha2_13' : s13.reg 12#5 = BitVec.ofNat 64 (32 * q32 + 8 * q8 + rem) := by
      simpa [show 32 * (q32 + 1) + 8 * q8 + rem - 32 = 32 * q32 + 8 * q8 + rem by omega] using ha2_13
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop32 e m a hText himg hload0 hwinOf hadm hent hdst8 hsrc8 q32 q8 rem (k + 32) m13 s13
        (by omega) hrem_lt hq8_lt (by omega) hag13 hbd13 hpc13 ha0_13 ha1_13 ha2_13' ha3_13
        hload13 hcop13 hrest13 hkeep13
    refine ⟨fSail, fCpu, evsL ++ evsS ++ evsTail, ?_, hf_pc, hf_keep, hf_cop, hf_rest,
      by simp [hevsL_len, hevsS_len, htail_len]; omega, ?_, ?_, ?_⟩
    · simp only [List.append_assoc]; exact hwL _ _ _ (hwS _ _ _ hwalkTail)
    · simp [List.flatMap_append, hevsL_acc, hevsS_acc, htail_acc, loop32Accesses,
        show k + 32 + 32 * q32 = k + 32 * (q32 + 1) by omega, List.append_assoc]
    · intro ev hev
      simp only [List.mem_append] at hev
      rcases hev with (h1 | h2) | h3
      · exact hevsL_tgt ev h1
      · exact hevsS_tgt ev h2
      · exact htail_tgt ev h3
    · intro ev hev
      simp only [List.mem_append] at hev
      rcases hev with (h1 | h2) | h3
      · exact hevsL_sp ev h1
      · exact hevsS_sp ev h2
      · exact htail_sp ev h3

/-! ## Top-Level Entry-to-Return Simulation -/

private def expectedAccesses (a : Args) : List DataAccess :=
  if a.dst % 8 = 0 ∧ a.src % 8 = 0 then
    loop32Accesses a.dst a.src 0 (a.n / 32) ++
    loop8Accesses a.dst a.src (32 * (a.n / 32)) ((a.n % 32) / 8) ++
    loop1Accesses a.dst a.src (32 * (a.n / 32) + 8 * ((a.n % 32) / 8)) (a.n % 8)
  else
    loop1Accesses a.dst a.src 0 a.n

private theorem expectedAccesses_within (a : Args) (hfitD : Fits a.dst a.n) (hfitS : Fits a.src a.n)
    (acc : DataAccess) (hacc : acc ∈ expectedAccesses a) :
    (acc.write = false → ∀ p ∈ acc.addresses, Within a.src a.n p) ∧
    (acc.write = true → ∀ p ∈ acc.addresses, Within a.dst a.n p) := by
  unfold expectedAccesses at hacc
  by_cases hal : a.dst % 8 = 0 ∧ a.src % 8 = 0
  · simp [hal] at hacc
    rcases hacc with h32 | h8 | h1
    · exact loop32Accesses_within a.dst a.src a.n hfitD hfitS (a.n / 32) 0 (by omega) acc h32
    · exact loop8Accesses_within a.dst a.src a.n hfitD hfitS ((a.n % 32) / 8) (32 * (a.n / 32)) (by omega) acc h8
    · exact loop1Accesses_within a.dst a.src a.n hfitD hfitS (a.n % 8) (32 * (a.n / 32) + 8 * ((a.n % 32) / 8)) (by omega) acc h1
  · simp [hal] at hacc
    exact loop1Accesses_within a.dst a.src a.n hfitD hfitS a.n 0 (by omega) acc hacc

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees Models.Isa.riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      (project e fCpu evs).reads =
        (((expectedAccesses a).filter fun x => x.write == false).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e fCpu evs).writes =
        (((expectedAccesses a).filter fun x => x.write == true).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e fCpu evs).calls = [] ∧
      (project e fCpu evs).steps = stepBound m a := by
  have ⟨hfitD, hfitS, hord⟩ := hent
  have hText : e.textBytes = bytes0.size := hfix.1
  have himg : ∀ p, Within e.base.toNat 92 p → e.canRead p 1 = true := by
    simpa [hfix.2.2.2.2.2.1, bytes0_size] using hadm.imageRead
  have hwinOf : ∀ p, e.canRead p 1 = true → RAMWindow p 1 := hfix.2.2.2.2.2.2.1
  have hload0 : Loaded e.base e.cpu := hfix.2.2.2.2.1 ▸ hadm.placed
  have hag0 : StateAgrees e.canRead e.sail e.cpu := hfix.2.2.1 ▸ hadm.view
  have hbd0 : ScalarBoard e.sail := by simpa [hfix.2.2.2.1] using hadm.board
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by
    simpa [hfix.2.1] using hadm.pc
  have ha0 : e.cpu.reg 10#5 = addr a.dst := hadm.argRegs 0 (by simp [argsList, Copy.argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.src := hadm.argRegs 1 (by simp [argsList, Copy.argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.n := hadm.argRegs 2 (by simp [argsList, Copy.argsList])
  have hkeep0 : regPreserved e.cpu e.cpu := fun _ _ _ _ _ _ _ _ _ => rfl
  -- 0. or a3, a0, a1 -> 4
  obtain ⟨m1, hstep0, hag1, hbd1⟩ := step_0 e.sail e.cpu e.base hag0 hbd0 hload0 himg hpc0
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu i_or := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hpc1 : s1.pc = e.base + BitVec.ofNat 64 4 := by
    rw [hs1_eq]; rw [cpuStep_or]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc0]
  have hmem1 : s1.mem = e.cpu.mem := by rw [hs1_eq]; rw [cpuStep_or]; rw [writeRegCpu_mem]; rfl
  have hload1 : Loaded e.base s1 := loaded_of_mem_eq hload0 hmem1
  have ha0_1 : s1.reg 10#5 = addr a.dst := by rw [hs1_eq]; rw [cpuStep_or]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0]
  have ha1_1 : s1.reg 11#5 = addr a.src := by rw [hs1_eq]; rw [cpuStep_or]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1]
  have ha2_1 : s1.reg 12#5 = addr a.n := by rw [hs1_eq]; rw [cpuStep_or]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2]
  have ha3_1 : s1.reg 13#5 = addr a.dst ||| addr a.src := by
    rw [hs1_eq]; rw [cpuStep_or]
    have hwr : (writeRegCpu (cpuAdvance e.cpu 4) 13#5 (e.cpu.reg 10#5 ||| e.cpu.reg 11#5)).reg 13#5 =
        e.cpu.reg 10#5 ||| e.cpu.reg 11#5 := by simp [writeRegCpu, CPU.reg]
    rw [hwr, ha0, ha1]
  have hkeep1 : regPreserved e.cpu s1 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs1_eq]; rw [cpuStep_or]; rw [reg_writeRegCpu_ne h13, cpuAdvance_reg]
  -- 1. c.andi a3, 7 -> 6
  obtain ⟨m2, hstep1, hag2, hbd2⟩ := step_4 m1 s1 e.base hag1 hbd1 hload1 himg hpc1
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 i_andi := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hpc2 : s2.pc = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq]; rw [cpuStep_andi]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc1, BitVec.add_assoc]
  have hmem2 : s2.mem = e.cpu.mem := by rw [hs2_eq]; rw [cpuStep_andi]; rw [writeRegCpu_mem]; exact hmem1
  have hload2 : Loaded e.base s2 := loaded_of_mem_eq hload0 hmem2
  have ha0_2 : s2.reg 10#5 = addr a.dst := by rw [hs2_eq]; rw [cpuStep_andi]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_1]
  have ha1_2 : s2.reg 11#5 = addr a.src := by rw [hs2_eq]; rw [cpuStep_andi]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_1]
  have ha2_2 : s2.reg 12#5 = addr a.n := by rw [hs2_eq]; rw [cpuStep_andi]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_1]
  have ha3_2 : s2.reg 13#5 = (addr a.dst ||| addr a.src) &&& 7#64 := by
    rw [hs2_eq]; rw [cpuStep_andi]
    have hwr : (writeRegCpu (cpuAdvance s1 2) 13#5 (s1.reg 13#5 &&& 7#64)).reg 13#5 =
        s1.reg 13#5 &&& 7#64 := by simp [writeRegCpu, CPU.reg]
    rw [hwr, ha3_1]
  have hkeep2 : regPreserved e.cpu s2 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hs2_eq]; rw [cpuStep_andi]; rw [reg_writeRegCpu_ne h13, cpuAdvance_reg]; exact hkeep1 r h10 h11 h12 h13 h14 h15 h16 h17
  -- 2. c.bnez a3, +64 -> 8 or 70
  obtain ⟨m3, hstep2, hag3, hbd3⟩ := step_6 m2 s2 e.base hag2 hbd2 hload2 himg hpc2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 i_bnez := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hmem3 : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_bnez]; exact hmem2
  have hload3 : Loaded e.base s3 := loaded_of_mem_eq hload0 hmem3
  have hreg3 : ∀ r, s3.reg r = s2.reg r := fun _ => by rw [hs3_eq]; rw [cpuStep_bnez]; rfl
  have ha0_3 : s3.reg 10#5 = addr a.dst := (hreg3 _).trans ha0_2
  have ha1_3 : s3.reg 11#5 = addr a.src := (hreg3 _).trans ha1_2
  have ha2_3 : s3.reg 12#5 = addr a.n := (hreg3 _).trans ha2_2
  have hkeep3 : regPreserved e.cpu s3 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
    rw [hreg3]; exact hkeep2 r h10 h11 h12 h13 h14 h15 h16 h17
  have hdst_lt : a.dst < 2 ^ 64 := hadm.argFit a.dst (by simp [argsList, Copy.argsList])
  have hsrc_lt : a.src < 2 ^ 64 := hadm.argFit a.src (by simp [argsList, Copy.argsList])
  have hif := or_and7_eq_zero_iff hdst_lt hsrc_lt
  have hcommon : ∀ (fSail : SailMachine) (fCpu : CPU) (evs : List Event),
      SailWalk e.canRead e.sail e.cpu fSail fCpu evs →
      fCpu.pc = e.cpu.reg 1#5 →
      regPreserved e.cpu fCpu →
      (∀ j < a.n, fCpu.mem (addr (a.dst + j)) = m (addr (a.src + j))) →
      (∀ p, ¬Within a.dst a.n p → fCpu.mem p = m p) →
      evs.flatMap Event.accesses = expectedAccesses a →
      (∀ ev ∈ evs, ev.target = none) →
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5) →
      evs.length = stepBound m a →
      ∃ fSail' fCpu' evs', SailWalk e.canRead e.sail e.cpu fSail' fCpu' evs' ∧
        spec.Guarantees Models.Isa.riscv64 stepBound (stack e) m a (project e fCpu' evs') ∧
        Returned e ⟨fSail', fCpu'⟩ ∧
        (project e fCpu' evs').reads =
          (((expectedAccesses a).filter fun x => x.write == false).flatMap DataAccess.addresses).filter
            (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
        (project e fCpu' evs').writes =
          (((expectedAccesses a).filter fun x => x.write == true).flatMap DataAccess.addresses).filter
            (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
        (project e fCpu' evs').calls = [] ∧
        (project e fCpu' evs').steps = stepBound m a := by
    intro fSail fCpu evs hwalk hpc_f hkeep_f hcop_f hrest_f hacc_f htgt_f hsp_f hlen_f
    have hreads_eq : (project e fCpu evs).reads =
        (((expectedAccesses a).filter fun x => x.write == false).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
      dsimp only [project, dataBytes]; rw [hacc_f]
    have hwrites_eq : (project e fCpu evs).writes =
        (((expectedAccesses a).filter fun x => x.write == true).flatMap DataAccess.addresses).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
      dsimp only [project, dataBytes]; rw [hacc_f]
    have hcalls_nil : (project e fCpu evs).calls = [] := by
      dsimp only [project, calls]
      rw [List.filterMap_eq_nil_iff]
      intro ev hev; rw [htgt_f ev hev]; rfl
    have hstack0 : (project e fCpu evs).stack = 0 := by
      dsimp only [project]; exact stackUse_eq_zero_of_sp e evs hsp_f
    have hpres_ne : ∀ r ∈ lp64dPreservedRegs,
        BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
        BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 ∧
        BitVec.ofNat 5 r ≠ 16#5 ∧ BitVec.ofNat 5 r ≠ 17#5 := by decide
    have hret : Returned e ⟨fSail, fCpu⟩ :=
      ⟨hpc_f, fun r hr =>
        let ⟨h10, h11, h12, h13, h14, h15, h16, h17⟩ := hpres_ne r hr
        hkeep_f _ h10 h11 h12 h13 h14 h15 h16 h17⟩
    refine ⟨fSail, fCpu, evs, hwalk, ?_, hret, hreads_eq, hwrites_eq, hcalls_nil, by dsimp [project]; exact hlen_f⟩
    refine
      { result := (holdsBytes_bytesAt_iff m fCpu.mem a.dst a.src a.n).mpr (fun i hi => hcop_f i hi)
        writes := fun p hp => by
          rw [hwrites_eq, List.mem_filter] at hp
          rcases List.mem_flatMap.mp hp.1 with ⟨acc, hacc, hpa⟩
          rw [List.mem_filter] at hacc
          exact Or.inl ((expectedAccesses_within a hfitD hfitS acc hacc.1).2 (by simpa using hacc.2) p hpa)
        reads := fun p hp => by
          rw [hreads_eq, List.mem_filter] at hp
          rcases List.mem_flatMap.mp hp.1 with ⟨acc, hacc, hpa⟩
          rw [List.mem_filter] at hacc
          exact Or.inl ((expectedAccesses_within a hfitD hfitS acc hacc.1).1 (by simpa using hacc.2) p hpa)
        unchanged := fun p hnw _ _ => by
          dsimp only [project]
          rw [hrest_f p hnw]
        rollback := fun _ _ hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls_nil] at hc; cases hc
        stack := by rw [hstack0]; exact Nat.zero_le _
        steps := by dsimp [project]; exact Nat.le_of_eq hlen_f
        effects := rfl }
  by_cases hal : a.dst % 8 = 0 ∧ a.src % 8 = 0
  · have hzero : s2.reg 13#5 = 0#64 := by rw [ha3_2]; exact hif.mpr hal
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs3_eq]; rw [cpuStep_bnez]; simp [hzero, hpc2, BitVec.add_assoc]
    -- 3. addi a3, zero, 32 -> 12
    obtain ⟨m4, hstep3, hag4, hbd4⟩ := step_8 m3 s3 e.base hag3 hbd3 hload3 himg hpc3
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 i_li32 := ⟨_, rfl⟩
    rw [← hs4_eq] at hag4
    have hpc4 : s4.pc = e.base + BitVec.ofNat 64 12 := by
      rw [hs4_eq]; rw [cpuStep_li32]; rw [writeRegCpu_pc]; simp [cpuAdvance, hpc3, BitVec.add_assoc]
    have hmem4 : s4.mem = e.cpu.mem := by rw [hs4_eq]; rw [cpuStep_li32]; rw [writeRegCpu_mem]; exact hmem3
    have hload4 : Loaded e.base s4 := loaded_of_mem_eq hload0 hmem4
    have ha0_4 : s4.reg 10#5 = addr (a.dst + 0) := by
      rw [hs4_eq]; rw [cpuStep_li32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha0_3, Nat.add_zero]
    have ha1_4 : s4.reg 11#5 = addr (a.src + 0) := by
      rw [hs4_eq]; rw [cpuStep_li32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha1_3, Nat.add_zero]
    have ha2_4 : s4.reg 12#5 = BitVec.ofNat 64 (32 * (a.n / 32) + 8 * ((a.n % 32) / 8) + (a.n % 8)) := by
      rw [hs4_eq]; rw [cpuStep_li32]; rw [reg_writeRegCpu_ne (by decide), cpuAdvance_reg, ha2_3]
      change addr a.n = _; unfold addr; congr 1; omega
    have ha3_4 : s4.reg 13#5 = 32#64 := by rw [hs4_eq]; rw [cpuStep_li32]; simp [writeRegCpu, CPU.reg]
    have hkeep4 : regPreserved e.cpu s4 := fun r h10 h11 h12 h13 h14 h15 h16 h17 => by
      rw [hs4_eq]; rw [cpuStep_li32]; rw [reg_writeRegCpu_ne h13, cpuAdvance_reg]; exact hkeep3 r h10 h11 h12 h13 h14 h15 h16 h17
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop32 e m a hText himg hload0 hwinOf hadm hent hal.1 hal.2
        (a.n / 32) ((a.n % 32) / 8) (a.n % 8) 0 m4 s4
        (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by decide)
        hag4 hbd4 hpc4 ha0_4 ha1_4 ha2_4 ha3_4 hload4
        (fun _ hj => by omega) (fun p _ => by rw [hmem4]; exact hadm.memory p) hkeep4
    let evsHead : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_or, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_andi, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bnez, none⟩,
       ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 i_li32, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu (evsHead ++ evsTail) :=
      .step (by decide) hstep0 hs1_eq hag1
        (.step (by decide) hstep1 hs2_eq hag2
          (.step (by decide) hstep2 hs3_eq hag3
            (.step (by decide) hstep3 hs4_eq hag4 hwalkTail)))
    apply hcommon fSail fCpu (evsHead ++ evsTail) hwalk hf_pc hf_keep hf_cop hf_rest
    · simp [evsHead, dataAccessesAt, htail_acc, expectedAccesses, hal]
    · intro ev hev
      simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | h2
      · rfl
      · rfl
      · rfl
      · rfl
      · exact htail_tgt ev h2
    · intro ev hev
      simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | h2
      · rfl
      · exact hkeep1 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkeep3 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact htail_sp ev h2
    · simp [evsHead, htail_len, stepBound, hal]
  · have hnz : s2.reg 13#5 ≠ 0#64 := by rw [ha3_2]; intro h; exact hal (hif.mp h)
    have hpc3 : s3.pc = e.base + BitVec.ofNat 64 70 := by
      rw [hs3_eq]; rw [cpuStep_bnez]; simp [hnz, hpc2, BitVec.add_assoc]
    obtain ⟨fSail, fCpu, evsTail, hwalkTail, hf_pc, hf_keep, hf_cop, hf_rest, htail_len,
        htail_acc, htail_tgt, htail_sp⟩ :=
      run_loop1 e m a hText himg hload0 hwinOf hadm hent a.n 0 m3 s3
        (by omega) hag3 hbd3 hpc3
        (by simpa using ha0_3) (by simpa using ha1_3) (by simpa using ha2_3) hload3
        (fun _ hj => by omega) (fun p _ => by rw [hmem3]; exact hadm.memory p) hkeep3
    let evsHead : List Event :=
      [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu i_or, none⟩,
       ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 i_andi, none⟩,
       ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 i_bnez, none⟩]
    have hwalk : SailWalk e.canRead e.sail e.cpu fSail fCpu (evsHead ++ evsTail) :=
      .step (by decide) hstep0 hs1_eq hag1
        (.step (by decide) hstep1 hs2_eq hag2
          (.step (by decide) hstep2 hs3_eq hag3 hwalkTail))
    apply hcommon fSail fCpu (evsHead ++ evsTail) hwalk hf_pc hf_keep hf_cop hf_rest
    · simp [evsHead, dataAccessesAt, htail_acc, expectedAccesses, hal]
    · intro ev hev
      simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with (rfl | rfl | rfl) | h2
      · rfl
      · rfl
      · rfl
      · exact htail_tgt ev h2
    · intro ev hev
      simp only [evsHead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hev
      rcases hev with (rfl | rfl | rfl) | h2
      · rfl
      · exact hkeep1 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hkeep2 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact htail_sp ev h2
    · simp [evsHead, htail_len, stepBound, hal]

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.2]; exact hwalk
  · intro f' run' ⟨evs', hw', hproj⟩
    dsimp only [machine, Contract.machine] at f' hw' hproj ⊢
    rw [hfix.2.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    rw [hproj]
    refine ⟨?_, ?_⟩
    · simpa [hcpu] using hguar
    · obtain ⟨fs', fc'⟩ := f'
      dsimp at hcpu
      subst hcpu
      exact hret

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _hnonsec ⟨evs₁, hw₁, hproj₁⟩ ⟨evs₂, hw₂, hproj₂⟩
  dsimp only [machine, Contract.machine] at e₁ e₂ f₁ f₂ hfix1 hadm1 hfix2 hadm2 hpub hw₁ hproj₁ hw₂ hproj₂ ⊢
  obtain ⟨fSail₁, fCpu₁, evs₁', hwalk₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨fSail₂, fCpu₂, evs₂', hwalk₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rw [hfix1.2.2.2.2.2.2.2] at hw₁
  rw [hfix2.2.2.2.2.2.2.2] at hw₂
  obtain ⟨rfl, hcpu₁, rfl⟩ := SailWalk.unique hw₁ hwalk₁
  obtain ⟨rfl, hcpu₂, rfl⟩ := SailWalk.unique hw₂ hwalk₂
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p
    dsimp only [stack]
    rw [hpub.2.2.2.2.2.2.1, hpub.2.2.2.1]
  have himg_eq : ∀ p, image e₁ p ↔ image e₂ p := by
    intro p
    dsimp only [image]
    rw [hpub.1, hpub.2.1]
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcpu₁, hreads₁, hcpu₂, hreads₂]
    apply List.filter_congr
    intro p _
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  · rw [hcpu₁, hwrites₁, hcpu₂, hwrites₂]
    apply List.filter_congr
    intro p _
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  · rw [hcpu₁, hcalls₁, hcpu₂, hcalls₂]
  · rfl
  · rw [hcpu₁, hsteps₁, hcpu₂, hsteps₂]; rfl

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x80040000#64
private def nvRa : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80010000, 0x80020000, 0⟩

private def nvMem : Lantern.Reference.Memory := fun p =>
  if (p - nvBase).toNat < bytes0.size then linkedByte (p - nvBase).toNat else 0#8

private def nvRegs : Reg → Addr := fun r =>
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.dst
  else if r = 11#5 then addr nvArgs.src
  else if r = 12#5 then addr nvArgs.n
  else 0#64

private def nvCpu : CPU := { pc := nvBase, regs := nvRegs, mem := nvMem }

private def nvAddrs : List Nat :=
  (List.range 92).map (0x80000000 + ·)

private def nvMemMap : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvMemMap

private def nvCanRead : Addr → Nat → Bool := fun a n =>
  decide (0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x8000005c)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvMemMap
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvMemMap
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by decide
  have hram : RAMAgrees nvCanRead nvCpu.mem nvSail := by
    intro p hp
    have hp' : 0x80000000 ≤ p.toNat ∧ p.toNat ≤ 0x8000005b := by
      simpa [nvCanRead] using hp
    have hmem_in : p.toNat ∈ nvAddrs := by
      simp only [nvAddrs, List.mem_map, List.mem_range]
      exact ⟨p.toNat - 0x80000000, by omega, by omega⟩
    have hkv : (p.toNat, nvMem p) ∈ nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem_in, by simp⟩
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmap : nvSail.mem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap]
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  let e : Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := Board nvBase nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat (bytes0.size + 2) p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanRead
      execRun := SailWalk nvCanRead }
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨by decide, by decide, fun i hi => ?_⟩
    have hlt : i < 2 ^ 64 := by rw [bytes0_size] at hi; omega
    have hsub : ((nvBase + BitVec.ofNat 64 i) - nvBase).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    simp only [nvCpu, nvMem, hsub, hi, ite_true]
  refine ⟨e, nvMem, nvArgs,
    ⟨by unfold Fits nvArgs; decide, by unfold Fits nvArgs; decide, by unfold Apart nvArgs; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun a ha => by
      have ha' : 0x80000000 ≤ a.toNat ∧ a.toNat ≤ 0x8000005b := by simpa [e, nvCanRead] using ha
      exact ⟨by omega, by omega⟩, rfl⟩,
    { board := hboard
      view := ⟨hregs, hram⟩
      placed := hplaced
      imageRead := fun p ⟨h1, h2⟩ => by
        rw [bytes0_size] at h2
        have hb0 : nvBase.toNat = 0x80000000 := rfl
        rw [hb0] at h1 h2
        exact decide_eq_true ⟨h1, by omega⟩
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, Copy.argsList] at hi; omega
      argFit := fun x hx => by
        unfold argsList Copy.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [stack, e] at hp
        have hsp0 : (nvCpu.reg 2).toNat = 0x80040000 := rfl
        rw [hsp0] at hp; omega
      dataApart := fun p hp => by
        dsimp only [spec, Copy.spec, writable, Within, nvArgs] at hp
        omega
      stackPerm := fun p hp => by
        simp only [stack, e] at hp
        have hsp0 : (nvCpu.reg 2).toNat = 0x80040000 := rfl
        rw [hsp0] at hp; omega
      readPerm := fun p ⟨h1, h2⟩ => by
        dsimp only [spec, Copy.spec, readable, Within, nvArgs] at h1 h2
        omega
      writePerm := fun p ⟨h1, h2⟩ => by
        dsimp only [spec, Copy.spec, writable, Within, nvArgs] at h1 h2
        omega }⟩

end Lantern.RISCV64.lantern_copy
end
