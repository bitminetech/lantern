import LanternProofs.NodeSize.Arithmetic
import LanternModels.RISCV64.lantern_node_sizeImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000

theorem bodySize : bytes0.size = 542 := by decide

def branchSites : List Nat :=
  [8, 28, 44, 64, 74, 92, 102, 120, 130, 148, 158, 176, 186, 204, 214, 232, 242, 260, 270, 288, 298, 316, 326, 344, 354, 372, 382, 396, 408, 422, 434, 444, 456, 464, 472, 490, 500, 510, 526]

abbrev failureOffset : Nat := 0x21a

theorem relocationTargets :
    relocations0 = branchSites.map (fun off => ⟨off, ".local+0x21a", "R_RISCV_BRANCH"⟩) := by decide

/-- Local B-type relocations only. The relocation target and instruction bytes
are invariant under translation of the body. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < bytes0.size then bytes0[i].toBitVec else 0
  match branchSites.find? (fun off => off ≤ i && i < off + 4) with
  | none => raw
  | some off =>
    let d := failureOffset - off
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw

abbrev imm (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))
abbrev alu (rd rs1 rs2 : Reg) (op : rop) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev shift (rd rs : Reg) (v : BitVec 6) (op : sop) : instruction :=
  .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, op))
abbrev br (rs1 rs2 : Reg) (v : BitVec 13) (op : bop) : instruction :=
  .Make_instruction_B (.BTYPE (v, .Regidx rs2, .Regidx rs1, op))
abbrev loadRoom (rd : Reg) (disp : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (disp, .Regidx 10, .Regidx rd, false, 8))
abbrev storeSize : instruction := .Make_instruction_S (.STORE (0, .Regidx 5, .Regidx 11, 8))
abbrev mulOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev mulhuOp : mul_op := { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
abbrev multiply (rd rs1 rs2 : Reg) (op : mul_op) : instruction :=
  .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev cLi (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_LI (v, .Regidx rd))
abbrev cSll (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_SLLI (v, .Regidx rd))
abbrev cAdd (rd rs : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs))
abbrev cMv (rd rs : Reg) : instruction := .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs))
abbrev cLui (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_LUI (v, .Regidx rd))
abbrev returnInst : instruction := .Make_instruction_C (.C_JR (.Regidx 1))

def instructions : List (Nat × instruction) :=
  [(0, loadRoom 5 40),
   (4, shift 6 5 32 .SRLI),
   (8, br 6 0 530 .BNE),
   (12, imm 5 5 95 .ADDI),
   (16, imm 6 5 (-8) .ANDI),
   (20, loadRoom 5 32),
   (24, multiply 7 5 6 mulhuOp),
   (28, br 7 0 510 .BNE),
   (32, multiply 28 5 6 mulOp),
   (36, loadRoom 5 144),
   (40, shift 6 5 32 .SRLI),
   (44, br 6 0 494 .BNE),
   (48, imm 5 5 39 .ADDI),
   (52, imm 6 5 (-8) .ANDI),
   (56, loadRoom 5 136),
   (60, multiply 7 5 6 mulhuOp),
   (64, br 7 0 474 .BNE),
   (68, multiply 5 5 6 mulOp),
   (72, cAdd 5 28),
   (74, br 5 28 464 .BLTU),
   (78, cMv 28 5),
   (80, loadRoom 5 0),
   (84, imm 6 0 248 .ADDI),
   (88, multiply 7 5 6 mulhuOp),
   (92, br 7 0 446 .BNE),
   (96, multiply 5 5 6 mulOp),
   (100, cAdd 5 28),
   (102, br 5 28 436 .BLTU),
   (106, cMv 28 5),
   (108, loadRoom 5 8),
   (112, imm 6 0 48 .ADDI),
   (116, multiply 7 5 6 mulhuOp),
   (120, br 7 0 418 .BNE),
   (124, multiply 5 5 6 mulOp),
   (128, cAdd 5 28),
   (130, br 5 28 408 .BLTU),
   (134, cMv 28 5),
   (136, loadRoom 5 16),
   (140, imm 6 0 96 .ADDI),
   (144, multiply 7 5 6 mulhuOp),
   (148, br 7 0 390 .BNE),
   (152, multiply 5 5 6 mulOp),
   (156, cAdd 5 28),
   (158, br 5 28 380 .BLTU),
   (162, cMv 28 5),
   (164, loadRoom 5 24),
   (168, imm 6 0 240 .ADDI),
   (172, multiply 7 5 6 mulhuOp),
   (176, br 7 0 362 .BNE),
   (180, multiply 5 5 6 mulOp),
   (184, cAdd 5 28),
   (186, br 5 28 352 .BLTU),
   (190, cMv 28 5),
   (192, loadRoom 5 56),
   (196, imm 6 0 96 .ADDI),
   (200, multiply 7 5 6 mulhuOp),
   (204, br 7 0 334 .BNE),
   (208, multiply 5 5 6 mulOp),
   (212, cAdd 5 28),
   (214, br 5 28 324 .BLTU),
   (218, cMv 28 5),
   (220, loadRoom 5 64),
   (224, imm 6 0 72 .ADDI),
   (228, multiply 7 5 6 mulhuOp),
   (232, br 7 0 306 .BNE),
   (236, multiply 5 5 6 mulOp),
   (240, cAdd 5 28),
   (242, br 5 28 296 .BLTU),
   (246, cMv 28 5),
   (248, loadRoom 5 96),
   (252, imm 6 0 720 .ADDI),
   (256, multiply 7 5 6 mulhuOp),
   (260, br 7 0 278 .BNE),
   (264, multiply 5 5 6 mulOp),
   (268, cAdd 5 28),
   (270, br 5 28 268 .BLTU),
   (274, cMv 28 5),
   (276, loadRoom 5 104),
   (280, imm 6 0 96 .ADDI),
   (284, multiply 7 5 6 mulhuOp),
   (288, br 7 0 250 .BNE),
   (292, multiply 5 5 6 mulOp),
   (296, cAdd 5 28),
   (298, br 5 28 240 .BLTU),
   (302, cMv 28 5),
   (304, loadRoom 5 112),
   (308, imm 6 0 136 .ADDI),
   (312, multiply 7 5 6 mulhuOp),
   (316, br 7 0 222 .BNE),
   (320, multiply 5 5 6 mulOp),
   (324, cAdd 5 28),
   (326, br 5 28 212 .BLTU),
   (330, cMv 28 5),
   (332, loadRoom 5 120),
   (336, imm 6 0 88 .ADDI),
   (340, multiply 7 5 6 mulhuOp),
   (344, br 7 0 194 .BNE),
   (348, multiply 5 5 6 mulOp),
   (352, cAdd 5 28),
   (354, br 5 28 184 .BLTU),
   (358, cMv 28 5),
   (360, loadRoom 5 128),
   (364, imm 6 0 280 .ADDI),
   (368, multiply 7 5 6 mulhuOp),
   (372, br 7 0 166 .BNE),
   (376, multiply 5 5 6 mulOp),
   (380, cAdd 5 28),
   (382, br 5 28 156 .BLTU),
   (386, cMv 28 5),
   (388, loadRoom 5 48),
   (392, imm 6 5 31 .ADDI),
   (396, br 6 5 142 .BLTU),
   (400, imm 6 6 (-8) .ANDI),
   (404, alu 5 28 6 .ADD),
   (408, br 5 28 130 .BLTU),
   (412, cMv 28 5),
   (414, loadRoom 5 72),
   (418, imm 6 5 31 .ADDI),
   (422, br 6 5 116 .BLTU),
   (426, imm 6 6 (-8) .ANDI),
   (430, alu 5 28 6 .ADD),
   (434, br 5 28 104 .BLTU),
   (438, cMv 28 5),
   (440, loadRoom 5 88),
   (444, br 5 0 94 .BEQ),
   (448, imm 6 5 (-1) .ADDI),
   (452, alu 6 6 5 .AND),
   (456, br 6 0 82 .BNE),
   (460, shift 6 5 61 .SRLI),
   (464, br 6 0 74 .BNE),
   (468, cSll 5 3),
   (470, cAdd 5 28),
   (472, br 5 28 66 .BLTU),
   (476, cMv 28 5),
   (478, loadRoom 5 80),
   (482, imm 6 0 104 .ADDI),
   (486, multiply 7 5 6 mulhuOp),
   (490, br 7 0 48 .BNE),
   (494, multiply 5 5 6 mulOp),
   (498, cAdd 5 28),
   (500, br 5 28 38 .BLTU),
   (504, cMv 28 5),
   (506, imm 5 28 64 .ADDI),
   (510, br 5 28 28 .BLTU),
   (514, cMv 28 5),
   (516, cLui 6 2),
   (518, imm 6 6 (-1920) .ADDI),
   (522, alu 5 28 6 .ADD),
   (526, br 5 28 12 .BLTU),
   (530, storeSize),
   (534, cLi 10 0),
   (536, returnInst),
   (538, cLi 10 4),
   (540, returnInst)]

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + v.signExtend 64)
  | .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& v.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .AND)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs >>> v.toNat)
  | .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs <<< v.toNat)
  | .Make_instruction_L (.LOAD (v, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + v.signExtend 64))
  | .Make_instruction_S (.STORE (v, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + v.signExtend 64) (s.reg rs) }
  | .Make_instruction_B (.BTYPE (v, .Regidx rs2, .Regidx rs1, op)) =>
      if (match op with
          | .BEQ => decide (s.reg rs1 = s.reg rs2)
          | .BNE => decide (s.reg rs1 ≠ s.reg rs2)
          | .BLTU => decide ((s.reg rs1).toNat < (s.reg rs2).toNat)
          | _ => false) then { s with pc := s.pc + v.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) =>
      cpuPut (cpuAdvance s 4) rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg rs1) (s.reg rs2) op.result_part)
  | .Make_instruction_C (.C_LI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (v.signExtend 64)
  | .Make_instruction_C (.C_LUI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((v.signExtend 64) <<< (12 : Nat))
  | .Make_instruction_C (.C_SLLI (v, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd <<< v.toNat)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs)
  | .Make_instruction_C (.C_JR (.Regidx rs)) =>
      { s with pc := s.reg rs &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (v, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + v.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (v, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + v.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := instructions.length

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 542, m (b + addr j) = linkedByte j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 544
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded b m
  mapped : ∀ q, Within b.toNat 544 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = none ∧ v.imageIdx = 0
  size : e.textBytes = 542
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 542 q → e.canRead q 1 = true)
  dataRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

end Lantern.Proofs.RISCV64.lantern_node_size
