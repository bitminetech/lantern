import LanternReference.MetricsObserve
import LanternModels.RISCV64.lantern_metrics_observeImage
import LanternProofs.RISCV64.SailDataHelpers
import LanternProofs.MetricsObserve.Linked

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_metrics_observe
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.MetricsObserve.Linked

set_option maxRecDepth 4096

structure Relocated where
  descriptorUpper : BitVec 20
  descriptorLower : BitVec 12
  limitsUpper : BitVec 20
  limitsLower : BitVec 12

def descriptorHi (p : Relocated) : BitVec 32 := p.descriptorUpper ++ 0x297#12
def descriptorLo (p : Relocated) : BitVec 32 := p.descriptorLower ++ 0x28293#20
def limitsHi (p : Relocated) : BitVec 32 := p.limitsUpper ++ 0xe17#12
def limitsLo (p : Relocated) : BitVec 32 := p.limitsLower ++ 0xe0e13#20

/-- Linked text differs from the extracted object only at these relocation fields. -/
def linkedByte (p : Relocated) (i : Nat) : BitVec 8 :=
  match i with
  | 24 => (descriptorHi p).extractLsb' 0 8
  | 25 => (descriptorHi p).extractLsb' 8 8
  | 26 => (descriptorHi p).extractLsb' 16 8
  | 27 => (descriptorHi p).extractLsb' 24 8
  | 28 => (descriptorLo p).extractLsb' 0 8
  | 29 => (descriptorLo p).extractLsb' 8 8
  | 30 => (descriptorLo p).extractLsb' 16 8
  | 31 => (descriptorLo p).extractLsb' 24 8
  | 46 => (limitsHi p).extractLsb' 0 8
  | 47 => (limitsHi p).extractLsb' 8 8
  | 48 => (limitsHi p).extractLsb' 16 8
  | 49 => (limitsHi p).extractLsb' 24 8
  | 50 => (limitsLo p).extractLsb' 0 8
  | 51 => (limitsLo p).extractLsb' 8 8
  | 52 => (limitsLo p).extractLsb' 16 8
  | 53 => (limitsLo p).extractLsb' 24 8
  | 60 => 0x63#8
  | 61 => 0xf9#8
  | 62 => 0x6e#8
  | 63 => 0x00#8
  | 68 => 0x63#8
  | 69 => 0x75#8
  | 70 => 0xcf#8
  | 71 => 0x00#8
  | 76 => 0xc5#8
  | 77 => 0xbf#8
  | j => bytes0.data[j]!.toBitVec

def linkedBytes (p : Relocated) : Array UInt8 :=
  Array.ofFn (fun j : Fin 96 => ⟨linkedByte p j.val⟩)

theorem linkedSize (p : Relocated) : (linkedBytes p).size = 96 := Array.size_ofFn

abbrev cLd (base dst : BitVec 3) : instruction :=
  .Make_instruction_C (.C_LD (0, .Cregidx base, .Cregidx dst))
abbrev cAdd (rd rs : Reg) : instruction := .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs))
abbrev cAddi (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_ADDI (v, .Regidx rd))
abbrev cShift (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_SLLI (v, .Regidx rd))
abbrev cClear (rd : Reg) : instruction := .Make_instruction_C (.C_LI (0, .Regidx rd))
abbrev cJump (disp : BitVec 11) : instruction := .Make_instruction_C (.C_J disp)
abbrev retInst : instruction := .Make_instruction_C (.C_JR (.Regidx 1))
abbrev addi (rd src : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx src, .Regidx rd, .ADDI))
abbrev auipc (rd : Reg) (v : BitVec 20) : instruction :=
  .Make_instruction_U (.UTYPE (v, .Regidx rd, .AUIPC))
abbrev shift (rd src : Reg) (v : BitVec 6) : instruction :=
  .Make_instruction_S (.SHIFTIOP (v, .Regidx src, .Regidx rd, .SLLI))
abbrev bgeu (x y : Reg) (v : BitVec 13) : instruction :=
  .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU))
abbrev ld (rd base : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (v, .Regidx base, .Regidx rd, false, 8))
abbrev lwu (rd base : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (v, .Regidx base, .Regidx rd, true, 4))
abbrev sd (src base : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (v, .Regidx src, .Regidx base, 8))

def instructions (p : Relocated) : List (Nat × instruction) :=
  [(0, cLd 3 3), (2, cLd 4 4), (4, ld 5 10 0), (8, cAddi 5 1), (10, sd 5 10 0),
    (14, ld 5 10 8), (18, cAdd 5 12), (20, sd 5 10 8),
    (24, auipc 5 p.descriptorUpper), (28, addi 5 5 p.descriptorLower), (32, shift 6 11 4), (36, cAdd 5 6),
    (38, lwu 6 5 0), (42, lwu 7 5 8), (46, auipc 28 p.limitsUpper), (50, addi 28 28 p.limitsLower),
    (54, cShift 7 4), (56, cAdd 28 7), (58, cClear 29),
    (60, bgeu 29 6 18), (64, ld 30 28 0), (68, bgeu 30 12 10), (72, cAddi 28 16),
    (74, cAddi 29 1), (76, cJump (-8)), (78, cShift 29 3), (80, cAdd 29 10),
    (82, ld 30 29 16), (86, cAddi 30 1), (88, sd 30 29 16), (92, cClear 10), (94, retInst)]

def path (p : Relocated) (m : Memory) (a : Args) : List (Nat × instruction) :=
  let ids := instructions p
  let k := chosen m a
  ids.take 19 ++ (List.replicate k ((ids.drop 19).take 6)).flatten ++
    (ids.drop 19).take (if k = a.boundSet.count then 1 else 3) ++ ids.drop 25

private def cReg (i : BitVec 3) : Reg := addr (8 + i.toNat) |>.truncate 5

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (imm, .Cregidx src, .Cregidx dst)) =>
      cpuPut (cpuAdvance s 2) (cReg dst) (read64Mem s.mem (s.reg (cReg src) + addr (8 * imm.toNat)))
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx src)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg src)
  | .Make_instruction_C (.C_SLLI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd <<< imm.toNat)
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_J imm) =>
      {s with pc := s.pc + ((imm ++ 0#1).signExtend 64)}
  | .Make_instruction_C (.C_JR (.Regidx r)) =>
      {s with pc := s.reg r &&& ~~~(1#64)}
  | .Make_instruction_I (.ITYPE (imm, .Regidx src, .Regidx dst, .ADDI)) =>
      cpuPut (cpuAdvance s 4) dst (s.reg src + imm.signExtend 64)
  | .Make_instruction_U (.UTYPE (imm, .Regidx dst, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) dst (s.pc + ((imm ++ 0#12).signExtend 64))
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, .SLLI)) =>
      cpuPut (cpuAdvance s 4) dst (s.reg src <<< imm.toNat)
  | .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, false, 8)) =>
      cpuPut (cpuAdvance s 4) dst (read64Mem s.mem (s.reg src + imm.signExtend 64))
  | .Make_instruction_L (.LOAD (imm, .Regidx src, .Regidx dst, true, 4)) =>
      cpuPut (cpuAdvance s 4) dst ((read32Mem s.mem (s.reg src + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)) =>
      {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg src)}
  | .Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BGEU)) =>
      if (s.reg y).toNat ≤ (s.reg x).toNat then {s with pc := s.pc + imm.signExtend 64}
      else cpuAdvance s 4
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (imm, .Cregidx src, _)) =>
      [⟨false, s.reg (cReg src) + addr (8 * imm.toNat), 8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx src, _, _, bytes)) =>
      [⟨false, s.reg src + imm.signExtend 64, bytes⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx src, bytes)) =>
      [⟨true, s.reg src + imm.signExtend 64, bytes⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

structure Match (e : Env) (a : Args) (p : Relocated) : Prop where
  variant : ∃ v ∈ variants, v.preset = a.preset ∧ v.fork = none ∧ v.imageIdx = 0
  offset : e.entryOffset = 0
  size : e.textBytes = 96
  placement : RAMWindow e.base 96
  aligned : e.base.toNat % 4 = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 96 q → e.canRead q 1 = true)
  dataRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  descriptorTarget : rvAddress (e.base + 24) (descriptorHi p) (descriptorLo p) = addr a.descriptors
  limitsTarget : rvAddress (e.base + 46) (limitsHi p) (limitsLo p) = addr a.limits
  load : ∀ i < 96, e.cpu.mem (e.base + addr i) = linkedByte p i
  readOnlyTables : ∀ q, Within a.descriptors descriptorBytes q ∨ Within a.limits limitsBytes q →
    e.canWrite q 1 = false
  walk : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  (∃ p, Match e a p) ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_m : Memory) (_a : Args) : Nat := 19 + 6 * 11 + 3 + 7

theorem pathLength (p : Relocated) (m : Memory) (a : Args) :
    (path p m a).length ≤ stepBound m a := by
  have hn : chosen m a ≤ 11 := Nat.le_trans (bucket_le_length _ _) (by cases a.boundSet <;> decide)
  have hrep (n : Nat) : ((List.replicate n ((instructions p).drop 19 |>.take 6)).flatten).length = 6 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      change 6 + 6 * n = 6 * (n + 1)
      omega
  unfold path stepBound
  rw [List.length_append, List.length_append, List.length_append, hrep]
  by_cases h : chosen m a = a.boundSet.count
  · rw [ite_eq_left h]
    change 19 + 6 * chosen m a + 1 + 7 ≤ 19 + 6 * 11 + 3 + 7
    omega
  · rw [ite_eq_right h]
    change 19 + 6 * chosen m a + 3 + 7 ≤ 19 + 6 * 11 + 3 + 7
    omega

end Lantern.Proofs.RISCV64.lantern_metrics_observe
