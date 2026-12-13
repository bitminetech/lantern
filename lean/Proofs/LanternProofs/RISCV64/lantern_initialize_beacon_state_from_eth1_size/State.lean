import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Decode

namespace Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GenesisSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg rs) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, op)) =>
      if (match op with
          | .BNE => decide (s.reg rs1 ≠ s.reg rs2)
          | .BLTU => decide ((s.reg rs1).toNat < (s.reg rs2).toNat)
          | _ => false) then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)) =>
      cpuPut (cpuAdvance s 4) rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg rs1) (s.reg rs2) op.result_part)
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs)) =>
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs)
  | .Make_instruction_C (.C_J imm) =>
      { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_JR (.Regidx rs)) =>
      { s with pc := s.reg rs &&& ~~~(1#64) }
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (imm, _)) =>
      [⟨false, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SDSP (imm, _)) =>
      [⟨true, s.reg 2#5 + (imm +++ 0#3).zeroExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def fetchBytes (p : Preset) : Nat := (bodySize p + 3) / 4 * 4

structure Placed (p : Preset) (canRead : Addr → Nat → Bool)
    (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b (fetchBytes p)
  aligned : b.toNat % 4 = 0
  loaded : ∀ j < bodySize p, m (b + addr j) = linkedByte p j
  mapped : ∀ q, Within b.toNat (fetchBytes p) q → canRead q 1 = true

structure Match (e : Env) (p : Preset) : Prop where
  variant : ∃ v ∈ Lantern.Models.RISCV64.lantern_initialize_beacon_state_from_eth1_size.variants,
    v.preset = p ∧ v.fork = some .phase0
  size : e.textBytes = fetchBytes p
  offset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (fetchBytes p) q → e.canRead q 1 = true)
  dataRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset ∧ Admissible (argsList a) 112 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 68

end Lantern.Proofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size
