import LanternReference.ApiBuilderStatus
import LanternModels.RISCV64.lantern_api_builder_statusImage
import LanternProofs.RISCV64.SailDataHelpers

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_api_builder_status

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_api_builder_status
open Lantern.Reference Lantern.Reference.ApiBuilderStatus
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev load (rd rs : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8))
abbrev itype (op : iop) (rd rs : Reg) (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, op))
abbrev rtype (op : rop) (rd rs1 rs2 : Reg) : instruction :=
  .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op))
abbrev slli (rd rs : Reg) (imm : BitVec 6) : instruction :=
  .Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, .SLLI))
abbrev withdraw : instruction := load 5 10 88
abbrev deposit : instruction := load 6 10 80
abbrev finalized : instruction := load 7 11 0
abbrev markExited : instruction := itype .SLTIU 5 5 0xfff
abbrev markEarlier : instruction := rtype .SLTU 6 6 7
abbrev activeMask : instruction := itype .ADDI 7 5 0xfff
abbrev keepActive : instruction := rtype .AND 6 6 7
abbrev shiftExited : instruction := slli 5 5 1
abbrev classify : instruction := rtype .OR 6 6 5
abbrev publish : instruction := .Make_instruction_S (.STORE (0, .Regidx 6, .Regidx 12, 8))
abbrev success : instruction := itype .ADDI 10 0 0
abbrev returnInst : instruction := .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0))

def instrs : Array instruction := #[withdraw, deposit, finalized, markExited, markEarlier, activeMask,
  keepActive, shiftExited, classify, publish, success, returnInst]

def words : Array (BitVec 32) := #[
  0x05853283, 0x05053303, 0x0005b383, 0xfff2b293, 0x00733333, 0xfff28393,
  0x00737333, 0x00129293, 0x00536333, 0x00663023, 0x00000513, 0x00008067]

def linkedByte (j : Nat) : BitVec 8 := bytes0[j]!.toBitVec

theorem wordEncoding (i : Fin 12) : wordAt linkedByte (4 * i.val) = words[i.val]! := by
  decide +revert

theorem notCompressed (i : Fin 12) : isRVC (halfAt linkedByte (4 * i.val)) = false := by
  decide +revert

private theorem decode0 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05853283#32).run m = .ok withdraw m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode1 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x05053303#32).run m = .ok deposit m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode2 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x0005b383#32).run m = .ok finalized m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode3 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfff2b293#32).run m = .ok markExited m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode4 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00733333#32).run m = .ok markEarlier m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode5 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0xfff28393#32).run m = .ok activeMask m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode6 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00737333#32).run m = .ok keepActive m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode7 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00129293#32).run m = .ok shiftExited m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode8 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00536333#32).run m = .ok classify m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode9 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00663023#32).run m = .ok publish m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode10 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00000513#32).run m = .ok success m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

private theorem decode11 (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x00008067#32).run m = .ok returnInst m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_pause_ok,
    run_zicfilp_off m b.bare, run_encdec_reg_ok, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_map, run_andM, run_orM, ite_false, ite_true] <;> rfl

theorem decodeWords (i : Fin 12) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode words[i.val]!).run m = .ok instrs[i.val]! m := by
  obtain ⟨k, hk⟩ := i
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decode0 m b
  · exact decode1 m b
  · exact decode2 m b
  · exact decode3 m b
  · exact decode4 m b
  · exact decode5 m b
  · exact decode6 m b
  · exact decode7 m b
  · exact decode8 m b
  · exact decode9 m b
  · exact decode10 m b
  · exact decode11 m b

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs).toNat < (imm.signExtend 64).toNat then 1 else 0)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SLTU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs1).toNat < (s.reg rs2).toNat then 1 else 0)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .AND)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs <<< imm.toNat)
  | .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)) =>
      {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg src)}
  | .Make_instruction_J (.JALR (0, .Regidx rs, .Regidx 0)) =>
      {s with pc := s.reg rs &&& ~~~(1#64)}
  | _ => s

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, false, 8)) =>
      [⟨false, s.reg rs + imm.signExtend 64, 8⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 8)) =>
      [⟨true, s.reg base + imm.signExtend 64, 8⟩]
  | _ => []

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def BytesLoaded (b : Addr) (m : Memory) : Prop := ∀ j < 48, m (b + addr j) = linkedByte j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Memory) : Prop where
  window : RAMWindow b 48
  aligned : b.toNat % 2 = 0
  loaded : BytesLoaded b m
  mapped : ∀ q, Within b.toNat 48 q → canRead q 1 = true

structure Match (e : Env) : Prop where
  size : e.textBytes = 48
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 48 q → e.canRead q 1 = true)
  dataRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 12

end Lantern.Proofs.RISCV64.lantern_api_builder_status
