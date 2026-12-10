import LanternReference.Xor
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_xorImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternProofs.RISCV64.SailDataHelpers

/-!
RISC-V (`RV64GC`, LP64D) formal equivalence, public-trace non-interference,
and non-vacuity proofs for `lantern_xor` (`phase0`..`gloas` × `mainnet`/`minimal`,
36 bytes / 18 compressed RVC instructions).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_xor

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_xor
open Lantern.Reference
open Lantern.Reference.Xor
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

abbrev spec := Lantern.Reference.Xor.spec

def argsList (a : Args) : List Nat := [a.bytes_1, a.bytes_2, a.out]

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 18

private theorem bytes0_size : bytes0.size = 36 := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  if h : i < bytes0.size then BitVec.ofNat 8 bytes0[i].toNat else 0#8

private abbrev inst_ld_a3 (u : BitVec 5) : instruction :=
  .Make_instruction_C (.C_LD (u, .Cregidx 2#3, .Cregidx 5#3))
private abbrev inst_ld_a4 (u : BitVec 5) : instruction :=
  .Make_instruction_C (.C_LD (u, .Cregidx 3#3, .Cregidx 6#3))
private abbrev inst_xor : instruction :=
  .Make_instruction_C (.C_XOR (.Cregidx 5#3, .Cregidx 6#3))
private abbrev inst_sd_a3 (u : BitVec 5) : instruction :=
  .Make_instruction_C (.C_SD (u, .Cregidx 4#3, .Cregidx 5#3))
private abbrev inst_li0 : instruction :=
  .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
private abbrev inst_jr : instruction :=
  .Make_instruction_C (.C_JR (.Regidx 1#5))

private def write64Mem (mem : Lantern.Reference.Memory) (a v : Addr) : Lantern.Reference.Memory :=
  fun p =>
    if p = a + 7#64 then v.extractLsb' 56 8
    else if p = a + 6#64 then v.extractLsb' 48 8
    else if p = a + 5#64 then v.extractLsb' 40 8
    else if p = a + 4#64 then v.extractLsb' 32 8
    else if p = a + 3#64 then v.extractLsb' 24 8
    else if p = a + 2#64 then v.extractLsb' 16 8
    else if p = a + 1#64 then v.extractLsb' 8 8
    else if p = a then v.extractLsb' 0 8
    else mem p

def instRet (ins : instruction) : Bool :=
  isRetIns ins

def dataAccessesAt (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (u, .Cregidx 2#3, .Cregidx 5#3)) =>
      [⟨false, s.reg 10#5 + (u.setWidth 64 <<< 3), 8⟩]
  | .Make_instruction_C (.C_LD (u, .Cregidx 3#3, .Cregidx 6#3)) =>
      [⟨false, s.reg 11#5 + (u.setWidth 64 <<< 3), 8⟩]
  | .Make_instruction_C (.C_SD (u, .Cregidx 4#3, .Cregidx 5#3)) =>
      [⟨true, s.reg 12#5 + (u.setWidth 64 <<< 3), 8⟩]
  | _ => []

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LD (u, .Cregidx 2#3, .Cregidx 5#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + (u.setWidth 64 <<< 3)))
  | .Make_instruction_C (.C_LD (u, .Cregidx 3#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5 + (u.setWidth 64 <<< 3)))
  | .Make_instruction_C (.C_XOR (.Cregidx 5#3, .Cregidx 6#3)) =>
      cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 ^^^ s.reg 14#5)
  | .Make_instruction_C (.C_SD (u, .Cregidx 4#3, .Cregidx 5#3)) =>
      { s with pc := (cpuAdvance s 2).pc, mem := write64Mem s.mem (s.reg 12#5 + (u.setWidth 64 <<< 3)) (s.reg 13#5) }
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) }
  | _ => s

private theorem cpuStep_ld_a3 (s : CPU) (u : BitVec 5) :
    cpuStep s (inst_ld_a3 u) = cpuPut (cpuAdvance s 2) 13#5 (read64Mem s.mem (s.reg 10#5 + (u.setWidth 64 <<< 3))) := rfl
private theorem cpuStep_ld_a4 (s : CPU) (u : BitVec 5) :
    cpuStep s (inst_ld_a4 u) = cpuPut (cpuAdvance s 2) 14#5 (read64Mem s.mem (s.reg 11#5 + (u.setWidth 64 <<< 3))) := rfl
private theorem cpuStep_xor (s : CPU) :
    cpuStep s inst_xor = cpuPut (cpuAdvance s 2) 13#5 (s.reg 13#5 ^^^ s.reg 14#5) := rfl
private theorem cpuStep_sd_a3 (s : CPU) (u : BitVec 5) :
    cpuStep s (inst_sd_a3 u) =
      { s with pc := (cpuAdvance s 2).pc, mem := write64Mem s.mem (s.reg 12#5 + (u.setWidth 64 <<< 3)) (s.reg 13#5) } := rfl
private theorem cpuStep_li0 (s : CPU) :
    cpuStep s inst_li0 = cpuPut (cpuAdvance s 2) 10#5 0#64 := rfl
private theorem cpuStep_jr (s : CPU) :
    cpuStep s inst_jr = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl

abbrev SailWalk := GenericSailWalk instRet dataAccessesAt cpuStep

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁)
    (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ :=
  GenericSailWalk.unique w₁ w₂

def Board (_base : Addr) (m : SailMachine) : Prop :=
  ScalarBoard m

def Loaded (base : Addr) (s : CPU) : Prop :=
  RAMWindow base bytes0.size ∧ base.toNat % 4 = 0 ∧
  ∀ i < bytes0.size, s.mem (base + BitVec.ofNat 64 i) = linkedByte i

def fixEnv (e : Env) : Prop :=
  e.textBytes = 36 ∧
  e.entryOffset = 0 ∧
  e.bound = 0 ∧
  e.view = StateAgrees e.canRead e.sail e.cpu ∧
  e.board = Board e.base e.sail ∧
  e.placed = Loaded e.base e.cpu ∧
  e.imageRead = (∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true) ∧
  (∀ a, e.canRead a 1 = true → RAMWindow a 1) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

/-! ## Concrete Decode Proofs -/

private theorem dec_ld_a3_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6114#16).run s = .ok (inst_ld_a3 0#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a4_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6198#16).run s = .ok (inst_ld_a4 0#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a3_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6514#16).run s = .ok (inst_ld_a3 1#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a4_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6598#16).run s = .ok (inst_ld_a4 1#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a3_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6914#16).run s = .ok (inst_ld_a3 2#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a4_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6998#16).run s = .ok (inst_ld_a4 2#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a3_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6d14#16).run s = .ok (inst_ld_a3 3#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_ld_a4_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6d98#16).run s = .ok (inst_ld_a4 3#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_ld_a4
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_xor (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8eb9#16).run s = .ok inst_xor s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_xor
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sd_a3_0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe214#16).run s = .ok (inst_sd_a3 0#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sd_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sd_a3_1 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xe614#16).run s = .ok (inst_sd_a3 1#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sd_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sd_a3_2 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xea14#16).run s = .ok (inst_sd_a3 2#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sd_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_sd_a3_3 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0xee14#16).run s = .ok (inst_sd_a3 3#5) s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_sd_a3
  simp (config := {decide := true}) [run_andM, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_li0 (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x4501#16).run s = .ok inst_li0 s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_li0
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

private theorem dec_jr (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok inst_jr s := by
  unfold ext_decode_compressed encdec_compressed_backwards inst_jr
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx,
    zreg, zero_extend, Sail.BitVec.zeroExtend, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok s b.bare]

/-! ## Memory, BitVec, and Fetch Helpers -/

private theorem cpuPut_reg_eq (s : CPU) (d : Reg) (v : Addr) (hd : d ≠ 0#5) :
    (cpuPut s d v).reg d = v := by
  rw [cpuPut_reg]; simp [hd]

private theorem cpuPut_reg_ne (s : CPU) (d r : Reg) (v : Addr) (hne : r ≠ d) :
    (cpuPut s d v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases h0 : r = 0#5
  · subst h0; rfl
  · simp [h0, hne]

private theorem append_eq_happend {n m : Nat} (x : BitVec n) (y : BitVec m) :
    x.append y = x ++ y := rfl

private theorem read64Mem_byte (mem : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    ∀ j < 8, (read64Mem mem (addr a)).extractLsb' (8 * j) 8 = mem (addr (a + j)) := by
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  intro j hj
  simp only [read64Mem, append_eq_happend]
  have h07 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)
  · rw [show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append]
    repeat (first | exact False.elim (by omega) | ((try simp only [Nat.add_zero]); congr 1; omega) | split)

private theorem read64Mem_eq_of_mem (m1 m2 : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8)
    (heq : ∀ j < 8, m1 (addr (a + j)) = m2 (addr (a + j))) :
    read64Mem m1 (addr a) = read64Mem m2 (addr a) := by
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  simp only [read64Mem,
    ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
    heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
    heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega)]
  rw [show m1 (addr a) = m2 (addr a) from heq 0 (by omega)]

private theorem xor64_extractLsb' (x y : BitVec 64) (j : Nat) :
    (x ^^^ y).extractLsb' (8 * j) 8 = x.extractLsb' (8 * j) 8 ^^^ y.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  simp

private theorem write64Mem_inside (mem : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    write64Mem mem (addr a) v (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hne : ∀ k < 8, k ≠ j → addr (a + j) ≠ addr (a + k) := by
    intro k hk hkj heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at ht
    omega
  simp only [write64Mem,
    ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)]
  have h07 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hne0 : ∀ k < 8, k ≠ 0 → addr a ≠ addr (a + k) := by
    intro k hk hk0 heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, Lantern.Reference.addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at ht
    omega
  rcases h07 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hne, hne0, Nat.add_zero]

private theorem write64Mem_outside (mem : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8)
    (v : BitVec 64) (p : Addr) (hp : ¬Within a 8 p) :
    write64Mem mem (addr a) v p = mem p := by
  have ha : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k hk =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hne : ∀ k < 8, p ≠ addr (a + k) := by
    intro k hk heq
    apply hp; rw [heq]
    unfold Within
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    exact ⟨by omega, by omega⟩
  have hne0 : p ≠ addr a := hne 0 (by omega)
  simp only [write64Mem,
    ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
    ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
    hne0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
    hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
    ↓reduceIte]

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ n : Nat, (∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), canReadSpan_of n fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j]
    exact h (j + 1) (by omega)

private theorem ramWindow8_of {canRead : Addr → Nat → Bool} {a : Addr}
    (hNoWrap : a.toNat + 8 ≤ 2 ^ 64)
    (hrw : ∀ p, canRead p 1 = true → RAMWindow p 1)
    (hc : ∀ j < 8, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    RAMWindow a 8 := by
  have w0 := hrw (a + 0#64) (hc 0 (by omega))
  have w7 := hrw (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at w0 w7 ⊢
  rw [h7] at w7
  omega

private theorem mod2_base_add (base : Addr) (off : Nat) (halign : base.toNat % 4 = 0)
    (heven : off % 2 = 0) (hfit : base.toNat + off < 2 ^ 64) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlt : off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hfit]
  omega

private theorem map_code_span {canRead : Addr → Nat → Bool} (base : Addr) (off n : Nat)
    (hoff : off + n ≤ 36)
    (himg : ∀ p, Within base.toNat 36 p → canRead p 1 = true)
    (hfit : base.toNat + 36 ≤ 2 ^ 64) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) n = true := by
  apply canReadSpan_of
  intro j hj
  apply himg
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
  omega

private theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

private def nonStackImageFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !decide (Contract.stack e p) && !decide (Contract.image e p)

private theorem nonStackImageFilter_eq {e₁ e₂ : Contract.Env} (hpub : Contract.SamePublic e₁ e₂) :
    nonStackImageFilter e₁ = nonStackImageFilter e₂ := by
  funext p
  rcases hpub with ⟨hbase, htext, _hent, hbound, _hpc, _hra, hsp, _harg⟩
  simp only [nonStackImageFilter, Contract.stack, Contract.image, Within, hbase, htext, hbound, hsp]

/-! ## Generic Compressed Step Lemmas -/

private theorem fetchProps_mod4_0 (e : Env) (s : CPU) (off : Nat)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (hmod4 : off % 4 = 0) (hoff : off + 4 ≤ 36) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hPc]; exact mod2_base_add e.base off hBaseAlign (by omega) (by have := hWinCode.2; omega)
  · rw [hPc]; exact hWinCode.offset (k := off) (size := 2) (by omega)
  · intro _; rw [hPc]; exact hWinCode.offset (k := off) (size := 4) (by omega)
  · intro _; rw [hPc]; exact map_code_span e.base off 2 (by omega) hImgRead hWinCode.noWrap
  · intro _; rw [hPc]; exact map_code_span e.base off 4 (by omega) hImgRead hWinCode.noWrap

private theorem fetchProps_mod4_2 (e : Env) (s : CPU) (off : Nat)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (hmod4 : off % 4 = 2) (hoff : off + 2 ≤ 36) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan e.canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan e.canRead s.pc 4 = true) := by
  have hnot4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → False := by
    intro h
    have hpcNat : s.pc.toNat = e.base.toNat + off := by
      rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := hWinCode.2; omega)]
    have hal : (s.pc.toNat : Int).tmod 4 = 0 := by
      simpa [is_aligned_vaddr, is_aligned_paddr, Sail.BitVec.toNatInt] using h
    have ht : (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (s.pc.toNat % 4) :=
      Int.ofNat_tmod s.pc.toNat 4
    change (Int.ofNat s.pc.toNat).tmod (↑(4 : Nat) : Int) = 0 at hal
    rw [ht] at hal
    have hmod4' : s.pc.toNat % 4 = 0 := Int.ofNat.inj hal
    omega
  refine ⟨?_, ?_, fun h => absurd h hnot4, ?_, fun h => absurd h hnot4⟩
  · rw [hPc]; exact mod2_base_add e.base off hBaseAlign (by omega) (by have := hWinCode.2; omega)
  · rw [hPc]; exact hWinCode.offset (k := off) (size := 2) (by omega)
  · intro _; rw [hPc]; exact map_code_span e.base off 2 (by omega) hImgRead hWinCode.noWrap

private theorem retire_C_SD_off {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (uimm : BitVec 5) (crs1 crs2 : BitVec 3) (rs1 rs2 : Reg) (imm12 : BitVec 12)
    (h1 : creg2reg_idx (.Cregidx crs1) = .Regidx rs1)
    (h2 : creg2reg_idx (.Cregidx crs2) = .Regidx rs2)
    (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hoff : imm12.signExtend 64 = uimm.setWidth 64 <<< 3)
    (win : RAMWindow (s.reg rs1 + (uimm.setWidth 64 <<< 3)) 8)
    (aligned : (s.reg rs1 + (uimm.setWidth 64 <<< 3)).toNat % 8 = 0) :
    let a := s.reg rs1 + (uimm.setWidth 64 <<< 3)
    let v := s.reg rs2
    ∃ m', (retireScalar 2 (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with pc := (cpuAdvance s 2).pc, mem := write64Mem s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have win' : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8 := by rw [hoff]; exact win
  have aligned' : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0 := by rw [hoff]; exact aligned
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s rs2 rs1 imm12 boardNext regsNext ramNext win' aligned'
  have hexp : (executeSupported (.Make_instruction_C (.C_SD (uimm, .Cregidx crs1, .Cregidx crs2)))).run next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm12, .Regidx rs2, .Regidx rs1, 8)))) next := by
    dsimp only [executeSupported, executeScalar]
    simp [h1, h2, himm]
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexp hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    rw [hexp]
    simp only [run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · rw [hoff] at hram'; exact hram'.of_mem_eq rfl

private theorem step_c_ld_a3 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (off : Nat) (hmod4 : off % 4 = 0) (hoff : off + 4 ≤ 36)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (_hCode : ∀ i < 36, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (uimm : BitVec 5) (imm12 : BitVec 12) (hw : BitVec 16)
    (hread2 : readValue s.mem s.pc 2 = hw)
    (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (inst_ld_a3 uimm) m)
    (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hoffEq : imm12.signExtend 64 = uimm.setWidth 64 <<< 3)
    (hWinData : RAMWindow (s.reg 10#5 + (uimm.setWidth 64 <<< 3)) 8)
    (hAlignData : (s.reg 10#5 + (uimm.setWidth 64 <<< 3)).toNat % 8 = 0)
    (hCanData : canReadSpan e.canRead (s.reg 10#5 + (uimm.setWidth 64 <<< 3)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (inst_ld_a3 uimm)) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s (inst_ld_a3 uimm)) := by
  obtain ⟨hmod2, hwin2, hwin4, hmap2, hmap4⟩ :=
    fetchProps_mod4_0 e s off hBaseAlign hWinCode hImgRead hPc hmod4 hoff
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hexp : (executeSupported (inst_ld_a3 uimm)).run next =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm12, .Regidx 10#5, .Regidx 13#5, false, 8)))) next := by
    dsimp only [executeSupported, executeScalar, inst_ld_a3]
    simp [creg2reg_idx, himm]; decide
  have hwin' : RAMWindow (s.reg 10#5 + imm12.signExtend 64) 8 := by rw [hoffEq]; exact hWinData
  have halign' : (s.reg 10#5 + imm12.signExtend 64).toNat % 8 = 0 := by rw [hoffEq]; exact hAlignData
  have hcan' : canReadSpan e.canRead (s.reg 10#5 + imm12.signExtend 64) 8 = true := by
    rw [hoffEq]; exact hCanData
  have hexec := execute_LOAD8_RAM next s 10#5 13#5 imm12 hbn hrn hramn hwin' halign' hcan'
  have hexec' : (executeSupported (.Make_instruction_L (.LOAD (imm12, .Regidx 10#5, .Regidx 13#5, false, 8)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 13#5 (read64Mem s.mem (s.reg 10#5 + (uimm.setWidth 64 <<< 3)))) := by
    simpa [hoffEq] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 (inst_ld_a3 uimm)
      (.Make_instruction_L (.LOAD (imm12, .Regidx 10#5, .Regidx 13#5, false, 8)))
      13#5 (read64Mem s.mem (s.reg 10#5 + (uimm.setWidth 64 <<< 3))) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    hw hread2 hrvc (inst_ld_a3 uimm) hdec hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_c_ld_a4 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (off : Nat) (hmod4 : off % 4 = 2) (hoff : off + 2 ≤ 36)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (_hCode : ∀ i < 36, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (uimm : BitVec 5) (imm12 : BitVec 12) (hw : BitVec 16)
    (hread2 : readValue s.mem s.pc 2 = hw)
    (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (inst_ld_a4 uimm) m)
    (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hoffEq : imm12.signExtend 64 = uimm.setWidth 64 <<< 3)
    (hWinData : RAMWindow (s.reg 11#5 + (uimm.setWidth 64 <<< 3)) 8)
    (hAlignData : (s.reg 11#5 + (uimm.setWidth 64 <<< 3)).toNat % 8 = 0)
    (hCanData : canReadSpan e.canRead (s.reg 11#5 + (uimm.setWidth 64 <<< 3)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (inst_ld_a4 uimm)) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s (inst_ld_a4 uimm)) := by
  obtain ⟨hmod2, hwin2, hwin4, hmap2, hmap4⟩ :=
    fetchProps_mod4_2 e s off hBaseAlign hWinCode hImgRead hPc hmod4 hoff
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hramn := hAgree.ram.of_mem_eq (after := next) rfl
  have hexp : (executeSupported (inst_ld_a4 uimm)).run next =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm12, .Regidx 11#5, .Regidx 14#5, false, 8)))) next := by
    dsimp only [executeSupported, executeScalar, inst_ld_a4]
    simp [creg2reg_idx, himm]; decide
  have hwin' : RAMWindow (s.reg 11#5 + imm12.signExtend 64) 8 := by rw [hoffEq]; exact hWinData
  have halign' : (s.reg 11#5 + imm12.signExtend 64).toNat % 8 = 0 := by rw [hoffEq]; exact hAlignData
  have hcan' : canReadSpan e.canRead (s.reg 11#5 + imm12.signExtend 64) 8 = true := by
    rw [hoffEq]; exact hCanData
  have hexec := execute_LOAD8_RAM next s 11#5 14#5 imm12 hbn hrn hramn hwin' halign' hcan'
  have hexec' : (executeSupported (.Make_instruction_L (.LOAD (imm12, .Regidx 11#5, .Regidx 14#5, false, 8)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 14#5 (read64Mem s.mem (s.reg 11#5 + (uimm.setWidth 64 <<< 3)))) := by
    simpa [hoffEq] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 (inst_ld_a4 uimm)
      (.Make_instruction_L (.LOAD (imm12, .Regidx 11#5, .Regidx 14#5, false, 8)))
      14#5 (read64Mem s.mem (s.reg 11#5 + (uimm.setWidth 64 <<< 3))) hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    hw hread2 hrvc (inst_ld_a4 uimm) hdec hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_c_xor (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (off : Nat) (hmod4 : off % 4 = 0) (hoff : off + 4 ≤ 36)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (_hCode : ∀ i < 36, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hread2 : readValue s.mem s.pc 2 = 0x8eb9#16) :
    ∃ m', stepScalar.run m = .ok (some inst_xor) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst_xor) := by
  obtain ⟨hmod2, hwin2, hwin4, hmap2, hmap4⟩ :=
    fetchProps_mod4_0 e s off hBaseAlign hWinCode hImgRead hPc hmod4 hoff
  have hrvc : isRVC (0x8eb9#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst_xor).run next =
      .ok (.ExecuteAs (.Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, .XOR)))) next := by
    dsimp only [executeSupported, executeScalar, inst_xor]
    simp [creg2reg_idx]; decide
  have hexec := exec_RTYPE next s hrn 14#5 13#5 13#5 .XOR
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_xor
      (.Make_instruction_R (.RTYPE (.Regidx 14#5, .Regidx 13#5, .Regidx 13#5, .XOR)))
      13#5 (s.reg 13#5 ^^^ s.reg 14#5) hexp hexec
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8eb9#16 hread2 hrvc inst_xor (dec_xor m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_c_sd_a3 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (off : Nat) (hmod4 : off % 4 = 2) (hoff : off + 2 ≤ 36)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 off)
    (_hCode : ∀ i < 36, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (uimm : BitVec 5) (imm12 : BitVec 12) (hw : BitVec 16)
    (hread2 : readValue s.mem s.pc 2 = hw)
    (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (inst_sd_a3 uimm) m)
    (himm : zero_extend (m := 12) (uimm +++ 0b000#3) = imm12)
    (hoffEq : imm12.signExtend 64 = uimm.setWidth 64 <<< 3)
    (hWinData : RAMWindow (s.reg 12#5 + (uimm.setWidth 64 <<< 3)) 8)
    (hAlignData : (s.reg 12#5 + (uimm.setWidth 64 <<< 3)).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (inst_sd_a3 uimm)) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s (inst_sd_a3 uimm)) := by
  obtain ⟨hmod2, hwin2, hwin4, hmap2, hmap4⟩ :=
    fetchProps_mod4_2 e s off hBaseAlign hWinCode hImgRead hPc hmod4 hoff
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_C_SD_off m s hAgree hBoard uimm 4#3 5#3 12#5 13#5 imm12
      (by simp [creg2reg_idx]; decide) (by simp [creg2reg_idx]; decide) himm hoffEq hWinData hAlignData
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    hw hread2 hrvc (inst_sd_a3 uimm) hdec hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_c_li0 (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 32)
    (hCode : ∀ i < 36, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i) :
    ∃ m', stepScalar.run m = .ok (some inst_li0) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst_li0) := by
  obtain ⟨hmod2, hwin2, hwin4, hmap2, hmap4⟩ :=
    fetchProps_mod4_0 e s 32 hBaseAlign hWinCode hImgRead hPc (by decide) (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x4501#16 := by
    rw [hPc, readValue_code_2 s e.base 36 linkedByte 32 (by omega) hCode]; decide
  have hrvc : isRVC (0x4501#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst_li0).run next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))) next := by
    dsimp only [executeSupported, executeScalar, inst_li0]; rfl
  have hexec := exec_ITYPE next s hrn 0#12 0#5 10#5 .ADDI
  have hreg0 : s.reg 0#5 = 0#64 := rfl
  have hexec' : (executeSupported (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))).run next =
      .ok (.Retire_Success ()) (writeGpr next 10#5 0#64) := by
    simpa [hreg0, show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide] using hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_gpr_expanded m s hAgree hBoard 2 inst_li0
      (.Make_instruction_I (.ITYPE (0#12, .Regidx 0#5, .Regidx 10#5, .ADDI)))
      10#5 0#64 hexp hexec'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x4501#16 hread2 hrvc inst_li0 (dec_li0 m hBoard) hret
  exact ⟨m', hstep, hbm', hvm'⟩

private theorem step_c_jr (e : Env) (m : SailMachine) (s : CPU)
    (hBoard : ScalarBoard m) (hAgree : StateAgrees e.canRead m s)
    (hBaseAlign : e.base.toNat % 4 = 0) (hWinCode : RAMWindow e.base 36)
    (hImgRead : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true)
    (hPc : s.pc = e.base + BitVec.ofNat 64 34)
    (hCode : ∀ i < 36, s.mem (e.base + BitVec.ofNat 64 i) = linkedByte i)
    (hRaEven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some inst_jr) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep s inst_jr) := by
  obtain ⟨hmod2, hwin2, hwin4, hmap2, hmap4⟩ :=
    fetchProps_mod4_2 e s 34 hBaseAlign hWinCode hImgRead hPc (by decide) (by omega)
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hPc, readValue_code_2 s e.base 36 linkedByte 34 (by omega) hCode]; decide
  have hrvc : isRVC (0x8082#16 : BitVec 16) = true := by decide
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  have hbn := hBoard.of_system (SystemRegistersAgree.setNextPC m fall)
  have hrn := hAgree.regs.next fall
  have hexp : (executeSupported inst_jr).run next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))) next := by
    dsimp only [executeSupported, executeScalar, inst_jr]; rfl
  have hexec := run_JALR_zero next s hrn hbn 1#5 0#5 fall (lookup_setNextPC m fall) hRaEven
  have hexec' : (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run next =
      .ok (.Retire_Success ()) (writeGpr (setNextPC next (s.reg 1#5)) 0#5 fall) := hexec
  obtain ⟨m', hret, hbm', hvm'⟩ :=
    retire_jump_expanded m s hAgree hBoard 2 inst_jr
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))
      (s.reg 1#5) hexp hexec'
  have hvm'' : StateAgrees e.canRead m' (cpuStep s inst_jr) := by
    have hcpu : ({ s with pc := s.reg 1#5 } : CPU) = cpuStep s inst_jr := by
      rw [cpuStep_jr, mask1_eq_of_even _ hRaEven]
    simpa [hcpu] using hvm'
  have hstep := stepScalar_rvc m m' s hAgree hBoard hmod2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 hrvc inst_jr (dec_jr m hBoard) hret
  exact ⟨m', hstep, hbm', hvm''⟩

/-! ## Main Simulation Theorem (`eval_fn`) -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ fSail fCpu evs, SailWalk e.canRead e.sail e.cpu fSail fCpu evs ∧
      spec.Guarantees .riscv64 stepBound (stack e) m a (project e fCpu evs) ∧
      Returned e ⟨fSail, fCpu⟩ ∧
      ((project e fCpu evs).reads =
        ((List.range 8).map (fun j => addr a.bytes_1 + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr a.bytes_2 + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_1 + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_2 + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_1 + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_2 + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_1 + 24) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.bytes_2 + 24) + BitVec.ofNat 64 j)).filter
          (nonStackImageFilter e) ∧
       (project e fCpu evs).writes =
        ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
         (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter
          (nonStackImageFilter e) ∧
       (project e fCpu evs).calls = [] ∧
       (project e fCpu evs).effects = [] ∧
       (project e fCpu evs).steps = 18) := by
  rcases hfix with ⟨htext, hentOff, hbound0, hview, hboard, hplaced, himgRead, hrw, _⟩
  have hBoard0 : Board e.base e.sail := hboard ▸ hadm.board
  have hAgree0 : StateAgrees e.canRead e.sail e.cpu := hview ▸ hadm.view
  have hPlaced0 : Loaded e.base e.cpu := hplaced ▸ hadm.placed
  rcases hPlaced0 with ⟨hWinCode0, hBaseAlign, hCode⟩
  have hWinCode : RAMWindow e.base 36 := by simpa [bytes0_size] using hWinCode0
  have hImgRead0 : ∀ p, Within e.base.toNat 36 p → e.canRead p 1 = true :=
    himgRead ▸ hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentOff]
  have hpc_add : ∀ k n : Nat,
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    intro k n; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha0 : e.cpu.reg 10#5 = addr a.bytes_1 := by simpa [argsList] using hadm.argRegs 0 (by simp [argsList])
  have ha1 : e.cpu.reg 11#5 = addr a.bytes_2 := by simpa [argsList] using hadm.argRegs 1 (by simp [argsList])
  have ha2 : e.cpu.reg 12#5 = addr a.out := by simpa [argsList] using hadm.argRegs 2 (by simp [argsList])
  rcases hent with ⟨hb1a, hb1fit, hb2a, hb2fit, houta, houtfit, houtap1, houtap2⟩
  have hfit_b1_0  : Fits a.bytes_1 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b1_8  : Fits (a.bytes_1 + 8) 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b1_16 : Fits (a.bytes_1 + 16) 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b1_24 : Fits (a.bytes_1 + 24) 8 := by unfold Fits at hb1fit ⊢; omega
  have hfit_b2_0  : Fits a.bytes_2 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_b2_8  : Fits (a.bytes_2 + 8) 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_b2_16 : Fits (a.bytes_2 + 16) 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_b2_24 : Fits (a.bytes_2 + 24) 8 := by unfold Fits at hb2fit ⊢; omega
  have hfit_out_0  : Fits a.out 8 := by unfold Fits at houtfit ⊢; omega
  have hfit_out_8  : Fits (a.out + 8) 8 := by unfold Fits at houtfit ⊢; omega
  have hfit_out_16 : Fits (a.out + 16) 8 := by unfold Fits at houtfit ⊢; omega
  have hfit_out_24 : Fits (a.out + 24) 8 := by unfold Fits at houtfit ⊢; omega
  have mkCanR : ∀ (base off : Nat), Fits base 32 → off + 8 ≤ 32 →
      (∀ p, Within base 32 p → e.canRead p 1 = true) →
      canReadSpan e.canRead (addr (base + off)) 8 = true := by
    intro base off hbf hoff hp
    apply canReadSpan_of
    intro j hj
    exact hp _ (addr_within_sub hbf hoff hj)
  have mkWinR : ∀ (base off : Nat), Fits base 32 → off + 8 ≤ 32 →
      (∀ p, Within base 32 p → e.canRead p 1 = true) →
      RAMWindow (addr (base + off)) 8 := by
    intro base off hbf hoff hp
    have hlt : base + off + 8 ≤ 2 ^ 64 := by unfold Fits at hbf; omega
    have hat : (addr (base + off)).toNat = base + off := by
      dsimp only [addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ramWindow8_of (by rw [hat]; exact hlt) hrw (fun j hj => hp _ (addr_within_sub hbf hoff hj))
  have mkMod8 : ∀ (base off : Nat), base % 8 = 0 → Fits base 32 → off % 8 = 0 → off + 8 ≤ 32 →
      (addr (base + off)).toNat % 8 = 0 := by
    intro base off hba hbf hoa hoff
    have hlt : base + off < 2 ^ 64 := by unfold Fits at hbf; omega
    dsimp only [addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have hrb1 : ∀ p, Within a.bytes_1 32 p → e.canRead p 1 = true := fun p hp => hadm.readPerm p (Or.inl hp)
  have hrb2 : ∀ p, Within a.bytes_2 32 p → e.canRead p 1 = true := fun p hp => hadm.readPerm p (Or.inr hp)
  have hrwout : ∀ p, Within a.out 32 p → e.canRead p 1 = true := fun p hp => (hadm.writePerm p hp).1
  have had_b1 : ∀ k : Nat, (k < 4) → addr a.bytes_1 + BitVec.ofNat 64 (8 * k) = addr (a.bytes_1 + 8 * k) :=
    fun k hk => addr_add_nat a.bytes_1 (8 * k) (by unfold Fits at hb1fit; omega)
  have had_b2 : ∀ k : Nat, (k < 4) → addr a.bytes_2 + BitVec.ofNat 64 (8 * k) = addr (a.bytes_2 + 8 * k) :=
    fun k hk => addr_add_nat a.bytes_2 (8 * k) (by unfold Fits at hb2fit; omega)
  have had_out : ∀ k : Nat, (k < 4) → addr a.out + BitVec.ofNat 64 (8 * k) = addr (a.out + 8 * k) :=
    fun k hk => addr_add_nat a.out (8 * k) (by unfold Fits at houtfit; omega)
  have meq0 : ∀ p, e.cpu.mem p = m p := hadm.memory
  have hcode_not_out : ∀ (mem' : Lantern.Reference.Memory) (k : Nat) (hk : k < 4)
      (hmem_eq : ∀ p, ¬Within (a.out + 8 * k) 8 p → mem' p = e.cpu.mem p),
      ∀ i < 36, mem' (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro mem' k hk hmem_eq i hi
    have hnotw : ¬Within (a.out + 8 * k) 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hw32 : Within a.out 32 (e.base + BitVec.ofNat 64 i) := by unfold Within at hw ⊢; omega
      have himg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        have hi64 : i < 2 ^ 64 := by omega
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by have := hWinCode.noWrap; omega), htext]
        omega
      exact hadm.dataApart _ hw32 himg
    rw [hmem_eq _ hnotw]; exact hCode i hi
  -- Chunk 0 (off 0): inst 0..3
  have hr2_0 : readValue e.cpu.mem e.cpu.pc 2 = 0x6114#16 := by
    rw [hpc0, readValue_code_2 e.cpu e.base 36 linkedByte 0 (by omega) hCode]; decide
  obtain ⟨m1, hstep0, hB1, hA1⟩ := step_c_ld_a3 e e.sail e.cpu hBoard0 hAgree0 0 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hpc0 hCode 0#5 0#12 0x6114#16 hr2_0 (by decide)
    (dec_ld_a3_0 e.sail hBoard0) (by decide) (by decide)
    (by rw [ha0, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkWinR a.bytes_1 0 hb1fit (by omega) hrb1)
    (by rw [ha0, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkMod8 a.bytes_1 0 hb1a hb1fit (by omega) (by omega))
    (by rw [ha0, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkCanR a.bytes_1 0 hb1fit (by omega) hrb1)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : CPU, s1 = cpuStep e.cpu (inst_ld_a3 0#5) := ⟨_, rfl⟩
  rw [← hs1_eq] at hA1
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 2 := by rw [hs1_eq, cpuStep_ld_a3, cpuPut_pc, cpuAdvance_pc, hpc0, hpc_add]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_ld_a3, cpuPut_mem, cpuAdvance_mem]
  have hs1_reg : ∀ r, r ≠ 13#5 → s1.reg r = e.cpu.reg r := fun r hr => by
    rw [hs1_eq, cpuStep_ld_a3]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs1_a3 : s1.reg 13#5 = read64Mem m (addr a.bytes_1) := by
    rw [hs1_eq, cpuStep_ld_a3]; rw [cpuPut_reg_eq _ _ _ (by decide), ha0,
      show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero, funext meq0]
  have hs1_code : ∀ i < 36, s1.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs1_mem ▸ hCode
  -- Step 1: c.ld a4, 0(a1)
  have hr2_1 : readValue s1.mem s1.pc 2 = 0x6198#16 := by
    rw [hs1_pc, readValue_code_2 s1 e.base 36 linkedByte 2 (by omega) hs1_code]; decide
  obtain ⟨m2, hstep1, hB2, hA2⟩ := step_c_ld_a4 e m1 s1 hB1 hA1 2 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs1_pc hs1_code 0#5 0#12 0x6198#16 hr2_1 (by decide)
    (dec_ld_a4_0 m1 hB1) (by decide) (by decide)
    (by rw [hs1_reg 11#5 (by decide), ha1, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkWinR a.bytes_2 0 hb2fit (by omega) hrb2)
    (by rw [hs1_reg 11#5 (by decide), ha1, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkMod8 a.bytes_2 0 hb2a hb2fit (by omega) (by omega))
    (by rw [hs1_reg 11#5 (by decide), ha1, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkCanR a.bytes_2 0 hb2fit (by omega) hrb2)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : CPU, s2 = cpuStep s1 (inst_ld_a4 0#5) := ⟨_, rfl⟩
  rw [← hs2_eq] at hA2
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 4 := by rw [hs2_eq, cpuStep_ld_a4, cpuPut_pc, cpuAdvance_pc, hs1_pc, hpc_add]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq, cpuStep_ld_a4]; rw [cpuPut_mem, cpuAdvance_mem, hs1_mem]
  have hs2_reg : ∀ r, r ≠ 14#5 → s2.reg r = s1.reg r := fun r hr => by
    rw [hs2_eq, cpuStep_ld_a4]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs2_a4 : s2.reg 14#5 = read64Mem m (addr a.bytes_2) := by
    rw [hs2_eq, cpuStep_ld_a4]; rw [cpuPut_reg_eq _ _ _ (by decide), hs1_reg 11#5 (by decide), ha1,
      show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero, hs1_mem, funext meq0]
  have hs2_code : ∀ i < 36, s2.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs2_mem ▸ hCode
  -- Step 2: c.xor a3, a4
  have hr2_2 : readValue s2.mem s2.pc 2 = 0x8eb9#16 := by
    rw [hs2_pc, readValue_code_2 s2 e.base 36 linkedByte 4 (by omega) hs2_code]; decide
  obtain ⟨m3, hstep2, hB3, hA3⟩ := step_c_xor e m2 s2 hB2 hA2 4 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs2_pc hs2_code hr2_2
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : CPU, s3 = cpuStep s2 inst_xor := ⟨_, rfl⟩
  rw [← hs3_eq] at hA3
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 6 := by rw [hs3_eq, cpuStep_xor, cpuPut_pc, cpuAdvance_pc, hs2_pc, hpc_add]
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq, cpuStep_xor]; rw [cpuPut_mem, cpuAdvance_mem, hs2_mem]
  have hs3_reg : ∀ r, r ≠ 13#5 → s3.reg r = s2.reg r := fun r hr => by
    rw [hs3_eq, cpuStep_xor]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs3_a3 : s3.reg 13#5 = read64Mem m (addr a.bytes_1) ^^^ read64Mem m (addr a.bytes_2) := by
    rw [hs3_eq, cpuStep_xor]; rw [cpuPut_reg_eq _ _ _ (by decide), hs2_reg 13#5 (by decide), hs1_a3, hs2_a4]
  have hs3_code : ∀ i < 36, s3.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs3_mem ▸ hCode
  -- Step 3: c.sd a3, 0(a2)
  have hs3_a2 : s3.reg 12#5 = addr a.out := by
    rw [hs3_reg 12#5 (by decide), hs2_reg 12#5 (by decide), hs1_reg 12#5 (by decide), ha2]
  have hr2_3 : readValue s3.mem s3.pc 2 = 0xe214#16 := by
    rw [hs3_pc, readValue_code_2 s3 e.base 36 linkedByte 6 (by omega) hs3_code]; decide
  obtain ⟨m4, hstep3, hB4, hA4⟩ := step_c_sd_a3 e m3 s3 hB3 hA3 6 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs3_pc hs3_code 0#5 0#12 0xe214#16 hr2_3 (by decide)
    (dec_sd_a3_0 m3 hB3) (by decide) (by decide)
    (by rw [hs3_a2, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkWinR a.out 0 houtfit (by omega) hrwout)
    (by rw [hs3_a2, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
        exact mkMod8 a.out 0 houta houtfit (by omega) (by omega))
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : CPU, s4 = cpuStep s3 (inst_sd_a3 0#5) := ⟨_, rfl⟩
  rw [← hs4_eq] at hA4
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 8 := by rw [hs4_eq, cpuStep_sd_a3]; rw [cpuAdvance_pc, hs3_pc, hpc_add]
  have hs4_mem : s4.mem = write64Mem e.cpu.mem (addr a.out) (s3.reg 13#5) := by
    rw [hs4_eq, cpuStep_sd_a3]; rw [hs3_mem, hs3_a2, show (0#5 : BitVec 5).setWidth 64 <<< 3 = 0#64 by decide, BitVec.add_zero]
  have hs4_reg : ∀ r, s4.reg r = s3.reg r := fun r => by rw [hs4_eq, cpuStep_sd_a3]; rfl
  have hs4_out : ∀ p, ¬Within a.out 8 p → s4.mem p = e.cpu.mem p := fun p hp => by
    rw [hs4_mem, write64Mem_outside _ a.out hfit_out_0 _ p hp]
  have hs4_in : ∀ j < 8, s4.mem (addr (a.out + j)) = m (addr (a.bytes_1 + j)) ^^^ m (addr (a.bytes_2 + j)) := by
    intro j hj
    rw [hs4_mem, write64Mem_inside _ a.out hfit_out_0 _ j hj, hs3_a3, xor64_extractLsb',
      read64Mem_byte m a.bytes_1 hfit_b1_0 j hj, read64Mem_byte m a.bytes_2 hfit_b2_0 j hj]
  have hs4_code : ∀ i < 36, s4.mem (e.base + BitVec.ofNat 64 i) = linkedByte i :=
    hcode_not_out s4.mem 0 (by omega) hs4_out
  -- Chunk 1 (off 8): inst 4..7
  have hs4_a0 : s4.reg 10#5 = addr a.bytes_1 := by rw [hs4_reg, hs3_reg 10#5 (by decide), hs2_reg 10#5 (by decide), hs1_reg 10#5 (by decide), ha0]
  have hs4_a1 : s4.reg 11#5 = addr a.bytes_2 := by rw [hs4_reg, hs3_reg 11#5 (by decide), hs2_reg 11#5 (by decide), hs1_reg 11#5 (by decide), ha1]
  have hs4_a2 : s4.reg 12#5 = addr a.out := by rw [hs4_reg, hs3_a2]
  have hr2_4 : readValue s4.mem s4.pc 2 = 0x6514#16 := by
    rw [hs4_pc, readValue_code_2 s4 e.base 36 linkedByte 8 (by omega) hs4_code]; decide
  obtain ⟨m5, hstep4, hB5, hA5⟩ := step_c_ld_a3 e m4 s4 hB4 hA4 8 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs4_pc hs4_code 1#5 8#12 0x6514#16 hr2_4 (by decide)
    (dec_ld_a3_1 m4 hB4) (by decide) (by decide)
    (by rw [hs4_a0, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b1 1 (by omega)]
        exact mkWinR a.bytes_1 8 hb1fit (by omega) hrb1)
    (by rw [hs4_a0, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b1 1 (by omega)]
        exact mkMod8 a.bytes_1 8 hb1a hb1fit (by omega) (by omega))
    (by rw [hs4_a0, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b1 1 (by omega)]
        exact mkCanR a.bytes_1 8 hb1fit (by omega) hrb1)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : CPU, s5 = cpuStep s4 (inst_ld_a3 1#5) := ⟨_, rfl⟩
  rw [← hs5_eq] at hA5
  have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 10 := by rw [hs5_eq, cpuStep_ld_a3, cpuPut_pc, cpuAdvance_pc, hs4_pc, hpc_add]
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq, cpuStep_ld_a3, cpuPut_mem, cpuAdvance_mem]
  have hs5_reg : ∀ r, r ≠ 13#5 → s5.reg r = s4.reg r := fun r hr => by
    rw [hs5_eq, cpuStep_ld_a3]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs5_a3 : s5.reg 13#5 = read64Mem m (addr (a.bytes_1 + 8)) := by
    rw [hs5_eq, cpuStep_ld_a3]; rw [cpuPut_reg_eq _ _ _ (by decide), hs4_a0,
      show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b1 1 (by omega)]
    exact read64Mem_eq_of_mem s4.mem m (a.bytes_1 + 8) hfit_b1_8 fun j hj => by
      have hnw : ¬Within a.out 8 (addr (a.bytes_1 + 8 + j)) := by
        intro ⟨h1, h2⟩
        have hlt : a.bytes_1 + 8 + j < 2 ^ 64 := by unfold Fits at hb1fit; omega
        have ha : (addr (a.bytes_1 + 8 + j)).toNat = a.bytes_1 + 8 + j := by
          dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [ha] at h1 h2; rcases houtap1 with h | h <;> omega
      rw [hs4_out _ hnw, meq0]
  have hs5_code : ∀ i < 36, s5.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs5_mem ▸ hs4_code
  -- Step 5: c.ld a4, 8(a1)
  have hr2_5 : readValue s5.mem s5.pc 2 = 0x6598#16 := by
    rw [hs5_pc, readValue_code_2 s5 e.base 36 linkedByte 10 (by omega) hs5_code]; decide
  obtain ⟨m6, hstep5, hB6, hA6⟩ := step_c_ld_a4 e m5 s5 hB5 hA5 10 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs5_pc hs5_code 1#5 8#12 0x6598#16 hr2_5 (by decide)
    (dec_ld_a4_1 m5 hB5) (by decide) (by decide)
    (by rw [hs5_reg 11#5 (by decide), hs4_a1, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b2 1 (by omega)]
        exact mkWinR a.bytes_2 8 hb2fit (by omega) hrb2)
    (by rw [hs5_reg 11#5 (by decide), hs4_a1, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b2 1 (by omega)]
        exact mkMod8 a.bytes_2 8 hb2a hb2fit (by omega) (by omega))
    (by rw [hs5_reg 11#5 (by decide), hs4_a1, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b2 1 (by omega)]
        exact mkCanR a.bytes_2 8 hb2fit (by omega) hrb2)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : CPU, s6 = cpuStep s5 (inst_ld_a4 1#5) := ⟨_, rfl⟩
  rw [← hs6_eq] at hA6
  have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 12 := by rw [hs6_eq, cpuStep_ld_a4, cpuPut_pc, cpuAdvance_pc, hs5_pc, hpc_add]
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq, cpuStep_ld_a4]; rw [cpuPut_mem, cpuAdvance_mem, hs5_mem]
  have hs6_reg : ∀ r, r ≠ 14#5 → s6.reg r = s5.reg r := fun r hr => by
    rw [hs6_eq, cpuStep_ld_a4]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs6_a4 : s6.reg 14#5 = read64Mem m (addr (a.bytes_2 + 8)) := by
    rw [hs6_eq, cpuStep_ld_a4]; rw [cpuPut_reg_eq _ _ _ (by decide), hs5_reg 11#5 (by decide), hs4_a1,
      show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_b2 1 (by omega), hs5_mem]
    exact read64Mem_eq_of_mem s4.mem m (a.bytes_2 + 8) hfit_b2_8 fun j hj => by
      have hnw : ¬Within a.out 8 (addr (a.bytes_2 + 8 + j)) := by
        intro ⟨h1, h2⟩
        have hlt : a.bytes_2 + 8 + j < 2 ^ 64 := by unfold Fits at hb2fit; omega
        have ha : (addr (a.bytes_2 + 8 + j)).toNat = a.bytes_2 + 8 + j := by
          dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [ha] at h1 h2; rcases houtap2 with h | h <;> omega
      rw [hs4_out _ hnw, meq0]
  have hs6_code : ∀ i < 36, s6.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs6_mem ▸ hs4_code
  -- Step 6: c.xor a3, a4
  have hr2_6 : readValue s6.mem s6.pc 2 = 0x8eb9#16 := by
    rw [hs6_pc, readValue_code_2 s6 e.base 36 linkedByte 12 (by omega) hs6_code]; decide
  obtain ⟨m7, hstep6, hB7, hA7⟩ := step_c_xor e m6 s6 hB6 hA6 12 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs6_pc hs6_code hr2_6
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : CPU, s7 = cpuStep s6 inst_xor := ⟨_, rfl⟩
  rw [← hs7_eq] at hA7
  have hs7_pc : s7.pc = e.base + BitVec.ofNat 64 14 := by rw [hs7_eq, cpuStep_xor, cpuPut_pc, cpuAdvance_pc, hs6_pc, hpc_add]
  have hs7_mem : s7.mem = s4.mem := by rw [hs7_eq, cpuStep_xor]; rw [cpuPut_mem, cpuAdvance_mem, hs6_mem]
  have hs7_reg : ∀ r, r ≠ 13#5 → s7.reg r = s6.reg r := fun r hr => by
    rw [hs7_eq, cpuStep_xor]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs7_a3 : s7.reg 13#5 = read64Mem m (addr (a.bytes_1 + 8)) ^^^ read64Mem m (addr (a.bytes_2 + 8)) := by
    rw [hs7_eq, cpuStep_xor]; rw [cpuPut_reg_eq _ _ _ (by decide), hs6_reg 13#5 (by decide), hs5_a3, hs6_a4]
  have hs7_code : ∀ i < 36, s7.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs7_mem ▸ hs4_code
  -- Step 7: c.sd a3, 8(a2)
  have hs7_a2 : s7.reg 12#5 = addr a.out := by
    rw [hs7_reg 12#5 (by decide), hs6_reg 12#5 (by decide), hs5_reg 12#5 (by decide), hs4_a2]
  have hr2_7 : readValue s7.mem s7.pc 2 = 0xe614#16 := by
    rw [hs7_pc, readValue_code_2 s7 e.base 36 linkedByte 14 (by omega) hs7_code]; decide
  obtain ⟨m8, hstep7, hB8, hA8⟩ := step_c_sd_a3 e m7 s7 hB7 hA7 14 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs7_pc hs7_code 1#5 8#12 0xe614#16 hr2_7 (by decide)
    (dec_sd_a3_1 m7 hB7) (by decide) (by decide)
    (by rw [hs7_a2, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_out 1 (by omega)]
        exact mkWinR a.out 8 houtfit (by omega) hrwout)
    (by rw [hs7_a2, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_out 1 (by omega)]
        exact mkMod8 a.out 8 houta houtfit (by omega) (by omega))
  obtain ⟨s8, hs8_eq⟩ : ∃ s8 : CPU, s8 = cpuStep s7 (inst_sd_a3 1#5) := ⟨_, rfl⟩
  rw [← hs8_eq] at hA8
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 16 := by rw [hs8_eq, cpuStep_sd_a3]; rw [cpuAdvance_pc, hs7_pc, hpc_add]
  have hs8_mem : s8.mem = write64Mem s4.mem (addr (a.out + 8)) (s7.reg 13#5) := by
    rw [hs8_eq, cpuStep_sd_a3]; rw [hs7_mem, hs7_a2, show (1#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 1) by decide, had_out 1 (by omega)]
  have hs8_reg : ∀ r, s8.reg r = s7.reg r := fun r => by rw [hs8_eq, cpuStep_sd_a3]; rfl
  have hs8_out8 : ∀ p, ¬Within (a.out + 8) 8 p → s8.mem p = s4.mem p := fun p hp => by
    rw [hs8_mem, write64Mem_outside _ (a.out + 8) hfit_out_8 _ p hp]
  have hs8_out : ∀ p, ¬Within a.out 16 p → s8.mem p = e.cpu.mem p := fun p hp => by
    rw [hs8_out8 p (fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩), hs4_out p (fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩)]
  have hs8_in8 : ∀ j < 8, s8.mem (addr (a.out + 8 + j)) = m (addr (a.bytes_1 + 8 + j)) ^^^ m (addr (a.bytes_2 + 8 + j)) := by
    intro j hj
    rw [hs8_mem, write64Mem_inside _ (a.out + 8) hfit_out_8 _ j hj, hs7_a3, xor64_extractLsb',
      read64Mem_byte m (a.bytes_1 + 8) hfit_b1_8 j hj, read64Mem_byte m (a.bytes_2 + 8) hfit_b2_8 j hj]
  have hs8_in0 : ∀ j < 8, s8.mem (addr (a.out + j)) = m (addr (a.bytes_1 + j)) ^^^ m (addr (a.bytes_2 + j)) := by
    intro j hj
    have hnw : ¬Within (a.out + 8) 8 (addr (a.out + j)) := by
      intro ⟨h1, _⟩
      have ha : (addr (a.out + j)).toNat = a.out + j := by
        dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)]
      rw [ha] at h1; omega
    rw [hs8_out8 _ hnw, hs4_in j hj]
  have hs8_code' : ∀ i < 36, s8.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi
    have hnw : ¬Within a.out 16 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hw32 : Within a.out 32 (e.base + BitVec.ofNat 64 i) := ⟨hw.1, Nat.lt_trans hw.2 (by omega)⟩
      have himg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        have hi64 : i < 2 ^ 64 := by omega
        unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by have := hWinCode.noWrap; omega), htext]; omega
      exact hadm.dataApart _ hw32 himg
    rw [hs8_out _ hnw]; exact hCode i hi
  -- Chunk 2 (off 16): inst 8..11
  have hs8_a0 : s8.reg 10#5 = addr a.bytes_1 := by rw [hs8_reg, hs7_reg 10#5 (by decide), hs6_reg 10#5 (by decide), hs5_reg 10#5 (by decide), hs4_a0]
  have hs8_a1 : s8.reg 11#5 = addr a.bytes_2 := by rw [hs8_reg, hs7_reg 11#5 (by decide), hs6_reg 11#5 (by decide), hs5_reg 11#5 (by decide), hs4_a1]
  have hs8_a2 : s8.reg 12#5 = addr a.out := by rw [hs8_reg, hs7_a2]
  have hr2_8 : readValue s8.mem s8.pc 2 = 0x6914#16 := by
    rw [hs8_pc, readValue_code_2 s8 e.base 36 linkedByte 16 (by omega) hs8_code']; decide
  obtain ⟨m9, hstep8, hB9, hA9⟩ := step_c_ld_a3 e m8 s8 hB8 hA8 16 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs8_pc hs8_code' 2#5 16#12 0x6914#16 hr2_8 (by decide)
    (dec_ld_a3_2 m8 hB8) (by decide) (by decide)
    (by rw [hs8_a0, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b1 2 (by omega)]
        exact mkWinR a.bytes_1 16 hb1fit (by omega) hrb1)
    (by rw [hs8_a0, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b1 2 (by omega)]
        exact mkMod8 a.bytes_1 16 hb1a hb1fit (by omega) (by omega))
    (by rw [hs8_a0, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b1 2 (by omega)]
        exact mkCanR a.bytes_1 16 hb1fit (by omega) hrb1)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9 : CPU, s9 = cpuStep s8 (inst_ld_a3 2#5) := ⟨_, rfl⟩
  rw [← hs9_eq] at hA9
  have hs9_pc : s9.pc = e.base + BitVec.ofNat 64 18 := by rw [hs9_eq, cpuStep_ld_a3, cpuPut_pc, cpuAdvance_pc, hs8_pc, hpc_add]
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq, cpuStep_ld_a3, cpuPut_mem, cpuAdvance_mem]
  have hs9_reg : ∀ r, r ≠ 13#5 → s9.reg r = s8.reg r := fun r hr => by
    rw [hs9_eq, cpuStep_ld_a3]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs9_a3 : s9.reg 13#5 = read64Mem m (addr (a.bytes_1 + 16)) := by
    rw [hs9_eq, cpuStep_ld_a3]; rw [cpuPut_reg_eq _ _ _ (by decide), hs8_a0,
      show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b1 2 (by omega)]
    exact read64Mem_eq_of_mem s8.mem m (a.bytes_1 + 16) hfit_b1_16 fun j hj => by
      have hnw : ¬Within a.out 16 (addr (a.bytes_1 + 16 + j)) := by
        intro ⟨h1, h2⟩
        have hlt : a.bytes_1 + 16 + j < 2 ^ 64 := by unfold Fits at hb1fit; omega
        have ha : (addr (a.bytes_1 + 16 + j)).toNat = a.bytes_1 + 16 + j := by
          dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [ha] at h1 h2; rcases houtap1 with h | h <;> omega
      rw [hs8_out _ hnw, meq0]
  have hs9_code : ∀ i < 36, s9.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs9_mem ▸ hs8_code'
  -- Step 9: c.ld a4, 16(a1)
  have hr2_9 : readValue s9.mem s9.pc 2 = 0x6998#16 := by
    rw [hs9_pc, readValue_code_2 s9 e.base 36 linkedByte 18 (by omega) hs9_code]; decide
  obtain ⟨m10, hstep9, hB10, hA10⟩ := step_c_ld_a4 e m9 s9 hB9 hA9 18 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs9_pc hs9_code 2#5 16#12 0x6998#16 hr2_9 (by decide)
    (dec_ld_a4_2 m9 hB9) (by decide) (by decide)
    (by rw [hs9_reg 11#5 (by decide), hs8_a1, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b2 2 (by omega)]
        exact mkWinR a.bytes_2 16 hb2fit (by omega) hrb2)
    (by rw [hs9_reg 11#5 (by decide), hs8_a1, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b2 2 (by omega)]
        exact mkMod8 a.bytes_2 16 hb2a hb2fit (by omega) (by omega))
    (by rw [hs9_reg 11#5 (by decide), hs8_a1, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b2 2 (by omega)]
        exact mkCanR a.bytes_2 16 hb2fit (by omega) hrb2)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10 : CPU, s10 = cpuStep s9 (inst_ld_a4 2#5) := ⟨_, rfl⟩
  rw [← hs10_eq] at hA10
  have hs10_pc : s10.pc = e.base + BitVec.ofNat 64 20 := by rw [hs10_eq, cpuStep_ld_a4, cpuPut_pc, cpuAdvance_pc, hs9_pc, hpc_add]
  have hs10_mem : s10.mem = s8.mem := by rw [hs10_eq, cpuStep_ld_a4]; rw [cpuPut_mem, cpuAdvance_mem, hs9_mem]
  have hs10_reg : ∀ r, r ≠ 14#5 → s10.reg r = s9.reg r := fun r hr => by
    rw [hs10_eq, cpuStep_ld_a4]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs10_a4 : s10.reg 14#5 = read64Mem m (addr (a.bytes_2 + 16)) := by
    rw [hs10_eq, cpuStep_ld_a4]; rw [cpuPut_reg_eq _ _ _ (by decide), hs9_reg 11#5 (by decide), hs8_a1,
      show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_b2 2 (by omega), hs9_mem]
    exact read64Mem_eq_of_mem s8.mem m (a.bytes_2 + 16) hfit_b2_16 fun j hj => by
      have hnw : ¬Within a.out 16 (addr (a.bytes_2 + 16 + j)) := by
        intro ⟨h1, h2⟩
        have hlt : a.bytes_2 + 16 + j < 2 ^ 64 := by unfold Fits at hb2fit; omega
        have ha : (addr (a.bytes_2 + 16 + j)).toNat = a.bytes_2 + 16 + j := by
          dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [ha] at h1 h2; rcases houtap2 with h | h <;> omega
      rw [hs8_out _ hnw, meq0]
  have hs10_code : ∀ i < 36, s10.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs10_mem ▸ hs8_code'
  -- Step 10: c.xor a3, a4
  have hr2_10 : readValue s10.mem s10.pc 2 = 0x8eb9#16 := by
    rw [hs10_pc, readValue_code_2 s10 e.base 36 linkedByte 20 (by omega) hs10_code]; decide
  obtain ⟨m11, hstep10, hB11, hA11⟩ := step_c_xor e m10 s10 hB10 hA10 20 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs10_pc hs10_code hr2_10
  obtain ⟨s11, hs11_eq⟩ : ∃ s11 : CPU, s11 = cpuStep s10 inst_xor := ⟨_, rfl⟩
  rw [← hs11_eq] at hA11
  have hs11_pc : s11.pc = e.base + BitVec.ofNat 64 22 := by rw [hs11_eq, cpuStep_xor, cpuPut_pc, cpuAdvance_pc, hs10_pc, hpc_add]
  have hs11_mem : s11.mem = s8.mem := by rw [hs11_eq, cpuStep_xor]; rw [cpuPut_mem, cpuAdvance_mem, hs10_mem]
  have hs11_reg : ∀ r, r ≠ 13#5 → s11.reg r = s10.reg r := fun r hr => by
    rw [hs11_eq, cpuStep_xor]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs11_a3 : s11.reg 13#5 = read64Mem m (addr (a.bytes_1 + 16)) ^^^ read64Mem m (addr (a.bytes_2 + 16)) := by
    rw [hs11_eq, cpuStep_xor]; rw [cpuPut_reg_eq _ _ _ (by decide), hs10_reg 13#5 (by decide), hs9_a3, hs10_a4]
  have hs11_code : ∀ i < 36, s11.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs11_mem ▸ hs8_code'
  -- Step 11: c.sd a3, 16(a2)
  have hs11_a2 : s11.reg 12#5 = addr a.out := by
    rw [hs11_reg 12#5 (by decide), hs10_reg 12#5 (by decide), hs9_reg 12#5 (by decide), hs8_a2]
  have hr2_11 : readValue s11.mem s11.pc 2 = 0xea14#16 := by
    rw [hs11_pc, readValue_code_2 s11 e.base 36 linkedByte 22 (by omega) hs11_code]; decide
  obtain ⟨m12, hstep11, hB12, hA12⟩ := step_c_sd_a3 e m11 s11 hB11 hA11 22 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs11_pc hs11_code 2#5 16#12 0xea14#16 hr2_11 (by decide)
    (dec_sd_a3_2 m11 hB11) (by decide) (by decide)
    (by rw [hs11_a2, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_out 2 (by omega)]
        exact mkWinR a.out 16 houtfit (by omega) hrwout)
    (by rw [hs11_a2, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_out 2 (by omega)]
        exact mkMod8 a.out 16 houta houtfit (by omega) (by omega))
  obtain ⟨s12, hs12_eq⟩ : ∃ s12 : CPU, s12 = cpuStep s11 (inst_sd_a3 2#5) := ⟨_, rfl⟩
  rw [← hs12_eq] at hA12
  have hs12_pc : s12.pc = e.base + BitVec.ofNat 64 24 := by rw [hs12_eq, cpuStep_sd_a3]; rw [cpuAdvance_pc, hs11_pc, hpc_add]
  have hs12_mem : s12.mem = write64Mem s8.mem (addr (a.out + 16)) (s11.reg 13#5) := by
    rw [hs12_eq, cpuStep_sd_a3]; rw [hs11_mem, hs11_a2, show (2#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 2) by decide, had_out 2 (by omega)]
  have hs12_reg : ∀ r, s12.reg r = s11.reg r := fun r => by rw [hs12_eq, cpuStep_sd_a3]; rfl
  have hs12_out16 : ∀ p, ¬Within (a.out + 16) 8 p → s12.mem p = s8.mem p := fun p hp => by
    rw [hs12_mem, write64Mem_outside _ (a.out + 16) hfit_out_16 _ p hp]
  have hs12_out : ∀ p, ¬Within a.out 24 p → s12.mem p = e.cpu.mem p := fun p hp => by
    rw [hs12_out16 p (fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩), hs8_out p (fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩)]
  have hs12_in16 : ∀ j < 8, s12.mem (addr (a.out + 16 + j)) = m (addr (a.bytes_1 + 16 + j)) ^^^ m (addr (a.bytes_2 + 16 + j)) := by
    intro j hj
    rw [hs12_mem, write64Mem_inside _ (a.out + 16) hfit_out_16 _ j hj, hs11_a3, xor64_extractLsb',
      read64Mem_byte m (a.bytes_1 + 16) hfit_b1_16 j hj, read64Mem_byte m (a.bytes_2 + 16) hfit_b2_16 j hj]
  have hs12_in0 : ∀ j < 8, s12.mem (addr (a.out + j)) = m (addr (a.bytes_1 + j)) ^^^ m (addr (a.bytes_2 + j)) := by
    intro j hj
    have hnw : ¬Within (a.out + 16) 8 (addr (a.out + j)) := by
      intro ⟨h1, _⟩
      have ha : (addr (a.out + j)).toNat = a.out + j := by
        dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)]
      rw [ha] at h1; omega
    rw [hs12_out16 _ hnw, hs8_in0 j hj]
  have hs12_in8 : ∀ j < 8, s12.mem (addr (a.out + 8 + j)) = m (addr (a.bytes_1 + 8 + j)) ^^^ m (addr (a.bytes_2 + 8 + j)) := by
    intro j hj
    have hnw : ¬Within (a.out + 16) 8 (addr (a.out + 8 + j)) := by
      intro ⟨h1, _⟩
      have ha : (addr (a.out + 8 + j)).toNat = a.out + 8 + j := by
        dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)]
      rw [ha] at h1; omega
    rw [hs12_out16 _ hnw, hs8_in8 j hj]
  have hs12_code : ∀ i < 36, s12.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi
    have hnw : ¬Within a.out 24 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have hw32 : Within a.out 32 (e.base + BitVec.ofNat 64 i) := ⟨hw.1, Nat.lt_trans hw.2 (by omega)⟩
      have himg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        have hi64 : i < 2 ^ 64 := by omega
        unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by have := hWinCode.noWrap; omega), htext]; omega
      exact hadm.dataApart _ hw32 himg
    rw [hs12_out _ hnw]; exact hCode i hi
  -- Chunk 3 (off 24): inst 12..15
  have hs12_a0 : s12.reg 10#5 = addr a.bytes_1 := by rw [hs12_reg, hs11_reg 10#5 (by decide), hs10_reg 10#5 (by decide), hs9_reg 10#5 (by decide), hs8_a0]
  have hs12_a1 : s12.reg 11#5 = addr a.bytes_2 := by rw [hs12_reg, hs11_reg 11#5 (by decide), hs10_reg 11#5 (by decide), hs9_reg 11#5 (by decide), hs8_a1]
  have hs12_a2 : s12.reg 12#5 = addr a.out := by rw [hs12_reg, hs11_a2]
  have hr2_12 : readValue s12.mem s12.pc 2 = 0x6d14#16 := by
    rw [hs12_pc, readValue_code_2 s12 e.base 36 linkedByte 24 (by omega) hs12_code]; decide
  obtain ⟨m13, hstep12, hB13, hA13⟩ := step_c_ld_a3 e m12 s12 hB12 hA12 24 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs12_pc hs12_code 3#5 24#12 0x6d14#16 hr2_12 (by decide)
    (dec_ld_a3_3 m12 hB12) (by decide) (by decide)
    (by rw [hs12_a0, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b1 3 (by omega)]
        exact mkWinR a.bytes_1 24 hb1fit (by omega) hrb1)
    (by rw [hs12_a0, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b1 3 (by omega)]
        exact mkMod8 a.bytes_1 24 hb1a hb1fit (by omega) (by omega))
    (by rw [hs12_a0, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b1 3 (by omega)]
        exact mkCanR a.bytes_1 24 hb1fit (by omega) hrb1)
  obtain ⟨s13, hs13_eq⟩ : ∃ s13 : CPU, s13 = cpuStep s12 (inst_ld_a3 3#5) := ⟨_, rfl⟩
  rw [← hs13_eq] at hA13
  have hs13_pc : s13.pc = e.base + BitVec.ofNat 64 26 := by rw [hs13_eq, cpuStep_ld_a3, cpuPut_pc, cpuAdvance_pc, hs12_pc, hpc_add]
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq, cpuStep_ld_a3, cpuPut_mem, cpuAdvance_mem]
  have hs13_reg : ∀ r, r ≠ 13#5 → s13.reg r = s12.reg r := fun r hr => by
    rw [hs13_eq, cpuStep_ld_a3]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs13_a3 : s13.reg 13#5 = read64Mem m (addr (a.bytes_1 + 24)) := by
    rw [hs13_eq, cpuStep_ld_a3]; rw [cpuPut_reg_eq _ _ _ (by decide), hs12_a0,
      show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b1 3 (by omega)]
    exact read64Mem_eq_of_mem s12.mem m (a.bytes_1 + 24) hfit_b1_24 fun j hj => by
      have hnw : ¬Within a.out 24 (addr (a.bytes_1 + 24 + j)) := by
        intro ⟨h1, h2⟩
        have hlt : a.bytes_1 + 24 + j < 2 ^ 64 := by unfold Fits at hb1fit; omega
        have ha : (addr (a.bytes_1 + 24 + j)).toNat = a.bytes_1 + 24 + j := by
          dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [ha] at h1 h2; rcases houtap1 with h | h <;> omega
      rw [hs12_out _ hnw, meq0]
  have hs13_code : ∀ i < 36, s13.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs13_mem ▸ hs12_code
  -- Step 13: c.ld a4, 24(a1)
  have hr2_13 : readValue s13.mem s13.pc 2 = 0x6d98#16 := by
    rw [hs13_pc, readValue_code_2 s13 e.base 36 linkedByte 26 (by omega) hs13_code]; decide
  obtain ⟨m14, hstep13, hB14, hA14⟩ := step_c_ld_a4 e m13 s13 hB13 hA13 26 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs13_pc hs13_code 3#5 24#12 0x6d98#16 hr2_13 (by decide)
    (dec_ld_a4_3 m13 hB13) (by decide) (by decide)
    (by rw [hs13_reg 11#5 (by decide), hs12_a1, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b2 3 (by omega)]
        exact mkWinR a.bytes_2 24 hb2fit (by omega) hrb2)
    (by rw [hs13_reg 11#5 (by decide), hs12_a1, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b2 3 (by omega)]
        exact mkMod8 a.bytes_2 24 hb2a hb2fit (by omega) (by omega))
    (by rw [hs13_reg 11#5 (by decide), hs12_a1, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b2 3 (by omega)]
        exact mkCanR a.bytes_2 24 hb2fit (by omega) hrb2)
  obtain ⟨s14, hs14_eq⟩ : ∃ s14 : CPU, s14 = cpuStep s13 (inst_ld_a4 3#5) := ⟨_, rfl⟩
  rw [← hs14_eq] at hA14
  have hs14_pc : s14.pc = e.base + BitVec.ofNat 64 28 := by rw [hs14_eq, cpuStep_ld_a4, cpuPut_pc, cpuAdvance_pc, hs13_pc, hpc_add]
  have hs14_mem : s14.mem = s12.mem := by rw [hs14_eq, cpuStep_ld_a4]; rw [cpuPut_mem, cpuAdvance_mem, hs13_mem]
  have hs14_reg : ∀ r, r ≠ 14#5 → s14.reg r = s13.reg r := fun r hr => by
    rw [hs14_eq, cpuStep_ld_a4]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs14_a4 : s14.reg 14#5 = read64Mem m (addr (a.bytes_2 + 24)) := by
    rw [hs14_eq, cpuStep_ld_a4]; rw [cpuPut_reg_eq _ _ _ (by decide), hs13_reg 11#5 (by decide), hs12_a1,
      show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_b2 3 (by omega), hs13_mem]
    exact read64Mem_eq_of_mem s12.mem m (a.bytes_2 + 24) hfit_b2_24 fun j hj => by
      have hnw : ¬Within a.out 24 (addr (a.bytes_2 + 24 + j)) := by
        intro ⟨h1, h2⟩
        have hlt : a.bytes_2 + 24 + j < 2 ^ 64 := by unfold Fits at hb2fit; omega
        have ha : (addr (a.bytes_2 + 24 + j)).toNat = a.bytes_2 + 24 + j := by
          dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [ha] at h1 h2; rcases houtap2 with h | h <;> omega
      rw [hs12_out _ hnw, meq0]
  have hs14_code : ∀ i < 36, s14.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs14_mem ▸ hs12_code
  -- Step 14: c.xor a3, a4
  have hr2_14 : readValue s14.mem s14.pc 2 = 0x8eb9#16 := by
    rw [hs14_pc, readValue_code_2 s14 e.base 36 linkedByte 28 (by omega) hs14_code]; decide
  obtain ⟨m15, hstep14, hB15, hA15⟩ := step_c_xor e m14 s14 hB14 hA14 28 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs14_pc hs14_code hr2_14
  obtain ⟨s15, hs15_eq⟩ : ∃ s15 : CPU, s15 = cpuStep s14 inst_xor := ⟨_, rfl⟩
  rw [← hs15_eq] at hA15
  have hs15_pc : s15.pc = e.base + BitVec.ofNat 64 30 := by rw [hs15_eq, cpuStep_xor, cpuPut_pc, cpuAdvance_pc, hs14_pc, hpc_add]
  have hs15_mem : s15.mem = s12.mem := by rw [hs15_eq, cpuStep_xor]; rw [cpuPut_mem, cpuAdvance_mem, hs14_mem]
  have hs15_reg : ∀ r, r ≠ 13#5 → s15.reg r = s14.reg r := fun r hr => by
    rw [hs15_eq, cpuStep_xor]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs15_a3 : s15.reg 13#5 = read64Mem m (addr (a.bytes_1 + 24)) ^^^ read64Mem m (addr (a.bytes_2 + 24)) := by
    rw [hs15_eq, cpuStep_xor]; rw [cpuPut_reg_eq _ _ _ (by decide), hs14_reg 13#5 (by decide), hs13_a3, hs14_a4]
  have hs15_code : ∀ i < 36, s15.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs15_mem ▸ hs12_code
  -- Step 15: c.sd a3, 24(a2)
  have hs15_a2 : s15.reg 12#5 = addr a.out := by
    rw [hs15_reg 12#5 (by decide), hs14_reg 12#5 (by decide), hs13_reg 12#5 (by decide), hs12_a2]
  have hr2_15 : readValue s15.mem s15.pc 2 = 0xee14#16 := by
    rw [hs15_pc, readValue_code_2 s15 e.base 36 linkedByte 30 (by omega) hs15_code]; decide
  obtain ⟨m16, hstep15, hB16, hA16⟩ := step_c_sd_a3 e m15 s15 hB15 hA15 30 (by decide) (by omega)
    hBaseAlign hWinCode hImgRead0 hs15_pc hs15_code 3#5 24#12 0xee14#16 hr2_15 (by decide)
    (dec_sd_a3_3 m15 hB15) (by decide) (by decide)
    (by rw [hs15_a2, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_out 3 (by omega)]
        exact mkWinR a.out 24 houtfit (by omega) hrwout)
    (by rw [hs15_a2, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_out 3 (by omega)]
        exact mkMod8 a.out 24 houta houtfit (by omega) (by omega))
  obtain ⟨s16, hs16_eq⟩ : ∃ s16 : CPU, s16 = cpuStep s15 (inst_sd_a3 3#5) := ⟨_, rfl⟩
  rw [← hs16_eq] at hA16
  have hs16_pc : s16.pc = e.base + BitVec.ofNat 64 32 := by rw [hs16_eq, cpuStep_sd_a3]; rw [cpuAdvance_pc, hs15_pc, hpc_add]
  have hs16_mem : s16.mem = write64Mem s12.mem (addr (a.out + 24)) (s15.reg 13#5) := by
    rw [hs16_eq, cpuStep_sd_a3]; rw [hs15_mem, hs15_a2, show (3#5 : BitVec 5).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide, had_out 3 (by omega)]
  have hs16_reg : ∀ r, s16.reg r = s15.reg r := fun r => by rw [hs16_eq, cpuStep_sd_a3]; rfl
  have hs16_out24 : ∀ p, ¬Within (a.out + 24) 8 p → s16.mem p = s12.mem p := fun p hp => by
    rw [hs16_mem, write64Mem_outside _ (a.out + 24) hfit_out_24 _ p hp]
  have hs16_out : ∀ p, ¬Within a.out 32 p → s16.mem p = e.cpu.mem p := fun p hp => by
    rw [hs16_out24 p (fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩), hs12_out p (fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩)]
  have hs16_in24 : ∀ j < 8, s16.mem (addr (a.out + 24 + j)) = m (addr (a.bytes_1 + 24 + j)) ^^^ m (addr (a.bytes_2 + 24 + j)) := by
    intro j hj
    rw [hs16_mem, write64Mem_inside _ (a.out + 24) hfit_out_24 _ j hj, hs15_a3, xor64_extractLsb',
      read64Mem_byte m (a.bytes_1 + 24) hfit_b1_24 j hj, read64Mem_byte m (a.bytes_2 + 24) hfit_b2_24 j hj]
  have hs16_in0 : ∀ j < 8, s16.mem (addr (a.out + j)) = m (addr (a.bytes_1 + j)) ^^^ m (addr (a.bytes_2 + j)) := by
    intro j hj
    have hnw : ¬Within (a.out + 24) 8 (addr (a.out + j)) := by
      intro ⟨h1, _⟩
      have ha : (addr (a.out + j)).toNat = a.out + j := by
        dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)]
      rw [ha] at h1; omega
    rw [hs16_out24 _ hnw, hs12_in0 j hj]
  have hs16_in8 : ∀ j < 8, s16.mem (addr (a.out + 8 + j)) = m (addr (a.bytes_1 + 8 + j)) ^^^ m (addr (a.bytes_2 + 8 + j)) := by
    intro j hj
    have hnw : ¬Within (a.out + 24) 8 (addr (a.out + 8 + j)) := by
      intro ⟨h1, _⟩
      have ha : (addr (a.out + 8 + j)).toNat = a.out + 8 + j := by
        dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)]
      rw [ha] at h1; omega
    rw [hs16_out24 _ hnw, hs12_in8 j hj]
  have hs16_in16 : ∀ j < 8, s16.mem (addr (a.out + 16 + j)) = m (addr (a.bytes_1 + 16 + j)) ^^^ m (addr (a.bytes_2 + 16 + j)) := by
    intro j hj
    have hnw : ¬Within (a.out + 24) 8 (addr (a.out + 16 + j)) := by
      intro ⟨h1, _⟩
      have ha : (addr (a.out + 16 + j)).toNat = a.out + 16 + j := by
        dsimp only [addr, Lantern.Reference.addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)]
      rw [ha] at h1; omega
    rw [hs16_out24 _ hnw, hs12_in16 j hj]
  have hs16_code : ∀ i < 36, s16.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := by
    intro i hi
    have hnw : ¬Within a.out 32 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      have himg : Contract.image e (e.base + BitVec.ofNat 64 i) := by
        change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
        have hi64 : i < 2 ^ 64 := by omega
        unfold Within; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
          Nat.mod_eq_of_lt (by have := hWinCode.noWrap; omega), htext]; omega
      exact hadm.dataApart _ hw himg
    rw [hs16_out _ hnw]; exact hCode i hi
  -- Step 16: c.li a0, 0
  obtain ⟨m17, hstep16, hB17, hA17⟩ := step_c_li0 e m16 s16 hB16 hA16
    hBaseAlign hWinCode hImgRead0 hs16_pc hs16_code
  obtain ⟨s17, hs17_eq⟩ : ∃ s17 : CPU, s17 = cpuStep s16 inst_li0 := ⟨_, rfl⟩
  rw [← hs17_eq] at hA17
  have hs17_pc : s17.pc = e.base + BitVec.ofNat 64 34 := by rw [hs17_eq, cpuStep_li0, cpuPut_pc, cpuAdvance_pc, hs16_pc, hpc_add]
  have hs17_mem : s17.mem = s16.mem := by rw [hs17_eq, cpuStep_li0, cpuPut_mem, cpuAdvance_mem]
  have hs17_reg : ∀ r, r ≠ 10#5 → s17.reg r = s16.reg r := fun r hr => by
    rw [hs17_eq, cpuStep_li0]; rw [cpuPut_reg_ne _ _ _ _ hr, cpuAdvance_reg]
  have hs17_a0 : s17.reg 10#5 = 0#64 := by rw [hs17_eq, cpuStep_li0]; rw [cpuPut_reg_eq _ _ _ (by decide)]
  have hs17_code : ∀ i < 36, s17.mem (e.base + BitVec.ofNat 64 i) = linkedByte i := hs17_mem ▸ hs16_code
  have hs17_ra_eq : s17.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs17_reg 1#5 (by decide), hs16_reg 1#5, hs15_reg 1#5 (by decide), hs14_reg 1#5 (by decide),
      hs13_reg 1#5 (by decide), hs12_reg 1#5, hs11_reg 1#5 (by decide), hs10_reg 1#5 (by decide),
      hs9_reg 1#5 (by decide), hs8_reg 1#5, hs7_reg 1#5 (by decide), hs6_reg 1#5 (by decide),
      hs5_reg 1#5 (by decide), hs4_reg 1#5, hs3_reg 1#5 (by decide), hs2_reg 1#5 (by decide),
      hs1_reg 1#5 (by decide)]
  have hs17_ra_even : (s17.reg 1#5).toNat % 2 = 0 := by rw [hs17_ra_eq]; exact hadm.raEven
  -- Step 17: c.jr ra
  obtain ⟨m18, hstep17, _hB18, hA18⟩ := step_c_jr e m17 s17 hB17 hA17
    hBaseAlign hWinCode hImgRead0 hs17_pc hs17_code hs17_ra_even
  obtain ⟨s18, hs18_eq⟩ : ∃ s18 : CPU, s18 = cpuStep s17 inst_jr := ⟨_, rfl⟩
  rw [← hs18_eq] at hA18
  have hs18_pc : s18.pc = e.cpu.reg 1#5 := by
    rw [hs18_eq, cpuStep_jr]; rw [hs17_ra_eq]; exact mask1_eq_of_even _ hadm.raEven
  have hs18_mem : s18.mem = s16.mem := by rw [hs18_eq, cpuStep_jr]; rw [hs17_mem]
  have hs18_reg : ∀ r, s18.reg r = s17.reg r := fun r => by rw [hs18_eq, cpuStep_jr]; rfl
  -- Assemble SailWalk
  let evs : List Event :=
    [⟨e.cpu.pc, e.cpu.reg 2#5, dataAccessesAt e.cpu (inst_ld_a3 0#5), none⟩,
     ⟨s1.pc, s1.reg 2#5, dataAccessesAt s1 (inst_ld_a4 0#5), none⟩,
     ⟨s2.pc, s2.reg 2#5, dataAccessesAt s2 inst_xor, none⟩,
     ⟨s3.pc, s3.reg 2#5, dataAccessesAt s3 (inst_sd_a3 0#5), none⟩,
     ⟨s4.pc, s4.reg 2#5, dataAccessesAt s4 (inst_ld_a3 1#5), none⟩,
     ⟨s5.pc, s5.reg 2#5, dataAccessesAt s5 (inst_ld_a4 1#5), none⟩,
     ⟨s6.pc, s6.reg 2#5, dataAccessesAt s6 inst_xor, none⟩,
     ⟨s7.pc, s7.reg 2#5, dataAccessesAt s7 (inst_sd_a3 1#5), none⟩,
     ⟨s8.pc, s8.reg 2#5, dataAccessesAt s8 (inst_ld_a3 2#5), none⟩,
     ⟨s9.pc, s9.reg 2#5, dataAccessesAt s9 (inst_ld_a4 2#5), none⟩,
     ⟨s10.pc, s10.reg 2#5, dataAccessesAt s10 inst_xor, none⟩,
     ⟨s11.pc, s11.reg 2#5, dataAccessesAt s11 (inst_sd_a3 2#5), none⟩,
     ⟨s12.pc, s12.reg 2#5, dataAccessesAt s12 (inst_ld_a3 3#5), none⟩,
     ⟨s13.pc, s13.reg 2#5, dataAccessesAt s13 (inst_ld_a4 3#5), none⟩,
     ⟨s14.pc, s14.reg 2#5, dataAccessesAt s14 inst_xor, none⟩,
     ⟨s15.pc, s15.reg 2#5, dataAccessesAt s15 (inst_sd_a3 3#5), none⟩,
     ⟨s16.pc, s16.reg 2#5, dataAccessesAt s16 inst_li0, none⟩,
     ⟨s17.pc, s17.reg 2#5, dataAccessesAt s17 inst_jr, none⟩]
  have hwalk : SailWalk e.canRead e.sail e.cpu m18 s18 evs :=
    .step rfl hstep0 hs1_eq hA1 (.step rfl hstep1 hs2_eq hA2 (.step rfl hstep2 hs3_eq hA3
      (.step rfl hstep3 hs4_eq hA4 (.step rfl hstep4 hs5_eq hA5 (.step rfl hstep5 hs6_eq hA6
      (.step rfl hstep6 hs7_eq hA7 (.step rfl hstep7 hs8_eq hA8 (.step rfl hstep8 hs9_eq hA9
      (.step rfl hstep9 hs10_eq hA10 (.step rfl hstep10 hs11_eq hA11 (.step rfl hstep11 hs12_eq hA12
      (.step rfl hstep12 hs13_eq hA13 (.step rfl hstep13 hs14_eq hA14 (.step rfl hstep14 hs15_eq hA15
      (.step rfl hstep15 hs16_eq hA16 (.step rfl hstep16 hs17_eq hA17
      (.last rfl hstep17 hs18_eq hA18)))))))))))))))))
  have hstatus : (s18.reg 10#5).toNat = Status.OK := by rw [hs18_reg 10#5, hs17_a0]; rfl
  have hres : spec.result m a (project e s18 evs).status (project e s18 evs).after := by
    refine ⟨hstatus, ?_⟩
    rw [holdsBytes_xorBytesArray_iff]
    intro i
    change s18.mem (addr (a.out + i.val)) = m (addr (a.bytes_1 + i.val)) ^^^ m (addr (a.bytes_2 + i.val))
    rw [hs18_mem]
    by_cases h8 : i.val < 8
    · exact hs16_in0 i.val h8
    · by_cases h16 : i.val < 16
      · have hj : i.val - 8 < 8 := by omega
        have ha1 : a.out + i.val = a.out + 8 + (i.val - 8) := by omega
        have ha2 : a.bytes_1 + i.val = a.bytes_1 + 8 + (i.val - 8) := by omega
        have ha3 : a.bytes_2 + i.val = a.bytes_2 + 8 + (i.val - 8) := by omega
        rw [ha1, ha2, ha3, hs16_in8 (i.val - 8) hj]
      · by_cases h24 : i.val < 24
        · have hj : i.val - 16 < 8 := by omega
          have ha1 : a.out + i.val = a.out + 16 + (i.val - 16) := by omega
          have ha2 : a.bytes_1 + i.val = a.bytes_1 + 16 + (i.val - 16) := by omega
          have ha3 : a.bytes_2 + i.val = a.bytes_2 + 16 + (i.val - 16) := by omega
          rw [ha1, ha2, ha3, hs16_in16 (i.val - 16) hj]
        · have hj : i.val - 24 < 8 := by omega
          have ha1 : a.out + i.val = a.out + 24 + (i.val - 24) := by omega
          have ha2 : a.bytes_1 + i.val = a.bytes_1 + 24 + (i.val - 24) := by omega
          have ha3 : a.bytes_2 + i.val = a.bytes_2 + 24 + (i.val - 24) := by omega
          rw [ha1, ha2, ha3, hs16_in24 (i.val - 24) hj]
  have hpres : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬Contract.stack e p → (project e s18 evs).after p = m p := by
    intro p hnw _ _
    change s18.mem p = m p
    rw [hs18_mem, hs16_out p hnw, hadm.memory]
  have hret : Returned e ⟨m18, s18⟩ := by
    refine ⟨hs18_pc, ?_⟩
    intro r hr
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne14 : BitVec.ofNat 5 r ≠ 14#5 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    change s18.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
    rw [hs18_reg, hs17_reg _ hne10, hs16_reg, hs15_reg _ hne13, hs14_reg _ hne14, hs13_reg _ hne13,
      hs12_reg, hs11_reg _ hne13, hs10_reg _ hne14, hs9_reg _ hne13, hs8_reg, hs7_reg _ hne13,
      hs6_reg _ hne14, hs5_reg _ hne13, hs4_reg, hs3_reg _ hne13, hs2_reg _ hne14, hs1_reg _ hne13]
  -- Trace projection
  have hda0  : dataAccessesAt e.cpu (inst_ld_a3 0#5) = [⟨false, addr a.bytes_1, 8⟩] := by simp [dataAccessesAt, ha0]
  have hda1  : dataAccessesAt s1 (inst_ld_a4 0#5)    = [⟨false, addr a.bytes_2, 8⟩] := by simp [dataAccessesAt, hs1_reg 11#5 (by decide), ha1]
  have hda2  : dataAccessesAt s2 inst_xor            = [] := rfl
  have hda3  : dataAccessesAt s3 (inst_sd_a3 0#5)    = [⟨true, addr a.out, 8⟩] := by simp [dataAccessesAt, hs3_a2]
  have hda4  : dataAccessesAt s4 (inst_ld_a3 1#5)    = [⟨false, addr (a.bytes_1 + 8), 8⟩] := by
    simp [dataAccessesAt, hs4_a0, had_b1 1 (by omega)]
  have hda5  : dataAccessesAt s5 (inst_ld_a4 1#5)    = [⟨false, addr (a.bytes_2 + 8), 8⟩] := by
    simp [dataAccessesAt, hs5_reg 11#5 (by decide), hs4_a1, had_b2 1 (by omega)]
  have hda6  : dataAccessesAt s6 inst_xor            = [] := rfl
  have hda7  : dataAccessesAt s7 (inst_sd_a3 1#5)    = [⟨true, addr (a.out + 8), 8⟩] := by
    simp [dataAccessesAt, hs7_a2, had_out 1 (by omega)]
  have hda8  : dataAccessesAt s8 (inst_ld_a3 2#5)    = [⟨false, addr (a.bytes_1 + 16), 8⟩] := by
    simp [dataAccessesAt, hs8_a0, had_b1 2 (by omega)]
  have hda9  : dataAccessesAt s9 (inst_ld_a4 2#5)    = [⟨false, addr (a.bytes_2 + 16), 8⟩] := by
    simp [dataAccessesAt, hs9_reg 11#5 (by decide), hs8_a1, had_b2 2 (by omega)]
  have hda10 : dataAccessesAt s10 inst_xor           = [] := rfl
  have hda11 : dataAccessesAt s11 (inst_sd_a3 2#5)   = [⟨true, addr (a.out + 16), 8⟩] := by
    simp [dataAccessesAt, hs11_a2, had_out 2 (by omega)]
  have hda12 : dataAccessesAt s12 (inst_ld_a3 3#5)   = [⟨false, addr (a.bytes_1 + 24), 8⟩] := by
    simp [dataAccessesAt, hs12_a0, had_b1 3 (by omega)]
  have hda13 : dataAccessesAt s13 (inst_ld_a4 3#5)   = [⟨false, addr (a.bytes_2 + 24), 8⟩] := by
    simp [dataAccessesAt, hs13_reg 11#5 (by decide), hs12_a1, had_b2 3 (by omega)]
  have hda14 : dataAccessesAt s14 inst_xor           = [] := rfl
  have hda15 : dataAccessesAt s15 (inst_sd_a3 3#5)   = [⟨true, addr (a.out + 24), 8⟩] := by
    simp [dataAccessesAt, hs15_a2, had_out 3 (by omega)]
  have hda16 : dataAccessesAt s16 inst_li0           = [] := rfl
  have hda17 : dataAccessesAt s17 inst_jr            = [] := rfl
  have hfl : evs.flatMap Event.accesses =
      [⟨false, addr a.bytes_1, 8⟩, ⟨false, addr a.bytes_2, 8⟩, ⟨true, addr a.out, 8⟩,
       ⟨false, addr (a.bytes_1 + 8), 8⟩, ⟨false, addr (a.bytes_2 + 8), 8⟩, ⟨true, addr (a.out + 8), 8⟩,
       ⟨false, addr (a.bytes_1 + 16), 8⟩, ⟨false, addr (a.bytes_2 + 16), 8⟩, ⟨true, addr (a.out + 16), 8⟩,
       ⟨false, addr (a.bytes_1 + 24), 8⟩, ⟨false, addr (a.bytes_2 + 24), 8⟩, ⟨true, addr (a.out + 24), 8⟩] := by
    simp [evs, hda0, hda1, hda2, hda3, hda4, hda5, hda6, hda7, hda8, hda9, hda10, hda11,
      hda12, hda13, hda14, hda15, hda16, hda17]
  have hreads_eq : (project e s18 evs).reads =
      ((List.range 8).map (fun j => addr a.bytes_1 + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr a.bytes_2 + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_1 + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_2 + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_1 + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_2 + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_1 + 24) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.bytes_2 + 24) + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) := by
    dsimp only [project, Contract.dataBytes]
    rw [hfl]
    simp only [List.filter_cons, List.filter_nil, ↓reduceIte,
      beq_self_eq_true, List.flatMap_cons,
      DataAccess.addresses, List.append_assoc]
    rfl
  have hwrites_eq : (project e s18 evs).writes =
      ((List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 8) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 16) + BitVec.ofNat 64 j) ++
       (List.range 8).map (fun j => addr (a.out + 24) + BitVec.ofNat 64 j)).filter
        (nonStackImageFilter e) := by
    dsimp only [project, Contract.dataBytes]
    rw [hfl]
    simp only [List.filter_cons, List.filter_nil, ↓reduceIte,
      beq_self_eq_true, List.append_assoc]
    rfl
  have hcalls_eq : (project e s18 evs).calls = [] := by
    simp [project, Contract.calls, evs]
  have hsp_all : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2#5 := by
    intro ev hev
    have h2 : s1.reg 2#5 = e.cpu.reg 2#5 := hs1_reg 2#5 (by decide)
    have h3 : s2.reg 2#5 = e.cpu.reg 2#5 := (hs2_reg 2#5 (by decide)).trans h2
    have h4 : s3.reg 2#5 = e.cpu.reg 2#5 := (hs3_reg 2#5 (by decide)).trans h3
    have h5 : s4.reg 2#5 = e.cpu.reg 2#5 := (hs4_reg 2#5).trans h4
    have h6 : s5.reg 2#5 = e.cpu.reg 2#5 := (hs5_reg 2#5 (by decide)).trans h5
    have h7 : s6.reg 2#5 = e.cpu.reg 2#5 := (hs6_reg 2#5 (by decide)).trans h6
    have h8 : s7.reg 2#5 = e.cpu.reg 2#5 := (hs7_reg 2#5 (by decide)).trans h7
    have h9 : s8.reg 2#5 = e.cpu.reg 2#5 := (hs8_reg 2#5).trans h8
    have h10 : s9.reg 2#5 = e.cpu.reg 2#5 := (hs9_reg 2#5 (by decide)).trans h9
    have h11 : s10.reg 2#5 = e.cpu.reg 2#5 := (hs10_reg 2#5 (by decide)).trans h10
    have h12 : s11.reg 2#5 = e.cpu.reg 2#5 := (hs11_reg 2#5 (by decide)).trans h11
    have h13 : s12.reg 2#5 = e.cpu.reg 2#5 := (hs12_reg 2#5).trans h12
    have h14 : s13.reg 2#5 = e.cpu.reg 2#5 := (hs13_reg 2#5 (by decide)).trans h13
    have h15 : s14.reg 2#5 = e.cpu.reg 2#5 := (hs14_reg 2#5 (by decide)).trans h14
    have h16 : s15.reg 2#5 = e.cpu.reg 2#5 := (hs15_reg 2#5 (by decide)).trans h15
    have h17 : s16.reg 2#5 = e.cpu.reg 2#5 := (hs16_reg 2#5).trans h16
    have h18 : s17.reg 2#5 = e.cpu.reg 2#5 := (hs17_reg 2#5 (by decide)).trans h17
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
  have hstk0 : (project e s18 evs).stack = 0 := by apply stackUse_eq_zero_of_sp; exact hsp_all
  have hreads_ok : ∀ p ∈ (project e s18 evs).reads, spec.readable m a p ∨ spec.writable m a p := by
    intro p hp
    rw [hreads_eq, List.mem_filter] at hp
    have hp1 := hp.1
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp1
    rcases hp1 with (((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
      ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 0) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 0) (by omega) hj))
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 8) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 8) (by omega) hj))
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 16) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 16) (by omega) hj))
    · exact Or.inl (Or.inl (addr_within_sub hb1fit (off := 24) (by omega) hj))
    · exact Or.inl (Or.inr (addr_within_sub hb2fit (off := 24) (by omega) hj))
  have hwrites_ok : ∀ p ∈ (project e s18 evs).writes, spec.writable m a p := by
    intro p hp
    rw [hwrites_eq, List.mem_filter] at hp
    have hp1 := hp.1
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp1
    rcases hp1 with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact addr_within_sub houtfit (off := 0) (by omega) hj
    · exact addr_within_sub houtfit (off := 8) (by omega) hj
    · exact addr_within_sub houtfit (off := 16) (by omega) hj
    · exact addr_within_sub houtfit (off := 24) (by omega) hj
  refine ⟨m18, s18, evs, hwalk, ?_, hret, hreads_eq, hwrites_eq, hcalls_eq, rfl, rfl⟩
  exact
    { result := hres
      writes := fun p hp => Or.inl (hwrites_ok p hp)
      reads := fun p hp => (hreads_ok p hp).elim Or.inl (fun hw => Or.inr (Or.inl hw))
      unchanged := hpres
      rollback := fun h => absurd hstatus h
      noFailedEffects := fun h => absurd hstatus h
      calls := by rw [hcalls_eq]; simp
      stack := by rw [hstk0]; exact Nat.le_refl _
      steps := by simp [project, evs, stepBound]
      effects := rfl }

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨fSail, fCpu, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨⟨fSail, fCpu⟩, project e fCpu evs, evs, ?_, rfl⟩, ?_⟩
  · rw [hfix.2.2.2.2.2.2.2.2]; exact hwalk
  · rintro ⟨fSail', fCpu'⟩ run' ⟨evs', hw', hproj⟩
    rw [hfix.2.2.2.2.2.2.2.2] at hw'
    obtain ⟨rfl, hcpu, rfl⟩ := SailWalk.unique hwalk hw'
    cases hcpu
    rw [hproj]
    exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _ hex1 hex2
  obtain ⟨m1', f1', evs1, hwalk1, _, _, hrd1, hwr1, hcl1, heff1, hst1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨m2', f2', evs2, hwalk2, _, _, hrd2, hwr2, hcl2, heff2, hst2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  rw [hfix1.2.2.2.2.2.2.2.2] at hw1'
  rw [hfix2.2.2.2.2.2.2.2.2] at hw2'
  obtain ⟨rfl, hcpu1, rfl⟩ := SailWalk.unique hwalk1 hw1'
  obtain ⟨rfl, hcpu2, rfl⟩ := SailWalk.unique hwalk2 hw2'
  have hfilt : nonStackImageFilter e₁ = nonStackImageFilter e₂ := nonStackImageFilter_eq hpub
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcpu1, ← hcpu2, hrd1, hrd2, hfilt]
  · rw [← hcpu1, ← hcpu2, hwr1, hwr2, hfilt]
  · rw [← hcpu1, ← hcpu2]; exact hcl1.trans hcl2.symm
  · exact heff1.trans heff2.symm
  · exact hst1.trans hst2.symm

namespace Witness

private theorem pairwise_range_map (base n : Nat) :
    ((List.range n).map (base + ·)).Pairwise (fun x y => (x == y) = false) := by
  have hr : ∀ k, ((List.range k).map (base + ·)).Pairwise (fun x y => x < y) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.pairwise_append]
      refine ⟨ih, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨i, hi, rfl⟩
      simp only [List.mem_singleton] at hy
      rcases hy with ⟨a, rfl, rfl⟩; omega
  exact (hr n).imp (fun {x y} h => by simp; omega)

private def nvBase : Addr := 0x80001000#64
private def nvArgs : Args := ⟨0x80020000, 0x80020100, 0x80020200⟩
private def nvSp : Addr := 0x80010000#64
private def nvRa : Addr := 0x80004000#64

private def nvMem (p : Addr) : BitVec 8 :=
  if _h : 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 36 then
    linkedByte (p.toNat - 0x80001000)
  else if Within nvArgs.bytes_1 32 p then 0x55#8
  else if Within nvArgs.bytes_2 32 p then 0xaa#8
  else 0#8

private def nvRegFn (r : Reg) : Addr :=
  if r = 1#5 then nvRa
  else if r = 2#5 then nvSp
  else if r = 10#5 then addr nvArgs.bytes_1
  else if r = 11#5 then addr nvArgs.bytes_2
  else if r = 12#5 then addr nvArgs.out
  else 0#64

private def nvCpu : CPU :=
  { pc := nvBase, regs := nvRegFn, mem := nvMem }

private def nvCanRead (p : Addr) (n : Nat) : Bool :=
  (0x80001000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80001024) ∨
  (0x80020000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020020) ∨
  (0x80020100 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020120) ∨
  (0x80020200 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020220)

private def nvCanWrite (p : Addr) (n : Nat) : Bool :=
  0x80020200 ≤ p.toNat ∧ p.toNat + n ≤ 0x80020220

private def nvAddrs : List Nat :=
  ((List.range 36).map (0x80001000 + ·)) ++
  ((List.range 32).map (0x80020000 + ·)) ++
  ((List.range 32).map (0x80020100 + ·)) ++
  ((List.range 32).map (0x80020200 + ·))

private def nvInitMem : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (nvAddrs.map fun p => (p, nvMem (BitVec.ofNat 64 p)))

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvInitMem

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  have hboard : ScalarBoard nvSail := scalarStateInit_board nvCpu.pc nvCpu.reg nvInitMem
  have hregs : RegistersAgree nvSail nvCpu := scalarStateInit_regsAgree nvCpu nvInitMem
  have hnodup : nvAddrs.Pairwise (fun x y => (x == y) = false) := by
    dsimp only [nvAddrs]
    rw [List.pairwise_append]
    refine ⟨?_, pairwise_range_map 0x80020200 32, fun x hx y hy => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, pairwise_range_map 0x80020100 32, fun x hx y hy => ?_⟩
      · rw [List.pairwise_append]
        refine ⟨pairwise_range_map 0x80001000 36, pairwise_range_map 0x80020000 32, fun x hx y hy => ?_⟩
        simp only [List.mem_map, List.mem_range] at hx hy
        rcases hx with ⟨i, hi, rfl⟩; rcases hy with ⟨j, hj, rfl⟩
        simp; omega
      · simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
        rcases hy with ⟨j, hj, rfl⟩
        rcases hx with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> (simp; omega)
    · simp only [List.mem_append, List.mem_map, List.mem_range] at hx hy
      rcases hy with ⟨j, hj, rfl⟩
      rcases hx with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> (simp; omega)
  have hram : RAMAgrees nvCanRead nvMem nvSail := by
    intro p hp
    have hmem_eq : nvSail.mem = nvInitMem := rfl
    rw [hmem_eq]
    have hpair : (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))).Pairwise
        (fun a b => (a.1 == b.1) = false) := by
      rw [List.pairwise_map]; exact hnodup
    have hmem : p.toNat ∈ nvAddrs := by
      dsimp only [nvCanRead] at hp
      rw [decide_eq_true_eq] at hp
      dsimp only [nvAddrs]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      rcases hp with h | h | h | h
      · left; left; left; exact ⟨p.toNat - 0x80001000, by omega, by omega⟩
      · left; left; right; exact ⟨p.toNat - 0x80020000, by omega, by omega⟩
      · left; right; exact ⟨p.toNat - 0x80020100, by omega, by omega⟩
      · right; exact ⟨p.toNat - 0x80020200, by omega, by omega⟩
    have hkv : (p.toNat, nvMem (BitVec.ofNat 64 p.toNat)) ∈
        nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q)) :=
      List.mem_map.mpr ⟨p.toNat, hmem, rfl⟩
    have hp_eq : BitVec.ofNat 64 p.toNat = p := by simp
    have hmap : nvInitMem.get? p.toNat =
        (Std.ExtHashMap.ofList (nvAddrs.map fun q => (q, nvMem (BitVec.ofNat 64 q))))[p.toNat]? := rfl
    rw [hmap, Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv]
    simp [hp_eq]
  let e : Contract.Env :=
    { sail := nvSail
      cpu := nvCpu
      base := nvBase
      textBytes := 36
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := StateAgrees nvCanRead nvSail nvCpu
      board := ScalarBoard nvSail
      placed := Loaded nvBase nvCpu
      imageRead := ∀ p, Within nvBase.toNat 36 p → nvCanRead p 1 = true
      canRead := nvCanRead
      canWrite := nvCanWrite
      execRun := SailWalk nvCanRead }
  have hplaced : Loaded nvBase nvCpu := by
    refine ⟨⟨by decide, by decide⟩, by decide, fun i hi => ?_⟩
    have hi36 : i < 36 := by simpa [bytes0_size] using hi
    have hadd : (nvBase + BitVec.ofNat 64 i).toNat = 0x80001000 + i := by
      simp [nvBase, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x80001000 + i < 2 ^ 64)]
    change nvMem (nvBase + BitVec.ofNat 64 i) = linkedByte i
    dsimp only [nvMem]
    split
    · rw [hadd, show 0x80001000 + i - 0x80001000 = i by omega]
    · exfalso; rw [hadd] at *; omega
  have himg : ∀ p, Within nvBase.toNat 36 p → nvCanRead p 1 = true := by
    intro p hp
    unfold Within at hp
    change 0x80001000 ≤ p.toNat ∧ p.toNat < 0x80001000 + 36 at hp
    dsimp only [nvCanRead]
    rw [decide_eq_true_eq]
    exact Or.inl ⟨hp.1, by omega⟩
  have hrw : ∀ a, nvCanRead a 1 = true → RAMWindow a 1 := by
    intro a ha
    dsimp only [nvCanRead] at ha
    rw [decide_eq_true_eq] at ha
    unfold RAMWindow
    rcases ha with h | h | h | h <;> exact ⟨by omega, by omega⟩
  have hent : spec.entry nvMem nvArgs := by
    refine ⟨by decide, by unfold Fits; dsimp only [nvArgs]; omega,
      by decide, by unfold Fits; dsimp only [nvArgs]; omega,
      by decide, by unfold Fits; dsimp only [nvArgs]; omega,
      Or.inr (by dsimp only [nvArgs]; omega),
      Or.inr (by dsimp only [nvArgs]; omega)⟩
  refine ⟨e, nvMem, nvArgs, hent, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrw, rfl⟩, ?_⟩⟩
  refine
    { view := ⟨hregs, hram⟩
      board := hboard
      placed := hplaced
      imageRead := himg
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [argsList, List.length_cons, List.length_nil] at hi
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => omega
      argFit := fun x hx => by simp [argsList, nvArgs] at hx; rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      dataApart := fun p hp hc => by
        have hp' : Within nvArgs.out 32 p := hp
        unfold Within at hp'; dsimp only [nvArgs] at hp'
        have hc' : Within nvBase.toNat 36 p := hc
        unfold Within at hc'; dsimp only [nvBase] at hc'
        rw [show (0x80001000#64).toNat = 0x80001000 from rfl] at hc'
        omega
      stackPerm := fun p hp => by
        simp only [Contract.stack, e, nvCpu, CPU.reg, nvRegFn, nvSp] at hp
        omega
      readPerm := fun p hp => by
        rcases hp with h | h
        · have h' : Within nvArgs.bytes_1 32 p := h
          unfold Within at h'; dsimp only [nvArgs] at h'
          dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inl ⟨h'.1, by omega⟩)
        · have h' : Within nvArgs.bytes_2 32 p := h
          unfold Within at h'; dsimp only [nvArgs] at h'
          dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inr (Or.inl ⟨h'.1, by omega⟩))
      writePerm := fun p hp => by
        have h' : Within nvArgs.out 32 p := hp
        unfold Within at h'; dsimp only [nvArgs] at h'
        refine ⟨?_, ?_⟩
        · dsimp only [e, nvCanRead]
          rw [decide_eq_true_eq]
          exact Or.inr (Or.inr (Or.inr ⟨h'.1, by omega⟩))
        · dsimp only [e, nvCanWrite]
          rw [decide_eq_true_eq]
          exact ⟨h'.1, by omega⟩ }

end Witness

end Lantern.Proofs.RISCV64.lantern_xor

namespace Lantern.RISCV64.lantern_xor

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Xor.Args :=
  Lantern.Proofs.RISCV64.lantern_xor.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Xor.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_xor.stepBound

theorem equal : Lantern.Reference.Xor.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_xor.equal

theorem publicTrace : Lantern.Reference.Xor.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_xor.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Xor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_xor.Witness.nonVacuity

end Lantern.RISCV64.lantern_xor
end
