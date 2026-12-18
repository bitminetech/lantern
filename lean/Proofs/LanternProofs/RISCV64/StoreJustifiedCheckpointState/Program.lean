import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_node_aggregate.Retire
import LanternProofs.StoreJustifiedCheckpointState
import LanternModels.RISCV64.lantern_store_justified_checkpoint_stateImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.StoreJustifiedCheckpointState

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)

open lantern_seen_size (cLi cAddi cMv cAdd)
open lantern_zero_deltas (cjump)

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm,.Regidx rs,_,true,1)) =>
      [⟨false,s.reg rs + imm.signExtend 64,1⟩]
  | op => lantern_store_size.accesses s op

abbrev immediate (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))

abbrev byteAtReg (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, true, 1))

abbrev cLui (rd : Reg) (v : BitVec 6) : instruction := .Make_instruction_C (.C_LUI (v, .Regidx rd))

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_C (.C_LUI (imm,.Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (((imm.signExtend 20) +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rd,.Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_MV (.Regidx rd,.Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs)
  | .Make_instruction_C (.C_ADDI (imm,.Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_C (.C_J d) =>
      { s with pc := s.pc + (d.append (0#1)).signExtend 64 }
  | .Make_instruction_I (.ITYPE (imm,.Regidx rs,.Regidx rd,.ORI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs ||| imm.signExtend 64)
  | .Make_instruction_L (.LOAD (imm,.Regidx rs,.Regidx rd,true,1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU)) =>
      if decide ((s.reg y).toNat ≤ (s.reg x).toNat) then {s with pc := s.pc + v.signExtend 64}
      else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& imm.signExtend 64)
  | .Make_instruction_U (.UTYPE (imm,.Regidx rd,.LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev contract := spec

abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rd, .Regidx base, 8))


def lengthOf (p : Preset) := if p = .mainnet then 272 else 268
def physical (p : Preset) (k : Nat) :=
  if k < 14 then k else if k < 28 then (if p = .mainnet then 14 else 12)+(k-14)
  else (if p = .mainnet then 28 else 24)+(k-28)
def rawImage : Preset → ByteArray
  | .mainnet => lantern_store_justified_checkpoint_state.bytes0
  | .minimal => lantern_store_justified_checkpoint_state.bytes1

def offset (p : Preset) := GetTotalActiveBalance.validatorsOffset p
def bits (p : Preset) : BitVec 6 := if p = .mainnet then 5 else 3

theorem bodySize (p : Preset) : (rawImage p).size = lengthOf p := by cases p <;> decide

def relocs : List Relocation := [
  ⟨0x28, ".local+0x10c", "R_RISCV_BRANCH"⟩,
  ⟨0x3a, ".local+0x72", "R_RISCV_BRANCH"⟩,
  ⟨0x44, ".local+0x5a", "R_RISCV_BRANCH"⟩,
  ⟨0x4c, ".local+0x5a", "R_RISCV_BRANCH"⟩,
  ⟨0x54, ".local+0x5a", "R_RISCV_BRANCH"⟩,
  ⟨0x5a, ".local+0x6a", "R_RISCV_BRANCH"⟩,
  ⟨0x64, ".local+0x108", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x3a", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x7a, ".local+0x80", "R_RISCV_BRANCH"⟩,
  ⟨0x86, ".local+0xd4", "R_RISCV_BRANCH"⟩,
  ⟨0x94, ".local+0xc4", "R_RISCV_BRANCH"⟩,
  ⟨0x9e, ".local+0xb4", "R_RISCV_BRANCH"⟩,
  ⟨0xa6, ".local+0xb4", "R_RISCV_BRANCH"⟩,
  ⟨0xae, ".local+0xb4", "R_RISCV_BRANCH"⟩,
  ⟨0xd2, ".local+0x86", "R_RISCV_RVC_JUMP"⟩
]
def smallRelocs : List Relocation := [
  ⟨0x24, ".local+0x108", "R_RISCV_BRANCH"⟩,
  ⟨0x36, ".local+0x6e", "R_RISCV_BRANCH"⟩,
  ⟨0x40, ".local+0x56", "R_RISCV_BRANCH"⟩,
  ⟨0x48, ".local+0x56", "R_RISCV_BRANCH"⟩,
  ⟨0x50, ".local+0x56", "R_RISCV_BRANCH"⟩,
  ⟨0x56, ".local+0x66", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x104", "R_RISCV_BRANCH"⟩,
  ⟨0x6c, ".local+0x36", "R_RISCV_RVC_JUMP"⟩,
  ⟨0x76, ".local+0x7c", "R_RISCV_BRANCH"⟩,
  ⟨0x82, ".local+0xd0", "R_RISCV_BRANCH"⟩,
  ⟨0x90, ".local+0xc0", "R_RISCV_BRANCH"⟩,
  ⟨0x9a, ".local+0xb0", "R_RISCV_BRANCH"⟩,
  ⟨0xa2, ".local+0xb0", "R_RISCV_BRANCH"⟩,
  ⟨0xaa, ".local+0xb0", "R_RISCV_BRANCH"⟩,
  ⟨0xce, ".local+0x82", "R_RISCV_RVC_JUMP"⟩
]

theorem relocationTargets : lantern_store_justified_checkpoint_state.relocations0 = relocs ∧
    lantern_store_justified_checkpoint_state.relocations1 = smallRelocs := by decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw := (rawImage p)[i]!.toBitVec
  let i := if p = .mainnet then i else i+4
  if i = 41 then raw ||| 0x2 else
  if i = 43 then raw ||| 0xe else
  if i = 59 then raw ||| 0xc else
  if i = 61 then raw ||| 0x2 else
  if i = 69 then raw ||| 0xb else
  if i = 77 then raw ||| 0x7 else
  if i = 85 then raw ||| 0x3 else
  if i = 91 then raw ||| 0x8 else
  if i = 101 then raw ||| 0x2 else
  if i = 103 then raw ||| 0xa else
  if i = 112 then raw ||| 0xe8 else
  if i = 113 then raw ||| 0x17 else
  if i = 123 then raw ||| 0x3 else
  if i = 135 then raw ||| 0x7 else
  if i = 137 then raw ||| 0x4 else
  if i = 149 then raw ||| 0x8 else
  if i = 151 then raw ||| 0x2 else
  if i = 159 then raw ||| 0xb else
  if i = 167 then raw ||| 0x7 else
  if i = 175 then raw ||| 0x3 else
  if i = 210 then raw ||| 0x54 else
  if i = 211 then raw ||| 0x1f else
  raw

abbrev half (p : Preset) (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (p : Preset) (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

def BytesLoaded (p : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < (lengthOf p), m (b + addr j) = linkedByte p j

structure Placed (p : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b (lengthOf p)
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat (lengthOf p) q → canRead q 1 = true

structure Image (p : Preset) (e : Env) : Prop where
  size : e.textBytes = (lengthOf p)
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (lengthOf p) q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.store) a.storeBytes ∧ RAMWindow (addr a.state) a.stateBytes

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := budget a

variable {p : Preset}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 2 ≤ (lengthOf p)) :
    readValue m (base + addr off) 2 = half p off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 4 ≤ (lengthOf p)) :
    readValue m (base + addr off) 4 = word p off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off : Nat} (ho : off < (lengthOf p)) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ (lengthOf p)) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ (lengthOf p))
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ (lengthOf p) ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half p off) = true) (decode : Dec16 p m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset hr
  have win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro ha
    apply (hpc ▸ hpl.window.offset ?_)
    rcases hroom with h | h
    · exact h
    · have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at ha
      rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
        beq_iff_eq] at ha
      exact (hn (by exact_mod_cast ha)).elim
  exact stepScalar_rvc m m' s agree b hpc2 win2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun align => hpc ▸ fetchSpan hpl (by
      rcases hroom with h | h
      · exact h
      · have hw := win4 align
        have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at align
        rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, beq_iff_eq] at align
        exact (hn (by exact_mod_cast align)).elim))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ (lengthOf p))
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half p off) = false) (decode : Dec32 p m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset hr
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

def upper (n : Nat) := BitVec.ofNat 20 ((n+2048)/4096)
def lower (n : Nat) := BitVec.ofNat 12 n

abbrev high (r : Reg) (n : Nat) : instruction :=
  .Make_instruction_U (.UTYPE (upper n, .Regidx r, .LUI))
theorem decode0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 0) (readAt 13 10 288) := by
  have h : word p (physical p 0) = 0x12053683#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode4 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 4) (readAt 12 10 280) := by
  have h : word p (physical p 4) = 0x11853603#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode8 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 8) (cAdd 12 10) := by
  have h : half p (physical p 8) = 0x962a#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode10mainnet  (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnet m (physical .mainnet 10) (high 17 (offset .mainnet)) := by
  have h : word .mainnet (physical .mainnet 10) = 0x808b7#32 := by decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode10minimal  (m : SailMachine) (b : ScalarBoard m) :
    Dec16 .minimal m (physical .minimal 10) (cLui 17 1) := by
  have h : half .minimal (physical .minimal 10) = 0x6885#16 := by decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode14 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 14) (addi 17 17 304) := by
  have h : word p (physical p 14) = 0x13088893#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode18 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 18) (cAdd 17 11) := by
  have h : half p (physical p 18) = 0x98ae#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode20 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 20) (readAt 15 17 0) := by
  have h : word p (physical p 20) = 0x8b783#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode24mainnet  (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnet m (physical .mainnet 24) (high 17 (offset .mainnet)) := by
  have h : word .mainnet (physical .mainnet 24) = 0x808b7#32 := by decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode24minimal  (m : SailMachine) (b : ScalarBoard m) :
    Dec16 .minimal m (physical .minimal 24) (cLui 17 1) := by
  have h : half .minimal (physical .minimal 24) = 0x6885#16 := by decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode28 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 28) (addi 17 17 296) := by
  have h : word p (physical p 28) = 0x12888893#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode32 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 32) (cAdd 17 11) := by
  have h : half p (physical p 32) = 0x98ae#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 34) (readAt 14 17 0) := by
  have h : word p (physical p 34) = 0x8b703#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode38 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 38) (cAdd 14 11) := by
  have h : half p (physical p 38) = 0x972e#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode40 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 40) (br 13 15 228 .BLTU) := by
  have h : word p (physical p 40) = 0xef6e263#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode44 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 44) (readAt 5 11 48) := by
  have h : word p (physical p 44) = 0x305b283#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode48 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 48) (shift 5 5 (bits p) .SRLI) := by
  cases p
  · have h : word .mainnet (physical .mainnet 48) = 0x52d293#32 := by decide
    rw [Dec32,h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .minimal (physical .minimal 48) = 0x32d293#32 := by decide
    rw [Dec32,h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode52 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 52) (cLi 6 0) := by
  have h : half p (physical p 52) = 0x4301#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 54) (cLi 7 0) := by
  have h : half p (physical p 54) = 0x4381#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode56 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 56) (cMv 28 14) := by
  have h : half p (physical p 56) = 0x8e3a#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode58 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 58) (br 7 15 56 .BGEU) := by
  have h : word p (physical p 58) = 0x2f3fc63#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode62 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 62) (cLi 29 0) := by
  have h : half p (physical p 62) = 0x4e81#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode64 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 64) (readAt 16 28 104) := by
  have h : word p (physical p 64) = 0x68e3803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode68 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 68) (br 5 16 22 .BLTU) := by
  have h : word p (physical p 68) = 0x102eb63#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode72 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 72) (readAt 16 28 112) := by
  have h : word p (physical p 72) = 0x70e3803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode76 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 76) (br 5 16 14 .BGEU) := by
  have h : word p (physical p 76) = 0x102f763#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode80 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 80) (byteAtReg 16 28 88) := by
  have h : word p (physical p 80) = 0x58e4803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode84 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 84) (br 16 0 6 .BNE) := by
  have h : word p (physical p 84) = 0x81363#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode88 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 88) (cLi 29 1) := by
  have h : half p (physical p 88) = 0x4e85#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode90 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 90) (br 29 0 16 .BEQ) := by
  have h : word p (physical p 90) = 0xe8863#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode94 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 94) (readAt 30 28 80) := by
  have h : word p (physical p 94) = 0x50e3f03#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode98 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 98) (cAdd 30 6) := by
  have h : half p (physical p 98) = 0x9f1a#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode100 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 100) (br 30 6 164 .BLTU) := by
  have h : word p (physical p 100) = 0xa6f6263#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode104 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 104) (cMv 6 30) := by
  have h : half p (physical p 104) = 0x837a#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode106 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 106) (addi 28 28 128) := by
  have h : word p (physical p 106) = 0x80e0e13#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode110 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 110) (cAddi 7 1) := by
  have h : half p (physical p 110) = 0x385#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode112 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 112) (cjump (-27)) := by
  have h : half p (physical p 112) = 0xb7e9#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode114 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 114) (high 28 (1000000000)) := by
  have h : word p (physical p 114) = 0x3b9ade37#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode118 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 118) (addi 28 28 2560) := by
  have h : word p (physical p 118) = 0xa00e0e13#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode122 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 122) (br 6 28 6 .BGEU) := by
  have h : word p (physical p 122) = 0x1c37363#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode126 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 126) (cMv 6 28) := by
  have h : half p (physical p 126) = 0x8372#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode128 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 128) (publish 6 10 256) := by
  have h : word p (physical p 128) = 0x10653023#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode132 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 132) (cLi 7 0) := by
  have h : half p (physical p 132) = 0x4381#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode134 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 134) (br 7 13 78 .BGEU) := by
  have h : word p (physical p 134) = 0x4d3f763#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode138 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 138) (readAt 31 12 24) := by
  have h : word p (physical p 138) = 0x1863f83#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode142 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 142) (immediate 31 31 26 .ANDI) := by
  have h : word p (physical p 142) = 0x1afff93#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode146 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 146) (cLi 30 0) := by
  have h : half p (physical p 146) = 0x4f01#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode148 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 148) (br 7 15 48 .BGEU) := by
  have h : word p (physical p 148) = 0x2f3f863#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode152 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 152) (cLi 29 0) := by
  have h : half p (physical p 152) = 0x4e81#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode154 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 154) (readAt 16 14 104) := by
  have h : word p (physical p 154) = 0x6873803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode158 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 158) (br 5 16 22 .BLTU) := by
  have h : word p (physical p 158) = 0x102eb63#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode162 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 162) (readAt 16 14 112) := by
  have h : word p (physical p 162) = 0x7073803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode166 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 166) (br 5 16 14 .BGEU) := by
  have h : word p (physical p 166) = 0x102f763#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode170 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 170) (byteAtReg 16 14 88) := by
  have h : word p (physical p 170) = 0x5874803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode174 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 174) (br 16 0 6 .BNE) := by
  have h : word p (physical p 174) = 0x81363#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode178 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 178) (cLi 29 1) := by
  have h : half p (physical p 178) = 0x4e85#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode180 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 180) (immediate 31 31 4 .ORI) := by
  have h : word p (physical p 180) = 0x4fef93#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode184 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 184) (alu 31 31 29 .OR) := by
  have h : word p (physical p 184) = 0x1dfefb3#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode188 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 188) (readAt 30 14 80) := by
  have h : word p (physical p 188) = 0x5073f03#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode192 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 192) (addi 14 14 128) := by
  have h : word p (physical p 192) = 0x8070713#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode196 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 196) (publish 30 12 16) := by
  have h : word p (physical p 196) = 0x1e63823#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode200 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 200) (publish 31 12 24) := by
  have h : word p (physical p 200) = 0x1f63c23#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode204 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 204) (addi 12 12 32) := by
  have h : word p (physical p 204) = 0x2060613#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode208 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 208) (cAddi 7 1) := by
  have h : half p (physical p 208) = 0x385#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode210 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 210) (cjump (-38)) := by
  have h : half p (physical p 210) = 0xbf55#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode212 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 212) (addi 28 10 216) := by
  have h : word p (physical p 212) = 0xd850e13#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode216 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 216) (addi 29 10 24) := by
  have h : word p (physical p 216) = 0x1850e93#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode220 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 220) (readAt 16 29 0) := by
  have h : word p (physical p 220) = 0xeb803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode224 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 224) (readAt 17 29 8) := by
  have h : word p (physical p 224) = 0x8eb883#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode228 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 228) (publish 16 28 0) := by
  have h : word p (physical p 228) = 0x10e3023#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode232 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 232) (publish 17 28 8) := by
  have h : word p (physical p 232) = 0x11e3423#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode236 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 236) (readAt 16 29 16) := by
  have h : word p (physical p 236) = 0x10eb803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode240 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 240) (readAt 17 29 24) := by
  have h : word p (physical p 240) = 0x18eb883#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode244 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 244) (publish 16 28 16) := by
  have h : word p (physical p 244) = 0x10e3823#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode248 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 248) (publish 17 28 24) := by
  have h : word p (physical p 248) = 0x11e3c23#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode252 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 252) (readAt 16 29 32) := by
  have h : word p (physical p 252) = 0x20eb803#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode256 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (physical p 256) (publish 16 28 32) := by
  have h : word p (physical p 256) = 0x30e3023#32 := by cases p <;> decide
  rw [Dec32,h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode260 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 260) (cLi 10 0) := by
  have h : half p (physical p 260) = 0x4501#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode262 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 262) (returnInst) := by
  have h : half p (physical p 262) = 0x8082#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode264 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 264) (cLi 10 4) := by
  have h : half p (physical p 264) = 0x4511#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode266 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 266) (returnInst) := by
  have h : half p (physical p 266) = 0x8082#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode268 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 268) (cLi 10 1) := by
  have h : half p (physical p 268) = 0x4505#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode270 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (physical p 270) (returnInst) := by
  have h : half p (physical p 270) = 0x8082#16 := by cases p <;> decide
  rw [Dec16,h]

  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg, sp,
     zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
     BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireGpr {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retireBgeu (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]

theorem retireBeq (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]



private theorem retire_expanded_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst expanded : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s k).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexpand, hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireGprExpanded {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (v : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr_expanded m s h b bytes i expanded dst v hexpand hexec
  refine ⟨m', hret, hb, ha, retire_expanded_system (target := (cpuAdvance s bytes).pc) h hexpand hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

theorem retireCLui (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (cLui 17 1) := by
  let exp : instruction := .Make_instruction_U (.UTYPE (1, .Regidx 17, .LUI))
  let start := setNextPC m (cpuAdvance s 2).pc
  have hx : (executeSupported (cLui 17 1)).run start = .ok (.ExecuteAs exp) start := by rfl
  have hex : (executeSupported exp).run start =
      .ok (.Retire_Success ()) (writeGpr start 17 (4096#64)) := by
    change (execute_UTYPE 1 (.Regidx 17) .LUI).run start = _
    simp [execute_UTYPE, run_map, run_writeGpr, RETIRE_SUCCESS, sign_extend, Sail.BitVec.signExtend]
  exact retireGprExpanded h b 2 _ exp 17 _ hx hex

theorem exec_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem retireHigh (r : Reg) (n : Nat) (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 (high r n) :=
  retireGpr h b 4 _ r _ (exec_LUI _ (upper n) r)


theorem retireOri (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (d x : Reg) (v : BitVec 12) : Retired canRead m s 4 (immediate d x v .ORI) :=
  retireGpr h b 4 _ d _ (exec_ITYPE _ s (h.regs.next _) v x d .ORI)

end Lantern.Proofs.RISCV64.StoreJustifiedCheckpointState
