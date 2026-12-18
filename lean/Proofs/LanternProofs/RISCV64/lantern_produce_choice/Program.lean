import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternReference.ProduceChoice
import LanternModels.RISCV64.lantern_produce_choiceImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_produce_choice

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceChoice
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)


abbrev immediate (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))

abbrev topOp : mul_op := { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }
abbrev lowOp : mul_op := { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }
abbrev times (d x y : Reg) (op : mul_op) : instruction :=
  .Make_instruction_M (.MUL (.Regidx y,.Regidx x,.Regidx d,op))

abbrev divide (d x y : Reg) : instruction :=
  .Make_instruction_D (.DIV (.Regidx y,.Regidx x,.Regidx d,true))

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_D (.DIV (.Regidx v, .Regidx x, .Regidx d, true)) =>
      cpuPut (cpuAdvance s 4) d (if s.reg v = 0#64 then -1 else addr ((s.reg x).toNat / (s.reg v).toNat))
  | .Make_instruction_I (.ITYPE (v, .Regidx x, .Regidx d, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) d (if (s.reg x).toNat < ((v.signExtend 64)).toNat then 1 else 0)

  | .Make_instruction_R (.RTYPE (.Regidx v, .Regidx x, .Regidx d, .SLTU)) =>
      cpuPut (cpuAdvance s 4) d (if (s.reg x).toNat < (s.reg v).toNat then 1 else 0)
  | .Make_instruction_R (.RTYPE (.Regidx v, .Regidx x, .Regidx d, .AND)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x &&& s.reg v)
  | .Make_instruction_R (.RTYPE (.Regidx v, .Regidx x, .Regidx d, .SUB)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x - s.reg v)

  | .Make_instruction_R (.RTYPE (.Regidx v, .Regidx x, .Regidx d, .OR)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x ||| s.reg v)
  | .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5)) =>
      { s with pc := s.reg 1 &&& ~~~(1#64) }

  | _ => lantern_store_size.cpuStep s i


abbrev accesses := lantern_store_size.accesses
abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (reg base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx reg, .Regidx base, 8))



abbrev rawImage := lantern_produce_choice.bytes0
theorem bodySize : rawImage.size = 444 := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  if h : i < rawImage.size then rawImage[i].toBitVec else 0

abbrev half (offset : Nat) := halfAt (linkedByte) offset
abbrev codeWord (offset : Nat) := wordAt (linkedByte) offset

abbrev Dec16 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half o)).run m = .ok i m

abbrev Dec32 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (codeWord o)).run m = .ok i m

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 444, m (b + addr j) = linkedByte j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 444
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded b m
  mapped : ∀ q, Within b.toNat 444 q → canRead q 1 = true

structure Image (e : Env) : Prop where
  size : e.textBytes = 444
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 444 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 ((spec).readable m a) ((spec).writable m a) e m ∧

  RAMWindow (addr a.view) 72 ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 111



theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 2 ≤ 444) :
    readValue m (base + addr off) 2 = half off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 4 ≤ 444) :
    readValue m (base + addr off) 4 = codeWord off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 444) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 444) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 444)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 444 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half off) = true) (decode : Dec16 m off i)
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
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 444)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half off) = false) (decode : Dec32 m off i)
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


abbrev wideRet : instruction := .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5))


private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


theorem decode0 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 0 (addi 28 0 0) := by
  have h : codeWord 0 = 0x00000e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 4 (addi 29 0 100) := by
  have h : codeWord 4 = 0x06400e93#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode8 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 8 (readAt 5 10 24) := by
  have h : codeWord 8 = 0x01853283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode12 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 12 (shift 6 5 32 .SRLI) := by
  have h : codeWord 12 = 0x0202d313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode16 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 16 (shift 28 28 32 .SLLI) := by
  have h : codeWord 16 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode20 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 20 (alu 6 6 28 .ADD) := by
  have h : codeWord 20 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode24 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 24 (divide 7 6 29) := by
  have h : codeWord 24 = 0x03d353b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode28 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 28 (times 28 7 29 lowOp) := by
  have h : codeWord 28 = 0x03d38e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode32 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 32 (alu 28 6 28 .SUB) := by
  have h : codeWord 32 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode36 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 36 (shift 6 5 32 .SLLI) := by
  have h : codeWord 36 = 0x02029313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode40 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 40 (shift 6 6 32 .SRLI) := by
  have h : codeWord 40 = 0x02035313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode44 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 44 (shift 28 28 32 .SLLI) := by
  have h : codeWord 44 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode48 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 48 (alu 6 6 28 .ADD) := by
  have h : codeWord 48 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode52 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 52 (divide 16 6 29) := by
  have h : codeWord 52 = 0x03d35833#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode56 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 56 (times 28 16 29 lowOp) := by
  have h : codeWord 56 = 0x03d80e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode60 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 60 (alu 28 6 28 .SUB) := by
  have h : codeWord 60 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode64 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 64 (shift 7 7 32 .SLLI) := by
  have h : codeWord 64 = 0x02039393#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode68 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 68 (alu 15 16 7 .ADD) := by
  have h : codeWord 68 = 0x007807b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode72 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 72 (readAt 5 10 16) := by
  have h : codeWord 72 = 0x01053283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode76 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 76 (shift 6 5 32 .SRLI) := by
  have h : codeWord 76 = 0x0202d313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode80 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 80 (shift 28 28 32 .SLLI) := by
  have h : codeWord 80 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode84 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 84 (alu 6 6 28 .ADD) := by
  have h : codeWord 84 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode88 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 88 (divide 7 6 29) := by
  have h : codeWord 88 = 0x03d353b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode92 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 92 (times 28 7 29 lowOp) := by
  have h : codeWord 92 = 0x03d38e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode96 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 96 (alu 28 6 28 .SUB) := by
  have h : codeWord 96 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode100 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 100 (shift 6 5 32 .SLLI) := by
  have h : codeWord 100 = 0x02029313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode104 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 104 (shift 6 6 32 .SRLI) := by
  have h : codeWord 104 = 0x02035313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode108 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 108 (shift 28 28 32 .SLLI) := by
  have h : codeWord 108 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode112 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 112 (alu 6 6 28 .ADD) := by
  have h : codeWord 112 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode116 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 116 (divide 16 6 29) := by
  have h : codeWord 116 = 0x03d35833#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode120 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 120 (times 28 16 29 lowOp) := by
  have h : codeWord 120 = 0x03d80e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode124 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 124 (alu 28 6 28 .SUB) := by
  have h : codeWord 124 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode128 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 128 (shift 7 7 32 .SLLI) := by
  have h : codeWord 128 = 0x02039393#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode132 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 132 (alu 14 16 7 .ADD) := by
  have h : codeWord 132 = 0x00780733#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode136 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 136 (readAt 5 10 8) := by
  have h : codeWord 136 = 0x00853283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode140 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 140 (shift 6 5 32 .SRLI) := by
  have h : codeWord 140 = 0x0202d313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode144 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 144 (shift 28 28 32 .SLLI) := by
  have h : codeWord 144 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode148 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 148 (alu 6 6 28 .ADD) := by
  have h : codeWord 148 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode152 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 152 (divide 7 6 29) := by
  have h : codeWord 152 = 0x03d353b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode156 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 156 (times 28 7 29 lowOp) := by
  have h : codeWord 156 = 0x03d38e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode160 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 160 (alu 28 6 28 .SUB) := by
  have h : codeWord 160 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode164 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 164 (shift 6 5 32 .SLLI) := by
  have h : codeWord 164 = 0x02029313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode168 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 168 (shift 6 6 32 .SRLI) := by
  have h : codeWord 168 = 0x02035313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode172 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 172 (shift 28 28 32 .SLLI) := by
  have h : codeWord 172 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode176 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 176 (alu 6 6 28 .ADD) := by
  have h : codeWord 176 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode180 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 180 (divide 16 6 29) := by
  have h : codeWord 180 = 0x03d35833#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode184 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 184 (times 28 16 29 lowOp) := by
  have h : codeWord 184 = 0x03d80e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode188 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 188 (alu 28 6 28 .SUB) := by
  have h : codeWord 188 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode192 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 192 (shift 7 7 32 .SLLI) := by
  have h : codeWord 192 = 0x02039393#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode196 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 196 (alu 13 16 7 .ADD) := by
  have h : codeWord 196 = 0x007806b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode200 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 200 (readAt 5 10 0) := by
  have h : codeWord 200 = 0x00053283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode204 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 204 (shift 6 5 32 .SRLI) := by
  have h : codeWord 204 = 0x0202d313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode208 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 208 (shift 28 28 32 .SLLI) := by
  have h : codeWord 208 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode212 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 212 (alu 6 6 28 .ADD) := by
  have h : codeWord 212 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode216 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 216 (divide 7 6 29) := by
  have h : codeWord 216 = 0x03d353b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode220 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 220 (times 28 7 29 lowOp) := by
  have h : codeWord 220 = 0x03d38e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode224 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 224 (alu 28 6 28 .SUB) := by
  have h : codeWord 224 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode228 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 228 (shift 6 5 32 .SLLI) := by
  have h : codeWord 228 = 0x02029313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode232 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 232 (shift 6 6 32 .SRLI) := by
  have h : codeWord 232 = 0x02035313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode236 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 236 (shift 28 28 32 .SLLI) := by
  have h : codeWord 236 = 0x020e1e13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode240 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 240 (alu 6 6 28 .ADD) := by
  have h : codeWord 240 = 0x01c30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode244 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 244 (divide 16 6 29) := by
  have h : codeWord 244 = 0x03d35833#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode248 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 248 (times 28 16 29 lowOp) := by
  have h : codeWord 248 = 0x03d80e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode252 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 252 (alu 28 6 28 .SUB) := by
  have h : codeWord 252 = 0x41c30e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode256 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 256 (shift 7 7 32 .SLLI) := by
  have h : codeWord 256 = 0x02039393#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode260 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 260 (alu 12 16 7 .ADD) := by
  have h : codeWord 260 = 0x00780633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode264 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 264 (readAt 16 10 64) := by
  have h : codeWord 264 = 0x04053803#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode268 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 268 (times 5 12 16 lowOp) := by
  have h : codeWord 268 = 0x030602b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode272 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 272 (times 30 12 16 topOp) := by
  have h : codeWord 272 = 0x03063f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode276 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 276 (times 6 13 16 lowOp) := by
  have h : codeWord 276 = 0x03068333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode280 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 280 (times 31 13 16 topOp) := by
  have h : codeWord 280 = 0x0306bfb3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode284 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 284 (alu 6 6 30 .ADD) := by
  have h : codeWord 284 = 0x01e30333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode288 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 288 (alu 30 6 30 .SLTU) := by
  have h : codeWord 288 = 0x01e33f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode292 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 292 (alu 30 31 30 .ADD) := by
  have h : codeWord 292 = 0x01ef8f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode296 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 296 (times 7 14 16 lowOp) := by
  have h : codeWord 296 = 0x030703b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode300 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 300 (times 31 14 16 topOp) := by
  have h : codeWord 300 = 0x03073fb3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode304 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 304 (alu 7 7 30 .ADD) := by
  have h : codeWord 304 = 0x01e383b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode308 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 308 (alu 30 7 30 .SLTU) := by
  have h : codeWord 308 = 0x01e3bf33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode312 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 312 (alu 30 31 30 .ADD) := by
  have h : codeWord 312 = 0x01ef8f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode316 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 316 (times 28 15 16 lowOp) := by
  have h : codeWord 316 = 0x03078e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode320 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 320 (times 31 15 16 topOp) := by
  have h : codeWord 320 = 0x0307bfb3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode324 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 324 (alu 28 28 30 .ADD) := by
  have h : codeWord 324 = 0x01ee0e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode328 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 328 (alu 30 28 30 .SLTU) := by
  have h : codeWord 328 = 0x01ee3f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode332 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 332 (alu 30 31 30 .ADD) := by
  have h : codeWord 332 = 0x01ef8f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode336 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 336 (alu 30 0 30 .SLTU) := by
  have h : codeWord 336 = 0x01e03f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode340 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 340 (alu 30 0 30 .SUB) := by
  have h : codeWord 340 = 0x41e00f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode344 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 344 (alu 5 5 30 .OR) := by
  have h : codeWord 344 = 0x01e2e2b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode348 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 348 (readAt 12 10 32) := by
  have h : codeWord 348 = 0x02053603#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode352 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 352 (alu 13 12 5 .SLTU) := by
  have h : codeWord 352 = 0x005636b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode356 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 356 (addi 14 13 0) := by
  have h : codeWord 356 = 0x00068713#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode360 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 360 (alu 6 6 30 .OR) := by
  have h : codeWord 360 = 0x01e36333#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode364 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 364 (readAt 12 10 40) := by
  have h : codeWord 364 = 0x02853603#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode368 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 368 (alu 13 12 6 .SLTU) := by
  have h : codeWord 368 = 0x006636b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode372 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 372 (alu 12 12 6 .SUB) := by
  have h : codeWord 372 = 0x40660633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode376 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 376 (alu 12 12 14 .SLTU) := by
  have h : codeWord 376 = 0x00e63633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode380 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 380 (alu 14 13 12 .OR) := by
  have h : codeWord 380 = 0x00c6e733#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode384 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 384 (alu 7 7 30 .OR) := by
  have h : codeWord 384 = 0x01e3e3b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode388 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 388 (readAt 12 10 48) := by
  have h : codeWord 388 = 0x03053603#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode392 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 392 (alu 13 12 7 .SLTU) := by
  have h : codeWord 392 = 0x007636b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode396 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 396 (alu 12 12 7 .SUB) := by
  have h : codeWord 396 = 0x40760633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode400 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 400 (alu 12 12 14 .SLTU) := by
  have h : codeWord 400 = 0x00e63633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode404 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 404 (alu 14 13 12 .OR) := by
  have h : codeWord 404 = 0x00c6e733#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode408 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 408 (alu 28 28 30 .OR) := by
  have h : codeWord 408 = 0x01ee6e33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode412 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 412 (readAt 12 10 56) := by
  have h : codeWord 412 = 0x03853603#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode416 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 416 (alu 13 12 28 .SLTU) := by
  have h : codeWord 416 = 0x01c636b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode420 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 420 (alu 12 12 28 .SUB) := by
  have h : codeWord 420 = 0x41c60633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode424 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 424 (alu 12 12 14 .SLTU) := by
  have h : codeWord 424 = 0x00e63633#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode428 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 428 (alu 14 13 12 .OR) := by
  have h : codeWord 428 = 0x00c6e733#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode432 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 432 (publish 14 11 0) := by
  have h : codeWord 432 = 0x00e5b023#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode436 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 436 (addi 10 0 0) := by
  have h : codeWord 436 = 0x00000513#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

theorem decode440 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 440 (wideRet) := by
  have h : codeWord 440 = 0x00008067#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,run_extM_ok m b,encdec_mul_op_backwards,topOp,lowOp,times] <;> rfl

abbrev Agrees := StateAgrees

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

private theorem retireGpr {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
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

theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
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


theorem retireWide (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (hal : (s.reg 1).toNat % 2 = 0) : Retired canRead m s 4 wideRet := by
  let fall := (cpuAdvance s 4).pc
  have bd := b.of_system (SystemRegistersAgree.setNextPC m fall)
  have hexec := run_JALR_zero (setNextPC m fall) s (h.regs.next _) bd 1#5 0#5
    fall (lookup_setNextPC m _) hal
  refine retireBranchAux h b _ true (s.reg 1) ?_ ?_
  · change (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)))).run
        (setNextPC m fall) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m fall) (s.reg 1#5))
    simpa [writeGpr] using hexec
  · change {s with pc := s.reg 1 &&& ~~~(1#64)} = {s with pc := s.reg 1}
    rw [lantern_store_size.evenMask _ hal]




theorem retireSLTIU (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (d x : Reg) (v : BitVec 12) : Retired canRead m s 4 (immediate d x v .SLTIU) :=
  retireGpr h b 4 _ d _ (exec_ITYPE _ s (h.regs.next _) v x d .SLTIU)


theorem retireOR (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (d x v : Reg) : Retired canRead m s 4 (alu d x v .OR) :=
  retireGpr h b 4 _ d _ (exec_RTYPE _ s (h.regs.next _) v x d .OR)

theorem retireAND (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (d x v : Reg) : Retired canRead m s 4 (alu d x v .AND) :=
  retireGpr h b 4 _ d _ (exec_RTYPE _ s (h.regs.next _) v x d .AND)

theorem retireSUB (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (d x v : Reg) : Retired canRead m s 4 (alu d x v .SUB) :=
  retireGpr h b 4 _ d _ (exec_RTYPE _ s (h.regs.next _) v x d .SUB)


theorem retireSLTU (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (d x v : Reg) : Retired canRead m s 4 (alu d x v .SLTU) :=
  retireGpr h b 4 _ d _ (exec_RTYPE _ s (h.regs.next _) v x d .SLTU)


private theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]


theorem mult_unsigned_high (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only [Sail.BitVec.toNatInt]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    have : x.toNat * y.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp129 : x.toNat * y.toNat < 2 ^ 129 := by omega
  apply BitVec.eq_of_toNat_eq
  have hcast : Int.ofNat x.toNat * Int.ofNat y.toNat = ((x.toNat * y.toNat : Nat) : Int) := by
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1) = 64 := rfl
  rw [hcast, hn1, hn2, hn3, BitVec.ofInt_natCast]
  have h129 : (BitVec.ofNat 129 (x.toNat * y.toNat)).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp129]
  have h128 : (BitVec.extractLsb' 0 128 (BitVec.ofNat 129 (x.toNat * y.toNat))).toNat = x.toNat * y.toNat := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h129, Nat.mod_eq_of_lt hp]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, h128, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have hq : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

private theorem toInt_emod_64 (x : BitVec 64) :
    x.toInt % (2 ^ 64 : Int) = (x.toNat : Int) % (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · simp

theorem mult_signed_low (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low =
      BitVec.ofNat 64 ((x.toNat * y.toNat) % 2 ^ 64) := by
  unfold mult_to_bits_half to_bits_truncate Sail.get_slice_int Sail.BitVec.extractLsb BitVec.extractLsb
  dsimp only
  apply BitVec.eq_of_toNat_eq
  have hn1 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1) = 129 := rfl
  have hn2 : (2 * ((64 : Nat) : Int)).toNat = 128 := rfl
  have hn3 : ((((64 : Nat) : Int) - 1).toNat - 0 + 1) = 64 := rfl
  rw [hn1, hn2, hn3]
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftRight_zero, BitVec.toNat_ofInt]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hnonneg : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  have hz : (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.emod_emod_of_dvd _ (by decide : (2 ^ 64 : Int) ∣ 2 ^ 129),
      Int.mul_emod, toInt_emod_64 x, toInt_emod_64 y, ← Int.mul_emod, ← Int.natCast_mul]
  have hlhs : (((x.toInt * y.toInt % (2 ^ 129 : Int)).toNat % 2 ^ 64 : Nat) : Int) =
      (x.toInt * y.toInt % (2 ^ 129 : Int)) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnonneg]; rfl
  have hrhs : (((x.toNat * y.toNat) % 2 ^ 64 : Nat) : Int) =
      ((x.toNat * y.toNat : Nat) : Int) % (2 ^ 64 : Int) := by
    rw [Int.natCast_emod]; rfl
  exact Int.ofNat.inj (hlhs.trans (hz.trans hrhs.symm))


theorem retireTimes (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd x y : Reg) (op : mul_op) : Retired canRead m s 4 (times rd x y op) :=
  retireGpr h b 4 _ rd _ (exec_MUL _ s (h.regs.next _) y x rd op)

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

theorem retireAddi (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 12) : Retired canRead m s 4 (addi rd rs imm) := by
  exact retireGpr h b 4 _ rd _ (exec_ITYPE _ s (h.regs.next _) imm rs rd .ADDI)


theorem retireAdd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .ADD) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .ADD)

theorem retireSll (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 6) : Retired canRead m s 4 (shift rd rs imm .SLLI) :=
  retireGpr h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) imm rs rd .SLLI)

theorem retireSrl (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs : Reg) (imm : BitVec 6) : Retired canRead m s 4 (shift rd rs imm .SRLI) :=
  retireGpr h b 4 _ rd _ (exec_SHIFTIOP _ s (h.regs.next _) imm rs rd .SRLI)

theorem retireDiv (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (d x y : Reg) (nz : s.reg y ≠ 0#64) : Retired canRead m s 4 (divide d x y) := by
  have eq : cpuStep s (divide d x y) = cpuPut (cpuAdvance s 4) d
      (addr ((s.reg x).toNat / (s.reg y).toNat)) := by
    simp only [cpuStep,divide,ite_eq_right nz]
  unfold Retired
  rw [eq]
  exact retireGpr h b 4 _ d _ (exec_DIVU _ s (h.regs.next _) y x d nz)

end Lantern.Proofs.RISCV64.lantern_produce_choice
