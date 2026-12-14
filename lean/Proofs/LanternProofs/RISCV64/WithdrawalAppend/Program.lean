import LanternReference.WithdrawalAppend
import LanternModels.RISCV64.lantern_append_withdrawalImage
import LanternModels.RISCV64.lantern_append_address_withdrawalImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.WithdrawalAppend

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WithdrawalAppend
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)


def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, true, 1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 1)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg base + imm.signExtend 64) ((s.reg rs).setWidth 8) }
  | i => lantern_store_size.cpuStep s i

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, true, 1)) =>
      [⟨false,s.reg rs + imm.signExtend 64,1⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 1)) =>
      [⟨true,s.reg base + imm.signExtend 64,1⟩]
  | i => lantern_store_size.accesses s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (reg base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx reg, .Regidx base, 8))


abbrev getByte (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx 13, .Regidx 5, true, 1))

abbrev putByteAt (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx 5, .Regidx 7, 1))

abbrev rawImage (k : Source) := match k with
  | .validator => lantern_append_withdrawal.bytes0
  | .address => lantern_append_address_withdrawal.bytes0
abbrev relocs (k : Source) := match k with
  | .validator => lantern_append_withdrawal.relocations0
  | .address => lantern_append_address_withdrawal.relocations0

theorem bodySize (k : Source) : (rawImage k).size = 232 := by cases k <;> decide

def branchOffsets : List Nat := [8]

theorem relocationTargets (k : Source) :
    relocs k = branchOffsets.map (fun off => ⟨off, ".local+0xe4", "R_RISCV_BRANCH"⟩) := by
  cases k <;> decide

/-- Apply the B-immediate encoding to each validated local branch relocation. -/
def linkedByte (k : Source) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage k).size then (rawImage k)[i].toBitVec else 0
  match branchOffsets.find? (fun off => off ≤ i && i < off + 4) with
  | none => raw
  | some off =>
    let d := 228 - off
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw


abbrev half (k : Source) (offset : Nat) := halfAt (linkedByte k) offset
abbrev codeWord (k : Source) (offset : Nat) := wordAt (linkedByte k) offset

abbrev Dec16 (k : Source) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half k o)).run m = .ok i m

abbrev Dec32 (k : Source) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (codeWord k o)).run m = .ok i m

def BytesLoaded (k : Source) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 232, m (b + addr j) = linkedByte k j

structure Placed (k : Source) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 232
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded k b m
  mapped : ∀ q, Within b.toNat 232 q → canRead q 1 = true

structure Image (k : Source) (e : Env) : Prop where
  size : e.textBytes = 232
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed k e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 232 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image k e ∧ Admissible (argsList a) 0 ((spec k).readable m a) ((spec k).writable m a) e m ∧
  RAMWindow (addr (countPtr a)) 8 ∧ RAMWindow (addr a.index) 8 ∧
  RAMWindow (addr a.validatorIndex) 8 ∧ RAMWindow (addr a.amount) 8 ∧
  RAMWindow (addr (dst a)) 48

def machine (k : Source) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted k
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 58

variable {k : Source}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded k base m) {off : Nat} (ho : off + 2 ≤ 232) :
    readValue m (base + addr off) 2 = half k off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded k base m) {off : Nat} (ho : off + 4 ≤ 232) :
    readValue m (base + addr off) 4 = codeWord k off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed k canRead base m) {off : Nat} (ho : off < 232) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed k canRead base m) {off n : Nat} (hn : off + n ≤ 232) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed k canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 232)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 232 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half k off) = true) (decode : Dec16 k m off i)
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
    (hpl : Placed k canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 232)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half k off) = false) (decode : Dec32 k m off i)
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

theorem decode0 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 0 (readAt 5 11 0) := by
  have h : codeWord k 0 = 0x5b283#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode4 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 4 (addi 6 5 1) := by
  have h : codeWord k 4 = 0x128313#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode8 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 8 (br 6 0 220 .BEQ) := by
  have h : codeWord k 8 = 0xc030e63#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode12 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 12 (readAt 6 10 16) := by
  have h : codeWord k 12 = 0x1053303#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode16 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 16 (alu 7 6 6 .ADD) := by
  have h : codeWord k 16 = 0x6303b3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode20 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 20 (alu 7 7 6 .ADD) := by
  have h : codeWord k 20 = 0x6383b3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode24 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 24 (shift 7 7 4 .SLLI) := by
  have h : codeWord k 24 = 0x439393#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode28 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 28 (alu 7 10 7 .ADD) := by
  have h : codeWord k 28 = 0x7503b3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode32 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 32 (publish 5 7 24) := by
  have h : codeWord k 32 = 0x53bc23#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode36 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 36 (readAt 5 12 0) := by
  have h : codeWord k 36 = 0x63283#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode40 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 40 (publish 5 7 32) := by
  have h : codeWord k 40 = 0x253b023#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode44 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 44 (publish 0 7 56) := by
  have h : codeWord k 44 = 0x203bc23#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode48 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 48 (getByte (BitVec.ofNat 12 (k.skip+0))) := by
  cases k
  · have h : codeWord .validator 48 = 0x3c6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 48 = 0x6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode52 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 52 (putByteAt 40) := by
  have h : codeWord k 52 = 0x2538423#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode56 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 56 (getByte (BitVec.ofNat 12 (k.skip+1))) := by
  cases k
  · have h : codeWord .validator 56 = 0x3d6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 56 = 0x16c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode60 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 60 (putByteAt 41) := by
  have h : codeWord k 60 = 0x25384a3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode64 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 64 (getByte (BitVec.ofNat 12 (k.skip+2))) := by
  cases k
  · have h : codeWord .validator 64 = 0x3e6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 64 = 0x26c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode68 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 68 (putByteAt 42) := by
  have h : codeWord k 68 = 0x2538523#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode72 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 72 (getByte (BitVec.ofNat 12 (k.skip+3))) := by
  cases k
  · have h : codeWord .validator 72 = 0x3f6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 72 = 0x36c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode76 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 76 (putByteAt 43) := by
  have h : codeWord k 76 = 0x25385a3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode80 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 80 (getByte (BitVec.ofNat 12 (k.skip+4))) := by
  cases k
  · have h : codeWord .validator 80 = 0x406c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 80 = 0x46c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode84 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 84 (putByteAt 44) := by
  have h : codeWord k 84 = 0x2538623#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode88 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 88 (getByte (BitVec.ofNat 12 (k.skip+5))) := by
  cases k
  · have h : codeWord .validator 88 = 0x416c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 88 = 0x56c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode92 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 92 (putByteAt 45) := by
  have h : codeWord k 92 = 0x25386a3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode96 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 96 (getByte (BitVec.ofNat 12 (k.skip+6))) := by
  cases k
  · have h : codeWord .validator 96 = 0x426c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 96 = 0x66c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode100 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 100 (putByteAt 46) := by
  have h : codeWord k 100 = 0x2538723#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode104 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 104 (getByte (BitVec.ofNat 12 (k.skip+7))) := by
  cases k
  · have h : codeWord .validator 104 = 0x436c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 104 = 0x76c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode108 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 108 (putByteAt 47) := by
  have h : codeWord k 108 = 0x25387a3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode112 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 112 (getByte (BitVec.ofNat 12 (k.skip+8))) := by
  cases k
  · have h : codeWord .validator 112 = 0x446c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 112 = 0x86c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode116 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 116 (putByteAt 48) := by
  have h : codeWord k 116 = 0x2538823#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode120 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 120 (getByte (BitVec.ofNat 12 (k.skip+9))) := by
  cases k
  · have h : codeWord .validator 120 = 0x456c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 120 = 0x96c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode124 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 124 (putByteAt 49) := by
  have h : codeWord k 124 = 0x25388a3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode128 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 128 (getByte (BitVec.ofNat 12 (k.skip+10))) := by
  cases k
  · have h : codeWord .validator 128 = 0x466c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 128 = 0xa6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode132 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 132 (putByteAt 50) := by
  have h : codeWord k 132 = 0x2538923#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode136 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 136 (getByte (BitVec.ofNat 12 (k.skip+11))) := by
  cases k
  · have h : codeWord .validator 136 = 0x476c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 136 = 0xb6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode140 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 140 (putByteAt 51) := by
  have h : codeWord k 140 = 0x25389a3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode144 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 144 (getByte (BitVec.ofNat 12 (k.skip+12))) := by
  cases k
  · have h : codeWord .validator 144 = 0x486c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 144 = 0xc6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode148 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 148 (putByteAt 52) := by
  have h : codeWord k 148 = 0x2538a23#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode152 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 152 (getByte (BitVec.ofNat 12 (k.skip+13))) := by
  cases k
  · have h : codeWord .validator 152 = 0x496c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 152 = 0xd6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode156 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 156 (putByteAt 53) := by
  have h : codeWord k 156 = 0x2538aa3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode160 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 160 (getByte (BitVec.ofNat 12 (k.skip+14))) := by
  cases k
  · have h : codeWord .validator 160 = 0x4a6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 160 = 0xe6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode164 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 164 (putByteAt 54) := by
  have h : codeWord k 164 = 0x2538b23#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode168 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 168 (getByte (BitVec.ofNat 12 (k.skip+15))) := by
  cases k
  · have h : codeWord .validator 168 = 0x4b6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 168 = 0xf6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode172 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 172 (putByteAt 55) := by
  have h : codeWord k 172 = 0x2538ba3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode176 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 176 (getByte (BitVec.ofNat 12 (k.skip+16))) := by
  cases k
  · have h : codeWord .validator 176 = 0x4c6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 176 = 0x106c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode180 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 180 (putByteAt 56) := by
  have h : codeWord k 180 = 0x2538c23#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode184 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 184 (getByte (BitVec.ofNat 12 (k.skip+17))) := by
  cases k
  · have h : codeWord .validator 184 = 0x4d6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 184 = 0x116c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode188 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 188 (putByteAt 57) := by
  have h : codeWord k 188 = 0x2538ca3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode192 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 192 (getByte (BitVec.ofNat 12 (k.skip+18))) := by
  cases k
  · have h : codeWord .validator 192 = 0x4e6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 192 = 0x126c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode196 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 196 (putByteAt 58) := by
  have h : codeWord k 196 = 0x2538d23#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode200 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 200 (getByte (BitVec.ofNat 12 (k.skip+19))) := by
  cases k
  · have h : codeWord .validator 200 = 0x4f6c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl
  · have h : codeWord .address 200 = 0x136c283#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode204 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 204 (putByteAt 59) := by
  have h : codeWord k 204 = 0x2538da3#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode208 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 208 (readAt 5 14 0) := by
  have h : codeWord k 208 = 0x73283#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode212 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 212 (publish 5 7 64) := by
  have h : codeWord k 212 = 0x453b023#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode216 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 216 (addi 6 6 1) := by
  have h : codeWord k 216 = 0x130313#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode220 (k : Source) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 220 (publish 6 10 16) := by
  have h : codeWord k 220 = 0x653823#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode224 (k : Source) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 224 (cStatus 0) := by
  have eq : half k 224 = lantern_store_size.half .mainnet 64 := by cases k <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode64 .mainnet m b

theorem decode226 (k : Source) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 226 returnInst := by
  have eq : half k 226 = lantern_store_size.half .mainnet 66 := by cases k <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

theorem decode228 (k : Source) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 228 (cStatus 4) := by
  have eq : half k 228 = lantern_store_size.half .mainnet 68 := by cases k <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode68 .mainnet m b

theorem decode230 (k : Source) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 230 returnInst := by
  have eq : half k 230 = lantern_store_size.half .mainnet 70 := by cases k <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode70 .mainnet m b

end Lantern.Proofs.RISCV64.WithdrawalAppend
