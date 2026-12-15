import LanternReference.NodeProposerLookahead
import LanternModels.RISCV64.lantern_node_proposer_lookaheadImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeProposerLookahead

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeProposerLookahead
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open lantern_store_size (accesses)


def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_U (.UTYPE (v, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((v ++ 0#12).signExtend 64)
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep



abbrev contract := spec


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rd, .Regidx base, 8))


def rawImage (p : Variant) := match p with
  | .earlier => lantern_node_proposer_lookahead.bytes0
  | .mainnetF => lantern_node_proposer_lookahead.bytes1
  | .mainnetG => lantern_node_proposer_lookahead.bytes2
  | .minimalF => lantern_node_proposer_lookahead.bytes3
  | .minimalG => lantern_node_proposer_lookahead.bytes4

def length (p : Variant) := if p = .earlier then 6 else 16 + 8 * count p
def windowBytes (p : Variant) := if p = .earlier then 8 else length p

theorem bodySize (p : Variant) : (rawImage p).size = length p := by cases p <;> decide

theorem fitsWindow (p : Variant) : length p ≤ windowBytes p := by cases p <;> decide
theorem relocs : lantern_node_proposer_lookahead.relocations0 = [] ∧
    lantern_node_proposer_lookahead.relocations1 = [] ∧
    lantern_node_proposer_lookahead.relocations2 = [] ∧
    lantern_node_proposer_lookahead.relocations3 = [] ∧
    lantern_node_proposer_lookahead.relocations4 = [] := by decide

def linkedByte (p : Variant) (i : Nat) : BitVec 8 :=
  let raw := (rawImage p)[i]!.toBitVec
  raw

abbrev half (p : Variant) (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (p : Variant) (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (p : Variant) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (p : Variant) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

def BytesLoaded (p : Variant) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < (length p), m (b + addr j) = linkedByte p j

structure Placed (p : Variant) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b (windowBytes p)
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat (windowBytes p) q → canRead q 1 = true

structure Image (p : Variant) (e : Env) : Prop where
  size : e.textBytes = (length p)
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (windowBytes p) q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.version e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.state) a.stateBytes ∧ RAMWindow (addr a.out) (extent a)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) : Nat := 133

variable {p : Variant}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 2 ≤ (length p)) :
    readValue m (base + addr off) 2 = half p off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 4 ≤ (length p)) :
    readValue m (base + addr off) 4 = word p off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off : Nat} (ho : off < (windowBytes p)) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ (windowBytes p)) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ length p)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ (windowBytes p) ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half p off) = true) (decode : Dec16 p m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have := fitsWindow p
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (Nat.le_trans hr (fitsWindow p))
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
    (fun _ => hpc ▸ fetchSpan hpl (Nat.le_trans hr (fitsWindow p))) (fun align => hpc ▸ fetchSpan hpl (by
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
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ length p)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half p off) = false) (decode : Dec32 p m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have := fitsWindow p
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (Nat.le_trans hr (fitsWindow p))
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl (Nat.le_trans hr (fitsWindow p))) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl


abbrev upper (v : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (v,.Regidx 17,.LUI))


abbrev upperVal (p : Variant) : BitVec 20 := if count p = 64 then 668 else 3
abbrev lowerVal (p : Variant) : BitVec 12 := BitVec.ofNat 12 (offset p % 4096)

theorem noSchedule0 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .earlier m 0 (addi 10 0 66) := by
  have h : word .earlier 0 = 0x4200513#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init0_1 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnetF m 0 (upper (upperVal .mainnetF)) := by
  have h : word .mainnetF 0 = 0x29c8b7#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init0_2 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnetG m 0 (upper (upperVal .mainnetG)) := by
  have h : word .mainnetG 0 = 0x29c8b7#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init0_3 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimalF m 0 (upper (upperVal .minimalF)) := by
  have h : word .minimalF 0 = 0x38b7#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init0_4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimalG m 0 (upper (upperVal .minimalG)) := by
  have h : word .minimalG 0 = 0x38b7#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init1_1 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnetF m 4 (addi 17 17 (lowerVal .mainnetF)) := by
  have h : word .mainnetF 4 = 0x2e888893#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init1_2 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnetG m 4 (addi 17 17 (lowerVal .mainnetG)) := by
  have h : word .mainnetG 4 = 0x2f888893#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init1_3 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimalF m 4 (addi 17 17 (lowerVal .minimalF)) := by
  have h : word .minimalF 4 = 0x8e888893#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init1_4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimalG m 4 (addi 17 17 (lowerVal .minimalG)) := by
  have h : word .minimalG 4 = 0x8f888893#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init2_1 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnetF m 8 (alu 5 10 17 .ADD) := by
  have h : word .mainnetF 8 = 0x11502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init2_2 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnetG m 8 (alu 5 10 17 .ADD) := by
  have h : word .mainnetG 8 = 0x11502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init2_3 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimalF m 8 (alu 5 10 17 .ADD) := by
  have h : word .minimalF 8 = 0x11502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem init2_4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimalG m 8 (alu 5 10 17 .ADD) := by
  have h : word .minimalG 8 = 0x11502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode12 (p : Variant) (ok : 0 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 12 (readAt 6 5 0) := by
  have h : word p 12 = 0x2b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode16 (p : Variant) (ok : 0 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 16 (publish 6 11 0) := by
  have h : word p 16 = 0x65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode20 (p : Variant) (ok : 1 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 20 (readAt 6 5 8) := by
  have h : word p 20 = 0x82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode24 (p : Variant) (ok : 1 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 24 (publish 6 11 8) := by
  have h : word p 24 = 0x65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode28 (p : Variant) (ok : 2 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 28 (readAt 6 5 16) := by
  have h : word p 28 = 0x102b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode32 (p : Variant) (ok : 2 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 32 (publish 6 11 16) := by
  have h : word p 32 = 0x65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode36 (p : Variant) (ok : 3 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 36 (readAt 6 5 24) := by
  have h : word p 36 = 0x182b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode40 (p : Variant) (ok : 3 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 40 (publish 6 11 24) := by
  have h : word p 40 = 0x65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode44 (p : Variant) (ok : 4 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 44 (readAt 6 5 32) := by
  have h : word p 44 = 0x202b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode48 (p : Variant) (ok : 4 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 48 (publish 6 11 32) := by
  have h : word p 48 = 0x265b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode52 (p : Variant) (ok : 5 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 52 (readAt 6 5 40) := by
  have h : word p 52 = 0x282b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode56 (p : Variant) (ok : 5 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 56 (publish 6 11 40) := by
  have h : word p 56 = 0x265b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode60 (p : Variant) (ok : 6 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 60 (readAt 6 5 48) := by
  have h : word p 60 = 0x302b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode64 (p : Variant) (ok : 6 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 64 (publish 6 11 48) := by
  have h : word p 64 = 0x265b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode68 (p : Variant) (ok : 7 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 68 (readAt 6 5 56) := by
  have h : word p 68 = 0x382b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode72 (p : Variant) (ok : 7 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 72 (publish 6 11 56) := by
  have h : word p 72 = 0x265bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode76 (p : Variant) (ok : 8 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 76 (readAt 6 5 64) := by
  have h : word p 76 = 0x402b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode80 (p : Variant) (ok : 8 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 80 (publish 6 11 64) := by
  have h : word p 80 = 0x465b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode84 (p : Variant) (ok : 9 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 84 (readAt 6 5 72) := by
  have h : word p 84 = 0x482b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode88 (p : Variant) (ok : 9 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 88 (publish 6 11 72) := by
  have h : word p 88 = 0x465b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode92 (p : Variant) (ok : 10 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 92 (readAt 6 5 80) := by
  have h : word p 92 = 0x502b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode96 (p : Variant) (ok : 10 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 96 (publish 6 11 80) := by
  have h : word p 96 = 0x465b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode100 (p : Variant) (ok : 11 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 100 (readAt 6 5 88) := by
  have h : word p 100 = 0x582b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode104 (p : Variant) (ok : 11 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 104 (publish 6 11 88) := by
  have h : word p 104 = 0x465bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode108 (p : Variant) (ok : 12 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 108 (readAt 6 5 96) := by
  have h : word p 108 = 0x602b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode112 (p : Variant) (ok : 12 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 112 (publish 6 11 96) := by
  have h : word p 112 = 0x665b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode116 (p : Variant) (ok : 13 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 116 (readAt 6 5 104) := by
  have h : word p 116 = 0x682b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode120 (p : Variant) (ok : 13 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 120 (publish 6 11 104) := by
  have h : word p 120 = 0x665b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode124 (p : Variant) (ok : 14 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 124 (readAt 6 5 112) := by
  have h : word p 124 = 0x702b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode128 (p : Variant) (ok : 14 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 128 (publish 6 11 112) := by
  have h : word p 128 = 0x665b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode132 (p : Variant) (ok : 15 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 132 (readAt 6 5 120) := by
  have h : word p 132 = 0x782b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode136 (p : Variant) (ok : 15 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 136 (publish 6 11 120) := by
  have h : word p 136 = 0x665bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode140 (p : Variant) (ok : 16 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 140 (readAt 6 5 128) := by
  have h : word p 140 = 0x802b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode144 (p : Variant) (ok : 16 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 144 (publish 6 11 128) := by
  have h : word p 144 = 0x865b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode148 (p : Variant) (ok : 17 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 148 (readAt 6 5 136) := by
  have h : word p 148 = 0x882b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode152 (p : Variant) (ok : 17 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 152 (publish 6 11 136) := by
  have h : word p 152 = 0x865b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode156 (p : Variant) (ok : 18 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 156 (readAt 6 5 144) := by
  have h : word p 156 = 0x902b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode160 (p : Variant) (ok : 18 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 160 (publish 6 11 144) := by
  have h : word p 160 = 0x865b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode164 (p : Variant) (ok : 19 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 164 (readAt 6 5 152) := by
  have h : word p 164 = 0x982b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode168 (p : Variant) (ok : 19 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 168 (publish 6 11 152) := by
  have h : word p 168 = 0x865bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode172 (p : Variant) (ok : 20 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 172 (readAt 6 5 160) := by
  have h : word p 172 = 0xa02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode176 (p : Variant) (ok : 20 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 176 (publish 6 11 160) := by
  have h : word p 176 = 0xa65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode180 (p : Variant) (ok : 21 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 180 (readAt 6 5 168) := by
  have h : word p 180 = 0xa82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode184 (p : Variant) (ok : 21 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 184 (publish 6 11 168) := by
  have h : word p 184 = 0xa65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode188 (p : Variant) (ok : 22 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 188 (readAt 6 5 176) := by
  have h : word p 188 = 0xb02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode192 (p : Variant) (ok : 22 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 192 (publish 6 11 176) := by
  have h : word p 192 = 0xa65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode196 (p : Variant) (ok : 23 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 196 (readAt 6 5 184) := by
  have h : word p 196 = 0xb82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode200 (p : Variant) (ok : 23 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 200 (publish 6 11 184) := by
  have h : word p 200 = 0xa65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode204 (p : Variant) (ok : 24 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 204 (readAt 6 5 192) := by
  have h : word p 204 = 0xc02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode208 (p : Variant) (ok : 24 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 208 (publish 6 11 192) := by
  have h : word p 208 = 0xc65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode212 (p : Variant) (ok : 25 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 212 (readAt 6 5 200) := by
  have h : word p 212 = 0xc82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode216 (p : Variant) (ok : 25 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 216 (publish 6 11 200) := by
  have h : word p 216 = 0xc65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode220 (p : Variant) (ok : 26 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 220 (readAt 6 5 208) := by
  have h : word p 220 = 0xd02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode224 (p : Variant) (ok : 26 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 224 (publish 6 11 208) := by
  have h : word p 224 = 0xc65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode228 (p : Variant) (ok : 27 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 228 (readAt 6 5 216) := by
  have h : word p 228 = 0xd82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode232 (p : Variant) (ok : 27 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 232 (publish 6 11 216) := by
  have h : word p 232 = 0xc65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode236 (p : Variant) (ok : 28 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 236 (readAt 6 5 224) := by
  have h : word p 236 = 0xe02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode240 (p : Variant) (ok : 28 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 240 (publish 6 11 224) := by
  have h : word p 240 = 0xe65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode244 (p : Variant) (ok : 29 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 244 (readAt 6 5 232) := by
  have h : word p 244 = 0xe82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode248 (p : Variant) (ok : 29 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 248 (publish 6 11 232) := by
  have h : word p 248 = 0xe65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode252 (p : Variant) (ok : 30 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 252 (readAt 6 5 240) := by
  have h : word p 252 = 0xf02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode256 (p : Variant) (ok : 30 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 256 (publish 6 11 240) := by
  have h : word p 256 = 0xe65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode260 (p : Variant) (ok : 31 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 260 (readAt 6 5 248) := by
  have h : word p 260 = 0xf82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode264 (p : Variant) (ok : 31 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 264 (publish 6 11 248) := by
  have h : word p 264 = 0xe65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode268 (p : Variant) (ok : 32 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 268 (readAt 6 5 256) := by
  have h : word p 268 = 0x1002b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode272 (p : Variant) (ok : 32 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 272 (publish 6 11 256) := by
  have h : word p 272 = 0x1065b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode276 (p : Variant) (ok : 33 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 276 (readAt 6 5 264) := by
  have h : word p 276 = 0x1082b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode280 (p : Variant) (ok : 33 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 280 (publish 6 11 264) := by
  have h : word p 280 = 0x1065b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode284 (p : Variant) (ok : 34 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 284 (readAt 6 5 272) := by
  have h : word p 284 = 0x1102b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode288 (p : Variant) (ok : 34 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 288 (publish 6 11 272) := by
  have h : word p 288 = 0x1065b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode292 (p : Variant) (ok : 35 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 292 (readAt 6 5 280) := by
  have h : word p 292 = 0x1182b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode296 (p : Variant) (ok : 35 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 296 (publish 6 11 280) := by
  have h : word p 296 = 0x1065bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode300 (p : Variant) (ok : 36 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 300 (readAt 6 5 288) := by
  have h : word p 300 = 0x1202b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode304 (p : Variant) (ok : 36 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 304 (publish 6 11 288) := by
  have h : word p 304 = 0x1265b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode308 (p : Variant) (ok : 37 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 308 (readAt 6 5 296) := by
  have h : word p 308 = 0x1282b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode312 (p : Variant) (ok : 37 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 312 (publish 6 11 296) := by
  have h : word p 312 = 0x1265b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode316 (p : Variant) (ok : 38 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 316 (readAt 6 5 304) := by
  have h : word p 316 = 0x1302b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode320 (p : Variant) (ok : 38 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 320 (publish 6 11 304) := by
  have h : word p 320 = 0x1265b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode324 (p : Variant) (ok : 39 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 324 (readAt 6 5 312) := by
  have h : word p 324 = 0x1382b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode328 (p : Variant) (ok : 39 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 328 (publish 6 11 312) := by
  have h : word p 328 = 0x1265bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode332 (p : Variant) (ok : 40 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 332 (readAt 6 5 320) := by
  have h : word p 332 = 0x1402b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode336 (p : Variant) (ok : 40 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 336 (publish 6 11 320) := by
  have h : word p 336 = 0x1465b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode340 (p : Variant) (ok : 41 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 340 (readAt 6 5 328) := by
  have h : word p 340 = 0x1482b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode344 (p : Variant) (ok : 41 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 344 (publish 6 11 328) := by
  have h : word p 344 = 0x1465b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode348 (p : Variant) (ok : 42 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 348 (readAt 6 5 336) := by
  have h : word p 348 = 0x1502b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode352 (p : Variant) (ok : 42 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 352 (publish 6 11 336) := by
  have h : word p 352 = 0x1465b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode356 (p : Variant) (ok : 43 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 356 (readAt 6 5 344) := by
  have h : word p 356 = 0x1582b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode360 (p : Variant) (ok : 43 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 360 (publish 6 11 344) := by
  have h : word p 360 = 0x1465bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode364 (p : Variant) (ok : 44 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 364 (readAt 6 5 352) := by
  have h : word p 364 = 0x1602b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode368 (p : Variant) (ok : 44 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 368 (publish 6 11 352) := by
  have h : word p 368 = 0x1665b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode372 (p : Variant) (ok : 45 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 372 (readAt 6 5 360) := by
  have h : word p 372 = 0x1682b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode376 (p : Variant) (ok : 45 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 376 (publish 6 11 360) := by
  have h : word p 376 = 0x1665b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode380 (p : Variant) (ok : 46 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 380 (readAt 6 5 368) := by
  have h : word p 380 = 0x1702b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode384 (p : Variant) (ok : 46 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 384 (publish 6 11 368) := by
  have h : word p 384 = 0x1665b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode388 (p : Variant) (ok : 47 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 388 (readAt 6 5 376) := by
  have h : word p 388 = 0x1782b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode392 (p : Variant) (ok : 47 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 392 (publish 6 11 376) := by
  have h : word p 392 = 0x1665bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode396 (p : Variant) (ok : 48 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 396 (readAt 6 5 384) := by
  have h : word p 396 = 0x1802b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode400 (p : Variant) (ok : 48 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 400 (publish 6 11 384) := by
  have h : word p 400 = 0x1865b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode404 (p : Variant) (ok : 49 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 404 (readAt 6 5 392) := by
  have h : word p 404 = 0x1882b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode408 (p : Variant) (ok : 49 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 408 (publish 6 11 392) := by
  have h : word p 408 = 0x1865b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode412 (p : Variant) (ok : 50 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 412 (readAt 6 5 400) := by
  have h : word p 412 = 0x1902b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode416 (p : Variant) (ok : 50 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 416 (publish 6 11 400) := by
  have h : word p 416 = 0x1865b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode420 (p : Variant) (ok : 51 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 420 (readAt 6 5 408) := by
  have h : word p 420 = 0x1982b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode424 (p : Variant) (ok : 51 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 424 (publish 6 11 408) := by
  have h : word p 424 = 0x1865bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode428 (p : Variant) (ok : 52 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 428 (readAt 6 5 416) := by
  have h : word p 428 = 0x1a02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode432 (p : Variant) (ok : 52 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 432 (publish 6 11 416) := by
  have h : word p 432 = 0x1a65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode436 (p : Variant) (ok : 53 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 436 (readAt 6 5 424) := by
  have h : word p 436 = 0x1a82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode440 (p : Variant) (ok : 53 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 440 (publish 6 11 424) := by
  have h : word p 440 = 0x1a65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode444 (p : Variant) (ok : 54 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 444 (readAt 6 5 432) := by
  have h : word p 444 = 0x1b02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode448 (p : Variant) (ok : 54 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 448 (publish 6 11 432) := by
  have h : word p 448 = 0x1a65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode452 (p : Variant) (ok : 55 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 452 (readAt 6 5 440) := by
  have h : word p 452 = 0x1b82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode456 (p : Variant) (ok : 55 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 456 (publish 6 11 440) := by
  have h : word p 456 = 0x1a65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode460 (p : Variant) (ok : 56 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 460 (readAt 6 5 448) := by
  have h : word p 460 = 0x1c02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode464 (p : Variant) (ok : 56 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 464 (publish 6 11 448) := by
  have h : word p 464 = 0x1c65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode468 (p : Variant) (ok : 57 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 468 (readAt 6 5 456) := by
  have h : word p 468 = 0x1c82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode472 (p : Variant) (ok : 57 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 472 (publish 6 11 456) := by
  have h : word p 472 = 0x1c65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode476 (p : Variant) (ok : 58 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 476 (readAt 6 5 464) := by
  have h : word p 476 = 0x1d02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode480 (p : Variant) (ok : 58 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 480 (publish 6 11 464) := by
  have h : word p 480 = 0x1c65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode484 (p : Variant) (ok : 59 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 484 (readAt 6 5 472) := by
  have h : word p 484 = 0x1d82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode488 (p : Variant) (ok : 59 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 488 (publish 6 11 472) := by
  have h : word p 488 = 0x1c65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode492 (p : Variant) (ok : 60 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 492 (readAt 6 5 480) := by
  have h : word p 492 = 0x1e02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode496 (p : Variant) (ok : 60 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 496 (publish 6 11 480) := by
  have h : word p 496 = 0x1e65b023#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode500 (p : Variant) (ok : 61 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 500 (readAt 6 5 488) := by
  have h : word p 500 = 0x1e82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode504 (p : Variant) (ok : 61 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 504 (publish 6 11 488) := by
  have h : word p 504 = 0x1e65b423#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode508 (p : Variant) (ok : 62 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 508 (readAt 6 5 496) := by
  have h : word p 508 = 0x1f02b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode512 (p : Variant) (ok : 62 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 512 (publish 6 11 496) := by
  have h : word p 512 = 0x1e65b823#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode516 (p : Variant) (ok : 63 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 516 (readAt 6 5 504) := by
  have h : word p 516 = 0x1f82b303#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode520 (p : Variant) (ok : 63 < count p) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 520 (publish 6 11 504) := by
  have h : word p 520 = 0x1e65bc23#32 := by
    cases p <;> first | (exfalso;revert ok;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decodeStatus (p : Variant) (ok : p ≠ .earlier) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (12+8*count p) (cStatus 0) := by
  have eq : half p (12+8*count p) = lantern_store_size.half .mainnet 64 := by
    cases p <;> first | contradiction | decide
  rw [Dec16, eq]
  exact lantern_store_size.decode64 .mainnet m b

theorem decodeReturn (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m (length p - 2) returnInst := by
  have eq : half p (length p - 2) = lantern_store_size.half .mainnet 66 := by cases p <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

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

theorem retireGpr {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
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

end Lantern.Proofs.RISCV64.NodeProposerLookahead
