import LanternReference.BlockBodyOperationLimits
import LanternModels.RISCV64.lantern_verify_block_body_operation_limitsImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockBodyOperationLimits
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (cpuStep accesses SailWalk)


abbrev li (imm : BitVec 6) : instruction := .Make_instruction_C (.C_LI (imm, .Regidx 6))

def rawImage : Preset → ByteArray
  | .mainnet => lantern_verify_block_body_operation_limits.bytes0
  | .minimal => lantern_verify_block_body_operation_limits.bytes1

def relocs : Preset → List Relocation
  | .mainnet => lantern_verify_block_body_operation_limits.relocations0
  | .minimal => lantern_verify_block_body_operation_limits.relocations1

theorem bodySize (p : Preset) : (rawImage p).size = 80 := by cases p <;> decide

theorem relocationTargets (p : Preset) : relocs p = [
    ⟨6, ".local+0x4a", "R_RISCV_BRANCH"⟩,
    ⟨16, ".local+0x4a", "R_RISCV_BRANCH"⟩,
    ⟨26, ".local+0x4a", "R_RISCV_BRANCH"⟩,
    ⟨36, ".local+0x4a", "R_RISCV_BRANCH"⟩,
    ⟨46, ".local+0x4a", "R_RISCV_BRANCH"⟩,
    ⟨56, ".local+0x4a", "R_RISCV_BRANCH"⟩,
    ⟨66, ".local+0x4a", "R_RISCV_BRANCH"⟩] := by cases p <;> decide

/-- Resolve the local BLTU displacements to the shared rejection return. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage p).size then (rawImage p)[i].toBitVec else 0
  if i = 7 then raw ||| 2 else
  if i = 9 then raw ||| 4 else
  if i = 17 then raw ||| 13 else
  if i = 19 then raw ||| 2 else
  if i = 27 then raw ||| 8 else
  if i = 29 then raw ||| 2 else
  if i = 37 then raw ||| 3 else
  if i = 39 then raw ||| 2 else
  if i = 47 then raw ||| 14 else
  if i = 57 then raw ||| 9 else
  if i = 67 then raw ||| 4 else raw

abbrev half (p : Preset) (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (p : Preset) (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

variable (p : Preset)

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 80, m (b + addr j) = linkedByte p j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 80
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat 80 q → canRead q 1 = true

structure Image (e : Env) : Prop where
  size : e.textBytes = 80
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 80 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

variable {p : Preset}

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m ∧
  RAMWindow (addr a.view) (extent a.preset)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 23

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 2 ≤ 80) :
    readValue m (base + addr off) 2 = half p off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 4 ≤ 80) :
    readValue m (base + addr off) 4 = word p off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off : Nat} (ho : off < 80) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ 80) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 80)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 80 ∨ off % 4 = 2)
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
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 80)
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

theorem decode0 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 (loadRoom 216) := by
  have h : word p 0 = 0xd853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode4 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 4 (li 16) := by
  have h : half p 4 = 0x4341#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode6 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 6 (br 6 5 68 .BLTU) := by
  have h : word p 6 = 0x4536263#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode10 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 10 (loadRoom 232) := by
  have h : word p 10 = 0xe853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode14 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 14 (li 1) := by
  have h : half p 14 = 0x4305#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode16 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 16 (br 6 5 58 .BLTU) := by
  have h : word p 16 = 0x2536d63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode20 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 20 (loadRoom 248) := by
  have h : word p 20 = 0xf853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode24 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 24 (li 8) := by
  have h : half p 24 = 0x4321#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode26 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 26 (br 6 5 48 .BLTU) := by
  have h : word p 26 = 0x2536863#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode30 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 30 (loadRoom 264) := by
  have h : word p 30 = 0x10853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode34 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 34 (li 0) := by
  have h : half p 34 = 0x4301#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode36 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 36 (br 6 5 38 .BLTU) := by
  have h : word p 36 = 0x2536363#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode40 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 40 (loadRoom 280) := by
  have h : word p 40 = 0x11853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode44 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 44 (li 16) := by
  have h : half p 44 = 0x4341#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode46 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 46 (br 6 5 28 .BLTU) := by
  have h : word p 46 = 0x536e63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode50Mainnet  (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnet m 50 (loadRoom 456) := by
  have h : word .mainnet 50 = 0x1c853283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode50Minimal  (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimal m 50 (loadRoom 400) := by
  have h : word .minimal 50 = 0x19053283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode54 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 54 (li 16) := by
  have h : half p 54 = 0x4341#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode56 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 56 (br 6 5 18 .BLTU) := by
  have h : word p 56 = 0x536963#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode60Mainnet  (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .mainnet m 60 (loadRoom 488) := by
  have h : word .mainnet 60 = 0x1e853283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode60Minimal  (m : SailMachine) (b : ScalarBoard m) :
    Dec32 .minimal m 60 (loadRoom 432) := by
  have h : word .minimal 60 = 0x1b053283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode64 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 64 (li 4) := by
  have h : half p 64 = 0x4311#16 := by cases p <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode66 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 66 (br 6 5 8 .BLTU) := by
  have h : word p 66 = 0x536463#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode70 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 70 (cStatus 0) := by
  have eq : half p 70 = lantern_store_size.half .mainnet 64 := by cases p <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode64 .mainnet m b

theorem decode72 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 72 (returnInst) := by
  have eq : half p 72 = lantern_store_size.half .mainnet 66 := by cases p <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

theorem decode74 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 74 (addi 10 0 45) := by
  have h : word p 74 = 0x2d00513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode78 (p : Preset) (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 78 (returnInst) := by
  have eq : half p 78 = lantern_store_size.half .mainnet 66 := by cases p <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b


open lantern_store_size (Retired Agrees)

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

private theorem retireGprExpanded {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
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


theorem retireLi0 (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (li 0) := by
  exact retireGprExpanded h b 2 (li 0) (addi 6 0 0) 6 0 rfl
    (exec_ITYPE _ s (h.regs.next _) 0 0 6 .ADDI)

theorem retireLi1 (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (li 1) := by
  exact retireGprExpanded h b 2 (li 1) (addi 6 0 1) 6 1 rfl
    (exec_ITYPE _ s (h.regs.next _) 1 0 6 .ADDI)

theorem retireLi4 (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (li 4) := by
  exact retireGprExpanded h b 2 (li 4) (addi 6 0 4) 6 4 rfl
    (exec_ITYPE _ s (h.regs.next _) 4 0 6 .ADDI)

theorem retireLi8 (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (li 8) := by
  exact retireGprExpanded h b 2 (li 8) (addi 6 0 8) 6 8 rfl
    (exec_ITYPE _ s (h.regs.next _) 8 0 6 .ADDI)

theorem retireLi16 (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 2 (li 16) := by
  exact retireGprExpanded h b 2 (li 16) (addi 6 0 16) 6 16 rfl
    (exec_ITYPE _ s (h.regs.next _) 16 0 6 .ADDI)

end Lantern.Proofs.RISCV64.lantern_verify_block_body_operation_limits
