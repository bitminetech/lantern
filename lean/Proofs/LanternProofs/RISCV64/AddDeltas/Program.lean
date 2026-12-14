import LanternReference.AddDeltas
import LanternModels.RISCV64.lantern_add_deltasImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.AddDeltas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddDeltas
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (accesses alu)


abbrev cpuStep := lantern_store_size.cpuStep

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (reg base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx reg, .Regidx base, 8))

abbrev rawImage := lantern_add_deltas.bytes0
abbrev relocs := lantern_add_deltas.relocations0

theorem bodySize : rawImage.size = 80 := by decide

def branchOffsets : List Nat := [16,32,36,56,60,68]
theorem relocationTargets :
    relocs = [⟨16, ".local+0x3c", "R_RISCV_BRANCH"⟩, ⟨32, ".local+0x4c", "R_RISCV_BRANCH"⟩,
      ⟨36, ".local+0x2c", "R_RISCV_BRANCH"⟩, ⟨56, ".local+0x10", "R_RISCV_BRANCH"⟩,
      ⟨60, ".local+0x48", "R_RISCV_BRANCH"⟩, ⟨68, ".local+0x4", "R_RISCV_BRANCH"⟩] := by decide

/-- Apply the B-immediate encoding to each validated local branch relocation. -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < rawImage.size then rawImage[i].toBitVec else 0
  match branchOffsets.find? (fun off => off ≤ i && i < off + 4) with
  | none => raw
  | some off =>
    let d := if off = 16 then 44 else if off = 32 then 44 else if off = 36 then 8 else if off = 56 then 8192 - 40 else if off = 60 then 12 else 8192 - 64
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw


abbrev half (offset : Nat) := halfAt (linkedByte) offset
abbrev word (offset : Nat) := wordAt (linkedByte) offset

abbrev Dec16 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half o)).run m = .ok i m

abbrev Dec32 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word o)).run m = .ok i m

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 80, m (b + addr j) = linkedByte j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 80
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded b m
  mapped : ∀ q, Within b.toNat 80 q → canRead q 1 = true

structure Image (e : Env) : Prop where
  size : e.textBytes = 80
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 80 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m ∧
  RAMWindow (addr a.dst) a.extent ∧ RAMWindow (addr a.src) a.sourceExtent ∧
  RAMWindow (addr a.query) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 22*a.count+20

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 2 ≤ 80) :
    readValue m (base + addr off) 2 = half off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 4 ≤ 80) :
    readValue m (base + addr off) 4 = word off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 80) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 80) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 80)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 80 ∨ off % 4 = 2)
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
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 80)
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

theorem decode0 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 0 (addi 30 0 0) := by
  have h : word 0 = 0xf13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 4 (readAt 7 12 0) := by
  have h : word 4 = 0x63383#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode8 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 8 (addi 5 10 24) := by
  have h : word 8 = 0x1850293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode12 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 12 (addi 6 11 24) := by
  have h : word 12 = 0x1858313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode16 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 16 (br 7 0 44 .BEQ) := by
  have h : word 16 = 0x2038663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode20 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 20 (readAt 28 5 0) := by
  have h : word 20 = 0x2be03#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode24 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 24 (readAt 29 6 0) := by
  have h : word 24 = 0x33e83#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode28 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 28 (alu 29 28 29 .ADD) := by
  have h : word 28 = 0x1de0eb3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode32 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 32 (br 29 28 44 .BLTU) := by
  have h : word 32 = 0x3cee663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode36 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 36 (br 30 0 8 .BEQ) := by
  have h : word 36 = 0xf0463#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode40 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 40 (publish 29 5 0) := by
  have h : word 40 = 0x1d2b023#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode44 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 44 (addi 5 5 8) := by
  have h : word 44 = 0x828293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode48 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 48 (addi 6 6 8) := by
  have h : word 48 = 0x830313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode52 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 52 (addi 7 7 (-1)) := by
  have h : word 52 = 0xfff38393#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode56 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 56 (br 0 0 (-40) .BEQ) := by
  have h : word 56 = 0xfc000ce3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode60 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 60 (br 30 0 12 .BNE) := by
  have h : word 60 = 0xf1663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode64 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 64 (addi 30 0 1) := by
  have h : word 64 = 0x100f13#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode68 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 68 (br 0 0 (-64) .BEQ) := by
  have h : word 68 = 0xfc0000e3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl


theorem decodeStatus (m : SailMachine) (b : ScalarBoard m) : Dec16 m 72 (cStatus 0) := by
  have eq : half 72 = lantern_store_size.half .mainnet 64 := by decide
  rw [Dec16, eq]
  exact lantern_store_size.decode64 .mainnet m b

theorem decodeFail (m : SailMachine) (b : ScalarBoard m) : Dec16 m 76 (cStatus 4) := by
  have h : half 76 = 0x4511#16 := by decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare]

theorem decodeRet74 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 74 returnInst := by
  have eq : half 74 = lantern_store_size.half .mainnet 66 := by decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

theorem decodeRet78 (m : SailMachine) (b : ScalarBoard m) : Dec16 m 78 returnInst := by
  have eq : half 78 = lantern_store_size.half .mainnet 66 := by decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

end Lantern.Proofs.RISCV64.AddDeltas
end
