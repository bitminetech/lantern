import LanternReference.SidecarCall
import LanternModels.RISCV64.lantern_verify_data_column_sidecarImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.SidecarGloas

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu loadRoom br)
open lantern_store_size (accesses)


def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      if decide ((s.reg rs2).toNat ≤ (s.reg rs1).toNat) then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev contract := gloasSpec


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))


abbrev publish (src : Reg) : instruction := .Make_instruction_S (.STORE (0, .Regidx src, .Regidx 12, 8))
abbrev one : instruction := .Make_instruction_C (.C_LI (1,.Regidx 5))

def rawImage (_ : Preset) := lantern_verify_data_column_sidecar.bytes1
def relocs (_ : Preset) := lantern_verify_data_column_sidecar.relocations1

variable (p : Preset)

theorem bodySize : (rawImage p).size = 50 := by cases p <;> decide

theorem relocationTargets : relocs p = [
    ⟨12, ".local+0x2e", "R_RISCV_BRANCH"⟩,
    ⟨20, ".local+0x2e", "R_RISCV_BRANCH"⟩,
    ⟨28, ".local+0x2e", "R_RISCV_BRANCH"⟩,
    ⟨36, ".local+0x2e", "R_RISCV_BRANCH"⟩] := by cases p <;> decide

def linkedByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage p).size then (rawImage p)[i].toBitVec else 0
  if i = 13 then raw ||| 0x1 else
  if i = 15 then raw ||| 0x2 else
  if i = 21 then raw ||| 0xd else
  if i = 29 then raw ||| 0x9 else
  if i = 37 then raw ||| 0x5 else
  raw

abbrev half (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 50, m (b + addr j) = linkedByte p j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 52
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat 52 q → canRead q 1 = true

structure Image (e : Env) : Prop where
  size : e.textBytes = 50
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 52 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.sidecar) 48 ∧ RAMWindow (addr a.source) 216 ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 14

variable {p}
theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 2 ≤ 50) :
    readValue m (base + addr off) 2 = half p off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 4 ≤ 50) :
    readValue m (base + addr off) 4 = word p off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off : Nat} (ho : off < 52) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ 52) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 50)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 52 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half p off) = true) (decode : Dec16 p m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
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
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun align => hpc ▸ fetchSpan hpl (by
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
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 50)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half p off) = false) (decode : Dec32 p m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (by omega)
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

variable (p)

theorem decode0 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 (publish 0) := by
  have h : word p 0 = 0x63023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 (readAt 5 10 8) := by
  have h : word p 4 = 0x853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode8 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 8 (addi 6 0 128) := by
  have h : word p 8 = 0x8000313#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode12 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 12 (br 5 6 34 .BGEU) := by
  have h : word p 12 = 0x262f163#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode16 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 16 (readAt 5 10 24) := by
  have h : word p 16 = 0x1853283#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode20 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 20 (br 5 0 26 .BEQ) := by
  have h : word p 20 = 0x28d63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode24 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 24 (readAt 6 11 208) := by
  have h : word p 24 = 0xd05b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode28 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 28 (br 5 6 18 .BNE) := by
  have h : word p 28 = 0x629963#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode32 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 32 (readAt 6 10 40) := by
  have h : word p 32 = 0x2853303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode36 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 36 (br 5 6 10 .BNE) := by
  have h : word p 36 = 0x629563#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode42 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 42 (publish 5) := by
  have h : word p 42 = 0x563023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards]

theorem decode40 (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 40 one := by
  have h : half p 40 = 0x4285#16 := by cases p <;> decide
  rw [Dec16,h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode46 (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 46 (cStatus 0) := by
  have eq : half p 46 = lantern_store_size.half .mainnet 64 := by cases p <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode64 .mainnet m b

theorem decode48 (m : SailMachine) (b : ScalarBoard m) :
    Dec16 p m 48 (returnInst) := by
  have eq : half p 48 = lantern_store_size.half .mainnet 66 := by cases p <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

end Lantern.Proofs.RISCV64.SidecarGloas
