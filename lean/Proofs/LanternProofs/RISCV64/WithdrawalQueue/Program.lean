import LanternReference.WithdrawalQueue
import LanternModels.RISCV64.lantern_update_pending_partial_withdrawalsImage
import LanternModels.RISCV64.lantern_update_builder_pending_withdrawalsImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.WithdrawalQueue

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WithdrawalQueue
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open lantern_store_size (accesses)

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5)) =>
      { s with pc := s.reg 1 &&& ~~~(1#64) }
  | .Make_instruction_U (.UTYPE (v, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((v ++ 0#12).signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x - s.reg y)
  | .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU)) =>
      if decide ((s.reg y).toNat ≤ (s.reg x).toNat) then {s with pc := s.pc + v.signExtend 64}
      else cpuAdvance s 4
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep



abbrev contract := spec


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rd, .Regidx base, 8))


def rawImage (p : Variant) := match p with
  | .mainPartial => lantern_update_pending_partial_withdrawals.bytes0
  | .mainPartialG => lantern_update_pending_partial_withdrawals.bytes1
  | .smallPartial => lantern_update_pending_partial_withdrawals.bytes2
  | .smallPartialG => lantern_update_pending_partial_withdrawals.bytes3
  | .mainBuilder => lantern_update_builder_pending_withdrawals.bytes0
  | .smallBuilder => lantern_update_builder_pending_withdrawals.bytes1

def length (p : Variant) := if builder p then 132 else 116
def bodyEnd (p : Variant) := if builder p then 96 else 80

theorem bodySize (p : Variant) : (rawImage p).size = length p := by cases p <;> decide

theorem relocs : lantern_update_pending_partial_withdrawals.relocations0 = [⟨4, ".local+0x6c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x68", "R_RISCV_BRANCH"⟩] ∧
    lantern_update_pending_partial_withdrawals.relocations1 = [⟨4, ".local+0x6c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x68", "R_RISCV_BRANCH"⟩] ∧
    lantern_update_pending_partial_withdrawals.relocations2 = [⟨4, ".local+0x6c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x68", "R_RISCV_BRANCH"⟩] ∧
    lantern_update_pending_partial_withdrawals.relocations3 = [⟨4, ".local+0x6c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x68", "R_RISCV_BRANCH"⟩] ∧
    lantern_update_builder_pending_withdrawals.relocations0 = [⟨4, ".local+0x7c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x78", "R_RISCV_BRANCH"⟩] ∧
    lantern_update_builder_pending_withdrawals.relocations1 = [⟨4, ".local+0x7c", "R_RISCV_BRANCH"⟩, ⟨24, ".local+0x78", "R_RISCV_BRANCH"⟩] := by decide

def linkedByte (p : Variant) (i : Nat) : BitVec 8 :=
  let raw := (rawImage p)[i]!.toBitVec
  if i = 5 then raw ||| (if builder p then 12 else 4) else
  if i = 7 then raw ||| (if builder p then 6 else 6) else
  if i = 25 then raw ||| (if builder p then 0 else 8) else
  if i = 27 then raw ||| (if builder p then 6 else 4) else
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
  window : RAMWindow b (length p)
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat (length p) q → canRead q 1 = true

structure Image (p : Variant) (e : Env) : Prop where
  size : e.textBytes = (length p)
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (length p) q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.version e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.state) a.stateBytes ∧ RAMWindow (addr a.request) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 17 + 14 * remaining a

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
    (h : Placed p canRead base m) {off : Nat} (ho : off < (length p)) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ (length p)) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ (length p))
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ (length p) ∨ off % 4 = 2)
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
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ (length p))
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

abbrev mulInst : instruction := .Make_instruction_M (.MUL (.Regidx 15, .Regidx 6, .Regidx 15, mulOp))

abbrev upper (v : BitVec 20) : instruction := .Make_instruction_U (.UTYPE (v,.Regidx 17,.LUI))

abbrev wideRet : instruction := .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5))
abbrev hi (p : Variant) : BitVec 20 := BitVec.ofNat 20 ((offset p + 2048) / 4096)
abbrev lo (p : Variant) : BitVec 12 := BitVec.ofNat 12 (offset p % 4096)


abbrev delta (p : Variant) := BitVec.ofNat 12 (stride p)
abbrev turn (p : Variant) := BitVec.ofNat 13 (length p-12)
abbrev last (p : Variant) := BitVec.ofNat 13 (length p-36)
abbrev again (p : Variant) := BitVec.ofNat 13 (8192+44-bodyEnd p)

theorem decode0 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (0) (readAt 6 11 0) := by
  have h : word p (0) = 0x5b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode4 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (4) (br 6 0 (turn p) .BEQ) := by
  cases p
  · have h : word .mainPartial (4) = 0x6030463#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (4) = 0x6030463#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (4) = 0x6030463#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (4) = 0x6030463#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (4) = 0x6030c63#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (4) = 0x6030c63#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode8 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (8) (upper (hi p)) := by
  cases p
  · have h : word .mainPartial (8) = 0x29c8b7#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (8) = 0x29c8b7#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (8) = 0x38b7#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (8) = 0x38b7#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (8) = 0x29d8b7#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (8) = 0x38b7#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode12 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (12) (addi 17 17 (lo p)) := by
  cases p
  · have h : word .mainPartial (12) = 0x2c888893#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (12) = 0x2d888893#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (12) = 0x8c888893#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (12) = 0x8d888893#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (12) = 0x71088893#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (12) = 0xd1888893#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode16 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (16) (alu 5 10 17 .ADD) := by
  have h : word p (16) = 0x11502b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode20 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (20) (readAt 7 5 8) := by
  have h : word p (20) = 0x82b383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode24 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (24) (br 6 7 (last p) .BGEU) := by
  cases p
  · have h : word .mainPartial (24) = 0x4737863#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (24) = 0x4737863#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (24) = 0x4737863#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (24) = 0x4737863#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (24) = 0x6737063#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (24) = 0x6737063#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode28 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (28) (alu 7 7 6 .SUB) := by
  have h : word p (28) = 0x406383b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode32 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (32) (publish 7 5 8) := by
  have h : word p (32) = 0x72b423#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode36 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (36) (readAt 14 5 0) := by
  have h : word p (36) = 0x2b703#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode40 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (40) (alu 14 10 14 .ADD) := by
  have h : word p (40) = 0xe50733#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode44 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (44) (addi 15 0 (delta p)) := by
  cases p
  · have h : word .mainPartial (44) = 0x1800793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (44) = 0x1800793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (44) = 0x1800793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (44) = 0x1800793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (44) = 0x2800793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (44) = 0x2800793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode48 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (48) (mulInst) := by
  have h : word p (48) = 0x2f307b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode52 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (52) (alu 15 14 15 .ADD) := by
  have h : word p (52) = 0xf707b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode56 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (56) (readAt 6 15 0) := by
  have h : word p (56) = 0x7b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode60 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (60) (publish 6 14 0) := by
  have h : word p (60) = 0x673023#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode64 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (64) (readAt 6 15 8) := by
  have h : word p (64) = 0x87b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode68 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (68) (publish 6 14 8) := by
  have h : word p (68) = 0x673423#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode72 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (72) (readAt 6 15 16) := by
  have h : word p (72) = 0x107b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode76 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (76) (publish 6 14 16) := by
  have h : word p (76) = 0x673823#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode80 (p : Variant) (hu : builder p = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (80) (readAt 6 15 24) := by
  have h : word p (80) = 0x187b303#32 := by cases p <;> first | (revert hu;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode84 (p : Variant) (hu : builder p = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (84) (publish 6 14 24) := by
  have h : word p (84) = 0x673c23#32 := by cases p <;> first | (revert hu;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode88 (p : Variant) (hu : builder p = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (88) (readAt 6 15 32) := by
  have h : word p (88) = 0x207b303#32 := by cases p <;> first | (revert hu;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode92 (p : Variant) (hu : builder p = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (92) (publish 6 14 32) := by
  have h : word p (92) = 0x2673023#32 := by cases p <;> first | (revert hu;decide) | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail0 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+0) (addi 15 15 (delta p)) := by
  cases p
  · have h : word .mainPartial (bodyEnd .mainPartial+0) = 0x1878793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (bodyEnd .mainPartialG+0) = 0x1878793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (bodyEnd .smallPartial+0) = 0x1878793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (bodyEnd .smallPartialG+0) = 0x1878793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (bodyEnd .mainBuilder+0) = 0x2878793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (bodyEnd .smallBuilder+0) = 0x2878793#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail1 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+4) (addi 14 14 (delta p)) := by
  cases p
  · have h : word .mainPartial (bodyEnd .mainPartial+4) = 0x1870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (bodyEnd .mainPartialG+4) = 0x1870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (bodyEnd .smallPartial+4) = 0x1870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (bodyEnd .smallPartialG+4) = 0x1870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (bodyEnd .mainBuilder+4) = 0x2870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (bodyEnd .smallBuilder+4) = 0x2870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail2 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+8) (addi 7 7 4095) := by
  have h : word p (bodyEnd p+8) = 0xfff38393#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail3 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+12) (br 7 0 (again p) .BNE) := by
  cases p
  · have h : word .mainPartial (bodyEnd .mainPartial+12) = 0xfc039ee3#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainPartialG (bodyEnd .mainPartialG+12) = 0xfc039ee3#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartial (bodyEnd .smallPartial+12) = 0xfc039ee3#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallPartialG (bodyEnd .smallPartialG+12) = 0xfc039ee3#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .mainBuilder (bodyEnd .mainBuilder+12) = 0xfc0396e3#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .smallBuilder (bodyEnd .smallBuilder+12) = 0xfc0396e3#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail4 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+16) (addi 10 0 0) := by
  have h : word p (bodyEnd p+16) = 0x513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail5 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+20) (wideRet) := by
  have h : word p (bodyEnd p+20) = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail6 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+24) (publish 0 5 8) := by
  have h : word p (bodyEnd p+24) = 0x2b423#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail7 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+28) (addi 10 0 0) := by
  have h : word p (bodyEnd p+28) = 0x513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem tail8 (p : Variant) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m (bodyEnd p+32) (wideRet) := by
  have h : word p (bodyEnd p+32) = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [turn,last,delta,again,bodyEnd,length,stride,builder,hi,lo,offset,run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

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

private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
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

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]

private theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]


theorem retireMul (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 mulInst :=
  retireGpr h b 4 _ 15 _ (exec_MUL _ s (h.regs.next _) 15 6 15 mulOp)

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]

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


theorem retireSub (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .SUB) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .SUB)

private theorem luiExec (m : SailMachine) (imm : BitVec 20) :
    (executeSupported (upper imm)).run m =
      .ok (.Retire_Success ()) (writeGpr m 17 ((imm ++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem retireUpper (m : SailMachine) (s : CPU)
    (h : Agrees canRead m s) (b : ScalarBoard m) (imm : BitVec 20) :
    Retired canRead m s 4 (upper imm) :=
  retireGpr h b 4 _ 17 _ (luiExec _ imm)

end Lantern.Proofs.RISCV64.WithdrawalQueue
