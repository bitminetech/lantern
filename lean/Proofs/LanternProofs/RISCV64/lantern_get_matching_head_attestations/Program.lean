import LanternProofs.GetMatchingHeadAttestations
import LanternModels.RISCV64.lantern_get_matching_head_attestationsImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_get_matching_head_attestations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetMatchingHeadAttestations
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
  | .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU)) =>
      if decide ((s.reg y).toNat ≤ (s.reg x).toNat) then {s with pc := s.pc + v.signExtend 64}
      else cpuAdvance s 4
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs).toNat < (imm.signExtend 64).toNat then 1 else 0)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .XOR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ^^^ s.reg rs2)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& imm.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 - s.reg rs2)
  | .Make_instruction_U (.UTYPE (imm,.Regidx rd,.LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .AND)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& s.reg rs2)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, true, 1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64)
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev contract := spec

abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rd, .Regidx base, 8))

def lengthOf (_ : Shape) := 368
def rawImage (p : Shape) := match p with
  | .mainnet => lantern_get_matching_head_attestations.bytes0
  | .minimal => lantern_get_matching_head_attestations.bytes1

theorem bodySize (p : Shape) : (rawImage p).size = lengthOf p := by cases p <;> decide

theorem relocs : lantern_get_matching_head_attestations.relocations0 =
    [⟨24,".local+0x2c","R_RISCV_BRANCH"⟩,
     ⟨28,".local+0x160","R_RISCV_BRANCH"⟩,
     ⟨36,".local+0x160","R_RISCV_BRANCH"⟩,
     ⟨60,".local+0x168","R_RISCV_BRANCH"⟩,
     ⟨68,".local+0x13c","R_RISCV_BRANCH"⟩,
     ⟨80,".local+0x150","R_RISCV_BRANCH"⟩,
     ⟨96,".local+0x158","R_RISCV_BRANCH"⟩,
     ⟨128,".local+0x13c","R_RISCV_BRANCH"⟩,
     ⟨144,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨156,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨168,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨180,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨192,".local+0x150","R_RISCV_BRANCH"⟩,
     ⟨208,".local+0x158","R_RISCV_BRANCH"⟩,
     ⟨212,".local+0x150","R_RISCV_BRANCH"⟩,
     ⟨244,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨256,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨268,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨280,".local+0x12c","R_RISCV_BRANCH"⟩,
     ⟨312,".local+0x80","R_RISCV_BRANCH"⟩] ∧
    lantern_get_matching_head_attestations.relocations1 = lantern_get_matching_head_attestations.relocations0 := by decide

def linkedByte (p : Shape) (i : Nat) : BitVec 8 :=
  let raw := (rawImage p)[i]!.toBitVec
  if i = 25 then raw ||| 10 else
  if i = 29 then raw ||| 2 else
  if i = 31 then raw ||| 20 else
  if i = 37 then raw ||| 14 else
  if i = 39 then raw ||| 18 else
  if i = 61 then raw ||| 6 else
  if i = 63 then raw ||| 18 else
  if i = 69 then raw ||| 12 else
  if i = 71 then raw ||| 14 else
  if i = 83 then raw ||| 16 else
  if i = 97 then raw ||| 12 else
  if i = 99 then raw ||| 14 else
  if i = 129 then raw ||| 14 else
  if i = 131 then raw ||| 10 else
  if i = 145 then raw ||| 14 else
  if i = 147 then raw ||| 8 else
  if i = 157 then raw ||| 8 else
  if i = 159 then raw ||| 8 else
  if i = 169 then raw ||| 2 else
  if i = 171 then raw ||| 8 else
  if i = 181 then raw ||| 12 else
  if i = 183 then raw ||| 6 else
  if i = 193 then raw ||| 8 else
  if i = 195 then raw ||| 8 else
  if i = 209 then raw ||| 4 else
  if i = 211 then raw ||| 8 else
  if i = 213 then raw ||| 14 else
  if i = 215 then raw ||| 6 else
  if i = 245 then raw ||| 12 else
  if i = 247 then raw ||| 2 else
  if i = 257 then raw ||| 6 else
  if i = 259 then raw ||| 2 else
  if i = 271 then raw ||| 2 else
  if i = 281 then raw ||| 10 else
  if i = 312 then raw ||| 128 else
  if i = 313 then raw ||| 4 else
  if i = 315 then raw ||| 244 else
  raw
abbrev half (p : Shape) (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (p : Shape) (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (p : Shape) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (p : Shape) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

def BytesLoaded (p : Shape) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < (lengthOf p), m (b + addr j) = linkedByte p j

structure Placed (p : Shape) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b (lengthOf p)
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat (lengthOf p) q → canRead q 1 = true

structure Image (p : Shape) (e : Env) : Prop where
  size : e.textBytes = (lengthOf p)
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (lengthOf p) q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image (shape a) e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.state) a.extent ∧ RAMWindow (addr a.out) a.room ∧ RAMWindow (addr a.epoch) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 60 + 64*a.count

variable {p : Shape}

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
abbrev wideRet : instruction := .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5))

abbrev product (rd x y : Reg) : instruction := .Make_instruction_M (.MUL (.Regidx y,.Regidx x,.Regidx rd,mulOp))
theorem decode0 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 (readAt 13 10 48) := by
  have h : word p 0 = 0x3053683#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode4 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 (shift 13 13 (BitVec.ofNat 6 (log2SlotsPerEpoch p)) .SRLI) := by
  cases p
  · have h : word .mainnet 4 = 0x56d693#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 4 = 0x36d693#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode8 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 8 (readAt 6 11 0) := by
  have h : word p 8 = 0x5b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode12 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 12 (high 14 (curRef p)) := by
  cases p
  · have h : word .mainnet 12 = 0x290737#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 12 = 0x2737#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode16 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 16 (addi 14 14 (lower (curRef p))) := by
  cases p
  · have h : word .mainnet 16 = 0x15870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 16 = 0xb5870713#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode20 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 20 (alu 14 10 14 .ADD) := by
  have h : word p 20 = 0xe50733#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode24 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 24 (br 6 13 20 .BEQ) := by
  have h : word p 24 = 0xd30a63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode28 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 28 (br 13 6 324 .BLTU) := by
  have h : word p 28 = 0x1466e263#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode32 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 32 (addi 13 13 (-1)) := by
  have h : word p 32 = 0xfff68693#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode36 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 36 (br 6 13 316 .BNE) := by
  have h : word p 36 = 0x12d31e63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode40 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 40 (addi 14 14 (-16)) := by
  have h : word p 40 = 0xff070713#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode44 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 44 (readAt 15 14 8) := by
  have h : word p 44 = 0x873783#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode48 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 48 (shift 5 15 3 .SLLI) := by
  have h : word p 48 = 0x379293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode52 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 52 (addi 5 5 24) := by
  have h : word p 52 = 0x1828293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode56 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 56 (readAt 7 12 0) := by
  have h : word p 56 = 0x63383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode60 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 60 (br 7 5 300 .BLTU) := by
  have h : word p 60 = 0x1253e663#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode64 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 64 (addi 28 0 0) := by
  have h : word p 64 = 0xe13#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode68 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 68 (br 15 0 248 .BEQ) := by
  have h : word p 68 = 0xe078c63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode72 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 72 (shift 6 6 (BitVec.ofNat 6 (log2SlotsPerEpoch p)) .SLLI) := by
  cases p
  · have h : word .mainnet 72 = 0x531313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 72 = 0x331313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode76 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 76 (readAt 7 10 48) := by
  have h : word p 76 = 0x3053383#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode80 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 80 (br 6 7 256 .BGEU) := by
  have h : word p 80 = 0x10737063#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode84 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 84 (addi 5 0 1) := by
  have h : word p 84 = 0x100293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode88 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 88 (shift 5 5 (BitVec.ofNat 6 (bits p)) .SLLI) := by
  cases p
  · have h : word .mainnet 88 = 0xd29293#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 88 = 0x629293#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode92 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 92 (alu 5 6 5 .ADD) := by
  have h : word p 92 = 0x5302b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode96 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 96 (br 5 6 248 .BLTU) := by
  have h : word p 96 = 0xe62ec63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode100 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 100 (shift 6 6 (BitVec.ofNat 6 (64-bits p)) .SLLI) := by
  cases p
  · have h : word .mainnet 100 = 0x3331313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 100 = 0x3a31313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode104 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 104 (shift 6 6 (BitVec.ofNat 6 (64-bits p)) .SRLI) := by
  cases p
  · have h : word .mainnet 104 = 0x3335313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 104 = 0x3a35313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode108 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 108 (shift 6 6 5 .SLLI) := by
  have h : word p 108 = 0x531313#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode112 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 112 (addi 29 10 184) := by
  have h : word p 112 = 0xb850e93#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode116 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 116 (alu 29 29 6 .ADD) := by
  have h : word p 116 = 0x6e8eb3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode120 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 120 (readAt 16 14 0) := by
  have h : word p 120 = 0x73803#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode124 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 124 (addi 17 0 0) := by
  have h : word p 124 = 0x893#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode128 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 128 (br 17 15 188 .BGEU) := by
  have h : word p 128 = 0xaf8fe63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode132 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 132 (alu 7 10 16 .ADD) := by
  have h : word p 132 = 0x10503b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode136 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 136 (readAt 30 7 120) := by
  have h : word p 136 = 0x783bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode140 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 140 (readAt 31 29 0) := by
  have h : word p 140 = 0xebf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode144 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 144 (br 30 31 156 .BNE) := by
  have h : word p 144 = 0x9ff1e63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode148 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 148 (readAt 30 7 128) := by
  have h : word p 148 = 0x803bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode152 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 152 (readAt 31 29 8) := by
  have h : word p 152 = 0x8ebf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode156 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 156 (br 30 31 144 .BNE) := by
  have h : word p 156 = 0x9ff1863#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode160 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 160 (readAt 30 7 136) := by
  have h : word p 160 = 0x883bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode164 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 164 (readAt 31 29 16) := by
  have h : word p 164 = 0x10ebf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode168 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 168 (br 30 31 132 .BNE) := by
  have h : word p 168 = 0x9ff1263#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode172 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 172 (readAt 30 7 144) := by
  have h : word p 172 = 0x903bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode176 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 176 (readAt 31 29 24) := by
  have h : word p 176 = 0x18ebf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode180 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 180 (br 30 31 120 .BNE) := by
  have h : word p 180 = 0x7ff1c63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode184 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 184 (readAt 6 7 24) := by
  have h : word p 184 = 0x183b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode188 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 188 (readAt 30 10 48) := by
  have h : word p 188 = 0x3053f03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode192 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 192 (br 6 30 144 .BGEU) := by
  have h : word p 192 = 0x9e37863#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode196 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 196 (addi 5 0 1) := by
  have h : word p 196 = 0x100293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode200 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 200 (shift 5 5 (BitVec.ofNat 6 (bits p)) .SLLI) := by
  cases p
  · have h : word .mainnet 200 = 0xd29293#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 200 = 0x629293#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode204 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 204 (alu 5 6 5 .ADD) := by
  have h : word p 204 = 0x5302b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode208 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 208 (br 5 6 136 .BLTU) := by
  have h : word p 208 = 0x862e463#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode212 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 212 (br 5 30 124 .BLTU) := by
  have h : word p 212 = 0x7e2ee63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode216 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 216 (shift 6 6 (BitVec.ofNat 6 (64-bits p)) .SLLI) := by
  cases p
  · have h : word .mainnet 216 = 0x3331313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 216 = 0x3a31313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode220 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 220 (shift 6 6 (BitVec.ofNat 6 (64-bits p)) .SRLI) := by
  cases p
  · have h : word .mainnet 220 = 0x3335313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


  · have h : word .minimal 220 = 0x3a35313#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl


theorem decode224 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 224 (shift 6 6 5 .SLLI) := by
  have h : word p 224 = 0x531313#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode228 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 228 (addi 5 10 184) := by
  have h : word p 228 = 0xb850293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode232 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 232 (alu 5 5 6 .ADD) := by
  have h : word p 232 = 0x6282b3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode236 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 236 (readAt 30 7 40) := by
  have h : word p 236 = 0x283bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode240 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 240 (readAt 31 5 0) := by
  have h : word p 240 = 0x2bf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode244 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 244 (br 30 31 56 .BNE) := by
  have h : word p 244 = 0x3ff1c63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode248 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 248 (readAt 30 7 48) := by
  have h : word p 248 = 0x303bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode252 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 252 (readAt 31 5 8) := by
  have h : word p 252 = 0x82bf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode256 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 256 (br 30 31 44 .BNE) := by
  have h : word p 256 = 0x3ff1663#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode260 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 260 (readAt 30 7 56) := by
  have h : word p 260 = 0x383bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode264 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 264 (readAt 31 5 16) := by
  have h : word p 264 = 0x102bf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode268 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 268 (br 30 31 32 .BNE) := by
  have h : word p 268 = 0x3ff1063#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode272 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 272 (readAt 30 7 64) := by
  have h : word p 272 = 0x403bf03#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode276 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 276 (readAt 31 5 24) := by
  have h : word p 276 = 0x182bf83#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode280 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 280 (br 30 31 20 .BNE) := by
  have h : word p 280 = 0x1ff1a63#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode284 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 284 (shift 6 28 3 .SLLI) := by
  have h : word p 284 = 0x3e1313#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode288 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 288 (alu 6 12 6 .ADD) := by
  have h : word p 288 = 0x660333#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode292 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 292 (publish 16 6 24) := by
  have h : word p 292 = 0x1033c23#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode296 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 296 (addi 28 28 1) := by
  have h : word p 296 = 0x1e0e13#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode300 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 300 (readAt 6 7 0) := by
  have h : word p 300 = 0x3b303#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode304 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 304 (alu 16 16 6 .ADD) := by
  have h : word p 304 = 0x680833#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode308 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 308 (addi 17 17 1) := by
  have h : word p 308 = 0x188893#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode312 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 312 (br 0 0 (-184) .BGEU) := by
  have h : word p 312 = 0xf40074e3#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode316 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 316 (addi 5 0 24) := by
  have h : word p 316 = 0x1800293#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode320 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 320 (publish 5 12 8) := by
  have h : word p 320 = 0x563423#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode324 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 324 (publish 28 12 16) := by
  have h : word p 324 = 0x1c63823#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode328 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 328 (addi 10 0 0) := by
  have h : word p 328 = 0x513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode332 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 332 (wideRet) := by
  have h : word p 332 = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode336 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 336 (addi 10 0 2) := by
  have h : word p 336 = 0x200513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode340 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 340 (wideRet) := by
  have h : word p 340 = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode344 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 344 (addi 10 0 4) := by
  have h : word p 344 = 0x400513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode348 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 348 (wideRet) := by
  have h : word p 348 = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode352 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 352 (addi 10 0 3) := by
  have h : word p 352 = 0x300513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode356 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 356 (wideRet) := by
  have h : word p 356 = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode360 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 360 (addi 10 0 1) := by
  have h : word p 360 = 0x100513#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl



theorem decode364 (p : Shape) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 364 (wideRet) := by
  have h : word p 364 = 0x8067#32 := by cases p <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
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

theorem retireProduct (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd x y : Reg) : Retired canRead m s 4 (product rd x y) :=
  retireGpr h b 4 _ rd _ (exec_MUL _ s (h.regs.next _) y x rd mulOp)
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

theorem exec_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem retireHigh (r : Reg) (n : Nat) (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 (high r n) :=
  retireGpr h b 4 _ r _ (exec_LUI _ (upper n) r)

theorem retireAnd (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .AND) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .AND)

theorem retireSub (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (rd rs1 rs2 : Reg) : Retired canRead m s 4 (alu rd rs1 rs2 .SUB) :=
  retireGpr h b 4 _ rd _ (exec_RTYPE _ s (h.regs.next _) rs2 rs1 rd .SUB)

end Lantern.Proofs.RISCV64.lantern_get_matching_head_attestations
