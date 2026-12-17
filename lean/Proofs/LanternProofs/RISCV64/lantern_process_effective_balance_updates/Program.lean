import LanternProofs.ProcessEffectiveBalanceUpdates
import LanternModels.RISCV64.lantern_process_effective_balance_updatesImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessEffectiveBalanceUpdates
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
  | .Make_instruction_R (.REM (.Regidx v, .Regidx u, .Regidx dst, true)) =>
      cpuPut (cpuAdvance s 4) dst (addr ((s.reg u).toNat % (s.reg v).toNat))
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev contract := spec

abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rd, .Regidx base, 8))

abbrev remInst : instruction := .Make_instruction_R (.REM (.Regidx 7, .Regidx 11, .Regidx 14, true))

def lengthOf (p : Shape) := if p.late then 240 else 216
def rawImage (p : Shape) := match p with
  | .mainnetPre => lantern_process_effective_balance_updates.bytes0
  | .mainnetPost => lantern_process_effective_balance_updates.bytes1
  | .minimalPre => lantern_process_effective_balance_updates.bytes2
  | .minimalPost => lantern_process_effective_balance_updates.bytes3

theorem bodySize (p : Shape) : (rawImage p).size = lengthOf p := by cases p <;> decide
theorem relocsPreFork : lantern_process_effective_balance_updates.relocations0 =
    [⟨60,".local+0x6c","R_RISCV_BRANCH"⟩,
     ⟨76,".local+0xc8","R_RISCV_BRANCH"⟩,
     ⟨80,".local+0x5c","R_RISCV_BRANCH"⟩,
     ⟨88,".local+0xc8","R_RISCV_BRANCH"⟩,
     ⟨104,".local+0x3c","R_RISCV_BRANCH"⟩,
     ⟨120,".local+0xbc","R_RISCV_BRANCH"⟩,
     ⟨136,".local+0x94","R_RISCV_BRANCH"⟩,
     ⟨144,".local+0xac","R_RISCV_BRANCH"⟩,
     ⟨160,".local+0xa8","R_RISCV_BRANCH"⟩,
     ⟨184,".local+0x78","R_RISCV_BRANCH"⟩] ∧
    lantern_process_effective_balance_updates.relocations2 = lantern_process_effective_balance_updates.relocations0 := by decide

def patchPreFork (raw : BitVec 8) (i : Nat) : BitVec 8 :=
  if i = 61 then raw ||| 8 else
  if i = 63 then raw ||| 2 else
  if i = 77 then raw ||| 14 else
  if i = 79 then raw ||| 6 else
  if i = 81 then raw ||| 6 else
  if i = 89 then raw ||| 8 else
  if i = 91 then raw ||| 6 else
  if i = 104 then raw ||| 128 else
  if i = 105 then raw ||| 10 else
  if i = 107 then raw ||| 252 else
  if i = 121 then raw ||| 2 else
  if i = 123 then raw ||| 4 else
  if i = 137 then raw ||| 6 else
  if i = 145 then raw ||| 14 else
  if i = 161 then raw ||| 4 else
  if i = 184 then raw ||| 128 else
  if i = 187 then raw ||| 252 else
  raw
theorem relocsPostFork : lantern_process_effective_balance_updates.relocations1 =
    [⟨60,".local+0x6c","R_RISCV_BRANCH"⟩,
     ⟨76,".local+0xe0","R_RISCV_BRANCH"⟩,
     ⟨80,".local+0x5c","R_RISCV_BRANCH"⟩,
     ⟨88,".local+0xe0","R_RISCV_BRANCH"⟩,
     ⟨104,".local+0x3c","R_RISCV_BRANCH"⟩,
     ⟨120,".local+0xd4","R_RISCV_BRANCH"⟩,
     ⟨136,".local+0x94","R_RISCV_BRANCH"⟩,
     ⟨144,".local+0xc4","R_RISCV_BRANCH"⟩,
     ⟨176,".local+0xb8","R_RISCV_BRANCH"⟩,
     ⟨184,".local+0xc0","R_RISCV_BRANCH"⟩,
     ⟨208,".local+0x78","R_RISCV_BRANCH"⟩] ∧
    lantern_process_effective_balance_updates.relocations3 = lantern_process_effective_balance_updates.relocations1 := by decide

def patchPostFork (raw : BitVec 8) (i : Nat) : BitVec 8 :=
  if i = 61 then raw ||| 8 else
  if i = 63 then raw ||| 2 else
  if i = 77 then raw ||| 10 else
  if i = 79 then raw ||| 8 else
  if i = 81 then raw ||| 6 else
  if i = 89 then raw ||| 4 else
  if i = 91 then raw ||| 8 else
  if i = 104 then raw ||| 128 else
  if i = 105 then raw ||| 10 else
  if i = 107 then raw ||| 252 else
  if i = 121 then raw ||| 14 else
  if i = 123 then raw ||| 4 else
  if i = 137 then raw ||| 6 else
  if i = 145 then raw ||| 10 else
  if i = 147 then raw ||| 2 else
  if i = 177 then raw ||| 4 else
  if i = 185 then raw ||| 4 else
  if i = 208 then raw ||| 128 else
  if i = 209 then raw ||| 4 else
  if i = 211 then raw ||| 250 else
  raw
def linkedByte (p : Shape) (i : Nat) : BitVec 8 :=
  let raw := (rawImage p)[i]!.toBitVec
  if p.late then patchPostFork raw i else patchPreFork raw i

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
  RAMWindow (addr a.state) a.extent ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 32 + 38*a.count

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
namespace PreFork
theorem decode0 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 (high 14 (valRef p)) := by
  cases p <;> try contradiction
  · have h : word .mainnetPre 0 = 0x80737#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .minimalPre 0 = 0x1737#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
theorem decode4 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 (addi 14 14 296) := by
  have h : word p 4 = 0x12870713#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode8 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 8 (alu 14 10 14 .ADD) := by
  have h : word p 8 = 0xe50733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode12 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 12 (readAt 15 14 0) := by
  have h : word p 12 = 0x73783#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode16 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 16 (alu 15 10 15 .ADD) := by
  have h : word p 16 = 0xf507b3#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode20 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 20 (readAt 16 14 16) := by
  have h : word p 20 = 0x1073803#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode24 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 24 (alu 16 10 16 .ADD) := by
  have h : word p 24 = 0x1050833#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode28 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 28 (readAt 17 14 8) := by
  have h : word p 28 = 0x873883#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode32 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 32 (high 5 250000000) := by
  have h : word p 32 = 0xee6b2b7#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode36 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 36 (addi 5 5 (lower 250000000)) := by
  have h : word p 36 = 0x28028293#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode40 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 40 (high 6 1250000000) := by
  have h : word p 40 = 0x4a818337#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode44 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 44 (addi 6 6 (lower 1250000000)) := by
  have h : word p 44 = 0xc8030313#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode48 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 48 (addi 7 15 0) := by
  have h : word p 48 = 0x78393#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode52 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 52 (addi 28 16 0) := by
  have h : word p 52 = 0x80e13#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode56 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 56 (addi 29 17 0) := by
  have h : word p 56 = 0x88e93#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode60 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 60 (br 29 0 48 .BEQ) := by
  have h : word p 60 = 0x20e8863#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode64 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 64 (readAt 11 28 0) := by
  have h : word p 64 = 0xe3583#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode68 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 68 (readAt 12 7 80) := by
  have h : word p 68 = 0x503b603#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode72 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 72 (alu 14 11 5 .ADD) := by
  have h : word p 72 = 0x558733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode76 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 76 (br 14 11 124 .BLTU) := by
  have h : word p 76 = 0x6b76e63#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode80 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 80 (br 14 12 12 .BLTU) := by
  have h : word p 80 = 0xc76663#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode84 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 84 (alu 14 12 6 .ADD) := by
  have h : word p 84 = 0x660733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode88 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 88 (br 14 12 112 .BLTU) := by
  have h : word p 88 = 0x6c76863#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode92 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 92 (addi 7 7 128) := by
  have h : word p 92 = 0x8038393#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode96 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 96 (addi 28 28 8) := by
  have h : word p 96 = 0x8e0e13#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode100 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 100 (addi 29 29 (-1)) := by
  have h : word p 100 = 0xfffe8e93#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode104 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 104 (br 0 0 (-44) .BGEU) := by
  have h : word p 104 = 0xfc007ae3#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode108 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 108 (high 7 1000000000) := by
  have h : word p 108 = 0x3b9ad3b7#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode112 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 112 (addi 7 7 (lower 1000000000)) := by
  have h : word p 112 = 0xa0038393#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode116 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 116 (shift 28 7 5 .SLLI) := by
  have h : word p 116 = 0x539e13#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode120 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 120 (br 17 0 68 .BEQ) := by
  have h : word p 120 = 0x4088263#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode124 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 124 (readAt 11 16 0) := by
  have h : word p 124 = 0x83583#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode128 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 128 (readAt 12 15 80) := by
  have h : word p 128 = 0x507b603#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode132 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 132 (alu 14 11 5 .ADD) := by
  have h : word p 132 = 0x558733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode136 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 136 (br 14 12 12 .BLTU) := by
  have h : word p 136 = 0xc76663#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode140 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 140 (alu 14 12 6 .ADD) := by
  have h : word p 140 = 0x660733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode144 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 144 (br 14 11 28 .BGEU) := by
  have h : word p 144 = 0xb77e63#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode148 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 148 (remInst) := by
  have h : word p 148 = 0x275f733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode152 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 152 (alu 14 11 14 .SUB) := by
  have h : word p 152 = 0x40e58733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode156 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 156 (addi 12 28 0) := by
  have h : word p 156 = 0xe0613#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode160 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 160 (br 12 14 8 .BGEU) := by
  have h : word p 160 = 0xe67463#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode164 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 164 (addi 14 12 0) := by
  have h : word p 164 = 0x60713#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode168 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 168 (publish 14 15 80) := by
  have h : word p 168 = 0x4e7b823#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode172 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 172 (addi 15 15 128) := by
  have h : word p 172 = 0x8078793#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode176 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 176 (addi 16 16 8) := by
  have h : word p 176 = 0x880813#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode180 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 180 (addi 17 17 (-1)) := by
  have h : word p 180 = 0xfff88893#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode184 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 184 (br 0 0 (-64) .BGEU) := by
  have h : word p 184 = 0xfc0070e3#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode188 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 188 (publish 0 13 0) := by
  have h : word p 188 = 0x6b023#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode192 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 192 (addi 10 0 0) := by
  have h : word p 192 = 0x513#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode196 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 196 (wideRet) := by
  have h : word p 196 = 0x8067#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode200 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 200 (addi 11 0 4) := by
  have h : word p 200 = 0x400593#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode204 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 204 (publish 11 13 0) := by
  have h : word p 204 = 0xb6b023#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode208 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 208 (addi 10 0 0) := by
  have h : word p 208 = 0x513#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode212 (p : Shape) (hg : p.late = false) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 212 (wideRet) := by
  have h : word p 212 = 0x8067#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

end PreFork
namespace PostFork
theorem decode0 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 0 (high 14 (valRef p)) := by
  cases p <;> try contradiction
  · have h : word .mainnetPost 0 = 0x80737#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
  · have h : word .minimalPost 0 = 0x1737#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl
theorem decode4 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 4 (addi 14 14 296) := by
  have h : word p 4 = 0x12870713#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode8 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 8 (alu 14 10 14 .ADD) := by
  have h : word p 8 = 0xe50733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode12 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 12 (readAt 15 14 0) := by
  have h : word p 12 = 0x73783#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode16 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 16 (alu 15 10 15 .ADD) := by
  have h : word p 16 = 0xf507b3#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode20 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 20 (readAt 16 14 16) := by
  have h : word p 20 = 0x1073803#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode24 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 24 (alu 16 10 16 .ADD) := by
  have h : word p 24 = 0x1050833#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode28 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 28 (readAt 17 14 8) := by
  have h : word p 28 = 0x873883#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode32 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 32 (high 5 250000000) := by
  have h : word p 32 = 0xee6b2b7#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode36 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 36 (addi 5 5 (lower 250000000)) := by
  have h : word p 36 = 0x28028293#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode40 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 40 (high 6 1250000000) := by
  have h : word p 40 = 0x4a818337#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode44 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 44 (addi 6 6 (lower 1250000000)) := by
  have h : word p 44 = 0xc8030313#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode48 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 48 (addi 7 15 0) := by
  have h : word p 48 = 0x78393#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode52 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 52 (addi 28 16 0) := by
  have h : word p 52 = 0x80e13#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode56 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 56 (addi 29 17 0) := by
  have h : word p 56 = 0x88e93#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode60 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 60 (br 29 0 48 .BEQ) := by
  have h : word p 60 = 0x20e8863#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode64 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 64 (readAt 11 28 0) := by
  have h : word p 64 = 0xe3583#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode68 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 68 (readAt 12 7 80) := by
  have h : word p 68 = 0x503b603#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode72 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 72 (alu 14 11 5 .ADD) := by
  have h : word p 72 = 0x558733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode76 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 76 (br 14 11 148 .BLTU) := by
  have h : word p 76 = 0x8b76a63#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode80 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 80 (br 14 12 12 .BLTU) := by
  have h : word p 80 = 0xc76663#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode84 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 84 (alu 14 12 6 .ADD) := by
  have h : word p 84 = 0x660733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode88 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 88 (br 14 12 136 .BLTU) := by
  have h : word p 88 = 0x8c76463#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode92 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 92 (addi 7 7 128) := by
  have h : word p 92 = 0x8038393#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode96 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 96 (addi 28 28 8) := by
  have h : word p 96 = 0x8e0e13#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode100 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 100 (addi 29 29 (-1)) := by
  have h : word p 100 = 0xfffe8e93#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode104 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 104 (br 0 0 (-44) .BGEU) := by
  have h : word p 104 = 0xfc007ae3#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode108 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 108 (high 7 1000000000) := by
  have h : word p 108 = 0x3b9ad3b7#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode112 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 112 (addi 7 7 (lower 1000000000)) := by
  have h : word p 112 = 0xa0038393#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode116 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 116 (shift 28 7 5 .SLLI) := by
  have h : word p 116 = 0x539e13#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode120 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 120 (br 17 0 92 .BEQ) := by
  have h : word p 120 = 0x4088e63#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode124 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 124 (readAt 11 16 0) := by
  have h : word p 124 = 0x83583#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode128 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 128 (readAt 12 15 80) := by
  have h : word p 128 = 0x507b603#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode132 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 132 (alu 14 11 5 .ADD) := by
  have h : word p 132 = 0x558733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode136 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 136 (br 14 12 12 .BLTU) := by
  have h : word p 136 = 0xc76663#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode140 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 140 (alu 14 12 6 .ADD) := by
  have h : word p 140 = 0x660733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode144 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 144 (br 14 11 52 .BGEU) := by
  have h : word p 144 = 0x2b77a63#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode148 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 148 (remInst) := by
  have h : word p 148 = 0x275f733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode152 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 152 (alu 14 11 14 .SUB) := by
  have h : word p 152 = 0x40e58733#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode156 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 156 (addi 12 28 0) := by
  have h : word p 156 = 0xe0613#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode160 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 160 (readAt 11 15 48) := by
  have h : word p 160 = 0x307b583#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode164 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 164 (shift 11 11 56 .SLLI) := by
  have h : word p 164 = 0x3859593#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode168 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 168 (shift 11 11 56 .SRLI) := by
  have h : word p 168 = 0x385d593#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode172 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 172 (addi 29 0 2) := by
  have h : word p 172 = 0x200e93#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode176 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 176 (br 11 29 8 .BNE) := by
  have h : word p 176 = 0x1d59463#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode180 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 180 (shift 12 7 11 .SLLI) := by
  have h : word p 180 = 0xb39613#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode184 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 184 (br 12 14 8 .BGEU) := by
  have h : word p 184 = 0xe67463#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode188 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 188 (addi 14 12 0) := by
  have h : word p 188 = 0x60713#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode192 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 192 (publish 14 15 80) := by
  have h : word p 192 = 0x4e7b823#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode196 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 196 (addi 15 15 128) := by
  have h : word p 196 = 0x8078793#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode200 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 200 (addi 16 16 8) := by
  have h : word p 200 = 0x880813#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode204 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 204 (addi 17 17 (-1)) := by
  have h : word p 204 = 0xfff88893#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode208 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 208 (br 0 0 (-88) .BGEU) := by
  have h : word p 208 = 0xfa0074e3#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode212 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 212 (publish 0 13 0) := by
  have h : word p 212 = 0x6b023#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode216 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 216 (addi 10 0 0) := by
  have h : word p 216 = 0x513#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode220 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 220 (wideRet) := by
  have h : word p 220 = 0x8067#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode224 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 224 (addi 11 0 4) := by
  have h : word p 224 = 0x400593#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode228 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 228 (publish 11 13 0) := by
  have h : word p 228 = 0xb6b023#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode232 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 232 (addi 10 0 0) := by
  have h : word p 232 = 0x513#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

theorem decode236 (p : Shape) (hg : p.late = true) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 p m 236 (wideRet) := by
  have h : word p 236 = 0x8067#32 := by cases p <;> first | contradiction | decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards,runM m b,encdec_mul_op_backwards] <;> rfl

end PostFork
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

private theorem exec_REMU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_R (.REM (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hmod_lt : (s.reg rs1).toNat % (s.reg rs2).toNat < 2 ^ 64 := by
    have hpos : 0 < (s.reg rs2).toNat := by
      rcases Nat.eq_zero_or_pos (s.reg rs2).toNat with h0 | hp
      · exact absurd (BitVec.eq_of_toNat_eq h0) hnz
      · exact hp
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) (Nat.le_of_lt (s.reg rs2).isLt)
  have htrunc : to_bits_truncate (l := 64)
      (Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat % (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htmod : Int.tmod (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tmod (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tmod]
    rw [htmod]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hmod65 : (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) %
        ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) := by
      change (((s.reg rs1).toNat % (s.reg rs2).toNat : Nat) : Int) % (2 ^ 65 : Int) = _
      omega
    rw [hmod65, Int.toNat_natCast, Nat.mod_eq_of_lt hmod_lt]
  simp [executeSupported, executeScalar, execute_REM, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, htrunc, RETIRE_SUCCESS]

theorem retireRem (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (nz : s.reg 7 ≠ 0#64) : Retired canRead m s 4 remInst :=
  retireGpr h b 4 _ 14 _ (exec_REMU _ s (h.regs.next _) 7 11 14 nz)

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

end Lantern.Proofs.RISCV64.lantern_process_effective_balance_updates
