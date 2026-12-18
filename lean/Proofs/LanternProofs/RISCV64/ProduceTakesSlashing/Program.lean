import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_node_aggregate.Retire
import LanternProofs.RISCV64.NodeEth1Period.Program
import LanternProofs.ProduceTakesSlashing
import LanternModels.RISCV64.lantern_produce_takes_slashingImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceTakesSlashing

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceTakesSlashing
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm,.Regidx rs,_,true,4)) =>
      [⟨false,s.reg rs + imm.signExtend 64,4⟩]
  | op => lantern_store_size.accesses s op

abbrev immediate (rd rs : Reg) (v : BitVec 12) (op : iop) : instruction :=
  .Make_instruction_I (.ITYPE (v, .Regidx rs, .Regidx rd, op))

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_I (.ITYPE (v, .Regidx x, .Regidx d, .ANDI)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x &&& v.signExtend 64)
  | .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5)) =>
      { s with pc := s.reg 1 &&& ~~~(1#64) }
  | .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU)) =>
      if decide ((s.reg y).toNat ≤ (s.reg x).toNat) then {s with pc := s.pc + v.signExtend 64}
      else cpuAdvance s 4
  | .Make_instruction_J (.JAL (v, .Regidx _)) => {s with pc := s.pc + v.signExtend 64}
  | .Make_instruction_L (.LOAD (imm,.Regidx rs,.Regidx rd,true,4)) =>
      cpuPut (cpuAdvance s 4) rd ((read32Mem s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx rd,.OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x ||| s.reg y)
  | _ => lantern_store_size.cpuStep s i
abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep



abbrev contract := spec


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish : instruction := .Make_instruction_S (.STORE (0, .Regidx 5, .Regidx 13, 8))

abbrev rawImage := lantern_produce_takes_slashing.bytes0
abbrev relocs := lantern_produce_takes_slashing.relocations0


theorem bodySize : rawImage.size = 236 := by decide


theorem relocationTargets : relocs =
    [⟨8, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨16, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨28, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨40, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨52, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨60, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨72, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨84, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨96, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨100, ".local+0xd4", "R_RISCV_BRANCH"⟩,
     ⟨132, ".local+0xc4", "R_RISCV_BRANCH"⟩,
     ⟨136, ".local+0xcc", "R_RISCV_BRANCH"⟩,
     ⟨144, ".local+0xdc", "R_RISCV_BRANCH"⟩,
     ⟨160, ".local+0xac", "R_RISCV_BRANCH"⟩,
     ⟨168, ".local+0xc0", "R_RISCV_BRANCH"⟩,
     ⟨188, ".local+0x90", "R_RISCV_JAL"⟩,
     ⟨200, ".local+0x60", "R_RISCV_JAL"⟩,
     ⟨208, ".local+0x60", "R_RISCV_JAL"⟩,
     ⟨216, ".local+0xe0", "R_RISCV_JAL"⟩] := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  let raw := rawImage[i]!.toBitVec
  if i = 9 then raw ||| 0x6 else
  if i = 11 then raw ||| 0xc else
  if i = 17 then raw ||| 0x2 else
  if i = 19 then raw ||| 0xc else
  if i = 29 then raw ||| 0xc else
  if i = 31 then raw ||| 0xa else
  if i = 41 then raw ||| 0x6 else
  if i = 43 then raw ||| 0xa else
  if i = 55 then raw ||| 0xa else
  if i = 61 then raw ||| 0xc else
  if i = 63 then raw ||| 0x8 else
  if i = 73 then raw ||| 0x6 else
  if i = 75 then raw ||| 0x8 else
  if i = 87 then raw ||| 0x8 else
  if i = 97 then raw ||| 0xa else
  if i = 99 then raw ||| 0x6 else
  if i = 101 then raw ||| 0x8 else
  if i = 103 then raw ||| 0x6 else
  if i = 135 then raw ||| 0x4 else
  if i = 137 then raw ||| 0x2 else
  if i = 139 then raw ||| 0x4 else
  if i = 145 then raw ||| 0x6 else
  if i = 147 then raw ||| 0x4 else
  if i = 161 then raw ||| 0x6 else
  if i = 169 then raw ||| 0xc else
  if i = 189 then raw ||| 0xf0 else
  if i = 190 then raw ||| 0x5f else
  if i = 191 then raw ||| 0xfd else
  if i = 201 then raw ||| 0xf0 else
  if i = 202 then raw ||| 0x9f else
  if i = 203 then raw ||| 0xf9 else
  if i = 209 then raw ||| 0xf0 else
  if i = 210 then raw ||| 0x1f else
  if i = 211 then raw ||| 0xf9 else
  if i = 218 then raw ||| 0x80 else
  raw

abbrev half (offset : Nat) := halfAt (linkedByte) offset
abbrev word (offset : Nat) := wordAt (linkedByte) offset

abbrev Dec16 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half o)).run m = .ok i m

abbrev Dec32 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word o)).run m = .ok i m

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 236, m (b + addr j) = linkedByte j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 236
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded b m
  mapped : ∀ q, Within b.toNat 236 q → canRead q 1 = true

structure Image (e : Env) : Prop where
  size : e.textBytes = 236
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 236 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.lengths) 16 ∧ RAMWindow (addr a.bytes) a.size ∧
  RAMWindow (addr a.records) (used a.draft) ∧ RAMWindow (addr a.out) 8

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := budget a

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 2 ≤ 236) :
    readValue m (base + addr off) 2 = half off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 4 ≤ 236) :
    readValue m (base + addr off) 4 = word off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 236) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 236) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 236)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 236 ∨ off % 4 = 2)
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
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 236)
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


abbrev lwu (dst src : Reg) (v : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (v, .Regidx src, .Regidx dst, true, 4))
abbrev jump (v : BitVec 21) : instruction := .Make_instruction_J (.JAL (v,.Regidx 0))

abbrev wideRet : instruction := .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5))


private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl


theorem decode0 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 0 (readAt 17 11 0) := by
  have h : word 0 = 0x0005b883#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode4 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 4 (addi 5 0 464) := by
  have h : word 4 = 0x1d000293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode8 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 8 (br 17 5 204 .BLTU) := by
  have h : word 8 = 0x0c58e663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode12 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 12 (immediate 5 17 7 .ANDI) := by
  have h : word 12 = 0x0078f293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode16 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 16 (br 5 0 196 .BNE) := by
  have h : word 16 = 0x0c029263#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode20 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 20 (lwu 5 10 0) := by
  have h : word 20 = 0x00056283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode24 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 24 (addi 6 0 8) := by
  have h : word 24 = 0x00800313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode28 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 28 (br 5 6 184 .BNE) := by
  have h : word 28 = 0x0a629c63#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode32 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 32 (lwu 15 10 4) := by
  have h : word 32 = 0x00456783#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode36 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 36 (addi 5 0 236) := by
  have h : word 36 = 0x0ec00293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode40 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 40 (br 15 5 172 .BLTU) := by
  have h : word 40 = 0x0a57e663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode44 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 44 (immediate 5 15 7 .ANDI) := by
  have h : word 44 = 0x0077f293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode48 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 48 (addi 6 0 4) := by
  have h : word 48 = 0x00400313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode52 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 52 (br 5 6 160 .BNE) := by
  have h : word 52 = 0x0a629063#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode56 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 56 (addi 16 15 228) := by
  have h : word 56 = 0x0e478813#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode60 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 60 (br 17 16 152 .BLTU) := by
  have h : word 60 = 0x0908ec63#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode64 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 64 (lwu 5 10 8) := by
  have h : word 64 = 0x00856283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode68 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 68 (addi 6 0 228) := by
  have h : word 68 = 0x0e400313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode72 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 72 (br 5 6 140 .BNE) := by
  have h : word 72 = 0x08629663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode76 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 76 (alu 5 10 15 .ADD) := by
  have h : word 76 = 0x00f502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode80 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 80 (lwu 5 5 0) := by
  have h : word 80 = 0x0002e283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode84 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 84 (br 5 6 128 .BNE) := by
  have h : word 84 = 0x08629063#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode88 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 88 (addi 14 0 236) := by
  have h : word 88 = 0x0ec00713#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode92 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 92 (readAt 31 11 8) := by
  have h : word 92 = 0x0085bf83#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode96 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 96 (br 14 15 116 .BGEU) := by
  have h : word 96 = 0x06f77a63#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode100 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 100 (br 16 17 112 .BGEU) := by
  have h : word 100 = 0x07187863#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode104 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 104 (alu 5 10 14 .ADD) := by
  have h : word 104 = 0x00e502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode108 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 108 (lwu 7 5 0) := by
  have h : word 108 = 0x0002e383#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode112 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 112 (lwu 5 5 4) := by
  have h : word 112 = 0x0042e283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode116 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 116 (shift 5 5 32 .SLLI) := by
  have h : word 116 = 0x02029293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode120 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 120 (alu 7 7 5 .OR) := by
  have h : word 120 = 0x0053e3b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode124 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 124 (alu 5 10 16 .ADD) := by
  have h : word 124 = 0x010502b3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode128 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 128 (readAt 28 5 0) := by
  have h : word 128 = 0x0002be03#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode132 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 132 (br 7 28 64 .BLTU) := by
  have h : word 132 = 0x05c3e063#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode136 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 136 (br 28 7 68 .BLTU) := by
  have h : word 136 = 0x047e6263#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode140 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 140 (addi 29 0 0) := by
  have h : word 140 = 0x00000e93#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode144 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 144 (br 29 31 76 .BGEU) := by
  have h : word 144 = 0x05fef663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode148 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 148 (alu 30 12 29 .ADD) := by
  have h : word 148 = 0x01d60f33#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode152 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 152 (readAt 5 30 0) := by
  have h : word 152 = 0x000f3283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode156 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 156 (addi 6 0 5) := by
  have h : word 156 = 0x00500313#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode160 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 160 (br 5 6 12 .BNE) := by
  have h : word 160 = 0x00629663#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode164 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 164 (readAt 5 30 24) := by
  have h : word 164 = 0x018f3283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode168 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 168 (br 5 7 24 .BEQ) := by
  have h : word 168 = 0x00728c63#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode172 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 172 (readAt 5 30 8) := by
  have h : word 172 = 0x008f3283#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode176 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 176 (addi 5 5 23) := by
  have h : word 176 = 0x01728293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode180 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 180 (immediate 5 5 4088 .ANDI) := by
  have h : word 180 = 0xff82f293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode184 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 184 (alu 29 29 5 .ADD) := by
  have h : word 184 = 0x005e8eb3#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode188 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 188 (jump (-44)) := by
  have h : word 188 = 0xfd5ff06f#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode192 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 192 (addi 16 16 8) := by
  have h : word 192 = 0x00880813#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode196 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 196 (addi 14 14 8) := by
  have h : word 196 = 0x00870713#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode200 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 200 (jump (-104)) := by
  have h : word 200 = 0xf99ff06f#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode204 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 204 (addi 16 16 8) := by
  have h : word 204 = 0x00880813#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode208 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 208 (jump (-112)) := by
  have h : word 208 = 0xf91ff06f#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode212 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 212 (addi 5 0 0) := by
  have h : word 212 = 0x00000293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode216 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 216 (jump (8)) := by
  have h : word 216 = 0x0080006f#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode220 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 220 (addi 5 0 1) := by
  have h : word 220 = 0x00100293#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode224 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 224 (publish) := by
  have h : word 224 = 0x0056b023#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode228 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 228 (addi 10 0 0) := by
  have h : word 228 = 0x00000513#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode232 (m : SailMachine) (b : ScalarBoard m) :
    Dec32 m 232 (wideRet) := by
  have h : word 232 = 0x00008067#32 := by decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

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

theorem retireBeq (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BEQ) := by
  let cond := decide (s.reg x = s.reg y)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : s.reg x = s.reg y <;> simpa [cond, hc] using he
  · by_cases hc : s.reg x = s.reg y <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]



theorem retireJump (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (imm : BitVec 21) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (jump imm) := by
  apply retireBranchAux h b _ true (s.pc + imm.signExtend 64)
  · exact run_JAL (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) 0 imm _ (lookup_setNextPC _ _) hi hp
  · rfl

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




end Lantern.Proofs.RISCV64.ProduceTakesSlashing
