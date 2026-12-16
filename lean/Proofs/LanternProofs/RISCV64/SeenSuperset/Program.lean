import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternReference.SeenSuperset
import LanternReference.ProduceCopyBits
import LanternModels.RISCV64.lantern_seen_supersetImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (off, .Cregidx 4#3, _)) =>
      [⟨false,s.reg 12 + addr (off.toNat*8),8⟩]
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, _, true, 1)) =>
      [⟨false,s.reg rs + imm.signExtend 64,1⟩]
  | .Make_instruction_S (.STORE (imm, .Regidx _, .Regidx base, 1)) =>
      [⟨true,s.reg base + imm.signExtend 64,1⟩]
  | i => lantern_store_size.accesses s i


def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_C (.C_LD (off, .Cregidx 4#3, .Cregidx dst)) =>
      cpuPut (cpuAdvance s 2) (8 + dst.zeroExtend 5) (read64Mem s.mem (s.reg 12 + addr (off.toNat*8)))
  | .Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rs)
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_ADDI (imm,.Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_C (.C_BEQZ (imm,.Cregidx 7#3)) =>
      if decide (s.reg 15 = 0) then {s with pc := s.pc + (imm ++ 0#1).signExtend 64}
      else cpuAdvance s 2
  | .Make_instruction_C (.C_J imm) => {s with pc := s.pc + (imm ++ 0#1).signExtend 64}
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .AND)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x &&& s.reg y)
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .SLTU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg x).toNat < (s.reg y).toNat then 1 else 0)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, true, 1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (imm, .Regidx rs, .Regidx base, 1)) =>
      { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg base + imm.signExtend 64) ((s.reg rs).setWidth 8) }

  | .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5)) =>
      { s with pc := s.reg 1 &&& ~~~(1#64) }
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x - s.reg y)
  | .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU)) =>
      if decide ((s.reg y).toNat ≤ (s.reg x).toNat) then {s with pc := s.pc + v.signExtend 64}
      else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .SRL)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x >>> ((s.reg y).toNat % 64))
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .XORI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs ^^^ imm.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .SLL)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x <<< ((s.reg y).toNat % 64))
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x ||| s.reg y)
  | _ => lantern_store_size.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep



abbrev contract := Lantern.Reference.SeenSuperset.spec


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx rd, .Regidx base, 8))



def rawImage (_p : Preset) := lantern_seen_superset.bytes0
abbrev length (_p : Preset) := 184
theorem bodySize (p : Preset) : (rawImage p).size = length p := by cases p <;> decide

theorem relocs : lantern_seen_superset.relocations0 =
    [⟨10,".local+0xa6","R_RISCV_BRANCH"⟩,
     ⟨22,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨34,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨46,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨58,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨70,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨82,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨94,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨106,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨122,".local+0xae","R_RISCV_BRANCH"⟩,
     ⟨150,".local+0x9e","R_RISCV_BRANCH"⟩,
     ⟨156,".local+0x7a","R_RISCV_RVC_JUMP"⟩,
     ⟨164,".local+0xa","R_RISCV_RVC_JUMP"⟩] := by decide

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let raw := (rawImage p)[i]!.toBitVec
  if i = 11 then raw ||| 0xe else
  if i = 13 then raw ||| 0x8 else
  if i = 23 then raw ||| 0x4 else
  if i = 25 then raw ||| 0x8 else
  if i = 35 then raw ||| 0xe else
  if i = 37 then raw ||| 0x6 else
  if i = 47 then raw ||| 0x8 else
  if i = 49 then raw ||| 0x6 else
  if i = 59 then raw ||| 0x2 else
  if i = 61 then raw ||| 0x6 else
  if i = 71 then raw ||| 0xc else
  if i = 73 then raw ||| 0x4 else
  if i = 83 then raw ||| 0x6 else
  if i = 85 then raw ||| 0x4 else
  if i = 97 then raw ||| 0x4 else
  if i = 107 then raw ||| 0xa else
  if i = 109 then raw ||| 0x2 else
  if i = 123 then raw ||| 0xa else
  if i = 125 then raw ||| 0x2 else
  if i = 151 then raw ||| 0x4 else
  if i = 156 then raw ||| 0xf8 else
  if i = 157 then raw ||| 0x1f else
  if i = 164 then raw ||| 0x9c else
  if i = 165 then raw ||| 0x17 else
  raw

abbrev half (p : Preset) (offset : Nat) := halfAt (linkedByte p) offset
abbrev word (p : Preset) (offset : Nat) := wordAt (linkedByte p) offset

abbrev Dec16 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half p o)).run m = .ok i m

abbrev Dec32 (p : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word p o)).run m = .ok i m

def BytesLoaded (p : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < (length p), m (b + addr j) = linkedByte p j

structure Placed (p : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 186
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat 186 q → canRead q 1 = true

structure Image (p : Preset) (e : Env) : Prop where
  size : e.textBytes = (length p)
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed p e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 186 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m ∧
  RAMWindow (addr a.seen) a.extent ∧ RAMWindow (addr a.selector) 32 ∧
  RAMWindow (addr a.root) 32 ∧ RAMWindow (addr a.bits) (span a) ∧ RAMWindow (addr a.out) 8

theorem len (p : Preset) : length p ≤ 186 := by cases p <;> decide
def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat := 16 + (48 + 12 * span a) * count m a

variable {p : Preset}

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
    (h : Placed p canRead base m) {off : Nat} (ho : off < 186) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed p canRead base m) {off n : Nat} (hn : off + n ≤ 186) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ (length p))
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 186 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half p off) = true) (decode : Dec16 p m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hlen := len p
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
    (hpl : Placed p canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ (length p))
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half p off) = false) (decode : Dec32 p m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hlen := len p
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

private theorem runM (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  have hm : _get_Misa_M 0x800000000014112d#64 = 1#1 := by decide
  simp [hartSupports, run_andM, run_map, run_readRegister m b.misa, hm] <;> rfl

end Lantern.Proofs.RISCV64.SeenSuperset
