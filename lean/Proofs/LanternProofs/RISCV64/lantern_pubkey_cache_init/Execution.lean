import LanternProofs.RISCV64.lantern_pubkey_cache_init.Decode
import LanternProofs.RISCV64.lantern_pubkey_cache_size.Fetch

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_pubkey_cache_init
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_pubkey_cache_size (bytePermissions)

set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs + imm.signExtend 64)
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm ++ 0#12).signExtend 64)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg src) }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      if s.reg rs1 = s.reg rs2 then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)) =>
      if s.reg rs1 ≠ s.reg rs2 then { s with pc := s.pc + imm.signExtend 64 } else cpuAdvance s 4
  | .Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd,
      { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 * s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx rs, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs <<< imm.toNat)
  | .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)) =>
      { s with pc := s.reg 1 &&& ~~~(1#64) }
  | _ => s

def accesses := lantern_pubkey_cache_size.accesses

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  34 + 4 * u64At m a.validators

def imageBytes (i : Nat) : ByteArray := if i = 0 then bytes0 else bytes1

theorem variantBytes (v : Variant) (hv : v ∈ variants) :
    imageBytes v.imageIdx = presetBytes v.preset := by
  have h : ∀ i : Fin variants.length,
      imageBytes variants[i.val].imageIdx = presetBytes variants[i.val].preset := by decide
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  rw [← he]
  exact h ⟨i, hi⟩

def BytesLoaded (p : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 168, m (b + addr j) = linkedByte p j

structure Placed (canRead : Addr → Nat → Bool) (p : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 168
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded p b m
  mapped : ∀ q, Within b.toNat 168 q → canRead q 1 = true

structure Match (e : Env) (p : Preset) (f : Fork) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageBytes v.imageIdx = presetBytes p
  size : e.textBytes = 168
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead p e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 168 q → e.canRead q 1 = true)
  dataRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) 0 (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

theorem loaded_read2 {p : Preset} {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 2 ≤ 168) :
    readValue m (base + addr off) 2 = (linkedByte p (off + 1)).append (linkedByte p off) := by
  simp only [readValue]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {p : Preset} {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded p base m) {off : Nat} (ho : off + 4 ≤ 168) :
    readValue m (base + addr off) 4 = wordAt (linkedByte p) off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {p : Preset} {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead p base m) {off : Nat} (ho : off < 168) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {p : Preset} {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead p base m) {off n : Nat} (hn : off + n ≤ 168) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem allWide (p : Preset) (i : Fin 42) :
    isRVC ((linkedByte p (4 * i.val + 1)).append (linkedByte p (4 * i.val))) = false := by
  cases p <;> decide +revert

theorem stepHere {p : Preset} {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead p base s.mem) (i : Fin 42) (hpc : s.pc = base + addr (4 * i.val))
    (retire : (retireScalar 4 (instructions p)[i.val]!).run m = .ok true m') :
    stepScalar.run m = .ok (some (instructions p)[i.val]!) m' := by
  let off := 4 * i.val
  have hi := i.isLt
  have hoff : off + 4 ≤ 168 := by unfold off; omega
  have hnat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hal := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hnat]; unfold off; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset hoff
  have wide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), allWide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl hoff) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hoff) wide _ (decodeWord p m b i) retire

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
