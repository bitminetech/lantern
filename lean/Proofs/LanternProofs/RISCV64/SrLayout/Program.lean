import LanternProofs.RISCV64.ProduceInSlashing
import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_process_effective_balance_updates.Program
import LanternProofs.SrLayout
import LanternModels.RISCV64.lantern_sr_layoutImage

noncomputable section
namespace Lantern.Proofs.RISCV64.SrLayout

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

abbrev contract := spec
abbrev readAt := ProduceInSlashing.readAt
abbrev jump := ProduceInSlashing.jump
abbrev publish (src base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off,.Regidx src,.Regidx base,8))
abbrev return32 : instruction := .Make_instruction_J (.JALR (0,.Regidx 1,.Regidx 0))
abbrev times : instruction := .Make_instruction_M (.MUL (.Regidx 29,.Regidx 28,.Regidx 16,lantern_store_size.mulOp))

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_J (.JALR (0#12,.Regidx 1#5,.Regidx 0#5)) =>
      {s with pc := s.reg 1 &&& ~~~(1#64)}
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx rd,.SRL)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x >>> ((s.reg y).toNat % 64))
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx rd,.SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x - s.reg y)
  | _ => ProduceInSlashing.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev rawImage := lantern_sr_layout.bytes0
theorem bodySize : rawImage.size = 244 := by decide

theorem relocationTargets : lantern_sr_layout.relocations0 = [
  ⟨0x18, ".local+0x2c", "R_RISCV_BRANCH"⟩,
  ⟨0x30, ".local+0x3c", "R_RISCV_BRANCH"⟩,
  ⟨0x38, ".local+0x40", "R_RISCV_JAL"⟩,
  ⟨0x44, ".local+0x4c", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x80", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x5c", "R_RISCV_JAL"⟩,
  ⟨0x98, ".local+0xa8", "R_RISCV_BRANCH"⟩,
  ⟨0xa8, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0xcc, ".local+0xe0", "R_RISCV_BRANCH"⟩,
  ⟨0xdc, ".local+0xcc", "R_RISCV_JAL"⟩,
  ⟨0xe4, ".local+0x14", "R_RISCV_BRANCH"⟩] := by decide

def linkedByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < rawImage.size then rawImage[i].toBitVec else 0
  if i = 25 then raw ||| 0xa else
  if i = 49 then raw ||| 0x6 else
  if i = 58 then raw ||| 0x80 else
  if i = 69 then raw ||| 0x4 else
  if i = 113 then raw ||| 0x8 else
  if i = 125 then raw ||| 0xf0 else
  if i = 126 then raw ||| 0x1f else
  if i = 127 then raw ||| 0xfe else
  if i = 153 then raw ||| 0x8 else
  if i = 169 then raw ||| 0xc else
  if i = 171 then raw ||| 0x2 else
  if i = 205 then raw ||| 0xa else
  if i = 221 then raw ||| 0xf0 else
  if i = 222 then raw ||| 0x1f else
  if i = 223 then raw ||| 0xff else
  if i = 228 then raw ||| 0x80 else
  if i = 229 then raw ||| 0x8 else
  if i = 231 then raw ||| 0xf2 else
  raw

abbrev half (offset : Nat) := halfAt (linkedByte) offset
abbrev word (offset : Nat) := wordAt (linkedByte) offset

abbrev Dec16 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half o)).run m = .ok i m

abbrev Dec32 (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word o)).run m = .ok i m

def BytesLoaded (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 244, m (b + addr j) = linkedByte j

structure Placed (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 244
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded b m
  mapped : ∀ q, Within b.toNat 244 q → canRead q 1 = true

structure Image (e : Env) : Prop where
  size : e.textBytes = 244
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 244 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (Readable a) (Writable a) e m ∧
    RAMWindow (addr a.validators) 8 ∧ RAMWindow (addr a.table) (header a.rows) ∧
    RAMWindow (addr a.size) 8 ∧ (a.trees ≠ 0 → RAMWindow (addr a.trees) a.extent)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 2 ≤ 244) :
    readValue m (base + addr off) 2 = half off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded base m) {off : Nat} (ho : off + 4 ≤ 244) :
    readValue m (base + addr off) 4 = word off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off : Nat} (ho : off < 244) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed canRead base m) {off n : Nat} (hn : off + n ≤ 244) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 244)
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

end Lantern.Proofs.RISCV64.SrLayout
