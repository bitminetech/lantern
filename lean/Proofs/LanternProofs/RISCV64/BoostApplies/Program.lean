import LanternProofs.RISCV64.ProduceInSlashing
import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_process_effective_balance_updates.Program
import LanternReference.BoostApplies
import LanternModels.RISCV64.lantern_boost_appliesImage

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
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
  | .Make_instruction_U (.UTYPE (hi,.Regidx rd,.AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (hi.append (0#12)).signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SRL)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x >>> ((s.reg y).setWidth 6).toNat)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SUB)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x - s.reg y)
  | .Make_instruction_I (.ITYPE (imm,.Regidx rs,.Regidx rd,.ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs &&& imm.signExtend 64)
  | _ => ProduceInSlashing.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def rawImage (p : Preset) :=
  if p = .mainnet then lantern_boost_applies.bytes0 else lantern_boost_applies.bytes1

theorem bodySize (p : Preset) : (rawImage p).size = 188 := by cases p <;> decide

theorem relocationTargets : lantern_boost_applies.relocations0 = [
  ⟨0x18, ".local+0x44", "R_RISCV_BRANCH"⟩,
  ⟨0x24, ".local+0xb4", "R_RISCV_BRANCH"⟩,
  ⟨0x28, ".local+0x38", "R_RISCV_BRANCH"⟩,
  ⟨0x34, ".local+0xac", "R_RISCV_BRANCH"⟩,
  ⟨0x40, ".local+0x18", "R_RISCV_JAL"⟩,
  ⟨0x48, ".local+0x90", "R_RISCV_BRANCH"⟩,
  ⟨0x60, ".local+0x90", "R_RISCV_BRANCH"⟩,
  ⟨0x64, ".local+0x84", "R_RISCV_BRANCH"⟩,
  ⟨0x70, ".local+0x84", "R_RISCV_BRANCH"⟩,
  ⟨0x78, ".local+0x84", "R_RISCV_BRANCH"⟩,
  ⟨0x80, ".local+0xa0", "R_RISCV_BRANCH"⟩,
  ⟨0x8c, ".local+0x60", "R_RISCV_JAL"⟩
] ∧
    lantern_boost_applies.relocations1 = lantern_boost_applies.relocations0 := by decide

def linkedByte (d : Preset) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage d).size then (rawImage d)[i].toBitVec else 0
  if i = 25 then raw ||| 0x6 else
  if i = 27 then raw ||| 0x2 else
  if i = 37 then raw ||| 0x8 else
  if i = 39 then raw ||| 0x8 else
  if i = 41 then raw ||| 0x8 else
  if i = 53 then raw ||| 0xc else
  if i = 55 then raw ||| 0x6 else
  if i = 65 then raw ||| 0xf0 else
  if i = 66 then raw ||| 0x9f else
  if i = 67 then raw ||| 0xfd else
  if i = 73 then raw ||| 0x4 else
  if i = 75 then raw ||| 0x4 else
  if i = 97 then raw ||| 0x8 else
  if i = 99 then raw ||| 0x2 else
  if i = 103 then raw ||| 0x2 else
  if i = 113 then raw ||| 0xa else
  if i = 121 then raw ||| 0x6 else
  if i = 131 then raw ||| 0x2 else
  if i = 141 then raw ||| 0xf0 else
  if i = 142 then raw ||| 0x5f else
  if i = 143 then raw ||| 0xfd else
  raw

abbrev half (d : Preset) (offset : Nat) := halfAt (linkedByte d) offset
abbrev word (d : Preset) (offset : Nat) := wordAt (linkedByte d) offset

abbrev Dec32 (d : Preset) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word d o)).run m = .ok i m

def BytesLoaded (d : Preset) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 188, m (b + addr j) = linkedByte d j

structure Placed (d : Preset) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 188
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded d b m
  mapped : ∀ q, Within b.toNat 188 q → canRead q 1 = true

structure Image (e : Env) (a : Args) : Prop where
  size : e.textBytes = 188
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed a.preset e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 188 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) 0 (Readable a) (Writable a) e m ∧
    RAMWindow (addr a.store) a.extent ∧ RAMWindow (addr a.scores) 16 ∧ RAMWindow (addr a.out) 8

variable {d : Preset}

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
    (h : BytesLoaded d base m) {off : Nat} (ho : off + 2 ≤ 188) :
    readValue m (base + addr off) 2 = half d off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded d base m) {off : Nat} (ho : off + 4 ≤ 188) :
    readValue m (base + addr off) 4 = word d off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed d canRead base m) {off : Nat} (ho : off < 188) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed d canRead base m) {off n : Nat} (hn : off + n ≤ 188) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed d canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 188)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half d off) = false) (decode : Dec32 d m off i)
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

end Lantern.Proofs.RISCV64.BoostApplies
