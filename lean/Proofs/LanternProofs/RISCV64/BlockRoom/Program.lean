import LanternProofs.RISCV64.ProduceInSlashing
import LanternProofs.RISCV64.lantern_zero_deltas.Retire
import LanternProofs.RISCV64.lantern_seen_size.Retire
import LanternProofs.RISCV64.lantern_process_effective_balance_updates.Program
import LanternReference.BlockRoom
import LanternModels.RISCV64.lantern_block_roomImage

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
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
  | _ => ProduceInSlashing.cpuStep s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

abbrev rawImage := lantern_block_room.bytes0
theorem bodySize : rawImage.size = 872 := by decide

theorem relocationTargets : lantern_block_room.relocations0 = [
  ⟨0x0, "block_room_parts", "R_RISCV_PCREL_HI20"⟩,
  ⟨0x4, ".local+0x0", "R_RISCV_PCREL_LO12_I"⟩,
  ⟨0x3c, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x48, ".local+0x138", "R_RISCV_BRANCH"⟩,
  ⟨0x7c, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0xac, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0xb4, ".local+0x2d4", "R_RISCV_BRANCH"⟩,
  ⟨0xdc, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x104, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x134, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x13c, ".local+0x358", "R_RISCV_BRANCH"⟩,
  ⟨0x18c, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x1c4, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x1fc, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x204, ".local+0x358", "R_RISCV_BRANCH"⟩,
  ⟨0x23c, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x274, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x2b0, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x2cc, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x2d0, ".local+0x358", "R_RISCV_JAL"⟩,
  ⟨0x304, ".local+0x31c", "R_RISCV_BRANCH"⟩,
  ⟨0x318, ".local+0x304", "R_RISCV_JAL"⟩,
  ⟨0x31c, ".local+0x360", "R_RISCV_BRANCH"⟩,
  ⟨0x33c, ".local+0x354", "R_RISCV_BRANCH"⟩,
  ⟨0x350, ".local+0x33c", "R_RISCV_JAL"⟩,
  ⟨0x354, ".local+0x360", "R_RISCV_BRANCH"⟩
] := by decide

structure Reloc where
  hi : BitVec 20
  lo : BitVec 12

def reloc (base : Addr) (a : Args) : Reloc :=
  let delta := addr a.table - base
  ⟨(delta+2048).extractLsb' 12 20,delta.truncate 12⟩

abbrev upper (hi : BitVec 20) := hi ++ 0x797#12
abbrev lower (lo : BitVec 12) := lo ++ 0x78793#20

def localByte (i : Nat) : BitVec 8 :=
  let raw := if h : i < rawImage.size then rawImage[i].toBitVec else 0
  if i = 61 then raw ||| 0x2 else
  if i = 63 then raw ||| 0x32 else
  if i = 73 then raw ||| 0x8 else
  if i = 75 then raw ||| 0xe else
  if i = 125 then raw ||| 0x2 else
  if i = 127 then raw ||| 0x2e else
  if i = 173 then raw ||| 0xa else
  if i = 175 then raw ||| 0x2a else
  if i = 183 then raw ||| 0x22 else
  if i = 221 then raw ||| 0x2 else
  if i = 223 then raw ||| 0x28 else
  if i = 261 then raw ||| 0xe else
  if i = 263 then raw ||| 0x24 else
  if i = 309 then raw ||| 0x6 else
  if i = 311 then raw ||| 0x22 else
  if i = 317 then raw ||| 0xe else
  if i = 319 then raw ||| 0x20 else
  if i = 397 then raw ||| 0xa else
  if i = 399 then raw ||| 0x1c else
  if i = 453 then raw ||| 0xe else
  if i = 455 then raw ||| 0x18 else
  if i = 509 then raw ||| 0x2 else
  if i = 511 then raw ||| 0x16 else
  if i = 517 then raw ||| 0xa else
  if i = 519 then raw ||| 0x14 else
  if i = 573 then raw ||| 0x2 else
  if i = 575 then raw ||| 0x12 else
  if i = 629 then raw ||| 0x6 else
  if i = 631 then raw ||| 0xe else
  if i = 689 then raw ||| 0x8 else
  if i = 691 then raw ||| 0xa else
  if i = 717 then raw ||| 0xa else
  if i = 719 then raw ||| 0x8 else
  if i = 722 then raw ||| 0x80 else
  if i = 723 then raw ||| 0x8 else
  if i = 773 then raw ||| 0xc else
  if i = 793 then raw ||| 0xf0 else
  if i = 794 then raw ||| 0xdf else
  if i = 795 then raw ||| 0xfe else
  if i = 797 then raw ||| 0x2 else
  if i = 799 then raw ||| 0x4 else
  if i = 829 then raw ||| 0xc else
  if i = 849 then raw ||| 0xf0 else
  if i = 850 then raw ||| 0xdf else
  if i = 851 then raw ||| 0xfe else
  if i = 853 then raw ||| 0x6 else
  raw

def linkedByte (d : Reloc) (i : Nat) : BitVec 8 :=
  if i < 4 then (upper d.hi).extractLsb' (8 * i) 8 else
  if i < 8 then (lower d.lo).extractLsb' (8*(i-4)) 8 else
  localByte i

abbrev half (d : Reloc) (offset : Nat) := halfAt (linkedByte d) offset
abbrev word (d : Reloc) (offset : Nat) := wordAt (linkedByte d) offset

theorem linkedTail (d : Reloc) (i : Nat) (h : 8 ≤ i) : linkedByte d i = localByte i := by
  rw [linkedByte,ite_eq_right (by omega : ¬ i < 4),ite_eq_right (by omega : ¬ i < 8)]

theorem tailWord (d : Reloc) (i : Nat) (h : 8 ≤ i) : word d i = wordAt localByte i := by
  unfold word wordAt
  rw [linkedTail _ _ (by omega),linkedTail _ _ (by omega),linkedTail _ _ (by omega),linkedTail _ _ h]

theorem tailWide {d : Reloc} {i : Nat} (h : 8 ≤ i) (ok : isRVC (halfAt localByte i) = false) :
    isRVC (half d i) = false := by
  unfold half halfAt
  rw [linkedTail _ _ (by omega),linkedTail _ _ h];exact ok

abbrev Dec16 (d : Reloc) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half d o)).run m = .ok i m

abbrev Dec32 (d : Reloc) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word d o)).run m = .ok i m

def BytesLoaded (d : Reloc) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 872, m (b + addr j) = linkedByte d j

structure Placed (d : Reloc) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 872
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded d b m
  mapped : ∀ q, Within b.toNat 872 q → canRead q 1 = true

structure Image (e : Env) (a : Args) : Prop where
  reach : let d := reloc e.base a
          e.base + (d.hi.append (0#12)).signExtend 64 + d.lo.signExtend 64 = addr a.table
  size : e.textBytes = 872
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed (reloc e.base a) e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 872 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) 0 (Readable a) (Writable a) e m ∧
    RAMWindow (addr a.state) a.extent ∧ RAMWindow (addr a.body) a.length ∧ RAMWindow (addr a.table) 136

variable {d : Reloc}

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
    (h : BytesLoaded d base m) {off : Nat} (ho : off + 2 ≤ 872) :
    readValue m (base + addr off) 2 = half d off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded d base m) {off : Nat} (ho : off + 4 ≤ 872) :
    readValue m (base + addr off) 4 = word d off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed d canRead base m) {off : Nat} (ho : off < 872) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed d canRead base m) {off n : Nat} (hn : off + n ≤ 872) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed d canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 872)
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

end Lantern.Proofs.RISCV64.BlockRoom
