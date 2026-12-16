import LanternReference.AppendPendingDeposit
import LanternModels.RISCV64.lantern_append_pending_depositImage
import LanternProofs.RISCV64.NodeForkLimit.Memory
import LanternProofs.RISCV64.lantern_store_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.AppendPendingDeposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)



def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (3#6, .Regidx 5#5)) =>
      cpuPut (cpuAdvance s 2) 5 0x3000#64
  | .Make_instruction_C (.C_ADD (.Regidx rd, .Regidx rs)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + s.reg rs)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (s.reg rd + imm.signExtend 64)
  | .Make_instruction_B (.BTYPE (v, .Regidx y, .Regidx x, .BGEU)) =>
      if decide ((s.reg y).toNat ≤ (s.reg x).toNat) then {s with pc := s.pc + v.signExtend 64}
      else cpuAdvance s 4
  | .Make_instruction_R (.RTYPE (.Regidx y, .Regidx x, .Regidx rd, .SUB)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg x - s.reg y)
  | i => lantern_store_size.cpuStep s i

abbrev accesses := lantern_store_size.accesses
abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep


abbrev readAt (rd base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_L (.LOAD (off, .Regidx base, .Regidx rd, false, 8))

abbrev publish (reg base : Reg) (off : BitVec 12) : instruction :=
  .Make_instruction_S (.STORE (off, .Regidx reg, .Regidx base, 8))


def rawImage (k : Shape) := match k with
  | .mainnet => lantern_append_pending_deposit.bytes0
  | .mainnetG => lantern_append_pending_deposit.bytes1
  | .minimal => lantern_append_pending_deposit.bytes2
  | .minimalG => lantern_append_pending_deposit.bytes3

def relocs (k : Shape) := match k with
  | .mainnet => lantern_append_pending_deposit.relocations0
  | .mainnetG => lantern_append_pending_deposit.relocations1
  | .minimal => lantern_append_pending_deposit.relocations2
  | .minimalG => lantern_append_pending_deposit.relocations3


def first : Shape → Nat
  | .mainnet | .mainnetG => 4
  | _ => 2

def cut (k : Shape) := first k + 18 + (if k.capped then 8 else 0)
def bodyLen (k : Shape) := cut k + 52
def fetchLen (k : Shape) := bodyLen k + 2

theorem bodySize (k : Shape) : (rawImage k).size = bodyLen k := by cases k <;> decide

def branchOffsets (k : Shape) : List Nat :=
  (if k.capped then [first k + 22] else []) ++ [cut k+14]

def label : Shape → String
  | .mainnet => ".local+0x4e"
  | .mainnetG => ".local+0x46"
  | .minimal => ".local+0x4c"
  | .minimalG => ".local+0x44"

theorem relocationTargets (k : Shape) :
    relocs k = (branchOffsets k).map (fun off => ⟨off, label k, "R_RISCV_BRANCH"⟩) := by
  cases k <;> decide

/-- Apply the B-immediate encoding to each validated local branch relocation. -/
def linkedByte (k : Shape) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage k).size then (rawImage k)[i].toBitVec else 0
  match (branchOffsets k).find? (fun off => off ≤ i && i < off + 4) with
  | none => raw
  | some off =>
    let d := cut k + 48 - off
    match i - off with
    | 0 => raw ||| BitVec.ofNat 8 (((d / 2048) % 2) * 128)
    | 1 => raw ||| BitVec.ofNat 8 ((d / 2) % 16)
    | 3 => raw ||| BitVec.ofNat 8 (((d / 32) % 64) * 2 + ((d / 4096) % 2) * 128)
    | _ => raw


abbrev half (k : Shape) (offset : Nat) := halfAt (linkedByte k) offset
abbrev codeWord (k : Shape) (offset : Nat) := wordAt (linkedByte k) offset

abbrev Dec16 (k : Shape) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half k o)).run m = .ok i m

abbrev Dec32 (k : Shape) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (codeWord k o)).run m = .ok i m

def BytesLoaded (k : Shape) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < bodyLen k, m (b + addr j) = linkedByte k j

structure Placed (k : Shape) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b (fetchLen k)
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded k b m
  mapped : ∀ q, Within b.toNat (fetchLen k) q → canRead q 1 = true

structure Image (k : Shape) (e : Env) : Prop where
  size : e.textBytes = (fetchLen k)
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed k e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat (fetchLen k) q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead


def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image (shape a) e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m ∧
  RAMWindow (addr (header a)) 24 ∧ RAMWindow (addr a.deposit) 192 ∧
  (sufficient a → RAMWindow (addr (dst a)) 192)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 162

variable {k : Shape}

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded k base m) {off : Nat} (ho : off + 2 ≤ bodyLen k) :
    readValue m (base + addr off) 2 = half k off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded k base m) {off : Nat} (ho : off + 4 ≤ bodyLen k) :
    readValue m (base + addr off) 4 = codeWord k off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed k canRead base m) {off : Nat} (ho : off < fetchLen k) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed k canRead base m) {off n : Nat} (hn : off + n ≤ fetchLen k) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed k canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ bodyLen k)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half k off) = true) (decode : Dec16 k m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have extra : fetchLen k = bodyLen k + 2 := rfl
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have room : off + 4 ≤ fetchLen k := by unfold fetchLen; omega
  exact stepScalar_rvc m m' s agree b hpc2 (hpc ▸ hpl.window.offset (by omega))
    (fun _ => hpc ▸ hpl.window.offset room)
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl room)
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire

theorem step32 {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed k canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ bodyLen k)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half k off) = false) (decode : Dec32 k m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have extra : fetchLen k = bodyLen k + 2 := rfl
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


end Lantern.Proofs.RISCV64.AppendPendingDeposit
