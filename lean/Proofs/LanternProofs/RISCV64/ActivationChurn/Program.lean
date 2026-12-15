import LanternProofs.RISCV64.ActivationChurn.Decode

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.ActivationChurn

open Lantern.Proofs.RISCV64.BalanceChurn (canReadSpan_of)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.ActivationChurn

def bytes : Kind → ByteArray
  | .balance => Lantern.Models.RISCV64.lantern_get_activation_exit_churn_limit.bytes0
  | .exit => Lantern.Models.RISCV64.lantern_get_activation_churn_limit.bytes0


def body : Kind → Nat
  | .balance => 12
  | .exit => 10

def length (k : Kind) := body k + 38
def extent (k : Kind) := length k + 2
def bias : Kind → Nat
  | .balance => 8
  | .exit => 0

def linkedByte (k : Kind) (hi : BitVec 20) (lo : BitVec 12) (i : Nat) : BitVec 8 :=
  if body k ≤ i ∧ i < body k + 4 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.auipcWord hi).extractLsb' (8 * (i - body k)) 8
  else if body k + 4 ≤ i ∧ i < body k + 8 then (_root_.Lantern.RISCV64.lantern_get_total_active_balance.jalrWord lo).extractLsb' (8 * (i - (body k + 4))) 8
  else if body k + 8 ≤ i ∧ i < body k + 10 then (0xed01#16 : BitVec 16).extractLsb' (8 * (i - (body k + 8))) 8
  else if body k + 18 ≤ i ∧ i < body k + 22 then (0x0062e363#32 : BitVec 32).extractLsb' (8 * (i - (body k + 18))) 8
  else if h : i < (bytes k).size then (bytes k)[i].toBitVec else 0#8

theorem read16_linked (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 1 < (length k))
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((linkedByte k hi lo (off + 1)).append (linkedByte k hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

theorem read32_linked (s : CPU) (base : Addr) (k : Kind) (hi : BitVec 20) (lo : BitVec 12)
    (off : Nat) (hoff : off + 3 < (length k))
    (hCode : ∀ i < (length k), s.mem (base + BitVec.ofNat 64 i) = linkedByte k hi lo i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((linkedByte k hi lo (off + 3)).append (linkedByte k hi lo (off + 2))).append
        (linkedByte k hi lo (off + 1))).append (linkedByte k hi lo off)) := by
  have h0 := hCode off (by omega)
  have h1 := hCode (off + 1) (by omega)
  have h2 := hCode (off + 2) (by omega)
  have h3 := hCode (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

theorem caller_rvc_pre {canRead : Addr → Nat → Bool}
    {k : Kind} {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (extent k)) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ (length k)) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have size : extent k = length k + 2 := rfl
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin2 : RAMWindow s.pc 2 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 2) (by omega)
  have hWin4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := fun _ => by
    simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin2, hWin4, fun _ => hSpan 2 (by decide), fun _ => hSpan 4 (by decide)⟩

theorem caller_base_pre {canRead : Addr → Nat → Bool}
    {k : Kind} {base : Addr} {s : CPU} {off : Nat}
    (hPlaced : RAMWindow base (extent k)) (_hBase4 : base.toNat % 4 = 0)
    (hImgRead48 : ∀ p, Within base.toNat (extent k) p → canRead p 1 = true)
    (hPc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ (length k)) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 4 ∧ (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have size : extent k = length k + 2 := rfl
  have hlt := hPlaced.noWrap
  have hm2 : s.pc.toNat % 2 = 0 := by
    rw [hPc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
    omega
  have hWin4 : RAMWindow s.pc 4 := by simpa only [← hPc] using hPlaced.offset (k := off) (size := 4) (by omega)
  have hSpan : ∀ d, d ≤ 4 → canReadSpan canRead s.pc d = true := fun d hd => by
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + j) < 2 ^ 64)]
    omega
  have hSpan2b : canReadSpan canRead (s.pc + 2#64) 2 = true := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply canReadSpan_of; intro j hj; apply hImgRead48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off + 2 + j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + 2 + j) < 2 ^ 64)]
    omega
  exact ⟨hm2, hWin4, fun _ => hSpan 4 (by decide), fun _ => hSpan 2 (by decide), fun _ => hSpan2b⟩

end Lantern.Proofs.RISCV64.ActivationChurn
