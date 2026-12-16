import LanternProofs.RISCV64.GloasConsolidation.Control

noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GloasConsolidation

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

open Lantern.Reference.GloasConsolidation

variable {k : Kind} {e d : Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : CPU} {u w z : SailMachine}

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    ∀ n k, base ≤ k ∧ k < base + n → (fillZeros acc base n).get? k = some 0#8
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases h : base + n = k
    · simp [h]
    · have hk' : base ≤ k ∧ k < base + n := by omega
      have ih := fillZeros_get? acc base n k hk'
      rw [Std.ExtHashMap.get?_eq_getElem?] at ih
      simp [h, ih]

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some bs[i] := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
        Nat.add_zero, beq_self_eq_true, ↓reduceIte, List.getElem_cons_zero]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'
private theorem list_getElem!_eq (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  induction l generalizing i with
  | nil => simp at hi
  | cons _ tl ih =>
    cases i with
    | zero => rfl
    | succ j => simpa using ih j (Nat.lt_of_succ_lt_succ hi)

private theorem list_ofFn_get! {n : Nat} (f : Fin n → BitVec 8) (i : Nat) (hi : i < n) :
    (List.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [list_getElem!_eq (List.ofFn f) i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn]


structure Image where
  data : Lantern.Reference.Memory
  ram : Std.ExtHashMap Nat (BitVec 8)
  agrees : ∀ p : Addr, RAMWindow p 1 → ram.get? p.toNat = some (data p)

def blank : Image where
  data _ := 0#8
  ram := fillZeros ∅ 0x80000000 0x80000000
  agrees p hp := fillZeros_get? ∅ _ _ _ ⟨hp.1,by have := hp.2; omega⟩

def Image.place (b : Nat) (n : Nat) (bytes : Nat → BitVec 8) (im : Image) : Image where
  data p := if b ≤ p.toNat ∧ p.toNat < b + n then bytes (p.toNat - b) else im.data p
  ram := fillBytes im.ram b (List.ofFn (fun i : Fin n => bytes i.val))
  agrees p hp := by
    let xs := List.ofFn (fun i : Fin n => bytes i.val)
    have len : xs.length = n := List.length_ofFn
    split
    next h =>
      have lt : p.toNat - b < xs.length := by omega
      have eq := fillBytes_get?_hit im.ram b xs (p.toNat - b) lt
      rw [show b + (p.toNat - b) = p.toNat by omega] at eq
      rw [eq]
      congr 1
      exact (list_getElem!_eq xs _ lt).symm.trans (list_ofFn_get! _ _ (by omega))
    next h =>
      rw [fillBytes_get?_miss im.ram b xs p.toNat (by omega)]
      exact im.agrees p hp

def Image.byte (b : Nat) (val : BitVec 8) (im : Image) : Image where
  data p := if b = p.toNat then val else im.data p
  ram := im.ram.insert b val
  agrees p hp := by
    have eq := im.agrees p hp
    rw [Std.ExtHashMap.get?_eq_getElem?] at eq ⊢
    rw [Std.ExtHashMap.getElem?_insert,eq]
    simp only [beq_iff_eq]
    split <;> rfl

def sample : Args :=
  { preset := .minimal, state := 0x81000000, config := 0x81800000, scratch := 0x82000000,
    out := 0x83000000, fork := .gloas, stateBytes := 0x3948, scratchBytes := 32 }

def site : Site :=
  ⟨0x800bf6e0,0x800bf4b0,0x800bf2f0,.minimal,0#20,0xcd4#12,0#20,0xdb0#12,0#20,0xe38#12⟩

def data : Image :=
  blank.byte 0x81000000 0x48 |>.byte 0x81000001 0x39
    |>.byte 0x81001128 0x48 |>.byte 0x81001129 0x39
    |>.byte 0x81001138 0x48 |>.byte 0x81001139 0x39
    |>.byte 0x82000000 32 |>.byte 0x818000a0 1 |>.byte 0x81800560 1

def cells (k : Kind) : Image :=
  data.place 0x800bf2f0 10 (fun i => (slotCode site)[i]!.toBitVec)
    |>.place 0x800bf4b0 22 (epochByte site)
    |>.place 0x800bf6e0 226 (_root_.Lantern.RISCV64.lantern_get_total_active_balance.linkedByte .minimal site.hi1 site.lo1)
    |>.place 0x800bfa00 64 (linkedByte k site.hi site.lo)

def cpu (k : Kind) : CPU :=
  { pc := 0x800bfa00
    regs := fun r =>
      if r = 1#5 then 0x80001000
      else if r = 2#5 then 0x90000000
      else if r = 10#5 then addr sample.state
      else if r = 11#5 then addr sample.config
      else if r = 12#5 then addr sample.scratch
      else if r = 13#5 then addr sample.out
      else 0#64
    mem := (cells k).data }

def sail (k : Kind) : SailMachine :=
  scalarStateInit (cpu k).pc (cpu k).reg (cells k).ram

def cr (p : Addr) (n : Nat) := decide (RAMWindow p n)
def cw (p : Addr) (n : Nat) := decide (RAMWindow p n ∧ 0x81000000 ≤ p.toNat)

theorem view (k : Kind) : StateAgrees cr (sail k) (cpu k) :=
  ⟨scalarStateInit_regsAgree (cpu k) (cells k).ram,
   fun p hp => (cells k).agrees p (of_decide_eq_true hp)⟩

end Lantern.Proofs.RISCV64.GloasConsolidation
