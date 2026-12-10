import LanternReference.ComputeEpochAtSlot
import LanternModels.RISCV64.lantern_compute_epoch_at_slotImage
import LanternProofs.RISCV64.Contract

/-!
Formal verification of `lantern_compute_epoch_at_slot` on RISC-V (`RV64GC`, LP64D)
across all presets (`mainnet`, `minimal`) and forks (`phase0`..`gloas`), backed by
actual `Lantern.Models.RISCV64.stepScalar` Sail execution.

Proves all 7 `ARCHITECTURE.md` §8 guarantees via `spec.Equal .riscv64 stepBound machine`,
`spec.PublicTrace machine`, and `nonVacuity`, with zero `sorry` and zero custom axioms.
-/
namespace Lantern.RISCV64.lantern_compute_epoch_at_slot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_compute_epoch_at_slot
open Lantern.Proofs.RISCV64.Contract
open Lantern.Reference
open Lantern.Contract
open Lantern.Reference.ComputeEpochAtSlot

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) : Nat := 5

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

/-! ## CPU, RAM window, and Sail board -/

def cpuPut (s : CPU) (r : Reg) (v : Addr) : CPU :=
  if r = 0#5 then s else { s with regs := fun x => if x = r then v else s.regs x }

private theorem pc_put (s : CPU) (r : Reg) (v : Addr) : (cpuPut s r v).pc = s.pc := by
  unfold cpuPut
  by_cases h : r = 0#5 <;> simp [h]

private theorem mem_put (s : CPU) (r : Reg) (v : Addr) : (cpuPut s r v).mem = s.mem := by
  unfold cpuPut
  by_cases h : r = 0#5 <;> simp [h]

private theorem cpu_with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({ s with pc := p } : CPU).reg r = s.reg r := rfl

private theorem cpu_with_pc_mem (s : CPU) (p : Addr) :
    ({ s with pc := p } : CPU).mem = s.mem := rfl

private theorem cpu_with_pc_mem_reg (s : CPU) (p : Addr) (m : Lantern.Reference.Memory) (r : Reg) :
    ({ s with pc := p, mem := m } : CPU).reg r = s.reg r := rfl

private theorem reg_put (s : CPU) (d r : Reg) (v : Addr) :
    (cpuPut s d v).reg r = if r = 0#5 then 0#64 else if r = d then v else s.reg r := by
  by_cases hr : r = 0#5
  · subst hr; simp [CPU.reg]
  · by_cases hd : d = 0#5
    · subst hd; simp [cpuPut, CPU.reg, hr]
    · simp [cpuPut, CPU.reg, hd, hr]

def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

def memRead8 (m : Lantern.Reference.Memory) (a : Addr) : BitVec 8 := m a

def memRead16 (m : Lantern.Reference.Memory) (a : Addr) : BitVec 16 :=
  (memRead8 m (a + 1#64)).append (memRead8 m a)

def memRead32 (m : Lantern.Reference.Memory) (a : Addr) : BitVec 32 :=
  (memRead16 m (a + 2#64)).append (memRead16 m a)

def memRead64 (m : Lantern.Reference.Memory) (a : Addr) : BitVec 64 :=
  (memRead32 m (a + 4#64)).append (memRead32 m a)

def readValue (m : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => memRead8 m a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (memRead8 m a)

private theorem addr_add_succ (a : Addr) (k : Nat) :
    a + BitVec.ofNat 64 k + 1#64 = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]
  apply congrArg (a + ·)
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem readValue_two (m : Lantern.Reference.Memory) (a : Addr) :
    readValue m a 2 = memRead16 m a := rfl

private theorem shiftLeft_or_add (x : Nat) : ∀ (k y : Nat), y < 2 ^ k → (x <<< k) ||| y = x * 2 ^ k + y
  | 0, y, hy => by
    have hy0 : y = 0 := by omega
    rw [hy0]
    simp
  | k + 1, y, hy => by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hsh : x <<< (k + 1) = 2 * (x <<< k) := Nat.shiftLeft_succ x k
    have ih := shiftLeft_or_add x k (y / 2) (by omega)
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (x * 2 ^ k) 2, hsh]
    rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h0 | h1
    · have hy_eq : y = 2 * (y / 2) := by omega
      rw [hy_eq]
      have heq : (2 * (x <<< k)) ||| (2 * (y / 2)) = 2 * ((x <<< k) ||| (y / 2)) := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ i =>
          rw [Nat.testBit_or, ← Nat.testBit_div_two, ← Nat.testBit_div_two, ← Nat.testBit_div_two,
            Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
            Nat.mul_div_right _ (by decide), Nat.testBit_or]
      rw [heq, ih]; omega
    · have hy_eq : y = 2 * (y / 2) + 1 := by omega
      rw [hy_eq]
      have heq : (2 * (x <<< k)) ||| (2 * (y / 2) + 1) = 2 * ((x <<< k) ||| (y / 2)) + 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ i =>
          have hd1 (z : Nat) : (2 * z + 1) / 2 = z := by omega
          rw [Nat.testBit_or, ← Nat.testBit_div_two, ← Nat.testBit_div_two, ← Nat.testBit_div_two,
            Nat.mul_div_right _ (by decide), hd1, hd1, Nat.testBit_or]
      rw [heq, ih]; omega

private theorem append_toNat {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x.append y).toNat = x.toNat * 2 ^ n + y.toNat := by
  have ha : x.append y = x +++ y := rfl
  rw [ha, BitVec.toNat_append]
  exact shiftLeft_or_add x.toNat n y.toNat y.isLt

private theorem readValue_four (m : Lantern.Reference.Memory) (a : Addr) :
    readValue m a 4 = memRead32 m a := by
  apply BitVec.eq_of_toNat_eq
  have h2 : a + 1#64 + 1#64 = a + 2#64 := addr_add_succ a 1
  simp only [readValue, memRead32, memRead16, h2, append_toNat]
  rw [show (2 : Nat) ^ 16 = 65536 from rfl, show (2 : Nat) ^ 8 = 256 from rfl]
  omega

private theorem readValue_eight (m : Lantern.Reference.Memory) (a : Addr) :
    readValue m a 8 = memRead64 m a := by
  apply BitVec.eq_of_toNat_eq
  have h2 : a + 1#64 + 1#64 = a + 2#64 := addr_add_succ a 1
  have h3 : a + 2#64 + 1#64 = a + 3#64 := addr_add_succ a 2
  have h4 : a + 3#64 + 1#64 = a + 4#64 := addr_add_succ a 3
  have h5 : a + 4#64 + 1#64 = a + 5#64 := addr_add_succ a 4
  have h6 : a + 5#64 + 1#64 = a + 6#64 := addr_add_succ a 5
  have h7 : a + 6#64 + 1#64 = a + 7#64 := addr_add_succ a 6
  have r2 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; apply congrArg (a + ·); decide
  simp only [readValue, memRead64, memRead32, memRead16, h2, h3, h4, h5, h6, h7, r2, append_toNat]
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl,
      show (2 : Nat) ^ 16 = 65536 from rfl,
      show (2 : Nat) ^ 8 = 256 from rfl]
  omega

def memWrite8 (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) : Lantern.Reference.Memory :=
  fun p => if p = a then v else m p

def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

def writeByteList (m : Lantern.Reference.Memory) (bytes : List (Nat × BitVec 8)) : Lantern.Reference.Memory :=
  bytes.foldl (fun m (a, v) => memWrite8 m (BitVec.ofNat 64 a) v) m

def memWrite64 (m : Lantern.Reference.Memory) (a : Addr) (v : Addr) : Lantern.Reference.Memory :=
  writeByteList m (storeBytes a v (n := 8))

def putByte (m : SailMachine) (address : Nat) (value : BitVec 8) : SailMachine :=
  { m with mem := m.mem.insert address value }

def putByteList (m : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  bytes.foldl (fun m (a, v) => putByte m a v) m

@[simp] theorem putByteList_regs (m : SailMachine) (bytes : List (Nat × BitVec 8)) :
    (putByteList m bytes).regs = m.regs := by
  induction bytes generalizing m with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte m p.1 p.2)

def RAMAgreesOn (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine) : Prop :=
  ∀ a : Addr, allow a = true → m.mem.get? a.toNat = some (memRead8 c a)

private theorem ramAgreesOn_setReg {allow : Addr → Bool} {c : Lantern.Reference.Memory}
    {m : SailMachine} (r : Register) (v : RegisterType r)
    (h : RAMAgreesOn allow c m) :
    RAMAgreesOn allow c { m with regs := m.regs.insert r v } := h

private theorem writeByte_agrees (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine)
    (a : Addr) (v : BitVec 8) (agree : RAMAgreesOn allow c m) :
    RAMAgreesOn allow (memWrite8 c a v) (putByte m a.toNat v) := by
  intro q hq
  by_cases same : q = a
  · subst same
    have hmem : memRead8 (memWrite8 c q v) q = v := by simp [memRead8, memWrite8]
    rw [hmem]
    change (m.mem.insert q.toNat v)[q.toNat]? = some v
    exact Std.ExtHashMap.getElem?_insert_self
  · have diff : q.toNat ≠ a.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have diff' : a.toNat ≠ q.toNat := Ne.symm diff
    have hmem : memRead8 (memWrite8 c a v) q = memRead8 c q := by
      unfold memRead8 memWrite8
      split
      · exact absurd ‹_› same
      · rfl
    rw [hmem]
    change (m.mem.insert a.toNat v)[q.toNat]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    have hbeq : (a.toNat == q.toNat) = false := beq_false_of_ne diff'
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact agree q hq

private theorem writeByteList_agrees (allow : Addr → Bool) (bytes : List (Nat × BitVec 8))
    (c : Lantern.Reference.Memory) (m : SailMachine)
    (agree : RAMAgreesOn allow c m) (within : ∀ p ∈ bytes, p.1 < 2 ^ 64) :
    RAMAgreesOn allow (writeByteList c bytes) (putByteList m bytes) := by
  induction bytes generalizing c m with
  | nil => exact agree
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    have bound := within (a, v) List.mem_cons_self
    have step := writeByte_agrees allow c m (BitVec.ofNat 64 a) v agree
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at step
    exact ih _ _ step (fun p hp => within p (List.mem_cons_of_mem _ hp))

private theorem storeBytes_agrees (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine)
    (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (agree : RAMAgreesOn allow c m) (within : a.toNat + n ≤ 2 ^ 64) :
    RAMAgreesOn allow (writeByteList c (storeBytes a v)) (putByteList m (storeBytes a v)) := by
  apply writeByteList_agrees allow _ c m agree
  intro p hp
  rw [storeBytes, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have hi := i.isLt
  dsimp
  omega

/-! ## GPR and Board Definitions -/

private abbrev Gpr := { r : Register // RegisterType r = Addr }

private def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩ | 1 => ⟨.x1, rfl⟩ | 2 => ⟨.x2, rfl⟩ | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩ | 5 => ⟨.x5, rfl⟩ | 6 => ⟨.x6, rfl⟩ | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩ | 9 => ⟨.x9, rfl⟩ | 10 => ⟨.x10, rfl⟩ | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩ | 13 => ⟨.x13, rfl⟩ | 14 => ⟨.x14, rfl⟩ | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩ | 17 => ⟨.x17, rfl⟩ | 18 => ⟨.x18, rfl⟩ | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩ | 21 => ⟨.x21, rfl⟩ | 22 => ⟨.x22, rfl⟩ | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩ | 25 => ⟨.x25, rfl⟩ | 26 => ⟨.x26, rfl⟩ | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩ | 29 => ⟨.x29, rfl⟩ | 30 => ⟨.x30, rfl⟩ | _ => ⟨.x31, rfl⟩

private def gprIndex : Register → Reg
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5
  | .x6 => 6 | .x7 => 7 | .x8 => 8 | .x9 => 9 | .x10 => 10
  | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14 | .x15 => 15
  | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20
  | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25
  | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30
  | .x31 => 31 | _ => 0

private theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

private theorem cases_lt_32 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23)
    (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) :
    ∀ n : Nat, n < 32 → P n := by
  intro n hn
  match n with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
  | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
  | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
  | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
  | 28 => exact h28 | 29 => exact h29 | 30 => exact h30 | 31 => exact h31
  | _ + 32 => omega

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  apply cases_lt_32 <;> rfl

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  apply cases_lt_32 <;> decide

private theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  apply cases_lt_32 <;> decide

private theorem gpr_ne_csr (d : Reg) (hd : d ≠ 0#5) {c : Register}
    (hc : c = .misa ∨ c = .cur_privilege ∨ c = .mstatus ∨ c = .mseccfg ∨
          c = .pmpcfg_n ∨ c = .pmpaddr_n ∨ c = .htif_tohost_base ∨ c = .pma_regions) :
    (gpr d).val ≠ c := by
  have hnot0 : ∀ n < 32, BitVec.ofNat 5 n ≠ 0#5 →
      (gpr (BitVec.ofNat 5 n)).val ≠ .misa ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .cur_privilege ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .mstatus ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .mseccfg ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .pmpcfg_n ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .pmpaddr_n ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .htif_tohost_base ∧
      (gpr (BitVec.ofNat 5 n)).val ≠ .pma_regions := by
    apply cases_lt_32
    · intro h0; exact absurd rfl h0
    all_goals
      intro _
      refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hn := hnot0 d.toNat d.isLt (by simpa using hd)
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hn.1
  · simpa using hn.2.1
  · simpa using hn.2.2.1
  · simpa using hn.2.2.2.1
  · simpa using hn.2.2.2.2.1
  · simpa using hn.2.2.2.2.2.1
  · simpa using hn.2.2.2.2.2.2.1
  · simpa using hn.2.2.2.2.2.2.2

def readGpr (m : SailMachine) (r : Reg) : Option Addr :=
  if r = 0#5 then some 0#64 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

structure RegistersAgree (m : SailMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r, readGpr m r = some (s.reg r)

def writeGpr (m : SailMachine) (r : Reg) (v : Addr) : SailMachine :=
  if r = 0#5 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

def setNextPC (m : SailMachine) (value : Addr) : SailMachine :=
  { m with regs := m.regs.insert .nextPC value }

def setPC (m : SailMachine) (value : Addr) : SailMachine :=
  { m with regs := m.regs.insert .PC value }

def scalarRAMRegion : PMA_Region :=
  { base := 0x80000000
    size := 0x80000000
    include_in_device_tree := false
    attributes := { (default : PMA) with
      mem_type := .MainMemory
      executable := true
      readable := true
      writable := true
      read_idempotent := true
      write_idempotent := true } }

structure ScalarBoard (m : SailMachine) : Prop where
  misa : m.regs.get? .misa = some 0x800000000014112d
  privilege : m.regs.get? .cur_privilege = some .Machine
  status : m.regs.get? .mstatus = some 0
  mseccfg : m.regs.get? .mseccfg = some 0
  pmpcfg : m.regs.get? .pmpcfg_n = some (.replicate 64 0)
  pmpaddr : m.regs.get? .pmpaddr_n = some (.replicate 64 0)
  htif : m.regs.get? .htif_tohost_base = some none
  pma : m.regs.get? .pma_regions = some [scalarRAMRegion]

private theorem get_insert_other
    (m : SailMachine) (a b : Register) (v : RegisterType a) (h : a ≠ b) :
    (m.regs.insert a v).get? b = m.regs.get? b := by
  rw [Std.ExtDHashMap.get?_insert]
  have hf : (a == b) = false := beq_false_of_ne h
  simp [hf]

private theorem RegistersAgree.put {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (d : Reg) (v : Addr) :
    RegistersAgree (writeGpr m d v) (cpuPut s d v) := by
  constructor
  · rw [pc_put]
    unfold writeGpr
    by_cases hd : d = 0#5
    · simp only [hd, ↓reduceIte]; exact h.pc
    · simp only [hd, ↓reduceIte]
      exact (get_insert_other m _ _ _ (gpr_ne_pc d)).trans h.pc
  · intro r
    rw [reg_put]
    by_cases hz : r = 0#5
    · simp [readGpr, hz]
    by_cases hr : r = d
    · subst r
      simp [readGpr, writeGpr, hz]
    by_cases hd : d = 0#5
    · subst hd
      have hg := h.gprs r
      simp only [readGpr, writeGpr, hz, ↓reduceIte] at hg ⊢
      exact hg
    · have hkey : (gpr d).val ≠ (gpr r).val := fun e => hr (gpr_injective e).symm
      have hg := h.gprs r
      simp only [readGpr, writeGpr, hd, hz, hr, ↓reduceIte, get_insert_other m _ _ _ hkey] at hg ⊢
      exact hg

private theorem RegistersAgree.next {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) : RegistersAgree (setNextPC m value) s := by
  constructor
  · exact (get_insert_other m _ _ _ (by decide : Register.nextPC ≠ .PC)).trans h.pc
  · intro r
    have hg := h.gprs r
    by_cases hz : r = 0#5
    · subst hz; simp [readGpr, CPU.reg]
    · simp only [readGpr, setNextPC, hz, ↓reduceIte,
        get_insert_other m _ _ _ (Ne.symm (gpr_ne_nextPC r))] at hg ⊢
      exact hg

private theorem RegistersAgree.setPC {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) :
    RegistersAgree (setPC m value) { s with pc := value } := by
  constructor
  · exact Std.ExtDHashMap.get?_insert_self
  · intro r
    have hg := h.gprs r
    by_cases hz : r = 0#5
    · subst hz; simp [readGpr, CPU.reg]
    · simp only [readGpr, Lantern.RISCV64.lantern_compute_epoch_at_slot.setPC, CPU.reg, hz,
        ↓reduceIte, get_insert_other m _ _ _ (Ne.symm (gpr_ne_pc r))] at hg ⊢
      exact hg

private theorem ScalarBoard.writeGpr {m : SailMachine} (b : ScalarBoard m) (d : Reg) (v : Addr) :
    ScalarBoard (writeGpr m d v) := by
  by_cases hd : d = 0#5
  · simp [Lantern.RISCV64.lantern_compute_epoch_at_slot.writeGpr, hd]; exact b
  · simp only [Lantern.RISCV64.lantern_compute_epoch_at_slot.writeGpr, hd, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inl rfl))).trans b.misa
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inl rfl)))).trans b.privilege
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inr (Or.inl rfl))))).trans b.status
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans b.mseccfg
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans b.pmpcfg
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))).trans b.pmpaddr
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))).trans b.htif
    · exact (get_insert_other m _ _ _ (gpr_ne_csr d hd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))).trans b.pma

private theorem ScalarBoard.setNextPC {m : SailMachine} (b : ScalarBoard m) (v : Addr) :
    ScalarBoard (setNextPC m v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (get_insert_other m _ _ _ (by decide)).trans b.misa
  · exact (get_insert_other m _ _ _ (by decide)).trans b.privilege
  · exact (get_insert_other m _ _ _ (by decide)).trans b.status
  · exact (get_insert_other m _ _ _ (by decide)).trans b.mseccfg
  · exact (get_insert_other m _ _ _ (by decide)).trans b.pmpcfg
  · exact (get_insert_other m _ _ _ (by decide)).trans b.pmpaddr
  · exact (get_insert_other m _ _ _ (by decide)).trans b.htif
  · exact (get_insert_other m _ _ _ (by decide)).trans b.pma

private theorem ScalarBoard.setPC {m : SailMachine} (b : ScalarBoard m) (v : Addr) :
    ScalarBoard (setPC m v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (get_insert_other m _ _ _ (by decide)).trans b.misa
  · exact (get_insert_other m _ _ _ (by decide)).trans b.privilege
  · exact (get_insert_other m _ _ _ (by decide)).trans b.status
  · exact (get_insert_other m _ _ _ (by decide)).trans b.mseccfg
  · exact (get_insert_other m _ _ _ (by decide)).trans b.pmpcfg
  · exact (get_insert_other m _ _ _ (by decide)).trans b.pmpaddr
  · exact (get_insert_other m _ _ _ (by decide)).trans b.htif
  · exact (get_insert_other m _ _ _ (by decide)).trans b.pma

private theorem ScalarBoard.putByteList {m : SailMachine} (b : ScalarBoard m) (bytes : List (Nat × BitVec 8)) :
    ScalarBoard (putByteList m bytes) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [putByteList_regs]
  · exact b.misa
  · exact b.privilege
  · exact b.status
  · exact b.mseccfg
  · exact b.pmpcfg
  · exact b.pmpaddr
  · exact b.htif
  · exact b.pma

/-! ## Sail Monad and Instruction Helpers -/

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : SailMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : SailMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : SailMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_andM (x y : SailM Bool) (m : SailMachine) :
    ((x <&&> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => y.run m'
    | .ok false m' => .ok false m'
    | .error e m' => .error e m' := by
  simp only [andM, run_bind]
  cases x.run m with
  | ok b m' => cases b <;> rfl
  | error e m' => rfl

private theorem run_orM (x y : SailM Bool) (m : SailMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m'
    | .ok false m' => y.run m'
    | .error e m' => .error e m' := by
  simp only [orM, run_bind]
  cases x.run m with
  | ok b m' => cases b <;> rfl
  | error e m' => rfl

private theorem run_andM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <&&> y : SailM Bool).run m) = if b = true then y.run m else .ok false m := by
  cases b <;> rfl

private theorem run_orM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <||> y : SailM Bool).run m) = if b = true then .ok true m else y.run m := by
  cases b <;> rfl

private theorem run_exceptT_andM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : SailMachine) :
    ((ExceptT.run (pure b <&&> y : ExceptT ε SailM Bool)).run m) =
      if b = true then (ExceptT.run y).run m else .ok (.ok false) m := by
  cases b <;> rfl

private theorem run_exceptT_orM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : SailMachine) :
    ((ExceptT.run (pure b <||> y : ExceptT ε SailM Bool)).run m) =
      if b = true then .ok (.ok true) m else (ExceptT.run y).run m := by
  cases b <;> rfl

private theorem lift_sail {α β : Type} (a : SailM α) :
    (monadLift a : SailME β α) = ExceptT.lift a := rfl

private theorem run_readRegister (m : SailMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM SailMachine).run m = .ok m m := rfl
  rw [hg]
  simp only [h, run_pure]

private theorem if_true_eq {c : Prop} [Decidable c] {α : Type _} (h : c = True) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem if_false_eq {c : Prop} [Decidable c] {α : Type _} (h : c = False) (a b : α) :
    (if c then a else b) = b := by simp [h]

private theorem registersAgree_with_mem {m : SailMachine} {c : CPU} (mem' : Lantern.Reference.Memory)
    (h : RegistersAgree m c) : RegistersAgree m { c with mem := mem' } :=
  ⟨h.pc, h.gprs⟩

private theorem reg_insert_ne {m : Std.ExtDHashMap Register RegisterType} {k a : Register} {v : RegisterType k}
    (hne : k ≠ a) : (m.insert k v).get? a = m.get? a := by
  rw [Std.ExtDHashMap.get?_insert]
  exact dite_eq_right (fun h => hne (eq_of_beq h))

private theorem run_readGpr_helper (m : SailMachine) (g : Gpr) (v : RegisterType g.val)
    (hget : m.regs.get? g.val = some v) :
    ((LeanRV64D.readReg g.val >>= fun x =>
        pure (regval_from_reg (cast g.property x)) : SailM Addr)).run m =
      .ok (cast g.property v) m := by
  rw [run_bind, run_readRegister m _ _ hget]
  dsimp only
  have hreg : ∀ x : BitVec 64, regval_from_reg x = x := fun _ => rfl
  rw [hreg]
  rfl

private theorem run_readGpr (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  have hall : ∀ n, n < 32 →
      readGpr m (BitVec.ofNat 5 n) = some (s.reg (BitVec.ofNat 5 n)) →
      (rX_bits (.Regidx (BitVec.ofNat 5 n))).run m = .ok (s.reg (BitVec.ofNat 5 n)) m := by
    apply cases_lt_32
    · intro _; simp only [rX_bits, rX, CPU.reg]; rfl
    all_goals
      intro hr
      simp only [readGpr] at hr
      rw [if_false_eq (by decide), Option.map_eq_some_iff] at hr
      rcases hr with ⟨v, hget, hr'⟩
      rw [← hr']
      exact run_readGpr_helper m (gpr _) v hget
  have hback : BitVec.ofNat 5 r.toNat = r := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.isLt]
  rw [← hback]
  exact hall r.toNat r.isLt (by rw [hback]; exact h.gprs r)

private theorem run_writeGpr (m : SailMachine) (r : Reg) (v : Addr) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := by
  refine forall_reg (P := fun r =>
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v)) ?_ r
  apply cases_lt_32
  · rfl
  all_goals rfl

private theorem run_writeGpr_xlen (m : SailMachine) (r : Reg) (v : BitVec Functions.xlen) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) :=
  run_writeGpr m r v

private theorem run_get_arch_pc (m : SailMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m :=
  run_readRegister m .PC _ h.pc

private theorem run_set_next_pc (m : SailMachine) (value : Addr) :
    (set_next_pc value).run m = .ok () (setNextPC m value) := rfl

private theorem run_tick_pc (m : SailMachine) (target : Addr)
    (htarget : m.regs.get? .nextPC = some target) :
    (tick_pc ()).run m = .ok () (setPC m target) := by
  unfold tick_pc
  have hw : (LeanRV64D.writeReg .PC target).run m = .ok PUnit.unit (setPC m target) := rfl
  rw [run_bind, run_readRegister m .nextPC target htarget]
  dsimp only
  rw [run_bind, hw]
  dsimp only
  rw [run_bind, run_readRegister (setPC m target) .PC target Std.ExtDHashMap.get?_insert_self]
  rfl

private theorem run_zca (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  simp [currentlyEnabled, hartSupports, run_map, run_andM,
    Functions.not, Functions.xlen, _get_Misa_C, run_readRegister m .misa _ h] <;> decide

private theorem run_zicfilp (m : SailMachine)
    (priv : m.regs.get? .cur_privilege = some .Machine)
    (sec : m.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  simp [currentlyEnabled, hartSupports, run_map, run_andM,
    run_readRegister m .cur_privilege _ priv,
    get_xLPE, run_readRegister m .mseccfg _ sec] <;> rfl

private theorem ziccif (m : SailMachine) :
    (currentlyEnabled .Ext_Ziccif).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

/-! ## RAM Translation, MMIO, PMA, PMP, Fetch, Load, Store -/

private theorem ordinary_mmio (m : SailMachine) (a : Addr) (n : Nat)
    (htif : m.regs.get? .htif_tohost_base = some none)
    (hwin : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run m = .ok false m ∧
    (within_mmio_writable (.Physaddr a) n).run m = .ok false m := by
  have hlo : 0x80000000 ≤ a.toNat := hwin.1
  have hhi : a.toNat + n ≤ 0x100000000 := hwin.2
  have hcl : ((Sail.BitVec.toNatInt plat_clint_base ≤b Sail.BitVec.toNatInt a) &&
      ((Sail.BitVec.toNatInt a +i (n : Int)) ≤b
        (Sail.BitVec.toNatInt plat_clint_base +i Sail.BitVec.toNatInt plat_clint_size))) = false := by
    have b1 : BitVec.toNat plat_clint_base = 33554432 := rfl
    have s1 : BitVec.toNat plat_clint_size = 786432 := rfl
    simp only [Sail.BitVec.toNatInt, b1, s1]
    have hl : (decide (Int.ofNat 33554432 ≤ Int.ofNat a.toNat)) = true :=
      decide_eq_true (Int.ofNat_le.mpr (by omega))
    have hnat1 : ¬(a.toNat + n ≤ 33554432 + 786432) := by omega
    have hr : (decide ((Int.ofNat a.toNat : Int) + (n : Int) ≤ (Int.ofNat 33554432 : Int) + Int.ofNat 786432)) = false := by
      apply decide_eq_false
      intro h
      simp only [Int.ofNat_eq_natCast] at h
      omega
    change ((decide (Int.ofNat 33554432 ≤ Int.ofNat a.toNat)) &&
      (decide ((Int.ofNat a.toNat : Int) + (n : Int) ≤ (Int.ofNat 33554432 : Int) + Int.ofNat 786432))) = false
    rw [hl, hr]; rfl
  have hsig : ((Sail.BitVec.toNatInt plat_sig_base ≤b Sail.BitVec.toNatInt a) &&
      ((Sail.BitVec.toNatInt a +i (n : Int)) ≤b
        (Sail.BitVec.toNatInt plat_sig_base +i Sail.BitVec.toNatInt plat_sig_size))) = false := by
    have b2 : BitVec.toNat plat_sig_base = 201326592 := rfl
    have s2 : BitVec.toNat plat_sig_size = 32 := rfl
    simp only [Sail.BitVec.toNatInt, b2, s2]
    have hl : (decide (Int.ofNat 201326592 ≤ Int.ofNat a.toNat)) = true :=
      decide_eq_true (Int.ofNat_le.mpr (by omega))
    have hnat2 : ¬(a.toNat + n ≤ 201326592 + 32) := by omega
    have hr : (decide ((Int.ofNat a.toNat : Int) + (n : Int) ≤ (Int.ofNat 201326592 : Int) + Int.ofNat 32)) = false := by
      apply decide_eq_false
      intro h
      simp only [Int.ofNat_eq_natCast] at h
      omega
    change ((decide (Int.ofNat 201326592 ≤ Int.ofNat a.toNat)) &&
      (decide ((Int.ofNat a.toNat : Int) + (n : Int) ≤ (Int.ofNat 201326592 : Int) + Int.ofNat 32))) = false
    rw [hl, hr]; rfl
  have hwithin_clint : (within_clint (.Physaddr a) n).run m = .ok false m := by
    unfold within_clint
    have hn : Functions.not plat_have_clint = false := rfl
    dsimp only
    rw [hn]
    exact congrArg (fun x => EStateM.Result.ok x m) hcl
  have hwithin_sig : (within_sig (.Physaddr a) n).run m = .ok false m := by
    unfold within_sig
    have hn : Functions.not plat_have_sig = false := rfl
    dsimp only
    rw [hn]
    exact congrArg (fun x => EStateM.Result.ok x m) hsig
  have hhtif_w : (within_htif_writable (.Physaddr a) n).run m = .ok false m := by
    rw [within_htif_writable, run_bind, run_readRegister m .htif_tohost_base none htif]; rfl
  have hhtif_r : (within_htif_readable (.Physaddr a) n).run m = .ok false m := hhtif_w
  constructor
  · unfold within_mmio_readable
    split
    · exact absurd ‹_› (by decide)
    · rw [run_orM, hwithin_clint]; dsimp only
      rw [run_orM, hwithin_sig]; dsimp only
      rw [run_bind, hhtif_r]; simp
  · unfold within_mmio_writable
    split
    · exact absurd ‹_› (by decide)
    · rw [run_orM, hwithin_clint]; dsimp only
      rw [run_orM, hwithin_sig]; dsimp only
      rw [run_bind, hhtif_w]; simp

private theorem pmpAddr_zero (m : SailMachine) (i : Nat) (bound : i < 64)
    (cfg : m.regs.get? .pmpcfg_n = some (.replicate 64 0))
    (adrs : m.regs.get? .pmpaddr_n = some (.replicate 64 0)) :
    pmpReadAddrReg i m = .ok 0 m := by
  have cfgRead := run_readRegister m .pmpcfg_n _ cfg
  have adrRead := run_readRegister m .pmpaddr_n _ adrs
  simp only [EStateM.run] at cfgRead adrRead
  simp [pmpReadAddrReg, bind, EStateM.bind, pure, EStateM.pure, cfgRead, adrRead,
    sys_pmp_grain, GetElem?.getElem!, decidableGetElem?, bound]
  rfl

private theorem pmpMatch_off (p : physaddr) (n : BitVec 64) (addr prev : BitVec 64) :
    pmpMatchAddr p n 0#8 addr prev = pure .PMP_NoMatch := by
  cases p; rfl

private theorem getReplicate {α : Type} {n : Nat} (v : α) (i : Fin n) :
    (Vector.replicate n v).get i = v :=
  Vector.getElem_replicate i.isLt

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem pmp_disabled (m : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (cfg : m.regs.get? .pmpcfg_n = some (.replicate 64 0))
    (adrs : m.regs.get? .pmpaddr_n = some (.replicate 64 0)) :
    (pmpCheck (.Physaddr a) n access .Machine).run m = .ok none m := by
  have cfgRead := run_readRegister m .pmpcfg_n _ cfg
  have addrRead (i : Nat) (h : i < 64) := pmpAddr_zero m i h cfg adrs
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, pmpMatch_off,
    getReplicate, GetElem?.getElem!, GetElem?.getElem?,
    decidableGetElem?, GetElem.getElem,
    show (Privilege.Machine == .Machine) = true from rfl]

private theorem matching_scalar_pma (a : Addr) (n : Nat) (hpos : 0 < n) (hwin : RAMWindow a n) :
    matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
  have hlo : 0x80000000 ≤ a.toNat := hwin.1
  have hhi : a.toNat + n ≤ 0x100000000 := hwin.2
  have hn_lt : n < 2 ^ 64 := by omega
  have hsubset : range_subset (zero_extend (m := 64) (bits_of_physaddr (.Physaddr a)))
      (to_bits (l := 64) n) scalarRAMRegion.base scalarRAMRegion.size = true := by
    have hze : zero_extend (m := 64) (bits_of_physaddr (.Physaddr a)) = a := rfl
    have htb : to_bits (l := 64) n = BitVec.ofNat 64 n := by
      simp [to_bits, Sail.get_slice_int]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt hn_lt]
    have hbase : scalarRAMRegion.base = 0x80000000#64 := rfl
    have hsize : scalarRAMRegion.size = 0x80000000#64 := rfl
    rw [hze, htb, hbase, hsize, range_subset]
    have hbend : ((0x80000000#64 + 0x80000000#64 : Addr) - 0x80000000#64) = 0x80000000#64 := by decide
    have hle1 : (0x80000000#64 : Addr) ≤ a := by simpa [BitVec.le_def] using hlo
    have hle2 : (0x80000000#64 : Addr) ≤ a + BitVec.ofNat 64 n := by
      simp only [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt (by omega)]
      omega
    have hsub1 : (a - 0x80000000#64).toNat = a.toNat - 0x80000000 := by
      rw [BitVec.toNat_sub_of_le hle1]; rfl
    have hsub2 : ((a + BitVec.ofNat 64 n) - 0x80000000#64).toNat = a.toNat + n - 0x80000000 := by
      rw [BitVec.toNat_sub_of_le hle2, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt (by omega)]
      rfl
    have hz1 : zopz0zIzJ_u (a - 0x80000000#64) ((0x80000000#64 + 0x80000000#64) - 0x80000000#64) = true := by
      rw [hbend]
      unfold zopz0zIzJ_u Sail.BitVec.toNatInt
      apply decide_eq_true
      exact Int.ofNat_le.mpr (by rw [hsub1]; change a.toNat - 0x80000000 ≤ 0x80000000; omega)
    have hz2 : zopz0zIzJ_u ((a + BitVec.ofNat 64 n) - 0x80000000#64)
        ((0x80000000#64 + 0x80000000#64) - 0x80000000#64) = true := by
      rw [hbend]
      unfold zopz0zIzJ_u Sail.BitVec.toNatInt
      apply decide_eq_true
      exact Int.ofNat_le.mpr (by rw [hsub2]; change a.toNat + n - 0x80000000 ≤ 0x80000000; omega)
    have hz3 : zopz0zIzJ_u (a - 0x80000000#64) ((a + BitVec.ofNat 64 n) - 0x80000000#64) = true := by
      unfold zopz0zIzJ_u Sail.BitVec.toNatInt
      apply decide_eq_true
      exact Int.ofNat_le.mpr (by rw [hsub1, hsub2]; omega)
    exact Bool.and_eq_true_iff.mpr ⟨hz1, Bool.and_eq_true_iff.mpr ⟨hz2, hz3⟩⟩
  simp [matching_pma_region, matching_pma_region_bits_range, hsubset]

private theorem pma_scalar_ram (m : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (hpos : 0 < n) (hwin : RAMWindow a n)
    (b : ScalarBoard m)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run m =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m := by
  have matched := matching_scalar_pma a n hpos hwin
  have lookup := b.pma
  rcases allowed with rfl | rfl | rfl <;>
  · simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, override_PMA, Functions.not,
      mag_pma_check, is_mag_applicable_access, aligned]
    rw [matched]
    simp [scalarRAMRegion, PreSail.sail_assert, LeanRV64D.sail_assert,
      EStateM.map, EStateM.bind, EStateM.pure, ExceptT.bindCont, pure]

private theorem translateAddr_bare (m : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (b : ScalarBoard m) :
    (translateAddr (.Virtaddr a) access).run m = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) m := by
  have hStatus := b.status
  have hPriv := b.privilege
  have hmprv : (Sail.BitVec.extractLsb (0#64) 17 17 = 1#1) = False := by decide
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw, _get_Mstatus_MPRV, hmprv,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a
  exact BitVec.add_zero a

private theorem ramWindow_tail {a : Addr} {n : Nat} (h : RAMWindow a (n + 1)) :
    RAMWindow (a + 1#64) n := by
  have hlo := h.1; have hhi := h.2
  have hlt : a.toNat + 1 < 2 ^ 64 := by omega
  have hadd : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  constructor <;> omega

private theorem readByte_run (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine) (a : Addr)
    (agree : RAMAgreesOn allow c m) (hallow : allow a = true) :
    (PreSail.readByte (ue := exception) a.toNat).run m = .ok (memRead8 c a) m := by
  have lookup := agree a hallow
  change m.mem[a.toNat]? = some (memRead8 c a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

private theorem readBytes_ram (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine)
    (a : Addr) (n : Nat) (agree : RAMAgreesOn allow c m)
    (hwin : RAMWindow a n) (hallow : ∀ k < n, allow (a + BitVec.ofNat 64 k) = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run m =
      .ok (readValue c a n, none) m := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hlo := hwin.1; have hhi := hwin.2
    have atBase := readByte_run allow c m a agree (by simpa using hallow 0 (Nat.zero_lt_succ n))
    change PreSail.readByte _ m = _ at atBase
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, atBase, pure, EStateM.pure, readValue]
    | succ n =>
      have hlt : a.toNat + 1 < 2 ^ 64 := by omega
      have hnext : (a + 1#64).toNat = a.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hallow_tail : ∀ k < n + 1, allow ((a + 1#64) + BitVec.ofNat 64 k) = true := by
        intro k hk
        rw [BitVec.add_assoc, show (1#64 + BitVec.ofNat 64 k : Addr) = BitVec.ofNat 64 (k + 1) from by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm 1 k]]
        exact hallow (k + 1) (by omega)
      have rest := ih (a + 1#64) (ramWindow_tail hwin) hallow_tail
      rw [hnext] at rest
      change PreSail.readBytes _ _ m = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]; rfl
      · omega

private theorem mem_read_RAM (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine)
    (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) (hpos : 0 < n) (hwin : RAMWindow a n)
    (b : ScalarBoard m) (agree : RAMAgreesOn allow c m)
    (hallow : ∀ k < n, allow (a + BitVec.ofNat 64 k) = true)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run m =
      .ok (.Ok (readValue c a n)) m := by
  have pma := pma_scalar_ram m a n access hpos hwin b aligned allowed
  have pmp := pmp_disabled m a n access b.pmpcfg b.pmpaddr
  have ordinary := (ordinary_mmio m a n b.htif hwin).1
  have rd := readBytes_ram allow c m a n agree hwin hallow
  have rram : (Functions.read_ram .Read_plain (.Physaddr a) n false).run m =
      .ok (readValue c a n, ()) m := by
    simp only [EStateM.run] at rd
    simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, rd, Functions.default_meta]
  have chk : (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run m =
      .ok (.Ok (readValue c a n, ())) m := by
    simp only [EStateM.run] at pma pmp ordinary rram
    simp [checked_mem_read, check_pma_with_pmp_priority, SailME.run, PreSailME.run,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, pma, pmp, ordinary, rram,
      Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
      sys_misaligned_order_decreasing, read_kind_of_flags, untilFuelM, untilFuelM.go,
      PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
    have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros, BitVec.zeroExtend]
    have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
    rw [sliceWidth]
    simp
  have hmprv : (Sail.BitVec.extractLsb (0#64) 17 17 = 1#1) = False := by decide
  simp only [EStateM.run] at chk
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    b.status, b.privilege, _get_Mstatus_MPRV, hmprv, chk]

private theorem tmod_eq_zero_of_mod {a n : Nat} (h : a % n = 0) : (a : Int).tmod n = 0 := by
  have : (a : Int) % (n : Int) = ((a % n : Nat) : Int) := rfl
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), this, h]
  rfl

private theorem fetch_RVC_RAM (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m : SailMachine) (s : CPU)
    (regPC : m.regs.get? .PC = some s.pc)
    (halfAligned : s.pc.toNat % 2 = 0)
    (b : ScalarBoard m) (agree : RAMAgreesOn allow c m)
    (hwin4 : RAMWindow s.pc 4)
    (hallow4 : ∀ k < 4, allow (s.pc + BitVec.ofNat 64 k) = true)
    (hrvc : isRVC (memRead16 c s.pc) = true) :
    (fetch ()).run m = .ok (.F_RVC (memRead16 c s.pc)) m := by
  have readPC := run_readRegister m .PC s.pc regPC
  have wordFetch := ziccif m
  have compressed := run_zca m b.misa
  have hbit0 : Sail.BitVec.access s.pc 0 = 0#1 := by
    change BitVec.ofBool (s.pc.getLsbD 0) = 0#1
    have hlsb : s.pc.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [halfAligned]
    rw [hlsb]; rfl
  have hjoined : BitVec.append (memRead16 c (s.pc + 2#64)) (memRead16 c s.pc) = memRead32 c s.pc := rfl
  have hfirst : Sail.BitVec.extractLsb (memRead32 c s.pc) 15 0 = memRead16 c s.pc := by
    rw [← hjoined]
    exact BitVec.extractLsb'_append_eq_right
  have hwin2 : RAMWindow s.pc 2 := ⟨hwin4.1, by have := hwin4.2; omega⟩
  have hallow2 : ∀ k < 2, allow (s.pc + BitVec.ofNat 64 k) = true := fun k hk => hallow4 k (by omega)
  cases h4 : is_aligned_vaddr (.Virtaddr s.pc) 4 with
  | true =>
    have hp4 : is_aligned_paddr (.Physaddr s.pc) 4 = true := by
      simpa [is_aligned_vaddr, is_aligned_paddr] using h4
    have htr := translateAddr_bare m s.pc (.InstructionFetch ()) (Or.inr (Or.inr rfl)) b
    have hrd := mem_read_RAM allow c m s.pc 4 (.InstructionFetch ()) (by decide) hwin4 b agree hallow4 hp4 (Or.inr (Or.inr rfl))
    rw [readValue_four] at hrd
    have hfb : (fetch_bytes s.pc s.pc 4).run m = .ok (.FetchBytes_Success (memRead32 c s.pc)) m := by
      simp only [EStateM.run] at htr hrd
      simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
        ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
        MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
        bind, EStateM.bind, pure, EStateM.pure, htr, hrd]
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure,
      run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc,
      readPC, hbit0, compressed, wordFetch, h4, hfb, hfirst, hrvc, Functions.not]
  | false =>
    have hp2 : is_aligned_paddr (.Physaddr s.pc) 2 = true := by
      simp only [is_aligned_paddr, Sail.BitVec.toNatInt]
      exact decide_eq_true (tmod_eq_zero_of_mod halfAligned)
    have htr := translateAddr_bare m s.pc (.InstructionFetch ()) (Or.inr (Or.inr rfl)) b
    have hrd := mem_read_RAM allow c m s.pc 2 (.InstructionFetch ()) (by decide) hwin2 b agree hallow2 hp2 (Or.inr (Or.inr rfl))
    rw [readValue_two] at hrd
    have hfb : (fetch_bytes s.pc s.pc 2).run m = .ok (.FetchBytes_Success (memRead16 c s.pc)) m := by
      simp only [EStateM.run] at htr hrd
      simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
        ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
        MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
        bind, EStateM.bind, pure, EStateM.pure, htr, hrd]
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure,
      run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc,
      readPC, hbit0, compressed, h4, hfb, hrvc, Functions.not]

/-! ## Load and Store Execution in Scalar RAM -/

private theorem pageMask_toNat (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

private theorem split_page_8 (m : SailMachine) (a : Addr) (halign : a.toNat % 8 = 0) :
    (split_on_page_boundary a 8).run m = .ok (8, 0) m := by
  have unshift : a + BitVec.ofNat 64 8 - 1 = a + BitVec.ofNat 64 7 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have bound := a.isLt
  have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    have lower : (a.toNat % 4096) % 8 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 4096)]
      exact halign
    omega
  have sameWidth : Sail.BitVec.addInt a (Int.ofNat 8) = a + BitVec.ofNat 64 8 := by simp [Sail.BitVec.addInt]
  have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
  unfold split_on_page_boundary
  change EStateM.run (let page_mask := Sail.BitVec.updateSubrange (ones (n := 64)) _ 0 zeros;
    let intra_page_access := a &&& page_mask == Sail.BitVec.subInt (Sail.BitVec.addInt a (Int.ofNat 8)) 1 &&& page_mask;
    if intra_page_access = true then pure ((8 : Int), 0) else _) m = _
  rw [sameWidth, minusOne]
  dsimp only
  have hpm : Sail.BitVec.updateSubrange (ones (n := 64)) ((Functions.pagesize_bits : Int) - 1).toNat 0 zeros = 0xfffffffffffff000#64 := rfl
  have inPage : (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((Functions.pagesize_bits : Int) - 1).toNat 0 zeros ==
      a + 8#64 - 1 &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((Functions.pagesize_bits : Int) - 1).toNat 0 zeros) = true := by
    rw [hpm]
    exact beq_iff_eq.mpr page
  rw [inPage]
  rfl

private theorem transformDataAddress_bare (m : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (b : ScalarBoard m) :
    (transform_effective_address (.Virtaddr a) access).run m = .ok (.Virtaddr a) m := by
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have hmprv : (Sail.BitVec.extractLsb (0#64) 17 17 = 1#1) = False := by decide
  rcases scalar with rfl | rfl <;>
    simp [transform_effective_address, b.status, b.privilege, b.mseccfg, _get_Mstatus_MPRV,
      get_pmlen, is_pmm_applicable, get_pmm, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend, andM, orM, toBool,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      effectivePrivilege, translationMode,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

private theorem execute_LD_RAM (allow : Addr → Bool) (m : SailMachine) (s : CPU) (base dst : Reg)
    (b : ScalarBoard m) (regs : RegistersAgree m s) (agree : RAMAgreesOn allow s.mem m)
    (hwin : RAMWindow (s.reg base) 8) (halign : (s.reg base).toNat % 8 = 0)
    (hallow : ∀ k < 8, allow (s.reg base + BitVec.ofNat 64 k) = true) :
    (execute_LOAD 0#12 (.Regidx base) (.Regidx dst) false 8).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (memRead64 s.mem (s.reg base))) := by
  let a := s.reg base
  have htr_data := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) b
  have hrg := run_readGpr m s regs base
  have hadr : (get_transformed_data_addr (.Regidx base) 0#64 (.Load .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    simp only [EStateM.run] at hrg htr_data
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hrg, htr_data, a]
  have hv_align : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    exact decide_eq_true (tmod_eq_zero_of_mod halign)
  have hp_align : is_aligned_paddr (.Physaddr a) 8 = true := by
    simpa [is_aligned_vaddr, is_aligned_paddr] using hv_align
  have hpage := split_page_8 m a halign
  have htr := translateAddr_bare m a (.Load .Data) (Or.inl rfl) b
  have hrd := mem_read_RAM allow s.mem m a 8 (.Load .Data) (by decide) hwin b agree hallow hp_align (Or.inl rfl)
  rw [readValue_eight] at hrd
  have hmprv : (Sail.BitVec.extractLsb (0#64) 17 17 = 1#1) = False := by decide
  have hvr : (vmem_read (.Regidx base) 0#64 8 (.Load .Data) false false false).run m =
      .ok (.Ok (memRead64 s.mem a)) m := by
    simp only [EStateM.run] at hadr hpage htr hrd
    simp [vmem_read, vmem_read_addr, translate_and_read_value, hadr, hpage, hv_align, htr, hrd,
      b.status, b.privilege, _get_Mstatus_MPRV, hmprv, effectivePrivilege, translationMode,
      Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get]
  have hwr := run_writeGpr m dst (memRead64 s.mem a)
  simp only [EStateM.run] at hvr hwr
  have hassert : LeanRV64D.sail_assert ((8 : Int) ≤b ↑Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29" = EStateM.pure () := by
    simp [LeanRV64D.sail_assert, PreSail.sail_assert, Functions.xlen_bytes]; rfl
  have hext : extend_value false (memRead64 s.mem a) = memRead64 s.mem a := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  have hse : Sail.BitVec.signExtend (w' := 64) 0#12 = 0#64 := rfl
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    sign_extend, hse, hassert, hvr, hwr, hext, RETIRE_SUCCESS]; rfl

private theorem execute_SD_RAM (m : SailMachine) (s : CPU) (base src : Reg)
    (b : ScalarBoard m) (regs : RegistersAgree m s)
    (hwin : RAMWindow (s.reg base) 8) (halign : (s.reg base).toNat % 8 = 0) :
    (execute_STORE 0#12 (.Regidx src) (.Regidx base) 8).run m =
      .ok (.Retire_Success ()) (putByteList m (storeBytes (s.reg base) (n := 8) (s.reg src))) := by
  let a := s.reg base
  let v := s.reg src
  have htr_data := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) b
  have hrg_base := run_readGpr m s regs base
  have hadr : (get_transformed_data_addr (.Regidx base) 0#64 (.Store .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    simp only [EStateM.run] at hrg_base htr_data
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hrg_base, htr_data, a]
  have hv_align : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    exact decide_eq_true (tmod_eq_zero_of_mod halign)
  have hp_align : is_aligned_paddr (.Physaddr a) 8 = true := by
    simpa [is_aligned_vaddr, is_aligned_paddr] using hv_align
  have hpage := split_page_8 m a halign
  have htr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) b
  have pma := pma_scalar_ram m a 8 (.Store .Data) (by decide) hwin b hp_align (Or.inr (Or.inl rfl))
  have pmp := pmp_disabled m a 8 (.Store .Data) b.pmpcfg b.pmpaddr
  have ordinary := (ordinary_mmio m a 8 b.htif hwin).2
  have wr_bytes : (PreSail.writeBytes (ue := exception) a.toNat (n := 8) v).run m =
      .ok true (putByteList m (storeBytes a (n := 8) v)) := by
    have hf : ∀ (bytes : List (Nat × BitVec 8)) (st : SailMachine),
        (bytes.forM (fun (p, byte) => PreSail.writeByte (ue := exception) p byte)).run st =
          .ok PUnit.unit (putByteList st bytes) := by
      intro bytes st
      induction bytes generalizing st with
      | nil => rfl
      | cons p bytes ih => rcases p with ⟨addr, byte⟩; exact ih (putByte st addr byte)
    have hfm := hf (storeBytes a v (n := 8)) m
    change ((storeBytes a v (n := 8)).forM (fun (p, byte) => PreSail.writeByte p byte) >>= fun _ =>
        pure true).run m = _
    simp only [EStateM.run, bind, EStateM.bind] at hfm ⊢
    rw [hfm]; rfl
  have wr_plain : (Functions.write_ram .Write_plain (.Physaddr a) 8 v ()).run m =
      .ok true (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at wr_bytes
    simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, wr_bytes]
  have hext64 : Sail.BitVec.extractLsb v 63 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have chk_wr : (checked_mem_write (.Physaddr a) 8 v (.Store .Data) .PBMT_PMA .Machine () false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at pma pmp ordinary wr_plain
    simp [checked_mem_write, check_pma_with_pmp_priority, SailME.run, PreSailME.run,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, pma, pmp, ordinary,
      Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
      sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
      PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl, hext64, wr_plain]
  have hmprv : (Sail.BitVec.extractLsb (0#64) 17 17 = 1#1) = False := by decide
  have mem_wr : (mem_write_value (.Physaddr a) 8 v (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at chk_wr
    simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      b.status, b.privilege, _get_Mstatus_MPRV, hmprv, chk_wr]
  have mem_ea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok ()) m := by
    simp only [EStateM.run] at pma pmp
    simp [mem_write_ea, check_pma_with_pmp_priority, SailME.run, PreSailME.run,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, pma, pmp, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert,
      LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, b.status, b.privilege, _get_Mstatus_MPRV, hmprv]
  have hvw : (vmem_write (.Regidx base) 0#64 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at hadr hpage htr mem_ea mem_wr
    simp [vmem_write, vmem_write_addr, hadr, hpage, hv_align, htr, mem_ea, mem_wr,
      hext64, b.status, b.privilege, _get_Mstatus_MPRV, hmprv, effectivePrivilege, translationMode,
      Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      sys_misaligned_order_decreasing, bits_of_virtaddr, is_store_conditional,
      PreSail.sail_assert, LeanRV64D.sail_assert,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get]
  have hrg_src := run_readGpr m s regs src
  have hassert : LeanRV64D.sail_assert ((8 : Int) ≤b ↑Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29" = EStateM.pure () := by
    simp [LeanRV64D.sail_assert, PreSail.sail_assert, Functions.xlen_bytes]; rfl
  have hse : Sail.BitVec.signExtend (w' := 64) 0#12 = 0#64 := rfl
  change Sail.BitVec.extractLsb (s.reg src) 63 0 = s.reg src at hext64
  change vmem_write (.Regidx base) 0#64 8 (s.reg src) (.Store .Data) false false false m =
    .ok (.Ok true) (putByteList m (storeBytes (s.reg base) (n := 8) (s.reg src))) at hvw
  simp only [EStateM.run] at hrg_src
  simp only [execute_STORE, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, hassert, sign_extend, hse]
  simp [ExceptT.run, ExceptT.mk, ExceptT.pure, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    Functor.map, EStateM.map, hrg_src, hext64, hvw, RETIRE_SUCCESS]

/-! ## ALU, Shift, and JALR Execution -/

private theorem run_SRLI (m : SailMachine) (s : CPU) (regs : RegistersAgree m s)
    (d x : Reg) (count : BitVec 6) :
    (execute_SHIFTIOP count (.Regidx x) (.Regidx d) .SRLI).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x >>> count.toNat)) := by
  unfold execute_SHIFTIOP
  simp [SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_lift, ExceptT.run_map,
    run_readGpr _ _ regs, run_writeGpr, RETIRE_SUCCESS,
    Sail.shift_bits_right, Sail.BitVec.extractLsb, BitVec.extractLsb,
    LeanRV64D.Functions.log2_xlen]
  rfl

private theorem run_ADDI (m : SailMachine) (s : CPU) (regs : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) :
    (execute_ITYPE imm (.Regidx x) (.Regidx d) .ADDI).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x + imm.signExtend 64)) := by
  unfold execute_ITYPE
  simp [run_map, run_readGpr _ _ regs, run_writeGpr, RETIRE_SUCCESS,
    sign_extend, Sail.BitVec.signExtend]

private theorem run_jump_to (m : SailMachine) (target : Addr)
    (haligned : Sail.BitVec.access target 0 = 0#1) (b : ScalarBoard m) :
    (jump_to target).run m = .ok (.Retire_Success ()) (setNextPC m target) := by
  have hzca : (currentlyEnabled .Ext_Zca).run m = .ok true m := run_zca m b.misa
  cases hb : bit_to_bool (Sail.BitVec.access target 1) <;>
  simp only [jump_to, ext_control_check_pc, haligned, PreSail.sail_assert,
    LeanRV64D.sail_assert, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true,
    ite_true, ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, run_map, andM, toBool,
    run_bind, run_pure, run_set_next_pc, hzca, Functions.not, RETIRE_SUCCESS,
    Bool.false_eq_true, ite_false, hb] <;> rfl

private theorem run_JALR (m : SailMachine) (s : CPU) (regs : RegistersAgree m s)
    (b : ScalarBoard m) (x d : Reg) (imm : BitVec 12) (link : Addr)
    (hlink : m.regs.get? .nextPC = some link) :
    (execute_JALR imm (.Regidx x) (.Regidx d)).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m ((s.reg x + imm.signExtend 64) &&& ~~~(1 : Addr))) d link) := by
  have hMask (a : Addr) : Sail.BitVec.update a 0 0#1 = a &&& ~~~(1 : Addr) := by
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
  have hAligned (a : Addr) : Sail.BitVec.access (a &&& ~~~(1 : Addr)) 0 = 0#1 := by
    change BitVec.ofBool ((a &&& ~~~(1 : Addr)).getLsbD 0) = 0#1
    simp
  have hJump := run_jump_to m _ (hAligned (s.reg x + imm.signExtend 64)) b
  have hcf := run_zicfilp m b.privilege b.mseccfg
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  simp only [execute_JALR, run_bind, run_pure, hElp, get_next_pc, sign_extend,
    Sail.BitVec.signExtend, run_readGpr _ _ regs, run_readRegister _ .nextPC _ hlink, hMask,
    hJump, run_writeGpr]

/-! ## Concrete Compressed Decodes & Steps -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem dec_ld (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x6110#16).run m =
      .ok (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    show (Functions.xlen == 32) = false from rfl, show (Functions.xlen == 64) = true from rfl,
    run_zca m h, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem dec_srli_5 (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x8215#16).run m =
      .ok (.Make_instruction_C (.C_SRLI (5#6, ⟨4#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    show (Functions.xlen == 32) = false from rfl, show (Functions.xlen == 64) = true from rfl,
    run_zca m h, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem dec_srli_3 (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x820d#16).run m =
      .ok (.Make_instruction_C (.C_SRLI (3#6, ⟨4#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    show (Functions.xlen == 32) = false from rfl, show (Functions.xlen == 64) = true from rfl,
    run_zca m h, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem dec_sd (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0xe190#16).run m =
      .ok (.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨4#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    show (Functions.xlen == 32) = false from rfl, show (Functions.xlen == 64) = true from rfl,
    run_zca m h, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_creg_backwards]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem dec_li (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x4501#16).run m =
      .ok (.Make_instruction_C (.C_LI (0#6, ⟨10#5⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    show (Functions.xlen == 32) = false from rfl,
    run_zca m h, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_reg_backwards,
    Functions.regidx_bit_width]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem dec_jr (m : SailMachine) (h : m.regs.get? .misa = some 0x800000000014112d) :
    (encdec_compressed_backwards 0x8082#16).run m =
      .ok (.Make_instruction_C (.C_JR ⟨1#5⟩)) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    show (Functions.xlen == 32) = false from rfl,
    run_zca m h, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_reg_backwards,
    Functions.regidx_bit_width, zreg,
    show (regidx.Regidx 1#5 != regidx.Regidx (zero_extend 0#2)) = true from rfl]

private theorem run_retireScalar_expanded (m m' : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hrun : (executeSupported expanded).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc,
    hexpand, hrun, run_pure, run_tick_pc _ _ htarget]

private theorem stepScalar_rvc (allow : Addr → Bool) (c : Lantern.Reference.Memory) (m m' : SailMachine) (s : CPU)
    (regPC : m.regs.get? .PC = some s.pc) (halfAligned : s.pc.toNat % 2 = 0)
    (b : ScalarBoard m) (agree : RAMAgreesOn allow c m)
    (hwin4 : RAMWindow s.pc 4) (hallow4 : ∀ k < 4, allow (s.pc + BitVec.ofNat 64 k) = true)
    (hw : BitVec 16) (hhw : memRead16 c s.pc = hw) (hrvc : isRVC hw = true)
    (ast : instruction) (hdec : (encdec_compressed_backwards hw).run m = .ok ast m)
    (hret : (retireScalar 2 ast).run m = .ok true m') :
    stepScalar.run m = .ok (some ast) m' := by
  have hf := fetch_RVC_RAM allow c m s regPC halfAligned b agree hwin4 hallow4 (hhw ▸ hrvc)
  have hzca := run_zca m b.misa
  have hext : (ext_decode_compressed hw).run m = .ok ast m := by
    simpa [ext_decode_compressed] using hdec
  rw [hhw] at hf
  simp [stepScalar, run_map, hf, hzca, hext, hret]

/-! ## Deterministic Architectural Step and Trace -/

def cregReg : cregidx → Reg
  | ⟨b⟩ => match creg2reg_idx ⟨b⟩ with | .Regidx r => r

def stepCPU (ast : instruction) (c : CPU) : CPU :=
  match ast with
  | .Make_instruction_C (.C_LD (uimm, rsc, rdc)) =>
    let a := c.reg (cregReg rsc) + zero_extend (m := 64) (uimm +++ 0b000#3)
    { (cpuPut c (cregReg rdc) (memRead64 c.mem a)) with pc := c.pc + 2#64 }
  | .Make_instruction_C (.C_SRLI (shamt, rsd)) =>
    let r := cregReg rsd
    { (cpuPut c r (c.reg r >>> shamt.toNat)) with pc := c.pc + 2#64 }
  | .Make_instruction_C (.C_SD (uimm, rsc1, rsc2)) =>
    let a := c.reg (cregReg rsc1) + zero_extend (m := 64) (uimm +++ 0b000#3)
    { c with pc := c.pc + 2#64, mem := memWrite64 c.mem a (c.reg (cregReg rsc2)) }
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
    { (cpuPut c rd (imm.signExtend 64)) with pc := c.pc + 2#64 }
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
    { c with pc := c.reg rs1 &&& ~~~(1 : Addr) }
  | _ => c

def dataAccesses (ast : instruction) (c : CPU) : List DataAccess :=
  match ast with
  | .Make_instruction_C (.C_LD (uimm, rsc, _)) =>
    [{ write := false, address := c.reg (cregReg rsc) + zero_extend (m := 64) (uimm +++ 0b000#3), bytes := 8 }]
  | .Make_instruction_C (.C_SD (uimm, rsc1, _)) =>
    [{ write := true, address := c.reg (cregReg rsc1) + zero_extend (m := 64) (uimm +++ 0b000#3), bytes := 8 }]
  | _ => []

def callTarget (ast : instruction) (c : CPU) : Option Addr :=
  match ast with
  | .Make_instruction_C (.C_JALR (.Regidx rs1)) => some (c.reg rs1)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
    if rs1 = 1 then none else some (c.reg rs1)
  | _ => none

def mkEv (ast : instruction) (c : CPU) : Event :=
  { pc := c.pc, sp := c.reg 2, accesses := dataAccesses ast c, target := callTarget ast c }

def isRetInst (ast : instruction) : Bool :=
  match ast with
  | .Make_instruction_C (.C_JR ⟨1#5⟩) => true
  | _ => false

def SailStep (allow : Addr → Bool) (m : SailMachine) (c : CPU) (ast : instruction)
    (m' : SailMachine) (c' : CPU) (ev : Event) : Prop :=
  stepScalar.run m = .ok (some ast) m' ∧
  RegistersAgree m' c' ∧ RAMAgreesOn allow c'.mem m' ∧ ScalarBoard m' ∧
  c' = stepCPU ast c ∧ ev = mkEv ast c

inductive SailRun (allow : Addr → Bool) : SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | done (m m' : SailMachine) (c c' : CPU) (ast : instruction) (ev : Event) :
      isRetInst ast = true →
      SailStep allow m c ast m' c' ev →
      SailRun allow m c m' c' [ev]
  | step (m m' mf : SailMachine) (c c' cf : CPU) (ast : instruction) (ev : Event) (evs : List Event) :
      isRetInst ast = false →
      SailStep allow m c ast m' c' ev →
      SailRun allow m' c' mf cf evs →
      SailRun allow m c mf cf (ev :: evs)

private theorem SailStep.unique {allow : Addr → Bool} {m : SailMachine} {c : CPU}
    {ast1 ast2 : instruction} {m1 m2 : SailMachine} {c1 c2 : CPU} {ev1 ev2 : Event}
    (h1 : SailStep allow m c ast1 m1 c1 ev1) (h2 : SailStep allow m c ast2 m2 c2 ev2) :
    ast1 = ast2 ∧ m1 = m2 ∧ c1 = c2 ∧ ev1 = ev2 := by
  have heq : EStateM.Result.ok (some ast1) m1 = .ok (some ast2) m2 := h1.1.symm.trans h2.1
  injection heq with hs hm
  injection hs with hast
  subst hast hm
  have hc : c1 = c2 := h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm
  have hev : ev1 = ev2 := h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm
  exact ⟨rfl, rfl, hc, hev⟩

private theorem SailRun.unique {allow : Addr → Bool} {m mf1 mf2 : SailMachine} {c cf1 cf2 : CPU} {evs1 evs2 : List Event}
    (h1 : SailRun allow m c mf1 cf1 evs1) (h2 : SailRun allow m c mf2 cf2 evs2) :
    mf1 = mf2 ∧ cf1 = cf2 ∧ evs1 = evs2 := by
  induction h1 generalizing mf2 cf2 evs2 with
  | done m m' c c' ast ev hret hs =>
    cases h2 with
    | done =>
      rename_i m2 c2 ast2 ev2 hret2 hs2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := SailStep.unique hs hs2
      exact ⟨rfl, rfl, rfl⟩
    | step =>
      rename_i m2 c2 m2' c2' ast2 ev2 evs2 hnot hs2 _
      obtain ⟨rfl, _⟩ := SailStep.unique hs hs2
      rw [hret] at hnot
      cases hnot
  | step m m' mf c c' cf ast ev evs hnot hs _ ih =>
    cases h2 with
    | done =>
      rename_i m2 c2 ast2 ev2 hret2 hs2
      obtain ⟨rfl, _⟩ := SailStep.unique hs hs2
      rw [hnot] at hret2
      cases hret2
    | step =>
      rename_i m2 c2 m2' c2' ast2 ev2 evs2 hnot2 hs2 hr2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := SailStep.unique hs hs2
      obtain ⟨rm, rc, revs⟩ := ih hr2
      exact ⟨rm, rc, congrArg (ev :: ·) revs⟩

/-! ## Environment Fixing & Contract Machine -/

def Placed (base : Addr) : Prop :=
  base.toNat % 2 = 0 ∧ 0x80000000 ≤ base.toNat ∧ base.toNat + 12 ≤ 0x100000000

def ImageLoaded (base : Addr) (bytes : ByteArray) (c : Lantern.Reference.Memory) : Prop :=
  ∀ j, j < 10 → c (base + BitVec.ofNat 64 j) = BitVec.ofNat 8 bytes[j]!.toNat

def ValidAllow (base : Addr) (allow : Addr → Bool) : Prop :=
  (∀ a, allow a = true → RAMWindow a 1) ∧
  (∀ j, j < 12 → allow (base + BitVec.ofNat 64 j) = true)

def HasImage (e : Env) (v : Variant) : Prop :=
  e.textBytes = 10 ∧
  e.entryOffset = 0 ∧
  ∃ allow : Addr → Bool,
    ValidAllow e.base allow ∧
    (e.board ↔ ScalarBoard e.sail) ∧
    (e.view ↔ RegistersAgree e.sail e.cpu ∧ RAMAgreesOn allow e.cpu.mem e.sail) ∧
    (e.placed ↔ Placed e.base) ∧
    (e.imageRead ↔ ImageLoaded e.base (presetBytes v.preset) e.cpu.mem) ∧
    e.canRead = (fun p n => (List.range n).all fun k => allow (p + BitVec.ofNat 64 k)) ∧
    e.canWrite = (fun p n => ((List.range n).all fun k => allow (p + BitVec.ofNat 64 k)) &&
      decide (∀ k, k < n → ¬Lantern.Reference.Within e.base.toNat e.textBytes (p + BitVec.ofNat 64 k))) ∧
    e.execRun = SailRun allow

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.RISCV64.Contract.machine spec argList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

/-! ## Helpers for Image Byte Decoding and Memory Updates -/

private theorem imageLoaded_halfword {base : Addr} {p : Preset} {c : Lantern.Reference.Memory}
    (himg : ImageLoaded base (presetBytes p) c) (off : Nat) (hoff : off + 1 < 10) :
    memRead16 c (base + BitVec.ofNat 64 off) =
      (BitVec.ofNat 8 (presetBytes p)[off + 1]!.toNat).append
        (BitVec.ofNat 8 (presetBytes p)[off]!.toNat) := by
  have h0 := himg off (by omega)
  have h1 := himg (off + 1) hoff
  have hadd : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc]; apply congrArg (base + ·); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [memRead16, memRead8, hadd, h0, h1]

private theorem decode_halfwords (p : Preset) (base : Addr) (c : Lantern.Reference.Memory)
    (himg : ImageLoaded base (presetBytes p) c) :
    memRead16 c (base + 0#64) = 0x6110#16 ∧
    memRead16 c (base + 2#64) = (if p = .mainnet then 0x8215#16 else 0x820d#16) ∧
    memRead16 c (base + 4#64) = 0xe190#16 ∧
    memRead16 c (base + 6#64) = 0x4501#16 ∧
    memRead16 c (base + 8#64) = 0x8082#16 := by
  have h0 := imageLoaded_halfword himg 0 (by decide)
  have h2 := imageLoaded_halfword himg 2 (by decide)
  have h4 := imageLoaded_halfword himg 4 (by decide)
  have h6 := imageLoaded_halfword himg 6 (by decide)
  have h8 := imageLoaded_halfword himg 8 (by decide)
  cases p <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first | rw [h0] | rw [h2] | rw [h4] | rw [h6] | rw [h8]
    rfl

private theorem read64_eq_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : a + 8 ≤ 2 ^ 64) :
    (memRead64 m (BitVec.ofNat 64 a)).toNat = u64At m a := by
  have hk : ∀ k < 8, BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have ha_lt : a < 2 ^ 64 := by omega
    have hk_lt : k < 2 ^ 64 := by omega
    have hak_lt : a + k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt hak_lt]
  have h1 : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := hk 1 (by decide)
  have h2 : BitVec.ofNat 64 a + 2#64 = BitVec.ofNat 64 (a + 2) := hk 2 (by decide)
  have h3 : BitVec.ofNat 64 a + 2#64 + 1#64 = BitVec.ofNat 64 (a + 3) := by
    rw [BitVec.add_assoc]; exact hk 3 (by decide)
  have h4 : BitVec.ofNat 64 a + 4#64 = BitVec.ofNat 64 (a + 4) := hk 4 (by decide)
  have h5 : BitVec.ofNat 64 a + 4#64 + 1#64 = BitVec.ofNat 64 (a + 5) := by
    rw [BitVec.add_assoc]; exact hk 5 (by decide)
  have h6 : BitVec.ofNat 64 a + 4#64 + 2#64 = BitVec.ofNat 64 (a + 6) := by
    rw [BitVec.add_assoc]; exact hk 6 (by decide)
  have h7 : BitVec.ofNat 64 a + 4#64 + 2#64 + 1#64 = BitVec.ofNat 64 (a + 7) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; exact hk 7 (by decide)
  simp only [memRead64, memRead32, memRead16, memRead8]
  rw [h7, h6, h5, h4, h3, h2, h1]
  simp only [append_toNat]
  simp only [u64At, readLE, byteAt, addr, UInt8.toNat]
  rw [show a + 1 + 1 = a + 2 from rfl,
      show a + 2 + 1 = a + 3 from rfl,
      show a + 3 + 1 = a + 4 from rfl,
      show a + 4 + 1 = a + 5 from rfl,
      show a + 5 + 1 = a + 6 from rfl,
      show a + 6 + 1 = a + 7 from rfl]
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl,
      show (2 : Nat) ^ 16 = 65536 from rfl,
      show (2 : Nat) ^ 8 = 256 from rfl]
  omega

private theorem memWrite64_read_other (m : Lantern.Reference.Memory) (a v q : Addr)
    (hdiff : ∀ k < 8, q ≠ a + BitVec.ofNat 64 k) :
    memWrite64 m a v q = m q := by
  have hk : ∀ (xs : List (Nat × BitVec 8)),
      (∀ p ∈ xs, q ≠ BitVec.ofNat 64 p.1) → writeByteList m xs q = m q := by
    intro xs hxs
    induction xs generalizing m with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨pa, pv⟩
      have hne : q ≠ BitVec.ofNat 64 pa := hxs (pa, pv) List.mem_cons_self
      rw [writeByteList, List.foldl_cons]
      have hm := ih (memWrite8 m (BitVec.ofNat 64 pa) pv) (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
      have hsame : memWrite8 m (BitVec.ofNat 64 pa) pv q = m q := by
        unfold memWrite8
        split
        · exact absurd ‹_› hne
        · rfl
      rw [← hsame]
      exact hm
  apply hk (storeBytes a v (n := 8))
  intro p hp
  rw [storeBytes, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have heq : BitVec.ofNat 64 (a.toNat + i.val) = a + BitVec.ofNat 64 i.val := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [heq]
  exact hdiff i.val i.isLt

private def Frame (m m' : Lantern.Reference.Memory) (w : Address → Prop) : Prop :=
  ∀ q, ¬w q → m' q = m q

private theorem memWrite64_frame (m : Lantern.Reference.Memory) (a : Nat) (v : Addr)
    (hfit : Fits a 8) :
    Frame m (memWrite64 m (BitVec.ofNat 64 a) v) (bytes a 8) := by
  unfold Fits at hfit
  intro q hnot
  apply memWrite64_read_other
  intro k hk heq
  apply hnot
  subst heq
  have ha_lt : a < 2 ^ 64 := by omega
  have hadd : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hadd]; omega, by rw [hadd]; omega⟩

private theorem memWrite8_step (acc : Lantern.Reference.Memory) (a i k : Nat) (w : BitVec 8)
    (hfit : a + 8 ≤ 2 ^ 64) (hi : i < 8) (hk : k < 8) :
    memWrite8 acc (BitVec.ofNat 64 (a + i)) w (addr (a + k)) =
      if k = i then w else acc (addr (a + k)) := by
  unfold memWrite8
  by_cases hki : k = i
  · subst hki; simp [addr]
  · have hne : addr (a + k) ≠ BitVec.ofNat 64 (a + i) := by
      intro heq
      have htn := congrArg BitVec.toNat heq
      simp only [addr, BitVec.toNat_ofNat] at htn
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      omega
    split
    · exact absurd ‹_› hne
    · (try rw [if_false_eq (eq_false hki)])
      rfl

private theorem memWrite64_read_byte (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (k : Nat) (hk : k < 8) :
    memWrite64 m (BitVec.ofNat 64 a) v (addr (a + k)) = v.extractLsb' (8 * k) 8 := by
  unfold Fits at hfit
  have ha_lt : a < 2 ^ 64 := by omega
  have ha_toNat : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha_lt
  unfold memWrite64 writeByteList storeBytes
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero, ha_toNat,
    List.foldl_cons, List.foldl_nil]
  rw [memWrite8_step _ a 7 k _ hfit (by decide) hk]
  rw [memWrite8_step _ a 6 k _ hfit (by decide) hk]
  rw [memWrite8_step _ a 5 k _ hfit (by decide) hk]
  rw [memWrite8_step _ a 4 k _ hfit (by decide) hk]
  rw [memWrite8_step _ a 3 k _ hfit (by decide) hk]
  rw [memWrite8_step _ a 2 k _ hfit (by decide) hk]
  rw [memWrite8_step _ a 1 k _ hfit (by decide) hk]
  rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl, memWrite8_step _ a 0 k _ hfit (by decide) hk]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem memWrite64_holdsU64 (m : Lantern.Reference.Memory) (a val : Nat)
    (hfit : Fits a 8) (hval : val < 2 ^ 64) :
    HoldsU64 (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) a val := by
  refine ⟨hval, ?_⟩
  have hv_toNat : (BitVec.ofNat 64 val).toNat = val := Nat.mod_eq_of_lt hval
  have hb (k : Nat) (hk : k < 8) :
      (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + k)).toNat = (val / 256 ^ k) % 256 := by
    rw [byteAt, UInt8.toNat, BitVec.toNat_ofFin]
    change (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val) (addr (a + k))).toNat = _
    rw [memWrite64_read_byte m a (BitVec.ofNat 64 val) hfit k hk,
      BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hv_toNat]
    have hpow : 2 ^ (8 * k) = 256 ^ k := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    rw [hpow, show (2 ^ 8 : Nat) = 256 by decide]
  have h0 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) a).toNat = val % 256 := by
    simpa using hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + 1 + 1)).toNat = (val / 256 ^ 2) % 256 := by
    rw [Nat.add_assoc]; exact hb 2 (by decide)
  have h3 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + 1 + 1 + 1)).toNat = (val / 256 ^ 3) % 256 := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hb 3 (by decide)
  have h4 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + 1 + 1 + 1 + 1)).toNat = (val / 256 ^ 4) % 256 := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact hb 4 (by decide)
  have h5 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + 1 + 1 + 1 + 1 + 1)).toNat = (val / 256 ^ 5) % 256 := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact hb 5 (by decide)
  have h6 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + 1 + 1 + 1 + 1 + 1 + 1)).toNat = (val / 256 ^ 6) % 256 := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact hb 6 (by decide)
  have h7 : (byteAt (memWrite64 m (BitVec.ofNat 64 a) (BitVec.ofNat 64 val)) (a + 1 + 1 + 1 + 1 + 1 + 1 + 1)).toNat = (val / 256 ^ 7) % 256 := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact hb 7 (by decide)
  simp only [u64At, readLE]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem ramWindow_of_bytes {base : Addr} {off n : Nat}
    (hplaced : Placed base) (hbound : off + n ≤ 12) :
    RAMWindow (base + BitVec.ofNat 64 off) n := by
  have hlo := hplaced.2.1; have hhi := hplaced.2.2
  have hadd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

private theorem pc_even_of_add {base : Addr} {off : Nat}
    (hplaced : Placed base) (hoff : off % 2 = 0) (hbound : off ≤ 12) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hlo := hplaced.2.1; have hhi := hplaced.2.2
  have hadd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hadd]
  have hb := hplaced.1
  omega

private theorem allow_window_of_perm {allow : Addr → Bool} {hwin_allow : ∀ a, allow a = true → RAMWindow a 1}
    {canRead : Addr → Nat → Bool}
    (hcr : canRead = fun p n => (List.range n).all fun k => allow (p + BitVec.ofNat 64 k))
    {addr : Nat} (hfit : Fits addr 8) (hperm : ∀ p, bytes addr 8 p → canRead p 1 = true) :
    (∀ k < 8, allow (BitVec.ofNat 64 addr + BitVec.ofNat 64 k) = true) ∧
    RAMWindow (BitVec.ofNat 64 addr) 8 := by
  unfold Fits at hfit
  have hk_allow : ∀ k < 8, allow (BitVec.ofNat 64 addr + BitVec.ofNat 64 k) = true := by
    intro k hk
    have hp : bytes addr 8 (BitVec.ofNat 64 addr + BitVec.ofNat 64 k) := by
      have ha_lt : addr < 2 ^ 64 := by omega
      have hadd : (BitVec.ofNat 64 addr + BitVec.ofNat 64 k).toNat = addr + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨by rw [hadd]; omega, by rw [hadd]; omega⟩
    have hc := hperm _ hp
    rw [hcr] at hc
    simpa [List.range_succ] using hc
  refine ⟨hk_allow, ?_⟩
  have h0 := hwin_allow _ (hk_allow 0 (by decide))
  have h7 := hwin_allow _ (hk_allow 7 (by decide))
  have hadd0 : (BitVec.ofNat 64 addr + BitVec.ofNat 64 0).toNat = addr := by
    rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hadd7 : (BitVec.ofNat 64 addr + BitVec.ofNat 64 7).toNat = addr + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold RAMWindow at h0 h7 ⊢
  rw [hadd0] at h0
  rw [hadd7] at h7
  have hnat : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
  constructor <;> (have h0l := h0.1; have h7h := h7.2; omega)

private theorem lp64d_ne_12 {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 0#5 ∧ BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 12#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

/-! ## Concrete 5-Step Execution of `lantern_compute_epoch_at_slot` -/

private theorem exec_compute_epoch_at_slot (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (hadm : machine.admissible e m0 a) (hentry_spec : spec.entry m0 a) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      machine.returned e f ∧
      f.cpu.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
      (∀ p, f.cpu.mem p =
        memWrite64 m0 (BitVec.ofNat 64 a.out)
          (BitVec.ofNat 64 (ref a.preset (u64At m0 a.slot))) p) ∧
      evs = [
        { pc := e.base + 0#64, sp := e.cpu.reg 2,
          accesses := [{ write := false, address := BitVec.ofNat 64 a.slot, bytes := 8 }], target := none },
        { pc := e.base + 2#64, sp := e.cpu.reg 2, accesses := [], target := none },
        { pc := e.base + 4#64, sp := e.cpu.reg 2,
          accesses := [{ write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }], target := none },
        { pc := e.base + 6#64, sp := e.cpu.reg 2, accesses := [], target := none },
        { pc := e.base + 8#64, sp := e.cpu.reg 2, accesses := [], target := none }
      ] := by
  rcases hadm with ⟨⟨⟨v, _, hv⟩, hadm⟩, ⟨vp, _, hvp_eq, hvp⟩⟩
  rcases hentry_spec with ⟨hslot_mod, hout_mod, hslot_fit, hout_fit, _hapart⟩
  obtain ⟨htext, hentry, allow, ⟨hwin_allow, hallow_img⟩, hboard_eq, hview_eq, hplaced_eq, himg_eq, hcr, _hcw, hexec⟩ := hv
  obtain ⟨_, _, _, _, _, _, _, himgp_eq, _, _, _⟩ := hvp
  have hboard0 : ScalarBoard e.sail := hboard_eq.mp hadm.board
  have hview0 := hview_eq.mp hadm.view
  have hregs0 : RegistersAgree e.sail e.cpu := hview0.1
  have hagree0 : RAMAgreesOn allow e.cpu.mem e.sail := hview0.2
  have hplaced : Placed e.base := hplaced_eq.mp hadm.placed
  have himg0 : ImageLoaded e.base (presetBytes a.preset) e.cpu.mem := by
    rw [← hvp_eq]
    exact himgp_eq.mp hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + 0#64 := by
    simpa [hentry] using hadm.pc
  have hlen_arg : (argList a).length = 2 := rfl
  have ha0_0 : e.cpu.reg 10#5 = BitVec.ofNat 64 a.slot := by
    simpa [argList] using hadm.argRegs 0 (by rw [hlen_arg]; decide)
  have ha1_0 : e.cpu.reg 11#5 = BitVec.ofNat 64 a.out := by
    simpa [argList] using hadm.argRegs 1 (by rw [hlen_arg]; decide)
  have hslot_win := allow_window_of_perm (hwin_allow := hwin_allow) hcr hslot_fit hadm.readPerm
  have hout_win := allow_window_of_perm (hwin_allow := hwin_allow) hcr hout_fit
    (fun p hp => (hadm.writePerm p hp).1)
  have hslot_fit' : a.slot + 8 ≤ 2 ^ 64 := hslot_fit
  have hout_fit' : a.out + 8 ≤ 2 ^ 64 := hout_fit
  have hslot_align : (BitVec.ofNat 64 a.slot).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.slot < 2 ^ 64 by omega)]; exact hslot_mod
  have hout_align : (BitVec.ofNat 64 a.out).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.out < 2 ^ 64 by omega)]; exact hout_mod
  have hallow_off (off : Nat) (hoff : off + 4 ≤ 12) :
      ∀ k < 4, allow ((e.base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) = true := by
    intro k hk
    rw [BitVec.add_assoc]
    have hsum : BitVec.ofNat 64 off + BitVec.ofNat 64 k = BitVec.ofNat 64 (off + k) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hsum]
    exact hallow_img (off + k) (by omega)
  have ⟨hw0, hw2, _hw4, _hw6, _hw8⟩ := decode_halfwords a.preset e.base e.cpu.mem himg0
  -- Step 0: c.ld a2, 0(a0) at base + 0
  let ast0 : instruction := .Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))
  let m0_next := setNextPC e.sail (e.cpu.pc + 2#64)
  have hregs0_next : RegistersAgree m0_next e.cpu := hregs0.next _
  have hboard0_next : ScalarBoard m0_next := hboard0.setNextPC _
  have hagree0_next : RAMAgreesOn allow e.cpu.mem m0_next := by
    intro p hp; simpa [m0_next, setNextPC] using hagree0 p hp
  have hslot_win_m0 : RAMWindow (e.cpu.reg 10#5) 8 := by rw [ha0_0]; exact hslot_win.2
  have hslot_align_m0 : (e.cpu.reg 10#5).toNat % 8 = 0 := by rw [ha0_0]; exact hslot_align
  have hslot_allow_m0 : ∀ k < 8, allow (e.cpu.reg 10#5 + BitVec.ofNat 64 k) = true := by
    rw [ha0_0]; exact hslot_win.1
  have hexp0 : (executeSupported ast0).run m0_next =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8)))) m0_next := rfl
  have hld0 := execute_LD_RAM allow m0_next e.cpu 10#5 12#5 hboard0_next hregs0_next hagree0_next
    hslot_win_m0 hslot_align_m0 hslot_allow_m0
  let m1_body := writeGpr m0_next 12#5 (memRead64 e.cpu.mem (e.cpu.reg 10#5))
  have hm1_nextpc : m1_body.regs.get? .nextPC = some (e.cpu.pc + 2#64) :=
    (get_insert_other m0_next _ _ _ (gpr_ne_nextPC 12#5)).trans Std.ExtDHashMap.get?_insert_self
  have hretire0 : (retireScalar 2 ast0).run e.sail = .ok true (setPC m1_body (e.cpu.pc + 2#64)) :=
    run_retireScalar_expanded e.sail m1_body e.cpu hregs0 2 ast0
      (.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8)))
      (e.cpu.pc + 2#64) hexp0 hld0 hm1_nextpc
  let m1 := setPC m1_body (e.cpu.pc + 2#64)
  have hstep0 : stepScalar.run e.sail = .ok (some ast0) m1 := by
    apply stepScalar_rvc allow e.cpu.mem e.sail m1 e.cpu hregs0.pc
      (by rw [hpc0]; exact pc_even_of_add hplaced (by decide) (by decide))
      hboard0 hagree0 (by rw [hpc0]; exact ramWindow_of_bytes hplaced (by decide))
      (by rw [hpc0]; exact hallow_off 0 (by decide)) 0x6110#16 (by rw [hpc0]; exact hw0) rfl
      ast0 (dec_ld e.sail hboard0.misa) hretire0
  let c1 : CPU := stepCPU ast0 e.cpu
  have hc1_def : c1 = { (cpuPut e.cpu 12#5 (memRead64 e.cpu.mem (e.cpu.reg 10#5))) with pc := e.cpu.pc + 2#64 } := by
    simp [c1, stepCPU, ast0, cregReg, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hregs1 : RegistersAgree m1 c1 := by
    rw [hc1_def]; exact (hregs0_next.put 12#5 _).setPC _
  have hboard1 : ScalarBoard m1 := (hboard0_next.writeGpr 12#5 _).setPC _
  have hagree1 : RAMAgreesOn allow c1.mem m1 := by
    rw [hc1_def, cpu_with_pc_mem, mem_put]
    exact ramAgreesOn_setReg _ _ hagree0_next
  have hsail0 : SailStep allow e.sail e.cpu ast0 m1 c1 (mkEv ast0 e.cpu) :=
    ⟨hstep0, hregs1, hagree1, hboard1, rfl, rfl⟩
  have hpc1 : c1.pc = e.base + 2#64 := by
    rw [hc1_def]; dsimp only; rw [hpc0, BitVec.add_assoc]; rfl
  have hc1_mem : c1.mem = e.cpu.mem := by rw [hc1_def, cpu_with_pc_mem, mem_put]
  have hc1_a1 : c1.reg 11#5 = BitVec.ofNat 64 a.out := by
    rw [hc1_def, cpu_with_pc_reg, reg_put]; simp; exact ha1_0
  have hc1_a2 : c1.reg 12#5 = memRead64 m0 (BitVec.ofNat 64 a.slot) := by
    rw [hc1_def, cpu_with_pc_reg, reg_put]
    simp only [show (12#5 : Reg) ≠ 0#5 by decide, ↓reduceIte]
    rw [ha0_0, show e.cpu.mem = m0 from funext hadm.memory]
  have hc1_pres : ∀ r ∈ lp64dPreservedRegs, c1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hr0, _, hr12⟩ := lp64d_ne_12 hr
    rw [hc1_def, cpu_with_pc_reg, reg_put,
      if_false_eq (eq_false hr0), if_false_eq (eq_false hr12)]
  have hc1_sp : c1.reg 2#5 = e.cpu.reg 2#5 := hc1_pres 2 (by simp [lp64dPreservedRegs])
  -- Step 1: c.srli a2, log2 at base + 2
  let shamt : BitVec 6 := if a.preset = .mainnet then 5#6 else 3#6
  let hw1 : BitVec 16 := if a.preset = .mainnet then 0x8215#16 else 0x820d#16
  let ast1 : instruction := .Make_instruction_C (.C_SRLI (shamt, ⟨4#3⟩))
  let m1_next := setNextPC m1 (c1.pc + 2#64)
  have hregs1_next : RegistersAgree m1_next c1 := hregs1.next _
  have hboard1_next : ScalarBoard m1_next := hboard1.setNextPC _
  have hdec1 : (encdec_compressed_backwards hw1).run m1 = .ok ast1 m1 := by
    cases hp : a.preset <;> simp [hw1, ast1, shamt, hp]
    · exact dec_srli_5 m1 hboard1.misa
    · exact dec_srli_3 m1 hboard1.misa
  have hrvc1 : isRVC hw1 = true := by
    cases hp : a.preset <;> simp [hw1, hp] <;> rfl
  have hexp1 : (executeSupported ast1).run m1_next =
      .ok (.ExecuteAs (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx 12#5, .Regidx 12#5, .SRLI)))) m1_next := rfl
  have hsrli1 := run_SRLI m1_next c1 hregs1_next 12#5 12#5 shamt
  let m2_body := writeGpr m1_next 12#5 (c1.reg 12#5 >>> shamt.toNat)
  have hm2_nextpc : m2_body.regs.get? .nextPC = some (c1.pc + 2#64) :=
    (get_insert_other m1_next _ _ _ (gpr_ne_nextPC 12#5)).trans Std.ExtDHashMap.get?_insert_self
  have hretire1 : (retireScalar 2 ast1).run m1 = .ok true (setPC m2_body (c1.pc + 2#64)) :=
    run_retireScalar_expanded m1 m2_body c1 hregs1 2 ast1
      (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx 12#5, .Regidx 12#5, .SRLI)))
      (c1.pc + 2#64) hexp1 hsrli1 hm2_nextpc
  let m2 := setPC m2_body (c1.pc + 2#64)
  have hstep1 : stepScalar.run m1 = .ok (some ast1) m2 := by
    apply stepScalar_rvc allow c1.mem m1 m2 c1 hregs1.pc
      (by rw [hpc1]; exact pc_even_of_add hplaced (by decide) (by decide))
      hboard1 hagree1 (by rw [hpc1]; exact ramWindow_of_bytes hplaced (by decide))
      (by rw [hpc1]; exact hallow_off 2 (by decide)) hw1
      (by rw [hc1_mem, hpc1]; exact hw2) hrvc1 ast1 hdec1 hretire1
  let c2 : CPU := stepCPU ast1 c1
  have hc2_def : c2 = { (cpuPut c1 12#5 (c1.reg 12#5 >>> shamt.toNat)) with pc := c1.pc + 2#64 } := by
    simp [c2, stepCPU, ast1, cregReg, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hregs2 : RegistersAgree m2 c2 := by
    rw [hc2_def]; exact (hregs1_next.put 12#5 _).setPC _
  have hboard2 : ScalarBoard m2 := (hboard1_next.writeGpr 12#5 _).setPC _
  have hagree2 : RAMAgreesOn allow c2.mem m2 := by
    rw [hc2_def, cpu_with_pc_mem, mem_put]
    exact ramAgreesOn_setReg _ _ hagree1
  have hsail1 : SailStep allow m1 c1 ast1 m2 c2 (mkEv ast1 c1) :=
    ⟨hstep1, hregs2, hagree2, hboard2, rfl, rfl⟩
  have hpc2 : c2.pc = e.base + 4#64 := by
    rw [hc2_def]; dsimp only; rw [hpc1, BitVec.add_assoc]; rfl
  have hc2_mem : c2.mem = m0 := by
    rw [hc2_def, cpu_with_pc_mem, mem_put, hc1_mem]; funext p; exact hadm.memory p
  have hc2_a1 : c2.reg 11#5 = BitVec.ofNat 64 a.out := by
    rw [hc2_def, cpu_with_pc_reg, reg_put]; simp; exact hc1_a1
  have hc2_a2 : c2.reg 12#5 = BitVec.ofNat 64 (ref a.preset (u64At m0 a.slot)) := by
    rw [hc2_def, cpu_with_pc_reg, reg_put,
      if_false_eq (show ((12#5 : Reg) = 0#5) = False by decide),
      if_true_eq (eq_true rfl), hc1_a2]
    have hsh_eq : shamt.toNat = log2SlotsPerEpoch a.preset := by
      cases hp : a.preset <;> simp [shamt, hp] <;> rfl
    rw [hsh_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      read64_eq_u64At m0 a.slot hslot_fit', ← Nat.shiftRight_eq_div_pow,
      ← ref_eq_shift a.preset _ (u64At_lt m0 a.slot),
      Nat.mod_eq_of_lt (ref_lt a.preset _ (u64At_lt m0 a.slot))]
  have hc2_pres : ∀ r ∈ lp64dPreservedRegs, c2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hr0, _, hr12⟩ := lp64d_ne_12 hr
    rw [hc2_def, cpu_with_pc_reg, reg_put,
      if_false_eq (eq_false hr0), if_false_eq (eq_false hr12)]
    exact hc1_pres r hr
  have hc2_sp : c2.reg 2#5 = e.cpu.reg 2#5 := hc2_pres 2 (by simp [lp64dPreservedRegs])
  -- Step 2: c.sd a2, 0(a1) at base + 4
  let ast2 : instruction := .Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨4#3⟩))
  let m2_next := setNextPC m2 (c2.pc + 2#64)
  have hregs2_next : RegistersAgree m2_next c2 := hregs2.next _
  have hboard2_next : ScalarBoard m2_next := hboard2.setNextPC _
  have hout_win_c2 : RAMWindow (c2.reg 11#5) 8 := by rw [hc2_a1]; exact hout_win.2
  have hout_align_c2 : (c2.reg 11#5).toNat % 8 = 0 := by rw [hc2_a1]; exact hout_align
  have hexp2 : (executeSupported ast2).run m2_next =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))) m2_next := rfl
  have hsd2 := execute_SD_RAM m2_next c2 11#5 12#5 hboard2_next hregs2_next hout_win_c2 hout_align_c2
  let m3_body := putByteList m2_next (storeBytes (c2.reg 11#5) (n := 8) (c2.reg 12#5))
  have hm3_nextpc : m3_body.regs.get? .nextPC = some (c2.pc + 2#64) := by
    simp only [m3_body, putByteList_regs]
    exact Std.ExtDHashMap.get?_insert_self
  have hretire2 : (retireScalar 2 ast2).run m2 = .ok true (setPC m3_body (c2.pc + 2#64)) :=
    run_retireScalar_expanded m2 m3_body c2 hregs2 2 ast2
      (.Make_instruction_S (.STORE (0#12, .Regidx 12#5, .Regidx 11#5, 8)))
      (c2.pc + 2#64) hexp2 hsd2 hm3_nextpc
  let m3 := setPC m3_body (c2.pc + 2#64)
  have hstep2 : stepScalar.run m2 = .ok (some ast2) m3 := by
    have himg2 : ImageLoaded e.base (presetBytes a.preset) c2.mem := by
      intro j hj; rw [hc2_mem, ← hadm.memory]; exact himg0 j hj
    have ⟨_, _, hw4_2, _, _⟩ := decode_halfwords a.preset e.base c2.mem himg2
    apply stepScalar_rvc allow c2.mem m2 m3 c2 hregs2.pc
      (by rw [hpc2]; exact pc_even_of_add hplaced (by decide) (by decide))
      hboard2 hagree2 (by rw [hpc2]; exact ramWindow_of_bytes hplaced (by decide))
      (by rw [hpc2]; exact hallow_off 4 (by decide)) 0xe190#16 (by rw [hpc2]; exact hw4_2) rfl
      ast2 (dec_sd m2 hboard2.misa) hretire2
  let c3 : CPU := stepCPU ast2 c2
  have hc3_def : c3 = { c2 with pc := c2.pc + 2#64, mem := memWrite64 c2.mem (c2.reg 11#5) (c2.reg 12#5) } := by
    simp [c3, stepCPU, ast2, cregReg, creg2reg_idx, zero_extend, Sail.BitVec.zeroExtend]
  have hregs3 : RegistersAgree m3 c3 := by
    rw [hc3_def]
    have hregs3_body : RegistersAgree m3_body c2 := by
      constructor
      · simp only [m3_body, putByteList_regs]; exact hregs2_next.pc
      · intro r; simp only [readGpr, m3_body, putByteList_regs]; exact hregs2_next.gprs r
    exact registersAgree_with_mem _ (hregs3_body.setPC (c2.pc + 2#64))
  have hboard3 : ScalarBoard m3 := (hboard2_next.putByteList _).setPC _
  have hagree3 : RAMAgreesOn allow c3.mem m3 := by
    rw [hc3_def]
    have hagree2_next : RAMAgreesOn allow c2.mem m2_next := by
      intro p hp; simpa [m2_next, setNextPC] using hagree2 p hp
    have hfit_c2 : (c2.reg 11#5).toNat + 8 ≤ 2 ^ 64 := by
      have hle := hout_win_c2.2; omega
    exact ramAgreesOn_setReg _ _ (storeBytes_agrees allow c2.mem m2_next (c2.reg 11#5) 8 (c2.reg 12#5) hagree2_next hfit_c2)
  have hsail2 : SailStep allow m2 c2 ast2 m3 c3 (mkEv ast2 c2) :=
    ⟨hstep2, hregs3, hagree3, hboard3, rfl, rfl⟩
  have hpc3 : c3.pc = e.base + 6#64 := by
    rw [hc3_def]; dsimp only; rw [hpc2, BitVec.add_assoc]; rfl
  have hc3_mem_eq : c3.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref a.preset (u64At m0 a.slot))) := by
    rw [hc3_def, hc2_mem, hc2_a1, hc2_a2]
  have himg3 : ImageLoaded e.base (presetBytes a.preset) c3.mem := by
    intro j hj
    rw [hc3_mem_eq]
    have hnot : ∀ k < 8, e.base + BitVec.ofNat 64 j ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 k := by
      intro k hk heq
      have him_q : image e (e.base + BitVec.ofNat 64 j) := by
        unfold image Within
        rw [htext]
        have hwinj := hplaced.2.1; have hhi := hplaced.2.2
        have hadd : (e.base + BitVec.ofNat 64 j).toNat = e.base.toNat + j := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hadd]; omega
      have hwr_q : spec.writable m0 a (e.base + BitVec.ofNat 64 j) := by
        rw [heq]
        have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
        have hadd : (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k).toNat = a.out + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨by rw [hadd]; omega, by rw [hadd]; omega⟩
      exact hadm.dataApart _ hwr_q him_q
    rw [memWrite64_read_other _ _ _ _ hnot, ← hadm.memory]
    exact himg0 j hj
  have hc3_pres : ∀ r ∈ lp64dPreservedRegs, c3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hc3_def, cpu_with_pc_mem_reg]; exact hc2_pres r hr
  have hc3_sp : c3.reg 2#5 = e.cpu.reg 2#5 := hc3_pres 2 (by simp [lp64dPreservedRegs])
  -- Step 3: c.li a0, 0 at base + 6
  let ast3 : instruction := .Make_instruction_C (.C_LI (0#6, ⟨10#5⟩))
  let m3_next := setNextPC m3 (c3.pc + 2#64)
  have hregs3_next : RegistersAgree m3_next c3 := hregs3.next _
  have hboard3_next : ScalarBoard m3_next := hboard3.setNextPC _
  have hexp3 : (executeSupported ast3).run m3_next =
      .ok (.ExecuteAs (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI)))) m3_next := rfl
  have had3 : (execute_ITYPE 0#12 zreg (.Regidx 10#5) .ADDI).run m3_next =
      .ok (.Retire_Success ()) (writeGpr m3_next 10#5 0#64) := by
    simpa [zreg, CPU.reg, zero_extend, Sail.BitVec.zeroExtend] using run_ADDI m3_next c3 hregs3_next 10#5 0#5 0#12
  let m4_body := writeGpr m3_next 10#5 0#64
  have hm4_nextpc : m4_body.regs.get? .nextPC = some (c3.pc + 2#64) :=
    (get_insert_other m3_next _ _ _ (gpr_ne_nextPC 10#5)).trans Std.ExtDHashMap.get?_insert_self
  have hretire3 : (retireScalar 2 ast3).run m3 = .ok true (setPC m4_body (c3.pc + 2#64)) :=
    run_retireScalar_expanded m3 m4_body c3 hregs3 2 ast3
      (.Make_instruction_I (.ITYPE (0#12, zreg, .Regidx 10#5, .ADDI)))
      (c3.pc + 2#64) hexp3 had3 hm4_nextpc
  let m4 := setPC m4_body (c3.pc + 2#64)
  have hstep3 : stepScalar.run m3 = .ok (some ast3) m4 := by
    have ⟨_, _, _, hw6_3, _⟩ := decode_halfwords a.preset e.base c3.mem himg3
    apply stepScalar_rvc allow c3.mem m3 m4 c3 hregs3.pc
      (by rw [hpc3]; exact pc_even_of_add hplaced (by decide) (by decide))
      hboard3 hagree3 (by rw [hpc3]; exact ramWindow_of_bytes hplaced (by decide))
      (by rw [hpc3]; exact hallow_off 6 (by decide)) 0x4501#16 (by rw [hpc3]; exact hw6_3) rfl
      ast3 (dec_li m3 hboard3.misa) hretire3
  let c4 : CPU := stepCPU ast3 c3
  have hc4_def : c4 = { (cpuPut c3 10#5 0#64) with pc := c3.pc + 2#64 } := by
    simp [c4, stepCPU, ast3]
  have hregs4 : RegistersAgree m4 c4 := by
    rw [hc4_def]; exact (hregs3_next.put 10#5 _).setPC _
  have hboard4 : ScalarBoard m4 := (hboard3_next.writeGpr 10#5 _).setPC _
  have hagree4 : RAMAgreesOn allow c4.mem m4 := by
    rw [hc4_def, cpu_with_pc_mem, mem_put]
    exact ramAgreesOn_setReg _ _ hagree3
  have hsail3 : SailStep allow m3 c3 ast3 m4 c4 (mkEv ast3 c3) :=
    ⟨hstep3, hregs4, hagree4, hboard4, rfl, rfl⟩
  have hpc4 : c4.pc = e.base + 8#64 := by
    rw [hc4_def]; dsimp only; rw [hpc3, BitVec.add_assoc]; rfl
  have hc4_mem : c4.mem = c3.mem := by rw [hc4_def, mem_put]
  have hc4_a0 : c4.reg 10#5 = 0#64 := by
    rw [hc4_def, cpu_with_pc_reg, reg_put]; simp
  have hc4_pres : ∀ r ∈ lp64dPreservedRegs, c4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨hr0, hr10, _⟩ := lp64d_ne_12 hr
    rw [hc4_def, cpu_with_pc_reg, reg_put,
      if_false_eq (eq_false hr0), if_false_eq (eq_false hr10)]
    exact hc3_pres r hr
  have hc4_sp : c4.reg 2#5 = e.cpu.reg 2#5 := hc4_pres 2 (by simp [lp64dPreservedRegs])
  have hc4_ra : c4.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hc4_def, cpu_with_pc_reg, reg_put,
      if_false_eq (show ((1#5 : Reg) = 0#5) = False by decide),
      if_false_eq (show ((1#5 : Reg) = 10#5) = False by decide)]
    rw [hc3_def, cpu_with_pc_mem_reg, hc2_def, cpu_with_pc_reg, reg_put,
      if_false_eq (show ((1#5 : Reg) = 0#5) = False by decide),
      if_false_eq (show ((1#5 : Reg) = 12#5) = False by decide)]
    rw [hc1_def, cpu_with_pc_reg, reg_put,
      if_false_eq (show ((1#5 : Reg) = 0#5) = False by decide),
      if_false_eq (show ((1#5 : Reg) = 12#5) = False by decide)]
  -- Step 4: c.jr ra at base + 8
  let ast4 : instruction := .Make_instruction_C (.C_JR ⟨1#5⟩)
  let m4_next := setNextPC m4 (c4.pc + 2#64)
  have hregs4_next : RegistersAgree m4_next c4 := hregs4.next _
  have hboard4_next : ScalarBoard m4_next := hboard4.setNextPC _
  have hexp4 : (executeSupported ast4).run m4_next =
      .ok (.ExecuteAs (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg)))) m4_next := rfl
  have hm4_next_link : m4_next.regs.get? .nextPC = some (c4.pc + 2#64) :=
    Std.ExtDHashMap.get?_insert_self
  have hjalr4 : (execute_JALR 0#12 (.Regidx 1#5) zreg).run m4_next =
      .ok (.Retire_Success ()) (setNextPC m4_next ((c4.reg 1#5 + (0#12).signExtend 64) &&& ~~~(1 : Addr))) := by
    have hz : zreg = .Regidx 0#5 := rfl
    rw [hz]
    simpa [writeGpr] using run_JALR m4_next c4 hregs4_next hboard4_next 1#5 0#5 0#12 _ hm4_next_link
  have htarget4 : (c4.reg 1#5 + (0#12).signExtend 64) &&& ~~~(1 : Addr) = e.cpu.reg 1#5 := by
    have hse : (0#12).signExtend 64 = 0#64 := rfl
    rw [hse, BitVec.add_zero, hc4_ra]
    have hra : (e.cpu.reg 1#5).toNat % 2 = 0 := hadm.raEven
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    cases i with
    | zero =>
      have hz : (e.cpu.reg 1#5).getLsbD 0 = false := by
        change Nat.testBit (e.cpu.reg 1#5).toNat 0 = false
        rw [Nat.testBit_zero]
        simp [hra]
      rw [hz]; rfl
    | succ k =>
      have h1 : (1 : Addr).getLsbD (k + 1) = false := by
        change Nat.testBit (BitVec.toNat (1 : Addr)) (k + 1) = false
        rw [show BitVec.toNat (1 : Addr) = 1 from rfl, Nat.testBit_succ]
        simp
      rw [h1, Bool.not_false, Bool.and_true, decide_eq_true hi, Bool.and_true]
  rw [htarget4] at hjalr4
  let m5_body := setNextPC m4_next (e.cpu.reg 1#5)
  have hm5_nextpc : m5_body.regs.get? .nextPC = some (e.cpu.reg 1#5) :=
    Std.ExtDHashMap.get?_insert_self
  have hretire4 : (retireScalar 2 ast4).run m4 = .ok true (setPC m5_body (e.cpu.reg 1#5)) :=
    run_retireScalar_expanded m4 m5_body c4 hregs4 2 ast4
      (.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg)))
      (e.cpu.reg 1#5) hexp4 hjalr4 hm5_nextpc
  let m5 := setPC m5_body (e.cpu.reg 1#5)
  have hstep4 : stepScalar.run m4 = .ok (some ast4) m5 := by
    have himg4 : ImageLoaded e.base (presetBytes a.preset) c4.mem := by rw [hc4_mem]; exact himg3
    have ⟨_, _, _, _, hw8_4⟩ := decode_halfwords a.preset e.base c4.mem himg4
    apply stepScalar_rvc allow c4.mem m4 m5 c4 hregs4.pc
      (by rw [hpc4]; exact pc_even_of_add hplaced (by decide) (by decide))
      hboard4 hagree4 (by rw [hpc4]; exact ramWindow_of_bytes hplaced (by decide))
      (by rw [hpc4]; exact hallow_off 8 (by decide)) 0x8082#16 (by rw [hpc4]; exact hw8_4) rfl
      ast4 (dec_jr m4 hboard4.misa) hretire4
  let c5 : CPU := stepCPU ast4 c4
  have hc5_def : c5 = { c4 with pc := e.cpu.reg 1#5 } := by
    simp [c5, stepCPU, ast4]
    have hand : c4.reg 1#5 &&& ~~~(1 : Addr) = e.cpu.reg 1#5 := by
      have hse : (0#12).signExtend 64 = 0#64 := rfl
      rw [hse, BitVec.add_zero] at htarget4
      exact htarget4
    exact hand
  have hregs5 : RegistersAgree m5 c5 := by
    rw [hc5_def]; exact (hregs4_next.next _).setPC _
  have hboard5 : ScalarBoard m5 := (hboard4_next.setNextPC _).setPC _
  have hagree5 : RAMAgreesOn allow c5.mem m5 := by
    rw [hc5_def, cpu_with_pc_mem]
    exact ramAgreesOn_setReg _ _ (ramAgreesOn_setReg _ _ (ramAgreesOn_setReg _ _ hagree4))
  have hsail4 : SailStep allow m4 c4 ast4 m5 c5 (mkEv ast4 c4) :=
    ⟨hstep4, hregs5, hagree5, hboard5, rfl, rfl⟩
  have hrun : SailRun allow e.sail e.cpu m5 c5
      [mkEv ast0 e.cpu, mkEv ast1 c1, mkEv ast2 c2, mkEv ast3 c3, mkEv ast4 c4] :=
    .step _ _ _ _ _ _ _ _ _ rfl hsail0
      (.step _ _ _ _ _ _ _ _ _ rfl hsail1
        (.step _ _ _ _ _ _ _ _ _ rfl hsail2
          (.step _ _ _ _ _ _ _ _ _ rfl hsail3
            (.done _ _ _ _ _ _ rfl hsail4))))
  let f : Final := ⟨m5, c5⟩
  have hret_f : machine.returned e f := by
    refine ⟨?_, ?_⟩
    · dsimp only [f]; rw [hc5_def]; rfl
    · intro r hr; dsimp only [f]; rw [hc5_def, cpu_with_pc_reg]; exact hc4_pres r hr
  have hf_a0 : f.cpu.reg 10 = BitVec.ofNat 64 Status.OK.toNat := by
    dsimp only [f]; rw [hc5_def, cpu_with_pc_reg]; exact hc4_a0
  have hf_mem : ∀ p, f.cpu.mem p = memWrite64 m0 (BitVec.ofNat 64 a.out)
      (BitVec.ofNat 64 (ref a.preset (u64At m0 a.slot))) p := by
    intro p; dsimp only [f]; rw [hc5_def, cpu_with_pc_mem, hc4_mem, hc3_mem_eq]
  have hevs : [mkEv ast0 e.cpu, mkEv ast1 c1, mkEv ast2 c2, mkEv ast3 c3, mkEv ast4 c4] = [
        { pc := e.base + 0#64, sp := e.cpu.reg 2,
          accesses := [{ write := false, address := BitVec.ofNat 64 a.slot, bytes := 8 }], target := none },
        { pc := e.base + 2#64, sp := e.cpu.reg 2, accesses := [], target := none },
        { pc := e.base + 4#64, sp := e.cpu.reg 2,
          accesses := [{ write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }], target := none },
        { pc := e.base + 6#64, sp := e.cpu.reg 2, accesses := [], target := none },
        { pc := e.base + 8#64, sp := e.cpu.reg 2, accesses := [], target := none }
      ] := by
    simp [mkEv, ast0, ast1, ast2, ast3, ast4, dataAccesses, callTarget, cregReg, creg2reg_idx,
      zero_extend, Sail.BitVec.zeroExtend, hpc0, hpc1, hpc2, hpc3, hpc4,
      ha0_0, hc1_sp, hc2_sp, hc3_sp, hc4_sp, hc2_a1]
  refine ⟨f, _, ?_, hret_f, hf_a0, hf_mem, hevs⟩
  rw [hexec]; exact hrun

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m0 a hentry hadm
  obtain ⟨f0, evs0, hexec0, hret0, hstatus0, hmem0, hevs0⟩ :=
    exec_compute_epoch_at_slot e m0 a hadm hentry
  have hallow : ∃ allow : Addr → Bool, e.execRun = SailRun allow := by
    rcases hadm with ⟨⟨⟨_, _, _, _, allow, _, _, _, _, _, _, _, hexec⟩, _⟩, _⟩
    exact ⟨allow, hexec⟩
  obtain ⟨allow, hexec_eq⟩ := hallow
  have hfit_out : Fits a.out 8 := hentry.2.2.2.1
  have hfit_slot : Fits a.slot 8 := hentry.2.2.1
  have hslot_lt : a.slot + 8 ≤ 2 ^ 64 := hfit_slot
  have hout_lt : a.out + 8 ≤ 2 ^ 64 := hfit_out
  have hresult0 : spec.result m0 a Status.OK f0.cpu.mem := by
    refine ⟨rfl, ?_⟩
    have hmem_fn : f0.cpu.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref a.preset (u64At m0 a.slot))) :=
      funext hmem0
    rw [hmem_fn]
    exact memWrite64_holdsU64 m0 a.out _ hfit_out (ref_lt a.preset _ (u64At_lt m0 a.slot))
  have hframe0 : Frame m0 f0.cpu.mem (spec.writable m0 a) := by
    intro q hq
    rw [hmem0 q]
    exact memWrite64_frame m0 a.out _ hfit_out q hq
  refine ⟨⟨f0, project e f0.cpu evs0, ⟨evs0, hexec0, rfl⟩⟩, ?_⟩
  intro f run ⟨evs, hexec_f, hrun_eq⟩
  subst hrun_eq
  have hexec0_s : SailRun allow e.sail e.cpu f0.sail f0.cpu evs0 := hexec_eq ▸ hexec0
  have hexec_f_s : SailRun allow e.sail e.cpu f.sail f.cpu evs := hexec_eq ▸ hexec_f
  obtain ⟨_, hc_eq, hevs_eq⟩ := SailRun.unique hexec_f_s hexec0_s
  have hf_cpu : f.cpu = f0.cpu := hc_eq
  rw [hevs_eq]
  have hreads : ∀ p ∈ (project e f.cpu evs0).reads,
      spec.readable m0 a p ∨ spec.writable m0 a p ∨ spec.resourceFootprint m0 a p := by
    intro p hp
    left
    dsimp only [project, dataBytes] at hp
    rw [hevs0] at hp
    change p ∈ (DataAccess.addresses { write := false, address := BitVec.ofNat 64 a.slot, bytes := 8 }).filter _ at hp
    have hp' := (List.mem_filter.mp hp).1
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨k, hk, rfl⟩
    have ha_lt : a.slot < 2 ^ 64 := by omega
    have hadd : (BitVec.ofNat 64 a.slot + BitVec.ofNat 64 k).toNat = a.slot + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [hadd]; omega, by rw [hadd]; omega⟩
  have hwrites : ∀ p ∈ (project e f.cpu evs0).writes,
      spec.writable m0 a p ∨ spec.resourceFootprint m0 a p := by
    intro p hp
    left
    dsimp only [project, dataBytes] at hp
    rw [hevs0] at hp
    change p ∈ (DataAccess.addresses { write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }).filter _ at hp
    have hp' := (List.mem_filter.mp hp).1
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp'
    rcases hp' with ⟨k, hk, rfl⟩
    have ha_lt : a.out < 2 ^ 64 := by omega
    have hadd : (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k).toNat = a.out + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by rw [hadd]; omega, by rw [hadd]; omega⟩
  have hcalls : (project e f.cpu evs0).calls = [] := by
    dsimp only [project, calls]; rw [hevs0]; rfl
  have hstack : (project e f.cpu evs0).stack ≤ spec.stackBound .riscv64 m0 a := by
    dsimp only [project, stackUse]; rw [hevs0]
    simp only [List.map_cons, List.map_nil, BitVec.sub_self, List.foldl_cons, List.foldl_nil]
    simp [spec]
  have hsteps : (project e f.cpu evs0).steps ≤ stepBound m0 a := by
    dsimp only [project, stepBound]
    have hlen : evs0.length = 5 := by rw [hevs0]; rfl
    rw [hlen]; decide
  have hstatus_zero : (project e f.cpu evs0).status = 0 := by
    dsimp only [project]; rw [hf_cpu, hstatus0]; rfl
  refine ⟨⟨?_, hwrites, hreads, ?_, ?_, ?_, ?_, hstack, hsteps, rfl⟩, ?_⟩
  · rw [hstatus_zero]
    dsimp only [project]
    rw [hf_cpu]
    exact hresult0
  · intro p hnw _ _
    simpa [project, hf_cpu] using hframe0 p hnw
  · intro hne
    exact absurd hstatus_zero hne
  · intro hne
    exact absurd hstatus_zero hne
  · intro c hc
    rw [hcalls] at hc
    cases hc
  · rcases hret0 with ⟨hpc, hpres⟩
    exact ⟨by rw [hf_cpu, hpc], fun r hr => by rw [hf_cpu, hpres r hr]⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e e' m m' a f f' run run' hentry hentry' hadm hadm' hpub _hagree hexec hexec'
  obtain ⟨f0, evs0, hexec0, _, _, _, hevs0⟩ := exec_compute_epoch_at_slot e m a hadm hentry
  obtain ⟨f0', evs0', hexec0', _, _, _, hevs0'⟩ := exec_compute_epoch_at_slot e' m' a hadm' hentry'
  have ⟨allow, hexec_eq⟩ : ∃ allow, e.execRun = SailRun allow := by
    rcases hadm with ⟨⟨⟨_, _, _, _, allow, _, _, _, _, _, _, _, hexec⟩, _⟩, _⟩
    exact ⟨allow, hexec⟩
  have ⟨allow', hexec_eq'⟩ : ∃ allow', e'.execRun = SailRun allow' := by
    rcases hadm' with ⟨⟨⟨_, _, _, _, allow', _, _, _, _, _, _, _, hexec⟩, _⟩, _⟩
    exact ⟨allow', hexec⟩
  rcases hexec with ⟨evs, hex_f, rfl⟩
  rcases hexec' with ⟨evs', hex_f', rfl⟩
  obtain ⟨_, _, rfl⟩ := SailRun.unique (hexec_eq ▸ hex_f) (hexec_eq ▸ hexec0)
  obtain ⟨_, _, rfl⟩ := SailRun.unique (hexec_eq' ▸ hex_f') (hexec_eq' ▸ hexec0')
  rcases hpub with ⟨hbase, htext, _hentry_eq, hbound, _, _, hsp, _⟩
  have hevs_eq : evs = evs' := by
    rw [hevs0, hevs0', hbase, hsp]
  have hsame_data (w : Bool) : dataBytes e w evs = dataBytes e' w evs' := by
    rw [← hevs_eq]
    simp only [dataBytes, stack, image, hbase, htext, hbound, hsp]
  refine ⟨hsame_data false, hsame_data true, ?_, rfl, ?_⟩
  · dsimp only [project, calls]; rw [← hevs_eq, hevs0]; rfl
  · simp only [project, stackUse, hevs_eq, hsp]

private theorem putByteList_get_other (m : SailMachine) (xs : List (Nat × BitVec 8)) (k : Nat)
    (hnot : ∀ p ∈ xs, p.1 ≠ k) :
    (putByteList m xs).mem.get? k = m.mem.get? k := by
  induction xs generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk ha hv =>
      have hne : ha ≠ k := hnot (ha, hv) List.mem_cons_self
      unfold putByteList
      rw [List.foldl_cons]
      dsimp only
      change (putByteList (putByte m ha hv) tl).mem.get? k = m.mem.get? k
      rw [ih (putByte m ha hv) (fun p hp => hnot p (List.mem_cons_of_mem _ hp))]
      change (m.mem.insert ha hv)[k]? = m.mem.get? k
      rw [Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
      rfl

private theorem putByteList_lookup (m : SailMachine) (xs : List (Nat × BitVec 8))
    (hnodup : (xs.map Prod.fst).Nodup) (k : Nat) (v : BitVec 8) (hmem : (k, v) ∈ xs) :
    (putByteList m xs).mem.get? k = some v := by
  induction xs generalizing m with
  | nil => cases hmem
  | cons hd tl ih =>
    cases hd with
    | mk ha hv =>
      rw [List.map_cons, List.nodup_cons] at hnodup
      cases hmem with
      | head =>
        unfold putByteList
        rw [List.foldl_cons]
        dsimp only
        change (putByteList (putByte m k v) tl).mem.get? k = some v
        have hnot : ∀ p ∈ tl, p.1 ≠ k := fun p hp heq =>
          hnodup.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
        rw [putByteList_get_other (putByte m k v) tl k hnot]
        change (m.mem.insert k v)[k]? = some v
        exact Std.ExtHashMap.getElem?_insert_self
      | tail _ htl =>
        exact ih (putByte m ha hv) hnodup.2 htl

private def nvAllow (p : Addr) : Bool :=
  (0x80000000 ≤ p.toNat ∧ p.toNat < 0x8000000c) ∨
  (0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010008) ∨
  (0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020008)

private def nvByteList (m : Lantern.Reference.Memory) (a : Nat) (n : Nat) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a + i.val, memRead8 m (BitVec.ofNat 64 (a + i.val))))

private def nvBytes (m0 : Lantern.Reference.Memory) : List (Nat × BitVec 8) :=
  nvByteList m0 0x80000000 12 ++ nvByteList m0 0x80010000 8 ++ nvByteList m0 0x80020000 8

private def nvKeys : List Nat :=
  List.ofFn (fun i : Fin 12 => 0x80000000 + i.val) ++
  List.ofFn (fun i : Fin 8 => 0x80010000 + i.val) ++
  List.ofFn (fun i : Fin 8 => 0x80020000 + i.val)

private theorem nvBytes_keys (m0 : Lantern.Reference.Memory) :
    (nvBytes m0).map Prod.fst = nvKeys := by
  simp [nvBytes, nvByteList, nvKeys]

private def nvGprRegs : Std.ExtDHashMap Register RegisterType :=
  (default : SailMachine).regs
    |>.insert .x1 0x80030000#64
    |>.insert .x2 0x80040000#64
    |>.insert .x10 0x80010000#64
    |>.insert .x11 0x80020000#64
    |>.insert .x3 0 |>.insert .x4 0 |>.insert .x5 0 |>.insert .x6 0 |>.insert .x7 0
    |>.insert .x8 0 |>.insert .x9 0 |>.insert .x12 0 |>.insert .x13 0 |>.insert .x14 0
    |>.insert .x15 0 |>.insert .x16 0 |>.insert .x17 0 |>.insert .x18 0 |>.insert .x19 0
    |>.insert .x20 0 |>.insert .x21 0 |>.insert .x22 0 |>.insert .x23 0 |>.insert .x24 0
    |>.insert .x25 0 |>.insert .x26 0 |>.insert .x27 0 |>.insert .x28 0 |>.insert .x29 0
    |>.insert .x30 0 |>.insert .x31 0

private def nvSailRegs (base0 : Addr) : Std.ExtDHashMap Register RegisterType :=
  nvGprRegs
    |>.insert .PC base0
    |>.insert .nextPC 0
    |>.insert .misa 0x800000000014112d
    |>.insert .cur_privilege .Machine
    |>.insert .mstatus 0
    |>.insert .mseccfg 0
    |>.insert .pmpcfg_n (.replicate 64 0)
    |>.insert .pmpaddr_n (.replicate 64 0)
    |>.insert .htif_tohost_base none
    |>.insert .pma_regions [scalarRAMRegion]

private def nvSail (m0 : Lantern.Reference.Memory) (base0 : Addr) : SailMachine :=
  putByteList { (default : SailMachine) with regs := nvSailRegs base0 } (nvBytes m0)

private theorem nvSail_regs (m0 : Lantern.Reference.Memory) (base0 : Addr) :
    (nvSail m0 base0).regs = nvSailRegs base0 := by
  simp [nvSail, putByteList_regs]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a0 : Args := { preset := .mainnet, slot := 0x80010000, out := 0x80020000 }
  let base0 : Addr := 0x80000000#64
  let m0 : Lantern.Reference.Memory := fun p =>
    if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x8000000a then
      BitVec.ofNat 8 bytes0[p.toNat - 0x80000000]!.toNat
    else 0
  let regs0 : Reg → Addr := fun r =>
    if r = 1 then 0x80030000#64
    else if r = 2 then 0x80040000#64
    else if r = 10 then 0x80010000#64
    else if r = 11 then 0x80020000#64
    else 0
  let cpu0 : CPU := { pc := base0, regs := regs0, mem := m0 }
  let sail0 : SailMachine := nvSail m0 base0
  let e0 : Env :=
    { sail := sail0
      cpu := cpu0
      base := base0
      textBytes := 10
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree sail0 cpu0 ∧ RAMAgreesOn nvAllow cpu0.mem sail0
      board := ScalarBoard sail0
      placed := Placed base0
      imageRead := ImageLoaded base0 (presetBytes .mainnet) cpu0.mem
      canRead := fun p n => (List.range n).all fun k => nvAllow (p + BitVec.ofNat 64 k)
      canWrite := fun p n => ((List.range n).all fun k => nvAllow (p + BitVec.ofNat 64 k)) &&
        decide (∀ k, k < n → ¬Lantern.Reference.Within base0.toNat 10 (p + BitVec.ofNat 64 k))
      execRun := SailRun nvAllow }
  have hentry0 : spec.entry m0 a0 := by
    dsimp [spec]
    unfold Fits
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    left; decide
  have hboard0 : ScalarBoard sail0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      change (nvSail m0 base0).regs.get? _ = _
      rw [nvSail_regs]
      dsimp only [nvSailRegs]
      repeat (rw [reg_insert_ne (by decide)])
      exact Std.ExtDHashMap.get?_insert_self
  have hregs0 : RegistersAgree sail0 cpu0 := by
    constructor
    · change (nvSail m0 base0).regs.get? _ = _
      rw [nvSail_regs]
      dsimp only [nvSailRegs, cpu0]
      repeat (rw [reg_insert_ne (by decide)])
      exact Std.ExtDHashMap.get?_insert_self
    · intro r
      refine (forall_reg (P := fun r => readGpr sail0 r = some (cpu0.reg r)) ?_ r)
      apply cases_lt_32
      · rfl
      all_goals
        simp only [readGpr, gpr, sail0, nvSail_regs]
        rw [if_false_eq (by decide), Option.map_eq_some_iff]
        refine ⟨_, ?_, rfl⟩
        dsimp only [nvSailRegs, nvGprRegs]
        repeat (rw [reg_insert_ne (by decide)])
        exact Std.ExtDHashMap.get?_insert_self
  have hnodup : ((nvBytes m0).map Prod.fst).Nodup := by
    rw [nvBytes_keys]; decide
  have hagree0 : RAMAgreesOn nvAllow cpu0.mem sail0 := by
    intro q hq
    apply putByteList_lookup _ (nvBytes m0) hnodup q.toNat (memRead8 cpu0.mem q)
    simp only [nvAllow, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq] at hq
    have hmem_seg : ∀ (base n : Nat), base ≤ q.toNat → q.toNat < base + n → base + n ≤ 2 ^ 64 →
        (q.toNat, memRead8 cpu0.mem q) ∈ nvByteList m0 base n := by
      intro base n h1 h2 hbound
      have hk : q.toNat - base < n := by omega
      have hq_nat : base + (q.toNat - base) = q.toNat := by omega
      have hq_bv : BitVec.ofNat 64 q.toNat = q := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [nvByteList, List.mem_ofFn]
      refine ⟨⟨q.toNat - base, hk⟩, ?_⟩
      dsimp only
      rw [hq_nat, hq_bv]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (hmem_seg 0x80000000 12 h1 h2 (by decide)))
    · exact List.mem_append_left _ (List.mem_append_right _ (hmem_seg 0x80010000 8 h1 h2 (by decide)))
    · exact List.mem_append_right _ (hmem_seg 0x80020000 8 h1 h2 (by decide))
  have hallow_valid : ValidAllow base0 nvAllow := by
    constructor
    · intro p hp
      simp only [nvAllow, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> omega
    · intro j hj
      have hadd : (base0 + BitVec.ofNat 64 j).toNat = 0x80000000 + j := by
        simp [base0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp [nvAllow, hadd]; omega
  have himg0 : ImageLoaded base0 (presetBytes .mainnet) cpu0.mem := by
    intro j hj
    have hadd : (base0 + BitVec.ofNat 64 j).toNat = 0x80000000 + j := by
      simp [base0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlt : 0x80000000 ≤ 0x80000000 + j ∧ 0x80000000 + j < 0x8000000a := by omega
    simp [cpu0, m0, hadd, hlt, presetBytes]
  have hhas : HasImage e0 ⟨none, .mainnet, some .phase0, 0⟩ := by
    refine ⟨rfl, rfl, nvAllow, hallow_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [e0]; try exact Iff.rfl)
  have hvar : (⟨none, .mainnet, some .phase0, 0⟩ : Variant) ∈ variants := by simp [variants]
  refine ⟨e0, m0, a0, hentry0, ⟨⟨⟨_, hvar, hhas⟩, ?_⟩, ⟨_, hvar, rfl, hhas⟩⟩⟩
  exact
    { board := hboard0
      view := ⟨hregs0, hagree0⟩
      placed := by refine ⟨by decide, by decide, by decide⟩
      imageRead := himg0
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hlen : (argList a0).length = 2 := rfl
        rw [hlen] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [e0, cpu0, CPU.reg, regs0, argList, a0]
      argFit := fun x hx => by simp [argList, a0] at hx; rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by dsimp only [stack, e0, cpu0, CPU.reg, regs0] at hp; omega
      dataApart := fun p hp hc => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 at hp
        unfold image Within at hc
        change 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 10 at hc
        omega
      stackPerm := fun p hp => by dsimp only [stack, e0, cpu0, CPU.reg, regs0] at hp; omega
      readPerm := fun p hp => by
        change 0x80010000 ≤ p.toNat ∧ p.toNat < 0x80010000 + 8 at hp
        simp [e0, nvAllow]; omega
      writePerm := fun p hp => by
        change 0x80020000 ≤ p.toNat ∧ p.toNat < 0x80020000 + 8 at hp
        simp [e0, nvAllow, Within, base0]; omega }

end Lantern.RISCV64.lantern_compute_epoch_at_slot
