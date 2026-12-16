import LanternProofs.RISCV64.lantern_get_total_active_balance.Control
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_integer_squarerootImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers
import LanternReference.IntegerSquareroot

/-!
Equivalence, capacity, public-trace, and non-vacuity proofs for
`lantern_integer_squareroot` on RISC-V (`RV64GC`, LP64D).
Executes against the pinned Sail `Lantern.Models.RISCV64.stepScalar` semantics and the
extracted `Lantern.Models.RISCV64.lantern_integer_squareroot` code image
(with all 3 branch relocations in `relocations0` resolved).
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_integer_squareroot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_integer_squareroot
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Reference
open Lantern.Reference.IntegerSquareroot
open Lantern.Contract

/-! ### Linked Code Image (Applying `relocations0`) -/

/-- Apply the 3 recorded branch relocations in `relocations0`:
    - `⟨0x4, ".local+0x12", "R_RISCV_BRANCH"⟩`: `bne a2, a3, +14` (`0x00d61763`), byte `0x5` -> `0x17`
    - `⟨0x1a, ".local+0x2c", "R_RISCV_BRANCH"⟩`: `bgeu a4, a3, +18` (`0x00d77963`), byte `0x1b` -> `0x79`
    - `⟨0x2a, ".local+0x1a", "R_RISCV_RVC_BRANCH"⟩`: `c.j -16` (`0xbfc5`), bytes `0x2a, 0x2b` -> `0xc5, 0xbf` -/
def linkedByte (i : Nat) : BitVec 8 :=
  let raw : UInt8 := if h : i < bytes0.size then bytes0[i] else 0
  let patched : UInt8 :=
    if relocations0 =
        [⟨0x4, ".local+0x12", "R_RISCV_BRANCH"⟩,
         ⟨0x1a, ".local+0x2c", "R_RISCV_BRANCH"⟩,
         ⟨0x2a, ".local+0x1a", "R_RISCV_RVC_BRANCH"⟩] then
      if i = 0x5 then 0x17
      else if i = 0x1b then 0x79
      else if i = 0x2a then 0xc5
      else if i = 0x2b then 0xbf
      else raw
    else
      raw
  BitVec.ofNat 8 patched.toNat

def paddedByte (b50 b51 : BitVec 8) (i : Nat) : BitVec 8 :=
  if i = 50 then b50 else if i = 51 then b51 else linkedByte i

private theorem bytes0_size : bytes0.size = 50 := by decide

abbrev Loaded (base : Addr) (m : SailMachine) : Prop :=
  ∃ b50 b51 : BitVec 8, CodeLoaded base 52 (paddedByte b50 b51) m

def cregReg : cregidx → Reg
  | ⟨b⟩ => match creg2reg_idx ⟨b⟩ with | .Regidx r => r

def dataAccesses (s : CPU) (ins : instruction) : List DataAccess :=
  match ins with
  | .Make_instruction_C (.C_LD (uimm, rsc, _)) =>
    [{ write := false
       address := s.reg (cregReg rsc) + zero_extend (m := 64) (uimm +++ 0b000#3)
       bytes := 8 }]
  | .Make_instruction_C (.C_SD (uimm, rsc1, _)) =>
    [{ write := true
       address := s.reg (cregReg rsc1) + zero_extend (m := 64) (uimm +++ 0b000#3)
       bytes := 8 }]
  | _ => []

def MemStep (canRead : Addr → Nat → Bool) (m m' : SailMachine) (s s' : CPU) : Prop :=
  (∀ p : Addr, m'.mem.get? p.toNat = m.mem.get? p.toNat → s'.mem p = s.mem p) ∧
  (∀ p : Addr, canRead p 1 = true → m'.mem.get? p.toNat = some (s'.mem p))

inductive FnRun (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | ret {m m' : SailMachine} {s s' : CPU} {ins : instruction}
      (hret : isRetIns ins = true)
      (hstep : stepScalar.run m = .ok (some ins) m')
      (hagree : RegistersAgree m' s')
      (hmem : MemStep canRead m m' s s') :
      FnRun canRead m s m' s'
        [{ pc := s.pc, sp := s.reg 2, accesses := dataAccesses s ins, target := none }]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {ins : instruction} {evs : List Event}
      (hnret : isRetIns ins = false)
      (hstep : stepScalar.run m = .ok (some ins) m1)
      (hagree : RegistersAgree m1 s1)
      (hmem : MemStep canRead m m1 s s1)
      (htail : FnRun canRead m1 s1 m' s' evs) :
      FnRun canRead m s m' s'
        ({ pc := s.pc, sp := s.reg 2, accesses := dataAccesses s ins, target := none } :: evs)

private theorem fnRun_step_inv {cr : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s' : CPU} {ins : instruction} {evs : List Event}
    (hnret : isRetIns ins = false)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : FnRun cr m s m' s' evs) :
    ∃ (s1' : CPU) (evs' : List Event),
      evs = { pc := s.pc, sp := s.reg 2, accesses := dataAccesses s ins, target := none } :: evs' ∧
      RegistersAgree m1 s1' ∧ MemStep cr m m1 s s1' ∧ FnRun cr m1 s1' m' s' evs' := by
  cases hrun with
  | ret hret' hstep' =>
    rw [hstep] at hstep'; injection hstep' with hopt; injection hopt with hins; subst hins
    simp [hnret] at hret'
  | step _ hstep' hagree' hmem' htail =>
    rw [hstep] at hstep'; injection hstep' with hopt hm1; cases hopt; cases hm1
    exact ⟨_, _, rfl, hagree', hmem', htail⟩

private theorem fnRun_ret_inv {cr : Addr → Nat → Bool}
    {m m1 m' : SailMachine} {s s' : CPU} {ins : instruction} {evs : List Event}
    (hret : isRetIns ins = true)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : FnRun cr m s m' s' evs) :
    m' = m1 ∧
    evs = [{ pc := s.pc, sp := s.reg 2, accesses := dataAccesses s ins, target := none }] ∧
    RegistersAgree m1 s' ∧ MemStep cr m m1 s s' := by
  cases hrun with
  | ret _ hstep' hagree' hmem' =>
    rw [hstep] at hstep'; injection hstep' with hopt hm1; cases hopt; cases hm1
    exact ⟨rfl, rfl, hagree', hmem'⟩
  | step hnret' hstep' =>
    rw [hstep] at hstep'; injection hstep' with hopt; injection hopt with hins; subst hins
    simp [hret] at hnret'

/-! ### Memory Helpers & Platform Board -/

def memRead8 (c : Lantern.Reference.Memory) (a : Addr) : BitVec 8 := c a
def memRead16 (c : Lantern.Reference.Memory) (a : Addr) : BitVec 16 :=
  (memRead8 c (a + 1#64)).append (memRead8 c a)
def memRead32 (c : Lantern.Reference.Memory) (a : Addr) : BitVec 32 :=
  (memRead16 c (a + 2#64)).append (memRead16 c a)
def memRead64 (c : Lantern.Reference.Memory) (a : Addr) : BitVec 64 :=
  (memRead32 c (a + 4#64)).append (memRead32 c a)

def memWrite8 (c : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) : Lantern.Reference.Memory :=
  fun p => if p = a then v else c p

def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  (List.range n).map fun i => (a.toNat + i, BitVec.ofNat 8 (v.toNat >>> (8 * i)))

def writeByteList (c : Lantern.Reference.Memory) (bytes : List (Nat × BitVec 8)) : Lantern.Reference.Memory :=
  bytes.foldl (fun mem p => memWrite8 mem (BitVec.ofNat 64 p.1) p.2) c

def memWrite64 (c : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) : Lantern.Reference.Memory :=
  writeByteList c (storeBytes a (n := 8) v)

def putByteList (m : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  { m with mem := bytes.foldl (fun mem p => mem.insert p.1 p.2) m.mem }

def RAMReadAgrees (canRead : Addr → Nat → Bool) (c : Lantern.Reference.Memory) (m : SailMachine) : Prop :=
  ∀ p : Addr, canRead p 1 = true → m.mem.get? p.toNat = some (c p)

structure PhysicalReadRAM8 (m : SailMachine) (a : Addr) : Prop where
  inRange : a.toNat + 8 ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) 8 (.Load .Data) .PBMT_PMA false).run m =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m
  protection : (pmpCheck (.Physaddr a) 8 (.Load .Data) .Machine).run m = .ok none m
  nonMMIO : (within_mmio_readable (.Physaddr a) 8).run m = .ok false m

structure PhysicalWriteRAM8 (m : SailMachine) (a : Addr) : Prop where
  inRange : a.toNat + 8 ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false).run m =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m
  protection : (pmpCheck (.Physaddr a) 8 (.Store .Data) .Machine).run m = .ok none m
  nonMMIO_r : (within_mmio_readable (.Physaddr a) 8).run m = .ok false m
  nonMMIO_w : (within_mmio_writable (.Physaddr a) 8).run m = .ok false m

structure Board (base : Addr) (canRead canWrite : Addr → Nat → Bool) (m : SailMachine) : Prop where
  baseAligned : base.toNat % 4 = 0
  inRange : base.toNat + 52 ≤ 2 ^ 64
  bare : BareMachine m
  misaM : ∃ mv : Addr, m.regs.get? .misa = some mv ∧ _get_Misa_M mv = 1#1
  fetchPerm : ∀ (m' : SailMachine), SystemRegistersAgree m m' →
    ∀ (off n : Nat), n = 2 ∨ n = 4 → off % n = 0 → off + n ≤ 52 →
      PhysicalFetchRAM m' (base + BitVec.ofNat 64 off) n
  readPerm : ∀ (m' : SailMachine) (a : Addr), SystemRegistersAgree m m' →
    (∀ k < 8, canRead (a + BitVec.ofNat 64 k) 1 = true) →
    a.toNat % 8 = 0 → a.toNat + 8 ≤ 2 ^ 64 → PhysicalReadRAM8 m' a
  writePerm : ∀ (m' : SailMachine) (a : Addr), SystemRegistersAgree m m' →
    (∀ k < 8, canWrite (a + BitVec.ofNat 64 k) 1 = true) →
    a.toNat % 8 = 0 → a.toNat + 8 ≤ 2 ^ 64 → PhysicalWriteRAM8 m' a

private theorem Board.toSailBoard {base : Addr} {cr cw : Addr → Nat → Bool} {m : SailMachine}
    (hb : Board base cr cw m) : SailBoard base 52 m :=
  ⟨hb.baseAligned, hb.inRange, hb.bare, fun m' hsys _ => hb.fetchPerm m' hsys⟩

private theorem sysRegs_setNextPC (m : SailMachine) (v : Addr) :
    SystemRegistersAgree m (setNextPC m v) := fun r hr =>
  get_insert_other m .nextPC r v (fun h => hr.2.1 h.symm)

private theorem sysRegs_setPC (m : SailMachine) (v : Addr) :
    SystemRegistersAgree m (setPC m v) := fun r hr =>
  get_insert_other m .PC r v (fun h => hr.1 h.symm)

private theorem sysRegs_writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    SystemRegistersAgree m (writeGpr m d v) := by
  intro r hr
  unfold writeGpr
  split
  · rfl
  · next hd0 =>
    apply get_insert_other
    intro heq
    have hidx := hr.2.2
    rw [← heq, gpr_index] at hidx
    exact hd0 hidx

private theorem sysRegs_trans {m1 m2 m3 : SailMachine}
    (h12 : SystemRegistersAgree m1 m2) (h23 : SystemRegistersAgree m2 m3) :
    SystemRegistersAgree m1 m3 := fun r hr => (h23 r hr).trans (h12 r hr)

private theorem board_pres_sys {base : Addr} {cr cw : Addr → Nat → Bool} {m m' : SailMachine}
    (hb : Board base cr cw m) (hsys : SystemRegistersAgree m m') :
    Board base cr cw m' := by
  refine ⟨hb.baseAligned, hb.inRange, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨mv, hmv1, hmv2⟩ := hb.bare.misa
    obtain ⟨st, hst1, hst2⟩ := hb.bare.status
    refine ⟨?_, ⟨st, ?_, hst2⟩, ⟨mv, ?_, hmv2⟩, ?_⟩
    · rw [hsys .cur_privilege ⟨by decide, by decide, rfl⟩]; exact hb.bare.privilege
    · rw [hsys .mstatus ⟨by decide, by decide, rfl⟩]; exact hst1
    · rw [hsys .misa ⟨by decide, by decide, rfl⟩]; exact hmv1
    · rw [hsys .mseccfg ⟨by decide, by decide, rfl⟩]; exact hb.bare.security
  · obtain ⟨mv, hmv1, hmv2⟩ := hb.misaM
    exact ⟨mv, by rw [hsys .misa ⟨by decide, by decide, rfl⟩]; exact hmv1, hmv2⟩
  · intro m'' hsys' off n hn hal hoff
    exact hb.fetchPerm m'' (sysRegs_trans hsys hsys') off n hn hal hoff
  · intro m'' a hsys' hcr ha hn
    exact hb.readPerm m'' a (sysRegs_trans hsys hsys') hcr ha hn
  · intro m'' a hsys' hcw ha hn
    exact hb.writePerm m'' a (sysRegs_trans hsys hsys') hcw ha hn

private theorem board_putByteList {base : Addr} {cr cw : Addr → Nat → Bool} {m : SailMachine}
    {xs : List (Nat × BitVec 8)} (hb : Board base cr cw m) :
    Board base cr cw (putByteList m xs) :=
  ⟨hb.baseAligned, hb.inRange, ⟨hb.bare.privilege, hb.bare.status, hb.bare.misa, hb.bare.security⟩,
   hb.misaM, hb.fetchPerm, hb.readPerm, hb.writePerm⟩

private theorem ramReadAgrees_setNextPC {cr : Addr → Nat → Bool} {c : Lantern.Reference.Memory}
    {m : SailMachine} {v : Addr} (ha : RAMReadAgrees cr c m) :
    RAMReadAgrees cr c (setNextPC m v) := ha

private theorem ramReadAgrees_setPC {cr : Addr → Nat → Bool} {c : Lantern.Reference.Memory}
    {m : SailMachine} {v : Addr} (ha : RAMReadAgrees cr c m) :
    RAMReadAgrees cr c (setPC m v) := ha

private theorem ramReadAgrees_writeGpr {cr : Addr → Nat → Bool} {c : Lantern.Reference.Memory}
    {m : SailMachine} {d : Reg} {v : Addr} (ha : RAMReadAgrees cr c m) :
    RAMReadAgrees cr c (writeGpr m d v) := by
  intro p hp
  unfold writeGpr
  split
  · exact ha p hp
  · exact ha p hp

private theorem writeByteList_agrees {cr : Addr → Nat → Bool} (c : Lantern.Reference.Memory)
    (m : SailMachine) (ha : RAMReadAgrees cr c m) :
    ∀ (xs : List (Nat × BitVec 8)), (∀ p ∈ xs, p.1 < 2 ^ 64) →
      RAMReadAgrees cr (writeByteList c xs) (putByteList m xs)
  | [], _, q, hq => ha q hq
  | (addrN, val) :: xs, hxs, q, hq => by
    have haddr_lt : addrN < 2 ^ 64 := hxs (addrN, val) List.mem_cons_self
    have hnext : RAMReadAgrees cr (memWrite8 c (BitVec.ofNat 64 addrN) val)
        { m with mem := m.mem.insert addrN val } := by
      intro p hp
      by_cases hpq : p = BitVec.ofNat 64 addrN
      · subst hpq
        have hto : (BitVec.ofNat 64 addrN).toNat = addrN := Nat.mod_eq_of_lt haddr_lt
        change ({ m with mem := m.mem.insert addrN val }.mem)[(BitVec.ofNat 64 addrN).toNat]? =
          some (if BitVec.ofNat 64 addrN = BitVec.ofNat 64 addrN then val else c (BitVec.ofNat 64 addrN))
        rw [hto]
        simp
      · have hne : addrN ≠ p.toNat := by
          intro heq
          apply hpq
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr_lt, heq]
        change ({ m with mem := m.mem.insert addrN val }.mem)[p.toNat]? =
          some (if p = BitVec.ofNat 64 addrN then val else c p)
        rw [Std.ExtHashMap.getElem?_insert]
        simp [hne, hpq]
        exact ha p hp
    exact writeByteList_agrees _ _ hnext xs (fun p hp => hxs p (List.mem_cons_of_mem _ hp)) q hq

private theorem storeBytes_agrees {cr : Addr → Nat → Bool} (c : Lantern.Reference.Memory)
    (m : SailMachine) (a v : Addr) (ha_win : a.toNat + 8 ≤ 2 ^ 64)
    (ha : RAMReadAgrees cr c m) :
    RAMReadAgrees cr (memWrite64 c a v) (putByteList m (storeBytes a (n := 8) v)) := by
  apply writeByteList_agrees c m ha (storeBytes a (n := 8) v)
  intro p hp
  simp only [storeBytes, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩
  omega

private theorem memWrite64_read_other (c : Lantern.Reference.Memory) (a v q : Addr)
    (hdiff : ∀ k < 8, q ≠ a + BitVec.ofNat 64 k) :
    memWrite64 c a v q = c q := by
  have hk : ∀ (xs : List (Nat × BitVec 8)),
      (∀ p ∈ xs, q ≠ BitVec.ofNat 64 p.1) → writeByteList c xs q = c q := by
    intro xs hxs
    induction xs generalizing c with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨pa, pv⟩
      have hne : q ≠ BitVec.ofNat 64 pa := hxs (pa, pv) List.mem_cons_self
      change writeByteList (memWrite8 c (BitVec.ofNat 64 pa) pv) xs q = c q
      rw [ih (memWrite8 c (BitVec.ofNat 64 pa) pv) (fun p hp => hxs p (List.mem_cons_of_mem _ hp))]
      unfold memWrite8
      split
      · exact absurd ‹_› hne
      · rfl
  apply hk (storeBytes a (n := 8) v)
  intro p hp
  simp only [storeBytes, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨i, hi, rfl⟩
  have hbi : BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hbi]
  exact hdiff i hi

private theorem shiftLeft_or_add (x : Nat) : ∀ (k y : Nat), y < 2 ^ k → (x <<< k) ||| y = x * 2 ^ k + y
  | 0, y, hy => by
    have hy0 : y = 0 := by omega
    rw [hy0]; simp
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

private theorem memWrite64_holdsU64 (c : Lantern.Reference.Memory) (a v : Nat)
    (hfit : Fits a 8) (hv : v < 2 ^ 64) :
    HoldsU64 (memWrite64 c (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)) a v := by
  have hmem8_at : ∀ (m0 : Lantern.Reference.Memory) (i : Nat) (b : BitVec 8),
      memWrite8 m0 (BitVec.ofNat 64 (a + i)) b (addr (a + i)) = b := by
    intro m0 i b; simp [memWrite8, addr]
  have hmem8_ne : ∀ (m0 : Lantern.Reference.Memory) (i j : Nat) (b : BitVec 8),
      i < 8 → j < 8 → i ≠ j →
      memWrite8 m0 (BitVec.ofNat 64 (a + j)) b (addr (a + i)) = m0 (addr (a + i)) := by
    intro m0 i j b hi hj hij
    unfold memWrite8
    split
    · next heq =>
      exfalso; apply hij
      have := congrArg BitVec.toNat heq
      simp only [addr, BitVec.toNat_ofNat] at this
      unfold Fits at hfit
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rfl
  have ha64 : (BitVec.ofNat 64 a).toNat = a :=
    Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)
  have hv64 : (BitVec.ofNat 64 v).toNat = v := Nat.mod_eq_of_lt hv
  have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hval : ∀ i < 8,
      (memWrite64 c (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)) (addr (a + i)) =
        BitVec.ofNat 8 (v >>> (8 * i)) := by
    intro i hi
    unfold memWrite64 writeByteList storeBytes
    rw [ha64, hv64, hrange]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    match i with
    | 0 =>
      rw [hmem8_ne _ 0 7 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 0 6 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 0 5 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 0 4 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 0 3 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 0 2 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 0 1 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 1 =>
      rw [hmem8_ne _ 1 7 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 1 6 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 1 5 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 1 4 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 1 3 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 1 2 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 2 =>
      rw [hmem8_ne _ 2 7 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 2 6 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 2 5 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 2 4 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 2 3 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 3 =>
      rw [hmem8_ne _ 3 7 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 3 6 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 3 5 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 3 4 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 4 =>
      rw [hmem8_ne _ 4 7 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 4 6 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 4 5 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 5 =>
      rw [hmem8_ne _ 5 7 _ (by decide) (by decide) (by decide),
        hmem8_ne _ 5 6 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 6 =>
      rw [hmem8_ne _ 6 7 _ (by decide) (by decide) (by decide),
        hmem8_at]
    | 7 =>
      rw [hmem8_at]
    | n + 8 => omega
  have hb : ∀ k < 8,
      (byteAt (memWrite64 c (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)) (a + k)).toNat =
        (v / 256 ^ k) % 256 := by
    intro k hk
    have hbyte : (byteAt (memWrite64 c (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)) (a + k)).toNat =
        ((memWrite64 c (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)) (addr (a + k))).toNat := by
      simp [byteAt]
    rw [hbyte, hval k hk, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (2 : Nat) ^ (8 * k) = 256 ^ k from by rw [Nat.pow_mul]]
  have h0 : (byteAt (memWrite64 c (BitVec.ofNat 64 a) (BitVec.ofNat 64 v)) a).toNat =
      (v / 256 ^ 0) % 256 := by simpa using hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have h3 := hb 3 (by decide)
  have h4 := hb 4 (by decide)
  have h5 := hb 5 (by decide)
  have h6 := hb 6 (by decide)
  have h7 := hb 7 (by decide)
  simp only [HoldsU64, u64At, readLE]
  rw [show a + 1 + 1 = a + 2 from rfl,
      show a + 2 + 1 = a + 3 from rfl,
      show a + 3 + 1 = a + 4 from rfl,
      show a + 4 + 1 = a + 5 from rfl,
      show a + 5 + 1 = a + 6 from rfl,
      show a + 6 + 1 = a + 7 from rfl,
      h0, h1, h2, h3, h4, h5, h6, h7]
  refine ⟨hv, by omega⟩

private theorem read64_eq_u64At (c : Lantern.Reference.Memory) (a : Nat) (hfit : a + 8 ≤ 2 ^ 64) :
    (memRead64 c (BitVec.ofNat 64 a)).toNat = u64At c a := by
  have hk : ∀ i j : Nat, i + j < 8 →
      BitVec.ofNat 64 (a + i) + BitVec.ofNat 64 j = BitVec.ofNat 64 (a + (i + j)) := by
    intro i j hij
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have ha_lt : a + i < 2 ^ 64 := by omega
    have hj_lt : j < 2 ^ 64 := by omega
    have haij_lt : a + (i + j) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hj_lt, Nat.add_assoc, Nat.mod_eq_of_lt haij_lt]
  have h1 : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := hk 0 1 (by decide)
  have h2 : BitVec.ofNat 64 a + 2#64 = BitVec.ofNat 64 (a + 2) := hk 0 2 (by decide)
  have h3 : BitVec.ofNat 64 (a + 2) + 1#64 = BitVec.ofNat 64 (a + 3) := hk 2 1 (by decide)
  have h4 : BitVec.ofNat 64 a + 4#64 = BitVec.ofNat 64 (a + 4) := hk 0 4 (by decide)
  have h5 : BitVec.ofNat 64 (a + 4) + 1#64 = BitVec.ofNat 64 (a + 5) := hk 4 1 (by decide)
  have h6 : BitVec.ofNat 64 (a + 4) + 2#64 = BitVec.ofNat 64 (a + 6) := hk 4 2 (by decide)
  have h7 : BitVec.ofNat 64 (a + 6) + 1#64 = BitVec.ofNat 64 (a + 7) := hk 6 1 (by decide)
  simp only [memRead64, memRead32, memRead16, memRead8, h4, h2, h1, h6, h5, h3, h7]
  simp only [append_toNat, u64At, readLE, byteAt, addr]
  rw [show a + 1 + 1 = a + 2 from rfl,
      show a + 2 + 1 = a + 3 from rfl,
      show a + 3 + 1 = a + 4 from rfl,
      show a + 4 + 1 = a + 5 from rfl,
      show a + 5 + 1 = a + 6 from rfl,
      show a + 6 + 1 = a + 7 from rfl]
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl,
      show (2 : Nat) ^ 16 = 65536 from rfl,
      show (2 : Nat) ^ 8 = 256 from rfl]
  have hbyte : ∀ k, ({ toBitVec := c (BitVec.ofNat 64 k) } : UInt8).toNat = (c (BitVec.ofNat 64 k)).toNat :=
    fun _ => rfl
  simp only [hbyte]
  omega

private theorem loaded_putByteList_of_disjoint {base : Addr} {m : SailMachine}
    {a v : Addr} (ha_win : a.toNat + 8 ≤ 2 ^ 64)
    (hload : Loaded base m)
    (hdisj : ∀ (i k : Nat), i < 50 → k < 8 →
      base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 k) :
    Loaded base (putByteList m (storeBytes a (n := 8) v)) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  have hkeep : ∀ (xs : List (Nat × BitVec 8)) (m0 : SailMachine) (kNat : Nat) (val : BitVec 8),
      m0.mem.get? kNat = some val →
      (∀ p ∈ xs, p.1 ≠ kNat) →
      (putByteList m0 xs).mem.get? kNat = some val := by
    intro xs m0 kNat val hget hne
    induction xs generalizing m0 with
    | nil => exact hget
    | cons p xs ih =>
      rcases p with ⟨pa, pv⟩
      have hne1 : pa ≠ kNat := hne (pa, pv) List.mem_cons_self
      have hget' : ({ m0 with mem := m0.mem.insert pa pv }).mem.get? kNat = some val := by
        change ({ m0 with mem := m0.mem.insert pa pv }.mem)[kNat]? = some val
        rw [Std.ExtHashMap.getElem?_insert]
        simp [hne1]
        exact hget
      exact ih ({ m0 with mem := m0.mem.insert pa pv }) hget'
        (fun p hp => hne p (List.mem_cons_of_mem _ hp))
  have hexists : ∀ (xs : List (Nat × BitVec 8)) (m0 : SailMachine) (kNat : Nat) (val0 : BitVec 8),
      m0.mem.get? kNat = some val0 →
      ∃ val1 : BitVec 8, (putByteList m0 xs).mem.get? kNat = some val1 := by
    intro xs m0 kNat val0 hget
    induction xs generalizing m0 val0 with
    | nil => exact ⟨val0, hget⟩
    | cons p xs ih =>
      rcases p with ⟨pa, pv⟩
      by_cases heq : pa = kNat
      · subst heq
        exact ih ({ m0 with mem := m0.mem.insert pa pv }) pv (by
          change ({ m0 with mem := m0.mem.insert pa pv }.mem)[pa]? = some pv; simp)
      · exact ih ({ m0 with mem := m0.mem.insert pa pv }) val0 (by
          change ({ m0 with mem := m0.mem.insert pa pv }.mem)[kNat]? = some val0
          rw [Std.ExtHashMap.getElem?_insert]; simp [heq]; exact hget)
  obtain ⟨b50', hb50'⟩ := hexists (storeBytes a (n := 8) v) m (base + BitVec.ofNat 64 50).toNat b50
    (by simpa [paddedByte] using hcl 50 (by decide))
  obtain ⟨b51', hb51'⟩ := hexists (storeBytes a (n := 8) v) m (base + BitVec.ofNat 64 51).toNat b51
    (by simpa [paddedByte] using hcl 51 (by decide))
  refine ⟨b50', b51', ?_⟩
  intro i hi
  by_cases hi50 : i = 50
  · subst hi50; simpa [paddedByte] using hb50'
  · by_cases hi51 : i = 51
    · subst hi51; simpa [paddedByte] using hb51'
    · have hi_lt50 : i < 50 := by omega
      have hne_xs : ∀ p ∈ storeBytes a (n := 8) v, p.1 ≠ (base + BitVec.ofNat 64 i).toNat := by
        intro p hp heq
        simp only [storeBytes, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨k, hk, rfl⟩
        apply hdisj i k hi_lt50 hk
        apply BitVec.eq_of_toNat_eq
        rw [← heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have h0 := hcl i hi
      simp only [paddedByte, hi50, hi51, ↓reduceIte] at h0 ⊢
      exact hkeep (storeBytes a (n := 8) v) m (base + BitVec.ofNat 64 i).toNat (linkedByte i) h0 hne_xs

/-! ### Sail Load & Store Execution Helpers -/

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
    (hb : BareMachine m) :
    (transform_effective_address (.Virtaddr a) access).run m = .ok (.Virtaddr a) m := by
  obtain ⟨st, hst1, hst2⟩ := hb.status
  have hpriv := hb.privilege
  have hsec := hb.security
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simp [transform_effective_address, hst1, hpriv, hsec, hst2,
      get_pmlen, is_pmm_applicable, get_pmm, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend, andM, orM, toBool,
      EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      effectivePrivilege, translationMode,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

private theorem translateAddr_bare_data (m : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data)
    (hb : BareMachine m) :
    (translateAddr (.Virtaddr a) access).run m = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) m := by
  obtain ⟨st, hst1, hst2⟩ := hb.status
  have hpriv := hb.privilege
  have hmprv_eq : (_get_Mstatus_MPRV st = 1#1) = False := by
    have : _get_Mstatus_MPRV st = 0#1 := hst2
    rw [this]; decide
  rcases scalar with rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hst1, hpriv, effectivePrivilege, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw, hmprv_eq,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem readByte_ram (cr : Addr → Nat → Bool) (c : Lantern.Reference.Memory) (m : SailMachine)
    (a : Addr) (agree : RAMReadAgrees cr c m) (hcr : cr a 1 = true) :
    (PreSail.readByte (ue := exception) a.toNat).run m = .ok (memRead8 c a) m := by
  have lookup := agree a hcr
  change m.mem[a.toNat]? = some (memRead8 c a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

private theorem readBytes8_ram (cr : Addr → Nat → Bool) (c : Lantern.Reference.Memory) (m : SailMachine)
    (a : Addr) (agree : RAMReadAgrees cr c m) (hwin : a.toNat + 8 ≤ 2 ^ 64)
    (hcr : ∀ k < 8, cr (a + BitVec.ofNat 64 k) 1 = true) :
    (PreSail.readBytes (ue := exception) 8 a.toNat).run m = .ok (memRead64 c a, none) m := by
  have haddr : ∀ k < 8, a.toNat + k = (a + BitVec.ofNat 64 k).toNat := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have rb : ∀ k < 8, (PreSail.readByte (ue := exception) (a.toNat + k)).run m =
      .ok (memRead8 c (a + BitVec.ofNat 64 k)) m := by
    intro k hk
    rw [haddr k hk]
    exact readByte_ram cr c m (a + BitVec.ofNat 64 k) agree (hcr k hk)
  have rb0 := rb 0 (by decide); rw [Nat.add_zero, BitVec.add_zero] at rb0
  have rb1 := rb 1 (by decide)
  have rb2 := rb 2 (by decide)
  have rb3 := rb 3 (by decide)
  have rb4 := rb 4 (by decide)
  have rb5 := rb 5 (by decide)
  have rb6 := rb 6 (by decide)
  have rb7 := rb 7 (by decide)
  have h2 : a.toNat + 1 + 1 = a.toNat + 2 := rfl
  have h3 : a.toNat + 1 + 1 + 1 = a.toNat + 3 := rfl
  have h4 : a.toNat + 1 + 1 + 1 + 1 = a.toNat + 4 := rfl
  have h5 : a.toNat + 1 + 1 + 1 + 1 + 1 = a.toNat + 5 := rfl
  have h6 : a.toNat + 1 + 1 + 1 + 1 + 1 + 1 = a.toNat + 6 := rfl
  have h7 : a.toNat + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a.toNat + 7 := rfl
  rw [h2] at rb2; rw [h3] at rb3; rw [h4] at rb4; rw [h5] at rb5; rw [h6] at rb6; rw [h7] at rb7
  simp only [PreSail.readBytes, bind, EStateM.bind, pure, EStateM.pure, EStateM.run] at rb0 rb1 rb2 rb3 rb4 rb5 rb6 rb7 ⊢
  rw [rb0]; dsimp only; rw [rb1]; dsimp only; rw [rb2]; dsimp only; rw [rb3]; dsimp only
  rw [rb4]; dsimp only; rw [rb5]; dsimp only; rw [rb6]; dsimp only; rw [rb7]; dsimp only
  have h3a : a + 2#64 + 1#64 = a + 3#64 := by rw [BitVec.add_assoc]; apply congrArg (a + ·); decide
  have h5a : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; apply congrArg (a + ·); decide
  have h6a : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; apply congrArg (a + ·); decide
  have h7a : a + 6#64 + 1#64 = a + 7#64 := by rw [BitVec.add_assoc]; apply congrArg (a + ·); decide
  have eqv : (((((((memRead8 c (a + 7#64)).append (memRead8 c (a + 6#64))).append
      (memRead8 c (a + 5#64))).append (memRead8 c (a + 4#64))).append
      (memRead8 c (a + 3#64))).append (memRead8 c (a + 2#64))).append
      (memRead8 c (a + 1#64))).append (memRead8 c a) = memRead64 c a := by
    apply BitVec.eq_of_toNat_eq
    simp only [memRead64, memRead32, memRead16, memRead8, h3a, h5a, h6a, h7a, append_toNat]
    omega
  change EStateM.Result.ok (((((((((memRead8 c (a + 7#64)).append (memRead8 c (a + 6#64))).append
      (memRead8 c (a + 5#64))).append (memRead8 c (a + 4#64))).append
      (memRead8 c (a + 3#64))).append (memRead8 c (a + 2#64))).append
      (memRead8 c (a + 1#64))).append (memRead8 c a)), none) m = _
  rw [eqv]

private theorem execute_LD_RAM (base : Addr) (cr cw : Addr → Nat → Bool)
    (c : Lantern.Reference.Memory) (m : SailMachine) (s : CPU) (regBase dst : Reg)
    (hb : Board base cr cw m) (regs : RegistersAgree m s) (agree : RAMReadAgrees cr c m)
    (hwin : (s.reg regBase).toNat + 8 ≤ 2 ^ 64)
    (halign : (s.reg regBase).toNat % 8 = 0)
    (hcr : ∀ k < 8, cr (s.reg regBase + BitVec.ofNat 64 k) 1 = true) :
    (execute_LOAD 0#12 (.Regidx regBase) (.Regidx dst) false 8).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (memRead64 c (s.reg regBase))) := by
  let a := s.reg regBase
  have htr_data := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) hb.bare
  have hrg := run_readGpr m s regs regBase
  have hadr : (get_transformed_data_addr (.Regidx regBase) 0#64 (.Load .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    simp only [EStateM.run] at hrg htr_data
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hrg, htr_data, a]
  have hv_align : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    exact decide_eq_true (by change Int.ofNat (a.toNat % 8) = 0; rw [halign]; rfl)
  have hpage := split_page_8 m a halign
  have htr := translateAddr_bare_data m a (.Load .Data) (Or.inl rfl) hb.bare
  have hphys := hb.readPerm m a (fun _ _ => rfl) hcr halign hwin
  have hrb := readBytes8_ram cr c m a agree hwin hcr
  obtain ⟨st, hst1, hst2⟩ := hb.bare.status
  have hpriv := hb.bare.privilege
  have hmprv_eq : (_get_Mstatus_MPRV st = 1#1) = False := by
    have : _get_Mstatus_MPRV st = 0#1 := hst2
    rw [this]; decide
  have rram : (Functions.read_ram .Read_plain (.Physaddr a) 8 false).run m =
      .ok (memRead64 c a, ()) m := by
    simp only [EStateM.run] at hrb
    simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hrb, Functions.default_meta]
  have pa := hphys.attributes
  have pp := hphys.protection
  have pmmio := hphys.nonMMIO
  have hchk : (checked_mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) 8 false false false false).run m =
      .ok (.Ok (memRead64 c a, ())) m := by
    simp only [EStateM.run] at pa pp pmmio rram
    simp [checked_mem_read, check_pma_with_pmp_priority, SailME.run, PreSail.PreSailME.run,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, pa, pp, pmmio, rram,
      Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
      sys_misaligned_order_decreasing, read_kind_of_flags, untilFuelM, untilFuelM.go,
      PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zeroExtend]
  have hrd : (mem_read (.Load .Data) .PBMT_PMA (.Physaddr a) 8 false false false).run m =
      .ok (.Ok (memRead64 c a)) m := by
    simp only [EStateM.run] at hchk
    simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      hst1, hpriv, hmprv_eq, hchk]
  have hvr : (vmem_read (.Regidx regBase) 0#64 8 (.Load .Data) false false false).run m =
      .ok (.Ok (memRead64 c a)) m := by
    simp only [EStateM.run] at hadr hpage htr hrd
    simp [vmem_read, vmem_read_addr, translate_and_read_value, hadr, hpage, hv_align, htr, hrd,
      hst1, hpriv, hmprv_eq, effectivePrivilege, translationMode,
      Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      sys_misaligned_order_decreasing, bits_of_virtaddr, zeros,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend,
      SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get]
  have hwr := run_writeGpr m dst (memRead64 c a)
  simp only [EStateM.run] at hvr hwr
  have hassert : LeanRV64D.sail_assert ((8 : Int) ≤b ↑Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29" = EStateM.pure () := by
    simp [LeanRV64D.sail_assert, PreSail.sail_assert, Functions.xlen_bytes]; rfl
  have hext : extend_value false (memRead64 c a) = memRead64 c a := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  have hse : Sail.BitVec.signExtend (w' := 64) 0#12 = 0#64 := rfl
  simp [execute_LOAD, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    sign_extend, hse, hassert, hvr, hwr, hext, RETIRE_SUCCESS]; rfl

private theorem execute_SD_RAM (base : Addr) (cr cw : Addr → Nat → Bool)
    (m : SailMachine) (s : CPU) (regBase src : Reg)
    (hb : Board base cr cw m) (regs : RegistersAgree m s)
    (hwin : (s.reg regBase).toNat + 8 ≤ 2 ^ 64)
    (halign : (s.reg regBase).toNat % 8 = 0)
    (hcw : ∀ k < 8, cw (s.reg regBase + BitVec.ofNat 64 k) 1 = true) :
    (execute_STORE 0#12 (.Regidx src) (.Regidx regBase) 8).run m =
      .ok (.Retire_Success ()) (putByteList m (storeBytes (s.reg regBase) (n := 8) (s.reg src))) := by
  let a := s.reg regBase
  let v := s.reg src
  have htr_data := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) hb.bare
  have hrg_base := run_readGpr m s regs regBase
  have hadr : (get_transformed_data_addr (.Regidx regBase) 0#64 (.Store .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    simp only [EStateM.run] at hrg_base htr_data
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hrg_base, htr_data, a]
  have hv_align : is_aligned_vaddr (.Virtaddr a) 8 = true := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    exact decide_eq_true (by change Int.ofNat (a.toNat % 8) = 0; rw [halign]; rfl)
  have hpage := split_page_8 m a halign
  have htr := translateAddr_bare_data m a (.Store .Data) (Or.inr rfl) hb.bare
  have hphys := hb.writePerm m a (fun _ _ => rfl) hcw halign hwin
  obtain ⟨st, hst1, hst2⟩ := hb.bare.status
  have hpriv := hb.bare.privilege
  have hmprv_eq : (_get_Mstatus_MPRV st = 1#1) = False := by
    have : _get_Mstatus_MPRV st = 0#1 := hst2
    rw [this]; decide
  have write_ram_eq : (Functions.write_ram .Write_plain (.Physaddr a) 8 v ()).run m =
      .ok true (putByteList m (storeBytes a (n := 8) v)) := by
    have hbyte_eq : ∀ k : Nat, k < 8 →
        Sail.BitVec.extractLsb v (8 * k + 7) (8 * k) = BitVec.ofNat 8 (v.toNat >>> (8 * k)) := by
      intro k hk
      ext i hi
      simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getElem_eq_testBit_toNat]
      simp [Nat.add_comm]
    have hb0 : Sail.BitVec.extractLsb v 7 0 = BitVec.ofNat 8 (v.toNat >>> (8 * 0)) := hbyte_eq 0 (by decide)
    have hb1 : Sail.BitVec.extractLsb v 15 8 = BitVec.ofNat 8 (v.toNat >>> (8 * 1)) := hbyte_eq 1 (by decide)
    have hb2 : Sail.BitVec.extractLsb v 23 16 = BitVec.ofNat 8 (v.toNat >>> (8 * 2)) := hbyte_eq 2 (by decide)
    have hb3 : Sail.BitVec.extractLsb v 31 24 = BitVec.ofNat 8 (v.toNat >>> (8 * 3)) := hbyte_eq 3 (by decide)
    have hb4 : Sail.BitVec.extractLsb v 39 32 = BitVec.ofNat 8 (v.toNat >>> (8 * 4)) := hbyte_eq 4 (by decide)
    have hb5 : Sail.BitVec.extractLsb v 47 40 = BitVec.ofNat 8 (v.toNat >>> (8 * 5)) := hbyte_eq 5 (by decide)
    have hb6 : Sail.BitVec.extractLsb v 55 48 = BitVec.ofNat 8 (v.toNat >>> (8 * 6)) := hbyte_eq 6 (by decide)
    have hb7 : Sail.BitVec.extractLsb v 63 56 = BitVec.ofNat 8 (v.toNat >>> (8 * 7)) := hbyte_eq 7 (by decide)
    simp only [Functions.write_ram, PreSail.sail_mem_write, PreSail.writeBytes,
      PreSail.writeByte, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    simp only [storeBytes, List.range_succ, List.range_zero, List.map_nil, List.map_cons,
      putByteList, List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
    rw [← hb0, ← hb1, ← hb2, ← hb3, ← hb4, ← hb5, ← hb6, ← hb7]
    rfl
  have hext64 : Sail.BitVec.extractLsb v 63 0 = v := by
    ext i hi; simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  have pa := hphys.attributes
  have pp := hphys.protection
  have pmmior := hphys.nonMMIO_r
  have pmmiow := hphys.nonMMIO_w
  have chk_wr : (checked_mem_write (.Physaddr a) 8 v (.Store .Data) .PBMT_PMA .Machine () false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at pa pp pmmior pmmiow write_ram_eq
    simp [checked_mem_write, check_pma_with_pmp_priority, SailME.run, PreSail.PreSailME.run,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, pa, pp, pmmiow,
      Functions.split_misaligned, Functions.bits_of_physaddr,
      Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
      untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl, hext64, write_ram_eq]
  have mem_wr : (mem_write_value (.Physaddr a) 8 v (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at chk_wr
    simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      hst1, hpriv, hmprv_eq, chk_wr]
  have mem_ea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok ()) m := by
    simp only [EStateM.run] at pa pp
    simp [mem_write_ea, check_pma_with_pmp_priority, SailME.run, PreSail.PreSailME.run,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, pa, pp,
      Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
      sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
      PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, hst1, hpriv, hmprv_eq]
  have hvw : (vmem_write (.Regidx regBase) 0#64 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a (n := 8) v)) := by
    simp only [EStateM.run] at hadr hpage htr mem_ea mem_wr
    simp [vmem_write, vmem_write_addr, hadr, hpage, hv_align, htr, mem_ea, mem_wr,
      hext64, hst1, hpriv, hmprv_eq, effectivePrivilege, translationMode,
      Functions.not, show (Privilege.Machine == .Machine) = true from rfl,
      sys_misaligned_order_decreasing, bits_of_virtaddr, is_store_conditional,
      PreSail.sail_assert, LeanRV64D.sail_assert,
      SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get]
  have hrg_src := run_readGpr m s regs src
  have hassert : LeanRV64D.sail_assert ((8 : Int) ≤b ↑Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29" = EStateM.pure () := by
    simp [LeanRV64D.sail_assert, PreSail.sail_assert, Functions.xlen_bytes]; rfl
  have hse : Sail.BitVec.signExtend (w' := 64) 0#12 = 0#64 := rfl
  change Sail.BitVec.extractLsb (s.reg src) 63 0 = s.reg src at hext64
  change vmem_write (.Regidx regBase) 0#64 8 (s.reg src) (.Store .Data) false false false m =
    .ok (.Ok true) (putByteList m (storeBytes (s.reg regBase) (n := 8) (s.reg src))) at hvw
  simp only [EStateM.run] at hrg_src
  simp only [execute_STORE, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, hassert, sign_extend, hse]
  simp [ExceptT.run, ExceptT.mk, ExceptT.pure, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    Functor.map, EStateM.map, hrg_src, hext64, hvw, RETIRE_SUCCESS]

/-! ### Linked Halfwords & Words (`< 50`) -/

private theorem lh_00 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 0 = 0x6110#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_02 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 2 = 0x56fd#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lw_04 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 4 = 0x00d61763#32 := by
  simp [wordAt, paddedByte]; decide
private theorem lh_08 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 8 = 0x56fd#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_0a (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 10 = 0x9281#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_0c (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 12 = 0xe194#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_0e (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 14 = 0x4501#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_10 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 16 = 0x8082#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_12 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 18 = 0x86b2#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lw_14 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 20 = 0x00160713#32 := by
  simp [wordAt, paddedByte]; decide
private theorem lh_18 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 24 = 0x8305#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lw_1a (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 26 = 0x00d77963#32 := by
  simp [wordAt, paddedByte]; decide
private theorem lh_1e (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 30 = 0x86ba#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lw_20 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 32 = 0x02d657b3#32 := by
  simp [wordAt, paddedByte]; decide
private theorem lh_24 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 36 = 0x97b6#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lw_26 (b50 b51 : BitVec 8) : wordAt (paddedByte b50 b51) 38 = 0x0017d713#32 := by
  simp [wordAt, paddedByte]; decide
private theorem lh_2a (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 42 = 0xbfc5#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_2c (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 44 = 0xe194#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_2e (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 46 = 0x4501#16 := by
  simp [halfAt, paddedByte]; decide
private theorem lh_30 (b50 b51 : BitVec 8) : halfAt (paddedByte b50 b51) 48 = 0x8082#16 := by
  simp [halfAt, paddedByte]; decide

/-! ### Exact Decodes -/

private theorem dec_6110 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x6110#16).run m =
      .ok (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_creg_backwards]

private theorem dec_56fd (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x56fd#16).run m =
      .ok (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_encdec_reg_ok]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00d61763 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00d61763#32).run m =
      .ok (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_9281 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x9281#16).run m =
      .ok (.Make_instruction_C (.C_SRLI (32#6, ⟨5#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_creg_backwards]

private theorem dec_e194 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xe194#16).run m =
      .ok (.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨5#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_creg_backwards]

private theorem dec_4501 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m =
      .ok (.Make_instruction_C (.C_LI (0#6, .Regidx 10#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    run_encdec_reg_ok]

private theorem dec_86b2 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x86b2#16).run m =
      .ok (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00160713 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00160713#32).run m =
      .ok (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_8305 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8305#16).run m =
      .ok (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb,
    encdec_creg_backwards]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_00d77963 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00d77963#32).run m =
      .ok (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_86ba (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x86ba#16).run m =
      .ok (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 14#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem run_extM_ok (m : SailMachine)
    (hm : ∃ mv : Addr, m.regs.get? .misa = some mv ∧ _get_Misa_M mv = 1#1) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  obtain ⟨mv, hmv1, hmv2⟩ := hm
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m hmv1, hmv2] <;> rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_02d657b3 (m : SailMachine) (hb : BareMachine m)
    (hm : ∃ mv : Addr, m.regs.get? .misa = some mv ∧ _get_Misa_M mv = 1#1) :
    (encdec_backwards 0x02d657b3#32).run m =
      .ok (.Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, run_extM_ok m hm, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_97b6 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x97b6#16).run m =
      .ok (.Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_0017d713 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0017d713#32).run m =
      .ok (.Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_bfc5 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0xbfc5#16).run m =
      .ok (.Make_instruction_C (.C_J (0x7f8#11))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ### Generic Execution Lemmas for `DIV`, `JAL`, `BNE`, `BGEU` -/

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    have hlt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]

private theorem exec_JAL_zreg (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 21) (link : Addr) (hnext : m.regs.get? .nextPC = some link)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_J (.JAL (imm, zreg)))).run m =
      .ok (.Retire_Success ()) (setNextPC m (s.pc + imm.signExtend 64)) := by
  have hgnp : (get_next_pc ()).run m = .ok link m := run_readRegister m hnext
  have hzreg : (wX_bits zreg link).run (setNextPC m (s.pc + imm.signExtend 64)) =
      .ok () (setNextPC m (s.pc + imm.signExtend 64)) := by
    simpa [zreg, zero_extend, Sail.BitVec.zeroExtend, writeGpr] using
      run_writeGpr (setNextPC m (s.pc + imm.signExtend 64)) 0#5 link
  simp only [executeSupported, executeScalar, Option.getD_some, execute_JAL,
    run_bind, hgnp, run_readRegister m hagree.pc, sign_extend, Sail.BitVec.signExtend,
    run_jump_to _ _ hb haligned, hzreg, run_pure]

private theorem exec_BNE (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs2 rs1 : Reg)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)))).run m =
      .ok (.Retire_Success ())
        (if s.reg rs1 ≠ s.reg rs2 then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  by_cases hne : s.reg rs1 ≠ s.reg rs2
  · simp [executeSupported, executeScalar, execute_BTYPE, run_readGpr m s hagree,
      run_readRegister m hagree.pc, sign_extend, Sail.BitVec.signExtend,
      run_jump_to _ _ hb haligned, hne]
  · have heq : s.reg rs1 = s.reg rs2 := Classical.not_not.mp hne
    simp [executeSupported, executeScalar, execute_BTYPE, run_readGpr m s hagree,
      RETIRE_SUCCESS, heq]

private theorem exec_BGEU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs2 rs1 : Reg)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  by_cases hge : (s.reg rs2).toNat ≤ (s.reg rs1).toNat
  · have hz : zopz0zKzJ_u (s.reg rs1) (s.reg rs2) = true := by
      simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_le.mpr hge)
    simp [executeSupported, executeScalar, execute_BTYPE, run_readGpr m s hagree,
      hz, run_readRegister m hagree.pc, sign_extend, Sail.BitVec.signExtend,
      run_jump_to _ _ hb haligned, hge]
  · have hz : zopz0zKzJ_u (s.reg rs1) (s.reg rs2) = false := by
      simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_le.mp hge)
    simp [executeSupported, executeScalar, execute_BTYPE, run_readGpr m s hagree,
      hz, RETIRE_SUCCESS, hge]

/-! ### Step Lemmas Across All 20 Instructions -/

private theorem retire_direct_gen (m m2 : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (bytes : Nat) (ins : instruction) (target : Addr)
    (hexec : (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m2)
    (hnpc : m2.regs.get? .nextPC = some target) :
    (retireScalar bytes ins).run m = .ok true (setPC m2 target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
    hexec, run_pure, run_tick_pc _ _ hnpc]

private theorem retire_expanded_gen (m m2 : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (bytes : Nat) (ins exp : instruction) (target : Addr)
    (hexpand : (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs exp) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hexec : (executeSupported exp).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m2)
    (hnpc : m2.regs.get? .nextPC = some target) :
    (retireScalar bytes ins).run m = .ok true (setPC m2 target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
    hexpand, hexec, run_pure, run_tick_pc _ _ hnpc]

private theorem creg2_eq : creg2reg_idx ⟨2#3⟩ = .Regidx 10#5 := rfl
private theorem creg3_eq : creg2reg_idx ⟨3#3⟩ = .Regidx 11#5 := rfl
private theorem creg4_eq : creg2reg_idx ⟨4#3⟩ = .Regidx 12#5 := rfl
private theorem creg5_eq : creg2reg_idx ⟨5#3⟩ = .Regidx 13#5 := rfl
private theorem creg6_eq : creg2reg_idx ⟨6#3⟩ = .Regidx 14#5 := rfl

private theorem cregReg_2 : cregReg ⟨2#3⟩ = 10#5 := rfl
private theorem cregReg_3 : cregReg ⟨3#3⟩ = 11#5 := rfl

private theorem access_pc_even {base : Addr} {off : Nat}
    (hba : base.toNat % 4 = 0) (hin : base.toNat + 52 ≤ 2 ^ 64)
    (hoff : off < 52) (heven : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 :=
  pc_access_even base 52 off hba hin hoff heven


abbrev rootStep := _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep
abbrev RootWalk := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk

private theorem step_00 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m)
    (hpc : s.pc = base + 0#64)
    (hwin : (s.reg 10).toNat + 8 ≤ 2 ^ 64)
    (halign : (s.reg 10).toNat % 8 = 0)
    (hcr : ∀ k < 8, cr (s.reg 10 + BitVec.ofNat 64 k) 1 = true) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + 2#64 ∧
      s'.reg 12 = memRead64 s.mem (s.reg 10) ∧
      (∀ r : Reg, r ≠ 12#5 → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))
  let exp := instruction.Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 12#5, false, 8))
  let m1 := setNextPC m (s.pc + 2#64)
  let val := memRead64 s.mem (s.reg 10)
  let m' := setPC (writeGpr m1 12#5 val) (s.pc + 2#64)
  let s' := { writeRegCpu s 12#5 val with pc := s.pc + 2#64 }
  have hb1 : Board base cr cw m1 := board_pres_sys hboard (sysRegs_setNextPC m _)
  have h1ag : RegistersAgree m1 s := hagree.next _
  have h1ram : RAMReadAgrees cr s.mem m1 := ramReadAgrees_setNextPC hram
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [zero_extend, Sail.BitVec.zeroExtend, creg2_eq, creg4_eq]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 12#5 val) := by
    simpa [executeSupported, executeScalar, exp, val] using
      execute_LD_RAM base cr cw s.mem m1 s 10#5 12#5 hb1 h1ag h1ram hwin halign hcr
  have hret := retire_expanded_reg m s hagree 2 ins exp 12#5 val hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) 0 0x6110#16 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (fun _ => by decide) (lh_00 b50 b51)
    (by decide) (dec_6110 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 12#5 val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 12#5 val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, by
    change _ = {writeRegCpu s 12#5 (memRead64 s.mem (s.reg 10 + 0#64)) with pc := s.pc + 2#64}
    rw [BitVec.add_zero], system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc]
  · exact reg_writeRegCpu_self s (by decide) val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_c_li (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (off : Nat) (hw16 : BitVec 16) (imm : BitVec 6) (rd : Reg) (hrd0 : rd ≠ 0#5)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : ∀ b50 b51 : BitVec 8, halfAt (paddedByte b50 b51) off = hw16)
    (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_LI (imm, .Regidx rd)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_LI (imm, .Regidx rd))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + BitVec.ofNat 64 (off + 2) ∧
      s'.reg rd = imm.signExtend 64 ∧
      (∀ r : Reg, r ≠ rd → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx rd))
  let exp := instruction.Make_instruction_I (.ITYPE (imm.signExtend 12, zreg, .Regidx rd, .ADDI))
  let m1 := setNextPC m (s.pc + 2#64)
  let val := imm.signExtend 64
  let m' := setPC (writeGpr m1 rd val) (s.pc + 2#64)
  let s' := { writeRegCpu s rd val with pc := s.pc + 2#64 }
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 rd val) := by
    have hadd : (s.reg 0#5 + (imm.signExtend 12).signExtend 64) = imm.signExtend 64 := by
      have hz : s.reg 0#5 = 0#64 := by simp [CPU.reg]
      rw [hz, BitVec.zero_add]
      have hse_imm : ∀ b : BitVec 6, (b.signExtend 12).signExtend 64 = b.signExtend 64 := by decide
      exact hse_imm imm
    have h0 : zreg = .Regidx 0#5 := rfl
    simpa [exp, h0, hadd] using exec_ITYPE m1 s (hagree.next _) (imm.signExtend 12) 0#5 rd .ADDI
  have hret := retire_expanded_reg m s hagree 2 ins exp rd val hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off hw16 ins hagree
    hboard.toSailBoard hcl hpc (by omega) heven (fun _ => hoff4) (hw b50 b51) hrvc hdec hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr rd val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 rd val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, by simp [rootStep, _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep, SailData.cpuPut, SailData.cpuAdvance, s', writeRegCpu, hrd0, val], system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 off 2 hboard.inRange (by omega)]
  · exact reg_writeRegCpu_self s hrd0 val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_c_srli (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (off : Nat) (hw16 : BitVec 16) (sh : BitVec 6) (rsd : cregidx) (rd : Reg) (hrd0 : rd ≠ 0#5)
    (hcreg : creg2reg_idx rsd = .Regidx rd)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : ∀ b50 b51 : BitVec 8, halfAt (paddedByte b50 b51) off = hw16)
    (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok (.Make_instruction_C (.C_SRLI (sh, rsd))) m) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_SRLI (sh, rsd)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_SRLI (sh, rsd))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + BitVec.ofNat 64 (off + 2) ∧
      s'.reg rd = s.reg rd >>> sh.toNat ∧
      (∀ r : Reg, r ≠ rd → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_SRLI (sh, rsd))
  let exp := instruction.Make_instruction_S (.SHIFTIOP (sh, .Regidx rd, .Regidx rd, .SRLI))
  let m1 := setNextPC m (s.pc + 2#64)
  let val := s.reg rd >>> sh.toNat
  let m' := setPC (writeGpr m1 rd val) (s.pc + 2#64)
  let s' := { writeRegCpu s rd val with pc := s.pc + 2#64 }
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [hcreg]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 rd val) := by
    simpa [exp, val] using exec_SHIFTIOP m1 s (hagree.next _) sh rd rd .SRLI
  have hret := retire_expanded_reg m s hagree 2 ins exp rd val hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off hw16 ins hagree
    hboard.toSailBoard hcl hpc (by omega) heven (fun _ => hoff4) (hw b50 b51) hrvc hdec hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr rd val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 rd val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, by change _ = { writeRegCpu s (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg rsd) (s.reg (_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg rsd) >>> sh.toNat) with pc := s.pc + 2#64 }; simp only [_root_.Lantern.RISCV64.lantern_compute_epoch_at_slot.cregReg,hcreg];rfl, system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 off 2 hboard.inRange (by omega)]
  · exact reg_writeRegCpu_self s hrd0 val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_c_mv (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (off : Nat) (hw16 : BitVec 16) (rd rs2 : Reg) (hrd0 : rd ≠ 0#5)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : ∀ b50 b51 : BitVec 8, halfAt (paddedByte b50 b51) off = hw16)
    (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))) m) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + BitVec.ofNat 64 (off + 2) ∧
      s'.reg rd = s.reg rs2 ∧
      (∀ r : Reg, r ≠ rd → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))
  let exp := instruction.Make_instruction_R (.RTYPE (.Regidx rs2, zreg, .Regidx rd, .ADD))
  let m1 := setNextPC m (s.pc + 2#64)
  let val := s.reg rs2
  let m' := setPC (writeGpr m1 rd val) (s.pc + 2#64)
  let s' := { writeRegCpu s rd val with pc := s.pc + 2#64 }
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]; rfl
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) (writeGpr m1 rd val) := by
    have hadd : s.reg 0#5 + s.reg rs2 = s.reg rs2 := by
      have hz : s.reg 0#5 = 0#64 := by simp [CPU.reg]
      rw [hz, BitVec.zero_add]
    have h0 : zreg = .Regidx 0#5 := rfl
    simpa [exp, h0, hadd] using exec_RTYPE m1 s (hagree.next _) rs2 0#5 rd .ADD
  have hret := retire_expanded_reg m s hagree 2 ins exp rd val hexpand hexec
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off hw16 ins hagree
    hboard.toSailBoard hcl hpc (by omega) heven (fun _ => hoff4) (hw b50 b51) hrvc hdec hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr rd val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 rd val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, by simp [rootStep, _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep, SailData.cpuPut, SailData.cpuAdvance, s', writeRegCpu, hrd0, val], system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 off 2 hboard.inRange (by omega)]
  · exact reg_writeRegCpu_self s hrd0 val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_c_sd_a3_a1 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (off : Nat) (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff4 : off + 4 ≤ 52) (heven : off % 2 = 0)
    (hw : ∀ b50 b51 : BitVec 8, halfAt (paddedByte b50 b51) off = 0xe194#16)
    (hwin : (s.reg 11).toNat + 8 ≤ 2 ^ 64)
    (halign : (s.reg 11).toNat % 8 = 0)
    (hcw : ∀ k < 8, cw (s.reg 11 + BitVec.ofNat 64 k) 1 = true)
    (hdisj : ∀ (i k : Nat), i < 50 → k < 8 →
      base + BitVec.ofNat 64 i ≠ s.reg 11 + BitVec.ofNat 64 k) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨5#3⟩)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨5#3⟩))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = (putByteList m (storeBytes (s.reg 11) (n := 8) (s.reg 13))).mem ∧
      s'.mem = memWrite64 s.mem (s.reg 11) (s.reg 13) ∧
      s'.pc = base + BitVec.ofNat 64 (off + 2) ∧
      (∀ r : Reg, s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨5#3⟩))
  let exp := instruction.Make_instruction_S (.STORE (0#12, .Regidx 13#5, .Regidx 11#5, 8))
  let m1 := setNextPC m (s.pc + 2#64)
  let m2 := putByteList m1 (storeBytes (s.reg 11) (n := 8) (s.reg 13))
  let m' := setPC m2 (s.pc + 2#64)
  let s' := { s with pc := s.pc + 2#64, mem := memWrite64 s.mem (s.reg 11) (s.reg 13) }
  have hb1 : Board base cr cw m1 := board_pres_sys hboard (sysRegs_setNextPC m _)
  have h1ag : RegistersAgree m1 s := hagree.next _
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [zero_extend, Sail.BitVec.zeroExtend, creg3_eq, creg5_eq]
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) m2 := by
    simpa [executeSupported, executeScalar, exp, m2] using
      execute_SD_RAM base cr cw m1 s 11#5 13#5 hb1 h1ag hwin halign hcw
  have hnpc : m2.regs.get? .nextPC = some (s.pc + 2#64) := by
    change m1.regs.get? .nextPC = some (s.pc + 2#64)
    exact lookup_setNextPC m _
  have hret := retire_expanded_gen m m2 s hagree 2 ins exp (s.pc + 2#64) hexpand hexec hnpc
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) off 0xe194#16 ins hagree
    hboard.toSailBoard hcl hpc (by omega) heven (fun _ => hoff4) (hw b50 b51)
    (by decide) (dec_e194 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := by
    have hag2 : RegistersAgree m2 { s with mem := memWrite64 s.mem (s.reg 11) (s.reg 13) } := by
      refine ⟨h1ag.pc, h1ag.gprs⟩
    exact hag2.setPC (s.pc + 2#64)
  have system : SystemRegistersAgree m m' := sysRegs_trans (sysRegs_setNextPC m (s.pc + 2#64)) (sysRegs_setPC m2 _)
  have hb' : Board base cr cw m' :=
    board_pres_sys (board_putByteList hb1) (sysRegs_setPC _ _)
  have hload' : Loaded base m' := by
    change Loaded base (setPC m2 (s.pc + 2#64))
    obtain ⟨b50', b51', hcl'⟩ := loaded_putByteList_of_disjoint hwin ⟨b50, b51, hcl⟩ hdisj
    exact ⟨b50', b51', hcl'⟩
  have hram' : RAMReadAgrees cr s'.mem m' :=
    ramReadAgrees_setPC (storeBytes_agrees s.mem m1 (s.reg 11) (s.reg 13) hwin (ramReadAgrees_setNextPC hram))
  refine ⟨m', s', hstep, by
    change _ = {s with pc := s.pc + 2#64, mem := memWrite64 s.mem (s.reg 11 + 0#64) (s.reg 13)}
    rw [BitVec.add_zero], system, hag', hb', hload', hram', by rfl, by rfl, ?_, fun _ => rfl⟩
  simp [s', hpc, pc_add_eq base 52 off 2 hboard.inRange (by omega)]

private theorem step_04 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 4#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE)))) m' ∧
      s' = rootStep s (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = (if s.reg 12 ≠ s.reg 13 then base + 18#64 else base + 8#64) ∧
      (∀ r : Reg, s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))
  let tgt := s.pc + (14#13 : BitVec 13).signExtend 64
  have htgt : tgt = base + 18#64 := by
    simp only [tgt, hpc]; rw [BitVec.add_assoc]; apply congrArg (base + ·); decide
  have halign : Sail.BitVec.access tgt 0 = 0#1 := by
    rw [htgt]; exact access_pc_even hboard.baseAligned hboard.inRange (by decide) (by decide)
  let m1 := setNextPC m (s.pc + 4#64)
  let m2 := if s.reg 12 ≠ s.reg 13 then setNextPC m1 tgt else m1
  let nextpc := if s.reg 12 ≠ s.reg 13 then tgt else s.pc + 4#64
  let m' := setPC m2 nextpc
  let s' := { s with pc := nextpc }
  have hnpc : m2.regs.get? .nextPC = some nextpc := by
    dsimp only [m2, nextpc]; split
    · exact lookup_setNextPC m1 tgt
    · exact lookup_setNextPC m (s.pc + 4#64)
  have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 := by
    simpa [ins, m2, tgt] using exec_BNE m1 s (hagree.next _) (board_pres_sys hboard (sysRegs_setNextPC m _)).bare
      14#13 13#5 12#5 halign
  have hret := retire_direct_gen m m2 s hagree 4 ins nextpc hexec hnpc
  have hnrvc : isRVC (halfAt (paddedByte b50 b51) 4) = false := by
    simp [halfAt, paddedByte]; decide
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 4 0x00d61763#32 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (lw_04 b50 b51) hnrvc
    (dec_00d61763 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := by
    dsimp only [m', m2, nextpc, s']; split
    · exact ((hagree.next _).next tgt).setPC tgt
    · exact (hagree.next _).setPC _
  have hsys2 : SystemRegistersAgree m1 m2 := by
    dsimp only [m2]; split
    · exact sysRegs_setNextPC m1 tgt
    · exact fun _ _ => rfl
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _) (sysRegs_trans hsys2 (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hmem' : m'.mem = m.mem := by
    dsimp only [m', m2, m1]; split <;> rfl
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hmem']; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by
    intro p hp; rw [hmem']; exact hram p hp
  refine ⟨m', s', hstep, rfl, system, hag', hb', hload', hram', hmem', rfl, ?_, fun _ => rfl⟩
  dsimp only [s', nextpc]; split
  · exact htgt
  · rw [hpc]; exact pc_add_eq base 52 4 4 hboard.inRange (by decide)

private theorem step_14 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 20#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI)))) m' ∧
      s' = rootStep s (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + 24#64 ∧
      s'.reg 14 = s.reg 12 + 1#64 ∧
      (∀ r : Reg, r ≠ 14#5 → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))
  let m1 := setNextPC m (s.pc + 4#64)
  let val := s.reg 12 + 1#64
  let m' := setPC (writeGpr m1 14#5 val) (s.pc + 4#64)
  let s' := { writeRegCpu s 14#5 val with pc := s.pc + 4#64 }
  have hexec := exec_ITYPE m1 s (hagree.next _) 1#12 12#5 14#5 .ADDI
  have hret := retire_alu_reg m s hagree 4 ins 14#5 val (by simpa [ins, val] using hexec)
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 20 0x00160713#32 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (lw_14 b50 b51) (by simp [halfAt, paddedByte]; decide)
    (dec_00160713 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 14#5 val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 14#5 val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, rfl, system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 20 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_1a (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 26#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU)))) m' ∧
      s' = rootStep s (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = (if (s.reg 13).toNat ≤ (s.reg 14).toNat then base + 44#64 else base + 30#64) ∧
      (∀ r : Reg, s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))
  let tgt := s.pc + (18#13 : BitVec 13).signExtend 64
  have htgt : tgt = base + 44#64 := by
    simp only [tgt, hpc]; rw [BitVec.add_assoc]; apply congrArg (base + ·); decide
  have halign : Sail.BitVec.access tgt 0 = 0#1 := by
    rw [htgt]; exact access_pc_even hboard.baseAligned hboard.inRange (by decide) (by decide)
  let m1 := setNextPC m (s.pc + 4#64)
  let m2 := if (s.reg 13).toNat ≤ (s.reg 14).toNat then setNextPC m1 tgt else m1
  let nextpc := if (s.reg 13).toNat ≤ (s.reg 14).toNat then tgt else s.pc + 4#64
  let m' := setPC m2 nextpc
  let s' := { s with pc := nextpc }
  have hnpc : m2.regs.get? .nextPC = some nextpc := by
    dsimp only [m2, nextpc]; split
    · exact lookup_setNextPC m1 tgt
    · exact lookup_setNextPC m (s.pc + 4#64)
  have hexec : (executeSupported ins).run m1 = .ok (.Retire_Success ()) m2 := by
    simpa [ins, m2, tgt] using exec_BGEU m1 s (hagree.next _) (board_pres_sys hboard (sysRegs_setNextPC m _)).bare
      18#13 13#5 14#5 halign
  have hret := retire_direct_gen m m2 s hagree 4 ins nextpc hexec hnpc
  have hnrvc : isRVC (halfAt (paddedByte b50 b51) 26) = false := by
    simp [halfAt, paddedByte]; decide
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 26 0x00d77963#32 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (lw_1a b50 b51) hnrvc
    (dec_00d77963 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := by
    dsimp only [m', m2, nextpc, s']; split
    · exact ((hagree.next _).next tgt).setPC tgt
    · exact (hagree.next _).setPC _
  have hsys2 : SystemRegistersAgree m1 m2 := by
    dsimp only [m2]; split
    · exact sysRegs_setNextPC m1 tgt
    · exact fun _ _ => rfl
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _) (sysRegs_trans hsys2 (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hmem' : m'.mem = m.mem := by
    dsimp only [m', m2, m1]; split <;> rfl
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hmem']; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by
    intro p hp; rw [hmem']; exact hram p hp
  refine ⟨m', s', hstep, rfl, system, hag', hb', hload', hram', hmem', rfl, ?_, fun _ => rfl⟩
  dsimp only [s', nextpc]; split
  · exact htgt
  · rw [hpc]; exact pc_add_eq base 52 26 4 hboard.inRange (by decide)

private theorem step_20 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 32#64) (ha3 : s.reg 13 ≠ 0#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true)))) m' ∧
      s' = rootStep s (.Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + 36#64 ∧
      s'.reg 15 = BitVec.ofNat 64 ((s.reg 12).toNat / (s.reg 13).toNat) ∧
      (∀ r : Reg, r ≠ 15#5 → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true))
  let m1 := setNextPC m (s.pc + 4#64)
  let val := BitVec.ofNat 64 ((s.reg 12).toNat / (s.reg 13).toNat)
  let m' := setPC (writeGpr m1 15#5 val) (s.pc + 4#64)
  let s' := { writeRegCpu s 15#5 val with pc := s.pc + 4#64 }
  have hexec := exec_DIVU m1 s (hagree.next _) 13#5 12#5 15#5 ha3
  have hret := retire_alu_reg m s hagree 4 ins 15#5 val (by simpa [ins, val] using hexec)
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 32 0x02d657b3#32 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (lw_20 b50 b51) (by simp [halfAt, paddedByte]; decide)
    (dec_02d657b3 m hboard.bare hboard.misaM) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 15#5 val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 15#5 val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, by simp only [rootStep, _root_.Lantern.RISCV64.lantern_get_total_active_balance.cpuStep, ite_eq_right (show s.reg 13#5 ≠ 0#64 from ha3)];rfl, system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 32 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_24 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 36#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + 38#64 ∧
      s'.reg 15 = s.reg 15 + s.reg 13 ∧
      (∀ r : Reg, r ≠ 15#5 → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5))
  let exp := instruction.Make_instruction_R (.RTYPE (.Regidx 13#5, .Regidx 15#5, .Regidx 15#5, .ADD))
  let m1 := setNextPC m (s.pc + 2#64)
  let val := s.reg 15 + s.reg 13
  let m' := setPC (writeGpr m1 15#5 val) (s.pc + 2#64)
  let s' := { writeRegCpu s 15#5 val with pc := s.pc + 2#64 }
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]; rfl
  have hexec := exec_RTYPE m1 s (hagree.next _) 13#5 15#5 15#5 .ADD
  have hret := retire_expanded_reg m s hagree 2 ins exp 15#5 val hexpand (by simpa [exp, val] using hexec)
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) 36 0x97b6#16 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (fun _ => by decide) (lh_24 b50 b51)
    (by decide) (dec_97b6 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 15#5 val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 15#5 val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, rfl, system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 36 2 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_26 (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 38#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI)))) m' ∧
      s' = rootStep s (.Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + 42#64 ∧
      s'.reg 14 = s.reg 15 >>> 1 ∧
      (∀ r : Reg, r ≠ 14#5 → s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI))
  let m1 := setNextPC m (s.pc + 4#64)
  let val := s.reg 15 >>> 1
  let m' := setPC (writeGpr m1 14#5 val) (s.pc + 4#64)
  let s' := { writeRegCpu s 14#5 val with pc := s.pc + 4#64 }
  have hexec := exec_SHIFTIOP m1 s (hagree.next _) 1#6 15#5 14#5 .SRLI
  have hret := retire_alu_reg m s hagree 4 ins 14#5 val (by simpa [ins, val] using hexec)
  have hstep := stepScalar_of_base m m' s base 52 (paddedByte b50 b51) 38 0x0017d713#32 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (lw_26 b50 b51) (by simp [halfAt, paddedByte]; decide)
    (dec_0017d713 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).writeGpr 14#5 val).setPC _
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m _)
      (sysRegs_trans (sysRegs_writeGpr m1 14#5 val) (sysRegs_setPC _ _)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hm_eq : m'.mem = m.mem := by first | rfl | (dsimp [m', m1, setPC, writeGpr, setNextPC]; split <;> rfl)
  have hs_eq : s'.mem = s.mem := by first | rfl | (dsimp [s', writeRegCpu]; split <;> rfl)
  have hload' : Loaded base m' := ⟨b50, b51, by intro i hi; rw [hm_eq]; exact hcl i hi⟩
  have hram' : RAMReadAgrees cr s'.mem m' := by intro p hp; rw [hm_eq, hs_eq]; exact hram p hp
  refine ⟨m', s', hstep, rfl, system, hag', hb', hload', hram', hm_eq, hs_eq, ?_, ?_, ?_⟩
  · simp [s', hpc, pc_add_eq base 52 38 4 hboard.inRange (by decide)]
  · exact reg_writeRegCpu_self s (by decide) val
  · intro r hr; exact reg_writeRegCpu_other s hr val

private theorem step_2a (m : SailMachine) (s : CPU) (base : Addr) (cr cw : Addr → Nat → Bool)
    (hagree : RegistersAgree m s) (hboard : Board base cr cw m) (hload : Loaded base m)
    (hram : RAMReadAgrees cr s.mem m) (hpc : s.pc = base + 42#64) :
    ∃ (m' : SailMachine) (s' : CPU),
      stepScalar.run m = .ok (some (.Make_instruction_C (.C_J 0x7f8#11))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_J 0x7f8#11)) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ Board base cr cw m' ∧ Loaded base m' ∧
      RAMReadAgrees cr s'.mem m' ∧
      m'.mem = m.mem ∧ s'.mem = s.mem ∧ s'.pc = base + 26#64 ∧
      (∀ r : Reg, s'.reg r = s.reg r) := by
  obtain ⟨b50, b51, hcl⟩ := hload
  let ins := instruction.Make_instruction_C (.C_J 0x7f8#11)
  let exp := instruction.Make_instruction_J (.JAL (-16#21, zreg))
  let m1 := setNextPC m (s.pc + 2#64)
  let tgt := s.pc + (-16#21 : BitVec 21).signExtend 64
  have htgt : tgt = base + 26#64 := by
    simp only [tgt, hpc]; rw [BitVec.add_assoc]; apply congrArg (base + ·); decide
  have halign : Sail.BitVec.access tgt 0 = 0#1 := by
    rw [htgt]; exact access_pc_even hboard.baseAligned hboard.inRange (by decide) (by decide)
  let m2 := setNextPC m1 tgt
  let m' := setPC m2 tgt
  let s' := { s with pc := tgt }
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    dsimp only [executeSupported, executeScalar, ins, exp]
    simp [sign_extend, Sail.BitVec.signExtend]
  have hexec := exec_JAL_zreg m1 s (hagree.next _) (board_pres_sys hboard (sysRegs_setNextPC m (s.pc + 2#64))).bare
    (-16#21) (s.pc + 2#64) (lookup_setNextPC m (s.pc + 2#64)) halign
  have hnpc : m2.regs.get? .nextPC = some tgt := lookup_setNextPC m1 tgt
  have hret := retire_expanded_gen m m2 s hagree 2 ins exp tgt hexpand hexec hnpc
  have hstep := stepScalar_of_rvc m m' s base 52 (paddedByte b50 b51) 42 0xbfc5#16 ins hagree
    hboard.toSailBoard hcl hpc (by decide) (by decide) (fun _ => by decide) (lh_2a b50 b51)
    (by decide) (dec_bfc5 m hboard.bare) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).next tgt).setPC tgt
  have system : SystemRegistersAgree m m' := (sysRegs_trans (sysRegs_setNextPC m (s.pc + 2#64))
      (sysRegs_trans (sysRegs_setNextPC m1 tgt) (sysRegs_setPC m2 tgt)))
  have hb' : Board base cr cw m' := board_pres_sys hboard system
  have hram' : RAMReadAgrees cr s'.mem m' :=
    ramReadAgrees_setPC (ramReadAgrees_setNextPC (ramReadAgrees_setNextPC hram))
  have hm_eq : m'.mem = m.mem := rfl
  have hs_eq : s'.mem = s.mem := rfl
  have hreg_eq : ∀ r : Reg, s'.reg r = s.reg r := fun r => by simp [s', CPU.reg]
  exact ⟨m', s', hstep, rfl, system, hag', hb', ⟨b50, b51, hcl⟩, hram', hm_eq, hs_eq, htgt, hreg_eq⟩

/-! ### Contract Spec Verification (`eval_sd_li_ret`, `eval_loop`, `eval_entry`, `equal`, `publicTrace`, `nonVacuity`) -/

def fixEnv (e : Env) : Prop :=
  e.entryOffset = 0 ∧
  e.textBytes = bytes0.size ∧
  (e.board ↔ Board e.base e.canRead e.canWrite e.sail) ∧
  (e.view ↔ RegistersAgree e.sail e.cpu ∧ RAMReadAgrees e.canRead e.cpu.mem e.sail) ∧
  (e.placed ↔ e.base.toNat % 4 = 0 ∧ e.base.toNat + 52 ≤ 2 ^ 64) ∧
  (e.imageRead ↔ Loaded e.base e.sail) ∧
  e.execRun = FnRun e.canRead

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argList fixEnv

def stepBound (_m : Lantern.Reference.Memory) (_a : Args) : Nat := 394

private theorem lp64dPreserved_ne_scratch {r : Nat} (hr : r ∈ lp64dPreservedRegs) :
    BitVec.ofNat 5 r ≠ 10#5 ∧ BitVec.ofNat 5 r ≠ 11#5 ∧ BitVec.ofNat 5 r ≠ 12#5 ∧
    BitVec.ofNat 5 r ≠ 13#5 ∧ BitVec.ofNat 5 r ≠ 14#5 ∧ BitVec.ofNat 5 r ≠ 15#5 := by
  simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem canRead_data_of_adm {addrN : Nat} {canRead : Addr → Nat → Bool} (hfit : Fits addrN 8)
    (hperm : ∀ p, bytes addrN 8 p → canRead p 1 = true) :
    ∀ k < 8, canRead (BitVec.ofNat 64 addrN + BitVec.ofNat 64 k) 1 = true := by
  intro k hk
  apply hperm
  unfold Fits at hfit
  have ha_lt : addrN < 2 ^ 64 := by omega
  have hadd : (BitVec.ofNat 64 addrN + BitVec.ofNat 64 k).toNat = addrN + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Lantern.Contract.bytes Within
  rw [hadd]
  exact ⟨by omega, by omega⟩

private theorem canWrite_data_of_adm {addrN : Nat} {canWrite : Addr → Nat → Bool} (hfit : Fits addrN 8)
    (hperm : ∀ p, bytes addrN 8 p → canWrite p 1 = true) :
    ∀ k < 8, canWrite (BitVec.ofNat 64 addrN + BitVec.ofNat 64 k) 1 = true := by
  intro k hk
  apply hperm
  unfold Fits at hfit
  have ha_lt : addrN < 2 ^ 64 := by omega
  have hadd : (BitVec.ofNat 64 addrN + BitVec.ofNat 64 k).toNat = addrN + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold Lantern.Contract.bytes Within
  rw [hadd]
  exact ⟨by omega, by omega⟩

private theorem writable_disjoint_text {e : Env} {m0 : Lantern.Reference.Memory} {a : Args}
    (hadm : Contract.Admissible (argList a) (spec.stackBound .riscv64 m0 a)
      (spec.readable m0 a) (spec.writable m0 a) e m0)
    (htext : e.textBytes = 50) (hin : e.base.toNat + 52 ≤ 2 ^ 64)
    (hout_fit : Fits a.out 8) :
    ∀ (i k : Nat), i < 50 → k < 8 →
      e.base + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 k := by
  intro i k hi hk heq
  let p := BitVec.ofNat 64 a.out + BitVec.ofNat 64 k
  have hwritable : spec.writable m0 a p := by
    unfold spec; unfold Fits at hout_fit
    simp only [Lantern.Contract.bytes, Within]
    have ha_lt : a.out < 2 ^ 64 := by omega
    have hp_nat : p.toNat = a.out + k := by
      dsimp only [p]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.out + k < 2 ^ 64)]
    rw [hp_nat]; exact ⟨by omega, by omega⟩
  apply hadm.dataApart p hwritable
  unfold Contract.image Within
  change e.base.toNat ≤ p.toNat ∧ p.toNat < e.base.toNat + e.textBytes
  rw [show p = e.base + BitVec.ofNat 64 i from heq.symm, htext,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mem_after_putByteList_other (m : SailMachine) (a v p : Addr)
    (ha_win : a.toNat + 8 ≤ 2 ^ 64)
    (hdiff : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (putByteList m (storeBytes a (n := 8) v)).mem.get? p.toNat = m.mem.get? p.toNat := by
  let _ := ha_win
  have hkeep : ∀ (xs : List (Nat × BitVec 8)) (m0 : SailMachine),
      (∀ pair ∈ xs, pair.1 ≠ p.toNat) →
      (putByteList m0 xs).mem.get? p.toNat = m0.mem.get? p.toNat := by
    intro xs m0 hxs
    induction xs generalizing m0 with
    | nil => rfl
    | cons pair xs ih =>
      rcases pair with ⟨pa, pv⟩
      have hne : pa ≠ p.toNat := hxs (pa, pv) List.mem_cons_self
      rw [putByteList, List.foldl_cons]
      change (putByteList { m0 with mem := m0.mem.insert pa pv } xs).mem.get? p.toNat = _
      rw [ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]
      change ({ m0 with mem := m0.mem.insert pa pv }.mem)[p.toNat]? = m0.mem.get? p.toNat
      rw [Std.ExtHashMap.getElem?_insert]
      simp [hne]
  apply hkeep
  intro pair hp heq
  simp only [storeBytes, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨k, hk, rfl⟩
  apply hdiff k hk
  apply BitVec.eq_of_toNat_eq
  rw [← heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.toNat + k < 2 ^ 64)]

private theorem mem_after_putByteList_hit (m : SailMachine) (a v : Addr) (k : Nat)
    (hk : k < 8) (ha_win : a.toNat + 8 ≤ 2 ^ 64) :
    (putByteList m (storeBytes a (n := 8) v)).mem.get? (a + BitVec.ofNat 64 k).toNat =
      some (BitVec.ofNat 8 (v.toNat >>> (8 * k))) := by
  have hlt_k : a.toNat + k < 2 ^ 64 := by omega
  have hto : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt_k]
  have hkeep : ∀ (xs : List (Nat × BitVec 8)) (m0 : SailMachine) (t : Nat),
      (∀ pair ∈ xs, pair.1 ≠ t) →
      (putByteList m0 xs).mem.get? t = m0.mem.get? t := by
    intro xs m0 t hxs
    induction xs generalizing m0 with
    | nil => rfl
    | cons pair xs ih =>
      rcases pair with ⟨pa, pv⟩
      have hne : pa ≠ t := hxs (pa, pv) List.mem_cons_self
      rw [putByteList, List.foldl_cons]
      change (putByteList { m0 with mem := m0.mem.insert pa pv } xs).mem.get? t = _
      rw [ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]
      change ({ m0 with mem := m0.mem.insert pa pv }.mem)[t]? = m0.mem.get? t
      rw [Std.ExtHashMap.getElem?_insert]
      simp [hne]
  have hfold : ∀ (l : List Nat) (m0 : SailMachine),
      l.Nodup → k ∈ l →
      (putByteList m0 (l.map fun i => (a.toNat + i, BitVec.ofNat 8 (v.toNat >>> (8 * i))))).mem.get?
        (a.toNat + k) = some (BitVec.ofNat 8 (v.toNat >>> (8 * k))) := by
    intro l m0 hnd hmem
    induction l generalizing m0 with
    | nil => simp at hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with heq_k | htail
      · subst heq_k
        rw [List.map_cons, putByteList, List.foldl_cons]
        have hne : ∀ pair ∈ (xs.map fun i => (a.toNat + i, BitVec.ofNat 8 (v.toNat >>> (8 * i)))),
            pair.1 ≠ a.toNat + k := by
          intro pair hp heq1
          simp only [List.mem_map] at hp
          rcases hp with ⟨i, hi, rfl⟩
          have : i = k := by omega
          exact hnd.1 (this ▸ hi)
        change (putByteList { m0 with mem := m0.mem.insert (a.toNat + k) _ } _).mem.get? (a.toNat + k) = _
        rw [hkeep _ _ _ hne]
        change ({ m0 with mem := m0.mem.insert (a.toNat + k) _ }.mem)[a.toNat + k]? = _
        simp
      · rw [List.map_cons, putByteList, List.foldl_cons]
        exact ih { m0 with mem := m0.mem.insert (a.toNat + x) (BitVec.ofNat 8 (v.toNat >>> (8 * x))) } hnd.2 htail
  rw [hto]
  exact hfold (List.range 8) m List.nodup_range (List.mem_range.mpr hk)

private theorem memWrite64_hit_val (c : Lantern.Reference.Memory) (a v : Addr) (k : Nat)
    (hk : k < 8) (ha_win : a.toNat + 8 ≤ 2 ^ 64) :
    memWrite64 c a v (a + BitVec.ofNat 64 k) = BitVec.ofNat 8 (v.toNat >>> (8 * k)) := by
  have ha_fit : Fits a.toNat 8 := by unfold Fits; exact ha_win
  have heq : memWrite64 c a v (a + BitVec.ofNat 64 k) =
      memWrite64 c (BitVec.ofNat 64 a.toNat) (BitVec.ofNat 64 v.toNat) (addr (a.toNat + k)) := by
    have h1 : BitVec.ofNat 64 a.toNat = a := by simp
    have h2 : BitVec.ofNat 64 v.toNat = v := by simp
    have h3 : addr (a.toNat + k) = a + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.toNat + k < 2 ^ 64)]
    rw [h1, h2, h3]
  rw [heq]
  have hold := memWrite64_holdsU64 c a.toNat v.toNat ha_fit v.isLt
  -- Extract byte k directly from hold or memWrite8
  have hmem8_at : ∀ (m0 : Lantern.Reference.Memory) (i : Nat) (b : BitVec 8),
      memWrite8 m0 (BitVec.ofNat 64 (a.toNat + i)) b (addr (a.toNat + i)) = b := by
    intro m0 i b; simp [memWrite8, addr]
  have hmem8_ne : ∀ (m0 : Lantern.Reference.Memory) (i j : Nat) (b : BitVec 8),
      i < 8 → j < 8 → i ≠ j →
      memWrite8 m0 (BitVec.ofNat 64 (a.toNat + j)) b (addr (a.toNat + i)) = m0 (addr (a.toNat + i)) := by
    intro m0 i j b hi hj hij
    unfold memWrite8
    split
    · next heq =>
      exfalso; apply hij
      have := congrArg BitVec.toNat heq
      simp only [addr, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rfl
  have hrange : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  unfold memWrite64 writeByteList storeBytes
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt v.isLt, hrange,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
  match k with
  | 0 =>
    rw [hmem8_ne _ 0 7 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 0 6 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 0 5 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 0 4 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 0 3 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 0 2 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 0 1 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 1 =>
    rw [hmem8_ne _ 1 7 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 1 6 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 1 5 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 1 4 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 1 3 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 1 2 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 2 =>
    rw [hmem8_ne _ 2 7 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 2 6 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 2 5 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 2 4 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 2 3 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 3 =>
    rw [hmem8_ne _ 3 7 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 3 6 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 3 5 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 3 4 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 4 =>
    rw [hmem8_ne _ 4 7 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 4 6 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 4 5 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 5 =>
    rw [hmem8_ne _ 5 7 _ (by decide) (by decide) (by decide),
      hmem8_ne _ 5 6 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 6 =>
    rw [hmem8_ne _ 6 7 _ (by decide) (by decide) (by decide),
      hmem8_at]
  | 7 =>
    rw [hmem8_at]
  | n + 8 => omega

private theorem memStep_of_eq {cr : Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU}
    (_hm : m'.mem = m.mem) (hs : s'.mem = s.mem) (hram : RAMReadAgrees cr s'.mem m') :
    MemStep cr m m' s s' :=
  ⟨fun p _ => congrFun hs p, hram⟩

private theorem memStep_sd {cr : Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU}
    (a v : Addr) (ha_win : a.toNat + 8 ≤ 2 ^ 64)
    (hm : m'.mem = (putByteList m (storeBytes a (n := 8) v)).mem)
    (hs : s'.mem = memWrite64 s.mem a v)
    (hram_pre : RAMReadAgrees cr s.mem m)
    (hcr_hit : ∀ k < 8, cr (a + BitVec.ofNat 64 k) 1 = true)
    (hram : RAMReadAgrees cr s'.mem m') :
    MemStep cr m m' s s' := by
  refine ⟨?_, hram⟩
  intro p hp
  by_cases hin : ∃ k < 8, p = a + BitVec.ofNat 64 k
  · rcases hin with ⟨k, hk, rfl⟩
    have hpre := hram_pre _ (hcr_hit k hk)
    have hpost := mem_after_putByteList_hit m a v k hk ha_win
    rw [hm, hpost, hpre] at hp
    injection hp with hval
    rw [hs, memWrite64_hit_val s.mem a v k hk ha_win, hval]
  · rw [hs, memWrite64_read_other s.mem a v p (fun k hk h => hin ⟨k, hk, h⟩)]

private theorem memStep_mem_eq_outside {cr : Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU}
    (hmem : MemStep cr m m' s s')
    (p : Addr) (hm : m'.mem.get? p.toNat = m.mem.get? p.toNat) :
    s'.mem p = s.mem p :=
  hmem.1 p hm

private theorem memStep_hit {cr : Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU}
    (hmem : MemStep cr m m' s s')
    (p : Addr) (hcr : cr p 1 = true) (b : BitVec 8)
    (hm : m'.mem.get? p.toNat = some b) :
    s'.mem p = b := by
  have h := hmem.2 p hcr
  rw [hm] at h
  injection h with hval
  exact hval.symm

private theorem dataBytes_eq_filter (e : Env) (write : Bool) (nAddr outAddr : Addr)
    (evs : List Event)
    (hacc : evs.flatMap Event.accesses =
      [{ write := false, address := nAddr, bytes := 8 },
       { write := true, address := outAddr, bytes := 8 }]) :
    Contract.dataBytes e write evs =
      ((List.range 8).map fun i => (if write then outAddr else nAddr) + BitVec.ofNat 64 i).filter
        fun p => !decide (Contract.stack e p) && !decide (Contract.image e p) := by
  unfold Contract.dataBytes
  rw [hacc]
  cases write <;> simp [DataAccess.addresses]

private theorem calls_eq_nil (e : Env) (evs : List Event)
    (htgt : ∀ ev ∈ evs, ev.target = none) :
    Contract.calls e evs = [] := by
  unfold Contract.calls
  induction evs with
  | nil => rfl
  | cons ev evs ih =>
    simp only [List.filterMap_cons]
    have ht1 : ev.target = none := htgt ev List.mem_cons_self
    rw [ht1]
    exact ih (fun x hx => htgt x (List.mem_cons_of_mem _ hx))

private theorem stackUse_eq_zero_of_events (e : Env) (evs : List Event)
    (hsp : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2) :
    Contract.stackUse e evs = 0 := by
  have hzeros : ∀ (l : List Event) (acc : Nat), acc = 0 →
      (∀ ev ∈ l, ev.sp = e.cpu.reg 2) →
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max acc = 0 := by
    intro l acc hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      · rw [hl x (List.mem_cons_self ..), BitVec.sub_self, hacc]; rfl
      · intro y hy; exact hl y (List.mem_cons_of_mem _ hy)
  unfold Contract.stackUse
  exact hzeros evs 0 rfl hsp

private theorem and_not1_of_even {x : Addr} (hx : x.toNat % 2 = 0) : x &&& ~~~(1 : Addr) = x := by
  have hmask : ~~~(1 : Addr) = 18446744073709551614#64 := by decide
  rw [hmask]; apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_and]
  cases i with
  | zero =>
    have hx0 : x[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hx]
    have hm0 : (18446744073709551614#64 : BitVec 64)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]; decide
    rw [hx0, hm0]; rfl
  | succ k =>
    have hm : (18446744073709551614#64 : BitVec 64)[k + 1] = true := by
      rw [← hmask, BitVec.getElem_not, BitVec.getElem_eq_testBit_toNat]
      simp [Nat.testBit_succ]
    rw [hm, Bool.and_true]

private theorem mask_not0_bit :
    ∀ j : Fin 64, j.val ≠ 0 → (18446744073709551614#64 : BitVec 64)[j.val] = true := by
  decide

private theorem dec_c_jr_ra (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x8082#16).run m =
      .ok (.Make_instruction_C (.C_JR (.Regidx 1#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

/-- Generic `c.jr ra` (`ret`, `0x8082`) step at any compressed return offset `off`. -/
private theorem returnStep (m : SailMachine) (s : CPU) (base : Addr) (textBytes : Nat)
    (byteAt : Nat → BitVec 8) (off : Nat)
    (hagree : RegistersAgree m s) (hboard : SailBoard base textBytes m)
    (hload : CodeLoaded base textBytes byteAt m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ textBytes) (heven : off % 2 = 0)
    (h4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → off + 4 ≤ textBytes)
    (hw : halfAt byteAt off = 0x8082#16)
    (hra : (s.reg 1).toNat % 2 = 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_JR (.Regidx 1#5)))) m' ∧
      s' = rootStep s (.Make_instruction_C (.C_JR (.Regidx 1#5))) ∧ SystemRegistersAgree m m' ∧
      RegistersAgree m' s' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      s'.pc = s.reg 1 ∧
      (∀ r, s'.reg r = s.reg r) := by
  let ins := instruction.Make_instruction_C (.C_JR (.Regidx 1#5))
  let exp := instruction.Make_instruction_J (.JALR (0#12, .Regidx 1#5, zreg))
  let m1 := setNextPC m (s.pc + BitVec.ofNat 64 2)
  let m2 := setNextPC m1 (s.reg 1)
  let m' := setPC m2 (s.reg 1)
  let s' := { s with pc := s.reg 1 }
  have haligned : Sail.BitVec.access (s.reg 1) 0 = 0#1 := by
    have hx0 : (s.reg 1#5)[0] = false := by
      change (s.reg 1)[0] = false
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    simp [Sail.BitVec.access, hx0]
  have hupd : Sail.BitVec.update (s.reg 1) 0 0#1 = s.reg 1 := by
    have hx0 : (s.reg 1#5)[0] = false := by
      change (s.reg 1)[0] = false
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    simp only [Sail.BitVec.update, Sail.BitVec.updateSubrange']
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [hx0]
    · simp [BitVec.getLsbD_eq_getElem hi, mask_not0_bit ⟨i, hi⟩ hi0]
  have hzreg : zreg = .Regidx 0#5 := rfl
  have hexpand : (executeSupported ins).run m1 = .ok (.ExecuteAs exp) m1 := by
    simp [executeSupported, executeScalar, ins, exp, zeros]
  have hb1 : BareMachine m1 := bare_of_sys hboard.bare (SystemRegistersAgree.setNextPC m _)
  have h1agree := hagree.next (s.pc + BitVec.ofNat 64 2)
  have hexec : (executeSupported exp).run m1 = .ok (.Retire_Success ()) m2 := by
    have hnext : (setNextPC m (s.pc + BitVec.ofNat 64 2)).regs.get? .nextPC = some (s.pc + BitVec.ofNat 64 2) :=
      lookup_setNextPC m _
    have hupd' : Sail.BitVec.update (s.reg 1#5) 0 0#1 = s.reg 1#5 := hupd
    have haligned' : Sail.BitVec.access (s.reg 1#5) 0 = 0#1 := haligned
    simp [executeSupported, executeScalar, execute_JALR, exp, update_elp_state,
      run_zicfilp_off m1 hb1, get_next_pc, run_readRegister m1 hnext,
      run_readGpr m1 s h1agree 1#5, sign_extend, Sail.BitVec.signExtend, hupd',
      run_jump_to m1 (s.reg 1#5) hb1 haligned', run_map, run_writeGpr (setNextPC m1 (s.reg 1#5)) 0#5 _,
      hzreg, writeGpr, m2]
  have hnpc : m2.regs.get? .nextPC = some (s.reg 1) := lookup_setNextPC m1 (s.reg 1)
  have hret : (retireScalar 2 ins).run m = .ok true m' := by
    dsimp only [m']
    simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
      show (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 2)) =
        .ok (.ExecuteAs exp) m1 from hexpand,
      show (executeSupported exp).run m1 = .ok (.Retire_Success ()) m2 from hexec,
      run_pure, run_tick_pc _ _ hnpc]
  have hstep := stepScalar_of_rvc m m' s base textBytes byteAt off 0x8082#16 ins hagree hboard hload hpc
    hoff heven h4 hw (by decide) (dec_c_jr_ra m hboard.bare) hret
  have hag' : RegistersAgree m' s' := ((hagree.next _).next (s.reg 1)).setPC (s.reg 1)
  have system : SystemRegistersAgree m m' :=
    sysRegs_trans (sysRegs_setNextPC m (s.pc + BitVec.ofNat 64 2))
      (sysRegs_trans (sysRegs_setNextPC m1 (s.reg 1)) (sysRegs_setPC m2 (s.reg 1)))
  refine ⟨m', s', hstep, ?_, system, hag', rfl, rfl, rfl, fun _ => rfl⟩
  change {s with pc := s.reg 1#5} = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)}
  rw [and_not1_of_even (show (s.reg 1#5).toNat % 2 = 0 from hra)]

def loopPCs (base : Addr) : Nat → List Addr
  | 0 => [base+26,base+44,base+46,base+48]
  | n+1 => [base+26,base+30,base+32,base+36,base+38,base+42] ++ loopPCs base n

def pcs (base : Addr) (n : Nat) : List Addr :=
  if n = 2^64-1 then [base,base+2,base+4,base+8,base+10,base+12,base+14,base+16]
  else [base,base+2,base+4,base+18,base+20,base+24] ++ loopPCs base (newtonCount n n ((n+1)/2))

private theorem eval_sd_li_ret (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (m : SailMachine) (s : CPU) (off : Nat) (hoff : off = 12 ∨ off = 44)
    (resVal : Nat) (_hresVal : resVal < 2 ^ 64)
    (hagree : RegistersAgree m s) (hboard : Board e.base e.canRead e.canWrite m)
    (hload : Loaded e.base m) (hram : RAMReadAgrees e.canRead s.mem m)
    (hpc : s.pc = e.base + BitVec.ofNat 64 off)
    (ha3 : s.reg 13 = BitVec.ofNat 64 resVal)
    (ha1 : s.reg 11 = BitVec.ofNat 64 a.out)
    (hra : (s.reg 1).toNat % 2 = 0)
    (hra_eq : s.reg 1 = e.cpu.reg 1)
    (hsp : s.reg 2 = e.cpu.reg 2)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hmem : ∀ p, s.mem p = m0 p)
    (hout_align : a.out % 8 = 0) (hout_fit : Fits a.out 8)
    (hcr_out : ∀ k < 8, e.canRead (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hcw_out : ∀ k < 8, e.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hdisj : ∀ (i k : Nat), i < 50 → k < 8 →
      e.base + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      FnRun e.canRead m s mf sf evs ∧
      RootWalk e.canRead 0 m s mf sf evs ∧
      SystemRegistersAgree m mf ∧
      evs.map Event.pc = [e.base + BitVec.ofNat 64 off,e.base + BitVec.ofNat 64 (off+2),e.base + BitVec.ofNat 64 (off+4)] ∧
      evs.length = 3 ∧
      evs.flatMap Event.accesses = [{ write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) ∧
      Contract.Returned e ⟨mf, sf⟩ ∧
      sf.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
      (∀ p, sf.mem p = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 resVal) p) := by
  have hoff4 : off + 4 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have heven : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hw_sd : ∀ b50 b51, halfAt (paddedByte b50 b51) off = 0xe194#16 := by
    rcases hoff with rfl | rfl
    · exact lh_0c
    · exact lh_2c
  have hw_li : ∀ b50 b51, halfAt (paddedByte b50 b51) (off + 2) = 0x4501#16 := by
    rcases hoff with rfl | rfl
    · exact lh_0e
    · exact lh_2e
  have hw_ret : ∀ b50 b51, halfAt (paddedByte b50 b51) (off + 4) = 0x8082#16 := by
    rcases hoff with rfl | rfl
    · exact lh_10
    · exact lh_30
  have hout_win : (s.reg 11).toNat + 8 ≤ 2 ^ 64 := by
    rw [ha1, BitVec.toNat_ofNat]; unfold Fits at hout_fit
    rw [Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hout_fit
  have hout_mod8 : (s.reg 11).toNat % 8 = 0 := by
    rw [ha1, BitVec.toNat_ofNat]; unfold Fits at hout_fit
    rw [Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hout_align
  have hcw' : ∀ k < 8, e.canWrite (s.reg 11 + BitVec.ofNat 64 k) 1 = true := by
    rw [ha1]; exact hcw_out
  have hcr' : ∀ k < 8, e.canRead (s.reg 11 + BitVec.ofNat 64 k) 1 = true := by
    rw [ha1]; exact hcr_out
  have hdisj' : ∀ i k, i < 50 → k < 8 → e.base + BitVec.ofNat 64 i ≠ s.reg 11 + BitVec.ofNat 64 k := by
    rw [ha1]; exact hdisj
  obtain ⟨m1, s1, hst1, eq1, sys1, hag1, hbd1, hld1, hram1, hmm1, hsm1, hpc1, hreg1⟩ :=
    step_c_sd_a3_a1 m s e.base e.canRead e.canWrite off hagree hboard hload hram hpc
      hoff4 heven hw_sd hout_win hout_mod8 hcw' hdisj'
  have hms1 : MemStep e.canRead m m1 s s1 :=
    memStep_sd (s.reg 11) (s.reg 13) hout_win hmm1 hsm1 hram hcr' hram1
  have hoff4_li : (off + 2) + 4 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have heven_li : (off + 2) % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  obtain ⟨m2, s2, hst2, eq2, sys2, hag2, hbd2, hld2, hram2, hmm2, hsm2, hpc2, ha0_2, hkeep2⟩ :=
    step_c_li m1 s1 e.base e.canRead e.canWrite (off + 2) 0x4501#16 0#6 10#5 (by decide)
      hag1 hbd1 hld1 hram1 hpc1 hoff4_li heven_li hw_li (by decide) (dec_4501 m1 hbd1.bare)
  have hms2 : MemStep e.canRead m1 m2 s1 s2 := memStep_of_eq hmm2 hsm2 hram2
  obtain ⟨b50, b51, hcl2⟩ := hld2
  have hoff2_ret : (off + 4) + 2 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have hoff4_ret : (off + 4) + 4 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have heven_ret : (off + 4) % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hra2 : (s2.reg 1).toNat % 2 = 0 := by
    rw [hkeep2 1 (by decide), hreg1 1]; exact hra
  obtain ⟨mf, sf, hst3, eq3, sys3, hagf, hmmf, hsmf, hpcf, hkeepf⟩ :=
    returnStep m2 s2 e.base 52 (paddedByte b50 b51) (off + 4) hag2 hbd2.toSailBoard hcl2
      hpc2 hoff2_ret heven_ret (fun _ => hoff4_ret) (hw_ret b50 b51) hra2
  have hramf : RAMReadAgrees e.canRead sf.mem mf := by
    intro p hp; rw [hmmf, hsmf]; exact hram2 p hp
  have hmsf : MemStep e.canRead m2 mf s2 sf := memStep_of_eq hmmf hsmf hramf
  have hrun : FnRun e.canRead m s mf sf
      [ { pc := s.pc, sp := s.reg 2, accesses := dataAccesses s (.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨5#3⟩))), target := none }
      , { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0#6, .Regidx 10#5))), target := none }
      , { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_C (.C_JR (.Regidx 1#5))), target := none } ] :=
    .step (by decide) hst1 hag1 hms1
      (.step (by decide) hst2 hag2 hms2
        (.ret (by decide) hst3 hagf hmsf))
  refine ⟨mf, sf, _, hrun, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine .step rfl rfl hst1 eq1 ⟨hag1,hram1⟩ ?_
    refine .step rfl rfl hst2 eq2 ⟨hag2,hram2⟩ ?_
    exact .done rfl hst3 eq3 ⟨hagf,hramf⟩
  · exact sysRegs_trans sys1 (sysRegs_trans sys2 (sys3))
  · simp only [List.map_cons,List.map_nil,hpc,hpc1,hpc2] <;> rfl
  · simp [dataAccesses, cregReg_3, zero_extend, Sail.BitVec.zeroExtend, show s.reg 11#5 = BitVec.ofNat 64 a.out from ha1]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨hsp, rfl⟩
    · exact ⟨by rw [hreg1 2, hsp], rfl⟩
    · exact ⟨by rw [hkeep2 2 (by decide), hreg1 2, hsp], rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [hpcf, hkeep2 1 (by decide), hreg1 1, hra_eq]
    · intro r hr
      obtain ⟨hne10, _, _, _, _, _⟩ := lp64dPreserved_ne_scratch hr
      rw [hkeepf _, hkeep2 _ hne10, hreg1 _]
      exact hpres r hr
  · rw [hkeepf 10, show s2.reg 10 = s2.reg 10#5 from rfl, ha0_2]; rfl
  · intro p
    rw [hsmf, hsm2, hsm1, ha1, ha3]
    have hc : s.mem = m0 := funext hmem
    rw [hc]

private theorem eval_sd_li_ret_det (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (m : SailMachine) (s : CPU) (off : Nat) (hoff : off = 12 ∨ off = 44)
    (resVal : Nat) (_hresVal : resVal < 2 ^ 64)
    (hagree : RegistersAgree m s) (hboard : Board e.base e.canRead e.canWrite m)
    (hload : Loaded e.base m) (hram : RAMReadAgrees e.canRead s.mem m)
    (hpc : s.pc = e.base + BitVec.ofNat 64 off)
    (ha3 : s.reg 13 = BitVec.ofNat 64 resVal)
    (ha1 : s.reg 11 = BitVec.ofNat 64 a.out)
    (hra : (s.reg 1).toNat % 2 = 0)
    (hra_eq : s.reg 1 = e.cpu.reg 1)
    (hsp : s.reg 2 = e.cpu.reg 2)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hmem : ∀ p, s.mem p = m0 p)
    (hout_align : a.out % 8 = 0) (hout_fit : Fits a.out 8)
    (hcr_out : ∀ k < 8, e.canRead (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hcw_out : ∀ k < 8, e.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hdisj : ∀ (i k : Nat), i < 50 → k < 8 →
      e.base + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 k)
    {mf : SailMachine} {sf : CPU} {evs : List Event} (hrun : FnRun e.canRead m s mf sf evs) :
    evs.length = 3 ∧
    evs.flatMap Event.accesses = [{ write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }] ∧
    (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) ∧
    Contract.Returned e ⟨mf, sf⟩ ∧
    sf.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
    (∀ p, sf.mem p = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 resVal) p) := by
  have hoff4 : off + 4 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have heven : off % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hw_sd : ∀ b50 b51, halfAt (paddedByte b50 b51) off = 0xe194#16 := by
    rcases hoff with rfl | rfl
    · exact lh_0c
    · exact lh_2c
  have hw_li : ∀ b50 b51, halfAt (paddedByte b50 b51) (off + 2) = 0x4501#16 := by
    rcases hoff with rfl | rfl
    · exact lh_0e
    · exact lh_2e
  have hw_ret : ∀ b50 b51, halfAt (paddedByte b50 b51) (off + 4) = 0x8082#16 := by
    rcases hoff with rfl | rfl
    · exact lh_10
    · exact lh_30
  have hout_win : (s.reg 11).toNat + 8 ≤ 2 ^ 64 := by
    rw [ha1, BitVec.toNat_ofNat]; unfold Fits at hout_fit
    rw [Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hout_fit
  have hout_mod8 : (s.reg 11).toNat % 8 = 0 := by
    rw [ha1, BitVec.toNat_ofNat]; unfold Fits at hout_fit
    rw [Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hout_align
  have hcw' : ∀ k < 8, e.canWrite (s.reg 11 + BitVec.ofNat 64 k) 1 = true := by
    rw [ha1]; exact hcw_out
  have hcr' : ∀ k < 8, e.canRead (s.reg 11 + BitVec.ofNat 64 k) 1 = true := by
    rw [ha1]; exact hcr_out
  have hdisj' : ∀ i k, i < 50 → k < 8 → e.base + BitVec.ofNat 64 i ≠ s.reg 11 + BitVec.ofNat 64 k := by
    rw [ha1]; exact hdisj
  obtain ⟨m1, s1, hst1, _, _, hag1, hbd1, hld1, hram1, hmm1, hsm1, hpc1, hreg1⟩ :=
    step_c_sd_a3_a1 m s e.base e.canRead e.canWrite off hagree hboard hload hram hpc
      hoff4 heven hw_sd hout_win hout_mod8 hcw' hdisj'
  obtain ⟨s1', evs1, hevs1, hag1', hms1', htail1⟩ := fnRun_step_inv (by decide) hst1 hrun
  have h1eq := registersAgree_unique hag1' hag1
  have hs1'_mem : s1'.mem = memWrite64 s.mem (s.reg 11) (s.reg 13) := by
    funext p
    by_cases hin : ∃ k < 8, p = s.reg 11 + BitVec.ofNat 64 k
    · rcases hin with ⟨k, hk, rfl⟩
      rw [memWrite64_hit_val s.mem (s.reg 11) (s.reg 13) k hk hout_win]
      apply memStep_hit hms1' _ (hcr' k hk)
      rw [hmm1]
      exact mem_after_putByteList_hit m (s.reg 11) (s.reg 13) k hk hout_win
    · rw [memWrite64_read_other s.mem (s.reg 11) (s.reg 13) p (fun k hk h => hin ⟨k, hk, h⟩)]
      apply memStep_mem_eq_outside hms1' p
      rw [hmm1]
      exact mem_after_putByteList_other m (s.reg 11) (s.reg 13) p hout_win (fun k hk h => hin ⟨k, hk, h⟩)
  have h1_agree_s1 : RegistersAgree m1 s1 := hag1
  have hs1'_sp : s1'.reg 2 = e.cpu.reg 2 := by rw [h1eq.2 2, hreg1 2, hsp]
  have hoff4_li : (off + 2) + 4 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have heven_li : (off + 2) % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  obtain ⟨m2, s2, hst2, _, _, hag2, hbd2, hld2, _, hmm2, hsm2, hpc2, ha0_2, hkeep2⟩ :=
    step_c_li m1 s1 e.base e.canRead e.canWrite (off + 2) 0x4501#16 0#6 10#5 (by decide)
      hag1 hbd1 hld1 hram1 hpc1 hoff4_li heven_li hw_li (by decide) (dec_4501 m1 hbd1.bare)
  obtain ⟨s2', evs2, hevs2, hag2', hms2', htail2⟩ := fnRun_step_inv (by decide) hst2 htail1
  have h2eq := registersAgree_unique hag2' hag2
  have hs2'_mem : s2'.mem = s1'.mem := by
    funext p; exact memStep_mem_eq_outside hms2' p (by rw [hmm2])
  have hs2'_sp : s2'.reg 2 = e.cpu.reg 2 := by
    rw [h2eq.2 2, hkeep2 2 (by decide), hreg1 2, hsp]
  have hoff2_ret : (off + 4) + 2 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have hoff4_ret : (off + 4) + 4 ≤ 52 := by rcases hoff with rfl | rfl <;> decide
  have heven_ret : (off + 4) % 2 = 0 := by rcases hoff with rfl | rfl <;> decide
  have hra2 : (s2.reg 1).toNat % 2 = 0 := by
    rw [hkeep2 1 (by decide), hreg1 1]; exact hra
  obtain ⟨b50, b51, hcl2⟩ := hld2
  obtain ⟨mf', sf', hst3, hagf', hmmf, _, hpcf', hkeepf'⟩ :=
    step_ret_ra m2 s2 e.base 52 (paddedByte b50 b51) (off + 4) hag2 hbd2.toSailBoard hcl2
      hpc2 hoff2_ret heven_ret (fun _ => hoff4_ret) (hw_ret b50 b51) hra2
  obtain ⟨hmf_eq, hevs3, hagf_sf, hmsf⟩ := fnRun_ret_inv (by decide) hst3 htail2
  subst hmf_eq
  have hfeq := registersAgree_unique hagf_sf hagf'
  have hsf_mem : sf.mem = s2'.mem := by
    funext p; exact memStep_mem_eq_outside hmsf p (by rw [hmmf])
  have hevs_eq : evs =
      [ { pc := s.pc, sp := s.reg 2, accesses := dataAccesses s (.Make_instruction_C (.C_SD (0#5, ⟨3#3⟩, ⟨5#3⟩))), target := none }
      , { pc := s1'.pc, sp := s1'.reg 2, accesses := dataAccesses s1' (.Make_instruction_C (.C_LI (0#6, .Regidx 10#5))), target := none }
      , { pc := s2'.pc, sp := s2'.reg 2, accesses := dataAccesses s2' (.Make_instruction_C (.C_JR (.Regidx 1#5))), target := none } ] := by
    rw [hevs1, hevs2, hevs3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hevs_eq]; rfl
  · rw [hevs_eq]; simp [dataAccesses, cregReg_3, zero_extend, Sail.BitVec.zeroExtend, show s.reg 11#5 = BitVec.ofNat 64 a.out from ha1]
  · intro ev hev
    rw [hevs_eq] at hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · exact ⟨hsp, rfl⟩
    · exact ⟨hs1'_sp, rfl⟩
    · exact ⟨hs2'_sp, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [hfeq.1, hpcf', hkeep2 1 (by decide), hreg1 1, hra_eq]
    · intro r hr
      obtain ⟨hne10, _, _, _, _, _⟩ := lp64dPreserved_ne_scratch hr
      rw [hfeq.2 _, hkeepf' _, hkeep2 _ hne10, hreg1 _]
      exact hpres r hr
  · rw [hfeq.2 10, hkeepf' 10, show s2.reg 10 = s2.reg 10#5 from rfl, ha0_2]; rfl
  · intro p
    rw [hsf_mem, hs2'_mem, hs1'_mem, ha1, ha3]
    have hc : s.mem = m0 := funext hmem
    rw [hc]

private theorem eval_loop (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (nVal : Nat) (hn_lt : nVal < 2 ^ 64 - 1)
    (m : SailMachine) (s : CPU) (xNat yNat : Nat)
    (hagree : RegistersAgree m s) (hboard : Board e.base e.canRead e.canWrite m)
    (hload : Loaded e.base m) (hram : RAMReadAgrees e.canRead s.mem m)
    (hpc : s.pc = e.base + 26#64)
    (_hx_lo : nVal.sqrt ≤ xNat) (hx_hi : xNat ≤ nVal) (hx_pos : 1 ≤ xNat)
    (hy_lo : nVal.sqrt ≤ yNat) (hy_hi : yNat ≤ (nVal + 1) / 2) (hy_pos : 1 ≤ yNat)
    (hstep_inv : xNat ≤ yNat → yNat = newtonStep nVal xNat ∨ xNat = nVal ∧ yNat = (nVal + 1) / 2)
    (ha2 : s.reg 12 = BitVec.ofNat 64 nVal)
    (ha3 : s.reg 13 = BitVec.ofNat 64 xNat)
    (ha4 : s.reg 14 = BitVec.ofNat 64 yNat)
    (ha1 : s.reg 11 = BitVec.ofNat 64 a.out)
    (hra : (s.reg 1).toNat % 2 = 0)
    (hra_eq : s.reg 1 = e.cpu.reg 1)
    (hsp : s.reg 2 = e.cpu.reg 2)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hmem : ∀ p, s.mem p = m0 p)
    (hout_align : a.out % 8 = 0) (hout_fit : Fits a.out 8)
    (hcr_out : ∀ k < 8, e.canRead (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hcw_out : ∀ k < 8, e.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hdisj : ∀ (i k : Nat), i < 50 → k < 8 →
      e.base + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) :
    ∃ (mf : SailMachine) (sf : CPU) (evs : List Event),
      FnRun e.canRead m s mf sf evs ∧
      RootWalk e.canRead 0 m s mf sf evs ∧
      SystemRegistersAgree m mf ∧
      evs.map Event.pc = loopPCs e.base (newtonCount nVal xNat yNat) ∧
      evs.length = 6 * newtonCount nVal xNat yNat + 4 ∧
      evs.flatMap Event.accesses = [{ write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) ∧
      Contract.Returned e ⟨mf, sf⟩ ∧
      sf.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
      (∀ p, sf.mem p = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (newtonRun nVal xNat yNat)) p) := by
  revert m s yNat hagree hboard hload hram hpc _hx_lo hx_hi hx_pos hy_lo hy_hi hy_pos hstep_inv
    ha2 ha3 ha4 ha1 hra hra_eq hsp hpres hmem
  refine Nat.strongRecOn xNat ?_
  intro xNat ih m s yNat hagree hboard hload hram hpc _hx_lo hx_hi hx_pos hy_lo hy_hi hy_pos hstep_inv
    ha2 ha3 ha4 ha1 hra hra_eq hsp hpres hmem
  have hx_lt64 : xNat < 2 ^ 64 := by omega
  have hy_lt64 : yNat < 2 ^ 64 := by omega
  have ha3_nat : (s.reg 13).toNat = xNat := by
    rw [ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt64]
  have ha4_nat : (s.reg 14).toNat = yNat := by
    rw [ha4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy_lt64]
  obtain ⟨m1, s1, hst1, eq1, sys1, hag1, hbd1, hld1, hram1, hmm1, hsm1, hpc1, hreg1⟩ :=
    step_1a m s e.base e.canRead e.canWrite hagree hboard hload hram hpc
  have hms1 : MemStep e.canRead m m1 s s1 := memStep_of_eq hmm1 hsm1 hram1
  by_cases hlt : yNat < xNat
  · have hge_false : ¬ ((s.reg 13).toNat ≤ (s.reg 14).toNat) := by rw [ha3_nat, ha4_nat]; omega
    have hpc1' : s1.pc = e.base + 30#64 := by rw [hpc1]; split; { next h => exfalso; exact hge_false (by simpa using h) }; { rfl }
    obtain ⟨m2, s2, hst2, eq2, sys2, hag2, hbd2, hld2, hram2, hmm2, hsm2, hpc2, ha3_2, hkeep2⟩ :=
      step_c_mv m1 s1 e.base e.canRead e.canWrite 30 0x86ba#16 13#5 14#5 (by decide)
        hag1 hbd1 hld1 hram1 hpc1' (by decide) (by decide) lh_1e (by decide) (dec_86ba m1 hbd1.bare)
    have hms2 : MemStep e.canRead m1 m2 s1 s2 := memStep_of_eq hmm2 hsm2 hram2
    have ha3_2_val : s2.reg 13 = BitVec.ofNat 64 yNat := by rw [show (13 : Reg) = 13#5 from rfl, ha3_2, hreg1 14#5, show (14#5 : Reg) = 14 from rfl, ha4]
    have ha3_2_nz : s2.reg 13 ≠ 0#64 := by
      intro hz
      have := congrArg BitVec.toNat hz
      rw [ha3_2_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy_lt64, show (0#64 : Addr).toNat = 0 from rfl] at this
      omega
    obtain ⟨m3, s3, hst3, eq3, sys3, hag3, hbd3, hld3, hram3, hmm3, hsm3, hpc3, ha5_3, hkeep3⟩ :=
      step_20 m2 s2 e.base e.canRead e.canWrite hag2 hbd2 hld2 hram2 hpc2 ha3_2_nz
    have hms3 : MemStep e.canRead m2 m3 s2 s3 := memStep_of_eq hmm3 hsm3 hram3
    have ha2_2 : s2.reg 12 = BitVec.ofNat 64 nVal := by rw [hkeep2 12 (by decide), hreg1 12, ha2]
    have ha5_3_val : s3.reg 15 = BitVec.ofNat 64 (nVal / yNat) := by
      rw [ha5_3, ha2_2, ha3_2_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nVal < 2 ^ 64), Nat.mod_eq_of_lt hy_lt64]
    obtain ⟨m4, s4, hst4, eq4, sys4, hag4, hbd4, hld4, hram4, hmm4, hsm4, hpc4, ha5_4, hkeep4⟩ :=
      step_24 m3 s3 e.base e.canRead e.canWrite hag3 hbd3 hld3 hram3 hpc3
    have hms4 : MemStep e.canRead m3 m4 s3 s4 := memStep_of_eq hmm4 hsm4 hram4
    have ha3_3 : s3.reg 13 = BitVec.ofNat 64 yNat := by rw [hkeep3 13 (by decide), ha3_2_val]
    have hy_sum_lt : yNat + nVal / yNat < 2 ^ 64 :=
      newtonStep_add_lt nVal yNat hn_lt hy_lo (by omega) hy_pos
    have ha5_4_val : s4.reg 15 = BitVec.ofNat 64 (nVal / yNat + yNat) := by
      rw [ha5_4, ha5_3_val, ha3_3]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nVal / yNat < 2 ^ 64), Nat.mod_eq_of_lt hy_lt64,
        Nat.mod_eq_of_lt (by omega : nVal / yNat + yNat < 2 ^ 64)]
    obtain ⟨m5, s5, hst5, eq5, sys5, hag5, hbd5, hld5, hram5, hmm5, hsm5, hpc5, ha4_5, hkeep5⟩ :=
      step_26 m4 s4 e.base e.canRead e.canWrite hag4 hbd4 hld4 hram4 hpc4
    have hms5 : MemStep e.canRead m4 m5 s4 s5 := memStep_of_eq hmm5 hsm5 hram5
    have ha4_5_val : s5.reg 14 = BitVec.ofNat 64 (newtonStep nVal yNat) := by
      rw [ha4_5, ha5_4_val]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nVal / yNat + yNat < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      have hlt_ns : (yNat + nVal / yNat) / 2 < 2 ^ 64 := by omega
      unfold newtonStep
      rw [show nVal / yNat + yNat = yNat + nVal / yNat from Nat.add_comm _ _,
        show (2 : Nat) ^ 1 = 2 from rfl, Nat.mod_eq_of_lt hlt_ns]
    obtain ⟨m6, s6, hst6, eq6, sys6, hag6, hbd6, hld6, hram6, hmm6, hsm6, hpc6, hkeep6⟩ :=
      step_2a m5 s5 e.base e.canRead e.canWrite hag5 hbd5 hld5 hram5 hpc5
    have hms6 : MemStep e.canRead m5 m6 s5 s6 := memStep_of_eq hmm6 hsm6 hram6
    have hy_next_lo : nVal.sqrt ≤ newtonStep nVal yNat := newtonStep_ge_sqrt nVal yNat hy_pos
    have hy_next_pos : 1 ≤ newtonStep nVal yNat := Nat.le_trans (sqrt_pos_of_pos (by omega)) hy_next_lo
    have hy_next_hi : newtonStep nVal yNat ≤ (nVal + 1) / 2 := by
      by_cases hgt : nVal.sqrt < yNat
      · have havg := newtonStep_le_avg_sqrt nVal yNat hgt
        have hsq : nVal.sqrt ≤ (nVal + 1) / 2 := sqrt_le_succ_div_two nVal
        omega
      · unfold newtonStep
        by_cases hy1 : yNat = 1
        · subst hy1; simp only [Nat.div_one]; omega
        · have hdiv2 : nVal / yNat ≤ nVal / 2 := Nat.div_le_div_left (by omega : 2 ≤ yNat) (by omega : 0 < 2)
          have hsq_hi : nVal.sqrt ≤ (nVal + 1) / 2 := sqrt_le_succ_div_two nVal
          omega
    have ha2_6 : s6.reg 12 = BitVec.ofNat 64 nVal := by
      rw [hkeep6 12, hkeep5 12 (by decide), hkeep4 12 (by decide), hkeep3 12 (by decide), ha2_2]
    have ha3_6 : s6.reg 13 = BitVec.ofNat 64 yNat := by
      rw [hkeep6 13, hkeep5 13 (by decide), hkeep4 13 (by decide), ha3_3]
    have ha4_6 : s6.reg 14 = BitVec.ofNat 64 (newtonStep nVal yNat) := by
      rw [hkeep6 14, ha4_5_val]
    have ha1_6 : s6.reg 11 = BitVec.ofNat 64 a.out := by
      rw [hkeep6 11, hkeep5 11 (by decide), hkeep4 11 (by decide), hkeep3 11 (by decide),
        hkeep2 11 (by decide), hreg1 11, ha1]
    have hra_eq6 : s6.reg 1 = e.cpu.reg 1 := by
      rw [hkeep6 1, hkeep5 1 (by decide), hkeep4 1 (by decide), hkeep3 1 (by decide),
        hkeep2 1 (by decide), hreg1 1, hra_eq]
    have hra6 : (s6.reg 1).toNat % 2 = 0 := by rw [hra_eq6, ← hra_eq]; exact hra
    have hsp6 : s6.reg 2 = e.cpu.reg 2 := by
      rw [hkeep6 2, hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2 (by decide),
        hkeep2 2 (by decide), hreg1 2, hsp]
    have hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      obtain ⟨_, _, _, hne13, hne14, hne15⟩ := lp64dPreserved_ne_scratch hr
      rw [hkeep6 _, hkeep5 _ hne14, hkeep4 _ hne15, hkeep3 _ hne15, hkeep2 _ hne13, hreg1 _]
      exact hpres r hr
    have hmem6 : ∀ p, s6.mem p = m0 p := by
      intro p; rw [hsm6, hsm5, hsm4, hsm3, hsm2, hsm1]; exact hmem p
    obtain ⟨mf, sf, evs', htail, walk', system', pcs', hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
      ih yNat hlt m6 s6 (newtonStep nVal yNat) hag6 hbd6 hld6 hram6 hpc6
        hy_lo (by omega) hy_pos hy_next_lo hy_next_hi hy_next_pos (fun _ => Or.inl rfl)
        ha2_6 ha3_6 ha4_6 ha1_6 hra6 hra_eq6 hsp6 hpres6 hmem6
    have hrun : FnRun e.canRead m s mf sf
        ( { pc := s.pc, sp := s.reg 2, accesses := dataAccesses s (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))), target := none }
        :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 14#5))), target := none }
        :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true))), target := none }
        :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5))), target := none }
        :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI))), target := none }
        :: { pc := s5.pc, sp := s5.reg 2, accesses := dataAccesses s5 (.Make_instruction_C (.C_J 0x7f8#11)), target := none }
        :: evs' ) :=
      .step (by decide) hst1 hag1 hms1
        (.step (by decide) hst2 hag2 hms2
          (.step (by decide) hst3 hag3 hms3
            (.step (by decide) hst4 hag4 hms4
              (.step (by decide) hst5 hag5 hms5
                (.step (by decide) hst6 hag6 hms6 htail)))))
    refine ⟨mf, sf, _, hrun, ?_, ?_, ?_, ?_, ?_, ?_, hret', ha0', ?_⟩
    · refine .step rfl rfl hst1 eq1 ⟨hag1,hram1⟩ ?_
      refine .step rfl rfl hst2 eq2 ⟨hag2,hram2⟩ ?_
      refine .step rfl rfl hst3 eq3 ⟨hag3,hram3⟩ ?_
      refine .step rfl rfl hst4 eq4 ⟨hag4,hram4⟩ ?_
      refine .step rfl rfl hst5 eq5 ⟨hag5,hram5⟩ ?_
      refine .step rfl rfl hst6 eq6 ⟨hag6,hram6⟩ ?_
      exact walk'
    · exact sysRegs_trans sys1 (sysRegs_trans sys2 (sysRegs_trans sys3 (sysRegs_trans sys4 (sysRegs_trans sys5 (sysRegs_trans sys6 (system'))))))
    · have hnc : newtonCount nVal xNat yNat = 1 + newtonCount nVal yNat (newtonStep nVal yNat) := by
        rw [newtonCount]; split; { rfl }; { next h => exact False.elim (h hlt) }
      simp only [List.map_cons,pcs',hpc,hpc1',hpc2,hpc3,hpc4,hpc5,hnc,Nat.add_comm 1,loopPCs] <;> rfl
    · simp only [List.length_cons, hlen']
      have hnc : newtonCount nVal xNat yNat = 1 + newtonCount nVal yNat (newtonStep nVal yNat) := by
        rw [newtonCount]; split; { rfl }; { next h => exact False.elim (h hlt) }
      rw [hnc]; omega
    · simpa [dataAccesses] using hacc'
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · exact ⟨hsp, rfl⟩
      · exact ⟨by rw [hreg1 2, hsp], rfl⟩
      · exact ⟨by rw [hkeep2 2 (by decide), hreg1 2, hsp], rfl⟩
      · exact ⟨by rw [hkeep3 2 (by decide), hkeep2 2 (by decide), hreg1 2, hsp], rfl⟩
      · exact ⟨by rw [hkeep4 2 (by decide), hkeep3 2 (by decide), hkeep2 2 (by decide), hreg1 2, hsp], rfl⟩
      · exact ⟨by rw [hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2 (by decide), hkeep2 2 (by decide), hreg1 2, hsp], rfl⟩
      · exact hevs' ev hev'
    · intro p
      have hnr : newtonRun nVal xNat yNat = newtonRun nVal yNat (newtonStep nVal yNat) := by
        rw [newtonRun]; split; { rfl }; { next h => exact False.elim (h hlt) }
      rw [hnr]; exact hmem' p
  · have hge_true : (s.reg 13).toNat ≤ (s.reg 14).toNat := by rw [ha3_nat, ha4_nat]; omega
    have hpc1' : s1.pc = e.base + 44#64 := by rw [hpc1]; split; { rfl }; { next h => exfalso; exact h (by simpa using hge_true) }
    have ha3_1 : s1.reg 13 = BitVec.ofNat 64 xNat := by rw [hreg1 13, ha3]
    have ha1_1 : s1.reg 11 = BitVec.ofNat 64 a.out := by rw [hreg1 11, ha1]
    have hra_eq1 : s1.reg 1 = e.cpu.reg 1 := by rw [hreg1 1, hra_eq]
    have hra1 : (s1.reg 1).toNat % 2 = 0 := by rw [hra_eq1, ← hra_eq]; exact hra
    have hsp1 : s1.reg 2 = e.cpu.reg 2 := by rw [hreg1 2, hsp]
    have hpres1 : ∀ r ∈ lp64dPreservedRegs, s1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hreg1 _]; exact hpres r hr
    have hmem1 : ∀ p, s1.mem p = m0 p := fun p => by rw [hsm1]; exact hmem p
    obtain ⟨mf, sf, evs', htail, walk', system', pcs', hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
      eval_sd_li_ret e m0 a m1 s1 44 (Or.inr rfl) xNat hx_lt64 hag1 hbd1 hld1 hram1 hpc1'
        ha3_1 ha1_1 hra1 hra_eq1 hsp1 hpres1 hmem1 hout_align hout_fit hcr_out hcw_out hdisj
    have hrun : FnRun e.canRead m s mf sf
        ( { pc := s.pc, sp := s.reg 2, accesses := dataAccesses s (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))), target := none }
        :: evs' ) :=
      .step (by decide) hst1 hag1 hms1 htail
    refine ⟨mf, sf, _, hrun, ?_, ?_, ?_, ?_, ?_, ?_, hret', ha0', ?_⟩
    · refine .step rfl rfl hst1 eq1 ⟨hag1,hram1⟩ ?_
      exact walk'
    · exact sysRegs_trans sys1 (system')
    · have hnc : newtonCount nVal xNat yNat = 0 := by rw [newtonCount]; split; { next h => exact False.elim (hlt h) }; { rfl }
      simp only [List.map_cons,hpc,hnc,pcs'] <;> rfl
    · simp only [List.length_cons, hlen']
      have hnc : newtonCount nVal xNat yNat = 0 := by rw [newtonCount]; split; { next h => exact False.elim (hlt h) }; { rfl }
      rw [hnc]
    · simpa [dataAccesses] using hacc'
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact ⟨hsp, rfl⟩
      · exact hevs' ev hev'
    · intro p
      have hnr : newtonRun nVal xNat yNat = xNat := by rw [newtonRun]; split; { next h => exact False.elim (hlt h) }; { rfl }
      rw [hnr]; exact hmem' p

private theorem eval_loop_step_det (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (nVal : Nat) (hn_lt : nVal < 2 ^ 64 - 1)
    (m : SailMachine) (s : CPU) (xNat yNat : Nat)
    (hagree : RegistersAgree m s) (hboard : Board e.base e.canRead e.canWrite m)
    (hload : Loaded e.base m) (hram : RAMReadAgrees e.canRead s.mem m)
    (hpc : s.pc = e.base + 26#64)
    (hx_hi : xNat ≤ nVal) (hx_pos : 1 ≤ xNat)
    (hy_lo : nVal.sqrt ≤ yNat) (hy_hi : yNat ≤ (nVal + 1) / 2) (hy_pos : 1 ≤ yNat)
    (hlt : yNat < xNat)
    (ha2 : s.reg 12 = BitVec.ofNat 64 nVal)
    (ha3 : s.reg 13 = BitVec.ofNat 64 xNat)
    (ha4 : s.reg 14 = BitVec.ofNat 64 yNat)
    (ha1 : s.reg 11 = BitVec.ofNat 64 a.out)
    (hra : (s.reg 1).toNat % 2 = 0)
    (hra_eq : s.reg 1 = e.cpu.reg 1)
    (hsp : s.reg 2 = e.cpu.reg 2)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hmem : ∀ p, s.mem p = m0 p)
    {mf : SailMachine} {sf : CPU} {evs : List Event} (hrun : FnRun e.canRead m s mf sf evs) :
    ∃ (m6 : SailMachine) (s6' : CPU) (evs6 : List Event)
      (ev1 ev2 ev3 ev4 ev5 ev6 : Event),
      evs = ev1 :: ev2 :: ev3 :: ev4 :: ev5 :: ev6 :: evs6 ∧
      ev1.accesses = [] ∧ ev2.accesses = [] ∧ ev3.accesses = [] ∧
      ev4.accesses = [] ∧ ev5.accesses = [] ∧ ev6.accesses = [] ∧
      ev1.sp = e.cpu.reg 2 ∧ ev1.target = none ∧
      ev2.sp = e.cpu.reg 2 ∧ ev2.target = none ∧
      ev3.sp = e.cpu.reg 2 ∧ ev3.target = none ∧
      ev4.sp = e.cpu.reg 2 ∧ ev4.target = none ∧
      ev5.sp = e.cpu.reg 2 ∧ ev5.target = none ∧
      ev6.sp = e.cpu.reg 2 ∧ ev6.target = none ∧
      RegistersAgree m6 s6' ∧ Board e.base e.canRead e.canWrite m6 ∧
      Loaded e.base m6 ∧ RAMReadAgrees e.canRead s6'.mem m6 ∧
      s6'.pc = e.base + 26#64 ∧
      nVal.sqrt ≤ newtonStep nVal yNat ∧
      newtonStep nVal yNat ≤ (nVal + 1) / 2 ∧
      1 ≤ newtonStep nVal yNat ∧
      s6'.reg 12 = BitVec.ofNat 64 nVal ∧
      s6'.reg 13 = BitVec.ofNat 64 yNat ∧
      s6'.reg 14 = BitVec.ofNat 64 (newtonStep nVal yNat) ∧
      s6'.reg 11 = BitVec.ofNat 64 a.out ∧
      (s6'.reg 1).toNat % 2 = 0 ∧
      s6'.reg 1 = e.cpu.reg 1 ∧
      s6'.reg 2 = e.cpu.reg 2 ∧
      (∀ r ∈ lp64dPreservedRegs, s6'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      (∀ p, s6'.mem p = m0 p) ∧
      FnRun e.canRead m6 s6' mf sf evs6 := by
  have hx_lt64 : xNat < 2 ^ 64 := by omega
  have hy_lt64 : yNat < 2 ^ 64 := by omega
  have ha3_nat : (s.reg 13).toNat = xNat := by
    rw [ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt64]
  have ha4_nat : (s.reg 14).toNat = yNat := by
    rw [ha4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy_lt64]
  obtain ⟨m1, s1, hst1, eq1, sys1, hag1, hbd1, hld1, hram1, hmm1, _, hpc1, hreg1⟩ :=
    step_1a m s e.base e.canRead e.canWrite hagree hboard hload hram hpc
  obtain ⟨s1', evs1, hevs1, hag1', hms1', htail1⟩ := fnRun_step_inv (by decide) hst1 hrun
  have h1eq := registersAgree_unique hag1' hag1
  have hs1'_mem : ∀ p, s1'.mem p = m0 p := fun p => by
    rw [memStep_mem_eq_outside hms1' p (by rw [hmm1])]; exact hmem p
  have hs1'_sp : s1'.reg 2 = e.cpu.reg 2 := by rw [h1eq.2 2, hreg1 2, hsp]
  have hge_false : ¬ ((s.reg 13).toNat ≤ (s.reg 14).toNat) := by rw [ha3_nat, ha4_nat]; omega
  have hpc1' : s1.pc = e.base + 30#64 := by
    rw [hpc1]; split; { next h => exfalso; exact hge_false (by simpa using h) }; { rfl }
  obtain ⟨m2, s2, hst2, eq2, sys2, hag2, hbd2, hld2, hram2, hmm2, _, hpc2, ha3_2, hkeep2⟩ :=
    step_c_mv m1 s1 e.base e.canRead e.canWrite 30 0x86ba#16 13#5 14#5 (by decide)
      hag1 hbd1 hld1 hram1 hpc1' (by decide) (by decide) lh_1e (by decide) (dec_86ba m1 hbd1.bare)
  obtain ⟨s2', evs2, hevs2, hag2', hms2', htail2⟩ := fnRun_step_inv (by decide) hst2 htail1
  have h2eq := registersAgree_unique hag2' hag2
  have ha3_2_val : s2.reg 13 = BitVec.ofNat 64 yNat := by
    rw [show (13 : Reg) = 13#5 from rfl, ha3_2, hreg1 14#5, show (14#5 : Reg) = 14 from rfl, ha4]
  have ha3_2_nz : s2.reg 13 ≠ 0#64 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [ha3_2_val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy_lt64, show (0#64 : Addr).toNat = 0 from rfl] at this
    omega
  obtain ⟨m3, s3, hst3, eq3, sys3, hag3, hbd3, hld3, hram3, hmm3, _, hpc3, ha5_3, hkeep3⟩ :=
    step_20 m2 s2 e.base e.canRead e.canWrite hag2 hbd2 hld2 hram2 hpc2 ha3_2_nz
  obtain ⟨s3', evs3, hevs3, hag3', hms3', htail3⟩ := fnRun_step_inv (by decide) hst3 htail2
  have h3eq := registersAgree_unique hag3' hag3
  have ha2_2 : s2.reg 12 = BitVec.ofNat 64 nVal := by rw [hkeep2 12 (by decide), hreg1 12, ha2]
  have ha5_3_val : s3.reg 15 = BitVec.ofNat 64 (nVal / yNat) := by
    rw [ha5_3, ha2_2, ha3_2_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : nVal < 2 ^ 64), Nat.mod_eq_of_lt hy_lt64]
  obtain ⟨m4, s4, hst4, eq4, sys4, hag4, hbd4, hld4, hram4, hmm4, _, hpc4, ha5_4, hkeep4⟩ :=
    step_24 m3 s3 e.base e.canRead e.canWrite hag3 hbd3 hld3 hram3 hpc3
  obtain ⟨s4', evs4, hevs4, hag4', hms4', htail4⟩ := fnRun_step_inv (by decide) hst4 htail3
  have h4eq := registersAgree_unique hag4' hag4
  have ha3_3 : s3.reg 13 = BitVec.ofNat 64 yNat := by rw [hkeep3 13 (by decide), ha3_2_val]
  have hy_sum_lt : yNat + nVal / yNat < 2 ^ 64 :=
    newtonStep_add_lt nVal yNat hn_lt hy_lo (by omega) hy_pos
  have ha5_4_val : s4.reg 15 = BitVec.ofNat 64 (nVal / yNat + yNat) := by
    rw [ha5_4, ha5_3_val, ha3_3]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : nVal / yNat < 2 ^ 64), Nat.mod_eq_of_lt hy_lt64,
      Nat.mod_eq_of_lt (by omega : nVal / yNat + yNat < 2 ^ 64)]
  obtain ⟨m5, s5, hst5, eq5, sys5, hag5, hbd5, hld5, hram5, hmm5, _, hpc5, ha4_5, hkeep5⟩ :=
    step_26 m4 s4 e.base e.canRead e.canWrite hag4 hbd4 hld4 hram4 hpc4
  obtain ⟨s5', evs5, hevs5, hag5', hms5', htail5⟩ := fnRun_step_inv (by decide) hst5 htail4
  have h5eq := registersAgree_unique hag5' hag5
  have ha4_5_val : s5.reg 14 = BitVec.ofNat 64 (newtonStep nVal yNat) := by
    rw [ha4_5, ha5_4_val]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : nVal / yNat + yNat < 2 ^ 64), Nat.shiftRight_eq_div_pow]
    have hlt_ns : (yNat + nVal / yNat) / 2 < 2 ^ 64 := by omega
    unfold newtonStep
    rw [show nVal / yNat + yNat = yNat + nVal / yNat from Nat.add_comm _ _,
      show (2 : Nat) ^ 1 = 2 from rfl, Nat.mod_eq_of_lt hlt_ns]
  obtain ⟨m6, s6, hst6, eq6, sys6, hag6, hbd6, hld6, _, hmm6, _, hpc6, hkeep6⟩ :=
    step_2a m5 s5 e.base e.canRead e.canWrite hag5 hbd5 hld5 hram5 hpc5
  obtain ⟨s6', evs6, hevs6, hag6', hms6', htail6⟩ := fnRun_step_inv (by decide) hst6 htail5
  have h6eq := registersAgree_unique hag6' hag6
  have hy_next_lo : nVal.sqrt ≤ newtonStep nVal yNat := newtonStep_ge_sqrt nVal yNat hy_pos
  have hy_next_pos : 1 ≤ newtonStep nVal yNat := Nat.le_trans (sqrt_pos_of_pos (by omega)) hy_next_lo
  have hy_next_hi : newtonStep nVal yNat ≤ (nVal + 1) / 2 := by
    by_cases hgt : nVal.sqrt < yNat
    · have havg := newtonStep_le_avg_sqrt nVal yNat hgt
      have hsq : nVal.sqrt ≤ (nVal + 1) / 2 := sqrt_le_succ_div_two nVal
      omega
    · unfold newtonStep
      by_cases hy1 : yNat = 1
      · subst hy1; simp only [Nat.div_one]; omega
      · have hdiv2 : nVal / yNat ≤ nVal / 2 := Nat.div_le_div_left (by omega : 2 ≤ yNat) (by omega : 0 < 2)
        have hsq_hi : nVal.sqrt ≤ (nVal + 1) / 2 := sqrt_le_succ_div_two nVal
        omega
  have hpc6' : s6'.pc = e.base + 26#64 := h6eq.1.trans hpc6
  have ha2_6' : s6'.reg 12 = BitVec.ofNat 64 nVal := by
    rw [h6eq.2 12, hkeep6 12, hkeep5 12 (by decide), hkeep4 12 (by decide), hkeep3 12 (by decide), ha2_2]
  have ha3_6' : s6'.reg 13 = BitVec.ofNat 64 yNat := by
    rw [h6eq.2 13, hkeep6 13, hkeep5 13 (by decide), hkeep4 13 (by decide), ha3_3]
  have ha4_6' : s6'.reg 14 = BitVec.ofNat 64 (newtonStep nVal yNat) := by
    rw [h6eq.2 14, hkeep6 14, ha4_5_val]
  have ha1_6' : s6'.reg 11 = BitVec.ofNat 64 a.out := by
    rw [h6eq.2 11, hkeep6 11, hkeep5 11 (by decide), hkeep4 11 (by decide), hkeep3 11 (by decide),
      hkeep2 11 (by decide), hreg1 11, ha1]
  have hra_eq6' : s6'.reg 1 = e.cpu.reg 1 := by
    rw [h6eq.2 1, hkeep6 1, hkeep5 1 (by decide), hkeep4 1 (by decide), hkeep3 1 (by decide),
      hkeep2 1 (by decide), hreg1 1, hra_eq]
  have hra6' : (s6'.reg 1).toNat % 2 = 0 := by rw [hra_eq6', ← hra_eq]; exact hra
  have hsp6' : s6'.reg 2 = e.cpu.reg 2 := by
    rw [h6eq.2 2, hkeep6 2, hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2 (by decide),
      hkeep2 2 (by decide), hreg1 2, hsp]
  have hpres6' : ∀ r ∈ lp64dPreservedRegs, s6'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    obtain ⟨_, _, _, hne13, hne14, hne15⟩ := lp64dPreserved_ne_scratch hr
    rw [h6eq.2 _, hkeep6 _, hkeep5 _ hne14, hkeep4 _ hne15, hkeep3 _ hne15, hkeep2 _ hne13, hreg1 _]
    exact hpres r hr
  have hmem6' : ∀ p, s6'.mem p = m0 p := by
    intro p
    rw [memStep_mem_eq_outside hms6' p (by rw [hmm6]),
      memStep_mem_eq_outside hms5' p (by rw [hmm5]),
      memStep_mem_eq_outside hms4' p (by rw [hmm4]),
      memStep_mem_eq_outside hms3' p (by rw [hmm3]),
      memStep_mem_eq_outside hms2' p (by rw [hmm2])]
    exact hs1'_mem p
  have hevs_all : evs =
      { pc := s.pc, sp := s.reg 2, accesses := dataAccesses s (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))), target := none }
      :: { pc := s1'.pc, sp := s1'.reg 2, accesses := dataAccesses s1' (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 14#5))), target := none }
      :: { pc := s2'.pc, sp := s2'.reg 2, accesses := dataAccesses s2' (.Make_instruction_D (.DIV (.Regidx 13#5, .Regidx 12#5, .Regidx 15#5, true))), target := none }
      :: { pc := s3'.pc, sp := s3'.reg 2, accesses := dataAccesses s3' (.Make_instruction_C (.C_ADD (.Regidx 15#5, .Regidx 13#5))), target := none }
      :: { pc := s4'.pc, sp := s4'.reg 2, accesses := dataAccesses s4' (.Make_instruction_S (.SHIFTIOP (1#6, .Regidx 15#5, .Regidx 14#5, .SRLI))), target := none }
      :: { pc := s5'.pc, sp := s5'.reg 2, accesses := dataAccesses s5' (.Make_instruction_C (.C_J 0x7f8#11)), target := none }
      :: evs6 := by
    rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6]
  refine ⟨m6, s6', evs6, _, _, _, _, _, _, hevs_all,
    rfl, rfl, rfl, rfl, rfl, rfl,
    hsp, rfl, hs1'_sp, rfl,
    by rw [h2eq.2 2, hkeep2 2 (by decide), hreg1 2, hsp], rfl,
    by rw [h3eq.2 2, hkeep3 2 (by decide), hkeep2 2 (by decide), hreg1 2, hsp], rfl,
    by rw [h4eq.2 2, hkeep4 2 (by decide), hkeep3 2 (by decide), hkeep2 2 (by decide), hreg1 2, hsp], rfl,
    by rw [h5eq.2 2, hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2 (by decide), hkeep2 2 (by decide), hreg1 2, hsp], rfl,
    hag6', hbd6, hld6, hms6'.2, hpc6',
    hy_next_lo, hy_next_hi, hy_next_pos,
    ha2_6', ha3_6', ha4_6', ha1_6', hra6', hra_eq6', hsp6', hpres6', hmem6', htail6⟩

private theorem eval_loop_det (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (nVal : Nat) (hn_lt : nVal < 2 ^ 64 - 1)
    (m : SailMachine) (s : CPU) (xNat yNat : Nat)
    (hagree : RegistersAgree m s) (hboard : Board e.base e.canRead e.canWrite m)
    (hload : Loaded e.base m) (hram : RAMReadAgrees e.canRead s.mem m)
    (hpc : s.pc = e.base + 26#64)
    (_hx_lo : nVal.sqrt ≤ xNat) (hx_hi : xNat ≤ nVal) (hx_pos : 1 ≤ xNat)
    (hy_lo : nVal.sqrt ≤ yNat) (hy_hi : yNat ≤ (nVal + 1) / 2) (hy_pos : 1 ≤ yNat)
    (hstep_inv : xNat ≤ yNat → yNat = newtonStep nVal xNat ∨ xNat = nVal ∧ yNat = (nVal + 1) / 2)
    (ha2 : s.reg 12 = BitVec.ofNat 64 nVal)
    (ha3 : s.reg 13 = BitVec.ofNat 64 xNat)
    (ha4 : s.reg 14 = BitVec.ofNat 64 yNat)
    (ha1 : s.reg 11 = BitVec.ofNat 64 a.out)
    (hra : (s.reg 1).toNat % 2 = 0)
    (hra_eq : s.reg 1 = e.cpu.reg 1)
    (hsp : s.reg 2 = e.cpu.reg 2)
    (hpres : ∀ r ∈ lp64dPreservedRegs, s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hmem : ∀ p, s.mem p = m0 p)
    (hout_align : a.out % 8 = 0) (hout_fit : Fits a.out 8)
    (hcr_out : ∀ k < 8, e.canRead (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hcw_out : ∀ k < 8, e.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 k) 1 = true)
    (hdisj : ∀ (i k : Nat), i < 50 → k < 8 →
      e.base + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 a.out + BitVec.ofNat 64 k)
    {mf : SailMachine} {sf : CPU} {evs : List Event} (hrun : FnRun e.canRead m s mf sf evs) :
    evs.length = 6 * newtonCount nVal xNat yNat + 4 ∧
    evs.flatMap Event.accesses = [{ write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }] ∧
    (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) ∧
    Contract.Returned e ⟨mf, sf⟩ ∧
    sf.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
    (∀ p, sf.mem p = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (newtonRun nVal xNat yNat)) p) := by
  revert m s yNat hagree hboard hload hram hpc _hx_lo hx_hi hx_pos hy_lo hy_hi hy_pos hstep_inv
    ha2 ha3 ha4 ha1 hra hra_eq hsp hpres hmem mf sf evs hrun
  refine Nat.strongRecOn xNat ?_
  intro xNat ih m s yNat hagree hboard hload hram hpc _hx_lo hx_hi hx_pos hy_lo hy_hi hy_pos hstep_inv
    ha2 ha3 ha4 ha1 hra hra_eq hsp hpres hmem mf sf evs hrun
  by_cases hlt : yNat < xNat
  · obtain ⟨m6, s6', evs6, ev1, ev2, ev3, ev4, ev5, ev6, hevs_all,
      ha1e, ha2e, ha3e, ha4e, ha5e, ha6e,
      hs1, ht1, hs2, ht2, hs3, ht3, hs4, ht4, hs5, ht5, hs6, ht6,
      hag6', hbd6, hld6, hram6', hpc6',
      hy_next_lo, hy_next_hi, hy_next_pos,
      ha2_6', ha3_6', ha4_6', ha1_6', hra6', hra_eq6', hsp6', hpres6', hmem6', htail6⟩ :=
      eval_loop_step_det e m0 a nVal hn_lt m s xNat yNat hagree hboard hload hram hpc hx_hi hx_pos
        hy_lo hy_hi hy_pos hlt ha2 ha3 ha4 ha1 hra hra_eq hsp hpres hmem hrun
    obtain ⟨hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
      ih yNat hlt m6 s6' (newtonStep nVal yNat) hag6' hbd6 hld6 hram6' hpc6'
        hy_lo (by omega) hy_pos hy_next_lo hy_next_hi hy_next_pos (fun _ => Or.inl rfl)
        ha2_6' ha3_6' ha4_6' ha1_6' hra6' hra_eq6' hsp6' hpres6' hmem6'
        htail6
    refine ⟨?_, ?_, ?_, hret', ha0', ?_⟩
    · rw [hevs_all]; simp only [List.length_cons, hlen']
      have hnc : newtonCount nVal xNat yNat = 1 + newtonCount nVal yNat (newtonStep nVal yNat) := by
        rw [newtonCount]; split; { rfl }; { next h => exact False.elim (h hlt) }
      rw [hnc]; omega
    · rw [hevs_all]
      simp only [List.flatMap_cons, ha1e, ha2e, ha3e, ha4e, ha5e, ha6e, List.nil_append]
      exact hacc'
    · intro ev hev
      rw [hevs_all] at hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev'
      · exact ⟨hs1, ht1⟩
      · exact ⟨hs2, ht2⟩
      · exact ⟨hs3, ht3⟩
      · exact ⟨hs4, ht4⟩
      · exact ⟨hs5, ht5⟩
      · exact ⟨hs6, ht6⟩
      · exact hevs' ev hev'
    · intro p
      have hnr : newtonRun nVal xNat yNat = newtonRun nVal yNat (newtonStep nVal yNat) := by
        rw [newtonRun]; split; { rfl }; { next h => exact False.elim (h hlt) }
      rw [hnr]; exact hmem' p
  · have hx_lt64 : xNat < 2 ^ 64 := by omega
    have hy_lt64 : yNat < 2 ^ 64 := by omega
    have ha3_nat : (s.reg 13).toNat = xNat := by
      rw [ha3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt64]
    have ha4_nat : (s.reg 14).toNat = yNat := by
      rw [ha4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy_lt64]
    obtain ⟨m1, s1, hst1, _, _, hag1, hbd1, hld1, _, hmm1, _, hpc1, hreg1⟩ :=
      step_1a m s e.base e.canRead e.canWrite hagree hboard hload hram hpc
    obtain ⟨s1', evs1, hevs1, hag1', hms1', htail1⟩ := fnRun_step_inv (by decide) hst1 hrun
    have h1eq := registersAgree_unique hag1' hag1
    have hs1'_mem : ∀ p, s1'.mem p = m0 p := fun p => by
      rw [memStep_mem_eq_outside hms1' p (by rw [hmm1])]; exact hmem p
    have hs1'_sp : s1'.reg 2 = e.cpu.reg 2 := by rw [h1eq.2 2, hreg1 2, hsp]
    have hge_true : (s.reg 13).toNat ≤ (s.reg 14).toNat := by rw [ha3_nat, ha4_nat]; omega
    have hpc1' : s1'.pc = e.base + 44#64 := h1eq.1.trans (by rw [hpc1]; split; { rfl }; { next h => exfalso; exact h (by simpa using hge_true) })
    have ha3_1' : s1'.reg 13 = BitVec.ofNat 64 xNat := by rw [h1eq.2 13, hreg1 13, ha3]
    have ha1_1' : s1'.reg 11 = BitVec.ofNat 64 a.out := by rw [h1eq.2 11, hreg1 11, ha1]
    have hra_eq1' : s1'.reg 1 = e.cpu.reg 1 := by rw [h1eq.2 1, hreg1 1, hra_eq]
    have hra1' : (s1'.reg 1).toNat % 2 = 0 := by rw [hra_eq1', ← hra_eq]; exact hra
    have hpres1' : ∀ r ∈ lp64dPreservedRegs, s1'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [h1eq.2 _, hreg1 _]; exact hpres r hr
    have hram1' : RAMReadAgrees e.canRead s1'.mem m1 := hms1'.2
    obtain ⟨hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
      eval_sd_li_ret_det e m0 a m1 s1' 44 (Or.inr rfl) xNat hx_lt64 hag1' hbd1 hld1 hram1' hpc1'
        ha3_1' ha1_1' hra1' hra_eq1' hs1'_sp hpres1' hs1'_mem hout_align hout_fit hcr_out hcw_out hdisj htail1
    rw [hevs1]
    refine ⟨?_, ?_, ?_, hret', ha0', ?_⟩
    · simp only [List.length_cons, hlen']
      have hnc : newtonCount nVal xNat yNat = 0 := by rw [newtonCount]; split; { next h => exact False.elim (hlt h) }; { rfl }
      rw [hnc]
    · simpa [dataAccesses] using hacc'
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact ⟨hsp, rfl⟩
      · exact hevs' ev hev'
    · intro p
      have hnr : newtonRun nVal xNat yNat = xNat := by rw [newtonRun]; split; { next h => exact False.elim (hlt h) }; { rfl }
      rw [hnr]; exact hmem' p

theorem eval_entry (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Contract.Admissible (argList a) (spec.stackBound .riscv64 m0 a)
      (spec.readable m0 a) (spec.writable m0 a) e m0)
    (hentry : spec.entry m0 a) :
    ∃ (f : Final) (evs : List Event),
      e.execRun e.sail e.cpu f.sail f.cpu evs ∧
      RootWalk e.canRead 0 e.sail e.cpu f.sail f.cpu evs ∧
      SystemRegistersAgree e.sail f.sail ∧
      evs.map Event.pc = pcs e.base (u64At m0 a.n) ∧
      evs.length = (if u64At m0 a.n = 2 ^ 64 - 1 then 8
        else 6 + 6 * newtonCount (u64At m0 a.n) (u64At m0 a.n) ((u64At m0 a.n + 1) / 2) + 4) ∧
      evs.flatMap Event.accesses =
        [{ write := false, address := BitVec.ofNat 64 a.n, bytes := 8 },
         { write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }] ∧
      (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) ∧
      Contract.Returned e f ∧
      f.cpu.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
      HoldsU64 f.cpu.mem a.out (ref (u64At m0 a.n)) ∧
      (∀ p, ¬spec.writable m0 a p → f.cpu.mem p = m0 p) := by
  rcases hfix with ⟨hent, htext, hb_iff, hv_iff, _, hl_iff, hexec⟩
  have hboard0 : Board e.base e.canRead e.canWrite e.sail := hb_iff.mp hadm.board
  obtain ⟨hagree0, hram0⟩ := hv_iff.mp hadm.view
  have hload0 : Loaded e.base e.sail := hl_iff.mp hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + 0#64 := by simpa [hent] using hadm.pc
  have harg0_lt : 0 < (argList a).length := by simp [argList]
  have harg1_lt : 1 < (argList a).length := by simp [argList]
  have ha0 : e.cpu.reg 10 = BitVec.ofNat 64 a.n := hadm.argRegs 0 harg0_lt
  have ha1 : e.cpu.reg 11 = BitVec.ofNat 64 a.out := hadm.argRegs 1 harg1_lt
  rcases hentry with ⟨hn_align, hout_align, hn_fit, hout_fit, _⟩
  have hcr_n := canRead_data_of_adm hn_fit hadm.readPerm
  have hcr_out := canRead_data_of_adm hout_fit (fun p hp => (hadm.writePerm p hp).1)
  have hcw_out := canWrite_data_of_adm hout_fit (fun p hp => (hadm.writePerm p hp).2)
  have hdisj := writable_disjoint_text hadm htext hboard0.inRange hout_fit
  have hn_win : (e.cpu.reg 10).toNat + 8 ≤ 2 ^ 64 := by
    rw [ha0, BitVec.toNat_ofNat]; unfold Fits at hn_fit
    rw [Nat.mod_eq_of_lt (by omega : a.n < 2 ^ 64)]; exact hn_fit
  have hn_mod8 : (e.cpu.reg 10).toNat % 8 = 0 := by
    rw [ha0, BitVec.toNat_ofNat]; unfold Fits at hn_fit
    rw [Nat.mod_eq_of_lt (by omega : a.n < 2 ^ 64)]; exact hn_align
  have hcr_n' : ∀ k < 8, e.canRead (e.cpu.reg 10 + BitVec.ofNat 64 k) 1 = true := by
    rw [ha0]; exact hcr_n
  obtain ⟨m1, s1, hst1, eq1, sys1, hag1, hbd1, hld1, hram1, _, hsm1, hpc1, ha2_1, hkeep1⟩ :=
    step_00 e.sail e.cpu e.base e.canRead e.canWrite hagree0 hboard0 hload0 hram0 hpc0
      hn_win hn_mod8 hcr_n'
  have hms1 : MemStep e.canRead e.sail m1 e.cpu s1 := memStep_of_eq ‹_› hsm1 hram1
  have ha2_1_val : s1.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by
    rw [ha2_1, ha0]
    have hm_eq : s1.mem = m0 := by funext p; rw [hsm1]; exact hadm.memory p
    have hm_c : e.cpu.mem = m0 := funext hadm.memory
    rw [hm_c]
    apply BitVec.eq_of_toNat_eq
    have hn8 : a.n + 8 ≤ 2 ^ 64 := hn_fit
    rw [read64_eq_u64At m0 a.n hn8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m0 a.n)]
  obtain ⟨m2, s2, hst2, eq2, sys2, hag2, hbd2, hld2, hram2, hmm2, hsm2, hpc2, ha3_2, hkeep2⟩ :=
    step_c_li m1 s1 e.base e.canRead e.canWrite 2 0x56fd#16 0x3f#6 13#5 (by decide)
      hag1 hbd1 hld1 hram1 hpc1 (by decide) (by decide) lh_02 (by decide) (dec_56fd m1 hbd1.bare)
  have hms2 : MemStep e.canRead m1 m2 s1 s2 := memStep_of_eq hmm2 hsm2 hram2
  have ha3_2_val : s2.reg 13 = 0xffffffffffffffff#64 := by rw [show (13 : Reg) = 13#5 from rfl, ha3_2]; rfl
  have ha2_2 : s2.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by
    rw [hkeep2 12 (by decide), ha2_1_val]
  obtain ⟨m3, s3, hst3, eq3, sys3, hag3, hbd3, hld3, hram3, hmm3, hsm3, hpc3, hkeep3⟩ :=
    step_04 m2 s2 e.base e.canRead e.canWrite hag2 hbd2 hld2 hram2 hpc2
  have hms3 : MemStep e.canRead m2 m3 s2 s3 := memStep_of_eq hmm3 hsm3 hram3
  have hn_lt64 := u64At_lt m0 a.n
  have hmax_iff : s2.reg 12 ≠ s2.reg 13 ↔ u64At m0 a.n ≠ 2 ^ 64 - 1 := by
    rw [ha2_2, ha3_2_val]
    constructor <;> intro h heq
    · apply h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt64, heq]; rfl
    · apply h
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt64] at this
      exact this
  by_cases hmax : u64At m0 a.n = 2 ^ 64 - 1
  · have hne_false : ¬ (s2.reg 12 ≠ s2.reg 13) := by rw [hmax_iff]; exact not_not_intro hmax
    have hpc3' : s3.pc = e.base + 8#64 := by rw [hpc3]; split; { next h => exfalso; exact hne_false (by simpa using h) }; { rfl }
    obtain ⟨m4, s4, hst4, eq4, sys4, hag4, hbd4, hld4, hram4, hmm4, hsm4, hpc4, ha3_4, hkeep4⟩ :=
      step_c_li m3 s3 e.base e.canRead e.canWrite 8 0x56fd#16 0x3f#6 13#5 (by decide)
        hag3 hbd3 hld3 hram3 hpc3' (by decide) (by decide) lh_08 (by decide) (dec_56fd m3 hbd3.bare)
    have hms4 : MemStep e.canRead m3 m4 s3 s4 := memStep_of_eq hmm4 hsm4 hram4
    obtain ⟨m5, s5, hst5, eq5, sys5, hag5, hbd5, hld5, hram5, hmm5, hsm5, hpc5, ha3_5, hkeep5⟩ :=
      step_c_srli m4 s4 e.base e.canRead e.canWrite 10 0x9281#16 32#6 ⟨5#3⟩ 13#5 (by decide) creg5_eq
        hag4 hbd4 hld4 hram4 hpc4 (by decide) (by decide) lh_0a (by decide) (dec_9281 m4 hbd4.bare)
    have hms5 : MemStep e.canRead m4 m5 s4 s5 := memStep_of_eq hmm5 hsm5 hram5
    have ha3_5_val : s5.reg 13 = BitVec.ofNat 64 (ref (2 ^ 64 - 1)) := by
      rw [show (13 : Reg) = 13#5 from rfl, ha3_5, ha3_4, ref_max]
      decide
    have ha1_5 : s5.reg 11 = BitVec.ofNat 64 a.out := by
      rw [hkeep5 11 (by decide), hkeep4 11 (by decide), hkeep3 11, hkeep2 11 (by decide),
        hkeep1 11 (by decide), ha1]
    have hra_eq5 : s5.reg 1 = e.cpu.reg 1 := by
      rw [hkeep5 1 (by decide), hkeep4 1 (by decide), hkeep3 1, hkeep2 1 (by decide),
        hkeep1 1 (by decide)]
    have hra5 : (s5.reg 1).toNat % 2 = 0 := by rw [hra_eq5]; exact hadm.raEven
    have hsp5 : s5.reg 2 = e.cpu.reg 2 := by
      rw [hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide),
        hkeep1 2 (by decide)]
    have hpres5' : ∀ r ∈ lp64dPreservedRegs, s5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      obtain ⟨_, _, hne12, hne13, _, _⟩ := lp64dPreserved_ne_scratch hr
      rw [hkeep5 _ hne13, hkeep4 _ hne13, hkeep3 _, hkeep2 _ hne13, hkeep1 _ hne12]
    have hmem5 : ∀ p, s5.mem p = m0 p := fun p => by
      rw [hsm5, hsm4, hsm3, hsm2, hsm1]; exact hadm.memory p
    obtain ⟨mf, sf, evs', htail, walk', system', pcs', hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
      eval_sd_li_ret e m0 a m5 s5 12 (Or.inl rfl) (ref (2 ^ 64 - 1)) (ref_lt _ (by decide))
        hag5 hbd5 hld5 hram5 hpc5 ha3_5_val ha1_5 hra5 hra_eq5 hsp5 hpres5' hmem5
        hout_align hout_fit hcr_out hcw_out hdisj
    have hrun : FnRun e.canRead e.sail e.cpu mf sf
        ( { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
        :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
        :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
        :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
        :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_C (.C_SRLI (32#6, ⟨5#3⟩))), target := none }
        :: evs' ) :=
      .step (by decide) hst1 hag1 hms1
        (.step (by decide) hst2 hag2 hms2
          (.step (by decide) hst3 hag3 hms3
            (.step (by decide) hst4 hag4 hms4
              (.step (by decide) hst5 hag5 hms5 htail))))
    refine ⟨⟨mf, sf⟩,
        ( { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
        :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
        :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
        :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
        :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_C (.C_SRLI (32#6, ⟨5#3⟩))), target := none }
        :: evs' ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hret', ha0', ?_, ?_⟩
    · rw [hexec]; exact hrun
    · refine .step rfl rfl hst1 eq1 ⟨hag1,hram1⟩ ?_
      refine .step rfl rfl hst2 eq2 ⟨hag2,hram2⟩ ?_
      refine .step rfl rfl hst3 eq3 ⟨hag3,hram3⟩ ?_
      refine .step rfl rfl hst4 eq4 ⟨hag4,hram4⟩ ?_
      refine .step rfl rfl hst5 eq5 ⟨hag5,hram5⟩ ?_
      exact walk'
    · exact sysRegs_trans sys1 (sysRegs_trans sys2 (sysRegs_trans sys3 (sysRegs_trans sys4 (sysRegs_trans sys5 (system')))))
    · simp only [List.map_cons,pcs',hpc0,hpc1,hpc2,hpc3',hpc4,pcs,ite_eq_left hmax,BitVec.add_zero] <;> rfl
    · simp only [List.length_cons, hlen', hmax, ↓reduceIte]
    · simp only [List.flatMap_cons, dataAccesses, cregReg_2, zero_extend, Sail.BitVec.zeroExtend,
        show e.cpu.reg 10#5 = BitVec.ofNat 64 a.n from ha0]
      simpa using hacc'
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
      · exact ⟨rfl, rfl⟩
      · exact ⟨by rw [hkeep1 2 (by decide)], rfl⟩
      · exact ⟨by rw [hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
      · exact ⟨by rw [hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
      · exact ⟨by rw [hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
      · exact hevs' ev hev'
    · have hsf_mem : sf.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (2 ^ 64 - 1))) :=
        funext hmem'
      rw [hsf_mem, hmax]
      exact memWrite64_holdsU64 m0 a.out (ref (2 ^ 64 - 1)) hout_fit (ref_lt _ (by decide))
    · intro p hnw
      rw [hmem' p]
      apply memWrite64_read_other m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (2 ^ 64 - 1))) p
      intro k hk heq
      apply hnw
      unfold spec; simp only [Lantern.Contract.bytes, Within]
      have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
      have hpn : p.toNat = a.out + k := by
        rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
      rw [hpn]; exact ⟨by omega, by omega⟩
  · have hn_lt : u64At m0 a.n < 2 ^ 64 - 1 := by omega
    have hne_true : s2.reg 12 ≠ s2.reg 13 := by rw [hmax_iff]; exact hmax
    have hpc3' : s3.pc = e.base + 18#64 := by rw [hpc3]; split; { rfl }; { next h => exfalso; exact h (by simpa using hne_true) }
    obtain ⟨m4, s4, hst4, eq4, sys4, hag4, hbd4, hld4, hram4, hmm4, hsm4, hpc4, ha3_4, hkeep4⟩ :=
      step_c_mv m3 s3 e.base e.canRead e.canWrite 18 0x86b2#16 13#5 12#5 (by decide)
        hag3 hbd3 hld3 hram3 hpc3' (by decide) (by decide) lh_12 (by decide) (dec_86b2 m3 hbd3.bare)
    have hms4 : MemStep e.canRead m3 m4 s3 s4 := memStep_of_eq hmm4 hsm4 hram4
    have ha2_3 : s3.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by rw [hkeep3 12, ha2_2]
    have ha3_4_val : s4.reg 13 = BitVec.ofNat 64 (u64At m0 a.n) := by rw [show (13 : Reg) = 13#5 from rfl, ha3_4, show (12#5 : Reg) = 12 from rfl, ha2_3]
    obtain ⟨m5, s5, hst5, eq5, sys5, hag5, hbd5, hld5, hram5, hmm5, hsm5, hpc5, ha4_5, hkeep5⟩ :=
      step_14 m4 s4 e.base e.canRead e.canWrite hag4 hbd4 hld4 hram4 hpc4
    have hms5 : MemStep e.canRead m4 m5 s4 s5 := memStep_of_eq hmm5 hsm5 hram5
    have ha2_4 : s4.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by rw [hkeep4 12 (by decide), ha2_3]
    have ha4_5_val : s5.reg 14 = BitVec.ofNat 64 (u64At m0 a.n + 1) := by
      rw [ha4_5, ha2_4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u64At m0 a.n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : u64At m0 a.n + 1 < 2 ^ 64)]
    obtain ⟨m6, s6, hst6, eq6, sys6, hag6, hbd6, hld6, hram6, hmm6, hsm6, hpc6, ha4_6, hkeep6⟩ :=
      step_c_srli m5 s5 e.base e.canRead e.canWrite 24 0x8305#16 1#6 ⟨6#3⟩ 14#5 (by decide) creg6_eq
        hag5 hbd5 hld5 hram5 hpc5 (by decide) (by decide) lh_18 (by decide) (dec_8305 m5 hbd5.bare)
    have hms6 : MemStep e.canRead m5 m6 s5 s6 := memStep_of_eq hmm6 hsm6 hram6
    have ha4_6_val : s6.reg 14 = BitVec.ofNat 64 ((u64At m0 a.n + 1) / 2) := by
      rw [show (14 : Reg) = 14#5 from rfl, ha4_6, show (14#5 : Reg) = 14 from rfl, ha4_5_val]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u64At m0 a.n + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 1 = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : (u64At m0 a.n + 1) / 2 < 2 ^ 64)]
    have ha2_6 : s6.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by
      rw [hkeep6 12 (by decide), hkeep5 12 (by decide), ha2_4]
    have ha3_6 : s6.reg 13 = BitVec.ofNat 64 (u64At m0 a.n) := by
      rw [hkeep6 13 (by decide), hkeep5 13 (by decide), ha3_4_val]
    have ha1_6 : s6.reg 11 = BitVec.ofNat 64 a.out := by
      rw [hkeep6 11 (by decide), hkeep5 11 (by decide), hkeep4 11 (by decide),
        hkeep3 11, hkeep2 11 (by decide), hkeep1 11 (by decide), ha1]
    have hra_eq6 : s6.reg 1 = e.cpu.reg 1 := by
      rw [hkeep6 1 (by decide), hkeep5 1 (by decide), hkeep4 1 (by decide),
        hkeep3 1, hkeep2 1 (by decide), hkeep1 1 (by decide)]
    have hra6 : (s6.reg 1).toNat % 2 = 0 := by rw [hra_eq6]; exact hadm.raEven
    have hsp6 : s6.reg 2 = e.cpu.reg 2 := by
      rw [hkeep6 2 (by decide), hkeep5 2 (by decide), hkeep4 2 (by decide),
        hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)]
    have hpres6 : ∀ r ∈ lp64dPreservedRegs, s6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      obtain ⟨_, _, hne12, hne13, hne14, _⟩ := lp64dPreserved_ne_scratch hr
      rw [hkeep6 _ hne14, hkeep5 _ hne14, hkeep4 _ hne13, hkeep3 _, hkeep2 _ hne13, hkeep1 _ hne12]
    have hmem6 : ∀ p, s6.mem p = m0 p := fun p => by
      rw [hsm6, hsm5, hsm4, hsm3, hsm2, hsm1]; exact hadm.memory p
    by_cases hn0 : u64At m0 a.n = 0
    · -- Wait: when n = 0, xNat = 0 and yNat = 0, so bgeu at 0x1a exits immediately (yNat = xNat = 0)!
      have ha3_0 : s6.reg 13 = BitVec.ofNat 64 0 := by rw [ha3_6, hn0]
      have ha4_0 : s6.reg 14 = BitVec.ofNat 64 0 := by rw [ha4_6_val, hn0]
      obtain ⟨m7, s7, hst7, eq7, sys7, hag7, hbd7, hld7, hram7, hmm7, hsm7, hpc7, hreg7⟩ :=
        step_1a m6 s6 e.base e.canRead e.canWrite hag6 hbd6 hld6 hram6 hpc6
      have hms7 : MemStep e.canRead m6 m7 s6 s7 := memStep_of_eq hmm7 hsm7 hram7
      have hge0 : (s6.reg 13).toNat ≤ (s6.reg 14).toNat := by rw [ha3_0, ha4_0]; decide
      have hpc7' : s7.pc = e.base + 44#64 := by rw [hpc7]; split; { rfl }; { next h => exfalso; exact h (by simpa using hge0) }
      have ha3_7 : s7.reg 13 = BitVec.ofNat 64 0 := by rw [hreg7 13, ha3_0]
      have ha1_7 : s7.reg 11 = BitVec.ofNat 64 a.out := by rw [hreg7 11, ha1_6]
      have hra_eq7 : s7.reg 1 = e.cpu.reg 1 := by rw [hreg7 1, hra_eq6]
      have hra7 : (s7.reg 1).toNat % 2 = 0 := by rw [hra_eq7, ← hra_eq6]; exact hra6
      have hsp7 : s7.reg 2 = e.cpu.reg 2 := by rw [hreg7 2, hsp6]
      have hpres7 : ∀ r ∈ lp64dPreservedRegs, s7.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [hreg7 _]; exact hpres6 r hr
      have hmem7 : ∀ p, s7.mem p = m0 p := fun p => by rw [hsm7]; exact hmem6 p
      obtain ⟨mf, sf, evs', htail, walk', system', pcs', hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
        eval_sd_li_ret e m0 a m7 s7 44 (Or.inr rfl) 0 (by decide) hag7 hbd7 hld7 hram7 hpc7'
          ha3_7 ha1_7 hra7 hra_eq7 hsp7 hpres7 hmem7 hout_align hout_fit hcr_out hcw_out hdisj
      have hrun : FnRun e.canRead e.sail e.cpu mf sf
          ( { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
          :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
          :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
          :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))), target := none }
          :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))), target := none }
          :: { pc := s5.pc, sp := s5.reg 2, accesses := dataAccesses s5 (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))), target := none }
          :: { pc := s6.pc, sp := s6.reg 2, accesses := dataAccesses s6 (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))), target := none }
          :: evs' ) :=
        .step (by decide) hst1 hag1 hms1
          (.step (by decide) hst2 hag2 hms2
            (.step (by decide) hst3 hag3 hms3
              (.step (by decide) hst4 hag4 hms4
                (.step (by decide) hst5 hag5 hms5
                  (.step (by decide) hst6 hag6 hms6
                    (.step (by decide) hst7 hag7 hms7 htail))))))
      refine ⟨⟨mf, sf⟩,
          ( { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
          :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
          :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
          :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))), target := none }
          :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))), target := none }
          :: { pc := s5.pc, sp := s5.reg 2, accesses := dataAccesses s5 (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))), target := none }
          :: { pc := s6.pc, sp := s6.reg 2, accesses := dataAccesses s6 (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))), target := none }
          :: evs' ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hret', ha0', ?_, ?_⟩
      · rw [hexec]; exact hrun
      · refine .step rfl rfl hst1 eq1 ⟨hag1,hram1⟩ ?_
        refine .step rfl rfl hst2 eq2 ⟨hag2,hram2⟩ ?_
        refine .step rfl rfl hst3 eq3 ⟨hag3,hram3⟩ ?_
        refine .step rfl rfl hst4 eq4 ⟨hag4,hram4⟩ ?_
        refine .step rfl rfl hst5 eq5 ⟨hag5,hram5⟩ ?_
        refine .step rfl rfl hst6 eq6 ⟨hag6,hram6⟩ ?_
        refine .step rfl rfl hst7 eq7 ⟨hag7,hram7⟩ ?_
        exact walk'
      · exact sysRegs_trans sys1 (sysRegs_trans sys2 (sysRegs_trans sys3 (sysRegs_trans sys4 (sysRegs_trans sys5 (sysRegs_trans sys6 (sysRegs_trans sys7 (system')))))))
      · have hnc0 : newtonCount 0 0 ((0 + 1) / 2) = 0 := by rw [newtonCount]; split; { next h => exfalso; revert h; decide }; { rfl }
        simp only [List.map_cons,pcs',hpc0,hpc1,hpc2,hpc3',hpc4,hpc5,hpc6,pcs,ite_eq_right hmax,BitVec.add_zero]
        rw [hn0,hnc0] <;> rfl
      · have hnc0 : newtonCount 0 0 ((0 + 1) / 2) = 0 := by rw [newtonCount]; split; { next h => exfalso; revert h; decide }; { rfl }
        have h0ne : (0 = 2 ^ 64 - 1) = False := by decide
        simp only [List.length_cons, hlen', hn0, hnc0, h0ne, ↓reduceIte]
      · simp only [List.flatMap_cons, dataAccesses, cregReg_2, zero_extend, Sail.BitVec.zeroExtend,
          show e.cpu.reg 10#5 = BitVec.ofNat 64 a.n from ha0]
        simpa using hacc'
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, rfl⟩
        · exact ⟨by rw [hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨hsp6, rfl⟩
        · exact hevs' ev hev'
      · have hsf_mem : sf.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 0) :=
          funext hmem'
        have href0 : ref (u64At m0 a.n) = 0 := by
          rw [ref_eq_sqrt _ hn_lt64, hn0]; rfl
        rw [hsf_mem, href0]
        exact memWrite64_holdsU64 m0 a.out 0 hout_fit (by decide)
      · intro p hnw
        rw [hmem' p]
        apply memWrite64_read_other m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 0) p
        intro k hk heq
        apply hnw
        unfold spec; simp only [Lantern.Contract.bytes, Within]
        have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
        have hpn : p.toNat = a.out + k := by
          rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
        rw [hpn]; exact ⟨by omega, by omega⟩
    · have hn1 : 1 ≤ u64At m0 a.n := by omega
      obtain ⟨mf, sf, evs', htail, walk', system', pcs', hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
        eval_loop e m0 a (u64At m0 a.n) hn_lt m6 s6 (u64At m0 a.n) ((u64At m0 a.n + 1) / 2)
          hag6 hbd6 hld6 hram6 hpc6 (sqrt_le_self _) (Nat.le_refl _) hn1
          (sqrt_le_succ_div_two _) (Nat.le_refl _) (by omega) (fun _ => Or.inr ⟨rfl, rfl⟩)
          ha2_6 ha3_6 ha4_6_val ha1_6 hra6 hra_eq6 hsp6 hpres6 hmem6
          hout_align hout_fit hcr_out hcw_out hdisj
      have hrun : FnRun e.canRead e.sail e.cpu mf sf
          ( { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
          :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
          :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
          :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))), target := none }
          :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))), target := none }
          :: { pc := s5.pc, sp := s5.reg 2, accesses := dataAccesses s5 (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))), target := none }
          :: evs' ) :=
        .step (by decide) hst1 hag1 hms1
          (.step (by decide) hst2 hag2 hms2
            (.step (by decide) hst3 hag3 hms3
              (.step (by decide) hst4 hag4 hms4
                (.step (by decide) hst5 hag5 hms5
                  (.step (by decide) hst6 hag6 hms6 htail)))))
      refine ⟨⟨mf, sf⟩,
          ( { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
          :: { pc := s1.pc, sp := s1.reg 2, accesses := dataAccesses s1 (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
          :: { pc := s2.pc, sp := s2.reg 2, accesses := dataAccesses s2 (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
          :: { pc := s3.pc, sp := s3.reg 2, accesses := dataAccesses s3 (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))), target := none }
          :: { pc := s4.pc, sp := s4.reg 2, accesses := dataAccesses s4 (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))), target := none }
          :: { pc := s5.pc, sp := s5.reg 2, accesses := dataAccesses s5 (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))), target := none }
          :: evs' ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hret', ha0', ?_, ?_⟩
      · rw [hexec]; exact hrun
      · refine .step rfl rfl hst1 eq1 ⟨hag1,hram1⟩ ?_
        refine .step rfl rfl hst2 eq2 ⟨hag2,hram2⟩ ?_
        refine .step rfl rfl hst3 eq3 ⟨hag3,hram3⟩ ?_
        refine .step rfl rfl hst4 eq4 ⟨hag4,hram4⟩ ?_
        refine .step rfl rfl hst5 eq5 ⟨hag5,hram5⟩ ?_
        refine .step rfl rfl hst6 eq6 ⟨hag6,hram6⟩ ?_
        exact walk'
      · exact sysRegs_trans sys1 (sysRegs_trans sys2 (sysRegs_trans sys3 (sysRegs_trans sys4 (sysRegs_trans sys5 (sysRegs_trans sys6 (system'))))))
      · simp only [List.map_cons,pcs',hpc0,hpc1,hpc2,hpc3',hpc4,hpc5,pcs,ite_eq_right hmax,BitVec.add_zero] <;> rfl
      · have hmax_f : (u64At m0 a.n = 2 ^ 64 - 1) = False := propext ⟨fun h => hmax h, False.elim⟩
        simp only [List.length_cons, hlen', hmax_f, ↓reduceIte]; omega
      · simp only [List.flatMap_cons, dataAccesses, cregReg_2, zero_extend, Sail.BitVec.zeroExtend,
          show e.cpu.reg 10#5 = BitVec.ofNat 64 a.n from ha0]
        simpa using hacc'
      · intro ev hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, rfl⟩
        · exact ⟨by rw [hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact hevs' ev hev'
      · have hnr_eq : newtonRun (u64At m0 a.n) (u64At m0 a.n) ((u64At m0 a.n + 1) / 2) = ref (u64At m0 a.n) := by
          rw [newtonRun_eq_sqrt, ref_eq_sqrt _ hn_lt64]
        have hsf_mem : sf.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (u64At m0 a.n))) := by
          funext p; rw [hmem' p, hnr_eq]
        rw [hsf_mem]
        exact memWrite64_holdsU64 m0 a.out (ref (u64At m0 a.n)) hout_fit (ref_lt _ hn_lt64)
      · intro p hnw
        have hnr_eq : newtonRun (u64At m0 a.n) (u64At m0 a.n) ((u64At m0 a.n + 1) / 2) = ref (u64At m0 a.n) := by
          rw [newtonRun_eq_sqrt, ref_eq_sqrt _ hn_lt64]
        rw [hmem' p, hnr_eq]
        apply memWrite64_read_other m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (u64At m0 a.n))) p
        intro k hk heq
        apply hnw
        unfold spec; simp only [Lantern.Contract.bytes, Within]
        have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
        have hpn : p.toNat = a.out + k := by
          rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
        rw [hpn]; exact ⟨by omega, by omega⟩

private theorem eval_entry_det (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Contract.Admissible (argList a) (spec.stackBound .riscv64 m0 a)
      (spec.readable m0 a) (spec.writable m0 a) e m0)
    (hentry : spec.entry m0 a)
    {f : Final} {evs : List Event} (hrun : e.execRun e.sail e.cpu f.sail f.cpu evs) :
    evs.length = (if u64At m0 a.n = 2 ^ 64 - 1 then 8
      else 6 + 6 * newtonCount (u64At m0 a.n) (u64At m0 a.n) ((u64At m0 a.n + 1) / 2) + 4) ∧
    evs.flatMap Event.accesses =
      [{ write := false, address := BitVec.ofNat 64 a.n, bytes := 8 },
       { write := true, address := BitVec.ofNat 64 a.out, bytes := 8 }] ∧
    (∀ ev ∈ evs, ev.sp = e.cpu.reg 2 ∧ ev.target = none) ∧
    Contract.Returned e f ∧
    f.cpu.reg 10 = BitVec.ofNat 64 Status.OK.toNat ∧
    HoldsU64 f.cpu.mem a.out (ref (u64At m0 a.n)) ∧
    (∀ p, ¬spec.writable m0 a p → f.cpu.mem p = m0 p) := by
  rcases hfix with ⟨hent, htext, hb_iff, hv_iff, _, hl_iff, hexec⟩
  rw [hexec] at hrun
  have hboard0 : Board e.base e.canRead e.canWrite e.sail := hb_iff.mp hadm.board
  obtain ⟨hagree0, hram0⟩ := hv_iff.mp hadm.view
  have hload0 : Loaded e.base e.sail := hl_iff.mp hadm.imageRead
  have hpc0 : e.cpu.pc = e.base + 0#64 := by simpa [hent] using hadm.pc
  have harg0_lt : 0 < (argList a).length := by simp [argList]
  have harg1_lt : 1 < (argList a).length := by simp [argList]
  have ha0 : e.cpu.reg 10 = BitVec.ofNat 64 a.n := hadm.argRegs 0 harg0_lt
  have ha1 : e.cpu.reg 11 = BitVec.ofNat 64 a.out := hadm.argRegs 1 harg1_lt
  rcases hentry with ⟨hn_align, hout_align, hn_fit, hout_fit, _⟩
  have hcr_n := canRead_data_of_adm hn_fit hadm.readPerm
  have hcr_out := canRead_data_of_adm hout_fit (fun p hp => (hadm.writePerm p hp).1)
  have hcw_out := canWrite_data_of_adm hout_fit (fun p hp => (hadm.writePerm p hp).2)
  have hdisj := writable_disjoint_text hadm htext hboard0.inRange hout_fit
  have hn_win : (e.cpu.reg 10).toNat + 8 ≤ 2 ^ 64 := by
    rw [ha0, BitVec.toNat_ofNat]; unfold Fits at hn_fit
    rw [Nat.mod_eq_of_lt (by omega : a.n < 2 ^ 64)]; exact hn_fit
  have hn_mod8 : (e.cpu.reg 10).toNat % 8 = 0 := by
    rw [ha0, BitVec.toNat_ofNat]; unfold Fits at hn_fit
    rw [Nat.mod_eq_of_lt (by omega : a.n < 2 ^ 64)]; exact hn_align
  have hcr_n' : ∀ k < 8, e.canRead (e.cpu.reg 10 + BitVec.ofNat 64 k) 1 = true := by
    rw [ha0]; exact hcr_n
  obtain ⟨m1, s1, hst1, _, _, hag1, hbd1, hld1, hram1, hmm1, _, hpc1, ha2_1, hkeep1⟩ :=
    step_00 e.sail e.cpu e.base e.canRead e.canWrite hagree0 hboard0 hload0 hram0 hpc0
      hn_win hn_mod8 hcr_n'
  obtain ⟨s1', evs1, hevs1, hag1', hms1', htail1⟩ := fnRun_step_inv (by decide) hst1 hrun
  have h1eq := registersAgree_unique hag1' hag1
  have hs1'_mem : ∀ p, s1'.mem p = m0 p := fun p => by
    rw [memStep_mem_eq_outside hms1' p (by rw [hmm1])]; exact hadm.memory p
  have hs1'_sp : s1'.reg 2 = e.cpu.reg 2 := by rw [h1eq.2 2, hkeep1 2 (by decide)]
  have ha2_1_val : s1.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by
    rw [ha2_1, ha0]
    have hm_c : e.cpu.mem = m0 := funext hadm.memory
    rw [hm_c]
    apply BitVec.eq_of_toNat_eq
    rw [read64_eq_u64At m0 a.n hn_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m0 a.n)]
  obtain ⟨m2, s2, hst2, _, _, hag2, hbd2, hld2, hram2, hmm2, _, hpc2, ha3_2, hkeep2⟩ :=
    step_c_li m1 s1 e.base e.canRead e.canWrite 2 0x56fd#16 0x3f#6 13#5 (by decide)
      hag1 hbd1 hld1 hram1 hpc1 (by decide) (by decide) lh_02 (by decide) (dec_56fd m1 hbd1.bare)
  obtain ⟨s2', evs2, hevs2, hag2', hms2', htail2⟩ := fnRun_step_inv (by decide) hst2 htail1
  have h2eq := registersAgree_unique hag2' hag2
  have ha3_2_val : s2.reg 13 = 0xffffffffffffffff#64 := by rw [show (13 : Reg) = 13#5 from rfl, ha3_2]; rfl
  have ha2_2 : s2.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by
    rw [hkeep2 12 (by decide), ha2_1_val]
  obtain ⟨m3, s3, hst3, _, _, hag3, hbd3, hld3, hram3, hmm3, _, hpc3, hkeep3⟩ :=
    step_04 m2 s2 e.base e.canRead e.canWrite hag2 hbd2 hld2 hram2 hpc2
  obtain ⟨s3', evs3, hevs3, hag3', hms3', htail3⟩ := fnRun_step_inv (by decide) hst3 htail2
  have h3eq := registersAgree_unique hag3' hag3
  have hn_lt64 := u64At_lt m0 a.n
  have hmax_iff : s2.reg 12 ≠ s2.reg 13 ↔ u64At m0 a.n ≠ 2 ^ 64 - 1 := by
    rw [ha2_2, ha3_2_val]
    constructor <;> intro h heq
    · apply h; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt64, heq]; rfl
    · apply h
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt64] at this
      exact this
  by_cases hmax : u64At m0 a.n = 2 ^ 64 - 1
  · have hne_false : ¬ (s2.reg 12 ≠ s2.reg 13) := by rw [hmax_iff]; exact not_not_intro hmax
    have hpc3' : s3.pc = e.base + 8#64 := by rw [hpc3]; split; { next h => exfalso; exact hne_false (by simpa using h) }; { rfl }
    obtain ⟨m4, s4, hst4, _, _, hag4, hbd4, hld4, hram4, hmm4, _, hpc4, ha3_4, hkeep4⟩ :=
      step_c_li m3 s3 e.base e.canRead e.canWrite 8 0x56fd#16 0x3f#6 13#5 (by decide)
        hag3 hbd3 hld3 hram3 hpc3' (by decide) (by decide) lh_08 (by decide) (dec_56fd m3 hbd3.bare)
    obtain ⟨s4', evs4, hevs4, hag4', hms4', htail4⟩ := fnRun_step_inv (by decide) hst4 htail3
    have h4eq := registersAgree_unique hag4' hag4
    obtain ⟨m5, s5, hst5, _, _, hag5, hbd5, hld5, _, hmm5, _, hpc5, ha3_5, hkeep5⟩ :=
      step_c_srli m4 s4 e.base e.canRead e.canWrite 10 0x9281#16 32#6 ⟨5#3⟩ 13#5 (by decide) creg5_eq
        hag4 hbd4 hld4 hram4 hpc4 (by decide) (by decide) lh_0a (by decide) (dec_9281 m4 hbd4.bare)
    obtain ⟨s5', evs5, hevs5, hag5', hms5', htail5⟩ := fnRun_step_inv (by decide) hst5 htail4
    have h5eq := registersAgree_unique hag5' hag5
    have hpc5' : s5'.pc = e.base + 12#64 := h5eq.1.trans hpc5
    have ha3_5' : s5'.reg 13 = BitVec.ofNat 64 (ref (2 ^ 64 - 1)) := by
      rw [h5eq.2 13, show (13 : Reg) = 13#5 from rfl, ha3_5, ha3_4, ref_max]; decide
    have ha1_5' : s5'.reg 11 = BitVec.ofNat 64 a.out := by
      rw [h5eq.2 11, hkeep5 11 (by decide), hkeep4 11 (by decide), hkeep3 11,
        hkeep2 11 (by decide), hkeep1 11 (by decide), ha1]
    have hra_eq5' : s5'.reg 1 = e.cpu.reg 1 := by
      rw [h5eq.2 1, hkeep5 1 (by decide), hkeep4 1 (by decide), hkeep3 1,
        hkeep2 1 (by decide), hkeep1 1 (by decide)]
    have hra5' : (s5'.reg 1).toNat % 2 = 0 := by rw [hra_eq5']; exact hadm.raEven
    have hsp5' : s5'.reg 2 = e.cpu.reg 2 := by
      rw [h5eq.2 2, hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2,
        hkeep2 2 (by decide), hkeep1 2 (by decide)]
    have hpres5' : ∀ r ∈ lp64dPreservedRegs, s5'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      obtain ⟨_, _, hne12, hne13, _, _⟩ := lp64dPreserved_ne_scratch hr
      rw [h5eq.2 _, hkeep5 _ hne13, hkeep4 _ hne13, hkeep3 _, hkeep2 _ hne13, hkeep1 _ hne12]
    have hmem5' : ∀ p, s5'.mem p = m0 p := fun p => by
      rw [memStep_mem_eq_outside hms5' p (by rw [hmm5]),
        memStep_mem_eq_outside hms4' p (by rw [hmm4]),
        memStep_mem_eq_outside hms3' p (by rw [hmm3]),
        memStep_mem_eq_outside hms2' p (by rw [hmm2])]
      exact hs1'_mem p
    obtain ⟨hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
      eval_sd_li_ret_det e m0 a m5 s5' 12 (Or.inl rfl) (ref (2 ^ 64 - 1)) (ref_lt _ (by decide))
        hag5' hbd5 hld5 hms5'.2 hpc5' ha3_5' ha1_5' hra5' hra_eq5' hsp5' hpres5' hmem5'
        hout_align hout_fit hcr_out hcw_out hdisj htail5
    have hevs_all : evs =
        { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
        :: { pc := s1'.pc, sp := s1'.reg 2, accesses := dataAccesses s1' (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
        :: { pc := s2'.pc, sp := s2'.reg 2, accesses := dataAccesses s2' (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
        :: { pc := s3'.pc, sp := s3'.reg 2, accesses := dataAccesses s3' (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
        :: { pc := s4'.pc, sp := s4'.reg 2, accesses := dataAccesses s4' (.Make_instruction_C (.C_SRLI (32#6, ⟨5#3⟩))), target := none }
        :: evs5 := by
      rw [hevs1, hevs2, hevs3, hevs4, hevs5]
    refine ⟨?_, ?_, ?_, hret', ha0', ?_, ?_⟩
    · rw [hevs_all]; simp only [List.length_cons, hlen', hmax, ↓reduceIte]
    · rw [hevs_all]
      simp only [List.flatMap_cons, dataAccesses, cregReg_2, zero_extend, Sail.BitVec.zeroExtend,
        show e.cpu.reg 10#5 = BitVec.ofNat 64 a.n from ha0]
      simpa using hacc'
    · intro ev hev
      rw [hevs_all] at hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | hev'
      · exact ⟨rfl, rfl⟩
      · exact ⟨hs1'_sp, rfl⟩
      · exact ⟨by rw [h2eq.2 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
      · exact ⟨by rw [h3eq.2 2, hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
      · exact ⟨by rw [h4eq.2 2, hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
      · exact hevs' ev hev'
    · have hf_mem : f.cpu.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (2 ^ 64 - 1))) :=
        funext hmem'
      rw [hf_mem, hmax]
      exact memWrite64_holdsU64 m0 a.out (ref (2 ^ 64 - 1)) hout_fit (ref_lt _ (by decide))
    · intro p hnw
      rw [hmem' p]
      apply memWrite64_read_other m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (2 ^ 64 - 1))) p
      intro k hk heq
      apply hnw
      unfold spec; simp only [Lantern.Contract.bytes, Within]
      have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
      have hpn : p.toNat = a.out + k := by
        rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
      rw [hpn]; exact ⟨by omega, by omega⟩
  · have hn_lt : u64At m0 a.n < 2 ^ 64 - 1 := by omega
    have hne_true : s2.reg 12 ≠ s2.reg 13 := by rw [hmax_iff]; exact hmax
    have hpc3' : s3.pc = e.base + 18#64 := by rw [hpc3]; split; { rfl }; { next h => exfalso; exact h (by simpa using hne_true) }
    obtain ⟨m4, s4, hst4, _, _, hag4, hbd4, hld4, hram4, hmm4, _, hpc4, ha3_4, hkeep4⟩ :=
      step_c_mv m3 s3 e.base e.canRead e.canWrite 18 0x86b2#16 13#5 12#5 (by decide)
        hag3 hbd3 hld3 hram3 hpc3' (by decide) (by decide) lh_12 (by decide) (dec_86b2 m3 hbd3.bare)
    obtain ⟨s4', evs4, hevs4, hag4', hms4', htail4⟩ := fnRun_step_inv (by decide) hst4 htail3
    have h4eq := registersAgree_unique hag4' hag4
    have ha2_3 : s3.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by rw [hkeep3 12, ha2_2]
    have ha3_4_val : s4.reg 13 = BitVec.ofNat 64 (u64At m0 a.n) := by rw [show (13 : Reg) = 13#5 from rfl, ha3_4, show (12#5 : Reg) = 12 from rfl, ha2_3]
    obtain ⟨m5, s5, hst5, _, _, hag5, hbd5, hld5, hram5, hmm5, _, hpc5, ha4_5, hkeep5⟩ :=
      step_14 m4 s4 e.base e.canRead e.canWrite hag4 hbd4 hld4 hram4 hpc4
    obtain ⟨s5', evs5, hevs5, hag5', hms5', htail5⟩ := fnRun_step_inv (by decide) hst5 htail4
    have h5eq := registersAgree_unique hag5' hag5
    have ha2_4 : s4.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by rw [hkeep4 12 (by decide), ha2_3]
    have ha4_5_val : s5.reg 14 = BitVec.ofNat 64 (u64At m0 a.n + 1) := by
      rw [ha4_5, ha2_4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u64At m0 a.n < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : u64At m0 a.n + 1 < 2 ^ 64)]
    obtain ⟨m6, s6, hst6, _, _, hag6, hbd6, hld6, _, hmm6, _, hpc6, ha4_6, hkeep6⟩ :=
      step_c_srli m5 s5 e.base e.canRead e.canWrite 24 0x8305#16 1#6 ⟨6#3⟩ 14#5 (by decide) creg6_eq
        hag5 hbd5 hld5 hram5 hpc5 (by decide) (by decide) lh_18 (by decide) (dec_8305 m5 hbd5.bare)
    obtain ⟨s6', evs6, hevs6, hag6', hms6', htail6⟩ := fnRun_step_inv (by decide) hst6 htail5
    have h6eq := registersAgree_unique hag6' hag6
    have ha4_6_val : s6.reg 14 = BitVec.ofNat 64 ((u64At m0 a.n + 1) / 2) := by
      rw [show (14 : Reg) = 14#5 from rfl, ha4_6, show (14#5 : Reg) = 14 from rfl, ha4_5_val]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : u64At m0 a.n + 1 < 2 ^ 64), Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ 1 = 2 from rfl,
        Nat.mod_eq_of_lt (by omega : (u64At m0 a.n + 1) / 2 < 2 ^ 64)]
    have hpc6' : s6'.pc = e.base + 26#64 := h6eq.1.trans hpc6
    have ha2_6' : s6'.reg 12 = BitVec.ofNat 64 (u64At m0 a.n) := by
      rw [h6eq.2 12, hkeep6 12 (by decide), hkeep5 12 (by decide), ha2_4]
    have ha3_6' : s6'.reg 13 = BitVec.ofNat 64 (u64At m0 a.n) := by
      rw [h6eq.2 13, hkeep6 13 (by decide), hkeep5 13 (by decide), ha3_4_val]
    have ha4_6' : s6'.reg 14 = BitVec.ofNat 64 ((u64At m0 a.n + 1) / 2) := by
      rw [h6eq.2 14, ha4_6_val]
    have ha1_6' : s6'.reg 11 = BitVec.ofNat 64 a.out := by
      rw [h6eq.2 11, hkeep6 11 (by decide), hkeep5 11 (by decide), hkeep4 11 (by decide),
        hkeep3 11, hkeep2 11 (by decide), hkeep1 11 (by decide), ha1]
    have hra_eq6' : s6'.reg 1 = e.cpu.reg 1 := by
      rw [h6eq.2 1, hkeep6 1 (by decide), hkeep5 1 (by decide), hkeep4 1 (by decide),
        hkeep3 1, hkeep2 1 (by decide), hkeep1 1 (by decide)]
    have hra6' : (s6'.reg 1).toNat % 2 = 0 := by rw [hra_eq6']; exact hadm.raEven
    have hsp6' : s6'.reg 2 = e.cpu.reg 2 := by
      rw [h6eq.2 2, hkeep6 2 (by decide), hkeep5 2 (by decide), hkeep4 2 (by decide),
        hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)]
    have hpres6' : ∀ r ∈ lp64dPreservedRegs, s6'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      obtain ⟨_, _, hne12, hne13, hne14, _⟩ := lp64dPreserved_ne_scratch hr
      rw [h6eq.2 _, hkeep6 _ hne14, hkeep5 _ hne14, hkeep4 _ hne13, hkeep3 _, hkeep2 _ hne13, hkeep1 _ hne12]
    have hmem6' : ∀ p, s6'.mem p = m0 p := fun p => by
      rw [memStep_mem_eq_outside hms6' p (by rw [hmm6]),
        memStep_mem_eq_outside hms5' p (by rw [hmm5]),
        memStep_mem_eq_outside hms4' p (by rw [hmm4]),
        memStep_mem_eq_outside hms3' p (by rw [hmm3]),
        memStep_mem_eq_outside hms2' p (by rw [hmm2])]
      exact hs1'_mem p
    by_cases hn0 : u64At m0 a.n = 0
    · have ha3_0 : s6'.reg 13 = BitVec.ofNat 64 0 := by rw [ha3_6', hn0]
      have ha4_0 : s6'.reg 14 = BitVec.ofNat 64 0 := by rw [ha4_6', hn0]
      obtain ⟨m7, s7, hst7, _, _, hag7, hbd7, hld7, _, hmm7, _, hpc7, hreg7⟩ :=
        step_1a m6 s6' e.base e.canRead e.canWrite hag6' hbd6 hld6 hms6'.2 hpc6'
      obtain ⟨s7', evs7, hevs7, hag7', hms7', htail7⟩ := fnRun_step_inv (by decide) hst7 htail6
      have h7eq := registersAgree_unique hag7' hag7
      have hge0 : (s6'.reg 13).toNat ≤ (s6'.reg 14).toNat := by rw [ha3_0, ha4_0]; decide
      have hpc7' : s7'.pc = e.base + 44#64 := h7eq.1.trans (by rw [hpc7]; split; { rfl }; { next h => exfalso; exact h (by simpa using hge0) })
      have ha3_7' : s7'.reg 13 = BitVec.ofNat 64 0 := by rw [h7eq.2 13, hreg7 13, ha3_0]
      have ha1_7' : s7'.reg 11 = BitVec.ofNat 64 a.out := by rw [h7eq.2 11, hreg7 11, ha1_6']
      have hra_eq7' : s7'.reg 1 = e.cpu.reg 1 := by rw [h7eq.2 1, hreg7 1, hra_eq6']
      have hra7' : (s7'.reg 1).toNat % 2 = 0 := by rw [hra_eq7', ← hra_eq6']; exact hra6'
      have hsp7' : s7'.reg 2 = e.cpu.reg 2 := by rw [h7eq.2 2, hreg7 2, hsp6']
      have hpres7' : ∀ r ∈ lp64dPreservedRegs, s7'.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
        intro r hr; rw [h7eq.2 _, hreg7 _]; exact hpres6' r hr
      have hmem7' : ∀ p, s7'.mem p = m0 p := fun p => by
        rw [memStep_mem_eq_outside hms7' p (by rw [hmm7])]; exact hmem6' p
      obtain ⟨hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
        eval_sd_li_ret_det e m0 a m7 s7' 44 (Or.inr rfl) 0 (by decide) hag7' hbd7 hld7 hms7'.2 hpc7'
          ha3_7' ha1_7' hra7' hra_eq7' hsp7' hpres7' hmem7' hout_align hout_fit hcr_out hcw_out hdisj htail7
      have hevs_all : evs =
          { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
          :: { pc := s1'.pc, sp := s1'.reg 2, accesses := dataAccesses s1' (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
          :: { pc := s2'.pc, sp := s2'.reg 2, accesses := dataAccesses s2' (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
          :: { pc := s3'.pc, sp := s3'.reg 2, accesses := dataAccesses s3' (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))), target := none }
          :: { pc := s4'.pc, sp := s4'.reg 2, accesses := dataAccesses s4' (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))), target := none }
          :: { pc := s5'.pc, sp := s5'.reg 2, accesses := dataAccesses s5' (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))), target := none }
          :: { pc := s6'.pc, sp := s6'.reg 2, accesses := dataAccesses s6' (.Make_instruction_B (.BTYPE (18#13, .Regidx 13#5, .Regidx 14#5, .BGEU))), target := none }
          :: evs7 := by
        rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6, hevs7]
      refine ⟨?_, ?_, ?_, hret', ha0', ?_, ?_⟩
      · rw [hevs_all]
        have hnc0 : newtonCount 0 0 ((0 + 1) / 2) = 0 := by rw [newtonCount]; split; { next h => exfalso; revert h; decide }; { rfl }
        have h0ne : (0 = 2 ^ 64 - 1) = False := by decide
        simp only [List.length_cons, hlen', hn0, hnc0, h0ne, ↓reduceIte]
      · rw [hevs_all]
        simp only [List.flatMap_cons, dataAccesses, cregReg_2, zero_extend, Sail.BitVec.zeroExtend,
          show e.cpu.reg 10#5 = BitVec.ofNat 64 a.n from ha0]
        simpa using hacc'
      · intro ev hev
        rw [hevs_all] at hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1'_sp, rfl⟩
        · exact ⟨by rw [h2eq.2 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [h3eq.2 2, hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [h4eq.2 2, hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [h5eq.2 2, hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨hsp6', rfl⟩
        · exact hevs' ev hev'
      · have hf_mem : f.cpu.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 0) :=
          funext hmem'
        have href0 : ref (u64At m0 a.n) = 0 := by
          rw [ref_eq_sqrt _ hn_lt64, hn0]; rfl
        rw [hf_mem, href0]
        exact memWrite64_holdsU64 m0 a.out 0 hout_fit (by decide)
      · intro p hnw
        rw [hmem' p]
        apply memWrite64_read_other m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 0) p
        intro k hk heq
        apply hnw
        unfold spec; simp only [Lantern.Contract.bytes, Within]
        have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
        have hpn : p.toNat = a.out + k := by
          rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
        rw [hpn]; exact ⟨by omega, by omega⟩
    · have hn1 : 1 ≤ u64At m0 a.n := by omega
      obtain ⟨hlen', hacc', hevs', hret', ha0', hmem'⟩ :=
        eval_loop_det e m0 a (u64At m0 a.n) hn_lt m6 s6' (u64At m0 a.n) ((u64At m0 a.n + 1) / 2)
          hag6' hbd6 hld6 hms6'.2 hpc6' (sqrt_le_self _) (Nat.le_refl _) hn1
          (sqrt_le_succ_div_two _) (Nat.le_refl _) (by omega) (fun _ => Or.inr ⟨rfl, rfl⟩)
          ha2_6' ha3_6' ha4_6' ha1_6' hra6' hra_eq6' hsp6' hpres6' hmem6'
          hout_align hout_fit hcr_out hcw_out hdisj htail6
      have hevs_all : evs =
          { pc := e.cpu.pc, sp := e.cpu.reg 2, accesses := dataAccesses e.cpu (.Make_instruction_C (.C_LD (0#5, ⟨2#3⟩, ⟨4#3⟩))), target := none }
          :: { pc := s1'.pc, sp := s1'.reg 2, accesses := dataAccesses s1' (.Make_instruction_C (.C_LI (0x3f#6, .Regidx 13#5))), target := none }
          :: { pc := s2'.pc, sp := s2'.reg 2, accesses := dataAccesses s2' (.Make_instruction_B (.BTYPE (14#13, .Regidx 13#5, .Regidx 12#5, .BNE))), target := none }
          :: { pc := s3'.pc, sp := s3'.reg 2, accesses := dataAccesses s3' (.Make_instruction_C (.C_MV (.Regidx 13#5, .Regidx 12#5))), target := none }
          :: { pc := s4'.pc, sp := s4'.reg 2, accesses := dataAccesses s4' (.Make_instruction_I (.ITYPE (1#12, .Regidx 12#5, .Regidx 14#5, .ADDI))), target := none }
          :: { pc := s5'.pc, sp := s5'.reg 2, accesses := dataAccesses s5' (.Make_instruction_C (.C_SRLI (1#6, ⟨6#3⟩))), target := none }
          :: evs6 := by
        rw [hevs1, hevs2, hevs3, hevs4, hevs5, hevs6]
      refine ⟨?_, ?_, ?_, hret', ha0', ?_, ?_⟩
      · rw [hevs_all]
        have hmax_f : (u64At m0 a.n = 2 ^ 64 - 1) = False := propext ⟨fun h => hmax h, False.elim⟩
        simp only [List.length_cons, hlen', hmax_f, ↓reduceIte]; omega
      · rw [hevs_all]
        simp only [List.flatMap_cons, dataAccesses, cregReg_2, zero_extend, Sail.BitVec.zeroExtend,
          show e.cpu.reg 10#5 = BitVec.ofNat 64 a.n from ha0]
        simpa using hacc'
      · intro ev hev
        rw [hevs_all] at hev
        simp only [List.mem_cons] at hev
        rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | hev'
        · exact ⟨rfl, rfl⟩
        · exact ⟨hs1'_sp, rfl⟩
        · exact ⟨by rw [h2eq.2 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [h3eq.2 2, hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [h4eq.2 2, hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact ⟨by rw [h5eq.2 2, hkeep5 2 (by decide), hkeep4 2 (by decide), hkeep3 2, hkeep2 2 (by decide), hkeep1 2 (by decide)], rfl⟩
        · exact hevs' ev hev'
      · have hnr_eq : newtonRun (u64At m0 a.n) (u64At m0 a.n) ((u64At m0 a.n + 1) / 2) = ref (u64At m0 a.n) := by
          rw [newtonRun_eq_sqrt, ref_eq_sqrt _ hn_lt64]
        have hf_mem : f.cpu.mem = memWrite64 m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (u64At m0 a.n))) := by
          funext p; rw [hmem' p, hnr_eq]
        rw [hf_mem]
        exact memWrite64_holdsU64 m0 a.out (ref (u64At m0 a.n)) hout_fit (ref_lt _ hn_lt64)
      · intro p hnw
        have hnr_eq : newtonRun (u64At m0 a.n) (u64At m0 a.n) ((u64At m0 a.n + 1) / 2) = ref (u64At m0 a.n) := by
          rw [newtonRun_eq_sqrt, ref_eq_sqrt _ hn_lt64]
        rw [hmem' p, hnr_eq]
        apply memWrite64_read_other m0 (BitVec.ofNat 64 a.out) (BitVec.ofNat 64 (ref (u64At m0 a.n))) p
        intro k hk heq
        apply hnw
        unfold spec; simp only [Lantern.Contract.bytes, Within]
        have ha_lt : a.out < 2 ^ 64 := by unfold Fits at hout_fit; omega
        have hpn : p.toNat = a.out + k := by
          rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold Fits at hout_fit; omega)]
        rw [hpn]; exact ⟨by omega, by omega⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry ⟨hfix, hadm⟩
  obtain ⟨f, evs, hrun, _, _, _, _, _, _, _⟩ := eval_entry e m a hfix hadm hentry
  refine ⟨⟨f, Contract.project e f.cpu evs, ⟨evs, hrun, rfl⟩⟩, ?_⟩
  intro f' r hex'
  rcases hex' with ⟨evs', hr', rfl⟩
  obtain ⟨hlen', hacc', hevs', hret', ha0', hhold', hunch'⟩ :=
    eval_entry_det e m a hfix hadm hentry hr'
  have hsteps : evs'.length ≤ stepBound m a := by
    rw [hlen']
    unfold stepBound
    by_cases hmax : u64At m a.n = 2 ^ 64 - 1
    · simp [hmax]
    · have hlt : u64At m a.n < 2 ^ 64 - 1 := by have := u64At_lt m a.n; omega
      have hcnt := newtonCount_le (u64At m a.n) hlt
      simp only [hmax, ↓reduceIte]
      omega
  have hcalls : Contract.calls e evs' = [] := calls_eq_nil e evs' (fun ev hev => (hevs' ev hev).2)
  have hstack : Contract.stackUse e evs' = 0 := stackUse_eq_zero_of_events e evs' (fun ev hev => (hevs' ev hev).1)
  have hreads_spec : ∀ p ∈ Contract.dataBytes e false evs', spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [dataBytes_eq_filter e false (BitVec.ofNat 64 a.n) (BitVec.ofNat 64 a.out) evs' hacc'] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range, Bool.false_eq_true, ↓reduceIte] at hp
    rcases hp with ⟨⟨i, hi, rfl⟩, _⟩
    left
    unfold spec; simp only [Lantern.Contract.bytes, Within]
    rcases hentry with ⟨_, _, hn_fit, _, _⟩
    unfold Fits at hn_fit
    have ha_lt : a.n < 2 ^ 64 := by omega
    have hadd : (BitVec.ofNat 64 a.n + BitVec.ofNat 64 i).toNat = a.n + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.n + i < 2 ^ 64)]
    rw [hadd]; exact ⟨by omega, by omega⟩
  have hwrites_spec : ∀ p ∈ Contract.dataBytes e true evs', spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [dataBytes_eq_filter e true (BitVec.ofNat 64 a.n) (BitVec.ofNat 64 a.out) evs' hacc'] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range, ↓reduceIte] at hp
    rcases hp with ⟨⟨i, hi, rfl⟩, _⟩
    left
    unfold spec; simp only [Lantern.Contract.bytes, Within]
    rcases hentry with ⟨_, _, _, hout_fit, _⟩
    unfold Fits at hout_fit
    have ha_lt : a.out < 2 ^ 64 := by omega
    have hadd : (BitVec.ofNat 64 a.out + BitVec.ofNat 64 i).toNat = a.out + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.out + i < 2 ^ 64)]
    rw [hadd]; exact ⟨by omega, by omega⟩
  have hstatus : (f'.cpu.reg 10).toNat = 0 := by rw [ha0']; rfl
  refine ⟨?_, hret'⟩
  refine
    { result := ⟨by simp only [Contract.project, hstatus]; rfl, hhold'⟩
      writes := hwrites_spec
      reads := hreads_spec
      unchanged := fun p hnw _ _ => hunch' p hnw
      rollback := fun _ p hst => by cases hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp [Contract.project, hcalls] at hc
      stack := by simp [Contract.project, hstack]
      steps := by simp [Contract.project]; exact hsteps
      effects := rfl }

private theorem samePCs {cr : Addr → Nat → Bool} {m u : SailMachine}
    {s f : CPU} {xs : List Event} (h : FnRun cr m s u f xs)
    {v : SailMachine} {t g : CPU} {ys : List Event}
    (h' : FnRun cr m t v g ys) (pc : s.pc = t.pc) :
    xs.map Event.pc = ys.map Event.pc := by
  induction h generalizing t ys with
  | ret hr st _ _ =>
    obtain ⟨_,rfl,_,_⟩ := fnRun_ret_inv hr st h'
    simp only [List.map_cons,List.map_nil,pc]
  | step hn st ag _ _ ih =>
    obtain ⟨_,_,rfl,ag',_,tail⟩ := fnRun_step_inv hn st h'
    have eq := Option.some.inj (ag.pc.symm.trans ag'.pc)
    simp only [List.map_cons,pc,ih tail eq]

def controlExecution (e : Contract.Env) (f : Contract.Final) (pcs : List (BitVec 64)) : Prop :=
  ∃ tr, e.execRun e.sail e.cpu f.sail f.cpu tr ∧ pcs = tr.map Event.pc

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e1 e2 m1 m2 a f1 f2 x y hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hsp hpub hex1 hex2
  obtain ⟨evs1,hr1,rfl⟩ := hex1
  obtain ⟨evs2,hr2,rfl⟩ := hex2
  obtain ⟨_,_,hrun1,_,_,pc1,_⟩ := eval_entry e1 m1 a hfix1 hadm1 hent1
  obtain ⟨_,_,hrun2,_,_,pc2,_⟩ := eval_entry e2 m2 a hfix2 hadm2 hent2
  rw [hfix1.2.2.2.2.2.2] at hrun1 hr1
  rw [hfix2.2.2.2.2.2.2] at hrun2 hr2
  have hu64_eq : u64At m1 a.n = u64At m2 a.n := by
    rcases hent1 with ⟨_, _, hn_fit, _, _⟩
    unfold u64At
    simp only [readLE]
    have hbyte : ∀ k < 8, m1 (addr (a.n + k)) = m2 (addr (a.n + k)) := by
      intro k hk
      apply hpub
      · unfold spec; unfold Fits at hn_fit
        simp only [Lantern.Contract.bytes, Within, addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.n + k < 2 ^ 64)]
        exact ⟨by omega, by omega⟩
      · unfold spec; simp
    have hb : ∀ k < 8, (byteAt m1 (a.n + k)).toNat = (byteAt m2 (a.n + k)).toNat := by
      intro k hk; simp only [byteAt, hbyte k hk]
    rw [show a.n + 1 + 1 = a.n + 2 from rfl,
        show a.n + 2 + 1 = a.n + 3 from rfl,
        show a.n + 3 + 1 = a.n + 4 from rfl,
        show a.n + 4 + 1 = a.n + 5 from rfl,
        show a.n + 5 + 1 = a.n + 6 from rfl,
        show a.n + 6 + 1 = a.n + 7 from rfl,
        show (byteAt m1 a.n).toNat = (byteAt m2 a.n).toNat from hb 0 (by decide),
        hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rw [← samePCs hrun1 hr1 rfl,← samePCs hrun2 hr2 rfl,pc1,pc2,hu64_eq,hsp.1]

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hsp hpub hex1 hex2
  rcases hex1 with ⟨evs1, hr1, rfl⟩
  rcases hex2 with ⟨evs2, hr2, rfl⟩
  obtain ⟨hlen1, hacc1, hevs1, _⟩ := eval_entry_det e1 m1 a hfix1 hadm1 hent1 hr1
  obtain ⟨hlen2, hacc2, hevs2, _⟩ := eval_entry_det e2 m2 a hfix2 hadm2 hent2 hr2
  have hu64_eq : u64At m1 a.n = u64At m2 a.n := by
    rcases hent1 with ⟨_, _, hn_fit, _, _⟩
    unfold u64At
    simp only [readLE]
    have hbyte : ∀ k < 8, m1 (addr (a.n + k)) = m2 (addr (a.n + k)) := by
      intro k hk
      apply hpub
      · unfold spec; unfold Fits at hn_fit
        simp only [Lantern.Contract.bytes, Within, addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.n + k < 2 ^ 64)]
        exact ⟨by omega, by omega⟩
      · unfold spec; simp
    have hb : ∀ k < 8, (byteAt m1 (a.n + k)).toNat = (byteAt m2 (a.n + k)).toNat := by
      intro k hk; simp only [byteAt, hbyte k hk]
    rw [show a.n + 1 + 1 = a.n + 2 from rfl,
        show a.n + 2 + 1 = a.n + 3 from rfl,
        show a.n + 3 + 1 = a.n + 4 from rfl,
        show a.n + 4 + 1 = a.n + 5 from rfl,
        show a.n + 5 + 1 = a.n + 6 from rfl,
        show a.n + 6 + 1 = a.n + 7 from rfl,
        show (byteAt m1 a.n).toNat = (byteAt m2 a.n).toNat from hb 0 (by decide),
        hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rcases hsp with ⟨hbase, htb, _, hbd, _, _, hsp_reg, hregs⟩
  have h10 : e1.cpu.reg 10 = e2.cpu.reg 10 := hregs 10 (by simp [lp64dArgRegs])
  have h11 : e1.cpu.reg 11 = e2.cpu.reg 11 := hregs 11 (by simp [lp64dArgRegs])
  have hreads : Contract.dataBytes e1 false evs1 = Contract.dataBytes e2 false evs2 := by
    rw [dataBytes_eq_filter e1 false (BitVec.ofNat 64 a.n) (BitVec.ofNat 64 a.out) evs1 hacc1,
      dataBytes_eq_filter e2 false (BitVec.ofNat 64 a.n) (BitVec.ofNat 64 a.out) evs2 hacc2]
    congr 1; funext p
    simp only [Contract.stack, Contract.image, Within, hbase, htb, hbd, hsp_reg]
  have hwrites : Contract.dataBytes e1 true evs1 = Contract.dataBytes e2 true evs2 := by
    rw [dataBytes_eq_filter e1 true (BitVec.ofNat 64 a.n) (BitVec.ofNat 64 a.out) evs1 hacc1,
      dataBytes_eq_filter e2 true (BitVec.ofNat 64 a.n) (BitVec.ofNat 64 a.out) evs2 hacc2]
    congr 1; funext p
    simp only [Contract.stack, Contract.image, Within, hbase, htb, hbd, hsp_reg]
  have hcalls1 := calls_eq_nil e1 evs1 (fun ev hev => (hevs1 ev hev).2)
  have hcalls2 := calls_eq_nil e2 evs2 (fun ev hev => (hevs2 ev hev).2)
  have hsteps : evs1.length = evs2.length := by rw [hlen1, hlen2, hu64_eq]
  refine ⟨hreads, hwrites, ?_, rfl, hsteps⟩
  simp only [Contract.project, hcalls1, hcalls2]

/-! ### Non-Vacuity Concrete Witness -/

private def testCPU : CPU where
  pc := 0x80100000#64
  regs := fun r =>
    if r = 1#5 then 0x80200000#64
    else if r = 2#5 then 0x80010000#64
    else if r = 10#5 then 0x80200000#64
    else if r = 11#5 then 0x80200008#64
    else 0#64
  mem := fun _ => 0#8

private def testMem : Std.ExtHashMap Nat (BitVec 8) :=
  let codeMem := mkCodeMem 52 (paddedByte 0#8 0#8)
  (List.range 16).foldl (fun acc i => acc.insert (0x80200000 + i) 0#8) codeMem

private def testSail : SailMachine :=
  let baseSail := mkTestSail testMem testCPU
  { baseSail with regs := baseSail.regs.insert .misa ((1#64 <<< 12) ||| (1#64 <<< 2)) }

private theorem testSail_pma_gen (m' : SailMachine)
    (hpma : m'.regs.get? .pma_regions = some testPMA)
    (a : BitVec 64) (n : Nat) (hn : n = 2 ∨ n = 4 ∨ n = 8) (hal : a.toNat % n = 0)
    (hlo : 0x80100000 ≤ a.toNat) (hhi : a.toNat + n ≤ 0x90000000)
    (acc : MemoryAccessType mem_payload)
    (hacc : acc = .InstructionFetch () ∨ acc = .Load .Data ∨ acc = .Store .Data) :
    (pmaCheck (.Physaddr a) n acc .PBMT_PMA false).run m' =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m' := by
  have htb : to_bits (l := 64) n = BitVec.ofNat 64 n := by
    rcases hn with rfl | rfl | rfl <;> rfl
  have hzop : ∀ x y : BitVec 64, x.toNat ≤ y.toNat → zopz0zIzJ_u x y = true := fun x y hxy =>
    decide_eq_true (Int.ofNat_le.mpr hxy)
  have hsub : range_subset a (to_bits (l := 64) n) 0x80000000#64 0x10000000#64 = true := by
    rw [htb]
    simp only [range_subset, Bool.and_eq_true]
    have ha1 : (a - 0x80000000#64).toNat = a.toNat - 0x80000000 := by bv_omega
    have hn64 : n < 2 ^ 64 := by rcases hn with rfl | rfl | rfl <;> omega
    have ha2 : (a + BitVec.ofNat 64 n - 0x80000000#64).toNat = a.toNat + n - 0x80000000 := by
      have hadd : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub_of_le (by change (0x80000000#64).toNat ≤ (a + BitVec.ofNat 64 n).toNat; rw [hadd]; change 0x80000000 ≤ a.toNat + n; omega)]
      rw [hadd]; rfl
    have hsub_const : (0x80000000#64 + 0x10000000#64 - 0x80000000#64).toNat = 0x10000000 := by decide
    refine ⟨hzop _ _ (by rw [ha1, hsub_const]; omega), hzop _ _ (by rw [ha2]; omega), hzop _ _ (by rw [ha1, ha2]; rcases hn with rfl | rfl | rfl <;> omega)⟩
  have hmatch : matching_pma_region testPMA (.Physaddr a) n = some testPMA.head! := by
    change (if range_subset (BitVec.setWidth 64 a) (to_bits n) 0x80000000#64 0x10000000#64 = true then
      some testPMA.head! else none) = some testPMA.head!
    rw [BitVec.setWidth_eq, hsub]; rfl
  have hal_paddr : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
    have hmod : (Int.ofNat a.toNat).tmod ↑n = Int.ofNat (a.toNat % n) := rfl
    rw [hmod, hal]; rfl
  have hreg := run_readRegister m' hpma
  simp only [pmaCheck, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, run_exceptT_lift,
    ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map, hreg,
    hmatch, override_PMA, mag_pma_check, is_mag_applicable_access,
    hal_paddr, Bool.true_or, ↓reduceIte, run_pure]
  rcases hacc with rfl | rfl | rfl <;> rfl

private theorem intRange_loop_0_15 {m : SailMachine}
    (r : IntRange) (hst : r.start = 0) (hsp : r.stop = 15) (hstep : r.step = 1)
    (f : (i : Int) → i ∈ r → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i (hi : i ∈ r), (ExceptT.run (f i hi ())).run m = .ok (.ok (.yield ())) m) :
    ∀ cur : Int, 0 ≤ cur → (hmod : (cur - r.start) % r.step = 0) →
      ∀ k : Nat, (16 - cur).toNat = k →
      (ExceptT.run (IntRange.forIn'.loop r f () cur hmod)).run m = .ok (.ok ()) m := by
  intro cur h0 hmod k hk
  induction k generalizing cur with
  | zero =>
    rw [IntRange.forIn'.loop]
    have hgt : 15 < cur := by omega
    have hnot : ¬ cur ∈ r := by
      intro hc
      have := hc.1
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hsp] at this
      omega
    simp [hnot, ExceptT.run_pure]
  | succ k ih =>
    rw [IntRange.forIn'.loop]
    have hle : cur ≤ 15 := by omega
    have hmem : cur ∈ r := by
      refine ⟨?_, hmod⟩
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hst, hsp]
      omega
    simp only [hmem, ↓reduceDIte, ExceptT.run_bind, run_bind, hf cur hmem]
    exact ih (cur + r.step) (by omega) _ (by omega)

private theorem intRange_forIn_0_15 {m : SailMachine} (stop : Int) (hsp : stop = 15)
    {hpos : (1 : Int) ≠ 0}
    (f : Int → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i : Int, 0 ≤ i → i ≤ 15 → (ExceptT.run (f i ())).run m = .ok (.ok (.yield ())) m) :
    (ExceptT.run (forIn ({ stop := stop, step_pos := hpos } : IntRange) () f)).run m =
      .ok (.ok ()) m := by
  subst hsp
  change (ExceptT.run (IntRange.forIn' ({ stop := 15, step_pos := hpos } : IntRange) ()
    (fun i _ r => f i r))).run m = .ok (.ok ()) m
  rw [IntRange.forIn']
  refine intRange_loop_0_15 ({ stop := 15, step_pos := hpos } : IntRange) rfl rfl rfl
    (fun i _ r => f i r) ?_ 0 (Int.le_refl 0) rfl 16 rfl
  intro i hi
  have hmem := hi.1
  simp only [show (1 : Int) > 0 by decide, ↓reduceIte] at hmem
  exact hf i hmem.1 hmem.2

private theorem testSail_pmp_gen (m' : SailMachine)
    (hcfg : m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)))
    (hadr : m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)))
    (a : BitVec 64) (n : Nat) (acc : MemoryAccessType mem_payload) :
    (pmpCheck (.Physaddr a) n acc .Machine).run m' = .ok none m' := by
  have hread : ∀ i : Nat, i < 64 →
      (pmpReadAddrReg i).run m' = .ok (0#64 : BitVec 64) m' := by
    intro i hi
    have hidx1 : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by simp [hi]
    have hidx2 : (Vector.replicate 64 (0#64 : BitVec 64))[i]! = 0#64 := by simp [hi]
    have hacc : Sail.BitVec.access (_get_Pmpcfg_ent_A 0#8) 1 = 0#1 := rfl
    have hgr : (sys_pmp_grain ≥b 1) = false := by decide
    simp only [pmpReadAddrReg, run_bind, run_readRegister m' hcfg, hidx1,
      run_pure, run_readRegister m' hadr, hidx2, hacc, hgr, Bool.false_eq_true, ↓reduceIte]
  rw [pmpCheck]
  have hsysC : (sys_pmp_count == 0) = false := by decide
  rw [hsysC]; dsimp only [beq_iff_eq]
  simp only [SailME.run, PreSail.PreSailME.run, Bool.false_eq_true, ↓reduceIte,
    ExceptT.run_bind, run_bind]
  rw [intRange_forIn_0_15 (sys_pmp_count - 1) (by decide)]
  · simp only [ExceptT.run_pure]; rfl
  · intro i hi0 hi15
    have hlt64 : i.toNat < 64 := by omega
    have hidx : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by
      change (Vector.replicate 64 (0#8 : BitVec 8))[i.toNat]! = 0#8
      simp [hlt64]
    have hmatch : ∀ prev,
        (pmpMatchAddr (.Physaddr a) (to_bits n) 0#8 0#64 prev).run m' =
          .ok .PMP_NoMatch m' := fun _ => rfl
    by_cases hgt : i > 0
    · have hb : (i>b0) = true := decide_eq_true hgt
      simp only [hb, ↓reduceIte, liftM, lift_sail, run_exceptT_lift, ExceptT.run_bind,
        ExceptT.run_pure, run_bind, run_map, hread _ (by omega : (i - 1).toNat < 64),
        run_readRegister m' hcfg, hidx, hread i.toNat hlt64, hmatch, run_pure]
    · have hb : (i>b0) = false := decide_eq_false hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte, liftM, lift_sail, run_exceptT_lift,
        ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map,
        run_readRegister m' hcfg, hidx, hread i.toNat hlt64, hmatch, run_pure]

private theorem testSail_mmio_r_gen (m' : SailMachine)
    (hhtif : m'.regs.get? .htif_tohost_base = some none)
    (a : BitVec 64) (n : Nat) (hlo : 0x80100000 ≤ a.toNat) :
    (within_mmio_readable (.Physaddr a) n).run m' = .ok false m' := by
  have hclint : (within_clint (.Physaddr a) n).run m' = .ok false m' := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hcb_le
      apply decide_eq_false
      have hcb : plat_clint_base.toNat + plat_clint_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hcb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hcb_le ⊢
      omega
  have hsig : (within_sig (.Physaddr a) n).run m' = .ok false m' := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hsb_le
      apply decide_eq_false
      have hsb : plat_sig_base.toNat + plat_sig_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hsb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hsb_le ⊢
      omega
  have hrvfi : get_config_rvfi () = false := rfl
  simp only [within_mmio_readable, hrvfi, Bool.false_eq_true, ↓reduceIte, run_orM, hclint, hsig,
    within_htif_readable, within_htif_writable, run_bind, run_readRegister m' hhtif,
    run_pure, Bool.false_and]

private theorem testSail_mmio_w_gen (m' : SailMachine)
    (hhtif : m'.regs.get? .htif_tohost_base = some none)
    (a : BitVec 64) (n : Nat) (hlo : 0x80100000 ≤ a.toNat) :
    (within_mmio_writable (.Physaddr a) n).run m' = .ok false m' := by
  have hclint : (within_clint (.Physaddr a) n).run m' = .ok false m' := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hcb_le
      apply decide_eq_false
      have hcb : plat_clint_base.toNat + plat_clint_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hcb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hcb_le ⊢
      omega
  have hsig : (within_sig (.Physaddr a) n).run m' = .ok false m' := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hsb_le
      apply decide_eq_false
      have hsb : plat_sig_base.toNat + plat_sig_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hsb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hsb_le ⊢
      omega
  have hrvfi : get_config_rvfi () = false := rfl
  simp only [within_mmio_writable, hrvfi, Bool.false_eq_true, ↓reduceIte, run_orM, hclint, hsig,
    within_htif_writable, run_bind, run_readRegister m' hhtif, run_pure, Bool.false_and]

private theorem testSail_board :
    Board 0x80100000#64
      (fun p n => decide (0x80200000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200010))
      (fun p n => decide (0x80200008 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200010))
      testSail := by
  have hsys_regs : ∀ (m' : SailMachine), SystemRegistersAgree testSail m' →
      m'.regs.get? .pma_regions = some testPMA ∧
      m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)) ∧
      m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)) ∧
      m'.regs.get? .htif_tohost_base = some none := by
    intro m' hsys
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsys .pma_regions ⟨by decide, by decide, rfl⟩]; simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · rw [hsys .pmpcfg_n ⟨by decide, by decide, rfl⟩]; simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · rw [hsys .pmpaddr_n ⟨by decide, by decide, rfl⟩]; simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · rw [hsys .htif_tohost_base ⟨by decide, by decide, rfl⟩]; simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ⟨0#64, ?_, rfl⟩, ⟨(1#64 <<< 12) ||| (1#64 <<< 2), ?_, by decide⟩, ?_⟩
    · simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [testSail, mkTestSail]
    · simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  · refine ⟨(1#64 <<< 12) ||| (1#64 <<< 2), ?_, by decide⟩
    simp [testSail, mkTestSail]
  · intro m' hsys off n hn hal hoff
    obtain ⟨hpma, hcfg, hadr, hhtif⟩ := hsys_regs m' hsys
    have had : (0x80100000#64 + BitVec.ofNat 64 off).toNat = 0x80100000 + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80100000 + off < 2 ^ 64)]
    have hmod : (0x80100000#64 + BitVec.ofNat 64 off).toNat % n = 0 := by
      rw [had]; rcases hn with rfl | rfl <;> omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact testSail_pma_gen m' hpma _ n (by rcases hn with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
        hmod (by omega) (by omega) (.InstructionFetch ()) (Or.inl rfl)
    · exact testSail_pmp_gen m' hcfg hadr _ n (.InstructionFetch ())
    · exact testSail_mmio_r_gen m' hhtif _ n (by omega)
  · intro m' a hsys hcr ha hn
    obtain ⟨hpma, hcfg, hadr, hhtif⟩ := hsys_regs m' hsys
    have h0 := of_decide_eq_true (hcr 0 (by decide))
    rw [BitVec.add_zero] at h0
    refine ⟨hn, ?_, ?_, ?_⟩
    · exact testSail_pma_gen m' hpma a 8 (Or.inr (Or.inr rfl)) ha (by omega) (by omega) (.Load .Data) (Or.inr (Or.inl rfl))
    · exact testSail_pmp_gen m' hcfg hadr a 8 (.Load .Data)
    · exact testSail_mmio_r_gen m' hhtif a 8 (by omega)
  · intro m' a hsys hcw ha hn
    obtain ⟨hpma, hcfg, hadr, hhtif⟩ := hsys_regs m' hsys
    have h0 := of_decide_eq_true (hcw 0 (by decide))
    rw [BitVec.add_zero] at h0
    refine ⟨hn, ?_, ?_, ?_, ?_⟩
    · exact testSail_pma_gen m' hpma a 8 (Or.inr (Or.inr rfl)) ha (by omega) (by omega) (.Store .Data) (Or.inr (Or.inr rfl))
    · exact testSail_pmp_gen m' hcfg hadr a 8 (.Store .Data)
    · exact testSail_mmio_r_gen m' hhtif a 8 (by omega)
    · exact testSail_mmio_w_gen m' hhtif a 8 (by omega)

private theorem testSail_loaded : Loaded 0x80100000#64 testSail := by
  refine ⟨0#8, 0#8, ?_⟩
  have hcl := mkTestSail_codeLoaded 52 (paddedByte 0#8 0#8) testCPU (by decide)
  intro i hi
  have h1 := hcl i hi
  have had : (0x80100000#64 + BitVec.ofNat 64 i).toNat = 0x80100000 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 0x80100000 + i < 2 ^ 64)]
  have hmem_eq' : testSail.mem.get? (0x80100000 + i) =
      (mkTestSail (mkCodeMem 52 (paddedByte 0#8 0#8)) testCPU).mem.get? (0x80100000 + i) := by
    have hf : ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)),
        (l.foldl (fun a j => a.insert (0x80200000 + j) 0#8) acc).get? (0x80100000 + i) =
          acc.get? (0x80100000 + i) := by
      intro l acc
      induction l generalizing acc with
      | nil => rfl
      | cons j js ih =>
        rw [List.foldl_cons, ih]
        change (acc.insert (0x80200000 + j) 0#8)[0x80100000 + i]? = acc[0x80100000 + i]?
        have hne : 0x80200000 + j ≠ 0x80100000 + i := by omega
        simp [Std.ExtHashMap.getElem?_insert, hne]
    exact hf (List.range 16) _
  rw [had, hmem_eq']
  simpa [had] using h1

private theorem testSail_agree : RegistersAgree testSail testCPU := by
  have hag := mkTestSail_agree testMem testCPU
  refine ⟨?_, ?_⟩
  · simp [testSail, mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro r
    have hg := hag.gprs r
    unfold readGpr at hg ⊢
    split
    · next hr0 => simp [hr0] at hg; rw [hr0]; exact congrArg some hg
    · next hr0 =>
      simp only [hr0, ↓reduceIte] at hg
      have hne : (gpr r).val ≠ .misa := by
        intro heq
        have := gpr_index r
        rw [heq] at this
        exact hr0 this.symm
      simpa [testSail, Std.ExtDHashMap.get?_insert, hne.symm] using hg

private theorem testSail_ram :
    RAMReadAgrees (fun p n => decide (0x80200000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200010))
      testCPU.mem testSail := by
  intro p hp
  have hp' := of_decide_eq_true hp
  have hk : ∃ j < 16, p.toNat = 0x80200000 + j := ⟨p.toNat - 0x80200000, by omega, by omega⟩
  rcases hk with ⟨j, hj, hp_eq⟩
  change testSail.mem[p.toNat]? = some 0#8
  rw [hp_eq]
  have hf : ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)) (k : Nat),
      l.Nodup → k ∈ l →
      (l.foldl (fun a x => a.insert (0x80200000 + x) 0#8) acc)[0x80200000 + k]? = some 0#8 := by
    intro l acc k hnd hmem
    induction l generalizing acc with
    | nil => simp at hmem
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hmem with heq_k | htail
      · subst heq_k
        have hkeep : ∀ (ys : List Nat) (acc2 : Std.ExtHashMap Nat (BitVec 8)),
            k ∉ ys → (ys.foldl (fun a y => a.insert (0x80200000 + y) 0#8) acc2)[0x80200000 + k]? =
              acc2[0x80200000 + k]? := by
          intro ys acc2 hnot
          induction ys generalizing acc2 with
          | nil => rfl
          | cons y ys ihy =>
            rw [List.foldl_cons, ihy _ (fun h => hnot (List.mem_cons_of_mem _ h))]
            have hne_yk : y ≠ k := fun h => hnot (h ▸ List.mem_cons_self)
            have hne : 0x80200000 + y ≠ 0x80200000 + k := by omega
            rw [Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]; rfl
        rw [hkeep xs _ hnd.1]
        simp
      · exact ih _ hnd.2 htail
  exact hf (List.range 16) _ j List.nodup_range (List.mem_range.mpr hj)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := { n := 0x80200000, out := 0x80200008 }
  let cr : Addr → Nat → Bool := fun p n => decide (0x80200000 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200010)
  let cw : Addr → Nat → Bool := fun p n => decide (0x80200008 ≤ p.toNat ∧ p.toNat + n ≤ 0x80200010)
  let e : Env :=
    { sail := testSail
      cpu := testCPU
      base := 0x80100000#64
      textBytes := bytes0.size
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree testSail testCPU ∧ RAMReadAgrees cr testCPU.mem testSail
      board := Board 0x80100000#64 cr cw testSail
      placed := (0x80100000#64 : Addr).toNat % 4 = 0 ∧ (0x80100000#64 : Addr).toNat + 52 ≤ 2 ^ 64
      imageRead := Loaded 0x80100000#64 testSail
      canRead := cr
      canWrite := cw
      execRun := FnRun cr }
  refine ⟨e, fun _ => 0#8, a,
    ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide, Or.inl (by decide)⟩,
    ⟨rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩, ?_⟩
  refine
    { board := testSail_board
      view := ⟨testSail_agree, testSail_ram⟩
      placed := ⟨by decide, by decide⟩
      imageRead := testSail_loaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        simp only [argList, List.length_cons, List.length_nil] at hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp [argList, a] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := ⟨by decide, by decide⟩
      raEven := by decide
      stackApart := fun p hp => by
        simp [Contract.stack, e, testCPU, CPU.reg] at hp
        omega
      dataApart := fun p hp => by
        unfold spec at hp; simp only [Lantern.Contract.bytes, Within, a] at hp
        unfold Contract.image Within
        change ¬(0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100000 + bytes0.size)
        rw [bytes0_size]
        omega
      stackPerm := fun p hp => by
        simp [Contract.stack, e, testCPU, CPU.reg] at hp
        omega
      readPerm := fun p hp => by
        unfold spec at hp; simp only [Lantern.Contract.bytes, Within, a] at hp
        exact decide_eq_true (by omega)
      writePerm := fun p hp => by
        unfold spec at hp; simp only [Lantern.Contract.bytes, Within, a] at hp
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩ }

end Lantern.Proofs.RISCV64.lantern_integer_squareroot

namespace Lantern.RISCV64.lantern_integer_squareroot

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IntegerSquareroot.Args :=
  Lantern.Proofs.RISCV64.lantern_integer_squareroot.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.IntegerSquareroot.Args → Nat :=
  Lantern.Proofs.RISCV64.lantern_integer_squareroot.stepBound

theorem equal : Lantern.Reference.IntegerSquareroot.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_integer_squareroot.equal

theorem publicTrace : Lantern.Reference.IntegerSquareroot.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_integer_squareroot.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.IntegerSquareroot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_integer_squareroot.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.IntegerSquareroot.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.IntegerSquareroot.spec.entry m a → Lantern.Reference.IntegerSquareroot.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.IntegerSquareroot.spec.readable m a p → ¬Lantern.Reference.IntegerSquareroot.spec.secret m a p → m p = n p) →
      Lantern.Proofs.RISCV64.lantern_integer_squareroot.controlExecution e f xs → Lantern.Proofs.RISCV64.lantern_integer_squareroot.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.RISCV64.lantern_integer_squareroot.controlTrace

end Lantern.RISCV64.lantern_integer_squareroot
end
