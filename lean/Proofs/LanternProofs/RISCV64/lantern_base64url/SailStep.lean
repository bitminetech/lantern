import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.lantern_base64url.Decode

/-!
Self-contained Sail execution bridge for `lantern_base64url` on RV64GC (`LeanRV64D`).
Connects `Lantern.Models.RISCV64.stepScalar` over `SailMachine` directly to
`Lantern.Proofs.RISCV64.Contract.CPU` and `Lantern.Reference.Memory` with only
standard Lean axioms.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_base64url

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract

/-! ## Symbolic CPU helpers and ordinary RAM window -/

def cpuAdvance (s : CPU) (bytes : Nat) : CPU :=
  { s with pc := s.pc + BitVec.ofNat 64 bytes }

def cpuPut (s : CPU) (r : Reg) (v : Addr) : CPU :=
  if r = 0 then s else { s with regs := fun q => if q = r then v else s.regs q }

@[simp] theorem cpuAdvance_pc (s : CPU) (n : Nat) :
    (cpuAdvance s n).pc = s.pc + BitVec.ofNat 64 n := rfl

@[simp] theorem cpuPut_pc (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut s r v).pc = s.pc := by
  unfold cpuPut; split <;> rfl

@[simp] theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

@[simp] theorem cpuAdvance_mem (s : CPU) (n : Nat) :
    (cpuAdvance s n).mem = s.mem := rfl

@[simp] theorem cpuPut_mem (s : CPU) (r : Reg) (v : Addr) :
    (cpuPut s r v).mem = s.mem := by
  unfold cpuPut; split <;> rfl

theorem cpuPut_reg (s : CPU) (d r : Reg) (v : Addr) :
    (cpuPut s d v).reg r = if r = 0 then 0 else if r = d then v else s.reg r := by
  unfold cpuPut CPU.reg
  by_cases hd : d = 0 <;> by_cases hr0 : r = 0 <;> by_cases hrd : r = d <;> simp_all

def writeMem1 (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) : Lantern.Reference.Memory :=
  fun p => if p = a then v else m p

def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

theorem RAMWindow.noWrap {a : Addr} {n : Nat} (h : RAMWindow a n) : a.toNat + n ≤ 2 ^ 64 := by
  have := h.2; omega

theorem RAMWindow.offset {a : Addr} {n k size : Nat} (h : RAMWindow a n)
    (hk : k + size ≤ n) : RAMWindow (a + BitVec.ofNat 64 k) size := by
  have h1 := h.1
  have h2 := h.2
  have hnat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + k < 2 ^ 64 by omega)]
  exact ⟨by rw [hnat]; omega, by rw [hnat]; omega⟩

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

structure ScalarBoard (s : SailMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  privilege : s.regs.get? .cur_privilege = some .Machine
  status : s.regs.get? .mstatus = some 0
  security : s.regs.get? .mseccfg = some 0
  pmpConfig : s.regs.get? .pmpcfg_n = some (.replicate 64 0)
  pmpAddresses : s.regs.get? .pmpaddr_n = some (.replicate 64 0)
  htif : s.regs.get? .htif_tohost_base = some none
  pma : s.regs.get? .pma_regions = some [scalarRAMRegion]

def scalarBoardInit : SailMachine :=
  let s : SailMachine := default
  let regs := s.regs
    |>.insert Register.misa 0x800000000014112d
    |>.insert Register.cur_privilege .Machine
    |>.insert Register.mstatus 0
    |>.insert Register.mseccfg 0
    |>.insert Register.pmpcfg_n (.replicate 64 0)
    |>.insert Register.pmpaddr_n (.replicate 64 0)
    |>.insert Register.htif_tohost_base none
    |>.insert Register.pma_regions [scalarRAMRegion]
  { s with regs }

theorem scalarBoardInit_board : ScalarBoard scalarBoardInit := by
  constructor <;> simp [scalarBoardInit, Std.ExtDHashMap.get?_insert]

/-! ## GPR / PC / System register correspondence -/

private abbrev Gpr := { r : Register // RegisterType r = Addr }

private def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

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

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  intro n hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def readGpr (m : SailMachine) (r : Reg) : Option Addr :=
  if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

structure RegistersAgree (m : SailMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r, readGpr m r = some (s.reg r)

def RAMAgrees (mem : Lantern.Reference.Memory) (s : SailMachine) : Prop :=
  ∀ a : Addr, RAMWindow a 1 → s.mem.get? a.toNat = some (mem a)

structure StateAgrees (m : SailMachine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees s.mem m

def writeGpr (m : SailMachine) (r : Reg) (v : Addr) : SailMachine :=
  if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

def setNextPC (m : SailMachine) (value : Addr) : SailMachine :=
  { m with regs := m.regs.insert .nextPC value }

def setPC (m : SailMachine) (value : Addr) : SailMachine :=
  { m with regs := m.regs.insert .PC value }

def IsSystemRegister (r : Register) : Prop :=
  r ≠ .PC ∧ r ≠ .nextPC ∧ gprIndex r = 0

instance (r : Register) : Decidable (IsSystemRegister r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def SystemRegistersAgree (m m' : SailMachine) : Prop :=
  ∀ r, IsSystemRegister r → m'.regs.get? r = m.regs.get? r

theorem SystemRegistersAgree.trans {m m' m'' : SailMachine}
    (h1 : SystemRegistersAgree m m') (h2 : SystemRegistersAgree m' m'') :
    SystemRegistersAgree m m'' :=
  fun r hr => (h2 r hr).trans (h1 r hr)

private theorem get_insert_other
    (m : SailMachine) (a b : Register) (v : RegisterType a) (h : a ≠ b) :
    (m.regs.insert a v).get? b = m.regs.get? b := by
  rw [Std.ExtDHashMap.get?_insert]; simp [h]

theorem SystemRegistersAgree.writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    SystemRegistersAgree m (writeGpr m d v) := by
  intro r hr
  unfold lantern_base64url.writeGpr
  split
  · rfl
  · rename_i hd
    apply get_insert_other
    intro e; apply hd; rw [← gpr_index d, e]; exact hr.2.2

theorem SystemRegistersAgree.setNextPC (m : SailMachine) (v : Addr) :
    SystemRegistersAgree m (setNextPC m v) :=
  fun _ hr => get_insert_other m _ _ _ (Ne.symm hr.2.1)

theorem SystemRegistersAgree.setPC (m : SailMachine) (v : Addr) :
    SystemRegistersAgree m (setPC m v) :=
  fun _ hr => get_insert_other m _ _ _ (Ne.symm hr.1)

theorem ScalarBoard.of_system {s next : SailMachine}
    (board : ScalarBoard s) (same : SystemRegistersAgree s next) : ScalarBoard next :=
  ⟨(same .misa (by decide)).trans board.misa,
   (same .cur_privilege (by decide)).trans board.privilege,
   (same .mstatus (by decide)).trans board.status,
   (same .mseccfg (by decide)).trans board.security,
   (same .pmpcfg_n (by decide)).trans board.pmpConfig,
   (same .pmpaddr_n (by decide)).trans board.pmpAddresses,
   (same .htif_tohost_base (by decide)).trans board.htif,
   (same .pma_regions (by decide)).trans board.pma⟩

theorem RegistersAgree.next {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) : RegistersAgree (setNextPC m value) s := by
  constructor
  · exact (get_insert_other m _ _ _ (by decide : Register.nextPC ≠ .PC)).trans h.pc
  · intro r
    simpa only [readGpr, setNextPC,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_nextPC r))] using h.gprs r

theorem RegistersAgree.setPC {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) :
    RegistersAgree (setPC m value) { s with pc := value } := by
  constructor
  · exact Std.ExtDHashMap.get?_insert_self
  · intro r
    simpa only [readGpr, lantern_base64url.setPC, CPU.reg,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_pc r))] using h.gprs r

theorem RegistersAgree.put {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (d : Reg) (v : Addr) :
    RegistersAgree (writeGpr m d v) (cpuPut s d v) := by
  constructor
  · rw [cpuPut_pc]
    unfold writeGpr
    split
    · exact h.pc
    · exact (get_insert_other m _ _ _ (gpr_ne_pc d)).trans h.pc
  · intro r
    rw [cpuPut_reg]
    by_cases hz : r = 0#5
    · simp [readGpr, hz]
    by_cases hr : r = d
    · subst r; simp [readGpr, writeGpr, hz]
    by_cases hd : d = 0#5
    · simpa [writeGpr, hd, hz, hr] using h.gprs r
    · change r ≠ (0 : Reg) at hz
      change d ≠ (0 : Reg) at hd
      have hkey : (gpr d).val ≠ (gpr r).val := fun e => hr (gpr_injective e).symm
      simpa only [writeGpr, eq_false hd, ↓reduceIte, readGpr, eq_false hz, eq_false hr,
        get_insert_other m _ _ _ hkey] using h.gprs r

theorem RAMAgrees.of_mem_eq {before after : SailMachine} {mem : Lantern.Reference.Memory}
    (h : RAMAgrees mem before) (same : after.mem = before.mem) : RAMAgrees mem after := by
  intro a ha; rw [same]; exact h a ha

theorem RegistersAgree.of_regs_eq {before after : SailMachine} {s : CPU}
    (h : RegistersAgree before s) (same : after.regs = before.regs) : RegistersAgree after s := by
  refine ⟨same ▸ h.pc, ?_⟩
  intro r; simpa only [readGpr, same] using h.gprs r

private theorem cast_symm_cast {α β : Type} (h : α = β) (x : β) :
    cast h (cast h.symm x) = x := by
  subst h; rfl

def writeAllGprs (m : SailMachine) (f : Reg → Addr) : Nat → SailMachine
  | 0 => m
  | k + 1 => writeGpr (writeAllGprs m f k) (BitVec.ofNat 5 k) (f (BitVec.ofNat 5 k))

theorem SystemRegistersAgree.writeAllGprs (m : SailMachine) (f : Reg → Addr) (k : Nat) :
    SystemRegistersAgree m (writeAllGprs m f k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k' ih => exact ih.trans (SystemRegistersAgree.writeGpr _ _ _)

private theorem readGpr_writeGpr_self (m : SailMachine) (r : Reg) (v : Addr) (hr : r ≠ 0#5) :
    readGpr (writeGpr m r v) r = some v := by
  have hr0 : r ≠ 0 := hr
  simp only [readGpr, writeGpr, eq_false hr0, ↓reduceIte, Std.ExtDHashMap.get?_insert_self,
    Option.map_some]
  exact congrArg some (cast_symm_cast _ v)

private theorem readGpr_writeGpr_ne (m : SailMachine) (d r : Reg) (v : Addr) (hdr : d ≠ r) :
    readGpr (writeGpr m d v) r = readGpr m r := by
  by_cases hd : d = 0#5
  · simp [writeGpr, show d = 0 from hd]
  · by_cases hr : r = 0#5
    · simp [readGpr, show r = 0 from hr]
    · simp only [readGpr, writeGpr, show d ≠ 0 from hd, show r ≠ 0 from hr, ↓reduceIte]
      have hkey : (gpr d).val ≠ (gpr r).val := fun heq => hdr (gpr_injective heq)
      rw [Std.ExtDHashMap.get?_insert]
      simp [hkey]

private theorem readGpr_writeAllGprs (m : SailMachine) (f : Reg → Addr) (hf0 : f 0#5 = 0#64) :
    ∀ k ≤ 32, ∀ r : Reg, r.toNat < k → readGpr (writeAllGprs m f k) r = some (f r) := by
  intro k hk r hlt
  induction k with
  | zero => omega
  | succ k' ih =>
    dsimp only [writeAllGprs]
    by_cases heq : r.toNat = k'
    · have hrk : BitVec.ofNat 5 k' = r := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' < 32), heq]
      rw [hrk]
      by_cases hr0 : r = 0#5
      · subst hr0; simp [readGpr, hf0]
      · exact readGpr_writeGpr_self _ r (f r) hr0
    · have hne : BitVec.ofNat 5 k' ≠ r := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' < 32)] at this
        exact heq this.symm
      rw [readGpr_writeGpr_ne _ _ r _ hne]
      exact ih (by omega) (by omega)

def scalarStateInit (pc : Addr) (regs : Reg → Addr)
    (mem : Std.ExtHashMap Nat (BitVec 8)) : SailMachine :=
  { setPC (writeAllGprs scalarBoardInit regs 32) pc with mem := mem }

theorem scalarStateInit_board (pc : Addr) (regs : Reg → Addr)
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    ScalarBoard (scalarStateInit pc regs mem) := by
  have hregs : (scalarStateInit pc regs mem).regs =
      (setPC (writeAllGprs scalarBoardInit regs 32) pc).regs := rfl
  have hsys : SystemRegistersAgree scalarBoardInit (scalarStateInit pc regs mem) := by
    intro r hr
    rw [hregs]
    exact (SystemRegistersAgree.setPC _ _ r hr).trans
      (SystemRegistersAgree.writeAllGprs _ _ _ r hr)
  exact scalarBoardInit_board.of_system hsys

theorem scalarStateInit_regsAgree (s : CPU) (mem : Std.ExtHashMap Nat (BitVec 8)) :
    RegistersAgree (scalarStateInit s.pc s.reg mem) s := by
  have hregs : (scalarStateInit s.pc s.reg mem).regs =
      (setPC (writeAllGprs scalarBoardInit s.reg 32) s.pc).regs := rfl
  constructor
  · change (scalarStateInit s.pc s.reg mem).regs.get? .PC = some s.pc
    rw [hregs]
    exact Std.ExtDHashMap.get?_insert_self
  · intro r
    by_cases hr0 : r = 0#5
    · subst hr0; simp [readGpr, CPU.reg]
    · have hread := readGpr_writeAllGprs scalarBoardInit s.reg (by simp [CPU.reg]) 32 (Nat.le_refl 32) r r.isLt
      simp only [readGpr, show r ≠ 0 from hr0, ↓reduceIte] at hread ⊢
      rw [hregs, setPC, get_insert_other _ .PC (gpr r).val s.pc (Ne.symm (gpr_ne_pc r))]
      exact hread

/-! ## Monad and register-read/write execution lemmas -/

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : SailMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]; cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : SailMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : SailMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]; cases a m <;> rfl

theorem run_andM (x y : SailM Bool) (m : SailMachine) :
    ((x <&&> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => y.run m'
    | .ok false m' => .ok false m'
    | .error e m' => .error e m' := by
  simp only [andM, run_bind]; cases x.run m with | ok b m' => cases b <;> rfl | error _ _ => rfl

theorem run_orM (x y : SailM Bool) (m : SailMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m'
    | .ok false m' => y.run m'
    | .error e m' => .error e m' := by
  simp only [orM, run_bind]; cases x.run m with | ok b m' => cases b <;> rfl | error _ _ => rfl

theorem run_andM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <&&> y : SailM Bool).run m) = if b = true then y.run m else .ok false m := by cases b <;> rfl

theorem run_orM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <||> y : SailM Bool).run m) = if b = true then .ok true m else y.run m := by cases b <;> rfl

theorem run_exceptT_andM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : SailMachine) :
    ((ExceptT.run (pure b <&&> y : ExceptT ε SailM Bool)).run m) =
      if b = true then (ExceptT.run y).run m else .ok (.ok false) m := by cases b <;> rfl

theorem run_exceptT_orM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : SailMachine) :
    ((ExceptT.run (pure b <||> y : ExceptT ε SailM Bool)).run m) =
      if b = true then .ok (.ok true) m else (ExceptT.run y).run m := by cases b <;> rfl

theorem lift_sail {α β : Type} (a : SailM α) :
    (monadLift a : SailME β α) = ExceptT.lift a := rfl

theorem run_readRegister (m : SailMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM SailMachine).run m = .ok m m := rfl
  rw [hg]; simp only; rw [h]; rfl

theorem run_readGpr (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  refine (forall_reg (P := fun r => readGpr m r = some (s.reg r) →
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m) ?_ r) (h.gprs r)
  intro n hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _; change (rX_bits (.Regidx 0)).run m = .ok (s.reg 0) m; simp [rX_bits, rX, regval_from_reg]; rfl
  all_goals
    intro hx
    dsimp only [readGpr, gpr] at hx
    simp at hx
    first
      | simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_readRegister _ _ _ hx]
      | (obtain ⟨a, ha, hav⟩ := hx
         have key := run_readRegister _ _ _ ha
         simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, ← hav]
         exact key)

theorem run_writeGpr (m : SailMachine) (r : Reg) (v : Addr) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := by
  refine forall_reg (P := fun r =>
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v)) ?_ r
  intro n hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem run_get_arch_pc (m : SailMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m :=
  run_readRegister m .PC _ h.pc

theorem run_set_next_pc (m : SailMachine) (value : Addr) :
    (set_next_pc value).run m = .ok () (setNextPC m value) := rfl

theorem run_tick_pc (m : SailMachine) (value : Addr)
    (h : m.regs.get? .nextPC = some value) :
    (tick_pc ()).run m = .ok () (setPC m value) := by
  unfold tick_pc
  rw [run_bind, run_readRegister m .nextPC value h]
  simp only [run_bind]
  have hw : (LeanRV64D.writeReg .PC value).run m = .ok PUnit.unit (setPC m value) := rfl
  rw [hw]; simp only
  rw [run_readRegister (setPC m value) .PC value Std.ExtDHashMap.get?_insert_self]
  rfl

@[simp] theorem lookup_setNextPC (m : SailMachine) (value : Addr) :
    (setNextPC m value).regs.get? .nextPC = some value :=
  Std.ExtDHashMap.get?_insert_self

@[simp] theorem lookup_writeGpr_nextPC (m : SailMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).regs.get? .nextPC = m.regs.get? .nextPC := by
  unfold writeGpr; split
  · rfl
  · exact get_insert_other m _ _ _ (gpr_ne_nextPC d)

@[simp] theorem writeGpr_mem (m : SailMachine) (r : Reg) (v : Addr) :
    (writeGpr m r v).mem = m.mem := by
  simp [writeGpr]; split <;> rfl

/-! ## Physical RAM / PMA / PMP / MMIO / Fetch lemmas -/

set_option linter.unusedSimpArgs false in
theorem ordinary_mmio (s : SailMachine) (a : Addr) (n : Nat)
    (board : ScalarBoard s) (win : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have b1 : BitVec.toNat plat_clint_base = 33554432 := rfl
  have s1 : BitVec.toNat plat_clint_size = 786432 := rfl
  have b2 : BitVec.toNat plat_sig_base = 201326592 := rfl
  have s2 : BitVec.toNat plat_sig_size = 32 := rfl
  have h1 := win.1; have h2 := win.2
  have hcl : (decide ((33554432 : Int) ≤ (BitVec.toNat a : Int)) &&
      decide ((BitVec.toNat a : Int) + (n : Int) ≤ 34340864)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have hsig : (decide ((201326592 : Int) ≤ (BitVec.toNat a : Int)) &&
      decide ((BitVec.toNat a : Int) + (n : Int) ≤ 201326624)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have htif := board.htif
  constructor <;>
  · simp [within_mmio_readable, within_mmio_writable, within_clint, within_sig,
      within_htif_readable, within_htif_writable, get_config_rvfi, plat_have_clint,
      plat_have_sig, Functions.not, run_bind, run_pure, run_map, run_andM, run_orM,
      run_readRegister s Register.htif_tohost_base none htif,
      Sail.BitVec.toNatInt, b1, s1, b2, s2, hcl, hsig]

set_option linter.unusedSimpArgs false in
private theorem RAMWindow.matched {a : Addr} {n : Nat} (win : RAMWindow a n) :
    matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
  have lower := win.1; have upper := win.2
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64) ≤ a := by simpa [BitVec.le_def] using lower
  have endLe : (0x80000000#64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]; change 0x80000000 ≤ a.toNat + n; omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x80000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]; omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
    zero_extend, Sail.BitVec.zeroExtend, to_bits, scalarRAMRegion, widthBits, region]

set_option linter.unusedSimpArgs false in
private theorem pma_aligned (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s) (win : RAMWindow a n)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have lookup := board.pma
  have matched := win.matched
  have hr : scalarRAMRegion.attributes.readable = true := rfl
  have hw : scalarRAMRegion.attributes.writable = true := rfl
  have hx : scalarRAMRegion.attributes.executable = true := rfl
  rcases allowed with rfl | rfl | rfl <;>
    simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, matched, override_PMA, hr, hw, hx, Functions.not,
      PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check,
      is_mag_applicable_access, aligned]

private theorem pmpAddr_zero (s : SailMachine) (i : Nat) (bound : i < 64)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    pmpReadAddrReg i s = .ok 0 s := by
  have cfgRead := run_readRegister s Register.pmpcfg_n _ cfg
  have adrRead := run_readRegister s Register.pmpaddr_n _ adrs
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
set_option linter.unusedSimpArgs false in
private theorem pmp_disabled (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s) :
    (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s := by
  have cfg := board.pmpConfig
  have adrs := board.pmpAddresses
  have cfgRead := run_readRegister s Register.pmpcfg_n _ cfg
  have addrRead (i : Nat) (h : i < 64) := pmpAddr_zero s i h cfg adrs
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, andM, orM, toBool, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, pmpMatch_off,
    getReplicate, GetElem?.getElem!, GetElem?.getElem?, decidableGetElem?, GetElem.getElem,
    show (Privilege.Machine == .Machine) = true from rfl]

structure PhysicalRAM (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s
  protection : (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s

theorem scalarPhysicalRAM (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s)
    (win : RAMWindow a n) (aligned : a.toNat % n = 0)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    PhysicalRAM s a n access :=
  ⟨win.noWrap,
   pma_aligned s a n access board win
     (by simp [is_aligned_paddr, Sail.BitVec.toNatInt, ← Int.ofNat_tmod, aligned]) allowed,
   pmp_disabled s a n access board⟩

theorem physicalRAM_pma (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : PhysicalRAM s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, attrs]

set_option linter.unusedSimpArgs false in
theorem translateAddr_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (board : ScalarBoard s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hStatus, hPriv, hMprv, effectivePrivilege, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

def readValue (m : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => m a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (m a)

private theorem readByte_run (m : Lantern.Reference.Memory) (s : SailMachine) (a : Addr)
    (agree : RAMAgrees m s) (win : RAMWindow a 1) :
    (PreSail.readByte (ue := exception) a.toNat).run s = .ok (m a) s := by
  have lookup := agree a win
  change s.mem[a.toNat]? = some (m a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

private theorem readBytes_ram (m : Lantern.Reference.Memory) (s : SailMachine) (a : Addr) (n : Nat)
    (agree : RAMAgrees m s) (win : RAMWindow a n) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s =
      .ok (readValue m a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hwin0 : RAMWindow a 1 := ⟨win.1, by have := win.2; omega⟩
    have atBase := readByte_run m s a agree hwin0
    change PreSail.readByte _ s = _ at atBase
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, atBase, pure, EStateM.pure, readValue]
    | succ n =>
      have hwin_next : RAMWindow (a + 1#64) (n + 1) := by
        simpa using win.offset (k := 1) (size := n + 1) (by omega)
      have next : (a + 1#64).toNat = a.toNat + 1 := by
        have := win.2
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have rest := ih (a + 1#64) hwin_next
      rw [next] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]; rfl
      · have := win.2; omega

theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a; exact BitVec.add_zero a

theorem read_ram_plain (m : Lantern.Reference.Memory) (s : SailMachine) (a : Addr) (n : Nat)
    (agree : RAMAgrees m s) (win : RAMWindow a n) :
    (Functions.read_ram .Read_plain (.Physaddr a) n false).run s =
      .ok (readValue m a n, ()) s := by
  have read := readBytes_ram m s a n agree win
  simp only [EStateM.run] at read
  simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, Functions.default_meta]

set_option linter.unusedSimpArgs false in
theorem checked_mem_read_RAM (m : Lantern.Reference.Memory) (s : SailMachine) (a : Addr)
    (n : Nat) (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (board : ScalarBoard s) (win : RAMWindow a n)
    (ram : PhysicalRAM s a n access) (agree : RAMAgrees m s) :
    (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue m a n, ())) s := by
  have pma := physicalRAM_pma s a n access ram
  have pmp := ram.protection
  have ordinary := (ordinary_mmio s a n board win).1
  have rd := read_ram_plain m s a n agree win
  simp only [EStateM.run] at pma pmp ordinary rd
  simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert,
    LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros, BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
  rw [sliceWidth]; simp

set_option linter.unusedSimpArgs false in
theorem mem_read_RAM (m : Lantern.Reference.Memory) (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (board : ScalarBoard s) (win : RAMWindow a n)
    (ram : PhysicalRAM s a n access) (agree : RAMAgrees m s) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have read := checked_mem_read_RAM m s a n access positive board win ram agree
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hPriv, hMprv, read]

set_option linter.unusedSimpArgs false in
private theorem fetchBytes_RAM (m : Lantern.Reference.Memory) (s : SailMachine) (start a : Addr)
    (n : Nat) (positive : 0 < n) (board : ScalarBoard s) (win : RAMWindow a n)
    (aligned : a.toNat % n = 0) (agree : RAMAgrees m s) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue m a n)) s := by
  have addr := translateAddr_bare s a (.InstructionFetch ()) (Or.inr (Or.inr rfl)) board
  have ram := scalarPhysicalRAM s a n (.InstructionFetch ()) board win aligned (Or.inr (Or.inr rfl))
  have read := mem_read_RAM m s a n (.InstructionFetch ()) positive board win ram agree
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

private theorem ziccif (s : SailMachine) :
    (currentlyEnabled .Ext_Ziccif).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem read16_append (m : Lantern.Reference.Memory) (pc : Addr) :
    readValue m pc 2 = (m (pc + 1#64)).append (m pc) := rfl

private theorem read32_append (m : Lantern.Reference.Memory) (pc : Addr) :
    BitVec.append (readValue m (pc + 2#64) 2) (readValue m pc 2) = readValue m pc 4 := by
  simp only [readValue, BitVec.add_assoc]
  rw [show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
      show (1#64 : BitVec 64) + 2#64 = 3#64 from rfl,
      show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl]
  exact BitVec.append_assoc'

set_option linter.unusedSimpArgs false in
private theorem halfAligned_of_mod2 {pc : Addr} (hmod2 : pc.toNat % 2 = 0) :
    Sail.BitVec.access pc 0 = 0#1 := by
  have hpc0 : pc[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [hmod2]
  exact congrArg BitVec.ofBool hpc0

private theorem mod4_of_is_aligned_vaddr4 {pc : Addr}
    (aligned : is_aligned_vaddr (.Virtaddr pc) 4 = true) : pc.toNat % 4 = 0 := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at aligned
  have h : (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = (↑(pc.toNat % 4) : Int) :=
    (Int.ofNat_tmod pc.toNat 4).symm
  change (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at aligned
  rw [h] at aligned
  exact Int.ofNat.inj aligned

set_option linter.unusedSimpArgs false in
theorem fetch_RAM_rvc (m : Lantern.Reference.Memory) (s : SailMachine) (pc : Addr)
    (board : ScalarBoard s) (regPC : s.regs.get? .PC = some pc)
    (hmod2 : pc.toNat % 2 = 0)
    (win2 : RAMWindow pc 2) (win4 : is_aligned_vaddr (.Virtaddr pc) 4 = true → RAMWindow pc 4)
    (agree : RAMAgrees m s) (hrvc : isRVC (readValue m pc 2) = true) :
    (fetch ()).run s = .ok (.F_RVC (readValue m pc 2)) s := by
  have halfAligned := halfAligned_of_mod2 hmod2
  have readPC := run_readRegister s .PC pc regPC
  have compressed := run_currentlyEnabled_zca s board.misa
  have wordFetch := ziccif s
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    have hmod4 := mod4_of_is_aligned_vaddr4 aligned
    have word := fetchBytes_RAM m s pc pc 4 (by decide) board (win4 aligned) hmod4 agree
    have joined := read32_append m pc
    have first : Sail.BitVec.extractLsb (readValue m pc 4) 15 0 = readValue m pc 2 := by
      rw [← joined]; exact BitVec.extractLsb'_append_eq_right
    have word' : (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (readValue m pc 4)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using word
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_bind, run_pure, run_map, run_andM_pure, run_orM_pure,
      run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, word', first, hrvc, Functions.not]
  | false =>
    have low := fetchBytes_RAM m s pc pc 2 (by decide) board win2 hmod2 agree
    have low' : (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success (readValue m pc 2)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using low
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_bind, run_pure, run_map, run_andM_pure, run_orM_pure,
      run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, low', hrvc, Functions.not]

set_option linter.unusedSimpArgs false in
theorem fetch_RAM_base (m : Lantern.Reference.Memory) (s : SailMachine) (pc : Addr)
    (board : ScalarBoard s) (regPC : s.regs.get? .PC = some pc)
    (hmod2 : pc.toNat % 2 = 0)
    (win4 : RAMWindow pc 4) (agree : RAMAgrees m s)
    (hrvc : isRVC (readValue m pc 2) = false) :
    (fetch ()).run s = .ok (.F_Base (readValue m pc 4)) s := by
  have halfAligned := halfAligned_of_mod2 hmod2
  have readPC := run_readRegister s .PC pc regPC
  have compressed := run_currentlyEnabled_zca s board.misa
  have wordFetch := ziccif s
  have upper : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have joined := read32_append m pc
  have first : Sail.BitVec.extractLsb (readValue m pc 4) 15 0 = readValue m pc 2 := by
    rw [← joined]; exact BitVec.extractLsb'_append_eq_right
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    have hmod4 := mod4_of_is_aligned_vaddr4 aligned
    have word := fetchBytes_RAM m s pc pc 4 (by decide) board win4 hmod4 agree
    have word' : (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (readValue m pc 4)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using word
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_bind, run_pure, run_map, run_andM_pure, run_orM_pure,
      run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, word', first, hrvc, Functions.not]
  | false =>
    have win2a : RAMWindow pc 2 := ⟨win4.1, by have := win4.2; omega⟩
    have win2b : RAMWindow (pc + 2#64) 2 := win4.offset (k := 2) (size := 2) (by omega)
    have hmod2b : (pc + 2#64).toNat % 2 = 0 := by
      have := win4.2
      have hlt : pc.toNat + 2 < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hlt]
      omega
    have low := fetchBytes_RAM m s pc pc 2 (by decide) board win2a hmod2 agree
    have high := fetchBytes_RAM m s pc (pc + 2#64) 2 (by decide) board win2b hmod2b agree
    have low' : (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success (readValue m pc 2)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using low
    have high' : (fetch_bytes pc (pc + 2#64) 2).run s =
        .ok (.FetchBytes_Success (readValue m (pc + 2#64) 2)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using high
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_bind, run_pure, run_map, run_andM_pure, run_orM_pure,
      run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, low', upper, high',
      hrvc, Functions.not]
    exact joined

end Lantern.Proofs.RISCV64.lantern_base64url
end
