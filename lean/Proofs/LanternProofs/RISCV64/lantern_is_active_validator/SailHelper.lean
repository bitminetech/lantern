import LanternModels.RISCV64
import LanternReference.Common
import LanternProofs.RISCV64.Contract

/-!
SailPort bridge lemmas for `lantern_is_active_validator` on RISC-V (`RV64GC`).
Connects `Lantern.Models.RISCV64.stepScalar` (`LeanRV64D`) to `Lantern.Proofs.RISCV64.Contract.CPU`.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_active_validator.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract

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

def scalarRAMState : SailMachine :=
  let regs := (default : SailMachine).regs
    |>.insert Register.cur_privilege .Machine
    |>.insert Register.mstatus 0
    |>.insert Register.mseccfg 0
    |>.insert Register.pmpcfg_n (.replicate 64 0)
    |>.insert Register.pmpaddr_n (.replicate 64 0)
    |>.insert Register.htif_tohost_base none
    |>.insert Register.pma_regions [scalarRAMRegion]
  { (default : SailMachine) with regs }

def scalarBoardState : SailMachine :=
  { scalarRAMState with regs := scalarRAMState.regs.insert .misa 0x800000000014112d }

theorem scalarBoardState_board : ScalarBoard scalarBoardState := by
  constructor <;> simp [scalarBoardState, scalarRAMState, Std.ExtDHashMap.get?_insert]

def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

theorem RAMWindow.noWrap {a : Addr} {n : Nat} (place : RAMWindow a n) :
    a.toNat + n ≤ 2 ^ 64 := by
  obtain ⟨_, h⟩ := place; omega

theorem RAMWindow.offset {a : Addr} {n k size : Nat} (place : RAMWindow a n)
    (within : k + size ≤ n) (positive : 0 < size) :
    RAMWindow (a + BitVec.ofNat 64 k) size := by
  have window := place.2
  have hlt1 : k < 2 ^ 64 := by omega
  have hlt2 : a.toNat + k < 2 ^ 64 := by omega
  have toNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  exact ⟨by rw [toNat]; exact Nat.le_trans place.1 (Nat.le_add_right _ _),
    by rw [toNat]; omega⟩

theorem RAMWindow.matched {a : Addr} {n : Nat} (place : RAMWindow a n) :
    matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
  have lower := place.1
  have upper := place.2
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64) ≤ a := by simpa [BitVec.le_def] using lower
  have endLe : (0x80000000#64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]
    change 0x80000000 ≤ a.toNat + n
    omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x80000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]
    omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
    zero_extend, Sail.BitVec.zeroExtend, to_bits, scalarRAMRegion, widthBits, region]

-- Monad & Register helpers
theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : SailMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : SailMachine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : SailMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_andM (x y : SailM Bool) (m : SailMachine) :
    ((x <&&> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => y.run m'
    | .ok false m' => .ok false m'
    | .error e m' => .error e m' := by
  simp only [andM, run_bind]
  cases h : x.run m with
  | ok b m' => cases b <;> rfl
  | error e m' => rfl

theorem run_orM (x y : SailM Bool) (m : SailMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m'
    | .ok false m' => y.run m'
    | .error e m' => .error e m' := by
  simp only [orM, run_bind]
  cases h : x.run m with
  | ok b m' => cases b <;> rfl
  | error e m' => rfl

theorem run_andM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <&&> y : SailM Bool).run m) = if b = true then y.run m else .ok false m := by
  cases b <;> rfl

theorem run_orM_pure (b : Bool) (y : SailM Bool) (m : SailMachine) :
    ((pure b <||> y : SailM Bool).run m) = if b = true then .ok true m else y.run m := by
  cases b <;> rfl

theorem run_exceptT_andM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : SailMachine) :
    ((ExceptT.run (pure b <&&> y : ExceptT ε SailM Bool)).run m) =
      if b = true then (ExceptT.run y).run m else .ok (.ok false) m := by
  cases b <;> rfl

theorem run_exceptT_orM_pure {ε : Type} (b : Bool) (y : ExceptT ε SailM Bool) (m : SailMachine) :
    ((ExceptT.run (pure b <||> y : ExceptT ε SailM Bool)).run m) =
      if b = true then .ok (.ok true) m else (ExceptT.run y).run m := by
  cases b <;> rfl

theorem lift_sail {α β : Type} (a : SailM α) :
    (monadLift a : SailME β α) = ExceptT.lift a := rfl

theorem run_readRegister (m : SailMachine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM SailMachine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private abbrev Gpr := {r : Register // RegisterType r = Addr}

def gpr (r : Reg) : Gpr :=
  match r.toNat with
  | 0 => ⟨.misa, rfl⟩
  | 1 => ⟨.x1, rfl⟩ | 2 => ⟨.x2, rfl⟩ | 3 => ⟨.x3, rfl⟩ | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩ | 6 => ⟨.x6, rfl⟩ | 7 => ⟨.x7, rfl⟩ | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩ | 10 => ⟨.x10, rfl⟩ | 11 => ⟨.x11, rfl⟩ | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩ | 14 => ⟨.x14, rfl⟩ | 15 => ⟨.x15, rfl⟩ | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩ | 18 => ⟨.x18, rfl⟩ | 19 => ⟨.x19, rfl⟩ | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩ | 22 => ⟨.x22, rfl⟩ | 23 => ⟨.x23, rfl⟩ | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩ | 26 => ⟨.x26, rfl⟩ | 27 => ⟨.x27, rfl⟩ | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩ | 30 => ⟨.x30, rfl⟩ | _ => ⟨.x31, rfl⟩

private def gprIndex : Register → Reg
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7
  | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13
  | .x14 => 14 | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19
  | .x20 => 20 | .x21 => 21 | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25
  | .x26 => 26 | .x27 => 27 | .x28 => 28 | .x29 => 29 | .x30 => 30 | .x31 => 31
  | _ => 0

private theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

private theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  match n with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl
  | n + 32 => omega

private theorem gpr_injective {r s : Reg} (h : (gpr r).val = (gpr s).val) : r = s := by
  simpa only [gpr_index] using congrArg gprIndex h

private theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  match n with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => decide
  | n + 32 => omega

private theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  intro n hn
  match n with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => decide
  | n + 32 => omega

def readGpr (m : SailMachine) (r : Reg) : Option Addr :=
  if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

def writeGpr (m : SailMachine) (r : Reg) (v : Addr) : SailMachine :=
  if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

def setNextPC (m : SailMachine) (pc : Addr) : SailMachine :=
  { m with regs := m.regs.insert .nextPC pc }

def setPC (m : SailMachine) (pc : Addr) : SailMachine :=
  { m with regs := m.regs.insert .PC pc }

def IsSystemRegister (r : Register) : Prop :=
  r ≠ .PC ∧ r ≠ .nextPC ∧ gprIndex r = 0

instance (r : Register) : Decidable (IsSystemRegister r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def SystemRegistersAgree (m m' : SailMachine) : Prop :=
  ∀ r, IsSystemRegister r → m'.regs.get? r = m.regs.get? r

theorem SystemRegistersAgree.trans {a b c : SailMachine}
    (ab : SystemRegistersAgree a b) (bc : SystemRegistersAgree b c) :
    SystemRegistersAgree a c := fun r hr => (bc r hr).trans (ab r hr)

private theorem get_insert_other
    (m : SailMachine) (a b : Register) (v : RegisterType a) (h : a ≠ b) :
    (m.regs.insert a v).get? b = m.regs.get? b := by
  rw [Std.ExtDHashMap.get?_insert]; simp [h]

theorem SystemRegistersAgree.setNextPC (m : SailMachine) (pc : Addr) :
    SystemRegistersAgree m (SailPort.setNextPC m pc) :=
  fun _ hr => get_insert_other m _ _ _ (Ne.symm hr.2.1)

theorem SystemRegistersAgree.setPC (m : SailMachine) (pc : Addr) :
    SystemRegistersAgree m (SailPort.setPC m pc) :=
  fun _ hr => get_insert_other m _ _ _ (Ne.symm hr.1)

theorem SystemRegistersAgree.writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    SystemRegistersAgree m (SailPort.writeGpr m d v) := by
  intro r hr
  unfold SailPort.writeGpr
  split
  · rfl
  · rename_i hd
    apply get_insert_other
    intro e
    apply hd
    rw [← gpr_index d, e]
    exact hr.2.2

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

structure RegistersAgree (m : SailMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r : Reg, readGpr m r = some (s.reg r)

def cpuAdvance (s : CPU) (n : Nat) : CPU :=
  { s with pc := s.pc + BitVec.ofNat 64 n }

def cpuPut (s : CPU) (d : Reg) (v : Addr) : CPU :=
  if d = 0#5 then s else { s with regs := fun r => if r = d then v else s.regs r }

theorem cpuReg_put (s : CPU) (d r : Reg) (v : Addr) :
    (cpuPut s d v).reg r = if r = d ∧ d ≠ 0#5 then v else s.reg r := by
  by_cases hd : d = 0#5 <;> by_cases hr : r = d <;> simp [cpuPut, CPU.reg, hd, hr]

@[simp] theorem cpuPc_put (s : CPU) (d : Reg) (v : Addr) : (cpuPut s d v).pc = s.pc := by
  by_cases hd : d = 0#5 <;> simp [cpuPut, hd]

@[simp] theorem cpuMem_put (s : CPU) (d : Reg) (v : Addr) : (cpuPut s d v).mem = s.mem := by
  by_cases hd : d = 0#5 <;> simp [cpuPut, hd]

@[simp] theorem cpuReg_advance (s : CPU) (n : Nat) (r : Reg) : (cpuAdvance s n).reg r = s.reg r := rfl
@[simp] theorem cpuMem_advance (s : CPU) (n : Nat) : (cpuAdvance s n).mem = s.mem := rfl

private theorem reg_zero : (rX_bits (.Regidx 0)).run m = .ok 0 m := rfl

theorem run_readGpr (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  refine (forall_reg (P := fun r => readGpr m r = some (s.reg r) →
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m) ?_ r) (h.gprs r)
  intro n hn
  match n with
  | 0 => intro _; change (rX_bits (.Regidx 0)).run m = .ok (s.reg 0) m; rw [reg_zero]; rfl
  | 1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 =>
    intro hx
    dsimp only [readGpr, gpr] at hx
    simp at hx
    obtain ⟨a, ha, hav⟩ := hx
    have key := run_readRegister _ _ _ ha
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, ← hav]
    exact key
  | n + 32 => omega

theorem run_writeGpr (m : SailMachine) (r : Reg) (v : Addr) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := by
  refine forall_reg (P := fun r =>
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v)) ?_ r
  intro n hn
  match n with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31 => rfl
  | n + 32 => omega

@[simp] theorem writeGpr_mem (m : SailMachine) (r : Reg) (v : Addr) :
    (writeGpr m r v).mem = m.mem := by
  simp [writeGpr]; split <;> rfl

theorem RegistersAgree.next {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (pc : Addr) :
    RegistersAgree (setNextPC m pc) s := by
  refine ⟨(get_insert_other m _ _ _ (by decide)).trans h.pc, fun r => ?_⟩
  simpa only [readGpr, setNextPC,
    get_insert_other m _ _ _ (Ne.symm (gpr_ne_nextPC r))] using h.gprs r

theorem RegistersAgree.put {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (d : Reg) (v : Addr) :
    RegistersAgree (writeGpr m d v) (cpuPut s d v) := by
  constructor
  · rw [cpuPc_put]
    unfold writeGpr
    split
    · exact h.pc
    · exact (get_insert_other m _ _ _ (gpr_ne_pc d)).trans h.pc
  · intro r
    rw [cpuReg_put]
    by_cases hz : r = (0 : Reg)
    · subst hz
      have h0 : ¬((0 : Reg) = d ∧ d ≠ 0#5) := fun ⟨h1, h2⟩ => h2 h1.symm
      simp only [h0, ↓reduceIte, readGpr, CPU.reg]
    by_cases hd : d = (0 : Reg)
    · subst hd
      have h0 : ¬(r = (0 : Reg) ∧ (0 : Reg) ≠ 0#5) := fun ⟨_, h2⟩ => h2 rfl
      simp only [h0, ↓reduceIte, writeGpr]
      exact h.gprs r
    by_cases hr : r = d
    · subst hr
      have hand : r = r ∧ r ≠ 0#5 := ⟨rfl, hd⟩
      simp [hand, readGpr, writeGpr]
    · have hfn : ¬(r = d ∧ d ≠ 0#5) := fun ⟨hh, _⟩ => hr hh
      have hkey : (gpr d).val ≠ (gpr r).val := fun e => hr (gpr_injective e).symm
      simp only [hfn, ↓reduceIte, writeGpr, hd, readGpr, hz, get_insert_other m _ _ _ hkey]
      simpa only [readGpr, hz, ↓reduceIte] using h.gprs r

theorem RegistersAgree.setPC {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (pc : Addr) :
    RegistersAgree (SailPort.setPC m pc) { s with pc := pc } := by
  constructor
  · exact Std.ExtDHashMap.get?_insert_self
  · intro r
    simpa only [readGpr, SailPort.setPC, CPU.reg,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_pc r))] using h.gprs r

theorem RegistersAgree.of_regs_eq {before after : SailMachine} {s : CPU}
    (h : RegistersAgree before s) (same : after.regs = before.regs) : RegistersAgree after s := by
  refine ⟨same ▸ h.pc, ?_⟩
  intro r
  simpa only [readGpr, same] using h.gprs r

theorem run_get_arch_pc (m : SailMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m :=
  run_readRegister m .PC _ h.pc

theorem run_set_next_pc (m : SailMachine) (pc : Addr) :
    (set_next_pc pc).run m = .ok () (setNextPC m pc) := rfl

theorem lookup_setNextPC (m : SailMachine) (pc : Addr) :
    (setNextPC m pc).regs.get? .nextPC = some pc :=
  Std.ExtDHashMap.get?_insert_self

theorem lookup_setNextPC_other (m : SailMachine) (pc : Addr) (r : Register) (h : .nextPC ≠ r) :
    (setNextPC m pc).regs.get? r = m.regs.get? r := by
  simp [setNextPC, Std.ExtDHashMap.get?_insert, h]

theorem run_tick_pc (m : SailMachine) (pc : Addr) (h : m.regs.get? .nextPC = some pc) :
    (tick_pc ()).run m = .ok () (setPC m pc) := by
  unfold tick_pc
  rw [run_bind, run_readRegister m .nextPC pc h]
  simp only [run_bind]
  have hw : (LeanRV64D.writeReg .PC pc).run m = .ok PUnit.unit (setPC m pc) := rfl
  rw [hw]
  simp only
  rw [run_readRegister (setPC m pc) .PC pc Std.ExtDHashMap.get?_insert_self]
  rfl

theorem run_retireScalar (m m' : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (target : Addr)
    (hrun : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, hrun, run_pure,
    run_tick_pc _ _ htarget]

theorem run_retireScalar_expanded (m m' : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hrun : (executeSupported expanded).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, hexpand, hrun,
    run_pure, run_tick_pc _ _ htarget]

theorem run_currentlyEnabled_zca (s : SailMachine)
    (h : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports, run_map, run_andM,
    Functions.xlen, Functions.not, run_readRegister s .misa _ h]; rfl

theorem zicfilp_disabled_in_machine (m : SailMachine)
    (hpriv : m.regs.get? .cur_privilege = some .Machine)
    (hcfg : m.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run m = .ok false m := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister m .mseccfg 0 hcfg, run_pure]; rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister m .cur_privilege .Machine hpriv, hartSupports, run_andM]

theorem run_stepScalar_rvc (m m' : SailMachine) (bits : BitVec 16) (i : instruction)
    (hfetch : (fetch ()).run m = .ok (.F_RVC bits) m)
    (hzca : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (hdec : (ext_decode_compressed bits).run m = .ok i m)
    (hret : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  simp only [stepScalar, run_bind, hfetch, hzca, hdec, hret, run_pure, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]

theorem run_stepScalar_base (m m' : SailMachine) (bits : BitVec 32) (i : instruction)
    (hfetch : (fetch ()).run m = .ok (.F_Base bits) m)
    (hdec : (ext_decode bits).run m = .ok i m)
    (hret : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  simp only [stepScalar, run_bind, hfetch, hdec, hret, run_pure, ite_true]

/-! ## RAM & Physical Checks -/

def canReadSpan (canRead : Addr → Nat → Bool) (a : Addr) : Nat → Bool
  | 0 => true
  | n + 1 => canRead a 1 && canReadSpan canRead (a + 1#64) n

def RAMAgrees (canRead : Addr → Nat → Bool) (m : Lantern.Reference.Memory) (s : SailMachine) : Prop :=
  ∀ a : Addr, canRead a 1 = true → s.mem.get? a.toNat = some (m a)

theorem RAMAgrees.of_mem_eq {canRead : Addr → Nat → Bool} {before after : SailMachine}
    {m : Lantern.Reference.Memory} (h : RAMAgrees canRead m before) (same : after.mem = before.mem) :
    RAMAgrees canRead m after := by
  intro a ha; rw [same]; exact h a ha

def readValue (m : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => m a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (m a)

def read16Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 16 :=
  (m (a + 1#64)).append (m a)

def read32Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 32 :=
  (((m (a + 3#64)).append (m (a + 2#64))).append (m (a + 1#64))).append (m a)

def read64Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 64 :=
  (((((((m (a + 7#64)).append (m (a + 6#64))).append (m (a + 5#64))).append
    (m (a + 4#64))).append (m (a + 3#64))).append (m (a + 2#64))).append
    (m (a + 1#64))).append (m a)

theorem readValue_one (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 1 = m a := rfl
theorem readValue_two (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 2 = read16Mem m a := rfl
theorem readValue_four (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 4 = read32Mem m a := by
  simp [readValue, read32Mem, BitVec.add_assoc]
theorem readValue_eight (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 8 = read64Mem m a := by
  simp [readValue, read64Mem, BitVec.add_assoc]

private theorem toNat_succ (a : Addr) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem readByte_run {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (agree : RAMAgrees canRead m s) (mapped : canRead a 1 = true) :
    (PreSail.readByte (ue := exception) a.toNat).run s = .ok (m a) s := by
  have lookup := agree a mapped
  change s.mem[a.toNat]? = some (m a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

theorem readBytes_ram {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (agree : RAMAgrees canRead m s)
    (within : a.toNat + n ≤ 2 ^ 64) (mapped : canReadSpan canRead a n = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s = .ok (readValue m a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true] at mapped
    have atBase := readByte_run m s a agree mapped.1
    change PreSail.readByte _ s = _ at atBase
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, atBase, pure, EStateM.pure, readValue]
    | succ n =>
      have next := toNat_succ a (by omega)
      have rest := ih (a + 1#64) (by omega) mapped.2
      rw [next] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]
        rfl
      · omega

def write8Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) : Lantern.Reference.Memory :=
  fun p => if p = a then v else m p

def writeByteList (m : Lantern.Reference.Memory) (bytes : List (Nat × BitVec 8)) : Lantern.Reference.Memory :=
  bytes.foldl (fun m (a, v) => write8Mem m (BitVec.ofNat 64 a) v) m

private def putByte (s : SailMachine) (address : Nat) (value : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert address value }

def putByteList (s : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

@[simp] theorem putByteList_regs (s : SailMachine) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

private theorem writeByte_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 8) (agree : RAMAgrees canRead m s) :
    RAMAgrees canRead (write8Mem m a v) (putByte s a.toNat v) := by
  intro q hq
  by_cases same : q = a
  · subst q; simp [putByte, write8Mem]
  · have diff : q.toNat ≠ a.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have diff' : a.toNat ≠ q.toNat := Ne.symm diff
    simpa [putByte, Std.ExtHashMap.getElem?_insert, diff, diff', write8Mem, same] using agree q hq

private theorem writeByteList_agrees {canRead : Addr → Nat → Bool}
    (bytes : List (Nat × BitVec 8)) (m : Lantern.Reference.Memory) (s : SailMachine)
    (agree : RAMAgrees canRead m s) (within : ∀ p ∈ bytes, p.1 < 2 ^ 64) :
    RAMAgrees canRead (writeByteList m bytes) (putByteList s bytes) := by
  induction bytes generalizing m s with
  | nil => exact agree
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    have bound := within (a, v) List.mem_cons_self
    have step := writeByte_agrees m s (BitVec.ofNat 64 a) v agree
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at step
    exact ih _ _ step (fun q hq => within q (List.mem_cons_of_mem _ hq))

private theorem forM_writeByte (bytes : List (Nat × BitVec 8)) (s : SailMachine) :
    (bytes.forM (fun (a, v) => PreSail.writeByte (ue := exception) a v)).run s =
      .ok PUnit.unit (putByteList s bytes) := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => rcases p with ⟨a, v⟩; exact ih (putByte s a v)

def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

theorem writeBytes_ram (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (PreSail.writeBytes (ue := exception) a.toNat v).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have h := forM_writeByte (storeBytes a v) s
  change ((storeBytes a v).forM (fun (a, v) => PreSail.writeByte a v) >>= fun _ =>
      pure true).run s = _
  simp only [EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]; rfl

theorem storeBytes_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (agree : RAMAgrees canRead m s) (within : a.toNat + n ≤ 2 ^ 64) :
    RAMAgrees canRead (writeByteList m (storeBytes a v)) (putByteList s (storeBytes a v)) := by
  apply writeByteList_agrees _ m s agree
  intro p hp
  rw [storeBytes, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have hi := i.isLt
  dsimp; omega

private theorem write64Mem_eq_byteList (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    ∀ p, writeByteList m (storeBytes (n := 8) a v) p =
      if p = a + 7#64 then v.extractLsb' 56 8
      else if p = a + 6#64 then v.extractLsb' 48 8
      else if p = a + 5#64 then v.extractLsb' 40 8
      else if p = a + 4#64 then v.extractLsb' 32 8
      else if p = a + 3#64 then v.extractLsb' 24 8
      else if p = a + 2#64 then v.extractLsb' 16 8
      else if p = a + 1#64 then v.extractLsb' 8 8
      else if p = a then v.extractLsb' 0 8
      else m p := by
  intro p
  have ha (i : Nat) : BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
    simp [BitVec.ofNat_add]
  simp [writeByteList, storeBytes, List.ofFn_succ, write8Mem, ha]

theorem write64Mem_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 64) (agree : RAMAgrees canRead m s)
    (within : a.toNat + 8 ≤ 2 ^ 64) :
    RAMAgrees canRead
      (fun p =>
        if p = a + 7#64 then v.extractLsb' 56 8
        else if p = a + 6#64 then v.extractLsb' 48 8
        else if p = a + 5#64 then v.extractLsb' 40 8
        else if p = a + 4#64 then v.extractLsb' 32 8
        else if p = a + 3#64 then v.extractLsb' 24 8
        else if p = a + 2#64 then v.extractLsb' 16 8
        else if p = a + 1#64 then v.extractLsb' 8 8
        else if p = a then v.extractLsb' 0 8
        else m p)
      (putByteList s (storeBytes (n := 8) a v)) := by
  intro p hp
  dsimp only
  rw [← write64Mem_eq_byteList m a v p]
  exact storeBytes_agrees m s a 8 v agree within p hp

theorem read_ram_plain {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (agree : RAMAgrees canRead m s)
    (within : a.toNat + n ≤ 2 ^ 64) (mapped : canReadSpan canRead a n = true) :
    (Functions.read_ram .Read_plain (.Physaddr a) n false).run s = .ok (readValue m a n, ()) s := by
  have read := readBytes_ram m s a n agree within mapped
  simp only [EStateM.run] at read
  simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, Functions.default_meta]

theorem write_ram_plain (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (Functions.write_ram .Write_plain (.Physaddr a) n v ()).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have write := writeBytes_ram s a n v
  simp only [EStateM.run] at write
  simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, write]

structure BareMachine (s : SailMachine) : Prop where
  privilege : s.regs.get? Register.cur_privilege = some .Machine
  status : ∃ status : BitVec 64, s.regs.get? Register.mstatus = some status ∧
    _get_Mstatus_MPRV status = 0

structure PhysicalRAM (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s
  protection : (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s

structure ScalarDataRAM (s : SailMachine) (a : Addr) (n : Nat) : Prop where
  noPointerMask : s.regs.get? Register.mseccfg = some 0
  aligned : is_aligned_vaddr (.Virtaddr a) n = true
  singlePage : (split_on_page_boundary a n).run s = .ok (↑n, 0) s

theorem ScalarBoard.bare {s : SailMachine} (board : ScalarBoard s) : BareMachine s :=
  ⟨board.privilege, ⟨0, board.status, rfl⟩⟩

theorem ScalarBoard.compressed {s : SailMachine} (board : ScalarBoard s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  run_currentlyEnabled_zca s board.misa

theorem ordinary_mmio (s : SailMachine) (a : Addr) (n : Nat)
    (htif : s.regs.get? Register.htif_tohost_base = some none)
    (noCLINT : ¬ (0x02000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x020c0000))
    (noSig : ¬ (0x0c000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x0c000020)) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have b1 : BitVec.toNat plat_clint_base = 0x02000000 := rfl
  have s1 : BitVec.toNat plat_clint_size = 0x000c0000 := rfl
  have b2 : BitVec.toNat plat_sig_base = 0x0c000000 := rfl
  have s2 : BitVec.toNat plat_sig_size = 0x20 := rfl
  have hclint : (within_clint (.Physaddr a) n).run s = .ok false s := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hle
      apply decide_eq_false
      dsimp only [Sail.BitVec.toNatInt] at hle ⊢
      simp only [Int.ofNat_eq_natCast, b1, s1] at hle ⊢
      omega
  have hsig : (within_sig (.Physaddr a) n).run s = .ok false s := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hle
      apply decide_eq_false
      dsimp only [Sail.BitVec.toNatInt] at hle ⊢
      simp only [Int.ofNat_eq_natCast, b2, s2] at hle ⊢
      omega
  have hrvfi : get_config_rvfi () = false := rfl
  constructor <;>
  · simp only [within_mmio_readable, within_mmio_writable, hrvfi, Bool.false_eq_true, ↓reduceIte,
      run_orM, hclint, hsig, within_htif_readable, within_htif_writable, run_bind,
      run_readRegister s Register.htif_tohost_base none htif, run_pure, Bool.false_and]

theorem pma_aligned (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (regions : List PMA_Region) (region : PMA_Region)
    (lookup : s.regs.get? Register.pma_regions = some regions)
    (matched : matching_pma_region regions (.Physaddr a) n = some region)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : (access = .Load .Data ∧ region.attributes.readable = true) ∨
      (access = .Store .Data ∧ region.attributes.writable = true) ∨
      (access = .InstructionFetch () ∧ region.attributes.executable = true)) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  rcases allowed with ⟨rfl, right⟩ | ⟨rfl, right⟩ | ⟨rfl, right⟩ <;>
    simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, matched, override_PMA, right, Functions.not,
      PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check, is_mag_applicable_access, aligned]

private theorem readRegister_run (s : SailMachine) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) : (LeanRV64D.readReg r).run s = .ok v s := by
  simp [PreSail.readReg, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

private theorem pmpAddr_zero (s : SailMachine) (i : Nat) (bound : i < 64)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    pmpReadAddrReg i s = .ok 0 s := by
  have cfgRead := readRegister_run s Register.pmpcfg_n _ cfg
  have adrRead := readRegister_run s Register.pmpaddr_n _ adrs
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
theorem pmp_disabled (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s := by
  have cfgRead := readRegister_run s Register.pmpcfg_n _ cfg
  have addrRead (i : Nat) (h : i < 64) := pmpAddr_zero s i h cfg adrs
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, pmpMatch_off,
    GetElem?.getElem!,
    show (Privilege.Machine == .Machine) = true from rfl]

theorem ScalarBoard.physical {s : SailMachine} (board : ScalarBoard s)
    {a : Addr} {n : Nat} (place : RAMWindow a n)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    PhysicalRAM s a n access := by
  refine ⟨place.noWrap, pma_aligned s a n access [scalarRAMRegion] scalarRAMRegion
    board.pma place.matched aligned ?_, pmp_disabled s a n access board.pmpConfig board.pmpAddresses⟩
  rcases allowed with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem ScalarBoard.ordinary {s : SailMachine} (board : ScalarBoard s)
    {a : Addr} {n : Nat} (place : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have h := place.1
  exact ordinary_mmio s a n board.htif (by omega) (by omega)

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

theorem scalarDataRAM8_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 8 = 0) :
    ScalarDataRAM s a 8 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(8 : Nat) : Int) = Int.ofNat (a.toNat % 8) := Int.ofNat_tmod a.toNat 8
    rw [ht, alignment]; rfl
  · have unshift : a + BitVec.ofNat 64 8 - 1 = a + BitVec.ofNat 64 7 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have bound := a.isLt
    have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 8 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact alignment
      omega
    have sameWidth : Sail.BitVec.addInt a ↑(8 : Nat) = a + BitVec.ofNat 64 8 := by simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    simp only [split_on_page_boundary, Functions.pagesize_bits, sameWidth, minusOne]
    have expectedMask : Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)) = 0xfffffffffffff000#64 := rfl
    change (if (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12))) ==
        ((a + BitVec.ofNat 64 8 - 1) &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)))
      then pure (↑(8 : Nat), 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl

private theorem bare_translation_mode : (Privilege.Machine == .Machine) = true := rfl
private theorem same_bare : (SATPMode.Bare != .Bare) = false := rfl
private theorem eq_bare : (SATPMode.Bare == .Bare) = true := rfl

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not, bare_translation_mode, same_bare, eq_bare])

theorem physicalRAM_pma (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : PhysicalRAM s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, attrs]

theorem translateAddr_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (bare : BareMachine s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, hMprv, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

private theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a; exact BitVec.add_zero a

theorem checked_mem_read_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue m a n, ())) s := by
  have pma := physicalRAM_pma s a n access ram
  have pmp := ram.protection
  have rd := read_ram_plain m s a n agree ram.inRange mapped
  simp only [EStateM.run] at pma pmp ordinary rd
  simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros, BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
  rw [sliceWidth]; simp

theorem mem_read_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (bare : BareMachine s) (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have read := checked_mem_read_RAM m s a n access positive ram ordinary agree mapped
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, read]

theorem fetchBytes_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (start a : Addr) (n : Nat) (positive : 0 < n) (bare : BareMachine s)
    (ram : PhysicalRAM s a n (.InstructionFetch ()))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue m a n)) s := by
  have addr := translateAddr_bare s a (.InstructionFetch ()) (Or.inr (Or.inr rfl)) bare
  have read := mem_read_RAM m s a n (.InstructionFetch ()) positive bare ram ordinary agree mapped
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

def instructionBits (m : Lantern.Reference.Memory) (pc : Addr) : FetchResult :=
  if isRVC (read16Mem m pc) then .F_RVC (read16Mem m pc) else .F_Base (read32Mem m pc)

private theorem ziccif (s : SailMachine) : (currentlyEnabled .Ext_Ziccif).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem halfwordAddress (a : Addr) (aligned : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have bitZero := Nat.mod_two_eq_zero_iff_testBit_zero.mp aligned
  unfold Sail.BitVec.access
  rw [getElem!_pos a 0 (by decide)]
  simp [BitVec.getElem_eq_testBit_toNat, bitZero]

theorem fetch_RAM {canRead : Addr → Nat → Bool} (s : SailMachine) (m : Lantern.Reference.Memory)
    (pc : Addr) (regPC : s.regs.get? .PC = some pc)
    (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (bare : BareMachine s) (agree : RAMAgrees canRead m s)
    (word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
      PhysicalRAM s pc 4 (.InstructionFetch ()) ∧
      (within_mmio_readable (.Physaddr pc) 4).run s = .ok false s ∧
      canReadSpan canRead pc 4 = true)
    (low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
      PhysicalRAM s pc 2 (.InstructionFetch ()) ∧
      (within_mmio_readable (.Physaddr pc) 2).run s = .ok false s ∧
      canReadSpan canRead pc 2 = true)
    (high : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC (read16Mem m pc) = false →
      PhysicalRAM s (pc + 2#64) 2 (.InstructionFetch ()) ∧
      (within_mmio_readable (.Physaddr (pc + 2#64)) 2).run s = .ok false s ∧
      canReadSpan canRead (pc + 2#64) 2 = true) :
    (fetch ()).run s = .ok (instructionBits m pc) s := by
  have readPC := run_readRegister s .PC pc regPC
  have wordFetch := ziccif s
  have upper : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have group (a b c d : BitVec 8) : (a.append b).append (c.append d) = ((a.append b).append c).append d :=
    BitVec.append_assoc'
  have joined : BitVec.append (read16Mem m (pc + 2#64)) (read16Mem m pc) = read32Mem m pc := by
    simp only [read32Mem, read16Mem, BitVec.add_assoc]; apply group
  have first : Sail.BitVec.extractLsb (read32Mem m pc) 15 0 = read16Mem m pc := by
    rw [← joined]; exact BitVec.extractLsb'_append_eq_right
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    have hw := word aligned
    have fb := fetchBytes_RAM m s pc pc 4 (by decide) bare hw.1 hw.2.1 agree hw.2.2
    rw [readValue_four] at fb
    change (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (read32Mem m pc)) s at fb
    cases short : isRVC (read16Mem m pc) <;>
      simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
        run_map, run_exceptT_andM_pure,
        run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc, readPC,
        halfAligned, compressed, wordFetch, aligned, fb, first, short, instructionBits, Functions.not]
  | false =>
    have hl := low aligned
    have fbLow := fetchBytes_RAM m s pc pc 2 (by decide) bare hl.1 hl.2.1 agree hl.2.2
    rw [readValue_two] at fbLow
    cases short : isRVC (read16Mem m pc) with
    | false =>
      have hh := high aligned short
      have fbHigh := fetchBytes_RAM m s pc (pc + 2#64) 2 (by decide) bare hh.1 hh.2.1 agree hh.2.2
      rw [readValue_two] at fbHigh
      simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
        run_map, run_exceptT_andM_pure,
        run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc, readPC,
        halfAligned, compressed, aligned, fbLow, upper, fbHigh, short,
        instructionBits, Functions.not]
      exact joined
    | true =>
      simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
        run_map, run_exceptT_andM_pure,
        run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc, readPC,
        halfAligned, compressed, aligned, fbLow, short, instructionBits, Functions.not]

theorem transformDataAddress_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine s) (mask : s.regs.get? Register.mseccfg = some 0) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simpState [transform_effective_address, andM, orM, toBool, hStatus, hMprv, hPriv, get_pmlen,
      is_pmm_applicable, get_pmm, mask, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

theorem vmem_read_addr_8_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (bare : BareMachine s) (dataRAM : ScalarDataRAM s a 8)
    (ram : PhysicalRAM s a 8 (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) 8).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 8 = true) :
    (vmem_read_addr (.Virtaddr a) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (read64Mem m a)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) bare
  have rd := mem_read_RAM m s a 8 (.Load .Data) (by decide) bare ram ordinary agree allowed
  rw [readValue_eight] at rd
  simp only [EStateM.run] at page addr rd
  simpState [vmem_read_addr, translate_and_read_value, hStatus, hMprv, hPriv, page, alignment, addr, rd,
    sys_misaligned_order_decreasing, bits_of_virtaddr, PreSail.assert, PreSail.sail_assert,
    LeanRV64D.sail_assert, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

theorem execute_LOAD8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 8 → PhysicalRAM m a 8 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 8).run m = .ok false m →
    canReadSpan canRead a 8 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) false 8).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (read64Mem s.mem a)) := by
  intro a dataRAM ram ordinary allowed
  have adr : (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Load .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    have rd := run_readGpr m s regs base
    have ta := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) bare dataRAM.noPointerMask
    simp only [EStateM.run] at rd ta
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, rd, ta, a]
  have val := vmem_read_addr_8_RAM s.mem m a bare dataRAM ram ordinary agree allowed
  have read : (vmem_read (.Regidx base) (imm.signExtend 64) 8 (.Load .Data) false false false).run m =
      .ok (.Ok (read64Mem s.mem a)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_read, adr, val]; rfl
  have wr := run_writeGpr m dst (read64Mem s.mem a)
  have widthCheck : (8 : Int) ≤ Functions.xlen_bytes := by decide
  unfold execute_LOAD
  simp only [Int.toNat]
  simp only [run_bind, run_pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck, decide_true, ite_true, Bool.false_eq_true, ite_false,
    sign_extend, Sail.BitVec.signExtend, read, wr, RETIRE_SUCCESS, extend_value, BitVec.signExtend_eq]

private theorem extractForStore8 (v : BitVec 64) :
    (Sail.BitVec.extractLsb v (8 * (8 : Int) - 1).toNat (0 * (8 : Int)).toNat).setWidth 64 = v := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem execute_STORE8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ScalarDataRAM m a 8 → PhysicalRAM m a 8 (.Store .Data) →
    (within_mmio_writable (.Physaddr a) 8).run m = .ok false m →
    ∃ m', (execute_STORE imm (.Regidx src) (.Regidx base) 8).run m = .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees canRead
        (fun p =>
          if p = a + 7#64 then v.extractLsb' 56 8
          else if p = a + 6#64 then v.extractLsb' 48 8
          else if p = a + 5#64 then v.extractLsb' 40 8
          else if p = a + 4#64 then v.extractLsb' 32 8
          else if p = a + 3#64 then v.extractLsb' 24 8
          else if p = a + 2#64 then v.extractLsb' 16 8
          else if p = a + 1#64 then v.extractLsb' 8 8
          else if p = a then v.extractLsb' 0 8
          else s.mem p) m' := by
  intro a v dataRAM ram ordinary
  have adr : (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Store .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    have rd := run_readGpr m s regs base
    have ta := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) bare dataRAM.noPointerMask
    simp only [EStateM.run] at rd ta
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, rd, ta, a]
  have val : (vmem_write_addr (.Virtaddr a) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
    obtain ⟨status, hStatus, hMprv⟩ := bare.status
    have hPriv := bare.privilege
    have page := dataRAM.singlePage
    have alignment := dataRAM.aligned
    have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) bare
    have ea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m = .ok (.Ok ()) m := by
      have pma := physicalRAM_pma m a 8 (.Store .Data) ram
      have pmp := ram.protection
      simp only [EStateM.run] at pma pmp
      simpState [mem_write_ea, effectivePrivilege, default_meta,
        pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
        Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
        untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert,
        addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
        write_ram_ea, hStatus, hMprv, hPriv]
    have wr_plain := write_ram_plain m a 8 (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 63 0) 63 0)
    have hSb : storeBytes (n := 8) a (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 63 0) 63 0) =
        storeBytes (n := 8) a v := by
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
    have pma := physicalRAM_pma m a 8 (.Store .Data) ram
    have pmp := ram.protection
    have wr : (checked_mem_write (.Physaddr a) 8 (Sail.BitVec.extractLsb v 63 0)
        (.Store .Data) .PBMT_PMA .Machine () false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
      simp only [EStateM.run, hSb] at pma pmp ordinary wr_plain
      simp [checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, pma, pmp, ordinary, Functions.split_misaligned,
        Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
        write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
        addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl, wr_plain]
    have wmv : (mem_write_value (.Physaddr a) 8 (Sail.BitVec.extractLsb v 63 0)
        (.Store .Data) .PBMT_PMA false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
      simp only [EStateM.run] at wr
      simpState [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
        hStatus, hMprv, hPriv, wr]
    simp only [EStateM.run] at page addr ea wmv
    simpState [vmem_write_addr, hStatus, hMprv, hPriv, page, alignment, addr, ea, wmv,
      sys_misaligned_order_decreasing, bits_of_virtaddr, is_store_conditional,
      PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert]
  have write : (vmem_write (.Regidx base) (imm.signExtend 64) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_write, adr, val]; rfl
  refine ⟨putByteList m (storeBytes (n := 8) a v), ?_, putByteList_regs _ _,
    write64Mem_agrees s.mem m a v agree ram.inRange⟩
  have rd := run_readGpr m s regs src
  have widthCheck : (8 : Int) ≤ Functions.xlen_bytes := by decide
  simp [execute_STORE, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift,
    PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck,
    sign_extend, Sail.BitVec.signExtend, rd, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb'_eq_self, write, v, RETIRE_SUCCESS]

theorem run_ADDI (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) :
    (execute_ITYPE imm (.Regidx x) (.Regidx d) .ADDI).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.reg x + imm.signExtend 64)) := by
  unfold execute_ITYPE
  simp [run_map, run_readGpr _ _ h, run_writeGpr, RETIRE_SUCCESS, sign_extend, Sail.BitVec.signExtend]

theorem run_SLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x y : Reg) :
    let v : Addr := if (s.reg x).toNat < (s.reg y).toNat then 1 else 0
    (execute_RTYPE (.Regidx y) (.Regidx x) (.Regidx d) .SLTU).run m =
      .ok (.Retire_Success ()) (writeGpr m d v) := by
  unfold execute_RTYPE
  simp [run_map, run_readGpr _ _ h, run_writeGpr, RETIRE_SUCCESS, zopz0zI_u, Sail.BitVec.toNatInt,
    bool_to_bit, zero_extend, Sail.BitVec.zeroExtend]
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat <;> simp [hlt, bool_bit_forwards]

theorem zca_at_misa (m : SailMachine) (value : Addr)
    (hmisa : m.regs.get? .misa = some value) (hzca : _get_Misa_C value = 1#1) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  have hc : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [run_readRegister m .misa value hmisa, hzca, hartSupports, run_map, andM, toBool,
      LeanRV64D.Functions.xlen, LeanRV64D.Functions.not]
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

theorem run_jump_to (m : SailMachine) (target misaValue : Addr)
    (haligned : Sail.BitVec.access target 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue) (hzca : _get_Misa_C misaValue = 1#1) :
    (jump_to target).run m = .ok (.Retire_Success ()) (setNextPC m target) := by
  have hc := zca_at_misa m misaValue hmisa hzca
  cases hb : bit_to_bool (Sail.BitVec.access target 1) <;>
  simp only [jump_to, ext_control_check_pc, haligned, PreSail.sail_assert, LeanRV64D.sail_assert,
    SailME.run, PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, ite_true,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, run_map, andM, toBool,
    run_bind, run_pure, run_set_next_pc, hc, LeanRV64D.Functions.not, RETIRE_SUCCESS,
    Bool.not_true, Bool.false_eq_true, ite_false, hb]

theorem run_BLTU (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (x y : Reg) (imm : BitVec 13) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue) (hzca : _get_Misa_C misaValue = 1#1) :
    (execute_BTYPE imm (.Regidx y) (.Regidx x) .BLTU).run m =
      .ok (.Retire_Success ())
        (if (s.reg x).toNat < (s.reg y).toNat
          then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m _ misaValue haligned hmisa hzca
  unfold execute_BTYPE
  simp only [run_bind, run_pure, run_readGpr _ _ h, zopz0zI_u, Sail.BitVec.toNatInt,
    sign_extend, Sail.BitVec.signExtend]
  by_cases hlt : (s.reg x).toNat < (s.reg y).toNat
  · simp [hlt, run_readRegister _ .PC _ h.pc, hJump]
  · simp [hlt, RETIRE_SUCCESS]

theorem run_JALR (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d x : Reg) (imm : BitVec 12) (link misaValue : Addr)
    (hlink : m.regs.get? .nextPC = some link)
    (hmisa : m.regs.get? .misa = some misaValue) (hzca : _get_Misa_C misaValue = 1#1)
    (hcf : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    let target := (s.reg x + imm.signExtend 64) &&& ~~~(1 : Addr)
    (execute_JALR imm (.Regidx x) (.Regidx d)).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m target) d link) := by
  have hMask (a : Addr) : Sail.BitVec.update a 0 0#1 = a &&& ~~~(1 : Addr) := by
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
  have hAligned (a : Addr) : Sail.BitVec.access (a &&& ~~~(1 : Addr)) 0 = 0#1 := by
    change BitVec.ofBool ((a &&& ~~~(1 : Addr)).getLsbD 0) = 0#1; simp
  have hJump := run_jump_to m _ misaValue (hAligned (s.reg x + imm.signExtend 64)) hmisa hzca
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  simp only [execute_JALR, run_bind, run_pure, hElp, get_next_pc, sign_extend,
    Sail.BitVec.signExtend, run_readGpr _ _ h, run_readRegister _ .nextPC _ hlink, hMask,
    hJump, run_writeGpr]

end Lantern.RISCV64.lantern_is_active_validator.SailPort
end
