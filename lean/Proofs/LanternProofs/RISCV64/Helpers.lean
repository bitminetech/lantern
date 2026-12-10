import LanternModels.RISCV64
import LanternProofs.RISCV64.Contract

/-!
Reusable RISC-V (`RV64GC`, LP64D) Sail proof helpers for `LanternProofs`:
- Sail GPR/CPU register correspondence (`gpr`, `readGpr`, `writeGpr`, `RegistersAgree`,
  `writeRegCpu`, `SystemRegistersAgree`, `BareMachine`, `PhysicalFetchRAM`, `SailBoard`,
  `CodeLoaded`, `SailRunDepth`, `SailRun`, `sailRun_step_inv`, `sailRun_ret_inv`,
  `registersAgree_unique`)
- Sail monad, register, extension, fetch & decode lemmas (`fetch_base2`, `fetch_base4`,
  `stepScalar_of_base`, `stepScalar_of_rvc`, `retire_alu_reg`, `retire_expanded_reg`)
- Generic scalar instruction execution (`exec_SHIFTIOP`, `exec_ITYPE`, `exec_RTYPE`,
  `run_jump_to`, `exec_BLTU`, `step_ret_ra`)
- Trace projection & non-vacuity platform witness (`project_no_data`, `stackUse_eq_zero_of_sp`,
  `stackUse_le_of_all`, `testPMA`, `mkCodeMem`, `mkTestSail`, `mkTestSail_codeLoaded`,
  `mkTestSail_board`, `mkTestSail_agree`)
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.Helpers

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract

/-! ### Sail Register & State Correspondence -/

abbrev Gpr := { r : Register // RegisterType r = Addr }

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
  | 29 => ⟨.x29, rfl⟩ | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

def gprIndex : Register → Reg
  | .x1 => 1 | .x2 => 2 | .x3 => 3 | .x4 => 4 | .x5 => 5 | .x6 => 6 | .x7 => 7
  | .x8 => 8 | .x9 => 9 | .x10 => 10 | .x11 => 11 | .x12 => 12 | .x13 => 13 | .x14 => 14
  | .x15 => 15 | .x16 => 16 | .x17 => 17 | .x18 => 18 | .x19 => 19 | .x20 => 20 | .x21 => 21
  | .x22 => 22 | .x23 => 23 | .x24 => 24 | .x25 => 25 | .x26 => 26 | .x27 => 27 | .x28 => 28
  | .x29 => 29 | .x30 => 30 | .x31 => 31
  | _ => 0

theorem forall_reg {P : Reg → Prop}
    (h : ∀ n : Nat, n < 32 → P (BitVec.ofNat 5 n)) (r : Reg) : P r := by
  simpa using h r.toNat r.isLt

theorem gpr_index (r : Reg) : gprIndex (gpr r).val = r := by
  refine forall_reg (P := fun r => gprIndex (gpr r).val = r) ?_ r
  intro n hn
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
  | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
  | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl
  | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl
  | n + 32 => omega

theorem gpr_ne_pc (r : Reg) : (gpr r).val ≠ .PC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .PC) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
  | n + 32 => omega

theorem gpr_ne_nextPC (r : Reg) : (gpr r).val ≠ .nextPC := by
  refine forall_reg (P := fun r => (gpr r).val ≠ .nextPC) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
  | n + 32 => omega

def readGpr (m : SailMachine) (r : Reg) : Option Addr :=
  if r = 0 then some 0 else (m.regs.get? (gpr r).val).map (cast (gpr r).property)

structure RegistersAgree (m : SailMachine) (s : CPU) : Prop where
  pc : m.regs.get? .PC = some s.pc
  gprs : ∀ r, readGpr m r = some (s.reg r)

def writeGpr (m : SailMachine) (r : Reg) (v : Addr) : SailMachine :=
  if r = 0 then m else
    { m with regs := m.regs.insert (gpr r).val (cast (gpr r).property.symm v) }

def setNextPC (m : SailMachine) (value : Addr) : SailMachine :=
  { m with regs := m.regs.insert .nextPC value }

def setPC (m : SailMachine) (value : Addr) : SailMachine :=
  { m with regs := m.regs.insert .PC value }

def writeRegCpu (s : CPU) (r : Reg) (v : Addr) : CPU :=
  if r = 0 then s else { s with regs := fun r' => if r' = r then v else s.regs r' }

theorem reg_writeRegCpu_self (s : CPU) {r : Reg} (hr : r ≠ 0#5) (v : Addr) :
    (writeRegCpu s r v).reg r = v := by
  have hz : (r = 0#5) = False := eq_false hr
  simp [writeRegCpu, CPU.reg, hz]

theorem reg_writeRegCpu_other (s : CPU) {r r' : Reg} (hne : r' ≠ r) (v : Addr) :
    (writeRegCpu s r v).reg r' = s.reg r' := by
  by_cases hr0 : r = 0#5
  · subst hr0; simp [writeRegCpu]
  · by_cases hz : r' = 0#5
    · subst hz; simp [CPU.reg]
    · have h1 : (r = 0#5) = False := eq_false hr0
      have h2 : (r' = 0#5) = False := eq_false hz
      have h3 : (r' = r) = False := eq_false hne
      simp [writeRegCpu, CPU.reg, h1, h2, h3]

/-! ### Sail Machine Fetch & Platform Conditions -/

def IsSystemRegister (r : Register) : Prop :=
  r ≠ .PC ∧ r ≠ .nextPC ∧ gprIndex r = 0

def SystemRegistersAgree (m m' : SailMachine) : Prop :=
  ∀ r, IsSystemRegister r → m'.regs.get? r = m.regs.get? r

structure BareMachine (m : SailMachine) : Prop where
  privilege : m.regs.get? .cur_privilege = some .Machine
  status : ∃ status : BitVec 64, m.regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0
  misa : ∃ mv : Addr, m.regs.get? .misa = some mv ∧ _get_Misa_C mv = 1#1
  security : m.regs.get? .mseccfg = some 0

structure PhysicalFetchRAM (m : SailMachine) (a : Addr) (n : Nat) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n (.InstructionFetch ()) .PBMT_PMA false).run m =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m
  protection : (pmpCheck (.Physaddr a) n (.InstructionFetch ()) .Machine).run m = .ok none m
  nonMMIO : (within_mmio_readable (.Physaddr a) n).run m = .ok false m

def CodeLoaded (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8) (m : SailMachine) : Prop :=
  ∀ i : Nat, i < textBytes →
    m.mem.get? (base + BitVec.ofNat 64 i).toNat = some (byteAt i)

structure SailBoard (base : Addr) (textBytes : Nat) (m : SailMachine) : Prop where
  baseAligned : base.toNat % 4 = 0
  inRange : base.toNat + textBytes ≤ 2 ^ 64
  bare : BareMachine m
  fetchPerm : ∀ (m' : SailMachine), SystemRegistersAgree m m' → m'.mem = m.mem →
    ∀ (off n : Nat), n = 2 ∨ n = 4 → off % n = 0 → off + n ≤ textBytes →
      PhysicalFetchRAM m' (base + BitVec.ofNat 64 off) n

def isRetIns (ins : instruction) : Bool :=
  match ins with
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) => true
  | .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5)) => true
  | _ => false

inductive SailRunDepth (accesses : CPU → instruction → List DataAccess)
    (target : CPU → instruction → Option Addr) :
    Nat → SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | ret {m m' : SailMachine} {s s' : CPU} {ins : instruction}
      (hret : isRetIns ins = true)
      (hstep : stepScalar.run m = .ok (some ins) m')
      (hagree : RegistersAgree m' s')
      (hmem : m'.mem = m.mem → s'.mem = s.mem) :
      SailRunDepth accesses target 0 m s m' s'
        [{ pc := s.pc, sp := s.reg 2, accesses := accesses s ins, target := target s ins }]
  | step {depth : Nat} {m m1 m' : SailMachine} {s s1 s' : CPU} {ins : instruction} {evs : List Event}
      (hnret : depth > 0 ∨ isRetIns ins = false)
      (hstep : stepScalar.run m = .ok (some ins) m1)
      (hagree : RegistersAgree m1 s1)
      (hmem : m1.mem = m.mem → s1.mem = s.mem)
      (htail : SailRunDepth accesses target depth m1 s1 m' s' evs) :
      SailRunDepth accesses target depth m s m' s'
        ({ pc := s.pc, sp := s.reg 2, accesses := accesses s ins, target := target s ins } :: evs)

abbrev SailRun (accesses : CPU → instruction → List DataAccess)
    (target : CPU → instruction → Option Addr) :=
  SailRunDepth accesses target 0

/-! ### Sail Monad Helper Lemmas -/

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
  simp only [andM, run_bind]; cases x.run m with | ok b _ => cases b <;> rfl | error _ _ => rfl

theorem run_orM (x y : SailM Bool) (m : SailMachine) :
    ((x <||> y : SailM Bool).run m) = match x.run m with
    | .ok true m' => .ok true m'
    | .ok false m' => y.run m'
    | .error e m' => .error e m' := by
  simp only [orM, run_bind]; cases x.run m with | ok b _ => cases b <;> rfl | error _ _ => rfl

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

theorem run_exceptT_lift {ε α : Type} (a : SailM α) :
    ExceptT.run (ExceptT.lift a : ExceptT ε SailM α) = Except.ok <$> a := rfl

theorem run_readRegister {r : Register} (m : SailMachine) {v : RegisterType r}
    (h : m.regs.get? r = some v) : (LeanRV64D.readReg r).run m = .ok v m := by
  simp [LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, h]

theorem get_insert_other (m : SailMachine) (r₁ r₂ : Register)
    (v : RegisterType r₁) (h : r₁ ≠ r₂) :
    (m.regs.insert r₁ v).get? r₂ = m.regs.get? r₂ := by
  rw [Std.ExtDHashMap.get?_insert]
  simp [h]

theorem run_readGpr (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (r : Reg) :
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m := by
  refine (forall_reg (P := fun r => readGpr m r = some (s.reg r) →
    (rX_bits (.Regidx r)).run m = .ok (s.reg r) m) ?_ r) (h.gprs r)
  intro n hn
  match n with
  | 0 =>
    intro _
    change (rX_bits (.Regidx 0)).run m = .ok (s.reg 0) m
    have h0 : s.reg 0 = 0 := by simp [CPU.reg]
    rw [h0]
    rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    intro hx
    dsimp only [readGpr] at hx
    rw [ite_eq_right (by decide), Option.map_eq_some_iff] at hx
    obtain ⟨v, hv, hcast⟩ := hx
    have hkey := run_readRegister m hv
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, ← hcast]
    exact hkey
  | n + 32 => omega

theorem run_writeGpr (m : SailMachine) (r : Reg) (v : Addr) :
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v) := by
  refine forall_reg (P := fun r =>
    (wX_bits (.Regidx r) v).run m = .ok () (writeGpr m r v)) ?_ r
  intro n hn
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | n + 32 => omega

theorem RegistersAgree.writeGpr {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (r : Reg) (v : Addr) :
    RegistersAgree (Helpers.writeGpr m r v) (writeRegCpu s r v) := by
  by_cases hz : r = 0
  · subst hz; simp [Helpers.writeGpr, writeRegCpu]; exact h
  · constructor
    · simp only [Helpers.writeGpr, hz, ↓reduceIte, writeRegCpu]
      exact (get_insert_other m _ _ _ (gpr_ne_pc r)).trans h.pc
    · intro r'
      by_cases hz' : r' = 0
      · subst hz'; simp [readGpr, CPU.reg]
      · by_cases heq : r' = r
        · subst heq
          simp only [readGpr, hz', ↓reduceIte,
            Helpers.writeGpr, reg_writeRegCpu_self _ hz']
          simp [Std.ExtDHashMap.get?_insert_self]
        · have hne : (gpr r).val ≠ (gpr r').val := by
            intro hc
            have hc' := congrArg gprIndex hc
            rw [gpr_index, gpr_index] at hc'
            exact heq hc'.symm
          simp only [readGpr, hz', ↓reduceIte,
            Helpers.writeGpr, hz, reg_writeRegCpu_other _ heq]
          rw [get_insert_other m _ _ _ hne]
          have hg := h.gprs r'
          dsimp only [readGpr] at hg
          rw [ite_eq_right hz'] at hg
          exact hg

theorem RegistersAgree.next {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) : RegistersAgree (setNextPC m value) s := by
  constructor
  · exact (get_insert_other m _ _ _ (by decide : Register.nextPC ≠ .PC)).trans h.pc
  · intro r
    simpa only [readGpr, setNextPC,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_nextPC r))] using h.gprs r

theorem RegistersAgree.setPC {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (value : Addr) :
    RegistersAgree (Helpers.setPC m value) { s with pc := value } := by
  constructor
  · exact Std.ExtDHashMap.get?_insert_self
  · intro r
    simpa only [readGpr, Helpers.setPC, CPU.reg,
      get_insert_other m _ _ _ (Ne.symm (gpr_ne_pc r))] using h.gprs r

theorem SystemRegistersAgree.refl (m : SailMachine) : SystemRegistersAgree m m :=
  fun _ _ => rfl

theorem SystemRegistersAgree.trans {m1 m2 m3 : SailMachine}
    (h1 : SystemRegistersAgree m1 m2) (h2 : SystemRegistersAgree m2 m3) :
    SystemRegistersAgree m1 m3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

theorem SystemRegistersAgree.writeGpr (m : SailMachine) (d : Reg) (v : Addr) :
    SystemRegistersAgree m (Helpers.writeGpr m d v) := by
  intro r hr
  unfold Helpers.writeGpr
  split
  · rfl
  · rename_i hd
    apply get_insert_other
    intro heq
    apply hd
    rw [← gpr_index d, heq]
    exact hr.2.2

theorem SystemRegistersAgree.setNextPC (m : SailMachine) (v : Addr) :
    SystemRegistersAgree m (Helpers.setNextPC m v) := by
  intro r hr
  exact get_insert_other m _ _ _ (Ne.symm hr.2.1)

theorem SystemRegistersAgree.setPC (m : SailMachine) (v : Addr) :
    SystemRegistersAgree m (Helpers.setPC m v) := by
  intro r hr
  exact get_insert_other m _ _ _ (Ne.symm hr.1)

theorem bare_of_sys {m m' : SailMachine} (hb : BareMachine m)
    (hs : SystemRegistersAgree m m') : BareMachine m' := by
  have hpriv : IsSystemRegister .cur_privilege := ⟨by decide, by decide, rfl⟩
  have hst : IsSystemRegister .mstatus := ⟨by decide, by decide, rfl⟩
  have hmisa : IsSystemRegister .misa := ⟨by decide, by decide, rfl⟩
  have hsec : IsSystemRegister .mseccfg := ⟨by decide, by decide, rfl⟩
  obtain ⟨st, hst1, hst2⟩ := hb.status
  obtain ⟨mv, hmv1, hmv2⟩ := hb.misa
  refine ⟨?_, ⟨st, ?_, hst2⟩, ⟨mv, ?_, hmv2⟩, ?_⟩
  · rw [hs _ hpriv]; exact hb.privilege
  · rw [hs _ hst]; exact hst1
  · rw [hs _ hmisa]; exact hmv1
  · rw [hs _ hsec]; exact hb.security

theorem board_of_sys {base : Addr} {textBytes : Nat} {m m' : SailMachine}
    (hboard : SailBoard base textBytes m)
    (hs : SystemRegistersAgree m m') (hm : m'.mem = m.mem) : SailBoard base textBytes m' :=
  ⟨hboard.baseAligned, hboard.inRange, bare_of_sys hboard.bare hs,
    fun m'' hm'' hmem'' => hboard.fetchPerm m'' (hs.trans hm'') (hmem''.trans hm)⟩

theorem run_get_arch_pc (m : SailMachine) (s : CPU) (h : RegistersAgree m s) :
    (get_arch_pc ()).run m = .ok s.pc m :=
  run_readRegister m h.pc

theorem run_set_next_pc (m : SailMachine) (v : Addr) :
    (set_next_pc v).run m = .ok () (setNextPC m v) := rfl

theorem run_tick_pc (m : SailMachine) (v : Addr)
    (h : m.regs.get? .nextPC = some v) :
    (tick_pc ()).run m = .ok () (setPC m v) := by
  unfold tick_pc
  rw [run_bind, run_readRegister m h]
  simp only [run_bind]
  have hw : (LeanRV64D.writeReg .PC v).run m = .ok PUnit.unit (setPC m v) := rfl
  rw [hw]
  simp only
  rw [run_readRegister (setPC m v) Std.ExtDHashMap.get?_insert_self]
  rfl

theorem lookup_setNextPC (m : SailMachine) (v : Addr) :
    (setNextPC m v).regs.get? .nextPC = some v :=
  Std.ExtDHashMap.get?_insert_self

theorem lookup_writeGpr_nextPC (m : SailMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).regs.get? .nextPC = m.regs.get? .nextPC := by
  unfold writeGpr
  split
  · rfl
  · exact get_insert_other m _ _ _ (gpr_ne_nextPC d)

theorem run_zca_ok (m : SailMachine) (hb : BareMachine m) :
    (currentlyEnabled .Ext_Zca).run m = .ok true m := by
  obtain ⟨mv, hmv1, hmv2⟩ := hb.misa
  rw [currentlyEnabled.eq_def]
  have hc : (currentlyEnabled .Ext_C).run m = .ok true m := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not,
      run_readRegister m hmv1, hmv2] <;> rfl
  simp [hartSupports, run_andM, run_map, hc]

theorem run_ziccif_ok (m : SailMachine) :
    (currentlyEnabled .Ext_Ziccif).run m = .ok true m := by
  simp [currentlyEnabled, hartSupports]

theorem run_pause_ok (m : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp [currentlyEnabled, hartSupports]

theorem run_zicfilp_off (m : SailMachine) (hb : BareMachine m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m := by
  simp [currentlyEnabled, hartSupports, run_map, run_andM,
    run_readRegister m hb.privilege, get_xLPE, run_readRegister m hb.security] <;> rfl

theorem run_encdec_reg_ok (m : SailMachine) (r : BitVec 5) :
    (encdec_reg_backwards r).run m = .ok (.Regidx r) m := by
  simp [encdec_reg_backwards, Functions.not, Functions.base_E_enabled, Functions.regidx_bit_width,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem bne_regidx (a b : BitVec 5) :
    (regidx.Regidx a != regidx.Regidx b) = (a != b) := rfl

/-! ### Fetch & Decode Verification from Loaded Image -/

def halfAt (byteAt : Nat → BitVec 8) (off : Nat) : BitVec 16 :=
  (byteAt (off + 1)).append (byteAt off)

def wordAt (byteAt : Nat → BitVec 8) (off : Nat) : BitVec 32 :=
  (((byteAt (off + 3)).append (byteAt (off + 2))).append (byteAt (off + 1))).append
    (byteAt off)

theorem readByte_run (m : SailMachine) (a : Addr) (b : BitVec 8)
    (h : m.mem.get? a.toNat = some b) :
    (PreSail.readByte (ue := exception) a.toNat).run m = .ok b m := by
  change m.mem[a.toNat]? = some b at h
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

theorem readBytes2_sail (m : SailMachine) (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hload : CodeLoaded base textBytes byteAt m)
    (hoff : off + 2 ≤ textBytes) (hin : base.toNat + textBytes ≤ 2 ^ 64) :
    (PreSail.readBytes (ue := exception) 2 (base + BitVec.ofNat 64 off).toNat).run m =
      .ok (halfAt byteAt off, none) m := by
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (base + BitVec.ofNat 64 off).toNat + 1 = (base + BitVec.ofNat 64 (off + 1)).toNat := by
    rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have rb0 := readByte_run m (base + BitVec.ofNat 64 off) (byteAt off) (hload off (by omega))
  have rb1 := readByte_run m (base + BitVec.ofNat 64 (off + 1)) (byteAt (off + 1)) (hload (off + 1) (by omega))
  rw [← h2] at rb1
  rw [h1] at rb0 rb1 ⊢
  simp only [PreSail.readBytes, bind, EStateM.bind, pure, EStateM.pure, EStateM.run] at rb0 rb1 ⊢
  rw [rb0]; dsimp only; rw [rb1]; dsimp only; rfl

theorem readBytes4_sail (m : SailMachine) (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hload : CodeLoaded base textBytes byteAt m)
    (hoff : off + 4 ≤ textBytes) (hin : base.toNat + textBytes ≤ 2 ^ 64) :
    (PreSail.readBytes (ue := exception) 4 (base + BitVec.ofNat 64 off).toNat).run m =
      .ok (wordAt byteAt off, none) m := by
  have haddr : ∀ k < 4, (base + BitVec.ofNat 64 off).toNat + k = (base + BitVec.ofNat 64 (off + k)).toNat := by
    intro k hk
    have hlt_off : off < 2 ^ 64 := by omega
    have hlt_k : k < 2 ^ 64 := by omega
    have hlt_ok : off + k < 2 ^ 64 := by omega
    have hlt_bo : base.toNat + off < 2 ^ 64 := by omega
    have hlt_bok : base.toNat + (off + k) < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt_off, Nat.mod_eq_of_lt hlt_bo,
        Nat.mod_eq_of_lt hlt_ok, Nat.mod_eq_of_lt hlt_bok]
    exact Nat.add_assoc _ _ _
  have h1 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have rb0 := readByte_run m (base + BitVec.ofNat 64 off) (byteAt off) (hload off (by omega))
  have rb1 := readByte_run m (base + BitVec.ofNat 64 (off + 1)) (byteAt (off + 1)) (hload (off + 1) (by omega))
  have rb2 := readByte_run m (base + BitVec.ofNat 64 (off + 2)) (byteAt (off + 2)) (hload (off + 2) (by omega))
  have rb3 := readByte_run m (base + BitVec.ofNat 64 (off + 3)) (byteAt (off + 3)) (hload (off + 3) (by omega))
  rw [← haddr 1 (by omega)] at rb1
  rw [← haddr 2 (by omega)] at rb2
  rw [← haddr 3 (by omega)] at rb3
  rw [h1] at rb0 rb1 rb2 rb3 ⊢
  simp only [PreSail.readBytes, bind, EStateM.bind, pure, EStateM.pure, EStateM.run] at rb0 rb1 rb2 rb3 ⊢
  have h3 : base.toNat + off + 1 + 1 = base.toNat + off + 2 := by omega
  have h4 : base.toNat + off + 1 + 1 + 1 = base.toNat + off + 3 := by omega
  rw [h3] at rb2; rw [h4] at rb3
  rw [rb0]; dsimp only; rw [rb1]; dsimp only; rw [rb2]; dsimp only; rw [rb3]; dsimp only; rfl

theorem addInt_zero (a : Addr) : Sail.BitVec.addInt a 0 = a := by
  change a + (0 : Addr) = a; exact BitVec.add_zero a

theorem fetchBytes_sail (m : SailMachine) (start a : Addr) (n : Nat) (hn : 0 < n)
    (hb : BareMachine m) (hram : PhysicalFetchRAM m a n)
    (v : BitVec (8 * n))
    (hrb : (PreSail.readBytes (ue := exception) n a.toNat).run m = .ok (v, none) m) :
    (fetch_bytes start a n).run m = .ok (.FetchBytes_Success v) m := by
  obtain ⟨st, hst1, hst2⟩ := hb.status
  have hpriv := hb.privilege
  have htr : (translateAddr (.Virtaddr a) (.InstructionFetch ())).run m =
      .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) m := by
    simp [translateAddr, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hst1, hpriv, effectivePrivilege, hst2, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]
  have hpma := hram.attributes
  have hpmp := hram.protection
  have hord := hram.nonMMIO
  simp only [EStateM.run] at hpma hpmp hord hrb htr
  have hfullW : (8 * (n : Int)).toNat = 8 * n := by omega
  have hsliceW : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
  have hchk : (checked_mem_read (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr a) n false false false false).run m =
      .ok (.Ok (v, ())) m := by
    simp [checked_mem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, check_pma_with_pmp_priority, hpma, hpmp, hord, Functions.read_ram,
      PreSail.sail_mem_read, hrb, default_meta, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert,
      LeanRV64D.sail_assert, addInt_zero,
      show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', hfullW, zeros, BitVec.zeroExtend]
    rw [hsliceW]
    simp
  simp only [EStateM.run] at hchk
  have hread : (mem_read (.InstructionFetch ()) .PBMT_PMA (.Physaddr a) n false false false).run m =
      .ok (.Ok v) m := by
    simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
      effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      hst1, hst2, hpriv, hchk]
  simp only [EStateM.run] at hread
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    htr, hread]

theorem pc_access_even (base : Addr) (textBytes off : Nat)
    (hba : base.toNat % 4 = 0) (hin : base.toNat + textBytes ≤ 2 ^ 64)
    (hoff : off < textBytes) (heven : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have hlt1 : off < 2 ^ 64 := by omega
  have hb : (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
    have hlt2 : base.toNat + off < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega
  have hbit : (base + BitVec.ofNat 64 off)[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    exact decide_eq_false (by omega)
  simp [Sail.BitVec.access, hbit]

theorem append16_32 (a b c d : BitVec 8) :
    (d.append c) +++ (b.append a) = ((d.append c).append b).append a := by
  change (d ++ c) ++ (b ++ a) = ((d ++ c) ++ b) ++ a
  ext i hi
  simp only [BitVec.getElem_append]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    simp [h8, h16]
  · by_cases h16 : i < 16
    · have h : i - 8 < 8 := by omega
      simp [h8, h16, h]
    · have h1 : ¬ (i - 8 < 8) := by omega
      have h2 : i - 8 - 8 = i - 16 := by omega
      simp [h8, h16, h1, h2]

theorem extract15_0_append (a b c d : BitVec 8) :
    Sail.BitVec.extractLsb (((d.append c).append b).append a) 15 0 = b.append a := by
  rw [← append16_32 a b c d]
  exact BitVec.extractLsb'_append_eq_right

theorem is_aligned_offset_eq (base : Addr) (textBytes off : Nat) (hba : base.toNat % 4 = 0)
    (hin : base.toNat + textBytes ≤ 2 ^ 64) (hoff : off < textBytes) :
    is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = decide (off % 4 = 0) := by
  have had : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
  change ((Int.ofNat (base + BitVec.ofNat 64 off).toNat).tmod 4 == 0) = decide (off % 4 = 0)
  rw [had]
  have hmod : (Int.ofNat (base.toNat + off)).tmod 4 = Int.ofNat ((base.toNat + off) % 4) := rfl
  rw [hmod]
  simp [BEq.beq]
  omega

theorem fetch_base2 (m : SailMachine) (s : CPU) (base : Addr) (textBytes : Nat)
    (byteAt : Nat → BitVec 8) (off : Nat)
    (hagree : RegistersAgree m s) (hboard : SailBoard base textBytes m)
    (hload : CodeLoaded base textBytes byteAt m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ textBytes) (heven : off % 2 = 0)
    (h4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → off + 4 ≤ textBytes)
    (hrvc : isRVC (halfAt byteAt off) = true) :
    (fetch ()).run m = .ok (.F_RVC (halfAt byteAt off)) m := by
  have hpc_m := run_readRegister m hagree.pc
  have hpc_even : Sail.BitVec.access s.pc 0 = 0#1 := by
    rw [hpc]; exact pc_access_even base textBytes off hboard.baseAligned hboard.inRange (by omega) heven
  have hzca := run_zca_ok m hboard.bare
  cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 with
  | true =>
    have hziccif := run_ziccif_ok m
    have hoff4 := h4 hal
    have hmod4 : off % 4 = 0 := by
      have h := hal
      rw [hpc, is_aligned_offset_eq base textBytes off hboard.baseAligned hboard.inRange (by omega)] at h
      exact of_decide_eq_true h
    have hram := hboard.fetchPerm m (SystemRegistersAgree.refl m) rfl off 4 (Or.inr rfl) hmod4 hoff4
    have hrb := readBytes4_sail m base textBytes byteAt off hload hoff4 hboard.inRange
    have hfb := fetchBytes_sail m s.pc (base + BitVec.ofNat 64 off) 4 (by omega) hboard.bare hram _ hrb
    rw [← hpc] at hfb
    have hfirst : Sail.BitVec.extractLsb (wordAt byteAt off) 15 0 = halfAt byteAt off :=
      extract15_0_append _ _ _ _
    simp [fetch, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, hpc_m, hpc_even, hzca, hziccif,
      hal, hfb, hfirst, hrvc, Functions.not]
  | false =>
    have hram := hboard.fetchPerm m (SystemRegistersAgree.refl m) rfl off 2 (Or.inl rfl) heven hoff
    have hrb := readBytes2_sail m base textBytes byteAt off hload hoff hboard.inRange
    have hfb := fetchBytes_sail m s.pc (base + BitVec.ofNat 64 off) 2 (by omega) hboard.bare hram _ hrb
    rw [← hpc] at hfb
    simp [fetch, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, hpc_m, hpc_even, hzca,
      hal, hfb, hrvc, Functions.not]

theorem fetch_base4 (m : SailMachine) (s : CPU) (base : Addr) (textBytes : Nat)
    (byteAt : Nat → BitVec 8) (off : Nat)
    (hagree : RegistersAgree m s) (hboard : SailBoard base textBytes m)
    (hload : CodeLoaded base textBytes byteAt m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 4 ≤ textBytes) (heven : off % 2 = 0)
    (hnrvc : isRVC (halfAt byteAt off) = false) :
    (fetch ()).run m = .ok (.F_Base (wordAt byteAt off)) m := by
  have hpc_m := run_readRegister m hagree.pc
  have hpc_even : Sail.BitVec.access s.pc 0 = 0#1 := by
    rw [hpc]; exact pc_access_even base textBytes off hboard.baseAligned hboard.inRange (by omega) heven
  have hzca := run_zca_ok m hboard.bare
  cases hal : is_aligned_vaddr (.Virtaddr s.pc) 4 with
  | true =>
    have hziccif := run_ziccif_ok m
    have hmod4 : off % 4 = 0 := by
      have h := hal
      rw [hpc, is_aligned_offset_eq base textBytes off hboard.baseAligned hboard.inRange (by omega)] at h
      exact of_decide_eq_true h
    have hram := hboard.fetchPerm m (SystemRegistersAgree.refl m) rfl off 4 (Or.inr rfl) hmod4 hoff
    have hrb := readBytes4_sail m base textBytes byteAt off hload hoff hboard.inRange
    have hfb := fetchBytes_sail m s.pc (base + BitVec.ofNat 64 off) 4 (by omega) hboard.bare hram _ hrb
    rw [← hpc] at hfb
    have hfirst : Sail.BitVec.extractLsb (wordAt byteAt off) 15 0 = halfAt byteAt off :=
      extract15_0_append _ _ _ _
    simp [fetch, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, hpc_m, hpc_even, hzca, hziccif,
      hal, hfb, hfirst, hnrvc, Functions.not]
  | false =>
    have hramLo := hboard.fetchPerm m (SystemRegistersAgree.refl m) rfl off 2 (Or.inl rfl) heven (by omega)
    have hramHi := hboard.fetchPerm m (SystemRegistersAgree.refl m) rfl (off + 2) 2 (Or.inl rfl) (by omega) hoff
    have hrbLo := readBytes2_sail m base textBytes byteAt off hload (by omega) hboard.inRange
    have hrbHi := readBytes2_sail m base textBytes byteAt (off + 2) hload hoff hboard.inRange
    have hfbLo := fetchBytes_sail m s.pc (base + BitVec.ofNat 64 off) 2 (by omega) hboard.bare hramLo _ hrbLo
    have hfbHi := fetchBytes_sail m s.pc (base + BitVec.ofNat 64 (off + 2)) 2 (by omega) hboard.bare hramHi _ hrbHi
    have hadd2 : Sail.BitVec.addInt s.pc 2 = base + BitVec.ofNat 64 (off + 2) := by
      rw [hpc]
      change (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2)
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hin := hboard.inRange
      have h1 : off < 2 ^ 64 := by omega
      have h2 : (2 : Nat) < 2 ^ 64 := by decide
      have h3 : off + 2 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
    rw [← hpc] at hfbLo
    rw [← hadd2] at hfbHi
    have hjoin : (halfAt byteAt (off + 2)) +++ (halfAt byteAt off) = wordAt byteAt off := by
      simpa [wordAt, halfAt, Nat.add_assoc] using append16_32 _ _ _ _
    simp [fetch, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, hpc_m, hpc_even, hzca,
      hal, hfbLo, hfbHi, hnrvc, hjoin, Functions.not]

/-! ### Single-Instruction Sail Execution Helpers -/

theorem stepScalar_of_base (m m' : SailMachine) (s : CPU) (base : Addr) (textBytes : Nat)
    (byteAt : Nat → BitVec 8) (off : Nat) (w : BitVec 32) (ins : instruction)
    (hagree : RegistersAgree m s) (hboard : SailBoard base textBytes m)
    (hload : CodeLoaded base textBytes byteAt m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 4 ≤ textBytes) (heven : off % 2 = 0)
    (hw : wordAt byteAt off = w) (hnrvc : isRVC (halfAt byteAt off) = false)
    (hdec : (encdec_backwards w).run m = .ok ins m)
    (hret : (retireScalar 4 ins).run m = .ok true m') :
    stepScalar.run m = .ok (some ins) m' := by
  have hfetch := fetch_base4 m s base textBytes byteAt off hagree hboard hload hpc hoff heven hnrvc
  rw [hw] at hfetch
  simp [stepScalar, run_map, hfetch, ext_decode, hdec, hret]

theorem stepScalar_of_rvc (m m' : SailMachine) (s : CPU) (base : Addr) (textBytes : Nat)
    (byteAt : Nat → BitVec 8) (off : Nat) (hw16 : BitVec 16) (ins : instruction)
    (hagree : RegistersAgree m s) (hboard : SailBoard base textBytes m)
    (hload : CodeLoaded base textBytes byteAt m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ textBytes) (heven : off % 2 = 0)
    (h4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → off + 4 ≤ textBytes)
    (hw : halfAt byteAt off = hw16) (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok ins m)
    (hret : (retireScalar 2 ins).run m = .ok true m') :
    stepScalar.run m = .ok (some ins) m' := by
  have hfetch := fetch_base2 m s base textBytes byteAt off hagree hboard hload hpc hoff heven h4 (hw ▸ hrvc)
  rw [hw] at hfetch
  simp [stepScalar, run_map, hfetch, run_zca_ok m hboard.bare,
    ext_decode_compressed, hdec, hret]

theorem retire_alu_reg (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (bytes : Nat) (ins : instruction) (d : Reg) (v : Addr)
    (hexec : (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) d v)) :
    (retireScalar bytes ins).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) d v)
        (s.pc + BitVec.ofNat 64 bytes)) := by
  have hnpc : (writeGpr (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) d v).regs.get? .nextPC =
      some (s.pc + BitVec.ofNat 64 bytes) := by
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
    hexec, run_pure, run_tick_pc _ _ hnpc]

theorem retire_expanded_reg (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (bytes : Nat) (ins exp : instruction) (d : Reg) (v : Addr)
    (hexpand : (executeSupported ins).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs exp) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hexec : (executeSupported exp).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) d v)) :
    (retireScalar bytes ins).run m =
      .ok true (setPC (writeGpr (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) d v)
        (s.pc + BitVec.ofNat 64 bytes)) := by
  have hnpc : (writeGpr (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) d v).regs.get? .nextPC =
      some (s.pc + BitVec.ofNat 64 bytes) := by
    rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  simp only [retireScalar, run_bind, run_get_arch_pc m s hagree, run_set_next_pc,
    hexpand, hexec, run_pure, run_tick_pc _ _ hnpc]

theorem exec_SHIFTIOP (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (sh : BitVec 6) (rs1 rd : Reg) (op : sop) :
    let v : Addr := match op with
      | .SLLI => s.reg rs1 <<< sh.toNat
      | .SRLI => s.reg rs1 >>> sh.toNat
      | .SRAI => (s.reg rs1).sshiftRight sh.toNat
    (executeSupported (.Make_instruction_S (.SHIFTIOP (sh, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hsh : (Sail.BitVec.extractLsb sh ((Functions.log2_xlen : Int) - 1).toNat 0).toNat = sh.toNat := by
    simp [Functions.log2_xlen, Sail.BitVec.extractLsb]
    bv_omega
  have hsh' : (Sail.BitVec.toNatInt (Sail.BitVec.extractLsb sh ((Functions.log2_xlen : Int) - 1).toNat 0)).toNat = sh.toNat := by
    change (Sail.BitVec.extractLsb sh ((Functions.log2_xlen : Int) - 1).toNat 0).toNat = sh.toNat
    exact hsh
  cases op
  · simp [executeSupported, executeScalar, execute_SHIFTIOP, SailME.run, PreSail.PreSailME.run,
      liftM, lift_sail, ExceptT.run_bind, Except.map,
      run_map, run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, Sail.shift_bits_left, hsh]
  · simp [executeSupported, executeScalar, execute_SHIFTIOP, SailME.run, PreSail.PreSailME.run,
      liftM, lift_sail, ExceptT.run_bind, Except.map,
      run_map, run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, Sail.shift_bits_right, hsh]
  · simp [executeSupported, executeScalar, execute_SHIFTIOP, SailME.run, PreSail.PreSailME.run,
      liftM, lift_sail, ExceptT.run_bind, Except.map,
      run_map, run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, shift_bits_right_arith, hsh']

theorem exec_ITYPE (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (imm : BitVec 12) (rs1 rd : Reg) (op : iop) :
    let a := s.reg rs1
    let b := imm.signExtend 64
    let v : Addr := match op with
      | .ADDI => a + b | .ANDI => a &&& b | .ORI => a ||| b | .XORI => a ^^^ b
      | .SLTI => if a.toInt < b.toInt then 1 else 0
      | .SLTIU => if a.toNat < b.toNat then 1 else 0
    (executeSupported (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  cases op with
  | ADDI | ANDI | ORI | XORI =>
    simp [executeSupported, executeScalar, execute_ITYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, sign_extend, Sail.BitVec.signExtend]
  | SLTI =>
    by_cases h : (s.reg rs1).toInt < (imm.signExtend 64).toInt <;>
    simp [executeSupported, executeScalar, execute_ITYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, sign_extend, Sail.BitVec.signExtend,
      zopz0zI_s, bool_to_bit, bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend, h]
  | SLTIU =>
    by_cases h : (s.reg rs1).toNat < (imm.signExtend 64).toNat <;>
    simp [executeSupported, executeScalar, execute_ITYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, sign_extend, Sail.BitVec.signExtend,
      zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit, bool_bit_forwards,
      zero_extend, Sail.BitVec.zeroExtend, h]

theorem exec_RTYPE (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : rop) :
    let a := s.reg rs1
    let b := s.reg rs2
    let v : Addr := match op with
      | .ADD => a + b | .SUB => a - b | .AND => a &&& b | .OR => a ||| b | .XOR => a ^^^ b
      | .SLT => if a.toInt < b.toInt then 1 else 0
      | .SLTU => if a.toNat < b.toNat then 1 else 0
      | .SLL => a <<< (b.setWidth 6).toNat
      | .SRL => a >>> (b.setWidth 6).toNat
      | .SRA => a.sshiftRight (b.setWidth 6).toNat
    (executeSupported (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hsh : (Sail.BitVec.extractLsb (s.reg rs2) ((Functions.log2_xlen : Int) - 1).toNat 0).toNat =
      (s.reg rs2).toNat % 64 := by
    simp [Functions.log2_xlen, Sail.BitVec.extractLsb]
  have hsh' : (Sail.BitVec.toNatInt (Sail.BitVec.extractLsb (s.reg rs2) ((Functions.log2_xlen : Int) - 1).toNat 0)).toNat =
      (s.reg rs2).toNat % 64 := by
    change (Sail.BitVec.extractLsb (s.reg rs2) ((Functions.log2_xlen : Int) - 1).toNat 0).toNat =
      (s.reg rs2).toNat % 64
    exact hsh
  cases op with
  | ADD | SUB | AND | OR | XOR =>
    simp [executeSupported, executeScalar, execute_RTYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS]
  | SLL =>
    simp [executeSupported, executeScalar, execute_RTYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, Sail.shift_bits_left, hsh]
  | SRL =>
    simp [executeSupported, executeScalar, execute_RTYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, Sail.shift_bits_right, hsh]
  | SRA =>
    simp [executeSupported, executeScalar, execute_RTYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, shift_bits_right_arith, hsh']
  | SLT =>
    by_cases h : (s.reg rs1).toInt < (s.reg rs2).toInt <;>
    simp [executeSupported, executeScalar, execute_RTYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, zopz0zI_s,
      bool_to_bit, bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend, h]
  | SLTU =>
    by_cases h : (s.reg rs1).toNat < (s.reg rs2).toNat <;>
    simp [executeSupported, executeScalar, execute_RTYPE, run_map,
      run_readGpr m s hagree, run_writeGpr, RETIRE_SUCCESS, zopz0zI_u, Sail.BitVec.toNatInt,
      bool_to_bit, bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend, h]

theorem run_jump_to (m : SailMachine) (target : Addr)
    (hb : BareMachine m) (haligned : Sail.BitVec.access target 0 = 0#1) :
    (jump_to target).run m = .ok (.Retire_Success ()) (setNextPC m target) := by
  have hzca := run_zca_ok m hb
  cases hbit : bit_to_bool (Sail.BitVec.access target 1) <;>
  simp only [jump_to, ext_control_check_pc, haligned, PreSail.sail_assert,
    LeanRV64D.sail_assert, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, ite_true,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, run_map, andM, toBool,
    run_bind, run_pure, run_set_next_pc, hzca, Functions.not, RETIRE_SUCCESS,
    Bool.not_true, Bool.false_eq_true, ite_false, hbit]

theorem exec_BLTU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs2 rs1 : Reg)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg rs1).toNat < (s.reg rs2).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
  · have hz : zopz0zI_u (s.reg rs1) (s.reg rs2) = true := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_lt.mpr hlt)
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, hz, run_readRegister m hagree.pc,
      sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ hb haligned, hlt]
  · have hz : zopz0zI_u (s.reg rs1) (s.reg rs2) = false := by
      simp only [zopz0zI_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_lt.mp hlt)
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, hz, RETIRE_SUCCESS, hlt]

theorem pc_add_eq (base : Addr) (_textBytes off k : Nat)
    (_hin : base.toNat + _textBytes ≤ 2 ^ 64) (_hk : off + k ≤ _textBytes) :
    (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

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
theorem step_ret_ra (m : SailMachine) (s : CPU) (base : Addr) (textBytes : Nat)
    (byteAt : Nat → BitVec 8) (off : Nat)
    (hagree : RegistersAgree m s) (hboard : SailBoard base textBytes m)
    (hload : CodeLoaded base textBytes byteAt m)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hoff : off + 2 ≤ textBytes) (heven : off % 2 = 0)
    (h4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → off + 4 ≤ textBytes)
    (hw : halfAt byteAt off = 0x8082#16)
    (hra : (s.reg 1).toNat % 2 = 0) :
    ∃ m' s', stepScalar.run m = .ok (some (.Make_instruction_C (.C_JR (.Regidx 1#5)))) m' ∧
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
  exact ⟨m', s', hstep, hag', rfl, rfl, rfl, fun _ => rfl⟩

/-! ### `SailRun` Inversion & Trace Projection Helpers -/

theorem sailRun_step_inv {accesses : CPU → instruction → List DataAccess}
    {target : CPU → instruction → Option Addr}
    {d : Nat} {m m1 m' : SailMachine} {s s' : CPU}
    {ins : instruction} {evs : List Event}
    (hnret : d > 0 ∨ isRetIns ins = false)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : SailRunDepth accesses target d m s m' s' evs) :
    ∃ (s1' : CPU) (evs' : List Event),
      evs = { pc := s.pc, sp := s.reg 2, accesses := accesses s ins, target := target s ins } :: evs' ∧
      RegistersAgree m1 s1' ∧
      (m1.mem = m.mem → s1'.mem = s.mem) ∧
      SailRunDepth accesses target d m1 s1' m' s' evs' := by
  cases hrun with
  | ret hret' hstep' =>
    rw [hstep] at hstep'
    injection hstep' with hopt
    injection hopt with hins
    subst hins
    rcases hnret with h | h <;> simp_all
  | step _ hstep' hagree' hmem' htail =>
    rw [hstep] at hstep'
    injection hstep' with hopt hm1
    cases hopt
    cases hm1
    exact ⟨_, _, rfl, hagree', hmem', htail⟩

theorem sailRun_ret_inv {accesses : CPU → instruction → List DataAccess}
    {target : CPU → instruction → Option Addr}
    {m m1 m' : SailMachine} {s s' : CPU}
    {ins : instruction} {evs : List Event}
    (hret : isRetIns ins = true)
    (hstep : stepScalar.run m = .ok (some ins) m1)
    (hrun : SailRunDepth accesses target 0 m s m' s' evs) :
    m' = m1 ∧
    evs = [{ pc := s.pc, sp := s.reg 2, accesses := accesses s ins, target := target s ins }] ∧
    RegistersAgree m1 s' ∧
    (m1.mem = m.mem → s'.mem = s.mem) := by
  cases hrun with
  | ret _ hstep' hagree' hmem' =>
    rw [hstep] at hstep'
    injection hstep' with hopt hm1
    cases hopt
    cases hm1
    exact ⟨rfl, rfl, hagree', hmem'⟩
  | step hnret' hstep' =>
    rw [hstep] at hstep'
    injection hstep' with hopt
    injection hopt with hins
    subst hins
    rcases hnret' with h | h <;> simp_all

theorem registersAgree_unique {m : SailMachine} {s1 s2 : CPU}
    (h1 : RegistersAgree m s1) (h2 : RegistersAgree m s2) :
    s1.pc = s2.pc ∧ ∀ r, s1.reg r = s2.reg r := by
  refine ⟨?_, ?_⟩
  · have := h1.pc; rw [h2.pc] at this; injection this with hpc; exact hpc.symm
  · intro r
    by_cases hr0 : r = 0#5
    · subst hr0; simp [CPU.reg]
    · have g1 := h1.gprs r
      have g2 := h2.gprs r
      dsimp only [readGpr] at g1 g2
      rw [ite_eq_right (by exact hr0)] at g1 g2
      cases hg : m.regs.get? (gpr r).val with
      | none => simp [hg] at g1
      | some v =>
        simp [hg] at g1 g2
        rw [← g1, ← g2]

theorem project_no_data (e : Env) (fcpu : CPU) (sts : List CPU)
    (hsp : ∀ st ∈ sts, st.reg 2 = e.cpu.reg 2) :
    Contract.project e fcpu
      (sts.map fun st => { pc := st.pc, sp := st.reg 2, accesses := [], target := none }) =
      { status := (fcpu.reg 10).toNat, after := fcpu.mem, reads := [], writes := [],
        calls := [], effects := [], stack := 0, steps := sts.length } := by
  unfold Contract.project Contract.dataBytes Contract.calls Contract.stackUse
  have hfl : ((sts.map fun st => ({ pc := st.pc, sp := st.reg 2, accesses := [], target := none } : Event)).flatMap Event.accesses) = [] := by
    induction sts <;> simp_all
  have hcl : ((sts.map fun st => ({ pc := st.pc, sp := st.reg 2, accesses := [], target := none } : Event)).filterMap fun ev => ev.target.map e.calleeName) = [] := by
    induction sts <;> simp_all
  have hst : (((sts.map fun st => ({ pc := st.pc, sp := st.reg 2, accesses := [], target := none } : Event)).map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0) = 0 := by
    have hzeros : ∀ (l : List CPU) (acc : Nat), acc = 0 → (∀ x ∈ l, x.reg 2 = e.cpu.reg 2) →
        (((l.map fun st => ({ pc := st.pc, sp := st.reg 2, accesses := [], target := none } : Event)).map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max acc) = 0 := by
      intro l acc hacc hl
      induction l generalizing acc with
      | nil => exact hacc
      | cons x xs ih =>
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        · rw [hl x (List.mem_cons_self), BitVec.sub_self, hacc]; rfl
        · intro y hy; exact hl y (List.mem_cons_of_mem _ hy)
    exact hzeros sts 0 rfl hsp
  rw [hfl, hcl, hst]
  simp

theorem stackUse_eq_zero_of_sp (e : Env) (evs : List Event)
    (hsp : ∀ ev ∈ evs, ev.sp = e.cpu.reg 2) :
    Contract.stackUse e evs = 0 := by
  have hzeros : ∀ (l : List Event) (acc : Nat), acc = 0 → (∀ ev ∈ l, ev.sp = e.cpu.reg 2) →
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

theorem stackUse_le_of_all (e : Env) (evs : List Event) (bound : Nat)
    (hsp : ∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat ≤ bound) :
    Contract.stackUse e evs ≤ bound := by
  have hfold : ∀ (l : List Event) (acc : Nat), acc ≤ bound →
      (∀ ev ∈ l, (e.cpu.reg 2 - ev.sp).toNat ≤ bound) →
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max acc ≤ bound := by
    intro l acc hacc hl
    induction l generalizing acc with
    | nil => exact hacc
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hacc, hl x (List.mem_cons_self ..)⟩)
        (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  unfold Contract.stackUse
  exact hfold evs 0 (Nat.zero_le _) hsp

/-! ### Reusable Non-Vacuity Sail Witness (`0x80000000..0x90000000` MainMemory) -/

def testPMA : List PMA_Region :=
  [{ base := 0x80000000#64
   , size := 0x10000000#64
   , attributes :=
      { mem_type := .MainMemory
      , cacheable := true
      , coherent := true
      , executable := true
      , readable := true
      , writable := true
      , read_idempotent := true
      , write_idempotent := true
      , misaligned_exceptions := { load_store := none, vector := none, amo := .AccessFault }
      , atomic_support := .AMONone
      , reservability := .RsrvNone
      , supports_cbo_zero := true
      , supports_pte_read := true
      , supports_pte_write := true
      , misaligned_atomicity_granule_size_exp := 0
      , vector_misaligned_atomicity_granule_size_exp := 0 }
   , include_in_device_tree := true }]

def mkCodeMem (textBytes : Nat) (byteAt : Nat → BitVec 8) : Std.ExtHashMap Nat (BitVec 8) :=
  (List.range textBytes).foldl (fun acc i => acc.insert (0x80100000 + i) (byteAt i)) ∅

def mkTestSail (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU) : SailMachine :=
  { (default : SailMachine) with
    regs := (∅ : Std.ExtDHashMap Register RegisterType)
      |>.insert .pmpaddr_n (Vector.replicate 64 (0#64 : BitVec 64))
      |>.insert .pmpcfg_n (Vector.replicate 64 (0#8 : BitVec 8))
      |>.insert .cur_privilege .Machine
      |>.insert .mstatus 0#64
      |>.insert .misa (1#64 <<< 2)
      |>.insert .mseccfg 0#64
      |>.insert .htif_tohost_base none
      |>.insert .pma_regions testPMA
      |>.insert .PC cpu.pc
      |>.insert .nextPC cpu.pc
      |>.insert .x1 (cpu.reg 1) |>.insert .x2 (cpu.reg 2) |>.insert .x3 (cpu.reg 3) |>.insert .x4 (cpu.reg 4)
      |>.insert .x5 (cpu.reg 5) |>.insert .x6 (cpu.reg 6) |>.insert .x7 (cpu.reg 7) |>.insert .x8 (cpu.reg 8)
      |>.insert .x9 (cpu.reg 9) |>.insert .x10 (cpu.reg 10) |>.insert .x11 (cpu.reg 11) |>.insert .x12 (cpu.reg 12)
      |>.insert .x13 (cpu.reg 13) |>.insert .x14 (cpu.reg 14) |>.insert .x15 (cpu.reg 15) |>.insert .x16 (cpu.reg 16)
      |>.insert .x17 (cpu.reg 17) |>.insert .x18 (cpu.reg 18) |>.insert .x19 (cpu.reg 19) |>.insert .x20 (cpu.reg 20)
      |>.insert .x21 (cpu.reg 21) |>.insert .x22 (cpu.reg 22) |>.insert .x23 (cpu.reg 23) |>.insert .x24 (cpu.reg 24)
      |>.insert .x25 (cpu.reg 25) |>.insert .x26 (cpu.reg 26) |>.insert .x27 (cpu.reg 27) |>.insert .x28 (cpu.reg 28)
      |>.insert .x29 (cpu.reg 29) |>.insert .x30 (cpu.reg 30) |>.insert .x31 (cpu.reg 31)
    mem := mem }

private theorem foldl_insert_not_mem (f : Nat → BitVec 8) :
    ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)) (k : Nat),
      k ∉ l →
      (l.foldl (fun m i => m.insert (0x80100000 + i) (f i)) acc).get? (0x80100000 + k) =
        acc.get? (0x80100000 + k)
  | [], _, _, _ => rfl
  | x :: xs, acc, k, hnot => by
    have hkxs : k ∉ xs := fun h => hnot (by simp [h])
    rw [List.foldl_cons, foldl_insert_not_mem f xs _ k hkxs]
    have hne : (0x80100000 + x == 0x80100000 + k) = false :=
      decide_eq_false (by intro h; apply hnot; exact List.mem_cons.mpr (Or.inl (by omega)))
    change (acc.insert (0x80100000 + x) (f x))[0x80100000 + k]? = acc[0x80100000 + k]?
    simp [Std.ExtHashMap.getElem?_insert, hne]

private theorem foldl_insert_mem (f : Nat → BitVec 8) :
    ∀ (l : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)) (k : Nat),
      k ∈ l → l.Nodup →
      (l.foldl (fun m i => m.insert (0x80100000 + i) (f i)) acc).get? (0x80100000 + k) =
        some (f k)
  | x :: xs, acc, k, hk, hnd => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hk with rfl | hmem
    · rw [List.foldl_cons, foldl_insert_not_mem f xs _ k hnd.1]
      change (acc.insert (0x80100000 + k) (f k))[0x80100000 + k]? = some (f k)
      simp
    · rw [List.foldl_cons]
      exact foldl_insert_mem f xs _ k hmem hnd.2

theorem mkTestSail_codeLoaded (textBytes : Nat) (byteAt : Nat → BitVec 8) (cpu : CPU)
    (htext : textBytes ≤ 0x0FF00000) :
    CodeLoaded 0x80100000#64 textBytes byteAt (mkTestSail (mkCodeMem textBytes byteAt) cpu) := by
  intro i hi
  have had : (0x80100000#64 + BitVec.ofNat 64 i).toNat = 0x80100000 + i := by
    have hi64 : i < 2 ^ 64 := by omega
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
    omega
  rw [had]
  exact foldl_insert_mem byteAt (List.range textBytes) ∅ i (List.mem_range.mpr hi) List.nodup_range

private theorem testSail_pma_reg (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m') :
    m'.regs.get? .pma_regions = some testPMA := by
  rw [hsys .pma_regions ⟨by decide, by decide, rfl⟩]
  simp [mkTestSail, Std.ExtDHashMap.get?_insert]

private theorem test_pma (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m')
    (a : BitVec 64) (n : Nat) (hn : n = 2 ∨ n = 4) (hal : a.toNat % n = 0)
    (hlo : 0x80100000 ≤ a.toNat) (hhi : a.toNat + n ≤ 0x90000000) :
    (pmaCheck (.Physaddr a) n (.InstructionFetch ()) .PBMT_PMA false).run m' =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m' := by
  have htb : to_bits (l := 64) n = BitVec.ofNat 64 n := by rcases hn with rfl | rfl <;> rfl
  have hzop : ∀ x y : BitVec 64, x.toNat ≤ y.toNat → zopz0zIzJ_u x y = true := by
    intro x y hxy
    simp only [zopz0zIzJ_u, Sail.BitVec.toNatInt]
    exact decide_eq_true (Int.ofNat_le.mpr hxy)
  have hsub : range_subset a (to_bits (l := 64) n) 0x80000000#64 0x10000000#64 = true := by
    rw [htb]
    simp only [range_subset, Bool.and_eq_true]
    have ha1 : (a - 0x80000000#64).toNat = a.toNat - 0x80000000 := by bv_omega
    have ha2 : (a + BitVec.ofNat 64 n - 0x80000000#64).toNat = a.toNat + n - 0x80000000 := by
      rcases hn with rfl | rfl <;> bv_omega
    have hb : (0x80000000#64 + 0x10000000#64 - 0x80000000#64 : BitVec 64).toNat = 0x10000000 := rfl
    refine ⟨hzop _ _ (by omega), hzop _ _ (by omega), hzop _ _ (by rcases hn with rfl | rfl <;> omega)⟩
  have hmatch : matching_pma_region testPMA (.Physaddr a) n = some testPMA.head! := by
    change (if range_subset (BitVec.setWidth 64 a) (to_bits n) 0x80000000#64 0x10000000#64 = true then
      some testPMA.head! else none) = some testPMA.head!
    rw [BitVec.setWidth_eq, hsub]; rfl
  have hal_paddr : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
    change (Int.ofNat a.toNat).tmod (Int.ofNat n) = 0
    have hmod : (Int.ofNat a.toNat).tmod (Int.ofNat n) = Int.ofNat (a.toNat % n) := rfl
    rw [hmod, hal]; rfl
  have hreg := run_readRegister m' (testSail_pma_reg mem cpu m' hsys)
  simp only [pmaCheck, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, run_exceptT_lift,
    ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map, hreg,
    hmatch, override_PMA, mag_pma_check, is_mag_applicable_access,
    hal_paddr, Bool.true_or, ↓reduceIte, run_pure]
  rfl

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

private theorem test_pmp (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m')
    (a : BitVec 64) (n : Nat) :
    (pmpCheck (.Physaddr a) n (.InstructionFetch ()) .Machine).run m' =
      .ok none m' := by
  have hr1 : m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)) := by
    rw [hsys .pmpcfg_n ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  have hr2 : m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)) := by
    rw [hsys .pmpaddr_n ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  have hread : ∀ i : Nat, i < 64 →
      (pmpReadAddrReg i).run m' = .ok (0#64 : BitVec 64) m' := by
    intro i hi
    have hidx1 : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by simp [hi]
    have hidx2 : (Vector.replicate 64 (0#64 : BitVec 64))[i]! = 0#64 := by simp [hi]
    have hacc : Sail.BitVec.access (_get_Pmpcfg_ent_A 0#8) 1 = 0#1 := rfl
    have hgr : (sys_pmp_grain ≥b 1) = false := by decide
    simp only [pmpReadAddrReg, run_bind, run_readRegister m' hr1, hidx1,
      run_pure, run_readRegister m' hr2, hidx2, hacc, hgr, Bool.false_eq_true, ↓reduceIte]
  rw [pmpCheck]
  have hsysC : (sys_pmp_count == 0) = false := by decide
  rw [hsysC]; dsimp only [beq_iff_eq]
  simp only [SailME.run, PreSail.PreSailME.run, Bool.false_eq_true, ↓reduceIte,
    ExceptT.run_bind, run_bind]
  rw [intRange_forIn_0_15 (sys_pmp_count - 1) (by decide)]
  · simp only [ExceptT.run_pure]
    rfl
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
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]
    · have hb : (i>b0) = false := decide_eq_false hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte, liftM, lift_sail, run_exceptT_lift,
        ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map,
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]

private theorem test_mmio (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m')
    (a : BitVec 64) (n : Nat) (hlo : 0x80100000 ≤ a.toNat) :
    (within_mmio_readable (.Physaddr a) n).run m' = .ok false m' := by
  have hhtif : m'.regs.get? .htif_tohost_base = some none := by
    rw [hsys .htif_tohost_base ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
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

theorem mkTestSail_board (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (textBytes : Nat) (htext : textBytes ≤ 0x0FF00000) :
    SailBoard 0x80100000#64 textBytes (mkTestSail mem cpu) := by
  refine ⟨by decide, by change 0x80100000 + textBytes ≤ 2 ^ 64; omega, ?_, ?_⟩
  · refine ⟨?_, ⟨0#64, ?_, rfl⟩, ⟨1#64 <<< 2, ?_, rfl⟩, ?_⟩
    · simp [mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [mkTestSail, Std.ExtDHashMap.get?_insert]
    · simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro m' hsys _ off n hn hal hoff
    have had : (0x80100000#64 + BitVec.ofNat 64 off).toNat = 0x80100000 + off := by
      have hoff64 : off < 2 ^ 64 := by omega
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff64]
      omega
    have hmod : (0x80100000#64 + BitVec.ofNat 64 off).toNat % n = 0 := by
      rw [had]
      rcases hn with rfl | rfl <;> omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · exact test_pma mem cpu m' hsys _ n hn hmod (by omega) (by omega)
    · exact test_pmp mem cpu m' hsys _ n
    · exact test_mmio mem cpu m' hsys _ n (by omega)

theorem mkTestSail_agree (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU) :
    RegistersAgree (mkTestSail mem cpu) cpu := by
  refine ⟨?_, ?_⟩
  · simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  · intro r
    refine forall_reg (P := fun r => readGpr (mkTestSail mem cpu) r = some (cpu.reg r)) ?_ r
    intro n hn
    match n with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
      simp [readGpr, gpr, mkTestSail, Std.ExtDHashMap.get?_insert]; rfl
    | n + 32 => omega

end Lantern.Proofs.RISCV64.Helpers
end
