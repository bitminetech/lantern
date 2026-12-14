import LanternReference.IsEligibleForPartialWithdrawals
import LanternModels.ARM64.lantern_is_eligible_for_partial_withdrawalsImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_is_eligible_for_partial_withdrawals` (`fork` object, 13 words / 52 bytes,
presets `mainnet` and `minimal`, forks `electra`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_is_eligible_for_partial_withdrawals

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_is_eligible_for_partial_withdrawals
open Lantern.Reference
open Lantern.Reference.IsEligibleForPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IsEligibleForPartialWithdrawals.spec

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 112#64)
private def i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 80#64)
private def i2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 1#5) 0#64)
private def i3 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 6#5) 0x4000#16 0
private def i4 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 6#5) 0x7359#16 16
private def i5 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 6#5) 0x7#16 32
private def i6 : Arm64.Instr := .addSubImm .W64 .ADDS .xzr (.gpr 3#5) 1#12 false
private def i7 : Arm64.Instr := .condCompareReg .W64 true (.gpr 4#5) (.gpr 6#5) 0#4 .EQ
private def i8 : Arm64.Instr := .condCompareReg .W64 true (.gpr 5#5) (.gpr 6#5) 0#4 .CS
private def i9 : Arm64.Instr := .condSelect .W64 .CSINC (.gpr 7#5) .xzr .xzr .LS
private def i10 : Arm64.Instr := .str .X64 (.gpr 7#5) (.Offset (.gpr 2#5) 0#64)
private def i11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i12 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec9 : Arm64.decode words0[9] = some i9 := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop := HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 13

private theorem words0_size : words0.size = 13 := by decide

private theorem fetchAt (e : Env) (mem : Arm64.Memory) (idx : Fin 13)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : e.prog.CodeLoaded mem) :
    e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx.val)) =
      some (match idx.val with
        | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4 | 5 => i5
        | 6 => i6 | 7 => i7 | 8 => i8 | 9 => i9 | 10 => i10 | 11 => i11 | _ => i12) := by
  rw [hProg] at hLoad ⊢
  rw [fetch_word_at e.base words0 mem hLoad ⟨idx.val, by rw [words0_size]; exact idx.isLt⟩]
  rcases idx with ⟨v, hv⟩
  match v with
  | 0 => exact dec0 | 1 => exact dec1 | 2 => exact dec2 | 3 => exact dec3
  | 4 => exact dec4 | 5 => exact dec5 | 6 => exact dec6 | 7 => exact dec7
  | 8 => exact dec8 | 9 => exact dec9 | 10 => exact dec10 | 11 => exact dec11
  | 12 => exact dec12 | _ + 13 => omega

private theorem addWithCarry64_inc_z (x : BitVec 64) :
    (AddWithCarry64 x 1#64 false).2.z = decide (x.toNat = 2 ^ 64 - 1) := by
  have hres := addWithCarry64_false_res x 1#64
  simp only [AddWithCarry64] at hres ⊢
  rw [hres]
  cases hbeq : (x + 1#64 == 0#64)
  · simp only [beq_eq_false_iff_ne] at hbeq
    symm; rw [decide_eq_false_iff_not]
    intro h
    apply hbeq
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h]
  · simp only [beq_iff_eq] at hbeq
    have htn := congrArg BitVec.toNat hbeq
    have hx := x.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    symm; rw [decide_eq_true_eq]; omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, hSum]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

private theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = decide (x.toNat = y.toNat) := by
  simp only [AddWithCarry64, ite_true]
  have hNot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by simp [BitVec.toNat_not]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hSum : (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).toNat = 2 ^ 64 - y.toNat + x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [hNot, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hTr : ∀ v : BitVec 64, (v == 0#64) = decide (v.toNat = 0) := fun v => by
    cases hv : v == 0#64
    · simp only [beq_eq_false_iff_ne] at hv
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      intro h; exact hv (BitVec.eq_of_toNat_eq (by simpa using h))
    · simp only [beq_iff_eq] at hv; subst hv; decide
  simp only [BitVec.zeroExtend] at hSum
  rw [hTr]; simp only [BitVec.truncate, BitVec.toNat_setWidth, hSum]
  by_cases heq : x.toNat = y.toNat
  · have hy2 : y.toNat ≤ 2 ^ 64 := by omega
    simp [heq, hy2]
  · simp [heq]; omega

private theorem step_ccmp_reg (prog : Arm64.Program) (s : Arm64.State)
    (rn rm : BitVec 5) (cond : CondCode) :
    prog.evalInst (.condCompareReg .W64 true (.gpr rn) (.gpr rm) 0#4 cond) s =
      { s with
        pstate := if ConditionHolds cond s.pstate
          then (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2
          else PState.ofBits4 0#4,
        pc := s.pc + 4#64 } := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execCondCompare, evalAddSub,
    Arm64.State.readReg, Arm64.State.setPState, Arm64.State.advancePC]
  split <;> rfl

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem holdsU64_write64 (mem : Arm64.Memory) (a : Nat) (hfit : Fits a 8) (b : Bool) :
    HoldsU64 (mem.write64 (addr a) (if b then 1#64 else 0#64)).read8 a (if b then 1 else 0) := by
  refine ⟨by cases b <;> decide, ?_⟩
  have hle := readLE_write64 mem a (if b then 1#64 else 0#64) hfit
  cases b <;> simpa [u64At] using hle

private theorem dwalk_last_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {s s' : Arm64.State} {i : Arm64.Instr}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (isret : isReturn i = true) (hs' : s' = prog.evalInst i s) (alive : s'.status = .Running) :
    DWalk prog mkEv 0 s s' [mkEv i s] := by
  subst hs'; exact .last running fetched isret alive

private theorem dwalk_step_eq (prog : Arm64.Program) (mkEv : Arm64.Instr → Arm64.State → Event)
    {d : Nat} {s s1 t : Arm64.State} {i : Arm64.Instr} {evs : List Event}
    (running : s.status = .Running) (fetched : prog.fetchMem s.mem s.pc = some i)
    (inner : ¬(isReturn i = true ∧ d = 0)) (hs1 : s1 = prog.evalInst i s)
    (rest : DWalk prog mkEv (depthAfter i d) s1 t evs) :
    DWalk prog mkEv d s t (mkEv i s :: evs) := by
  subst hs1; exact .step running fetched inner rest

private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.length = 13 ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      HoldsU64 f.mem.read8 a.out (if eligibleBool m a then 1 else 0) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      (project e f evs).reads =
        (([addr (a.validator + 112), addr (a.validator + 80), addr a.balance].flatMap
          fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
            fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun p => !decide (stack e p) && !decide (image e p)) ∧
      (project e f evs).calls = [] := by
  rcases hEnt with ⟨_, _, hVFits, _, hBFits, _, hOFits, _, _⟩
  rcases hFix with ⟨hProg, hText, hMkEv, hOff⟩
  have hLoad0 : e.prog.CodeLoaded e.state.mem := hAdm.loaded
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hAdm.pc, hOff]
  have hX0 : e.state.readReg64 (argReg 0) = addr a.validator :=
    hAdm.argRegs 0 (by simp [argsList])
  have hX1 : e.state.readReg64 (argReg 1) = addr a.balance :=
    hAdm.argRegs 1 (by simp [argsList])
  have hX2 : e.state.readReg64 (argReg 2) = addr a.out :=
    hAdm.argRegs 2 (by simp [argsList])
  have hExitRead : ∀ j < 8, spec.readable m a (addr (a.validator + 112) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 112) (by omega) hj)
  have hEffRead : ∀ j < 8, spec.readable m a (addr (a.validator + 80) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 80) (by omega) hj)
  have hBalRead : ∀ j < 8, spec.readable m a (addr a.balance + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hBFits (off := 0) (by omega) hj)
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hCanR_exit : e.state.mem.canRead (addr (a.validator + 112)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 112)) fun j hj => hAdm.readPerm _ (hExitRead j hj)
  have hCanR_eff : e.state.mem.canRead (addr (a.validator + 80)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.validator + 80)) fun j hj => hAdm.readPerm _ (hEffRead j hj)
  have hCanR_bal : e.state.mem.canRead (addr a.balance) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.balance) fun j hj => hAdm.readPerm _ (hBalRead j hj)
  have hCanW_out : e.state.mem.canWrite (addr a.out) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr a.out) fun j hj => (hAdm.writePerm _ (hOutWrite j hj)).2
  have h112 : addr a.validator + 112#64 = addr (a.validator + 112) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have h80 : addr a.validator + 80#64 = addr (a.validator + 80) := by
    apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  let exitVal := e.state.mem.read64 (addr (a.validator + 112))
  let effVal := e.state.mem.read64 (addr (a.validator + 80))
  let balVal := e.state.mem.read64 (addr a.balance)
  -- Step 0: ldr x3, [x0, #112]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0]; exact fetchAt e e.state.mem 0 hProg hLoad0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have s1_eq : s1 = { e.state with regs := e.state.regs.write 3#5 exitVal, pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hX0' : e.state.regs.read 0#5 = addr a.validator := by
      simpa [argReg, Arm64.State.readReg64] using hX0
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Arm64.State.readReg64, beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false,
      hX0', h112, MemWidth.bytes, hCanR_exit, Bool.not_true, Bool.false_eq_true,
      show (3#5 == 31#5) = false from rfl,
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 1: ldr x4, [x0, #80]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [s1_eq]; exact fetchAt e e.state.mem 1 hProg hLoad0
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s1_x0 : s1.readReg64 (.gpr 0#5) = addr a.validator := by
    rw [s1_eq]; simp [Arm64.State.readReg64, regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    exact hX0
  have s2_eq : s2 = { s1 with regs := s1.regs.write 4#5 effVal, pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hX0' : s1.regs.read 0#5 = addr a.validator := by
      simpa [Arm64.State.readReg64] using s1_x0
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Arm64.State.readReg64, beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false,
      hX0', h80, MemWidth.bytes, hCanR_eff, Bool.not_true, Bool.false_eq_true,
      show (4#5 == 31#5) = false from rfl,
      show s1.mem = e.state.mem by rw [s1_eq],
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 2: ldr x5, [x1]
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [s2_eq, s1_eq]; exact fetchAt e e.state.mem 2 hProg hLoad0
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have s2_x1 : s2.readReg64 (.gpr 1#5) = addr a.balance := by
    rw [s2_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 4#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]
    exact hX1
  have s3_eq : s3 = { s2 with regs := s2.regs.write 5#5 balVal, pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have hX1' : s2.regs.read 1#5 = addr a.balance := by
      simpa [Arm64.State.readReg64] using s2_x1
    simp only [i2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Arm64.State.readReg64, beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false,
      hX1', BitVec.add_zero, MemWidth.bytes, hCanR_bal, Bool.not_true, Bool.false_eq_true,
      show (5#5 == 31#5) = false from rfl,
      show s2.mem = e.state.mem by rw [s2_eq, s1_eq],
      Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq]]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 3: movz x6, #0x4000
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 3 hProg hLoad0
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have s4_eq : s4 = { s3 with regs := s3.regs.write 6#5 0x4000#64, pc := e.base + BitVec.ofNat 64 (4 * 4) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i3, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq]]
    rw [show (BitVec.zeroExtend 64 0x4000#16) <<< 0 = 0x4000#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 4: movk x6, #0x7359, lsl #16
  have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 4 hProg hLoad0
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have s5_eq : s5 = { s4 with regs := s4.regs.write 6#5 0x73594000#64, pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have s4_x6 : s4.readReg64 (.gpr 6#5) = 0x4000#64 := by
      rw [s4_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ _ _
    simp only [i4, execMoveWide, Arm64.State.readReg, s4_x6, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq]]
    rw [show ((0x4000#64 : BitVec 64) &&& ~~~((0xffff#64 : BitVec 64) <<< 16)) |||
        ((BitVec.zeroExtend 64 0x7359#16) <<< 16) = 0x73594000#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 5: movk x6, #0x7, lsl #32
  have f5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 5 hProg hLoad0
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have s6_eq : s6 = { s5 with regs := s5.regs.write 6#5 32000000000#64, pc := e.base + BitVec.ofNat 64 (4 * 6) } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    have s5_x6 : s5.readReg64 (.gpr 6#5) = 0x73594000#64 := by
      rw [s5_eq, Arm64.State.readReg64]
      simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ _ _
    simp only [i5, execMoveWide, Arm64.State.readReg, s5_x6, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq]]
    rw [show ((0x73594000#64 : BitVec 64) &&& ~~~((0xffff#64 : BitVec 64) <<< 32)) |||
        ((BitVec.zeroExtend 64 0x7#16) <<< 32) = 32000000000#64 by decide]
    congr 1; rw [BitVec.add_assoc]; rfl
  -- Step 6: cmn x3, #1 (ADDS xzr, x3, #1)
  have f6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 6 hProg hLoad0
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have s6_x3 : s6.readReg64 (.gpr 3#5) = exitVal := by
    rw [s6_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 6#5), s5_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 6#5), s4_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 6#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5), s1_eq,
      regFile_read_write_same]
  have s7_eq : s7 = { s6 with
      pstate := (AddWithCarry64 exitVal 1#64 false).2,
      pc := e.base + BitVec.ofNat 64 (4 * 7) } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i6, execAddSubImm, Bool.false_eq_true, ↓reduceIte, Arm64.State.readReg, s6_x3,
      evalAddSub, BitVec.zeroExtend, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC,
      show (BitVec.setWidth 64 1#12 : BitVec 64) = 1#64 by decide]
    rw [show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq], BitVec.add_assoc]; rfl
  -- Step 7: ccmp x4, x6, #0, eq
  have f7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 7 hProg hLoad0
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have s7_x4 : s7.readReg64 (.gpr 4#5) = effVal := by
    rw [s7_eq, s6_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5), s5_eq,
      regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5), s4_eq,
      regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s2_eq,
      regFile_read_write_same]
  have s7_x6 : s7.readReg64 (.gpr 6#5) = 32000000000#64 := by
    rw [s7_eq, s6_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  let ps8 : PState :=
    if exitVal.toNat = 2 ^ 64 - 1 then (AddWithCarry64 effVal (~~~32000000000#64) true).2
    else PState.ofBits4 0#4
  have s8_eq : s8 = { s7 with pstate := ps8, pc := e.base + BitVec.ofNat 64 (4 * 8) } := by
    rw [hs8, i7, step_ccmp_reg]
    have hCond : ConditionHolds .EQ s7.pstate = decide (exitVal.toNat = 2 ^ 64 - 1) := by
      rw [s7_eq]; simp only [ConditionHolds]; exact addWithCarry64_inc_z exitVal
    rw [hCond, s7_x4, s7_x6, show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq]]
    have hpc8 : e.base + BitVec.ofNat 64 (4 * 7) + 4#64 = e.base + BitVec.ofNat 64 (4 * 8) := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc8]
    by_cases he : exitVal.toNat = 2 ^ 64 - 1
    · simp only [ps8, he, decide_true, ite_true]
    · simp only [ps8, he, decide_false, Bool.false_eq_true, ite_false]
  -- Step 8: ccmp x5, x6, #0, hs (.CS)
  have f8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 8 hProg hLoad0
  obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have s8_x5 : s8.readReg64 (.gpr 5#5) = balVal := by
    rw [s8_eq, s7_eq, s6_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5), s5_eq,
      regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5), s4_eq,
      regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5), s3_eq,
      regFile_read_write_same]
  have s8_x6 : s8.readReg64 (.gpr 6#5) = 32000000000#64 := by
    rw [s8_eq]; exact s7_x6
  have hexit_eq : exitVal.toNat = u64At m (a.validator + 112) :=
    read64_toNat_eq_u64At e.state.mem m hAdm.memory (a.validator + 112)
  have heff_eq : effVal.toNat = u64At m (a.validator + 80) :=
    read64_toNat_eq_u64At e.state.mem m hAdm.memory (a.validator + 80)
  have hbal_eq : balVal.toNat = u64At m a.balance :=
    read64_toNat_eq_u64At e.state.mem m hAdm.memory a.balance
  have h32b : (32000000000#64 : BitVec 64).toNat = 32000000000 := by decide
  have hCondCS : ConditionHolds .CS ps8 =
      (decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) &&
        decide (32000000000 ≤ u64At m (a.validator + 80))) := by
    by_cases he : u64At m (a.validator + 112) = 2 ^ 64 - 1
    · have he' : exitVal.toNat = 2 ^ 64 - 1 := by rw [hexit_eq]; exact he
      simp only [ps8, he', ite_true, he, decide_true, Bool.true_and,
        ConditionHolds, addWithCarry64_sub_c, heff_eq, h32b]
    · have he' : ¬(exitVal.toNat = 2 ^ 64 - 1) := by rw [hexit_eq]; exact he
      simp only [ps8, he', ite_false, he, decide_false, Bool.false_and]
      decide
  let ps9 : PState :=
    if (decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) &&
        decide (32000000000 ≤ u64At m (a.validator + 80))) = true
    then (AddWithCarry64 balVal (~~~32000000000#64) true).2
    else PState.ofBits4 0#4
  have s9_eq : s9 = { s8 with pstate := ps9, pc := e.base + BitVec.ofNat 64 (4 * 9) } := by
    rw [hs9, i8, step_ccmp_reg]
    have hps8 : s8.pstate = ps8 := by rw [s8_eq]
    rw [hps8, hCondCS, s8_x5, s8_x6, show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq]]
    have hpc9 : e.base + BitVec.ofNat 64 (4 * 8) + 4#64 = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc9]
  -- Step 9: cset x7, hi (CSINC x7, xzr, xzr, .LS)
  have f9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [s9_eq, s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]; exact fetchAt e e.state.mem 9 hProg hLoad0
  obtain ⟨s10, hs10⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  let resBit : BitVec 64 := if eligibleBool m a then 1#64 else 0#64
  have hHoldLS : ConditionHolds .LS ps9 = !(eligibleBool m a) := by
    rw [eligibleBool_eq]
    by_cases h12 : (decide (u64At m (a.validator + 112) = 2 ^ 64 - 1) &&
        decide (32000000000 ≤ u64At m (a.validator + 80))) = true
    · simp only [ps9, h12, ite_true, ConditionHolds, addWithCarry64_sub_c, addWithCarry64_sub_z,
        hbal_eq, h32b, Bool.true_and]
      by_cases hlt : 32000000000 < u64At m a.balance
      · have hle : 32000000000 ≤ u64At m a.balance := by omega
        have hne : u64At m a.balance ≠ 32000000000 := by omega
        simp [hlt, hle, hne]
      · have heq_or_lt : ¬(32000000000 ≤ u64At m a.balance) ∨ u64At m a.balance = 32000000000 := by omega
        rcases heq_or_lt with hnot | heq
        · simp [hlt, hnot]
        · simp [heq]
    · simp only [ps9, h12, Bool.false_eq_true, ite_false, Bool.false_and, Bool.not_false]
      decide
  have s10_eq : s10 = { s9 with regs := s9.regs.write 7#5 resBit, pc := e.base + BitVec.ofNat 64 (4 * 10) } := by
    rw [hs10]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i9, execCondSelect, show s9.pstate = ps9 by rw [s9_eq], hHoldLS,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s9.pc = e.base + BitVec.ofNat 64 (4 * 9) by rw [s9_eq]]
    cases hEl : eligibleBool m a
    · simp [resBit, hEl, BitVec.add_assoc]
    · simp [resBit, hEl, BitVec.add_assoc]
  -- Step 10: str x7, [x2]
  have f10 : e.prog.fetchMem s10.mem s10.pc = some i10 := by
    rw [s10_eq, s9_eq, s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    exact fetchAt e e.state.mem 10 hProg hLoad0
  obtain ⟨s11, hs11⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have s10_x2 : s10.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s10_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 7#5), s9_eq, s8_eq, s7_eq, s6_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 6#5), s5_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 6#5), s4_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 6#5), s3_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5), s2_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5), s1_eq,
      regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
    exact hX2
  have s10_x7 : s10.readReg64 (.gpr 7#5) = resBit := by
    rw [s10_eq, Arm64.State.readReg64]; simp only [beq_iff_eq, show (7#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]
  have hMem10 : s10.mem = e.state.mem := by
    rw [s10_eq, s9_eq, s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
  have s11_eq : s11 = { s10 with
      mem := e.state.mem.write64 (addr a.out) resBit,
      pc := e.base + BitVec.ofNat 64 (4 * 11) } := by
    rw [hs11]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i10, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      s10_x2, s10_x7, hMem10, MemWidth.bytes, BitVec.add_zero, hCanW_out, Bool.not_true,
      Bool.false_eq_true, ite_false, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC]
    rw [show s10.pc = e.base + BitVec.ofNat 64 (4 * 10) by rw [s10_eq], BitVec.add_assoc]; rfl
  have hLoad11 : e.prog.CodeLoaded s11.mem := by
    rw [s11_eq, hProg]
    have hl0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := by
      rw [← hProg]; exact hLoad0
    rw [Arm64.Program.CodeLoaded] at hl0 ⊢
    dsimp only
    refine ⟨hl0.1, hl0.2.1, fun i hi => ?_⟩
    have hc := hl0.2.2 i hi
    have hNotW : ¬spec.writable m a (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hAdm.dataApart _ hw
      change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
      have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 52 := by
        rw [ofWords_code_length, Array.length_toList, words0_size]
      have hlt : i < 52 := by rw [hcl] at hi; exact hi
      have hfit : e.base.toNat + 52 ≤ 2 ^ 64 := by rw [← hcl, ← hb]; exact hl0.2.1
      simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
      omega
    have hOutW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := hNotW
    have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hb0] at hc ⊢
    exact ⟨by rw [read8_write64_outside _ _ hOFits _ _ hOutW]; exact hc.1,
      by rw [perm_write64]; exact hc.2.1,
      isLazyFree_write64_false _ _ _ _ hc.2.2⟩
  -- Step 11: movz x0, #0
  have f11 : e.prog.fetchMem s11.mem s11.pc = some i11 := by
    rw [show s11.pc = e.base + BitVec.ofNat 64 (4 * 11) by rw [s11_eq]]
    exact fetchAt e s11.mem 11 hProg hLoad11
  obtain ⟨s12, hs12⟩ : ∃ s12, s12 = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hmovz11 : e.prog.evalInst i11 s11 =
      { s11 with regs := s11.regs.write 0#5 0#64, pc := s11.pc + 4#64 } := by
    dsimp only [i11, Arm64.Program.evalInst, execInstWithSvc, execMoveWide,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC]
    rfl
  have s12_eq : s12 = { s11 with regs := s11.regs.write 0#5 0#64, pc := e.base + BitVec.ofNat 64 (4 * 12) } := by
    rw [hs12, hmovz11, show s11.pc = e.base + BitVec.ofNat 64 (4 * 11) by rw [s11_eq], BitVec.add_assoc]
    rfl
  -- Step 12: ret x30
  have f12 : e.prog.fetchMem s12.mem s12.pc = some i12 := by
    rw [show s12.pc = e.base + BitVec.ofNat 64 (4 * 12) by rw [s12_eq], show s12.mem = s11.mem by rw [s12_eq]]
    exact fetchAt e s11.mem 12 hProg hLoad11
  obtain ⟨s13, hs13⟩ : ∃ s13, s13 = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hRegStep : ∀ (r : BitVec 5), r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 31#5 →
      s12.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    intro r h0 h3 h4 h5 h6 h7 h31
    have h1s : s1.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      rw [s1_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h3
    have h2s : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by
      rw [s2_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h4
    have h3s : s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := by
      rw [s3_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h5
    have h4s : s4.readReg64 (.gpr r) = s3.readReg64 (.gpr r) := by
      rw [s4_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h6
    have h5s : s5.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
      rw [s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h6
    have h6s : s6.readReg64 (.gpr r) = s5.readReg64 (.gpr r) := by
      rw [s6_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h6
    have h7s : s7.readReg64 (.gpr r) = s6.readReg64 (.gpr r) := by rw [s7_eq]; rfl
    have h8s : s8.readReg64 (.gpr r) = s7.readReg64 (.gpr r) := by rw [s8_eq]; rfl
    have h9s : s9.readReg64 (.gpr r) = s8.readReg64 (.gpr r) := by rw [s9_eq]; rfl
    have h10s : s10.readReg64 (.gpr r) = s9.readReg64 (.gpr r) := by
      rw [s10_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h7
    have h11s : s11.readReg64 (.gpr r) = s10.readReg64 (.gpr r) := by rw [s11_eq]; rfl
    have h12s : s12.readReg64 (.gpr r) = s11.readReg64 (.gpr r) := by
      rw [s12_eq, Arm64.State.readReg64, Arm64.State.readReg64]
      simp only [beq_iff_eq, h31, ite_false]; exact regFile_read_write_ne _ _ h0
    exact h12s.trans (h11s.trans (h10s.trans (h9s.trans (h8s.trans (h7s.trans
      (h6s.trans (h5s.trans (h4s.trans (h3s.trans (h2s.trans h1s))))))))))
  have s12_lr : s12.readReg64 (.gpr 30#5) = ret e := by
    rw [ret, show argReg 30 = .gpr 30#5 from rfl]
    exact hRegStep 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s13_eq : s13 = { s12 with pc := ret e } := by
    rw [hs13]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i12, s12_lr, Arm64.State.setPC]
  -- Status & SP preservation
  have hRun0 : e.state.status = .Running := hAdm.running
  have hRun1 : s1.status = .Running := by rw [s1_eq]; exact hRun0
  have hRun2 : s2.status = .Running := by rw [s2_eq]; exact hRun1
  have hRun3 : s3.status = .Running := by rw [s3_eq]; exact hRun2
  have hRun4 : s4.status = .Running := by rw [s4_eq]; exact hRun3
  have hRun5 : s5.status = .Running := by rw [s5_eq]; exact hRun4
  have hRun6 : s6.status = .Running := by rw [s6_eq]; exact hRun5
  have hRun7 : s7.status = .Running := by rw [s7_eq]; exact hRun6
  have hRun8 : s8.status = .Running := by rw [s8_eq]; exact hRun7
  have hRun9 : s9.status = .Running := by rw [s9_eq]; exact hRun8
  have hRun10 : s10.status = .Running := by rw [s10_eq]; exact hRun9
  have hRun11 : s11.status = .Running := by rw [s11_eq]; exact hRun10
  have hRun12 : s12.status = .Running := by rw [s12_eq]; exact hRun11
  have hRun13 : s13.status = .Running := by rw [s13_eq]; exact hRun12
  have hSp1 : s1.sp = e.state.sp := by rw [s1_eq]
  have hSp2 : s2.sp = e.state.sp := by rw [s2_eq, hSp1]
  have hSp3 : s3.sp = e.state.sp := by rw [s3_eq, hSp2]
  have hSp4 : s4.sp = e.state.sp := by rw [s4_eq, hSp3]
  have hSp5 : s5.sp = e.state.sp := by rw [s5_eq, hSp4]
  have hSp6 : s6.sp = e.state.sp := by rw [s6_eq, hSp5]
  have hSp7 : s7.sp = e.state.sp := by rw [s7_eq, hSp6]
  have hSp8 : s8.sp = e.state.sp := by rw [s8_eq, hSp7]
  have hSp9 : s9.sp = e.state.sp := by rw [s9_eq, hSp8]
  have hSp10 : s10.sp = e.state.sp := by rw [s10_eq, hSp9]
  have hSp11 : s11.sp = e.state.sp := by rw [s11_eq, hSp10]
  have hSp12 : s12.sp = e.state.sp := by rw [s12_eq, hSp11]
  have hSp13 : s13.sp = e.state.sp := by rw [s13_eq, hSp12]
  let evs : List Event :=
    [mkEv i0 e.state, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4, mkEv i5 s5,
     mkEv i6 s6, mkEv i7 s7, mkEv i8 s8, mkEv i9 s9, mkEv i10 s10, mkEv i11 s11, mkEv i12 s12]
  have hWalk : DWalk e.prog e.mkEvent 0 e.state s13 evs := by
    rw [hMkEv]
    exact
      dwalk_step_eq e.prog mkEv hRun0 f0 (by simp [i0, isReturn]) hs1
      (dwalk_step_eq e.prog mkEv hRun1 f1 (by simp [i1, isReturn]) hs2
      (dwalk_step_eq e.prog mkEv hRun2 f2 (by simp [i2, isReturn]) hs3
      (dwalk_step_eq e.prog mkEv hRun3 f3 (by simp [i3, isReturn]) hs4
      (dwalk_step_eq e.prog mkEv hRun4 f4 (by simp [i4, isReturn]) hs5
      (dwalk_step_eq e.prog mkEv hRun5 f5 (by simp [i5, isReturn]) hs6
      (dwalk_step_eq e.prog mkEv hRun6 f6 (by simp [i6, isReturn]) hs7
      (dwalk_step_eq e.prog mkEv hRun7 f7 (by simp [i7, isReturn]) hs8
      (dwalk_step_eq e.prog mkEv hRun8 f8 (by simp [i8, isReturn]) hs9
      (dwalk_step_eq e.prog mkEv hRun9 f9 (by simp [i9, isReturn]) hs10
      (dwalk_step_eq e.prog mkEv hRun10 f10 (by simp [i10, isReturn]) hs11
      (dwalk_step_eq e.prog mkEv hRun11 f11 (by simp [i11, isReturn]) hs12
      (dwalk_last_eq e.prog mkEv hRun12 f12 rfl hs13 hRun13))))))))))))
  have hRet : Returned e s13 := by
    refine ⟨by rw [s13_eq], hSp13, ?_, ?_⟩
    · intro k hk1 hk2
      rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [s13_eq, argReg]
        exact hRegStep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [s13_eq, show argReg 18 = .gpr 18#5 from rfl]
      exact hRegStep 18#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hX0_f : (s13.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [s13_eq, s12_eq, argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_same]; rfl
  have hMem13 : s13.mem = e.state.mem.write64 (addr a.out) resBit := by
    rw [s13_eq, s12_eq, s11_eq]
  have hUnch : ∀ p, ¬spec.writable m a p → s13.mem.read8 p = m p := by
    intro p hnw
    rw [hMem13, read8_write64_outside _ _ hOFits _ _ hnw, hAdm.memory p]
  have hOut : HoldsU64 s13.mem.read8 a.out (if eligibleBool m a then 1 else 0) := by
    rw [hMem13]
    exact holdsU64_write64 e.state.mem a.out hOFits (eligibleBool m a)
  refine ⟨evs, s13, hWalk, by simp [evs], hX0_f, hRet, hUnch, hOut, ?_, ?_, ?_, ?_, ?_⟩
  · intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mkEv, hSp1, hSp2, hSp3, hSp4, hSp5, hSp6, hSp7, hSp8, hSp9, hSp10, hSp11, hSp12]
  · intro ev hev acc hacc p hp
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [mkEv, dataAccesses, evalAddrMode, i0, show e.state.readReg64 (.gpr 0#5) = addr a.validator from hX0,
        h112, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hExitRead j hj)
    · simp only [mkEv, dataAccesses, evalAddrMode, i1, s1_x0, h80, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hEffRead j hj)
    · simp only [mkEv, dataAccesses, evalAddrMode, i2, s2_x1, BitVec.add_zero, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hBalRead j hj)
    · simp [mkEv, dataAccesses, i3] at hacc
    · simp [mkEv, dataAccesses, i4] at hacc
    · simp [mkEv, dataAccesses, i5] at hacc
    · simp [mkEv, dataAccesses, i6] at hacc
    · simp [mkEv, dataAccesses, i7] at hacc
    · simp [mkEv, dataAccesses, i8] at hacc
    · simp [mkEv, dataAccesses, i9] at hacc
    · simp only [mkEv, dataAccesses, evalAddrMode, i10, s10_x2, BitVec.add_zero, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, MemWidth.bytes, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      exact Or.inr (hOutWrite j hj)
    · simp [mkEv, dataAccesses, i11] at hacc
    · simp [mkEv, dataAccesses, i12] at hacc
  · simp [project, dataBytes, evs, mkEv, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
      show e.state.readReg64 (.gpr 0#5) = addr a.validator from hX0,
      s1_x0, s2_x1, s10_x2, h112, h80, DataAccess.addresses, MemWidth.bytes]
  · simp [project, dataBytes, evs, mkEv, dataAccesses, evalAddrMode,
      i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12,
      show e.state.readReg64 (.gpr 0#5) = addr a.validator from hX0,
      s1_x0, s2_x1, s10_x2, h112, h80, DataAccess.addresses, MemWidth.bytes]
  · simp [project, calls, evs, mkEv, callTarget]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm⟩
  obtain ⟨evs, f, hWalk, hLen, hX0, hRet, hUnch, hOut, hStk, hAcc, _, _, hCalls⟩ :=
    exec_summary e m a hEnt hFix hAdm
  refine ⟨⟨f, project e f evs, evs, hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hWalk hWalk'
  subst hProj'
  refine ⟨⟨⟨hX0, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet⟩
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hW
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hRead : acc.write = false := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hR
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hRead] at hR; exact Or.inl hR
  · intro p hw _ _; exact hUnch p hw
  · intro hne; exact absurd hX0 hne
  · intro hne; exact absurd hX0 hne
  · intro c hc; rw [hCalls] at hc; cases hc
  · change stackUse e evs ≤ 0
    rw [stackUse_eq_zero_of_sp e evs hStk]; exact Nat.le_refl 0
  · change evs.length ≤ 13; omega

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hFix₁, hAdm₁⟩ ⟨hFix₂, hAdm₂⟩
    hPub _ ⟨evs₁, hw₁, hproj₁⟩ ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨evs₁', f₁', hw₁', hLen₁, _, _, _, _, _, _, hRd₁, hWr₁, hCl₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hFix₁ hAdm₁
  obtain ⟨evs₂', f₂', hw₂', hLen₂, _, _, _, _, _, _, hRd₂, hWr₂, hCl₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hFix₂ hAdm₂
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hw₁'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hw₂'
  subst hproj₁; subst hproj₂
  change Lantern.Proofs.ARM64.Contract.Env at e₁ e₂
  rcases hPub with ⟨hBase, hText, _, hStkB, _, hSp, _⟩
  have hFilt : ∀ p, (!decide (stack e₁ p) && !decide (image e₁ p)) =
      (!decide (stack e₂ p) && !decide (image e₂ p)) := fun p => by
    have hs : stack e₁ p ↔ stack e₂ p := by simp [stack, hSp, hStkB]
    have hi : image e₁ p ↔ image e₂ p := by simp [image, Within, hBase, hText]
    have hds : decide (stack e₁ p) = decide (stack e₂ p) := by
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
      · rfl
      · exact absurd (hs.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hs.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hdi : decide (image e₁ p) = decide (image e₂ p) := by
      cases h1 : decide (image e₁ p) <;> cases h2 : decide (image e₂ p)
      · rfl
      · exact absurd (hi.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hi.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hds, hdi]
  refine ⟨?_, ?_, hCl₁.trans hCl₂.symm, rfl, ?_⟩
  · rw [hRd₁, hRd₂]; exact List.filter_congr (fun p _ => hFilt p)
  · rw [hWr₁, hWr₂]; exact List.filter_congr (fun p _ => hFilt p)
  · change evs₁.length = evs₂.length; rw [hLen₁, hLen₂]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let wBase : BitVec 64 := 0x400000#64
  let wSp : BitVec 64 := 0x300000#64
  let wArgs : Args := ⟨.mainnet, .electra, 0x100000, 0x180000, 0x200000⟩
  let wProg : Arm64.Program := Arm64.Program.ofWords wBase words0.toList
  let wCodeMem : Arm64.Memory := mkCodeMem wBase wProg
  let wMem : Arm64.Memory :=
    { cells := fun p =>
        if (p - wBase).toNat < 52 then wCodeMem.cells p
        else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
            (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
            (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
          some (some Perm.rw, 0#8)
        else none }
  let wRegs : RegFile :=
    ((((RegFile.empty.write 0#5 (addr wArgs.validator)).write 1#5 (addr wArgs.balance)).write
      2#5 (addr wArgs.out)).write 30#5 0x500000#64)
  let wState : Arm64.State :=
    { regs := wRegs
      sp := wSp
      pc := wBase
      pstate := {}
      mem := wMem
      status := .Running }
  let wEnv : Env :=
    { base := wBase
      textBytes := 4 * words0.size
      prog := wProg
      mkEvent := mkEv
      state := wState
      calleeName := fun _ => ""
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : wProg.CodeLoaded wCodeMem := mkCodeMem_codeLoaded wBase words0 (by decide) (by decide)
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩⟩
  · refine ⟨rfl, by decide, by unfold Fits; simp [wArgs], by decide, by unfold Fits; simp [wArgs],
      by decide, by unfold Fits; simp [wArgs], ?_, ?_⟩ <;> · simp only [Apart, wArgs]; omega
  · refine ⟨?_, by decide, rfl, rfl, fun _ => rfl, by decide, ?_, ?_, by decide, rfl,
      by decide, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.Program.CodeLoaded
      change wBase.toNat % 4 = 0 ∧ wBase.toNat + wProg.code.length ≤ 2 ^ 64 ∧
        ∀ (i : Nat) (hi : i < wProg.code.length),
          wMem.read8 (wBase + BitVec.ofNat 64 i) = wProg.code[i] ∧
            wMem.perm (wBase + BitVec.ofNat 64 i) = some Perm.rx ∧
              wMem.isLazyFree (wBase + BitVec.ofNat 64 i) = false
      have hLen : wProg.code.length = 52 := by
        dsimp only [wProg]; rw [ofWords_code_length, Array.length_toList, words0_size]
      refine ⟨by decide, by rw [hLen]; decide, fun i hi => ?_⟩
      have hi52 : i < 52 := by rw [hLen] at hi; exact hi
      have hSub : (wBase + BitVec.ofNat 64 i) - wBase = BitVec.ofNat 64 i := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have hMod : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold Arm64.Program.CodeLoaded at hCodeLoad
      have hc := hCodeLoad.2.2 i hi
      change wCodeMem.read8 (wProg.base + BitVec.ofNat 64 i) = wProg.code[i] ∧
        wCodeMem.perm (wProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
          wCodeMem.isLazyFree (wProg.base + BitVec.ofNat 64 i) = false at hc
      have hProgBase : wProg.base = wBase := rfl
      rw [hProgBase] at hc
      have hCell : wMem.cells (wBase + BitVec.ofNat 64 i) = wCodeMem.cells (wBase + BitVec.ofNat 64 i) := by
        simp [wMem, hSub, hMod, hi52]
      refine ⟨?_, ?_, ?_⟩
      · exact (show wMem.read8 (wBase + BitVec.ofNat 64 i) = wCodeMem.read8 (wBase + BitVec.ofNat 64 i) by simp [Arm64.Memory.read8, hCell]).trans hc.1
      · simpa [Arm64.Memory.perm, hCell] using hc.2.1
      · simpa [Arm64.Memory.isLazyFree, hCell] using hc.2.2
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro x hx
      simp only [argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · intro p hp; simp only [stack, wEnv, wState, wSp] at hp; omega
    · intro p hp hw
      change Within wArgs.out 8 p at hp
      simp only [wArgs, Within] at hp
      simp only [image, Within, wEnv, words0_size] at hw
      have hb : wBase.toNat = 0x400000 := by decide
      rw [hb] at hw
      omega
    · intro p hp; simp only [stack, wEnv, wState, wSp] at hp; omega
    · intro p hp
      change Within wArgs.validator 128 p ∨ Within wArgs.balance 8 p at hp
      have hRange : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) := by
        simp only [Within, wArgs] at hp; exact hp
      have hNotCode : ¬((p - wBase).toNat < 52) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
        rcases hRange with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        wEnv, wState, hMemRw.1, hMemRw.2]
      rfl
    · intro p hp
      change Within wArgs.out 8 p at hp
      have hRange : 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 := by
        simp only [Within, wArgs] at hp; exact hp
      have hNotCode : ¬((p - wBase).toNat < 52) := by
        intro hc
        have hb : wBase.toNat = 0x400000 := by decide
        have hSub : (p - wBase).toNat = 2 ^ 64 + p.toNat - wBase.toNat := by
          rw [BitVec.toNat_sub]; omega
        rw [hb] at hSub; omega
      have hIf : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100080) ∨
          (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
          (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := Or.inr (Or.inr hRange)
      have hMemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, wMem, hNotCode, ite_false,
          hIf, ite_true]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hMemRw.1, hMemRw.2]
      exact ⟨rfl, rfl⟩

end Lantern.ARM64.lantern_is_eligible_for_partial_withdrawals
