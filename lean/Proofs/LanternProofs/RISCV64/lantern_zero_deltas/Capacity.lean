import LanternProofs.RISCV64.lantern_zero_deltas.Prefix

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2600000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

theorem u64Count (m : Lantern.Reference.Memory) (a : Args) : count m a < 2 ^ 64 := by
  unfold count
  exact u64At_lt m a.countPtr

def comparePC (s : CPU) (lhs rhs : Reg) (offset : Addr) : Addr :=
  if (s.reg lhs).toNat < (s.reg rhs).toNat then s.pc + offset else s.pc + 4#64

theorem cmpPC (s : CPU) (lhs rhs : Reg) (offset : BitVec 13) :
    (cpuStep s (compare offset lhs rhs)).pc = comparePC s lhs rhs (offset.signExtend 64) := by
  change (if _ then { s with pc := _ } else cpuAdvance s 4).pc = _
  unfold comparePC
  split <;> rfl

theorem cmpRegs (s : CPU) (lhs rhs : Reg) (offset : BitVec 13) (r : Reg) :
    (cpuStep s (compare offset lhs rhs)).reg r = s.reg r := by
  change (if _ then { s with pc := _ } else cpuAdvance s 4).reg r = _
  split <;> rfl

theorem cmpMem (s : CPU) (lhs rhs : Reg) (offset : BitVec 13) :
    (cpuStep s (compare offset lhs rhs)).mem = s.mem := by
  change (if _ then { s with pc := _ } else cpuAdvance s 4).mem = _
  split <;> rfl

abbrev prep (s : CPU) (d : Reg) (value : Addr) := cpuPut (cpuAdvance s 2) d value
abbrev prepWide (s : CPU) (d : Reg) (value : Addr) := cpuPut (cpuAdvance s 4) d value

theorem entryLimitPC {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sLimit e).pc = pcAt e 10 := by
  have h₀ := h.start
  have h₁ : (sFrame e).pc = pcAt e 2 := by
    change (prep e.cpu 2#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, h₀, pcAdd]
  have h₂ : (sSave e).pc = pcAt e 4 := by
    change (cpuAdvance (sFrame e) 2).pc = _
    rw [cpuAdvance_pc, h₁, pcAdd]
  have h₃ : (sLoadCount e).pc = pcAt e 6 := by
    change (prep (sSave e) 12#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, h₂, pcAdd]
  have h₄ : (sOne e).pc = pcAt e 8 := by
    change (prep (sLoadCount e) 13#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, h₃, pcAdd]
  change (prep (sOne e) 13#5 _).pc = _
  rw [cpuPut_pc, cpuAdvance_pc, h₄, pcAdd]

theorem limitReg (e : Env) : (sLimit e).reg 13#5 = addr validatorLimit := by
  change (prep (sOne e) 13#5 ((sOne e).reg 13#5 <<< 40)).reg 13#5 = _
  rw [regSame _ 13#5 _ (by decide)]
  have h : (sOne e).reg 13#5 = 1#64 := regSame _ 13#5 _ (by decide)
  rw [h, validatorLimit_mainnet]
  rfl

theorem limitCount {e m a c hi lo} (h : Ctx e m a c hi lo) : (sLimit e).reg 12#5 = addr (count m a) := by
  change (prep (prep (sLoadCount e) 13#5 _) 13#5 _).reg 12#5 = _
  simp only [regOther _ 13#5 12#5 _ (by decide) (by decide), cpuAdvance_reg, regLoadedCount h]

theorem countPC {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sCountCheck e).pc = pcAt e (if validatorLimit < count m a then 50 else 14) := by
  have hlimit : (addr validatorLimit).toNat = validatorLimit := by rw [validatorLimit_mainnet]; decide
  have hn : (addr (count m a)).toNat = count m a := Nat.mod_eq_of_lt (u64Count m a)
  rw [cmpPC, comparePC]
  change (if ((sLimit e).reg 13#5).toNat < ((sLimit e).reg 12#5).toNat then
    (sLimit e).pc + 40#64 else (sLimit e).pc + 4#64) = _
  rw [limitReg, limitCount h, entryLimitPC h, hlimit, hn]
  split
  · change pcAt e 10 + addr 40 = pcAt e 50
    exact pcAdd e 10 40
  · exact pcAdd e 10 4

theorem countMem (e : Env) : (sCountCheck e).mem = (sSave e).mem := by
  rw [cmpMem]
  change (prep (prep (prep (sSave e) 12#5 _) 13#5 _) 13#5 _).mem = _
  simp only [cpuPut_mem, cpuAdvance_mem]

theorem countPreserves (e : Env) (r : Reg) (hr : r ≠ 12#5) (hr' : r ≠ 13#5) :
    (sCountCheck e).reg r = (sFrame e).reg r := by
  rw [cmpRegs]
  change (prep (prep (prep (sSave e) 12#5 _) 13#5 _) 13#5 _).reg r = _
  rw [reg_writeRegCpu_other _ hr', cpuAdvance_reg, reg_writeRegCpu_other _ hr', cpuAdvance_reg,
    reg_writeRegCpu_other _ hr, cpuAdvance_reg]
  rfl

theorem countReg {e m a c hi lo} (h : Ctx e m a c hi lo) : (sCountCheck e).reg 12#5 = addr (count m a) := by
  rw [cmpRegs, limitCount h]

abbrev sByteCount (e : Env) := cpuStep (sCountCheck e)
  (.Make_instruction_S (.SHIFTIOP (3#6, .Regidx 12#5, .Regidx 13#5, .SLLI)))
abbrev sRequired (e : Env) := cpuStep (sByteCount e) (wideAdd 24 13 14)
abbrev sLoadSize (e : Env) := cpuStep (sRequired e) (cload 0 3 7)
abbrev sCapacityCheck (e : Env) := cpuStep (sLoadSize e) (compare 32 15 14)

def capacityEvents (e : Env) : List Event :=
  [stepEvent false (sCountCheck e) (.Make_instruction_S (.SHIFTIOP (3#6, .Regidx 12#5, .Regidx 13#5, .SLLI))),
   stepEvent false (sByteCount e) (wideAdd 24 13 14),
   stepEvent false (sRequired e) (cload 0 3 7),
   stepEvent false (sLoadSize e) (compare 32 15 14)]

theorem byteCountRegister {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sByteCount e).reg 13#5 = addr (8 * count m a) := by
  change (prepWide (sCountCheck e) 13#5 ((sCountCheck e).reg 12#5 <<< 3)).reg 13#5 = _
  rw [regSame _ 13#5 _ (by decide), countReg h]
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_mod_mod, Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (u64Count m a), Nat.mul_comm]

theorem requiredRegister {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sRequired e).reg 14#5 = addr (required m a) := by
  change (prepWide (sByteCount e) 14#5 ((sByteCount e).reg 13#5 + 24#64)).reg 14#5 = _
  rw [regSame _ 14#5 _ (by decide), byteCountRegister h]
  unfold required addr
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem listReg {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sRequired e).reg 11#5 = addr a.list := by
  change (prepWide (prepWide (sCountCheck e) 13#5 _) 14#5 _).reg 11#5 = _
  rw [regOther _ 14#5 11#5 _ (by decide) (by decide), cpuAdvance_reg,
    regOther _ 13#5 11#5 _ (by decide) (by decide), cpuAdvance_reg,
    countPreserves e 11#5 (by decide) (by decide)]
  change (prep e.cpu 2#5 _).reg 11#5 = _
  rw [regOther _ 2#5 11#5 _ (by decide) (by decide), cpuAdvance_reg, h.argList]

theorem listHeaderFits {m a} (he : Entry m a) : Fits a.list 8 := by
  have hf := he.listFits
  have hh := he.headerFits
  unfold Fits at *
  omega

theorem listHeaderReady {e m a c hi lo} (h : Ctx e m a c hi lo) :
    RAMWindow (addr a.list) 8 ∧ (addr a.list).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr a.list) 8 = true :=
  wordReady h (listHeaderFits h.entry) h.entry.listAligned (fun p hp => h.admissible.readPerm p (Or.inr hp))

theorem sizeWord {e m a c hi lo} (h : Ctx e m a c hi lo) :
    read64Mem (sRequired e).mem (addr a.list) = addr a.extent := by
  have hmem : (sRequired e).mem = (sSave e).mem := by
    change (prepWide (prepWide (sCountCheck e) 13#5 _) 14#5 _).mem = _
    simp only [cpuPut_mem, cpuAdvance_mem, countMem]
  have heq : u64At (sSave e).mem a.list = u64At m a.list := by
    apply AllZero.readLE_agree
    intro i hi'
    have hp : readable m a (addr (a.list + i)) := Or.inr (by
      simpa only [Nat.add_zero, ← BitVec.ofNat_add] using addr_within_sub (off := 0) (listHeaderFits h.entry) (by decide) hi')
    have hns : ¬stack e (addr (a.list + i)) := fun hs => (h.admissible.stackApart _ hs).2.1 hp
    rw [savedMem]
    exact (stackWriteSafe h e.cpu 8 (by decide) _ _ hns).trans (h.admissible.memory _)
  rw [hmem, read64Mem_eq_ofNat_u64At _ _ (listHeaderFits h.entry), heq]
  exact congrArg addr h.entry.accurate

theorem capacityRegs {e m a c hi lo} (h : Ctx e m a c hi lo) :
    (sLoadSize e).reg 15#5 = addr a.extent ∧ (sLoadSize e).reg 14#5 = addr (required m a) := by
  change (prep (sRequired e) 15#5
    (read64Mem (sRequired e).mem ((sRequired e).reg 11#5 + 0#64))).reg 15#5 = _ ∧
    (prep (sRequired e) 15#5
    (read64Mem (sRequired e).mem ((sRequired e).reg 11#5 + 0#64))).reg 14#5 = _
  rw [regSame _ 15#5 _ (by decide), regOther _ 15#5 14#5 _ (by decide) (by decide),
    cpuAdvance_reg, BitVec.add_zero, listReg h, sizeWord h, requiredRegister h]
  exact ⟨rfl, rfl⟩

theorem stepCapacityPC {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit) :
    (sCountCheck e).pc = pcAt e 14 ∧ (sByteCount e).pc = pcAt e 18 ∧
      (sRequired e).pc = pcAt e 22 ∧ (sLoadSize e).pc = pcAt e 24 := by
  have hb : (sCountCheck e).pc = pcAt e 14 := by rw [countPC h, ite_eq_right (Nat.not_lt.mpr hn)]
  have hs : (sByteCount e).pc = pcAt e 18 := by
    change (prepWide (sCountCheck e) 13#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hb, pcAdd]
  have hr : (sRequired e).pc = pcAt e 22 := by
    change (prepWide (sByteCount e) 14#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hs, pcAdd]
  exact ⟨hb, hs, hr, by
    change (prep (sRequired e) 15#5 _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hr, pcAdd]⟩

theorem capacityPC {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit) :
    (sCapacityCheck e).pc = pcAt e (if a.extent < required m a then 56 else 28) := by
  have hsz : a.extent < 2 ^ 64 := by rw [← h.entry.accurate]; exact u64At_lt m a.list
  have hre : (addr (required m a)).toNat = required m a := Nat.mod_eq_of_lt (required_fits hn)
  have hs : (addr a.extent).toNat = a.extent := Nat.mod_eq_of_lt hsz
  rw [cmpPC, comparePC]
  change (if ((sLoadSize e).reg 15#5).toNat < ((sLoadSize e).reg 14#5).toNat then
    (sLoadSize e).pc + 32#64 else (sLoadSize e).pc + 4#64) = _
  rw [(capacityRegs h).1, (capacityRegs h).2, (stepCapacityPC h hn).2.2.2, hre, hs]
  split
  · exact pcAdd e 24 32
  · exact pcAdd e 24 4

theorem capacityPrefix {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    {mS : SailMachine} (hr : Reached e c hi lo mS (sCountCheck e) (countEvents e)) :
    ∃ m', Reached e c hi lo m' (sCapacityCheck e) (countEvents e ++ capacityEvents e) := by
  obtain ⟨hp₆, hp₇, hp₈, hp₉⟩ := stepCapacityPC h hn
  obtain ⟨m₇,h₇⟩ := hr.wide h (14, 0x00361693,
    .Make_instruction_S (.SHIFTIOP (3#6, .Regidx 12#5, .Regidx 13#5, .SLLI))) (by simp [wideInstructions])
    hp₆ rfl rfl (fun p _ _ => by
      change (prepWide (sCountCheck e) 13#5 _).mem p = _
      rw [cpuPut_mem, cpuAdvance_mem])
  obtain ⟨m₈,h₈⟩ := h₇.wide h (18, 0x01868713, wideAdd 24 13 14) (by simp [wideInstructions])
    hp₇ rfl rfl (fun p _ _ => by
      change (prepWide (sByteCount e) 14#5 _).mem p = _
      rw [cpuPut_mem, cpuAdvance_mem])
  have hd : DataReady e.canRead (sRequired e) (cload 0 3 7) := by
    apply singleData (d := ⟨false, addr a.list, 8⟩)
    · change [DataAccess.mk false ((sRequired e).reg 11#5 + 0#64) 8] = _
      rw [listReg h, BitVec.add_zero]
    · exact listHeaderReady h
  obtain ⟨m₉,h₉⟩ := h₈.short h (22, 0x619c, cload 0 3 7) (by simp [shortInstructions])
    hp₈ hd rfl rfl (fun p _ _ => by
      change (prep (sRequired e) 15#5 _).mem p = _
      rw [cpuPut_mem, cpuAdvance_mem])
  obtain ⟨m',h'⟩ := h₉.wide h (24, 0x02e7e063, compare 32 15 14) (by simp [wideInstructions])
    hp₉ rfl rfl (fun p _ _ => congrFun (cmpMem (sLoadSize e) 15 14 32) p)
  exact ⟨m', h'⟩

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
