import LanternReference.HasFlag
import LanternModels.ARM64.lantern_has_flagImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_has_flag` on ARM64 (`Armv8.0-A`, AAPCS64 2026Q3)
across forks `altair`..`gloas` and presets `mainnet`/`minimal`, covering all 7 guarantee groups
of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.ARM64.lantern_has_flag

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_has_flag
open Lantern.Reference
open Lantern.Reference.HasFlag
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.HasFlag.spec

abbrev argsList := Lantern.Reference.HasFlag.argsList

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

private def i0 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
private def i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
private def i2 : Arm64.Instr := .dataProc2 .W32 .LSRV (.gpr 3#5) (.gpr 3#5) (.gpr 4#5)
private def i3 : Arm64.Instr := .logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 1#64
private def i4 : Arm64.Instr := .str .X64 (.gpr 3#5) (.Offset (.gpr 2#5) 0#64)
private def i5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i6 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec1 : Arm64.decode words0[1] = some i1 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide

def HasImage (e : Env) : Prop :=
  e.prog = Arm64.Program.ofWords e.base words0.toList ∧
  e.textBytes = 4 * words0.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

private theorem words0_size : words0.size = 7 := by decide

private theorem fetchAt (e : Env) (m : Arm64.Memory) (idx : Nat) (hIdx : idx < 7)
    (hProg : e.prog = Arm64.Program.ofWords e.base words0.toList)
    (hLoad : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded m) :
    e.prog.fetchMem m (e.base + BitVec.ofNat 64 (4 * idx)) = Arm64.decode words0[idx] := by
  rw [hProg]
  exact fetch_word_at e.base words0 m hLoad ⟨idx, hIdx⟩

private theorem out_val_eq (b : BitVec 8) (k : Nat) (_hk : k < 8) :
    (((shift32 (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR k).zeroExtend 64) &&& 1#64) =
      if decide (((b.toNat >>> k) &&& 1) = 1) then 1#64 else 0#64 := by
  have hb : b.toNat < 256 := b.isLt
  have h1 : (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32).toNat = b.toNat := by
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  have h2 : (shift32 (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR k).toNat =
      b.toNat >>> k := by
    simp only [shift32, BitVec.toNat_ushiftRight, h1, Nat.mod_eq_of_lt (by omega : k < 32)]
  have hlt : (b.toNat >>> k) < 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
  have h3 : (((shift32 (((b.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR k).zeroExtend 64) &&& 1#64).toNat =
      (b.toNat >>> k) &&& 1 := by
    simp only [BitVec.toNat_and, BitVec.zeroExtend, BitVec.toNat_setWidth, h2,
      show (1#64 : BitVec 64).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega : (b.toNat >>> k) < 2 ^ 64)]
  apply BitVec.eq_of_toNat_eq
  rw [h3]
  have hmod1 : ((b.toNat >>> k) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  by_cases hbit : ((b.toNat >>> k) &&& 1) = 1
  · simp [hbit]
  · have hz : ((b.toNat >>> k) &&& 1) = 0 := by omega
    simp [hz]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads =
        ([addr a.flags] ++ (List.range 8).map fun j => addr a.flagIndex + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e f evs).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (image e p))) ∧
      (project e f evs).calls = [] ∧
      (project e f evs).steps = 7 := by
  rcases hfix with ⟨hProg, hText, hMkEv, hOff⟩
  rcases hent with ⟨hfitF, _, hfitI, hidxLt, _, hfitO, hapF, hapI⟩
  have hLoad0 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded e.state.mem := hProg ▸ hadm.loaded
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hadm.pc, hOff]
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.flags := by
    simpa [argsList, HasFlag.argsList, argReg] using
      hadm.argRegs 0 (by simp [argsList, HasFlag.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.flagIndex := by
    simpa [argsList, HasFlag.argsList, argReg] using
      hadm.argRegs 1 (by simp [argsList, HasFlag.argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, HasFlag.argsList, argReg] using
      hadm.argRegs 2 (by simp [argsList, HasFlag.argsList])
  have hFlagsWithin : Within a.flags 1 (addr a.flags) := by
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitF; omega)]
    omega
  have hFlagsRead1 : e.state.mem.canRead (addr a.flags) 1 = true :=
    hadm.readPerm _ (Or.inl hFlagsWithin)
  have hIdxRead8 : e.state.mem.canRead (addr a.flagIndex) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    apply hadm.readPerm
    right
    simpa using addr_within_sub hfitI (off := 0) (by decide) hj
  have hOutWrite8 : e.state.mem.canWrite (addr a.out) 8 = true := by
    apply canWrite8_of_canWrite1
    intro j hj
    refine (hadm.writePerm _ ?_).2
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hfitO (off := 0) (by decide) hj
  -- Step 0: ldrb w3, [x0]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0, ← dec0]
    exact fetchAt e e.state.mem 0 (by omega) hProg hLoad0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  let fByte : BitVec 8 := m (addr a.flags)
  have hReadB : e.state.mem.readSized .B8 false (addr a.flags) = fByte.zeroExtend 64 := by
    simp [Arm64.Memory.readSized, hadm.memory (addr a.flags), fByte]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 3#5 ((fByte.zeroExtend 64).truncate 32 |>.zeroExtend 64),
      pc := e.base + BitVec.ofNat 64 (4 * 1) } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hX0,
      BitVec.add_zero, MemWidth.bytes, hFlagsRead1, Bool.not_true, Bool.false_eq_true, ite_false,
      hReadB, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      hPc0, BitVec.add_assoc]
    rfl
  -- Step 1: ldr x4, [x1]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq],
      show s1.mem = e.state.mem by rw [s1_eq], ← dec1]
    exact fetchAt e e.state.mem 1 (by omega) hProg hLoad0
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have s1_x1 : s1.readReg64 (.gpr 1#5) = addr a.flagIndex := by
    rw [s1_eq]; exact (writeReg64_readReg64_diff e.state 3#5 1#5 _ (by decide)).trans hX1
  have hRead64 : e.state.mem.readSized .X64 false (addr a.flagIndex) = BitVec.ofNat 64 (u64At m a.flagIndex) := by
    simp only [Arm64.Memory.readSized]
    apply BitVec.eq_of_toNat_eq
    have hlt64 : u64At m a.flagIndex < 2 ^ 64 := by
      rw [← read64_toNat_eq_u64At e.state.mem m hadm.memory a.flagIndex]
      exact (e.state.mem.read64 (addr a.flagIndex)).isLt
    rw [read64_toNat_eq_u64At e.state.mem m hadm.memory a.flagIndex,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 4#5 (BitVec.ofNat 64 (u64At m a.flagIndex)),
      pc := e.base + BitVec.ofNat 64 (4 * 2) } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, s1_x1,
      show s1.mem = e.state.mem by rw [s1_eq], BitVec.add_zero, MemWidth.bytes, hIdxRead8,
      Bool.not_true, Bool.false_eq_true, ite_false, hRead64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.advancePC, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq],
      BitVec.add_assoc]
    rfl
  -- Step 2: lsr w3, w3, w4
  have f2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq],
      show s2.mem = e.state.mem by rw [s2_eq, s1_eq], ← dec2]
    exact fetchAt e e.state.mem 2 (by omega) hProg hLoad0
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have s2_x3 : s2.readReg .W32 (.gpr 3#5) = ((fByte.zeroExtend 64).truncate 32).zeroExtend 64 := by
    rw [Arm64.State.readReg, Arm64.State.readReg32, s2_eq]
    change (((s1.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 (u64At m a.flagIndex))).readReg64 (.gpr 3#5)).truncate 32).zeroExtend 64 = _
    rw [writeReg64_readReg64_diff s1 4#5 3#5 _ (by decide), s1_eq]
    change (((e.state.writeReg64 (.gpr 3#5) ((fByte.zeroExtend 64).truncate 32 |>.zeroExtend 64)).readReg64 (.gpr 3#5)).truncate 32).zeroExtend 64 = _
    rw [writeReg64_readReg64_same e.state 3#5 (by decide)]
    simp [BitVec.truncate, BitVec.zeroExtend]
  have s2_x4 : s2.readReg .W32 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.flagIndex) := by
    rw [Arm64.State.readReg, Arm64.State.readReg32, s2_eq]
    change (((s1.writeReg64 (.gpr 4#5) (BitVec.ofNat 64 (u64At m a.flagIndex))).readReg64 (.gpr 4#5)).truncate 32).zeroExtend 64 = _
    rw [writeReg64_readReg64_same s1 4#5 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : u64At m a.flagIndex < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : u64At m a.flagIndex < 2 ^ 32)]
  have hk32 : ((BitVec.ofNat 64 (u64At m a.flagIndex)).truncate 32).toNat = u64At m a.flagIndex := by
    simp [BitVec.truncate,
      Nat.mod_eq_of_lt (by omega : u64At m a.flagIndex < 2 ^ 32)]
  let shifted32 : BitVec 64 :=
    (shift32 (((fByte.zeroExtend 64).truncate 32).zeroExtend 64 |>.truncate 32) .LSR (u64At m a.flagIndex)).zeroExtend 64
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 3#5 ((shifted32.truncate 32).zeroExtend 64),
      pc := e.base + BitVec.ofNat 64 (4 * 3) } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i2, execDataProc2, s2_x3, s2_x4, hk32, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq],
      BitVec.add_assoc]
    rfl
  -- Step 3: and x3, x3, #1
  have f3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq],
      show s3.mem = e.state.mem by rw [s3_eq, s2_eq, s1_eq], ← dec3]
    exact fetchAt e e.state.mem 3 (by omega) hProg hLoad0
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have s3_x3 : s3.readReg .W64 (.gpr 3#5) = shifted32 := by
    rw [Arm64.State.readReg, s3_eq]
    change (s2.writeReg64 (.gpr 3#5) ((shifted32.truncate 32).zeroExtend 64)).readReg64 (.gpr 3#5) = _
    rw [writeReg64_readReg64_same s2 3#5 (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [shifted32, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
  let outVal : BitVec 64 := if hasFlagBool m a then 1#64 else 0#64
  have hOutEq : (shifted32 &&& 1#64) = outVal := by
    dsimp only [shifted32, outVal]
    rw [hasFlagBool_eq m a hidxLt]
    exact out_val_eq fByte (u64At m a.flagIndex) hidxLt
  have s4_eq : s4 = { s3 with
      regs := s3.regs.write 3#5 outVal,
      pc := e.base + BitVec.ofNat 64 (4 * 4) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i3, execLogicalImm, s3_x3, evalLogical, hOutEq, Bool.false_eq_true, ite_false,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], BitVec.add_assoc]
    rfl
  -- Step 4: str x3, [x2]
  have f4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq],
      show s4.mem = e.state.mem by rw [s4_eq, s3_eq, s2_eq, s1_eq], ← dec4]
    exact fetchAt e e.state.mem 4 (by omega) hProg hLoad0
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have s4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by
    rw [s4_eq]; change (s3.writeReg64 (.gpr 3#5) outVal).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff s3 3#5 2#5 _ (by decide), s3_eq]
    change (s2.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff s2 3#5 2#5 _ (by decide), s2_eq]
    change (s1.writeReg64 (.gpr 4#5) _).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff s1 4#5 2#5 _ (by decide), s1_eq]
    change (e.state.writeReg64 (.gpr 3#5) _).readReg64 (.gpr 2#5) = _
    rw [writeReg64_readReg64_diff e.state 3#5 2#5 _ (by decide)]
    exact hX2
  have s4_x3 : s4.readReg64 (.gpr 3#5) = outVal := by
    rw [s4_eq]; change (s3.writeReg64 (.gpr 3#5) outVal).readReg64 (.gpr 3#5) = _
    exact writeReg64_readReg64_same s3 3#5 (by decide) outVal
  have hMem4 : s4.mem = e.state.mem := by rw [s4_eq, s3_eq, s2_eq, s1_eq]
  have s5_eq : s5 = { s4 with
      mem := e.state.mem.write64 (addr a.out) outVal,
      pc := e.base + BitVec.ofNat 64 (4 * 5) } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i4, execStr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, s4_x2, s4_x3,
      hMem4, MemWidth.bytes, hOutWrite8, Bool.not_true, Bool.false_eq_true, ite_false,
      BitVec.add_zero, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC,
      show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], BitVec.add_assoc]
    rfl
  have hLoad5 : (Arm64.Program.ofWords e.base words0.toList).CodeLoaded s5.mem := by
    rw [show s5.mem = e.state.mem.write64 (addr a.out) outVal by rw [s5_eq]]
    unfold Arm64.Program.CodeLoaded at hLoad0 ⊢
    refine ⟨hLoad0.1, hLoad0.2.1, fun i hi => ?_⟩
    have hc := hLoad0.2.2 i hi
    have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 i) := by
      intro hw
      apply hadm.dataApart _ hw
      change Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      have hcl : (Arm64.Program.ofWords e.base words0.toList).code.length = 28 := by
        rw [ofWords_code_length, Array.length_toList, words0_size]
      have hb : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
      rw [hcl] at hi
      have hfit : e.base.toNat + 28 ≤ 2 ^ 64 := by rw [← hcl, ← hb]; exact hLoad0.2.1
      simp only [Within, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : e.base.toNat + i < 2 ^ 64), hText, words0_size]
      omega
    have hb0 : (Arm64.Program.ofWords e.base words0.toList).base = e.base := rfl
    rw [hb0] at hc ⊢
    exact ⟨by rw [read8_write64_outside _ _ hfitO _ _ hNotW]; exact hc.1,
      by rw [perm_write64]; exact hc.2.1,
      isLazyFree_write64_false _ _ _ _ hc.2.2⟩
  -- Step 5: mov x0, #0
  have f5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], ← dec5]
    exact fetchAt e s5.mem 5 (by omega) hProg hLoad5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have s6_eq : s6 = { s5 with
      regs := s5.regs.write 0#5 0#64,
      pc := e.base + BitVec.ofNat 64 (4 * 6) } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i5, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], BitVec.add_assoc]
    rfl
  -- Step 6: ret
  have f6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq],
      show s6.mem = s5.mem by rw [s6_eq], ← dec6]
    exact fetchAt e s5.mem 6 (by omega) hProg hLoad5
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hRegStep : ∀ (r : BitVec 5), r ≠ 0#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 31#5 →
      s6.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
    intro r h0 h3 h4 h31
    have h1s : s1.readReg64 (.gpr r) = e.state.readReg64 (.gpr r) := by
      rw [s1_eq]; exact writeReg64_readReg64_diff e.state 3#5 r _ h3
    have h2s : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by
      rw [s2_eq]; exact writeReg64_readReg64_diff s1 4#5 r _ h4
    have h3s : s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := by
      rw [s3_eq]; exact writeReg64_readReg64_diff s2 3#5 r _ h3
    have h4s : s4.readReg64 (.gpr r) = s3.readReg64 (.gpr r) := by
      rw [s4_eq]; exact writeReg64_readReg64_diff s3 3#5 r _ h3
    have h5s : s5.readReg64 (.gpr r) = s4.readReg64 (.gpr r) := by
      rw [s5_eq, Arm64.State.readReg64, Arm64.State.readReg64]
    have h6s : s6.readReg64 (.gpr r) = s5.readReg64 (.gpr r) := by
      rw [s6_eq]; exact writeReg64_readReg64_diff s5 0#5 r _ h0
    exact h6s.trans (h5s.trans (h4s.trans (h3s.trans (h2s.trans h1s))))
  have s6_lr : s6.readReg64 (.gpr 30#5) = ret e := by
    rw [ret, show argReg 30 = .gpr 30#5 from rfl]
    exact hRegStep 30#5 (by decide) (by decide) (by decide) (by decide)
  have s7_eq : s7 = { s6 with pc := ret e } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i6, s6_lr, Arm64.State.setPC]
  have hSt1 : s1.status = .Running := by rw [s1_eq]; exact hadm.running
  have hSt2 : s2.status = .Running := by rw [s2_eq]; exact hSt1
  have hSt3 : s3.status = .Running := by rw [s3_eq]; exact hSt2
  have hSt4 : s4.status = .Running := by rw [s4_eq]; exact hSt3
  have hSt5 : s5.status = .Running := by rw [s5_eq]; exact hSt4
  have hSt6 : s6.status = .Running := by rw [s6_eq]; exact hSt5
  let evs : List Event :=
    [mkEv i0 e.state, mkEv i1 s1, mkEv i2 s2, mkEv i3 s3, mkEv i4 s4, mkEv i5 s5, mkEv i6 s6]
  have hdwalk : DWalk e.prog e.mkEvent 0 e.state s7 evs := by
    rw [hMkEv]
    refine dwalk_flat_step hadm.running f0 (by decide) (by decide) ?_
    rw [← hs1]
    refine dwalk_flat_step hSt1 f1 (by decide) (by decide) ?_
    rw [← hs2]
    refine dwalk_flat_step hSt2 f2 (by decide) (by decide) ?_
    rw [← hs3]
    refine dwalk_flat_step hSt3 f3 (by decide) (by decide) ?_
    rw [← hs4]
    refine dwalk_flat_step hSt4 f4 (by decide) (by decide) ?_
    rw [← hs5]
    refine dwalk_flat_step hSt5 f5 (by decide) (by decide) ?_
    rw [← hs6]
    have hlast := DWalk.last (prog := e.prog) (mkEv := mkEv) hSt6 f6 (by decide)
      (by rw [← hs7, s7_eq]; exact hSt6)
    rwa [← hs7] at hlast
  have hStatus : (s7.readReg64 (argReg 0)).toNat = Status.OK := by
    rw [s7_eq, s6_eq, argReg]
    change ((s5.writeReg64 (.gpr 0#5) 0#64).readReg64 (.gpr 0#5)).toNat = Status.OK
    rw [writeReg64_readReg64_same s5 0#5 (by decide)]
    rfl
  have hMem7 : s7.mem = e.state.mem.write64 (addr a.out) outVal := by
    rw [s7_eq, s6_eq, s5_eq]
  have hRes : spec.result m a (s7.readReg64 (argReg 0)).toNat s7.mem.read8 := by
    refine ⟨hStatus, by split <;> decide, ?_⟩
    rw [hMem7]
    change u64At (fun p => (e.state.mem.write64 (addr a.out) outVal).read8 p) a.out = _
    rw [readLE_write64 e.state.mem a.out outVal hfitO]
    dsimp only [outVal]
    cases hasFlagBool m a <;> decide
  have hUnch : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → s7.mem.read8 p = m p := by
    intro p hnw _ _
    rw [hMem7, read8_write64_outside _ _ hfitO _ p hnw, hadm.memory]
  have ha0 : (mkEv i0 e.state).accesses = [⟨false, addr a.flags, 1⟩] := by
    simp [mkEv, dataAccesses, i0, evalAddrMode, hX0, MemWidth.bytes]
  have ha1 : (mkEv i1 s1).accesses = [⟨false, addr a.flagIndex, 8⟩] := by
    simp [mkEv, dataAccesses, i1, evalAddrMode, s1_x1, MemWidth.bytes]
  have ha2 : (mkEv i2 s2).accesses = [] := by simp [mkEv, dataAccesses, i2]
  have ha3 : (mkEv i3 s3).accesses = [] := by simp [mkEv, dataAccesses, i3]
  have ha4 : (mkEv i4 s4).accesses = [⟨true, addr a.out, 8⟩] := by
    simp [mkEv, dataAccesses, i4, evalAddrMode, s4_x2, MemWidth.bytes]
  have ha5 : (mkEv i5 s5).accesses = [] := by simp [mkEv, dataAccesses, i5]
  have ha6 : (mkEv i6 s6).accesses = [] := by simp [mkEv, dataAccesses, i6]
  have hReadsEq : (project e s7 evs).reads =
      ([addr a.flags] ++ (List.range 8).map fun j => addr a.flagIndex + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes, evs]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    simp [DataAccess.addresses]
  have hWritesEq : (project e s7 evs).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (image e p))) := by
    dsimp only [project, dataBytes, evs]
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6]
    simp [DataAccess.addresses]
  have hCallsNil : (project e s7 evs).calls = [] := by
    dsimp only [project]
    apply calls_eq_nil_of_all
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hSpEq : ∀ ev ∈ evs, ev.low = e.state.sp := by
    intro ev hev
    simp only [evs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [mkEv, s1_eq]
    · rw [mkEv, s2_eq, s1_eq]
    · rw [mkEv, s3_eq, s2_eq, s1_eq]
    · rw [mkEv, s4_eq, s3_eq, s2_eq, s1_eq]
    · rw [mkEv, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    · rw [mkEv, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
  have hStackZero : (project e s7 evs).stack = 0 := by
    dsimp only [project]; exact stackUse_eq_zero_of_sp e evs hSpEq
  have hReadsMem : ∀ p ∈ (project e s7 evs).reads,
      spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hReadsEq] at hp
    simp only [List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hp
    rcases hp.1 with rfl | ⟨j, hj, rfl⟩
    · left; left; exact hFlagsWithin
    · left; right; simpa using addr_within_sub hfitI (off := 0) (by decide) hj
  have hWritesMem : ∀ p ∈ (project e s7 evs).writes,
      spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    rw [hWritesEq] at hp
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    left; change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hfitO (off := 0) (by decide) hj
  have hRet : Returned e s7 := by
    refine ⟨by rw [s7_eq], ?_, ?_, ?_⟩
    · rw [s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    · intro k hk1 hk2
      rcases (by omega : k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
          k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [s7_eq, argReg]; exact hRegStep _ (by decide) (by decide) (by decide) (by decide)
    · rw [s7_eq, show argReg 18 = .gpr 18#5 from rfl]
      exact hRegStep 18#5 (by decide) (by decide) (by decide) (by decide)
  refine ⟨s7, evs, hdwalk,
    { result := hRes
      writes := hWritesMem
      reads := hReadsMem
      unchanged := hUnch
      rollback := fun _ _ hs => False.elim hs
      noFailedEffects := fun hne => by exfalso; exact hne hStatus
      calls := fun c hc => by rw [hCallsNil] at hc; cases hc
      stack := by rw [hStackZero]; exact Nat.zero_le _
      steps := by dsimp [project, stepBound, evs]; exact Nat.le_refl 7
      effects := rfl },
    hRet, hReadsEq, hWritesEq, hCallsNil, rfl⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩
    hpub _ ⟨evs₁, hw₁, hproj₁⟩ ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨f₁', evs₁', hwalk₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1
  obtain ⟨f₂', evs₂', hwalk₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁ hwalk₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂ hwalk₂
  let e1 : Env := e₁
  let e2 : Env := e₂
  have hstk_eq : ∀ p, stack e1 p ↔ stack e2 p := by
    intro p
    dsimp only [e1, e2, stack]
    rw [hpub.2.2.2.1, hpub.2.2.2.2.2.1]
  have himg_eq : ∀ p, image e1 p ↔ image e2 p := by
    intro p
    dsimp only [e1, e2, image]
    rw [hpub.1, hpub.2.1]
  have hfilt : (fun p => !(decide (stack e1 p)) && !(decide (image e1 p))) =
      (fun p => !(decide (stack e2 p)) && !(decide (image e2 p))) := by
    funext p
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (himg_eq p))
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hreads₁, hreads₂, hfilt]
  · rw [hwrites₁, hwrites₂, hfilt]
  · rw [hcalls₁, hcalls₂]
  · rfl
  · rw [hsteps₁, hsteps₂]

private theorem readLE_zero_of (m : Lantern.Reference.Memory) (a : Nat) :
    ∀ n, (∀ j < n, m (addr (a + j)) = 0#8) → readLE m a n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : (byteAt m a).toNat = 0 := by
      have hm0 := h 0 (Nat.zero_lt_succ n)
      simp only [Nat.add_zero] at hm0
      simp [byteAt, hm0]
    have hrest : readLE m (a + 1) n = 0 :=
      readLE_zero_of m (a + 1) n fun j hj => by
        rw [Nat.add_assoc]; exact h (1 + j) (by omega)
    simp [readLE, h0, hrest]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x100000, 0x101000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x300000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if (0x100000 ≤ p.toNat ∧ p.toNat < 0x100001) ∨
           (0x101000 ≤ p.toNat ∧ p.toNat < 0x101008) ∨
           (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008)
        then some (some Perm.rw, 0#8)
        else codeMem.cells p }
  have hcode : prog.CodeLoaded mem := by
    have hbase := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
    unfold Arm64.Program.CodeLoaded at hbase ⊢
    refine ⟨hbase.1, hbase.2.1, fun i hi => ?_⟩
    have hc := hbase.2.2 i hi
    have hlen : prog.code.length = 28 := by
      dsimp only [prog]; rw [ofWords_code_length, Array.length_toList, words0_size]
    have hi28 : i < 28 := by rw [hlen] at hi; exact hi
    have hnot : ¬((0x100000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x100001) ∨
       (0x101000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x101008) ∨
       (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by
      have hpn : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
        change (base + BitVec.ofNat 64 i).toNat = 0x400000 + i
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, base]
        rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
      rw [hpn]; omega
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
      mem, hnot, ite_false] at hc ⊢
    exact hc
  let st : Arm64.State :=
    { pc := base
      sp := sp
      regs := (((RegFile.empty.write 0#5 (addr a.flags)).write 1#5 (addr a.flagIndex)).write 2#5 (addr a.out))
      mem := mem
      status := .Running }
  let e : Env :=
    { state := st
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hflag0 : u64At mem.read8 a.flagIndex = 0 := by
    apply readLE_zero_of mem.read8 a.flagIndex 8
    intro j hj
    have hpn : (addr (a.flagIndex + j)).toNat = 0x101000 + j := by
      dsimp [a, addr]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hin : 0x101000 ≤ (addr (a.flagIndex + j)).toNat ∧ (addr (a.flagIndex + j)).toNat < 0x101008 := by
      rw [hpn]; omega
    change (match mem.cells (addr (a.flagIndex + j)) with | some (_, b) => b | none => 0#8) = 0#8
    have hcell : mem.cells (addr (a.flagIndex + j)) = some (some Perm.rw, 0#8) := by
      dsimp only [mem]; split; · rfl
      · next h => exact absurd (Or.inr (Or.inl hin)) h
    rw [hcell]
  refine ⟨e, mem.read8, a,
    ⟨by unfold Fits; decide, by decide, by unfold Fits; decide, by rw [hflag0]; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart; dsimp [a]; omega⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  refine
    { loaded := hcode
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, HasFlag.argsList] at hi; omega
      argFit := fun x hx => by
        unfold argsList HasFlag.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by
        simp only [stack, e, st, sp] at hp
        have hsp0 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
        rw [hsp0] at hp; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        simp only [image, Within, e, base] at *
        have hb : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
        rw [hb]; dsimp [a] at h1 h2; omega
      stackPerm := fun p hp => by
        simp only [stack, e, st, sp] at hp
        have hsp0 : (0x300000#64 : BitVec 64).toNat = 0x300000 := rfl
        rw [hsp0] at hp; omega
      readPerm := fun p hp => by
        have hrange : (0x100000 ≤ p.toNat ∧ p.toNat < 0x100001) ∨
            (0x101000 ≤ p.toNat ∧ p.toNat < 0x101008) := by
          rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; dsimp only [a] at h1 h2; exact ⟨h1, h2⟩
          · right; dsimp only [a] at h1 h2; exact ⟨h1, h2⟩
        have hm : mem.perm p = some Perm.rw ∧ mem.isLazyFree p = false := by
          rcases hrange with h1 | h2
          · simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, h1]; exact ⟨rfl, rfl⟩
          · simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, h2]; exact ⟨rfl, rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
          e, st, hm.1, hm.2, Perm.rw]
      writePerm := fun p hp => by
        obtain ⟨h1, h2⟩ := hp
        have hrange : 0x200000 ≤ p.toNat ∧ p.toNat < 0x200008 := by dsimp only [a] at h1 h2; exact ⟨h1, h2⟩
        have hm : mem.perm p = some Perm.rw ∧ mem.isLazyFree p = false := by
          simp [Arm64.Memory.perm, Arm64.Memory.isLazyFree, mem, hrange]; exact ⟨rfl, rfl⟩
        simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, e, st, hm.1, hm.2, Perm.rw] }

end Lantern.ARM64.lantern_has_flag
