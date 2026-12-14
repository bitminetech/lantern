import LanternProofs.RISCV64.lantern_can_builder_cover_bid.System

/-! Compressed instructions that allocate, save, restore and release the 112-byte frame. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 16384

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Reference (Memory Within Fits addr u64At)

abbrev loadSlot (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_LDSP (off, .Regidx r))

abbrev saveSlot (off : BitVec 6) (r : Reg) : instruction :=
  .Make_instruction_C (.C_SDSP (off, .Regidx r))

abbrev adjustFrame (off : BitVec 6) : instruction :=
  .Make_instruction_C (.C_ADDI16SP off)

private theorem readCompressed {l : Placement} {p : Preset} {s : CPU}
    (hp : l.Valid p) (hload : CallerCodePlaced l p s.mem) (off : Nat)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (heven : off % 2 = 0)
    (hwithin : off + 2 ≤ (objectBytes p).size)
    (hw : BitVec 16) (hword : (linkedByte p l.upperImmediate l.lowerImmediate (off + 1)).append
      (linkedByte p l.upperImmediate l.lowerImmediate off) = hw) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧ RAMWindow s.pc 4 ∧
    readValue s.mem s.pc 2 = hw := by
  have hfetch : off + 4 ≤ fetchBytes p := by unfold fetchBytes; omega
  have hsize : l.caller.toNat + fetchBytes p ≤ 0x100000000 := hp.1.2
  have hbase := hp.2.2.1
  have hoff : off < 2 ^ 64 := by omega
  have hsum : l.caller.toNat + off < 2 ^ 64 := by omega
  rw [hpc]
  refine ⟨?_, hp.1.offset (by omega), hp.1.offset hfetch, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hsum]
    omega
  · rw [readValue_code_2 s l.caller _ _ off (by omega) hload, hword]

theorem stepCompressed {l : Placement} {p : Preset} {m m' : SailMachine} {s : CPU}
    (hp : l.Valid p) (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (off : Nat)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 off) (heven : off % 2 = 0)
    (hwithin : off + 2 ≤ (objectBytes p).size) (hw : BitVec 16)
    (hword : (linkedByte p l.upperImmediate l.lowerImmediate (off + 1)).append
      (linkedByte p l.upperImmediate l.lowerImmediate off) = hw)
    (hc : isRVC hw = true) (i : instruction) (hdec : (ext_decode_compressed hw).run m = .ok i m)
    (hret : (retireScalar 2 i).run m = .ok true m') : stepScalar.run m = .ok (some i) m' := by
  obtain ⟨hal, hr2, hr4, hread⟩ := readCompressed hp hload off hpc heven hwithin hw hword
  exact stepScalar_rvc m m' s agree board hal hr2 (fun _ => hr4)
    (fun _ => canReadSpan_of_ramWindow _ _ hr2) (fun _ => canReadSpan_of_ramWindow _ _ hr4)
    hw hread hc i hdec hret

private theorem stackImm (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm
  decide +kernel

private theorem zeroExtendSlot (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by
  revert x
  decide +kernel

private theorem spReg : sp = .Regidx 2#5 := rfl

/-- Retire a compressed load from the ABI frame, preserving the CPU view of all RAM. -/
theorem retireLoadSlot (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (off : BitVec 6) (r : Reg)
    (hwin : RAMWindow (s.reg 2#5 + (off +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (off +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 (loadSlot off r)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s (loadSlot off r)) ∧ SystemRegistersAgree m m' := by
  let imm := 0#3 +++ (off +++ 0#3)
  let i := instruction.Make_instruction_L (.LOAD (imm, .Regidx 2#5, .Regidx r, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have heq : imm.signExtend 64 = (off +++ 0#3).zeroExtend 64 := stackImm off
  have hexpand : (executeSupported (loadSlot off r)).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, spReg, zeroExtendSlot, i, imm]
    rfl
  have hwin' : RAMWindow (s.reg 2#5 + imm.signExtend 64) 8 := heq.symm ▸ hwin
  have hal' : (s.reg 2#5 + imm.signExtend 64).toNat % 8 = 0 := heq.symm ▸ hal
  have hret := execute_LOAD8_RAM next s 2#5 r imm
    (board.of_system (SystemRegistersAgree.setNextPC m _)) (agree.regs.next _)
    (agree.ram.of_mem_eq rfl) hwin' hal' (canReadSpan_of_ramWindow _ _ hwin')
  obtain ⟨m', h, hb, ha, hsys⟩ := retireExpandedGpr m s agree board 2 (loadSlot off r) i r _ hexpand hret
  refine ⟨m', h, hb, ?_, hsys⟩
  simpa only [CalleeTrace.cpuStep, loadSlot, heq] using ha

/-- Retire a compressed store to the ABI frame, preserving every other byte. -/
theorem retireSaveSlot (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (off : BitVec 6) (r : Reg)
    (hwin : RAMWindow (s.reg 2#5 + (off +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (off +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 (saveSlot off r)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s (saveSlot off r)) ∧ SystemRegistersAgree m m' := by
  let imm := 0#3 +++ (off +++ 0#3)
  let i := instruction.Make_instruction_S (.STORE (imm, .Regidx r, .Regidx 2#5, 8))
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have heq : imm.signExtend 64 = (off +++ 0#3).zeroExtend 64 := stackImm off
  have hexpand : (executeSupported (saveSlot off r)).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, spReg, zeroExtendSlot, i, imm]
    rfl
  have hwin' : RAMWindow (s.reg 2#5 + imm.signExtend 64) 8 := heq.symm ▸ hwin
  have hal' : (s.reg 2#5 + imm.signExtend 64).toNat % 8 = 0 := heq.symm ▸ hal
  have hb := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have hregs := agree.regs.next pc
  obtain ⟨written, hexec, hr, hram⟩ := execute_STORE8_RAM next s r 2#5 imm hb hregs
    (agree.ram.of_mem_eq rfl) hwin' hal'
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro reg hreg
    exact (SystemRegistersAgree.setPC written pc reg hreg).trans (congrArg (fun rs => rs.get? reg) hr)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ?_, hsys⟩
  · have hexec' : (executeSupported i).run next = .ok (.Retire_Success ()) written := hexec
    dsimp only [next, pc] at hexec' hexpand
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexpand, hexec', run_pure]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hr]; exact lookup_setNextPC m _)]
  · refine ⟨⟨((RegistersAgree.of_regs_eq hregs hr).setPC pc).pc,
      ((RegistersAgree.of_regs_eq hregs hr).setPC pc).gprs⟩, ?_⟩
    change RAMAgrees ramWindowPred (store64Mem s.mem (s.reg 2#5 + imm.signExtend 64) (s.reg r)) written at hram
    rw [heq] at hram
    exact hram.of_mem_eq (after := setPC written pc) rfl

/-- Retire either signed stack-pointer adjustment used by the caller. -/
theorem retireAdjustFrame (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (off : BitVec 6) :
    ∃ m', (retireScalar 2 (adjustFrame off)).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s (adjustFrame off)) ∧ SystemRegistersAgree m m' := by
  let imm := ((off +++ 0#4).signExtend 12)
  let i := instruction.Make_instruction_I (.ITYPE (imm, .Regidx 2#5, .Regidx 2#5, .ADDI))
  let next := setNextPC m (cpuAdvance s 2).pc
  have hexpand : (executeSupported (adjustFrame off)).run next = .ok (.ExecuteAs i) next := by
    simp only [executeSupported, executeScalar, spReg, i, imm, sign_extend,
      Sail.BitVec.signExtend]
    rfl
  have heq : ∀ x : BitVec 6, ((x +++ 0#4).signExtend 12).signExtend 64 = (x +++ 0#4).signExtend 64 := by
    decide +kernel
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireExpandedGpr m s agree board 2 (adjustFrame off) i 2#5 _ hexpand
    (exec_ITYPE next s (agree.regs.next _) imm 2#5 2#5 .ADDI)
  exact ⟨m', hr, hb, by simpa only [CalleeTrace.cpuStep, adjustFrame, imm, heq] using ha, hsys⟩


private theorem runZca (s : SailMachine)
    (hm : s.regs.get? .misa = some 0x800000000014112d) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s := by
  have hc : (currentlyEnabled .Ext_C).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]
    simp [hartSupports, run_map, run_andM, Functions.xlen, Functions.not, run_readRegister s hm]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hc, hartSupports, run_andM, run_map]

private theorem decodeReg (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem decodeZeroReg : zreg = .Regidx 0#5 := rfl

private theorem decodeRegBne (r q : BitVec 5) :
    ((.Regidx r : regidx) != .Regidx q) = (r != q) := rfl

local macro "decodeFrame" "(" s:term "," b:term ")" : tactic =>
  `(tactic| (
    change (encdec_compressed_backwards _).run $s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) [run_andM, decodeReg, decodeZeroReg, sp, zero_extend,
      Sail.BitVec.zeroExtend, decodeRegBne, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      runZca $s ($b).misa]))

def slotRegister (k : Nat) : Reg :=
  ([1#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5] : List Reg)[k]?.getD 0

private def saveWord (k : Nat) : BitVec 16 :=
  ([0xe806, 0xec26, 0xf04a, 0xf44e, 0xf852, 0xfc56, 0xe0da, 0xe4de, 0xe8e2, 0xece6, 0xf0ea]
    : List (BitVec 16))[k]?.getD 0

private def loadWord (k : Nat) : BitVec 16 :=
  ([0x60c2, 0x64e2, 0x7902, 0x79a2, 0x7a42, 0x7ae2, 0x6b06, 0x6ba6, 0x6c46, 0x6ce6, 0x7d06]
    : List (BitVec 16))[k]?.getD 0

abbrev frameSlot (k : Nat) : BitVec 6 := BitVec.ofNat 6 (k + 2)

private theorem slotCases (k : Nat) (hk : k < 11) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
    k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega

set_option linter.unusedSimpArgs false in
private theorem decodeEnter (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x7159#16).run s = .ok (adjustFrame 0x39#6) s := by
  decodeFrame (s, b)

set_option linter.unusedSimpArgs false in
private theorem decodeLeave (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x6165#16).run s = .ok (adjustFrame 7#6) s := by
  decodeFrame (s, b)

abbrev frameReturn : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

set_option linter.unusedSimpArgs false in
private theorem decodeReturn (s : SailMachine) (b : ScalarBoard s) :
    (ext_decode_compressed 0x8082#16).run s = .ok frameReturn s := by
  decodeFrame (s, b)

set_option linter.unusedSimpArgs false in
private theorem decodeSave (s : SailMachine) (b : ScalarBoard s) (k : Nat) (hk : k < 11) :
    (ext_decode_compressed (saveWord k)).run s = .ok (saveSlot (frameSlot k) (slotRegister k)) s := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [saveWord, slotRegister, frameSlot] <;> decodeFrame (s, b)

set_option linter.unusedSimpArgs false in
private theorem decodeLoad (s : SailMachine) (b : ScalarBoard s) (k : Nat) (hk : k < 11) :
    (ext_decode_compressed (loadWord k)).run s = .ok (loadSlot (frameSlot k) (slotRegister k)) s := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [loadWord, slotRegister, frameSlot] <;> decodeFrame (s, b)

/-- The three emitted epilogues share their instructions and differ only by address. -/
inductive Epilogue
  | returned
  | overflow
  | invalidIndex

def epilogueOffset : Preset → Epilogue → Nat
  | .mainnet, .returned => 0xc6
  | .mainnet, .overflow => 0xe2
  | .mainnet, .invalidIndex => 0xfe
  | .minimal, .returned => 0xbe
  | .minimal, .overflow => 0xda
  | .minimal, .invalidIndex => 0xf6

abbrev linkedHalf (l : Placement) (p : Preset) (off : Nat) : BitVec 16 :=
  (linkedByte p l.upperImmediate l.lowerImmediate (off + 1)).append
    (linkedByte p l.upperImmediate l.lowerImmediate off)

local macro "checkFrameBytes" : tactic =>
  `(tactic| (
    simp (disch := decide) only [linkedHalf, linkedByte, callOffset, epilogueOffset, ite_eq_right, ite_eq_left]
    decide +kernel))

private theorem enterWord (l : Placement) (p : Preset) :
    linkedHalf l p 0 = 0x7159#16 := by cases p <;> checkFrameBytes

private theorem saveWordAt (l : Placement) (p : Preset) (k : Nat) (hk : k < 11) :
    linkedHalf l p (2 + 2 * k) = saveWord k := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> checkFrameBytes

private theorem loadWordAt (l : Placement) (p : Preset) (exit : Epilogue) (k : Nat) (hk : k < 11) :
    linkedHalf l p (epilogueOffset p exit + 2 * k) = loadWord k := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases p <;> cases exit <;> checkFrameBytes

private theorem leaveWord (l : Placement) (p : Preset) (exit : Epilogue) :
    linkedHalf l p (epilogueOffset p exit + 22) = 0x6165#16 := by cases p <;> cases exit <;> checkFrameBytes

private theorem returnWord (l : Placement) (p : Preset) (exit : Epilogue) :
    linkedHalf l p (epilogueOffset p exit + 24) = 0x8082#16 := by cases p <;> cases exit <;> checkFrameBytes

private theorem returnMask (a : Addr) (heven : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : a[0] = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    simp [h0]
  · simp [hi0, hi]

/-- Retire the final compressed return to the saved link register. -/
theorem retireFrameReturn (m : SailMachine) (s : CPU) (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (heven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', (retireScalar 2 frameReturn).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s frameReturn) ∧ SystemRegistersAgree m m' := by
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  let expanded := instruction.Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexpand : (executeSupported frameReturn).run next = .ok (.ExecuteAs expanded) next := rfl
  have hexec := run_JALR_zero next s (agree.regs.next fall)
    (board.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) heven
  obtain ⟨m', hret, hb, ha⟩ :=
    retire_jump_expanded m s agree board 2 frameReturn expanded (s.reg 1#5) hexpand hexec
  have hcpu : CalleeTrace.cpuStep s frameReturn = { s with pc := s.reg 1#5 &&& ~~~(1 : Addr) } := rfl
  rw [hcpu, returnMask _ heven]
  exact ⟨m', hret, hb, ha, retireExpandedKeepsSystem agree hexpand hexec (lookup_setNextPC _ _) hret
    ((SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setNextPC next _))⟩

/-- Retire the frame allocation instruction in the actual linked caller. -/
theorem stepFrameEnter {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (b : ScalarBoard m) (a : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (hpc : s.pc = l.caller) :
    ∃ m', stepScalar.run m = .ok (some (adjustFrame 0x39#6)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s (adjustFrame 0x39#6)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireAdjustFrame m s b a 0x39#6
  refine ⟨m', ?_, hb, ha, hsys⟩
  exact stepCompressed hp b a hload 0 (by simpa using hpc) (by decide) (by cases p <;> decide)
    0x7159#16 (enterWord l p) (by decide) _ (decodeEnter m b) hr

/-- Retire each of the eleven linked compressed saves before the argument preparation. -/
theorem stepFrameSave {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (b : ScalarBoard m) (a : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (k : Nat) (hk : k < 11)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (2 + 2 * k))
    (hwin : RAMWindow (s.reg 2#5 + (frameSlot k +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (frameSlot k +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let i := saveSlot (frameSlot k) (slotRegister k)
    ∃ m', stepScalar.run m = .ok (some i) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s i) ∧ SystemRegistersAgree m m' := by
  have hsize : 24 ≤ (objectBytes p).size := by cases p <;> decide
  have hrvc : isRVC (saveWord k) = true := by
    rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireSaveSlot m s b a (frameSlot k) (slotRegister k) hwin hal
  exact ⟨m', stepCompressed hp b a hload _ hpc (by omega) (by omega) _
    (saveWordAt l p k hk) hrvc _ (decodeSave m b k hk) hr, hb, ha, hsys⟩

/-- Retire the matching restores at any of the three epilogue placements. -/
theorem stepFrameLoad {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (b : ScalarBoard m) (a : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (exit : Epilogue) (k : Nat) (hk : k < 11)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 2 * k))
    (hwin : RAMWindow (s.reg 2#5 + (frameSlot k +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (frameSlot k +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let i := loadSlot (frameSlot k) (slotRegister k)
    ∃ m', stepScalar.run m = .ok (some i) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s i) ∧ SystemRegistersAgree m m' := by
  have hsize : epilogueOffset p exit + 26 ≤ (objectBytes p).size := by cases p <;> cases exit <;> decide
  have heven : epilogueOffset p exit % 2 = 0 := by cases p <;> cases exit <;> decide
  have hrvc : isRVC (loadWord k) = true := by
    rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireLoadSlot m s b a (frameSlot k) (slotRegister k) hwin hal
  exact ⟨m', stepCompressed hp b a hload _ hpc (by omega) (by omega) _
    (loadWordAt l p exit k hk) hrvc _ (decodeLoad m b k hk) hr, hb, ha, hsys⟩

/-- Retire the restoration of the stack pointer at the selected epilogue. -/
theorem stepFrameLeave {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (b : ScalarBoard m) (a : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (exit : Epilogue)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 22)) :
    ∃ m', stepScalar.run m = .ok (some (adjustFrame 7#6)) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (CalleeTrace.cpuStep s (adjustFrame 7#6)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha, hsys⟩ := retireAdjustFrame m s b a 7#6
  refine ⟨m', ?_, hb, ha, hsys⟩
  exact stepCompressed hp b a hload _ hpc (by cases p <;> cases exit <;> decide)
    (by cases p <;> cases exit <;> decide) _ (leaveWord l p exit) (by decide) _ (decodeLeave m b) hr

/-- Retire the literal final compressed return and end the caller walk. -/
theorem stepFrameReturn {l : Placement} {p : Preset} {m : SailMachine} {s : CPU}
    (hp : l.Valid p) (b : ScalarBoard m) (a : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (exit : Epilogue)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 24))
    (heven : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', CalleeTrace.SailDWalk ramWindowPred 0 m s m' (CalleeTrace.cpuStep s frameReturn)
      [CalleeTrace.mkEvent s frameReturn] ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, _, ha, hsys⟩ := retireFrameReturn m s b a heven
  exact ⟨m', .done rfl (stepCompressed hp b a hload _ hpc (by cases p <;> cases exit <;> decide)
    (by cases p <;> cases exit <;> decide) _ (returnWord l p exit) (by decide) _ (decodeReturn m b) hr)
    rfl ha, hsys⟩


def slotAddr (base : Addr) (k : Nat) : Addr :=
  base + (frameSlot k +++ 0#3).zeroExtend 64

private theorem slotNeZero (k : Nat) (hk : k < 11) : slotRegister k ≠ 0#5 := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem slotNeSp (k : Nat) (hk : k < 11) : slotRegister k ≠ 2#5 := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem slotInjective {j k : Nat} (hj : j < 11) (hk : k < 11)
    (heq : slotRegister j = slotRegister k) : j = k := by
  have h : ∀ j k : Fin 11, slotRegister j = slotRegister k → j = k := by decide +kernel
  exact congrArg Fin.val (h ⟨j, hj⟩ ⟨k, hk⟩ heq)

private theorem slotOffset (k : Nat) (hk : k < 11) :
    (frameSlot k +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 (8 * (k + 2)) := by
  rcases slotCases k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem slotWindow (base : Addr) (hframe : RAMWindow base 112) (hal : base.toNat % 8 = 0)
    (k : Nat) (hk : k < 11) : RAMWindow (slotAddr base k) 8 ∧ (slotAddr base k).toNat % 8 = 0 := by
  unfold slotAddr
  rw [slotOffset k hk]
  constructor
  · exact hframe.offset (by omega)
  · have hlimit := hframe.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (k + 2) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + 8 * (k + 2) < 2 ^ 64 by omega)]
    omega

private theorem loadFrameRegs (s : CPU) (k : Nat) (hk : k < 11) (r : Reg) :
    (CalleeTrace.cpuStep s (loadSlot (frameSlot k) (slotRegister k))).reg r =
      if r = slotRegister k then read64Mem s.mem (slotAddr (s.reg 2#5) k) else s.reg r := by
  change (cpuPut (cpuAdvance s 2) (slotRegister k) (read64Mem s.mem (slotAddr (s.reg 2#5) k))).reg r = _
  by_cases h : r = (0 : Reg)
  · subst r
    have hz : ¬(0 : Reg) = slotRegister k := Ne.symm (slotNeZero k hk)
    rw [cpuPut_reg, ite_eq_left rfl, ite_eq_right hz]
    rfl
  · rw [cpuPut_reg, ite_eq_right h, cpuAdvance_reg]

def frameAccesses (store : Bool) (base : Addr) (k n : Nat) : List DataAccess :=
  (List.range' k n).map (fun j => ⟨store, slotAddr base j, 8⟩)

/-- Program counters for a consecutive sequence of compressed frame instructions. -/
def framePCs (caller : Addr) (start first count : Nat) : List Addr :=
  (List.range' first count).map (fun j => caller + BitVec.ofNat 64 (start + 2 * j))

def epiloguePCs (l : Placement) (p : Preset) (exit : Epilogue) : List Addr :=
  let start := epilogueOffset p exit
  framePCs l.caller start 0 11 ++
    [l.caller + BitVec.ofNat 64 (start + 22), l.caller + BitVec.ofNat 64 (start + 24)]

private structure RestoredSlots (l : Placement) (p : Preset) (exit : Epilogue)
    (k n : Nat) (m : SailMachine) (s : CPU) (mf : SailMachine) (f : CPU) (evs : List Event) : Prop where
  board : ScalarBoard mf
  agree : StateAgrees ramWindowPred mf f
  system : SystemRegistersAgree m mf
  pc : f.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 2 * (k + n))
  mem : f.mem = s.mem
  sp : f.reg 2#5 = s.reg 2#5
  regs : ∀ r, (∀ j, k ≤ j → j < k + n → slotRegister j ≠ r) → f.reg r = s.reg r
  slot : ∀ j, k ≤ j → j < k + n →
    f.reg (slotRegister j) = read64Mem s.mem (slotAddr (s.reg 2#5) j)
  walk : ∀ mg g tail, CalleeTrace.SailDWalk ramWindowPred 0 mf f mg g tail →
    CalleeTrace.SailDWalk ramWindowPred 0 m s mg g (evs ++ tail)
  accesses : evs.flatMap Event.accesses = frameAccesses false (s.reg 2#5) k n
  spTrace : ∀ e ∈ evs, e.sp = s.reg 2#5 ∧ e.target = none
  len : evs.length = n
  pcs : evs.map Event.pc = framePCs l.caller (epilogueOffset p exit) k n

private theorem restoreSlots {l : Placement} {p : Preset} (exit : Epilogue) (n k : Nat)
    (hn : k + n ≤ 11) (m : SailMachine) (s : CPU) (hp : l.Valid p) (b : ScalarBoard m)
    (a : StateAgrees ramWindowPred m s) (hload : CallerCodePlaced l p s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 2 * k))
    (hram : RAMWindow (s.reg 2#5) 112) (hal : (s.reg 2#5).toNat % 8 = 0) :
    ∃ mf f evs, RestoredSlots l p exit k n m s mf f evs := by
  induction n generalizing k m s with
  | zero =>
    exact ⟨m, s, [], ⟨b, a, .refl m, hpc, rfl, rfl, fun _ _ => rfl,
      fun _ hj hstop => False.elim (by omega), fun _ _ _ h => h, rfl,
      fun _ he => False.elim (List.not_mem_nil he), rfl, rfl⟩⟩
  | succ n ih =>
    have hk : k < 11 := by omega
    let i := loadSlot (frameSlot k) (slotRegister k)
    let s' := CalleeTrace.cpuStep s i
    have hwindow := slotWindow (s.reg 2#5) hram hal k hk
    obtain ⟨m', hs, hb, ha, hsys⟩ := stepFrameLoad hp b a hload exit k hk hpc hwindow.1 hwindow.2
    have hsp : s'.reg 2#5 = s.reg 2#5 := by
      rw [loadFrameRegs s k hk, ite_eq_right (Ne.symm (slotNeSp k hk))]
    have hmem : s'.mem = s.mem := cpuPut_mem _ _ _
    have hpc' : s'.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 2 * (k + 1)) := by
      change (cpuPut (cpuAdvance s 2) _ _).pc = _
      rw [cpuPut_pc, cpuAdvance_pc, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hload' : CallerCodePlaced l p s'.mem := hmem.symm ▸ hload
    obtain ⟨mf, f, evs, hf⟩ := ih (k + 1) (by omega) m' s' hb ha hload' hpc' (hsp.symm ▸ hram) (hsp.symm ▸ hal)
    have hkadd : k + 1 + n = k + (n + 1) := by omega
    refine ⟨mf, f, CalleeTrace.mkEvent s i :: evs,
      ⟨hf.board, hf.agree, hsys.trans hf.system, by simpa only [hkadd] using hf.pc, hf.mem.trans hmem, hf.sp.trans hsp,
        ?_, ?_, ?_, ?_, ?_, by rw [List.length_cons, hf.len], ?_⟩⟩
    · intro r hr
      rw [hf.regs r (fun j hj hn' => hr j (by omega) (by omega))]
      rw [loadFrameRegs s k hk, ite_eq_right (Ne.symm (hr k (by omega) (by omega)))]
    · intro j hj hn'
      by_cases he : j = k
      · subst j
        rw [hf.regs _ (fun q hq hq' h => by have := slotInjective (by omega) hk h; omega),
          loadFrameRegs s k hk, ite_eq_left rfl]
      · rw [hf.slot j (by omega) (by omega), hmem, hsp]
    · intro mg g tail h
      exact .step rfl rfl hs rfl ha (hf.walk mg g tail h)
    · rw [List.flatMap_cons, hf.accesses, hsp]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl, rfl⟩
      · obtain ⟨h, htarget⟩ := hf.spTrace e he
        exact ⟨h.trans hsp, htarget⟩
    · change s.pc :: evs.map Event.pc = _
      rw [hpc, hf.pcs]
      rfl

/-- Run a complete linked epilogue on the restored frame, retaining the three
possible embedded return addresses and their exact Sail traces. -/
theorem runEpilogue {l : Placement} {p : Preset} (exit : Epilogue)
    (m : SailMachine) (s : CPU) (hp : l.Valid p) (b : ScalarBoard m)
    (a : StateAgrees ramWindowPred m s) (hload : CallerCodePlaced l p s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit))
    (hram : RAMWindow (s.reg 2#5) 112) (hal : (s.reg 2#5).toNat % 8 = 0)
    (heven : (read64Mem s.mem (slotAddr (s.reg 2#5) 0)).toNat % 2 = 0) :
    ∃ m' f evs,
      CalleeTrace.SailDWalk ramWindowPred 0 m s m' f evs ∧
      f.pc = read64Mem s.mem (slotAddr (s.reg 2#5) 0) ∧ f.mem = s.mem ∧
      f.reg 2#5 = s.reg 2#5 + 112#64 ∧
      (∀ r, r ≠ 2#5 → (∀ j < 11, slotRegister j ≠ r) → f.reg r = s.reg r) ∧
      (∀ j < 11, f.reg (slotRegister j) = read64Mem s.mem (slotAddr (s.reg 2#5) j)) ∧
      evs.flatMap Event.accesses = frameAccesses false (s.reg 2#5) 0 11 ∧
      (∀ e ∈ evs, (e.sp = s.reg 2#5 ∨ e.sp = s.reg 2#5 + 112#64) ∧ e.target = none) ∧
      evs.length = 13 ∧ SystemRegistersAgree m m' ∧ evs.map Event.pc = epiloguePCs l p exit := by
  obtain ⟨ml, sl, restored, h⟩ :=
    restoreSlots exit 11 0 (by decide) m s hp b a hload (by simpa using hpc) hram hal
  obtain ⟨ma, hr, hb, ha, hadjSys⟩ := stepFrameLeave hp h.board h.agree (h.mem.symm ▸ hload) exit h.pc
  let sa := CalleeTrace.cpuStep sl (adjustFrame 7#6)
  have hsaPC : sa.pc = l.caller + BitVec.ofNat 64 (epilogueOffset p exit + 24) := by
    change (cpuPut (cpuAdvance sl 2) _ _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have hsaMem : sa.mem = s.mem := (cpuPut_mem _ _ _).trans h.mem
  have hsaSp : sa.reg 2#5 = s.reg 2#5 + 112#64 := by
    change (cpuPut (cpuAdvance sl 2) 2#5 (sl.reg 2#5 + 112#64)).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, h.sp]
  have hsaReg (r : Reg) (hr : r ≠ 2#5) : sa.reg r = sl.reg r := by
    change (cpuPut (cpuAdvance sl 2) _ (sl.reg 2#5 + 112#64)).reg r = _
    exact reg_writeRegCpu_other _ hr _
  have hra : sa.reg 1#5 = read64Mem s.mem (slotAddr (s.reg 2#5) 0) :=
    (hsaReg 1#5 (by decide)).trans (h.slot 0 (by decide) (by decide))
  obtain ⟨mf, hreturn, hretSys⟩ := stepFrameReturn hp hb ha (hsaMem.symm ▸ hload) exit hsaPC (hra.symm ▸ heven)
  let tail := [CalleeTrace.mkEvent sl (adjustFrame 7#6), CalleeTrace.mkEvent sa frameReturn]
  let f := CalleeTrace.cpuStep sa frameReturn
  have hfpc : f.pc = read64Mem s.mem (slotAddr (s.reg 2#5) 0) := by
    change sa.reg 1#5 &&& ~~~(1 : Addr) = _
    rw [hra, returnMask _ heven]
  refine ⟨mf, f, restored ++ tail, h.walk _ _ _ (.step rfl rfl hr rfl ha hreturn), hfpc, hsaMem, hsaSp,
    ?_, ?_, ?_, ?_, ?_, (h.system.trans hadjSys).trans hretSys, ?_⟩
  · intro r hr hnone
    exact (hsaReg r hr).trans (h.regs r (fun j _ hj => hnone j hj))
  · intro j hj
    exact (hsaReg (slotRegister j) (slotNeSp j hj)).trans (h.slot j (by omega) hj)
  · rw [List.flatMap_append, h.accesses]
    exact List.append_nil _
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨hs, ht⟩ := h.spTrace e he
      exact ⟨Or.inl hs, ht⟩
    · simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨Or.inl h.sp, rfl⟩
      · exact ⟨Or.inr hsaSp, rfl⟩
  · rw [List.length_append, h.len]
    rfl
  · rw [List.map_append, h.pcs]
    change framePCs l.caller (epilogueOffset p exit) 0 11 ++ [sl.pc, sa.pc] = _
    rw [h.pc, hsaPC]
    rfl


theorem slotToNat (base : Addr) (hframe : RAMWindow base 112) (k : Nat) (hk : k < 11) :
    (slotAddr base k).toNat = base.toNat + 8 * (k + 2) := by
  have hlimit := hframe.2
  unfold slotAddr
  rw [slotOffset k hk, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * (k + 2) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + 8 * (k + 2) < 2 ^ 64 by omega)]

theorem slotInside {base q : Addr} (hframe : RAMWindow base 112) {k : Nat} (hk : k < 11)
    (hq : Within (slotAddr base k).toNat 8 q) : Within base.toNat 112 q := by
  unfold Within at hq ⊢
  rw [slotToNat base hframe k hk] at hq
  omega

private theorem slotsSeparate {base q : Addr} (hframe : RAMWindow base 112) {j k : Nat}
    (hj : j < 11) (hk : k < 11) (h : j ≠ k) :
    Within (slotAddr base j).toNat 8 q → ¬Within (slotAddr base k).toNat 8 q := by
  unfold Within
  rw [slotToNat base hframe j hj, slotToNat base hframe k hk]
  omega

theorem read64OnSpan {old new : Memory} {base : Addr} (hfit : Fits base.toNat 8)
    (h : ∀ q, Within base.toNat 8 q → new q = old q) :
    read64Mem new base = read64Mem old base := by
  have hb : addr base.toNat = base := by simp [addr]
  have heq (j : Nat) (hj : j < 8) :
      new (base + BitVec.ofNat 64 j) = old (base + BitVec.ofNat 64 j) := by
    apply h
    have hh := addr_within_sub (base := base.toNat) (off := 0) hfit (by decide : 0 + 8 ≤ 8) hj
    simpa only [Nat.add_zero, hb] using hh
  have h0 := heq 0 (by decide)
  rw [BitVec.add_zero] at h0
  simp only [read64Mem, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide),
    heq 4 (by decide), heq 5 (by decide), heq 6 (by decide), heq 7 (by decide)]

theorem readSlotOnSpan {old new : Memory} {base : Addr} (hframe : RAMWindow base 112)
    (j : Nat) (hj : j < 11)
    (h : ∀ q, Within (slotAddr base j).toNat 8 q → new q = old q) :
    read64Mem new (slotAddr base j) = read64Mem old (slotAddr base j) := by
  apply read64OnSpan
  · unfold Fits
    rw [slotToNat base hframe j hj]
    have := hframe.2
    omega
  · exact h

private theorem readStoreSlot (base : Addr) (hframe : RAMWindow base 112)
    (old : Memory) (k : Nat) (hk : k < 11) (v : Addr) :
    read64Mem (store64Mem old (slotAddr base k) v) (slotAddr base k) = v := by
  let addrK := slotAddr base k
  have hfit : Fits addrK.toNat 8 := by
    change (slotAddr base k).toNat + 8 ≤ 2 ^ 64
    rw [slotToNat base hframe k hk]
    have := hframe.2
    omega
  have haddr : addr addrK.toNat = addrK := by simp [addr]
  change read64Mem (store64Mem old addrK v) addrK = v
  rw [← haddr, read64Mem_eq_ofNat_u64At _ _ hfit, u64At_store64Mem _ _ _ hfit]
  simp

private theorem storeSlotOutside (base : Addr) (hframe : RAMWindow base 112)
    (old : Memory) (k : Nat) (hk : k < 11) (v q : Addr)
    (hq : ¬Within (slotAddr base k).toNat 8 q) : store64Mem old (slotAddr base k) v q = old q := by
  let addrK := slotAddr base k
  have hfit : Fits addrK.toNat 8 := by
    change (slotAddr base k).toNat + 8 ≤ 2 ^ 64
    rw [slotToNat base hframe k hk]
    have := hframe.2
    omega
  have haddr : addr addrK.toNat = addrK := by simp [addr]
  change store64Mem old addrK v q = old q
  exact (congrArg (fun a => store64Mem old a v q) haddr).symm.trans
    (store64Mem_outside old addrK.toNat v hfit q hq)

private structure SavedSlots (l : Placement) (k n : Nat)
    (m : SailMachine) (s : CPU) (mf : SailMachine) (f : CPU) (evs : List Event) : Prop where
  board : ScalarBoard mf
  agree : StateAgrees ramWindowPred mf f
  system : SystemRegistersAgree m mf
  pc : f.pc = l.caller + BitVec.ofNat 64 (2 + 2 * (k + n))
  regs : ∀ r, f.reg r = s.reg r
  other : ∀ q, (∀ j, k ≤ j → j < k + n → ¬Within (slotAddr (s.reg 2#5) j).toNat 8 q) →
    f.mem q = s.mem q
  slot : ∀ j, k ≤ j → j < k + n → read64Mem f.mem (slotAddr (s.reg 2#5) j) = s.reg (slotRegister j)
  walk : ∀ mg g tail, CalleeTrace.SailDWalk ramWindowPred 0 mf f mg g tail →
    CalleeTrace.SailDWalk ramWindowPred 0 m s mg g (evs ++ tail)
  accesses : evs.flatMap Event.accesses = frameAccesses true (s.reg 2#5) k n
  spTrace : ∀ e ∈ evs, e.sp = s.reg 2#5 ∧ e.target = none
  len : evs.length = n
  pcs : evs.map Event.pc = framePCs l.caller 2 k n

private theorem saveSlots {l : Placement} {p : Preset} (n k : Nat) (hn : k + n ≤ 11)
    (m : SailMachine) (s : CPU) (hp : l.Valid p) (b : ScalarBoard m)
    (a : StateAgrees ramWindowPred m s) (hload : CallerCodePlaced l p s.mem)
    (hpc : s.pc = l.caller + BitVec.ofNat 64 (2 + 2 * k))
    (hram : RAMWindow (s.reg 2#5) 112) (hal : (s.reg 2#5).toNat % 8 = 0)
    (hsep : ∀ q < (objectBytes p).size,
      ¬Within (s.reg 2#5).toNat 112 (l.caller + BitVec.ofNat 64 q)) :
    ∃ mf f evs, SavedSlots l k n m s mf f evs := by
  induction n generalizing k m s with
  | zero =>
    exact ⟨m, s, [], ⟨b, a, .refl m, hpc, fun _ => rfl, fun _ _ => rfl,
      fun _ hj hstop => False.elim (by omega), fun _ _ _ h => h, rfl,
      fun _ he => False.elim (List.not_mem_nil he), rfl, rfl⟩⟩
  | succ n ih =>
    have hk : k < 11 := by omega
    let i := saveSlot (frameSlot k) (slotRegister k)
    let s' := CalleeTrace.cpuStep s i
    have hwindow := slotWindow (s.reg 2#5) hram hal k hk
    obtain ⟨m', hs, hb, ha, hsys⟩ := stepFrameSave hp b a hload k hk hpc hwindow.1 hwindow.2
    have hregs (r : Reg) : s'.reg r = s.reg r := rfl
    have hmem : s'.mem = store64Mem s.mem (slotAddr (s.reg 2#5) k) (s.reg (slotRegister k)) := rfl
    have hpc' : s'.pc = l.caller + BitVec.ofNat 64 (2 + 2 * (k + 1)) := by
      change (cpuAdvance s 2).pc = _
      rw [cpuAdvance_pc, hpc, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    have hload' : CallerCodePlaced l p s'.mem := by
      intro q hq
      rw [hmem, storeSlotOutside _ hram _ _ hk]
      · exact hload q hq
      · exact fun h => hsep q hq (slotInside hram hk h)
    have hsp := hregs 2#5
    obtain ⟨mf, f, evs, hf⟩ := ih (k + 1) (by omega) m' s' hb ha hload' hpc'
      (hsp.symm ▸ hram) (hsp.symm ▸ hal) (hsp.symm ▸ hsep)
    have hkadd : k + 1 + n = k + (n + 1) := by omega
    refine ⟨mf, f, CalleeTrace.mkEvent s i :: evs,
      ⟨hf.board, hf.agree, hsys.trans hf.system, by simpa only [hkadd] using hf.pc, fun r => (hf.regs r).trans (hregs r),
        ?_, ?_, ?_, ?_, ?_, by rw [List.length_cons, hf.len], ?_⟩⟩
    · intro q hq
      rw [hf.other q (fun j hj hn' h => hq j (by omega) (by omega) (hsp ▸ h)),
        hmem, storeSlotOutside _ hram _ _ hk _ _ (hq k (by omega) (by omega))]
    · intro j hj hn'
      by_cases he : j = k
      · subst j
        rw [readSlotOnSpan hram k hk (fun q hq => hf.other q (fun j hmin hmax h =>
          slotsSeparate hram hk (by omega) (by omega) hq (hsp ▸ h))), hmem, readStoreSlot _ hram _ _ hk]
      · have hj11 : j < 11 := by omega
        rw [← hsp, hf.slot j (by omega) (by omega), hregs]
    · intro mg g tail h
      exact .step rfl rfl hs rfl ha (hf.walk mg g tail h)
    · rw [List.flatMap_cons, hf.accesses, hsp]
      rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨rfl, rfl⟩
      · obtain ⟨h, htarget⟩ := hf.spTrace e he
        exact ⟨h.trans hsp, htarget⟩
    · change s.pc :: evs.map Event.pc = _
      rw [hpc, hf.pcs]
      rfl

/-- Execute the linked frame prefix up to the argument moves, with exact
preservation outside the eleven saved words. -/
theorem runPrologue {l : Placement} {p : Preset} (m : SailMachine) (s : CPU)
    (hp : l.Valid p) (b : ScalarBoard m) (a : StateAgrees ramWindowPred m s)
    (hload : CallerCodePlaced l p s.mem) (hpc : s.pc = l.caller)
    (hram : RAMWindow (s.reg 2#5 - 112#64) 112) (hal : (s.reg 2#5 - 112#64).toNat % 8 = 0)
    (hsep : ∀ q < (objectBytes p).size, ¬Within (s.reg 2#5 - 112#64).toNat 112
      (l.caller + BitVec.ofNat 64 q)) :
    ∃ mf f evs, ScalarBoard mf ∧ StateAgrees ramWindowPred mf f ∧
      f.pc = l.caller + 24#64 ∧ f.reg 2#5 = s.reg 2#5 - 112#64 ∧
      (∀ r ≠ 2#5, f.reg r = s.reg r) ∧
      (∀ q, ¬Within (s.reg 2#5 - 112#64).toNat 112 q → f.mem q = s.mem q) ∧
      (∀ j < 11, read64Mem f.mem (slotAddr (f.reg 2#5) j) = s.reg (slotRegister j)) ∧
      (∀ mg g tail, CalleeTrace.SailDWalk ramWindowPred 0 mf f mg g tail →
        CalleeTrace.SailDWalk ramWindowPred 0 m s mg g (evs ++ tail)) ∧
      evs.flatMap Event.accesses = frameAccesses true (f.reg 2#5) 0 11 ∧
      (∀ e ∈ evs, (e.sp = s.reg 2#5 ∨ e.sp = f.reg 2#5) ∧ e.target = none) ∧
      evs.length = 12 ∧ SystemRegistersAgree m mf ∧
      evs.map Event.pc = l.caller :: framePCs l.caller 2 0 11 := by
  obtain ⟨m', hr, hb, ha, hentSys⟩ := stepFrameEnter hp b a hload hpc
  let s' := CalleeTrace.cpuStep s (adjustFrame 0x39#6)
  have hsp : s'.reg 2#5 = s.reg 2#5 - 112#64 := by
    change (cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (-112#64 : Addr))).reg 2#5 = _
    rw [cpuPut_reg, ite_eq_right (by decide), ite_eq_left rfl, BitVec.sub_eq_add_neg]
  have hregs (r : Reg) (hr : r ≠ 2#5) : s'.reg r = s.reg r := by
    change (cpuPut (cpuAdvance s 2) _ _).reg r = _
    exact reg_writeRegCpu_other _ hr _
  have hm : s'.mem = s.mem := cpuPut_mem _ _ _
  have hpc' : s'.pc = l.caller + BitVec.ofNat 64 (2 + 2 * 0) := by
    change (cpuPut (cpuAdvance s 2) _ _).pc = _
    rw [cpuPut_pc, cpuAdvance_pc, hpc]
  obtain ⟨mf, f, saved, h⟩ := saveSlots 11 0 (by decide) m' s' hp hb ha (hm.symm ▸ hload) hpc'
      (hsp.symm ▸ hram) (hsp.symm ▸ hal) (hsp.symm ▸ hsep)
  refine ⟨mf, f, CalleeTrace.mkEvent s (adjustFrame 0x39#6) :: saved, h.board, h.agree, h.pc,
    (h.regs _).trans hsp, ?_, ?_, ?_, ?_, ?_, ?_, by rw [List.length_cons, h.len], hentSys.trans h.system, ?_⟩
  · intro r hr'
    exact (h.regs r).trans (hregs r hr')
  · intro q hq
    rw [h.other q (fun j _ hj hv => hq (hsp ▸ slotInside (hsp.symm ▸ hram) hj hv)), hm]
  · intro j hj
    rw [h.regs 2#5, h.slot j (by omega) hj, hregs _ (slotNeSp j hj)]
  · intro mg g tail htail
    exact .step rfl rfl hr rfl ha (h.walk mg g tail htail)
  · rw [List.flatMap_cons, h.accesses, h.regs 2#5]
    rfl
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨Or.inl rfl, rfl⟩
    · obtain ⟨hs, ht⟩ := h.spTrace e he
      exact ⟨Or.inr (hs.trans (h.regs 2#5).symm), ht⟩

  · change s.pc :: saved.map Event.pc = _
    rw [hpc, h.pcs]

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
