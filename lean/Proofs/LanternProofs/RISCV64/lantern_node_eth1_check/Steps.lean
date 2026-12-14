import LanternProofs.RISCV64.lantern_node_eth1_check.Decode

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

def textBytes (p : Preset) (f : Fork) : Nat := (image p f).size

def linkedByte (p : Preset) (f : Fork) (i : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((image p f)[i]?.getD 0).toNat

def lHalf (p : Preset) (f : Fork) (off : Nat) : BitVec 16 :=
  (linkedByte p f (off + 1)).append (linkedByte p f off)

def lWord (p : Preset) (f : Fork) (off : Nat) : BitVec 32 :=
  (((linkedByte p f (off + 3)).append (linkedByte p f (off + 2))).append
    (linkedByte p f (off + 1))).append (linkedByte p f off)

def CodePlaced (p : Preset) (f : Fork) (base : Addr) (memory : Lantern.Reference.Memory) : Prop :=
  RAMWindow base (fetchBytes p f) ∧ base.toNat % 4 = 0 ∧
  ∀ i < textBytes p f, memory (base + BitVec.ofNat 64 i) = linkedByte p f i

theorem mask1_eq_of_even (a : Addr) (heven : a.toNat % 2 = 0) :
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


private theorem signExtend_idem_le {w1 w2 w3 : Nat} (h12 : w1 ≤ w2) (_hpos : 0 < w1) (x : BitVec w1) :
    (x.signExtend w2).signExtend w3 = x.signExtend w3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hi2 : i < w2
  · simp only [hi2, ↓reduceIte]
    by_cases hi1 : i < w1 <;> simp [hi1]
  · simp only [hi2, ↓reduceIte]
    have hnot1 : ¬(i < w1) := by omega
    simp only [hnot1, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hsub : w2 - 1 < w2 := by omega
    by_cases hlt : w2 - 1 < w1
    · have hw : w2 - 1 = w1 - 1 := by omega
      rw [hw]
      simp [show w1 - 1 < w2 by omega, show w1 - 1 < w1 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [hsub, hlt]


theorem canReadSpan_of_all {canRead : Addr → Nat → Bool}
    (a : Addr) (n : Nat) (h : ∀ j < n, canRead (a + BitVec.ofNat 64 j) 1 = true) :
    canReadSpan canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (a + 1#64) (fun j hj => ?_)⟩
    have ha : a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]; omega
    rw [ha]; exact h (j + 1) (by omega)


private theorem code_readValue_2 {p : Preset} {f : Fork} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p f base mem) {off : Nat} (hoff : off + 2 ≤ textBytes p f) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf p f off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, h0, h1]; rfl


private theorem code_readValue_4 {p : Preset} {f : Fork} {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced p f base mem) {off : Nat} (hoff : off + 4 ≤ textBytes p f) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord p f off := by
  rw [readValue_four, read32Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have h2 := hpl.2.2 (off + 2) (by omega)
  have h3 := hpl.2.2 (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, ha2, ha3, h0, h1, h2, h3]; rfl


private theorem fetch_map {p : Preset} {f : Fork} {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hwin : RAMWindow base (fetchBytes p f))
    (off size : Nat) (hoff : off + size ≤ fetchBytes p f) :
    canReadSpan canRead (base + BitVec.ofNat 64 off) size = true := by
  apply canReadSpan_of_all
  intro j hj
  apply him
  have hno := hwin.noWrap
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega


private theorem pc_mod2_off {base : Addr} (hba : base.toNat % 4 = 0)
    (hwin : RAMWindow base n) {off : Nat} (hoff : off < n) (hev : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hwin.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
  omega


private theorem rvc_pre {p : Preset} {f : Fork} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  have hle : textBytes p f + 2 ≤ fetchBytes p f := by unfold textBytes fetchBytes; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; exact pc_mod2_off hpl.2.1 hpl.1 (by omega) hev
  · rw [hpc]; exact hpl.1.offset (k := off) (size := 2) (by omega)
  · intro _; rw [hpc]; exact hpl.1.offset (k := off) (size := 4) (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 2 (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 4 (by omega)


private theorem base_pre {p : Preset} {f : Fork} {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ textBytes p f) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  have hle : textBytes p f ≤ fetchBytes p f := by unfold textBytes fetchBytes; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; exact pc_mod2_off hpl.2.1 hpl.1 (by omega) hev
  · rw [hpc]; exact hpl.1.offset (k := off) (size := 4) (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 4 (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 2 (by omega)
  · intro _; rw [hpc]
    have ha : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]; exact fetch_map him hpl.1 (off + 2) 2 (by omega)


private theorem exec_UTYPE_LUI (m : Lantern.Models.RISCV64.SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]


private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retireGpr {m : SailMachine} {s : CPU} (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)


private theorem retireExpandedJump {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := target } ∧ SystemRegistersAgree m m' := by
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  let after := writeGpr (setNextPC next target) 0#5 fall
  have hafter : after = setNextPC next target := by simp [after, writeGpr]
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩, ((SystemRegistersAgree.setNextPC m fall).trans (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target)⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    rw [show writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc = after from hafter.symm]
    rw [run_tick_pc after target (by rw [hafter]; exact lookup_setNextPC next target)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target))
  · exact hafter ▸ ((agree.regs.next fall).next target).setPC target
  · exact agree.ram.of_mem_eq (by rw [hafter]; rfl)

private theorem retireStore {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m'
        { s with
          pc := (cpuAdvance s 4).pc
          mem := fun p =>
            if p = a + 7#64 then v.extractLsb' 56 8
            else if p = a + 6#64 then v.extractLsb' 48 8
            else if p = a + 5#64 then v.extractLsb' 40 8
            else if p = a + 4#64 then v.extractLsb' 32 8
            else if p = a + 3#64 then v.extractLsb' 24 8
            else if p = a + 2#64 then v.extractLsb' 16 8
            else if p = a + 1#64 then v.extractLsb' 8 8
            else if p = a then v.extractLsb' 0 8
            else s.mem p } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ((SystemRegistersAgree.setNextPC m pc).trans (fun q _ => by rw [hregs])).trans (SystemRegistersAgree.setPC written pc)⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem retireExpandedGpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) ∧ SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ((SystemRegistersAgree.setNextPC m pc).trans (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc)⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (SailData.RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem step_lui17 {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ textBytes p f) (hev : off % 2 = 0)
    (word : BitVec 32) (imm : BitVec 20) (hw : lWord p f off = word) (hnrvc : isRVC (lHalf p f off) = false)
    (hboard : ScalarBoard m) (decode : (ext_decode word).run m = .ok (lui imm) m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (lui imm)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (lui imm)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported (lui imm)).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 ((imm +++ 0#12).signExtend 64)) := by
    simpa [lui] using exec_UTYPE_LUI next imm 17#5
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireGpr hagree hboard 4 (lui imm) 17#5 _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
    word hread4 hnrvc' (lui imm) decode hret, hb', hag', hsys⟩


theorem step_clui17 {canRead : Addr → Nat → Bool} (p : Preset) (f : Fork)
    (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (half : BitVec 16) (imm : BitVec 6) (hw : lHalf p f off = half) (hrvc : isRVC half = true)
    (hboard : ScalarBoard m) (decode : (ext_decode_compressed half).run m = .ok (clui imm) m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some (clui imm)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (clui imm)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm20 : BitVec 20 := imm.signExtend 20
  let exp : instruction := .Make_instruction_U (.UTYPE (imm20, .Regidx 17#5, .LUI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported (clui imm)).run next = .ok (.ExecuteAs exp) next := by
    dsimp only [clui, exp, imm20]
    simp [executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next 17#5 ((imm20 +++ 0#12).signExtend 64)) := by
    simpa [exp] using exec_UTYPE_LUI next imm20 17#5
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireExpandedGpr m s hagree hboard 2 (clui imm) exp 17#5 ((imm20 +++ 0#12).signExtend 64) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    half hread2 hrvc (clui imm) decode hret, hb', hag', hsys⟩


theorem step_i_addi {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ textBytes p f) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p f off = word) (hnrvc : isRVC (lHalf p f off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) ∧ SystemRegistersAgree m m' := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (s.reg rs1 + imm12.signExtend 64)) := by
    simpa [ins] using exec_ITYPE next s (hagree.regs.next pc') imm12 rs1 rd .ADDI
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireGpr hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag', hsys⟩


theorem step_c_add {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p f off = half) (hrvc : isRVC half = true)
    (rsd rs2 : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) ∧ SystemRegistersAgree m m' := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rsd, .Regidx rsd, .ADD))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rsd (s.reg rsd + s.reg rs2)) := by
    simpa [exp] using exec_RTYPE next s (hagree.regs.next pc') rs2 rsd rsd .ADD
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireExpandedGpr m s hagree hboard 2 ins exp rsd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag', hsys⟩


theorem step_i_ld_off {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ textBytes p f) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p f off = word) (hnrvc : isRVC (lHalf p f off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg rs1 + imm12.signExtend 64) 8)
    (hal : (s.reg rs1 + imm12.signExtend 64).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg rs1 + imm12.signExtend 64) 8 = true) :
    let ins := instruction.Make_instruction_L (.LOAD (imm12, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) ∧ SystemRegistersAgree m m' := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let pc' := (cpuAdvance s 4).pc
  let next := setNextPC m pc'
  have hexec : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (read64Mem s.mem (s.reg rs1 + imm12.signExtend 64))) := by
    have he := execute_LOAD8_RAM next s rs1 rd imm12
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) hwin hal hspan
    simpa [ins] using he
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireGpr hagree hboard 4 ins rd _ hexec
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread4 hnrvc' ins hdec hret, hb', hag', hsys⟩


theorem step_c_li {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p f off = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := instruction.Make_instruction_C (.C_LI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) ∧ SystemRegistersAgree m m' := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, zreg, .Regidx rd, .ADDI))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported ins).run next = .ok (.ExecuteAs exp) next := by
    simp [ins, exp, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]
  have hexec : (executeSupported exp).run next =
      .ok (.Retire_Success ()) (writeGpr next rd (imm.signExtend 64)) := by
    have he := exec_ITYPE next s (hagree.regs.next pc') (imm.signExtend 12) 0#5 rd .ADDI
    have hz : zreg = .Regidx 0#5 := rfl
    have h0 : s.reg 0#5 = 0#64 := rfl
    have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
      signExtend_idem_le (by decide) (by decide) imm
    simpa [exp, hz, h0, himm] using he
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireExpandedGpr m s hagree hboard 2 ins exp rd _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread2 hrvc ins hdec hret, hb', hag', hsys⟩


theorem step_ret {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (hw : lHalf p f off = 0x8082#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some cret) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s cret) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x8082#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let fall := (cpuAdvance s 2).pc
  let next := setNextPC m fall
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hexp : (executeSupported cret).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec := run_JALR_zero next s (hagree.regs.next fall)
    (hboard.of_system (SystemRegistersAgree.setNextPC m fall)) 1#5 0#5 fall (lookup_setNextPC m fall) hra_even
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireExpandedJump m s hagree hboard 2 cret exp (s.reg 1#5) hexp hexec
  have hcpu : { s with pc := s.reg 1#5 } = cpuStep s cret := by
    change { s with pc := s.reg 1#5 } = { s with pc := s.reg 1#5 &&& ~~~(1#64) }
    exact congrArg (fun pc => { s with pc := pc }) (mask1_eq_of_even _ hra_even).symm
  rw [hcpu] at hag'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x8082#16 hread2 (by decide) cret (decode_8082 m hboard) hret, hb', hag', hsys⟩


theorem step_store {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ textBytes p f) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord p f off = word) (hnrvc : isRVC (lHalf p f off) = false)
    (src : Reg) (imm : BitVec 12)
    (hdec : (ext_decode word).run m = .ok (st src imm) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 11#5 + imm.signExtend 64) 8)
    (hal : (s.reg 11#5 + imm.signExtend 64).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (st src imm)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (st src imm)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have hread4 : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have hnrvc' : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireStore m s hagree hboard src 11#5 imm hwin hal
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b
      word hread4 hnrvc' (st src imm) hdec hret, hb', hag', hsys⟩


private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { cpuAdvance s bytes with mem := store64Mem s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩,
    ((SystemRegistersAgree.setNextPC m pc).trans (fun q _ => by rw [hregs])).trans
      (SystemRegistersAgree.setPC written pc)⟩
  · dsimp only [next, pc] at hexpand hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem step_adjustSp {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p f off = half) (hrvc : isRVC half = true)
    (up : Bool)
    (hdec : (ext_decode_compressed half).run m = .ok (if up then release else alloc) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := if up then release else alloc
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) ∧ SystemRegistersAgree m m' := by
  intro ins
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm : BitVec 12 := if up then 96 else 0xfa0
  let expanded := addi 2 2 imm
  have expansion : (executeSupported ins).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc) := by
    cases up <;> rfl
  have sem := exec_ITYPE _ s (hagree.regs.next (cpuAdvance s 2).pc) imm 2#5 2#5 .ADDI
  obtain ⟨m', hret, hd, ha, hs⟩ := retireExpandedGpr m s hagree hboard 2 ins expanded 2
    (s.reg 2 + imm.signExtend 64) expansion sem
  have hex : cpuPut (cpuAdvance s 2) 2 (s.reg 2 + imm.signExtend 64) = cpuStep s ins := by
    cases up
    · change cpuPut _ 2 (s.reg 2 + (-96#64)) = cpuPut _ 2 (s.reg 2 - 96)
      rw [BitVec.sub_eq_add_neg]
      rfl
    · rfl
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread hrvc ins hdec hret,
    hd, hex ▸ ha, hs⟩

private theorem stackImmExtend (n : BitVec 6) :
    (zero_extend (n +++ 0#3) : BitVec 12).signExtend 64 = n.zeroExtend 64 <<< 3 := by
  revert n
  decide +kernel

theorem step_spLoad {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p f off = half) (hrvc : isRVC half = true)
    (n : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (spLoad n rd) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (win : RAMWindow (s.reg 2#5 + (n.zeroExtend 64 <<< 3)) 8)
    (hal : (s.reg 2#5 + (n.zeroExtend 64 <<< 3)).toNat % 8 = 0)
    (can : canReadSpan canRead (s.reg 2#5 + (n.zeroExtend 64 <<< 3)) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some (spLoad n rd)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (spLoad n rd)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm : BitVec 12 := zero_extend (n +++ 0#3)
  have immEq : imm.signExtend 64 = n.zeroExtend 64 <<< 3 := stackImmExtend n
  let ins := spLoad n rd
  let expanded := instruction.Make_instruction_L (.LOAD (imm, .Regidx 2#5, .Regidx rd, false, 8))
  let next := setNextPC m (cpuAdvance s 2).pc
  have expansion : (executeSupported ins).run next = .ok (.ExecuteAs expanded) next := rfl
  have hex := execute_LOAD8_RAM next s 2#5 rd imm
    (hboard.of_system (SystemRegistersAgree.setNextPC m _))
    (hagree.regs.next _) (hagree.ram.of_mem_eq rfl)
    (immEq.symm ▸ win) (immEq.symm ▸ hal) (immEq.symm ▸ can)
  obtain ⟨m', hret, hd, ha, hs⟩ := retireExpandedGpr m s hagree hboard 2 ins expanded rd
    (read64Mem s.mem (s.reg 2#5 + imm.signExtend 64)) expansion hex
  rw [immEq] at ha
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread hrvc ins hdec hret,
    hd, ha, hs⟩


theorem step_spStore {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ textBytes p f) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf p f off = half) (hrvc : isRVC half = true)
    (n : BitVec 6) (src : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (spStore n src) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (win : RAMWindow (s.reg 2#5 + (n.zeroExtend 64 <<< 3)) 8)
    (hal : (s.reg 2#5 + (n.zeroExtend 64 <<< 3)).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some (spStore n src)) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s (spStore n src)) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread : readValue s.mem s.pc 2 = half := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let imm : BitVec 12 := zero_extend (n +++ 0#3)
  have immEq : imm.signExtend 64 = n.zeroExtend 64 <<< 3 := stackImmExtend n
  let ins := spStore n src
  have expansion : (executeSupported ins).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := rfl
  obtain ⟨m', hret, hd, ha, sys⟩ := retire_store_8_expanded m s hagree hboard 2 ins src 2#5 imm
    (immEq.symm ▸ win) (immEq.symm ▸ hal) expansion
  rw [immEq] at ha
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4 half hread hrvc ins hdec hret,
    hd, ha, sys⟩

theorem step_compare {canRead : Addr → Nat → Bool}
    (p : Preset) (f : Fork) (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ textBytes p f) (hev : off % 2 = 0)
    (useSltu : Bool) (hnrvc : isRVC (lHalf p f off) = false)
    (hw : lWord p f off = if useSltu then 0x00603333#32 else 0x40728333#32)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced p f base s.mem)
    (him : ∀ q, Within base.toNat (fetchBytes p f) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    let ins := if useSltu then choose else compare
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s ins) ∧ SystemRegistersAgree m m' := by
  intro ins
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  let word : BitVec 32 := if useSltu then 0x00603333 else 0x40728333
  have hread : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have noRvc : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  have dec : (ext_decode word).run m = .ok ins m := by
    cases useSltu
    · exact decode_40728333 m hboard
    · exact decode_603333 m hboard
  let next := setNextPC m (cpuAdvance s 4).pc
  let v : Addr := if useSltu then (if (s.reg 0).toNat < (s.reg 6).toNat then 1 else 0) else s.reg 5 - s.reg 7
  have exec : (executeSupported ins).run next = .ok (.Retire_Success ()) (writeGpr next 6 v) := by
    cases useSltu
    · exact exec_RTYPE next s (hagree.regs.next _) 7#5 5#5 6#5 .SUB
    · exact exec_RTYPE next s (hagree.regs.next _) 6#5 0#5 6#5 .SLTU
  obtain ⟨m', hret, hb, ha, hs⟩ := retireGpr hagree hboard 4 ins 6 v exec
  have hcpu : cpuPut (cpuAdvance s 4) 6 v = cpuStep s ins := by cases useSltu <;> rfl
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 hmap4 hmap2a hmap2b word hread noRvc ins dec hret,
    hb, hcpu ▸ ha, hs⟩

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
