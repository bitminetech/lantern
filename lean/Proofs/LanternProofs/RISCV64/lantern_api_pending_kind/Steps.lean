import LanternProofs.RISCV64.lantern_api_pending_kind.Execution
import LanternProofs.RISCV64.lantern_node_pending.Steps

namespace Lantern.Proofs.RISCV64.lantern_api_pending_kind

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (Encoding addi cli cret decode_8082 decodeEncoding mask1_eq_of_even)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem decode_6110 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x6110#16).run m = .ok (loadOp) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_4509 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4509#16).run m = .ok (cli 10 2) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_42b9 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x42b9#16).run m = .ok (cli 5 14) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_00560a63 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x00560a63#32).run m = .ok (equalBranch) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_fb560513 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0xfb560513#32).run m = .ok (addi 10 12 0xfb5) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_04e00293 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x04e00293#32).run m = .ok (addi 5 0 78) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_00567463 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0x00567463#32).run m = .ok (builderBranch) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_ff160513 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode 0xff160513#32).run m = .ok (addi 10 12 0xff1) m := by
  unfold ext_decode encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m board.bare, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem decode_e188 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0xe188#16).run m = .ok (store) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

theorem decode_4501 (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed 0x4501#16).run m = .ok (cli 10 0) m := by
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, encdec_creg_backwards, Functions.xlen,
    Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m board.bare]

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


private theorem code_readValue_2 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 2 ≤ 32) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = lHalf off := by
  rw [readValue_two, read16Mem]
  have h0 := hpl.2.2 off (by omega)
  have h1 := hpl.2.2 (off + 1) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha1, h0, h1]; rfl


private theorem code_readValue_4 {base : Addr} {mem : Lantern.Reference.Memory}
    (hpl : CodePlaced base mem) {off : Nat} (hoff : off + 4 ≤ 32) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = lWord off := by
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


private theorem fetch_map {base : Addr} {canRead : Addr → Nat → Bool}
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hwin : RAMWindow base (32))
    (off size : Nat) (hoff : off + size ≤ 32) :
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


private theorem alignedFetch {base : Addr} {s : CPU} (hpl : CodePlaced base s.mem)
    (hpc : s.pc = base + addr off) (h : is_aligned_vaddr (.Virtaddr s.pc) 4 = true)
    (lim : off + 2 ≤ 32) : off + 4 ≤ 32 := by
  have align : s.pc.toNat % 4 = 0 := by
    simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at h
    change (↑s.pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at h
    rw [← Int.ofNat_tmod] at h
    exact Int.ofNat.inj h
  have hn := hpl.1.noWrap
  rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2^64)] at align
  have hb := hpl.2.1
  omega

private theorem rvc_pre {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ 32) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; exact pc_mod2_off hpl.2.1 hpl.1 (by omega) hev
  · rw [hpc]; exact hpl.1.offset (k := off) (size := 2) (by omega)
  · intro h; rw [hpc]; exact hpl.1.offset (k := off) (size := 4) (alignedFetch hpl hpc h hoff)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 2 (by omega)
  · intro h; rw [hpc]; exact fetch_map him hpl.1 off 4 (alignedFetch hpl hpc h hoff)


private theorem base_pre {base : Addr} {s : CPU} {canRead : Addr → Nat → Bool}
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ 32) (hev : off % 2 = 0) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc]; exact pc_mod2_off hpl.2.1 hpl.1 (by omega) hev
  · rw [hpc]; exact hpl.1.offset (k := off) (size := 4) (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 4 (by omega)
  · intro _; rw [hpc]; exact fetch_map him hpl.1 off 2 (by omega)
  · intro _; rw [hpc]
    have ha : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]; exact fetch_map him hpl.1 (off + 2) 2 (by omega)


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

private theorem retire_expanded_system {canRead : Addr → Nat → Bool} {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst expanded : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s k).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexpand, hexec, run_pure]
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


private theorem retire_branch_system {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } ∧ SystemRegistersAgree m m' := by
  dsimp only
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board bytes i cond target hexec
  refine ⟨m', hret, hb', hag', ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system agree hexec (lookup_setNextPC _ _) hret
      (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system agree hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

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

private theorem retireStore (m : SailMachine) (s : CPU)
    (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (aligned : (s.reg 11).toNat % 8 = 0) :
    ∃ m', (retireScalar 2 store).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s store) ∧
      SystemRegistersAgree m m' := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  let expanded : instruction := .Make_instruction_S (.STORE (0, .Regidx 10, .Regidx 11, 8))
  have expand : (executeSupported store).run next = .ok (.ExecuteAs expanded) next := rfl
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram⟩ :=
    execute_STORE8_RAM next s 10 11 0 boardNext regsNext ramNext (by simpa using win)
      (by simpa using aligned)
  have eval : (executeSupported expanded).run next = .ok (.Retire_Success ()) written := hexec
  have eqRegs := (SystemRegistersAgree.setNextPC m pc).trans
    (fun q _ => by rw [hregs])
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, eqRegs.trans (SystemRegistersAgree.setPC written pc)⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at expand eval
    simp only [expand, run_bind, eval, run_pure]
    rw [run_tick_pc _ pc (by rw [hregs]; exact lookup_setNextPC m pc)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · change RAMAgrees canRead (store64Mem s.mem (s.reg 11) (s.reg 10)) (setPC written pc)
    have hram' := hram.of_mem_eq (after := setPC written pc) rfl
    rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero] at hram'
    exact hram'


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

theorem step_i_addi {canRead : Addr → Nat → Bool}
    (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 32) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord off = word) (hnrvc : isRVC (lHalf off) = false)
    (imm12 : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode word).run m = .ok (.Make_instruction_I (.ITYPE (imm12, .Regidx rs1, .Regidx rd, .ADDI))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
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


theorem step_c_li {canRead : Addr → Nat → Bool}
    (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 32) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf off = half) (hrvc : isRVC half = true)
    (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed half).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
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
    (m : Lantern.Models.RISCV64.SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 32) (hev : off % 2 = 0)
    (half : BitVec 16) (hw : lHalf off = half) (short : isRVC half = true)
    (dec : (ext_decode_compressed half).run m = .ok cret m)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hra_even : (s.reg 1#5).toNat % 2 = 0) :
    ∃ m', stepScalar.run m = .ok (some cret) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s cret) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = half := by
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
    half hread2 short cret dec hret, hb', hag', hsys⟩


theorem step_load {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 2 ≤ 32) (hev : off % 2 = 0)
    (hw : lHalf off = 0x6110#16)
    (hboard : ScalarBoard m) (hagree : StateAgrees canRead m s)
    (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hwin : RAMWindow (s.reg 10) 8) (hal : (s.reg 10).toNat % 8 = 0)
    (hspan : canReadSpan canRead (s.reg 10) 8 = true) :
    ∃ m', stepScalar.run m = .ok (some loadOp) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s loadOp) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre hpl him hpc hoff hev
  have hread2 : readValue s.mem s.pc 2 = 0x6110#16 := by
    rw [hpc]; exact (code_readValue_2 hpl hoff).trans hw
  let exp : instruction := .Make_instruction_L (.LOAD (0, .Regidx 10, .Regidx 12, false, 8))
  let pc' := (cpuAdvance s 2).pc
  let next := setNextPC m pc'
  have hexp : (executeSupported loadOp).run next = .ok (.ExecuteAs exp) next := rfl
  have hexec : (executeSupported exp).run next = .ok (.Retire_Success ())
      (writeGpr next 12 (read64Mem s.mem (s.reg 10))) := by
    have he := execute_LOAD8_RAM next s 10 12 0
      (hboard.of_system (SystemRegistersAgree.setNextPC m pc'))
      (hagree.regs.next pc') (hagree.ram.of_mem_eq rfl) (by simpa using hwin)
      (by simpa using hal) (by simpa using hspan)
    simpa [exp] using he
  obtain ⟨m', hret, hb', hag', hsys⟩ := retireExpandedGpr m s hagree hboard 2 loadOp exp 12 _ hexp hexec
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hmap2 hmap4
    0x6110#16 hread2 (by decide) loadOp (decode_6110 m hboard) hret, hb', hag', hsys⟩

theorem step_equal {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 32) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord off = word) (hnrvc : isRVC (lHalf off) = false)
    (hdec : (ext_decode word).run m = .ok equalBranch m)
    (hb : ScalarBoard m) (ha : StateAgrees canRead m s) (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some equalBranch) m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuStep s equalBranch) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have rd : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have nr : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let nextPC := (cpuAdvance s 4).pc
  let next := setNextPC m nextPC
  have step := run_BTYPE_BEQ next s (ha.regs.next nextPC)
    (hb.of_system (SystemRegistersAgree.setNextPC m nextPC)) 12 5 20 (by decide) hm2
  have step' : (executeSupported equalBranch).run next =
      .ok (.Retire_Success ())
        (if decide (s.reg 12 = s.reg 5) then setNextPC next (s.pc + 20#64) else next) := by
    rw [show (20 : BitVec 13).signExtend 64 = 20#64 from rfl] at step
    simpa only [equalBranch, decide_eq_true_eq] using step
  obtain ⟨m', hr, hb', ha', hs⟩ := retire_branch_system m s ha hb 4 equalBranch
    (decide (s.reg 12 = s.reg 5)) (s.pc + 20#64) step'
  have cpu : {s with pc := if decide (s.reg 12 = s.reg 5) then s.pc + 20#64 else nextPC}
      = cpuStep s equalBranch := by
    change _ = { s with pc := if s.reg 12 = s.reg 5 then s.pc + 20#64 else nextPC }
    simp only [decide_eq_true_eq]
  rw [cpu] at ha'
  exact ⟨m', stepScalar_base m m' s ha hb hm2 hwin4 hmap4 hmap2a hmap2b
    word rd nr _ hdec hr, hb', ha', hs⟩

theorem step_builder {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (base : Addr)
    (off : Nat) (hoff : off + 4 ≤ 32) (hev : off % 2 = 0)
    (word : BitVec 32) (hw : lWord off = word) (hnrvc : isRVC (lHalf off) = false)
    (hdec : (ext_decode word).run m = .ok builderBranch m)
    (hb : ScalarBoard m) (ha : StateAgrees canRead m s) (hpl : CodePlaced base s.mem)
    (him : ∀ q, Within base.toNat (32) q → canRead q 1 = true)
    (hpc : s.pc = base + BitVec.ofNat 64 off) :
    ∃ m', stepScalar.run m = .ok (some builderBranch) m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuStep s builderBranch) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin4, hmap4, hmap2a, hmap2b⟩ := base_pre hpl him hpc hoff hev
  have rd : readValue s.mem s.pc 4 = word := by
    rw [hpc]; exact (code_readValue_4 hpl hoff).trans hw
  have nr : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, code_readValue_2 hpl (by omega)]; exact hnrvc
  let nextPC := (cpuAdvance s 4).pc
  let next := setNextPC m nextPC
  have step := run_BTYPE_BGEU next s (ha.regs.next nextPC)
    (hb.of_system (SystemRegistersAgree.setNextPC m nextPC)) 12 5 8 (by decide) hm2
  have step' : (executeSupported builderBranch).run next =
      .ok (.Retire_Success ())
        (if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then setNextPC next (s.pc + 8#64) else next) := by
    rw [show (8 : BitVec 13).signExtend 64 = 8#64 from rfl] at step
    simpa only [builderBranch, decide_eq_true_eq] using step
  obtain ⟨m', hr, hb', ha', hs⟩ := retire_branch_system m s ha hb 4 builderBranch
    (decide ((s.reg 5).toNat ≤ (s.reg 12).toNat)) (s.pc + 8#64) step'
  have cpu : {s with pc := if decide ((s.reg 5).toNat ≤ (s.reg 12).toNat) then s.pc + 8#64 else nextPC}
      = cpuStep s builderBranch := by
    change _ = { s with pc := if (s.reg 5).toNat ≤ (s.reg 12).toNat then s.pc + 8#64 else nextPC }
    simp only [decide_eq_true_eq]
  rw [cpu] at ha'
  exact ⟨m', stepScalar_base m m' s ha hb hm2 hwin4 hmap4 hmap2a hmap2b
    word rd nr _ hdec hr, hb', ha', hs⟩

theorem step_store (m : SailMachine) (s : CPU) (base : Addr)
    (board : ScalarBoard m) (agree : StateAgrees canRead m s)
    (placed : CodePlaced base s.mem) (readable : ∀ q, Within base.toNat 32 q → canRead q 1 = true)
    (pc : s.pc = base + addr 26) (win : RAMWindow (s.reg 11) 8)
    (aligned : (s.reg 11).toNat % 8 = 0) :
    ∃ m', stepScalar.run m = .ok (some store) m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuStep s store) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hm2, hwin2, hwin4, hmap2, hmap4⟩ := rvc_pre placed readable pc (by decide) (by decide)
  have hread : readValue s.mem s.pc 2 = 0xe188#16 := by
    rw [pc]; exact (code_readValue_2 placed (by decide : 26 + 2 ≤ 32)).trans (by decide)
  obtain ⟨m', ret, b, a, sys⟩ := retireStore m s agree board win aligned
  exact ⟨m', stepScalar_rvc m m' s agree board hm2 hwin2 hwin4 hmap2 hmap4 _ hread
    (by decide) store (decode_e188 m board) ret, b, a, sys⟩

end Lantern.Proofs.RISCV64.lantern_api_pending_kind
