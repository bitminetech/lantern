import LanternProofs.RISCV64.lantern_seen_bits_room.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_seen_bits_room

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_seen_bits_room
open Lantern.Reference Lantern.Reference.SeenBitsRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_app_store_slot (bytePermissions)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000

theorem decode (i : Fin 8) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed (atHalf i.val)).run m = .ok (atIns i.val) m := by
  rcases i with ⟨j, hj⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [atHalf, atIns, halfwords, instructions, ext_decode_compressed,
      encdec_compressed_backwards, encdec_reg_backwards, encdec_creg_backwards,
      run_andM, Functions.xlen, Functions.regidx_bit_width, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare,
      show zreg = .Regidx 0#5 from rfl,
      show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

theorem expand_run (i : Fin 8) (m : SailMachine) :
    (executeSupported (atIns i.val)).run m = .ok (.ExecuteAs (expand (atIns i.val))) m := by
  rcases i with ⟨j, hj⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr (offset i)

private theorem byteAddress {e : Env} {s : CPU} (hp : Placed e.canRead e.base s.mem)
    {off : Nat} (h : off < 26) : (e.base + addr off).toNat = e.base.toNat + off := by
  have hw := hp.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega)]

private theorem mappedSpan {e : Env} {s : CPU} (hp : Placed e.canRead e.base s.mem) {off n : Nat}
    (room : off + n ≤ 26) : canReadSpan e.canRead (e.base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hp.mapped _ (by unfold Within; rw [byteAddress hp (by omega)]; omega)

theorem stepAt {e : Env} {m m' : SailMachine} {s : CPU} {i : Fin 8}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (hp : Placed e.canRead e.base s.mem)
    (pc : s.pc = pcAt e i.val) (retired : (retireScalar 2 (atIns i.val)).run m = .ok true m') :
    stepScalar.run m = .ok (some (atIns i.val)) m' := by
  have size := i.isLt
  have hr : ∀ n ≤ 4, offset i.val + n ≤ 26 := by unfold offset; split <;> omega
  have hmax := hr 4 (by decide)
  have word : readValue s.mem s.pc 2 = atHalf i.val := by
    rw [pc, pcAt, ← objectEncoding i]
    simp only [readValue, halfAt]
    rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add,
      hp.loaded _ (by omega), hp.loaded _ (by omega)]
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, pcAt, byteAddress hp (by omega)]
    have := hp.aligned
    unfold offset; split <;> omega
  exact stepScalar_rvc m m' s ha hb even (pc ▸ hp.window.offset (hr 2 (by decide)))
    (fun _ => pc ▸ hp.window.offset (hr 4 (by decide)))
    (fun _ => pc ▸ mappedSpan hp (hr 2 (by decide))) (fun _ => pc ▸ mappedSpan hp (hr 4 (by decide)))
    _ word (compressed i) _ (decode i m hb) retired

def Retired (e : Env) (m : SailMachine) (s : CPU) (i : Fin 8) : Prop :=
  ∃ n, (retireScalar 2 (atIns i.val)).run m = .ok true n ∧ ScalarBoard n ∧
    StateAgrees e.canRead n (cpuStep s (atIns i.val)) ∧ SystemRegistersAgree m n

private theorem retireGpr {e : Env} {m : SailMachine} {s : CPU} (i : Fin 8)
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (d : Reg) (v : Addr)
    (exec : (executeSupported (expand (atIns i.val))).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) d v))
    (step : cpuStep s (atIns i.val) = setReg s d v) : Retired e m s i := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  let written := writeGpr next d v
  let n := setPC written pc
  have sys := ((SystemRegistersAgree.setNextPC m pc).trans (SystemRegistersAgree.writeGpr next d v)).trans
    (SystemRegistersAgree.setPC written pc)
  refine ⟨n, ?_, hb.of_system sys, ?_, sys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s ha.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [expand_run, run_bind, exec, run_pure]
    dsimp only [n, written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [step]
    unfold setReg
    refine ⟨?_, ?_⟩
    · have eq : { cpuPut s d v with pc := pc } = cpuPut (cpuAdvance s 2) d v := by
        unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
      rw [← eq]
      exact (RegistersAgree.put (ha.regs.next pc) d v).setPC pc
    · rw [cpuPut_mem, cpuAdvance_mem]
      exact ha.ram.of_mem_eq (by dsimp only [n, written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retireLd {e : Env} {m : SailMachine} {s : CPU} (i : Fin 8) (imm : BitVec 12) (d : Reg)
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m)
    (shape : expand (atIns i.val) = .Make_instruction_L (.LOAD (imm, .Regidx 10, .Regidx d, false, 8)))
    (win : RAMWindow (s.reg 10 + imm.signExtend 64) 8)
    (aligned : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0)
    (rd : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true) : Retired e m s i := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  apply retireGpr i ha hb d (read64Mem s.mem (s.reg 10 + imm.signExtend 64))
  · rw [shape]
    exact execute_LOAD8_RAM next s 10 d imm (hb.of_system (SystemRegistersAgree.setNextPC m pc))
      (ha.regs.next pc) (ha.ram.of_mem_eq rfl) win aligned rd
  · simp only [cpuStep, shape]

theorem retireSub {e : Env} {m : SailMachine} {s : CPU} (i : Fin 8)
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (shape : atIns i.val = sub) :
    Retired e m s i :=
  retireGpr i ha hb 13 (s.reg 13 - s.reg 12)
    (by rw [shape]; exact exec_RTYPE _ s (ha.regs.next _) 12 13 13 .SUB)
    (by rw [shape]; rfl)

theorem retireZero {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) : Retired e m s ⟨6, by decide⟩ := by
  apply retireGpr _ ha hb 10 0
  · have hz := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (ha.regs.next _) 0 0 10 .ADDI
    exact hz
  · rfl

theorem retireStore {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (win : RAMWindow (s.reg 11) 8)
    (aligned : (s.reg 11).toNat % 8 = 0) : Retired e m s ⟨5, by decide⟩ := by
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have hx : s.reg 11 + (0#12).signExtend 64 = s.reg 11 := BitVec.add_zero _
  have b := hb.of_system (SystemRegistersAgree.setNextPC m pc)
  obtain ⟨written, exec, regs, ram⟩ := execute_STORE8_RAM next s 13 11 0 b
    (ha.regs.next pc) (ha.ram.of_mem_eq rfl) (hx.symm ▸ win) (hx.symm ▸ aligned)
  let n := setPC written pc
  have sys : SystemRegistersAgree m n := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun rs => rs.get? r) regs)
  refine ⟨n, ?_, hb.of_system sys, ?_, sys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s ha.regs, run_set_next_pc, ← cpuAdvance_pc]
    have stored : expand (atIns 5) = .Make_instruction_S (.STORE (0, .Regidx 13, .Regidx 11, 8)) := rfl
    dsimp only [next, pc] at exec
    simp only [expand_run ⟨5, by decide⟩, run_bind, stored, exec, run_pure]
    dsimp only [n, pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [regs]; exact lookup_setNextPC m _)]
  · have hr := (RegistersAgree.of_regs_eq (ha.regs.next pc) regs).setPC pc
    exact ⟨⟨hr.pc, hr.gprs⟩, ram.of_mem_eq rfl⟩

theorem retireRet {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (aligned : (s.reg 1).toNat % 2 = 0) :
    Retired e m s ⟨7, by decide⟩ := by
  let pc := (cpuAdvance s 2).pc
  let dest := s.reg 1
  let next := setNextPC m pc
  let after := setNextPC next dest
  have exec := run_JALR_zero next s (ha.regs.next pc)
    (hb.of_system (SystemRegistersAgree.setNextPC m pc)) 1 0 pc (lookup_setNextPC m _) aligned
  have sys := ((SystemRegistersAgree.setNextPC m pc).trans (SystemRegistersAgree.setNextPC next dest)).trans
    (SystemRegistersAgree.setPC after dest)
  refine ⟨setPC after dest, ?_, hb.of_system sys, ?_, sys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s ha.regs, run_set_next_pc, ← cpuAdvance_pc]
    have jr : expand (atIns 7) = .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0)) := rfl
    have jexec : (executeSupported (expand (atIns 7))).run (setNextPC m (cpuAdvance s 2).pc) =
        .ok (.Retire_Success ()) after := by
      rw [jr]
      simpa [writeGpr, after, dest, next, pc] using exec
    simp only [expand_run ⟨7, by decide⟩, run_bind, jexec, run_pure]
    rw [run_tick_pc after dest (lookup_setNextPC next dest)]
  · exact ⟨((ha.regs.next pc).next dest).setPC dest, ha.ram.of_mem_eq rfl⟩

private theorem run_extM_ok (m : SailMachine) (b : ScalarBoard m) :
    (currentlyEnabled .Ext_M).run m = .ok true m := by
  rw [currentlyEnabled.eq_def]
  simp [hartSupports, run_map, run_andM, run_readRegister m b.misa] <;> rfl

private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hnz : s.reg rs2 ≠ 0#64) :
    let v : Addr := BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat)
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  have hnz_int : Sail.BitVec.toNatInt (s.reg rs2) ≠ (0 : Int) := by
    intro h0
    apply hnz
    apply BitVec.eq_of_toNat_eq
    exact Int.ofNat.inj h0
  have hdiv_lt : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (s.reg rs1).isLt
  have htrunc : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    apply BitVec.eq_of_toNat_eq
    have htdiv : Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2)) =
        (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) := by
      change Int.tdiv (Int.ofNat (s.reg rs1).toNat) (Int.ofNat (s.reg rs2).toNat) = _
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, ← Int.ofNat_tdiv]
    rw [htdiv]
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_zero, BitVec.toNat_ofInt]
    have hdiv_int : (((s.reg rs1).toNat / (s.reg rs2).toNat : Nat) : Int) <
        ((2 ^ (0 + 64 + 1) : Nat) : Int) := by
      exact_mod_cast Nat.lt_trans hdiv_lt (by decide)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hdiv_int, Int.toNat_natCast, Nat.mod_eq_of_lt hdiv_lt]
  simp [executeSupported, executeScalar, execute_DIV, run_map, run_readGpr m s hagree,
    run_writeGpr, hnz_int, Functions.not, htrunc, RETIRE_SUCCESS]

private theorem decode_divisor (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x14000613#32).run m = .ok divisor m := by
  unfold ext_decode encdec_backwards divisor
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem decode_divInst (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode 0x02c6d6b3#32).run m = .ok divInst m := by
  unfold ext_decode encdec_backwards divInst
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m b.bare, run_extM_ok m b,
    Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

theorem loaded_read2 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 24, m (base + addr i) = byte i)) {off : Nat} (ho : off + 2 ≤ 24) :
    readValue m (base + addr off) 2 = halfAt byte off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {m : Lantern.Reference.Memory} {base : Addr}
    (h : (∀ i < 24, m (base + addr i) = byte i)) {off : Nat} (ho : off + 4 ≤ 24) :
    readValue m (base + addr off) 4 = wordAt byte off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

private theorem fetchSpan {canRead : Addr → Nat → Bool} {base : Addr} {mem : Lantern.Reference.Memory}
    (hp : Placed canRead base mem) {off n : Nat} (room : off + n ≤ 26) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply hp.mapped
  have hw := hp.window.noWrap
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + j < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  omega

theorem step32 {canRead : Addr → Nat → Bool} {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 24)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (halfAt byte off) = false) (decode : (ext_decode (wordAt byte off)).run m = .ok i m)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := by
    rw [hpc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
    exact Nat.mod_eq_of_lt (by have := hpl.window.noWrap; omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; have hb := hpl.aligned; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset (by omega)
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl (by omega)) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

theorem wideDivisor {e : Env} {m : SailMachine} {s : CPU}
    (ag : StateAgrees e.canRead m s) (bd : ScalarBoard m) (hp : Placed e.canRead e.base s.mem)
    (hpc : s.pc = e.base + addr 6) :
    ∃ n, stepScalar.run m = .ok (some divisor) n ∧ ScalarBoard n ∧
      StateAgrees e.canRead n (cpuPut (cpuAdvance s 4) 12 320) ∧ SystemRegistersAgree m n := by
  obtain ⟨n, rt, hb, ha, sys⟩ := lantern_app_store_slot.retireGpr ag bd 4 divisor 12 320
    (exec_ITYPE _ s (ag.regs.next _) 320 0 12 .ADDI)
  exact ⟨n, step32 ag bd hp 6 (by decide) (by decide) hpc divisor (by decide) (decode_divisor m bd) rt,
    hb, ha, sys⟩

theorem wideDivide {e : Env} {m : SailMachine} {s : CPU}
    (ag : StateAgrees e.canRead m s) (bd : ScalarBoard m) (hp : Placed e.canRead e.base s.mem)
    (hpc : s.pc = e.base + addr 10) (hd : s.reg 12 = 320) :
    ∃ n, stepScalar.run m = .ok (some divInst) n ∧ ScalarBoard n ∧
      StateAgrees e.canRead n (cpuPut (cpuAdvance s 4) 13 (s.reg 13 / s.reg 12)) ∧
      SystemRegistersAgree m n := by
  have nz : s.reg 12 ≠ 0#64 := by rw [hd]; decide
  obtain ⟨n, rt, hb, ha, sys⟩ := lantern_app_store_slot.retireGpr ag bd 4 divInst 13
    (BitVec.ofNat 64 ((s.reg 13).toNat / (s.reg 12).toNat))
    (exec_DIVU _ s (ag.regs.next _) 12 13 13 nz)
  have eq : BitVec.ofNat 64 ((s.reg 13).toNat / (s.reg 12).toNat) = s.reg 13 / s.reg 12 := by
    rw [← BitVec.toNat_udiv, BitVec.ofNat_toNat]; rfl
  rw [eq] at ha
  exact ⟨n, step32 ag bd hp 10 (by decide) (by decide) hpc divInst (by decide) (decode_divInst m bd) rt,
    hb, ha, sys⟩

end Lantern.Proofs.RISCV64.lantern_seen_bits_room
