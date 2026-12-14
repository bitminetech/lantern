import LanternProofs.RISCV64.lantern_seen_root_room.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_seen_root_room

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Models.RISCV64.lantern_seen_root_room
open Lantern.Reference Lantern.Reference.SeenRootRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open lantern_app_store_slot (bytePermissions)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000

theorem decode (i : Fin 9) (m : SailMachine) (b : ScalarBoard m) :
    (ext_decode_compressed (atHalf i.val)).run m = .ok (atIns i.val) m := by
  rcases i with ⟨j, hj⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [atHalf, atIns, halfwords, instructions, ext_decode_compressed,
      encdec_compressed_backwards, encdec_reg_backwards, encdec_creg_backwards,
      run_andM, Functions.xlen, Functions.regidx_bit_width, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m b.bare,
      show zreg = .Regidx 0#5 from rfl,
      show ∀ r q : BitVec 5, ((.Regidx r : regidx) != .Regidx q) = (r != q) from fun _ _ => rfl]

theorem expand_run (i : Fin 9) (m : SailMachine) :
    (executeSupported (atIns i.val)).run m = .ok (.ExecuteAs (expand (atIns i.val))) m := by
  rcases i with ⟨j, hj⟩
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr (2 * i)

private theorem byteAddress {e : Env} {s : CPU} (hp : Placed e.canRead e.base s.mem)
    {off : Nat} (h : off < 20) : (e.base + addr off).toNat = e.base.toNat + off := by
  have hw := hp.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega)]

private theorem mappedSpan {e : Env} {s : CPU} (hp : Placed e.canRead e.base s.mem) {off n : Nat}
    (room : off + n ≤ 20) : canReadSpan e.canRead (e.base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hp.mapped _ (by unfold Within; rw [byteAddress hp (by omega)]; omega)

theorem stepAt {e : Env} {m m' : SailMachine} {s : CPU} {i : Fin 9}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (hp : Placed e.canRead e.base s.mem)
    (pc : s.pc = pcAt e i.val) (retired : (retireScalar 2 (atIns i.val)).run m = .ok true m') :
    stepScalar.run m = .ok (some (atIns i.val)) m' := by
  have size := i.isLt
  have hr : ∀ n ≤ 4, 2 * i.val + n ≤ 20 := by omega
  have word : readValue s.mem s.pc 2 = atHalf i.val := by
    rw [pc, pcAt, ← objectEncoding i]
    simp only [readValue, halfAt]
    rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add,
      hp.loaded _ (by omega), hp.loaded _ (by omega)]
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, pcAt, byteAddress hp (by omega)]
    have := hp.aligned
    omega
  exact stepScalar_rvc m m' s ha hb even (pc ▸ hp.window.offset (hr 2 (by decide)))
    (fun _ => pc ▸ hp.window.offset (hr 4 (by decide)))
    (fun _ => pc ▸ mappedSpan hp (hr 2 (by decide))) (fun _ => pc ▸ mappedSpan hp (hr 4 (by decide)))
    _ word (compressed i) _ (decode i m hb) retired

def Retired (e : Env) (m : SailMachine) (s : CPU) (i : Fin 9) : Prop :=
  ∃ n, (retireScalar 2 (atIns i.val)).run m = .ok true n ∧ ScalarBoard n ∧
    StateAgrees e.canRead n (cpuStep s (atIns i.val)) ∧ SystemRegistersAgree m n

private theorem retireGpr {e : Env} {m : SailMachine} {s : CPU} (i : Fin 9)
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

theorem retireLd {e : Env} {m : SailMachine} {s : CPU} (i : Fin 9) (imm : BitVec 12) (d : Reg)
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

theorem retireSub {e : Env} {m : SailMachine} {s : CPU} (i : Fin 9)
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (shape : atIns i.val = sub) :
    Retired e m s i :=
  retireGpr i ha hb 13 (s.reg 13 - s.reg 12)
    (by rw [shape]; exact exec_RTYPE _ s (ha.regs.next _) 12 13 13 .SUB)
    (by rw [shape]; rfl)

theorem retireShr {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) : Retired e m s ⟨3, by decide⟩ :=
  retireGpr _ ha hb 13 (s.reg 13 >>> (7 : Nat))
    (exec_SHIFTIOP _ s (ha.regs.next _) 7 13 13 .SRLI) rfl

theorem retireZero {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) : Retired e m s ⟨7, by decide⟩ := by
  apply retireGpr _ ha hb 10 0
  · have hz := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (ha.regs.next _) 0 0 10 .ADDI
    exact hz
  · rfl

theorem retireStore {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (win : RAMWindow (s.reg 11) 8)
    (aligned : (s.reg 11).toNat % 8 = 0) : Retired e m s ⟨6, by decide⟩ := by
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
    have stored : expand (atIns 6) = .Make_instruction_S (.STORE (0, .Regidx 13, .Regidx 11, 8)) := rfl
    dsimp only [next, pc] at exec
    simp only [expand_run ⟨6, by decide⟩, run_bind, stored, exec, run_pure]
    dsimp only [n, pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [regs]; exact lookup_setNextPC m _)]
  · have hr := (RegistersAgree.of_regs_eq (ha.regs.next pc) regs).setPC pc
    exact ⟨⟨hr.pc, hr.gprs⟩, ram.of_mem_eq rfl⟩

theorem retireRet {e : Env} {m : SailMachine} {s : CPU}
    (ha : StateAgrees e.canRead m s) (hb : ScalarBoard m) (aligned : (s.reg 1).toNat % 2 = 0) :
    Retired e m s ⟨8, by decide⟩ := by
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
    have jr : expand (atIns 8) = .Make_instruction_J (.JALR (0, .Regidx 1, .Regidx 0)) := rfl
    have jexec : (executeSupported (expand (atIns 8))).run (setNextPC m (cpuAdvance s 2).pc) =
        .ok (.Retire_Success ()) after := by
      rw [jr]
      simpa [writeGpr, after, dest, next, pc] using exec
    simp only [expand_run ⟨8, by decide⟩, run_bind, jexec, run_pure]
    rw [run_tick_pc after dest (lookup_setNextPC next dest)]
  · exact ⟨((ha.regs.next pc).next dest).setPC dest, ha.ram.of_mem_eq rfl⟩

end Lantern.Proofs.RISCV64.lantern_seen_root_room
