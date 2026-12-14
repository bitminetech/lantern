import LanternProofs.RISCV64.lantern_committee_cache_init.Program
import LanternProofs.RISCV64.lantern_committee_cache_size.Machine
import LanternProofs.RISCV64.lantern_seen_size.Retire

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open lantern_committee_cache_size (iFrame iSave iLoad iBaseMain iBaseMinimal iBaseLow iNot iLimit
  iOverflow iSuccess iRestore iUnframe iReturn)

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_S (.SHIFTIOP (v, .Regidx rs, .Regidx rd, .SLLI)) =>
    cpuPut (cpuAdvance s 4) rd (s.reg rs <<< v.toNat)
  | .Make_instruction_B (.BTYPE (v, .Regidx rs2, .Regidx rs1, .BNE)) =>
    if s.reg rs1 ≠ s.reg rs2 then {s with pc := s.pc + v.signExtend 64} else cpuAdvance s 4
  | i => lantern_committee_cache_size.cpuStep s i

abbrev accesses := lantern_committee_cache_size.accesses
abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep ramWindowPred

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : CommitteeCacheInit.Args) : Prop :=
  Admissible (CommitteeCacheInit.argsList a) 32 (CommitteeCacheInit.readable m a) (CommitteeCacheInit.writable m a) e m ∧
  ScalarBoard e.sail ∧ StateAgrees ramWindowPred e.sail e.cpu ∧
  CodePlaced e.base a.preset ∧ CodeLoaded e.base a.preset e.cpu.mem ∧
  e.base.toNat % 4 = 0 ∧ e.textBytes = fetchSize a.preset ∧ e.entryOffset = 0 ∧
  RAMWindow (addr a.validators) 8 ∧ RAMWindow (addr a.cache) a.extent

def exec (e : Env) (f : Final) (run : Lantern.Contract.Run) : Prop :=
  ∃ es, SailWalk e.sail e.cpu f.sail f.cpu es ∧ run = project e f.cpu es

def scalarMachine : Lantern.Contract.Machine CommitteeCacheInit.Args where
  Env := Env
  Final := Final
  admissible := admitted
  stack := stack
  exec := exec
  returned := lantern_committee_cache_size.returned
  samePublic := SamePublic

/-- The machine always uses the pinned Sail execution relation on its entry state. -/
structure MachineEnv where
  raw : Env

abbrev MachineEnv.sail (e : MachineEnv) := e.raw.sail
abbrev MachineEnv.cpu (e : MachineEnv) := e.raw.cpu
abbrev MachineEnv.execRun (_e : MachineEnv) := SailWalk

def machine : Lantern.Contract.Machine CommitteeCacheInit.Args where
  Env := MachineEnv
  Final := Final
  admissible e := admitted e.raw
  stack e := stack e.raw
  exec e := exec e.raw
  returned e := scalarMachine.returned e.raw
  samePublic e f := SamePublic e.raw f.raw

theorem machineAdmitted (e : Env) (m : Lantern.Reference.Memory) (a : CommitteeCacheInit.Args) :
    machine.admissible ⟨e⟩ m a ↔ admitted e m a := Iff.rfl

def stepBound (_ : Lantern.Reference.Memory) (_ : CommitteeCacheInit.Args) : Nat := 40

theorem pcEven {base : Addr} {p : Preset} {off : Nat}
    (hplaced : CodePlaced base p) (hbase : base.toNat % 4 = 0)
    (hoff : off < fetchSize p) (hev : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hn : base.toNat + fetchSize p ≤ 2 ^ 64 := hplaced.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega)]
  omega

theorem rvc_fetch_pre {base : Addr} {p : Preset} {s : CPU} {off : Nat}
    (hplaced : CodePlaced base p) (hbase : base.toNat % 4 = 0)
    (hload : CodeLoaded base p s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ byteCount p) (hev : off % 2 = 0)
    {hw : BitVec 16} (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧ isRVC hw = true := by
  have hle := byteCount_le_fetchSize p
  have hwin2 : RAMWindow (base + BitVec.ofNat 64 off) 2 := hplaced.offset (by omega)
  have hwin4 (hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
      RAMWindow (base + BitVec.ofNat 64 off) 4 := by
    apply hplaced.offset
    cases p
    · change off + 2 ≤ 88 at hfit
      change off + 4 ≤ 88
      have hf : base.toNat + 88 ≤ 2 ^ 64 := hplaced.noWrap
      have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
          Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq, hnat] at hal
      have hm : (Int.ofNat (base.toNat + off)).tmod (Int.ofNat 4) = Int.ofNat ((base.toNat + off) % 4) :=
        (Int.ofNat_tmod _ _).symm
      change (Int.ofNat (base.toNat + off)).tmod (Int.ofNat 4) = 0 at hal
      rw [hm] at hal
      have hsum : (base.toNat + off) % 4 = 0 := Int.ofNat.inj hal
      omega
    · change off + 2 ≤ 86 at hfit
      change off + 4 ≤ 88
      omega
  rw [hpc]
  refine ⟨pcEven hplaced hbase (by omega) hev, hwin2, hwin4, fun _ => canReadSpan_of_ramWindow _ _ hwin2,
    fun hal => canReadSpan_of_ramWindow _ _ (hwin4 hal), ?_, hrvc⟩
  rw [← hhw]
  exact Mem.readValue_code_2 s base (byteCount p) (linkedByte p) off (by omega) hload

theorem base_fetch_pre {base : Addr} {p : Preset} {s : CPU} {off : Nat}
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0)
    (hload : CodeLoaded base p s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    canReadSpan ramWindowPred s.pc 4 = true ∧
    canReadSpan ramWindowPred s.pc 2 = true ∧
    canReadSpan ramWindowPred (s.pc + 2#64) 2 = true ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hle := byteCount_le_fetchSize p
  have hw4 : RAMWindow (base + BitVec.ofNat 64 off) 4 := hplaced.offset (k := off) (size := 4) (by omega)
  have hw2a : RAMWindow (base + BitVec.ofNat 64 off) 2 := hplaced.offset (k := off) (size := 2) (by omega)
  have hw2b : RAMWindow (base + BitVec.ofNat 64 off + 2#64) 2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hplaced.offset (k := off + 2) (size := 2) (by omega)
  have hr4 : readValue s.mem (base + BitVec.ofNat 64 off) 4 = wordAt p off :=
    Mem.readValue_code_4 s base (byteCount p) (linkedByte p) off (by omega) hload
  have hr2 : readValue s.mem (base + BitVec.ofNat 64 off) 2 = halfAt p off :=
    Mem.readValue_code_2 s base (byteCount p) (linkedByte p) off (by omega) hload
  rw [hpc]
  refine ⟨pcEven hplaced hbase8 (by omega) hoff2, hw4,
    canReadSpan_of_ramWindow _ 4 hw4, canReadSpan_of_ramWindow _ 2 hw2a,
    canReadSpan_of_ramWindow _ 2 hw2b, hr4.trans hw, ?_⟩
  rw [hr2]; exact hnr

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

private theorem retire_expanded_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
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

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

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
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store64Mem s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem retire_load_8_direct {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8)))).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst v) ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s 4) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_direct {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem exec_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

def Retired (m : SailMachine) (s : CPU) (k : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar k i).run m = .ok true m' ∧
    ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i) ∧ SystemRegistersAgree m m'

def Certified (m : SailMachine) (s : CPU) (i : instruction) : Prop :=
  ∃ m', stepScalar.run m = .ok (some i) m' ∧
    ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s i) ∧ SystemRegistersAgree m m'

theorem certifiedHalf {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    {off : Nat} (hp : s.pc = base + addr off)
    (fit : off + 2 ≤ byteCount p) (even : off % 2 = 0) {hw : BitVec 16}
    (encoding : halfAt p off = hw) (compressed : isRVC hw = true) {inst : instruction}
    (decode : (ext_decode_compressed hw).run m = .ok inst m) (transition : Retired m s 2 inst) :
    Certified m s inst := by
  obtain ⟨hn, w2, w4, h2, h4, read, hr⟩ := rvc_fetch_pre placed aligned loaded hp fit even encoding compressed
  obtain ⟨m', hret, hb, ha, hs⟩ := transition
  exact ⟨m', stepScalar_rvc m m' s agree board hn w2 w4 h2 h4 hw read hr inst decode hret, hb, ha, hs⟩

theorem certifiedWord {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    {off : Nat} (hp : s.pc = base + addr off)
    (fit : off + 4 ≤ byteCount p) (even : off % 2 = 0) {w : BitVec 32}
    (encoding : wordAt p off = w) (plain : isRVC (halfAt p off) = false) {inst : instruction}
    (decode : (ext_decode w).run m = .ok inst m) (transition : Retired m s 4 inst) :
    Certified m s inst := by
  obtain ⟨hn, w4, h4, h2a, h2b, read, hnr⟩ := base_fetch_pre placed aligned loaded hp fit even encoding plain
  obtain ⟨m', hret, hb, ha, hs⟩ := transition
  exact ⟨m', stepScalar_base m m' s agree board hn w4 (fun _ => h4) (fun _ => h2a) (fun _ => h2b)
    w read hnr inst decode hret, hb, ha, hs⟩

private theorem retireReg {m : SailMachine} {s : CPU} (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (i : instruction) (dst : Reg) (val : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) dst val))
    (hc : cpuStep s i = cpuPut (cpuAdvance s 4) dst val) : Retired m s 4 i := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s agree board 4 i dst val hexec
  exact ⟨m', hret, hb, hc ▸ ha, retire_system agree hexec
    (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hret
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst val))⟩

private theorem retireRegExpanded {m : SailMachine} {s : CPU} (board : ScalarBoard m)
    (agree : StateAgrees ramWindowPred m s) (i i' : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs i') (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported i').run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val))
    (hc : cpuStep s i = cpuPut (cpuAdvance s 2) dst val) : Retired m s 2 i := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr_expanded m s agree board 2 i i' dst val hexpand hexec
  exact ⟨m', hret, hb, hc ▸ ha, retire_expanded_system agree hexpand hexec
    (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hret
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst val))⟩

theorem retireLoad {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (base rd : Reg)
    (win : RAMWindow (s.reg base) 8) (aligned : (s.reg base).toNat % 8 = 0) :
    Retired m s 4 (.Make_instruction_L (.LOAD (0#12, .Regidx base, .Regidx rd, false, 8))) := by
  have h0 : s.reg base + (0#12).signExtend 64 = s.reg base := BitVec.add_zero _
  have hw : RAMWindow (s.reg base + (0#12).signExtend 64) 8 := by rw [h0]; exact win
  have ha : (s.reg base + (0#12).signExtend 64).toNat % 8 = 0 := by rw [h0]; exact aligned
  exact retire_load_8_direct m s agree board base rd 0#12 hw ha (canReadSpan_of_ramWindow _ _ hw)

theorem retireStore {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) (base src : Reg) (disp : BitVec 12)
    (win : RAMWindow (s.reg base + disp.signExtend 64) 8) (aligned : (s.reg base + disp.signExtend 64).toNat % 8 = 0) :
    Retired m s 4 (.Make_instruction_S (.STORE (disp, .Regidx src, .Regidx base, 8))) :=
  retire_store_8_direct m s agree board src base disp win aligned

theorem retireFrame {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) :
    Retired m s 2 iFrame :=
  Lantern.Proofs.RISCV64.lantern_seen_size.retireCAddi m s agree board 2#5 0x20#6

theorem retireUnframe {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) :
    Retired m s 2 iUnframe :=
  retireRegExpanded board agree iUnframe (.Make_instruction_I (.ITYPE (32#12, .Regidx 2#5, .Regidx 2#5, .ADDI)))
    2#5 _ rfl (exec_ITYPE _ _ (agree.regs.next _) 32#12 2#5 2#5 .ADDI) rfl

theorem retireSave {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (aligned : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    Retired m s 2 iSave :=
  retire_store_8_expanded m s agree board 2 iSave 1#5 2#5 16#12 win aligned rfl

theorem retireRestore {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (win : RAMWindow (s.reg 2#5 + 16#64) 8) (aligned : (s.reg 2#5 + 16#64).toNat % 8 = 0) :
    Retired m s 2 iRestore :=
  retire_load_8_expanded m s agree board 2 iRestore 2#5 1#5 16#12 win aligned
    (canReadSpan_of_ramWindow _ _ win) rfl

theorem retireReturn {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (aligned : (s.reg 1#5).toNat % 2 = 0) : Retired m s 2 iReturn := by
  obtain ⟨m', hret, hb, ha, hs⟩ := Lantern.Proofs.RISCV64.lantern_seen_size.retireReturn m s agree board aligned
  have h : Lantern.Proofs.RISCV64.lantern_seen_size.cpuStep s iReturn = cpuStep s iReturn := by
    change {s with pc := s.reg 1#5 &&& ~~~1#64} = {s with pc := s.reg 1#5}
    rw [Lantern.Proofs.RISCV64.lantern_seen_size.evenMask _ aligned]
  exact ⟨m', hret, hb, h ▸ ha, hs⟩

theorem retireMainnetBase {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) : Retired m s 4 iBaseMain :=
  retireReg board agree _ 6#5 _ (exec_LUI _ 0x130#20 6#5) rfl

theorem retireMinimalBase {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) : Retired m s 2 iBaseMinimal :=
  retireRegExpanded board agree iBaseMinimal (.Make_instruction_U (.UTYPE (5#20, .Regidx 6#5, .LUI)))
    6#5 _ rfl (exec_LUI _ 5#20 6#5) rfl

theorem retireInvert {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s) : Retired m s 4 iNot :=
  retireReg board agree _ 7#5 _ (exec_ITYPE _ _ (agree.regs.next _) 0xfff#12 6#5 7#5 .XORI) rfl

end Lantern.RISCV64.lantern_committee_cache_init
