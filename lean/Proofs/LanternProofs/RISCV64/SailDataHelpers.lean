import LanternReference.Common
import LanternProofs.RISCV64.Helpers

/-!
Reusable RISC-V (`RV64GC`, LP64D) data-RAM, compressed-instruction, and `ScalarBoard`
helpers for `LanternProofs` (`Lantern.Proofs.RISCV64.SailData`):
- Symbolic CPU state updates (`cpuAdvance`, `cpuPut`, `RegistersAgree.put`)
- Concrete `ScalarBoard` (`0x80000000..0x100000000` MainMemory PMA + disabled PMP +
  Machine mode) with `ScalarBoard.bare` and `ScalarBoard.toSailBoard` bridges into
  `Lantern.Proofs.RISCV64.Helpers`, plus `scalarStateInit` non-vacuity witness
- Byte/word/64-bit RAM modeling (`RAMWindow`, `canReadSpan`, `RAMAgrees`, `StateAgrees`,
  `readValue`, `writeMem1`, `putByte`, `putByteList`, `storeBytes`, `write64Mem_agrees`)
- Physical & virtual data/instruction RAM lemmas (`PhysicalRAM`, `ScalarDataRAM`,
  `scalarPhysicalRAM`, `scalarDataRAM1`, `scalarDataRAM8_of_aligned`, `ordinary_mmio`,
  `fetch_RAM_rvc`, `fetch_RAM_base`, `execute_LOAD1_RAM`, `execute_LOAD8_RAM`,
  `execute_STORE1_RAM`, `execute_STORE8_RAM`)
- Scalar & compressed instruction retirement wrappers (`retire_gpr`,
  `retire_gpr_expanded`, `retire_branch`, `retire_branch_expanded`,
  `retire_jump_expanded`, `retire_store_byte`, `retire_store_8`,
  `stepScalar_rvc`, `stepScalar_base`, `run_UTYPE_AUIPC`, `run_BTYPE_BEQ`,
  `run_BTYPE_BNE`, `run_BTYPE_BLTU`, `run_BTYPE_BGEU`, `run_JAL`, `run_JALR_zero`)
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.SailData

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers

/-! ### Symbolic CPU State Helpers -/

def cpuAdvance (s : CPU) (bytes : Nat) : CPU :=
  { s with pc := s.pc + BitVec.ofNat 64 bytes }

abbrev cpuPut (s : CPU) (d : Reg) (v : Addr) : CPU :=
  writeRegCpu s d v

@[simp] theorem cpuAdvance_pc (s : CPU) (n : Nat) :
    (cpuAdvance s n).pc = s.pc + BitVec.ofNat 64 n := rfl

@[simp] theorem cpuAdvance_reg (s : CPU) (n : Nat) (r : Reg) :
    (cpuAdvance s n).reg r = s.reg r := rfl

@[simp] theorem cpuAdvance_mem (s : CPU) (n : Nat) :
    (cpuAdvance s n).mem = s.mem := rfl

@[simp] theorem cpuPut_pc (s : CPU) (d : Reg) (v : Addr) :
    (cpuPut s d v).pc = s.pc := by
  unfold cpuPut writeRegCpu; split <;> rfl

@[simp] theorem cpuPut_mem (s : CPU) (d : Reg) (v : Addr) :
    (cpuPut s d v).mem = s.mem := by
  unfold cpuPut writeRegCpu; split <;> rfl

theorem cpuPut_reg (s : CPU) (d r : Reg) (v : Addr) :
    (cpuPut s d v).reg r = if r = 0 then 0 else if r = d then v else s.reg r := by
  by_cases hr0 : r = 0#5
  · subst hr0; simp [CPU.reg]
  · by_cases hrd : r = d
    · subst hrd
      have hr0' : ¬(r = (0 : Reg)) := hr0
      simp only [hr0', ↓reduceIte]
      exact reg_writeRegCpu_self s hr0 v
    · have hr0' : ¬(r = (0 : Reg)) := hr0
      simp only [hr0', hrd, ↓reduceIte]
      exact reg_writeRegCpu_other s hrd v

theorem RegistersAgree.put {m : SailMachine} {s : CPU}
    (h : RegistersAgree m s) (d : Reg) (v : Addr) :
    RegistersAgree (writeGpr m d v) (cpuPut s d v) :=
  Helpers.RegistersAgree.writeGpr h d v

theorem RegistersAgree.of_regs_eq {before after : SailMachine} {s : CPU}
    (h : RegistersAgree before s) (same : after.regs = before.regs) :
    RegistersAgree after s := by
  refine ⟨same ▸ h.pc, ?_⟩
  intro r
  simpa only [readGpr, same] using h.gprs r

/-! ### Ordinary RAM Window & `ScalarBoard` -/

def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

instance (a : Addr) (n : Nat) : Decidable (RAMWindow a n) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem RAMWindow.noWrap {a : Addr} {n : Nat} (h : RAMWindow a n) : a.toNat + n ≤ 2 ^ 64 := by
  have := h.2; omega

theorem RAMWindow.offset {a : Addr} {n k size : Nat} (h : RAMWindow a n)
    (hk : k + size ≤ n) : RAMWindow (a + BitVec.ofNat 64 k) size := by
  have h1 := h.1
  have h2 := h.2
  have hnat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + k < 2 ^ 64 by omega)]
  exact ⟨by rw [hnat]; omega, by rw [hnat]; omega⟩

def ramWindowPred : Addr → Nat → Bool :=
  fun a n => decide (RAMWindow a n)

def scalarRAMRegion : PMA_Region :=
  { base := 0x80000000
    size := 0x80000000
    include_in_device_tree := false
    attributes := { (default : PMA) with
      mem_type := .MainMemory
      executable := true
      readable := true
      writable := true
      read_idempotent := true
      write_idempotent := true } }

structure ScalarBoard (s : SailMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d
  privilege : s.regs.get? .cur_privilege = some .Machine
  status : s.regs.get? .mstatus = some 0
  security : s.regs.get? .mseccfg = some 0
  pmpConfig : s.regs.get? .pmpcfg_n = some (.replicate 64 0)
  pmpAddresses : s.regs.get? .pmpaddr_n = some (.replicate 64 0)
  htif : s.regs.get? .htif_tohost_base = some none
  pma : s.regs.get? .pma_regions = some [scalarRAMRegion]

theorem ScalarBoard.of_system {s next : SailMachine}
    (board : ScalarBoard s) (same : SystemRegistersAgree s next) : ScalarBoard next := by
  have hmisa : IsSystemRegister .misa := ⟨by decide, by decide, rfl⟩
  have hpriv : IsSystemRegister .cur_privilege := ⟨by decide, by decide, rfl⟩
  have hstat : IsSystemRegister .mstatus := ⟨by decide, by decide, rfl⟩
  have hsec : IsSystemRegister .mseccfg := ⟨by decide, by decide, rfl⟩
  have hcfg : IsSystemRegister .pmpcfg_n := ⟨by decide, by decide, rfl⟩
  have hadr : IsSystemRegister .pmpaddr_n := ⟨by decide, by decide, rfl⟩
  have hhtif : IsSystemRegister .htif_tohost_base := ⟨by decide, by decide, rfl⟩
  have hpma : IsSystemRegister .pma_regions := ⟨by decide, by decide, rfl⟩
  exact ⟨(same .misa hmisa).trans board.misa,
    (same .cur_privilege hpriv).trans board.privilege,
    (same .mstatus hstat).trans board.status,
    (same .mseccfg hsec).trans board.security,
    (same .pmpcfg_n hcfg).trans board.pmpConfig,
    (same .pmpaddr_n hadr).trans board.pmpAddresses,
    (same .htif_tohost_base hhtif).trans board.htif,
    (same .pma_regions hpma).trans board.pma⟩

theorem ScalarBoard.of_regs_eq {s next : SailMachine}
    (board : ScalarBoard s) (same : next.regs = s.regs) : ScalarBoard next :=
  board.of_system (fun r _ => by rw [same])

theorem ScalarBoard.bare {s : SailMachine} (board : ScalarBoard s) : BareMachine s :=
  ⟨board.privilege, ⟨0, board.status, rfl⟩, ⟨0x800000000014112d, board.misa, rfl⟩, board.security⟩

theorem ScalarBoard.compressed {s : SailMachine} (board : ScalarBoard s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  run_zca_ok s board.bare

def scalarBoardInit : SailMachine :=
  let s : SailMachine := default
  let regs := s.regs
    |>.insert Register.misa 0x800000000014112d
    |>.insert Register.cur_privilege .Machine
    |>.insert Register.mstatus 0
    |>.insert Register.mseccfg 0
    |>.insert Register.pmpcfg_n (.replicate 64 0)
    |>.insert Register.pmpaddr_n (.replicate 64 0)
    |>.insert Register.htif_tohost_base none
    |>.insert Register.pma_regions [scalarRAMRegion]
  { s with regs }

theorem scalarBoardInit_board : ScalarBoard scalarBoardInit := by
  constructor <;> simp [scalarBoardInit, Std.ExtDHashMap.get?_insert]

private theorem cast_symm_cast {α β : Type} (h : α = β) (x : β) :
    cast h (cast h.symm x) = x := by
  subst h; rfl

def writeAllGprs (m : SailMachine) (f : Reg → Addr) : Nat → SailMachine
  | 0 => m
  | k + 1 => writeGpr (writeAllGprs m f k) (BitVec.ofNat 5 k) (f (BitVec.ofNat 5 k))

theorem SystemRegistersAgree.writeAllGprs (m : SailMachine) (f : Reg → Addr) (k : Nat) :
    SystemRegistersAgree m (writeAllGprs m f k) := by
  induction k with
  | zero => exact SystemRegistersAgree.refl m
  | succ _ ih => exact ih.trans (SystemRegistersAgree.writeGpr _ _ _)

private theorem readGpr_writeGpr_self (m : SailMachine) (r : Reg) (v : Addr) (hr : r ≠ 0#5) :
    readGpr (writeGpr m r v) r = some v := by
  have hr0 : r ≠ 0 := hr
  simp only [readGpr, writeGpr, eq_false hr0, ↓reduceIte, Std.ExtDHashMap.get?_insert_self,
    Option.map_some]
  exact congrArg some (cast_symm_cast _ v)

private theorem readGpr_writeGpr_ne (m : SailMachine) (d r : Reg) (v : Addr) (hdr : d ≠ r) :
    readGpr (writeGpr m d v) r = readGpr m r := by
  by_cases hd : d = 0#5
  · simp [writeGpr, show d = 0 from hd]
  · by_cases hr : r = 0#5
    · simp [readGpr, show r = 0 from hr]
    · simp only [readGpr, writeGpr, show d ≠ 0 from hd, show r ≠ 0 from hr, ↓reduceIte]
      have hkey : (gpr d).val ≠ (gpr r).val := by
        intro heq
        have heq' := congrArg gprIndex heq
        rw [gpr_index, gpr_index] at heq'
        exact hdr heq'
      rw [Std.ExtDHashMap.get?_insert]
      simp [hkey]

private theorem readGpr_writeAllGprs (m : SailMachine) (f : Reg → Addr) (hf0 : f 0#5 = 0#64) :
    ∀ k ≤ 32, ∀ r : Reg, r.toNat < k → readGpr (writeAllGprs m f k) r = some (f r) := by
  intro k hk r hlt
  induction k with
  | zero => omega
  | succ k' ih =>
    dsimp only [writeAllGprs]
    by_cases heq : r.toNat = k'
    · have hrk : BitVec.ofNat 5 k' = r := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' < 32), heq]
      rw [hrk]
      by_cases hr0 : r = 0#5
      · subst hr0; simp [readGpr, hf0]
      · exact readGpr_writeGpr_self _ r (f r) hr0
    · have hne : BitVec.ofNat 5 k' ≠ r := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' < 32)] at this
        exact heq this.symm
      rw [readGpr_writeGpr_ne _ _ r _ hne]
      exact ih (by omega) (by omega)

def scalarStateInit (pc : Addr) (regs : Reg → Addr)
    (mem : Std.ExtHashMap Nat (BitVec 8)) : SailMachine :=
  { setPC (writeAllGprs scalarBoardInit regs 32) pc with mem := mem }

theorem scalarStateInit_board (pc : Addr) (regs : Reg → Addr)
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    ScalarBoard (scalarStateInit pc regs mem) := by
  have hregs : (scalarStateInit pc regs mem).regs =
      (setPC (writeAllGprs scalarBoardInit regs 32) pc).regs := rfl
  have hsys : SystemRegistersAgree scalarBoardInit (scalarStateInit pc regs mem) := by
    intro r hr
    rw [hregs]
    exact (SystemRegistersAgree.setPC _ _ r hr).trans
      (SystemRegistersAgree.writeAllGprs _ _ _ r hr)
  exact scalarBoardInit_board.of_system hsys

theorem scalarStateInit_regsAgree (s : CPU) (mem : Std.ExtHashMap Nat (BitVec 8)) :
    RegistersAgree (scalarStateInit s.pc s.reg mem) s := by
  have hregs : (scalarStateInit s.pc s.reg mem).regs =
      (setPC (writeAllGprs scalarBoardInit s.reg 32) s.pc).regs := rfl
  constructor
  · change (scalarStateInit s.pc s.reg mem).regs.get? .PC = some s.pc
    rw [hregs]
    exact Std.ExtDHashMap.get?_insert_self
  · intro r
    by_cases hr0 : r = 0#5
    · subst hr0; simp [readGpr, CPU.reg]
    · have hread := readGpr_writeAllGprs scalarBoardInit s.reg (by simp [CPU.reg]) 32 (Nat.le_refl 32) r r.isLt
      simp only [readGpr, show r ≠ 0 from hr0, ↓reduceIte] at hread ⊢
      rw [hregs, setPC, get_insert_other _ .PC (gpr r).val s.pc (Ne.symm (gpr_ne_pc r))]
      exact hread

/-! ### Byte & Multi-Byte Memory Helpers -/

def canReadSpan (canRead : Addr → Nat → Bool) (a : Addr) : Nat → Bool
  | 0 => true
  | n + 1 => canRead a 1 && canReadSpan canRead (a + 1#64) n

theorem canReadSpan_of_ramWindow (a : Addr) (n : Nat) (h : RAMWindow a n) :
    canReadSpan ramWindowPred a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : RAMWindow a 1 := ⟨h.1, by have := h.2; omega⟩
    have h1 : RAMWindow (a + 1#64) n := h.offset (k := 1) (size := n) (by omega)
    simp only [canReadSpan, Bool.and_eq_true]
    exact ⟨decide_eq_true h0, ih (a + 1#64) h1⟩

def RAMAgrees (canRead : Addr → Nat → Bool) (m : Lantern.Reference.Memory) (s : SailMachine) : Prop :=
  ∀ a : Addr, canRead a 1 = true → s.mem.get? a.toNat = some (m a)

theorem RAMAgrees.of_mem_eq {canRead : Addr → Nat → Bool} {before after : SailMachine}
    {m : Lantern.Reference.Memory} (h : RAMAgrees canRead m before) (same : after.mem = before.mem) :
    RAMAgrees canRead m after := by
  intro a ha; rw [same]; exact h a ha

structure StateAgrees (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees canRead s.mem m

def readValue (m : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => m a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (m a)

def read16Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 16 :=
  (m (a + 1#64)).append (m a)

def read32Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 32 :=
  (((m (a + 3#64)).append (m (a + 2#64))).append (m (a + 1#64))).append (m a)

def read64Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 64 :=
  (((((((m (a + 7#64)).append (m (a + 6#64))).append (m (a + 5#64))).append
    (m (a + 4#64))).append (m (a + 3#64))).append (m (a + 2#64))).append
    (m (a + 1#64))).append (m a)

theorem readValue_one (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 1 = m a := rfl
theorem readValue_two (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 2 = read16Mem m a := rfl
theorem readValue_four (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 4 = read32Mem m a := by
  simp [readValue, read32Mem, BitVec.add_assoc]
theorem readValue_eight (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 8 = read64Mem m a := by
  simp [readValue, read64Mem, BitVec.add_assoc]

def writeMem1 (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) : Lantern.Reference.Memory :=
  fun p => if p = a then v else m p

def writeByteList (m : Lantern.Reference.Memory) (bytes : List (Nat × BitVec 8)) :
    Lantern.Reference.Memory :=
  bytes.foldl (fun m (a, v) => writeMem1 m (BitVec.ofNat 64 a) v) m

def putByte (s : SailMachine) (address : Nat) (value : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert address value }

@[simp] theorem putByte_regs (s : SailMachine) (address : Nat) (value : BitVec 8) :
    (putByte s address value).regs = s.regs := rfl

def putByteList (s : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

@[simp] theorem putByteList_regs (s : SailMachine) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

theorem RAMAgrees.putByte {canRead : Addr → Nat → Bool}
    {m : Lantern.Reference.Memory} {s : SailMachine}
    (agree : RAMAgrees canRead m s) (a : Addr) (v : BitVec 8) :
    RAMAgrees canRead (writeMem1 m a v) (SailData.putByte s a.toNat v) := by
  intro q hq
  by_cases same : q = a
  · subst same; simp [SailData.putByte, writeMem1]
  · have diff : q.toNat ≠ a.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have diff' : a.toNat ≠ q.toNat := Ne.symm diff
    simpa [SailData.putByte, Std.ExtHashMap.getElem?_insert, diff, diff', writeMem1, same] using agree q hq

private theorem writeByteList_agrees {canRead : Addr → Nat → Bool}
    (bytes : List (Nat × BitVec 8)) (m : Lantern.Reference.Memory) (s : SailMachine)
    (agree : RAMAgrees canRead m s) (within : ∀ p ∈ bytes, p.1 < 2 ^ 64) :
    RAMAgrees canRead (writeByteList m bytes) (putByteList s bytes) := by
  induction bytes generalizing m s with
  | nil => exact agree
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    have bound := within (a, v) List.mem_cons_self
    have step := RAMAgrees.putByte agree (BitVec.ofNat 64 a) v
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at step
    exact ih _ _ step (fun q hq => within q (List.mem_cons_of_mem _ hq))

def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

theorem storeBytes_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n))
    (agree : RAMAgrees canRead m s) (within : a.toNat + n ≤ 2 ^ 64) :
    RAMAgrees canRead (writeByteList m (storeBytes a v)) (putByteList s (storeBytes a v)) := by
  apply writeByteList_agrees _ m s agree
  intro p hp
  rw [storeBytes, List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have hi := i.isLt
  dsimp; omega

private theorem write64Mem_eq_byteList (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    ∀ p, writeByteList m (storeBytes (n := 8) a v) p =
      if p = a + 7#64 then v.extractLsb' 56 8
      else if p = a + 6#64 then v.extractLsb' 48 8
      else if p = a + 5#64 then v.extractLsb' 40 8
      else if p = a + 4#64 then v.extractLsb' 32 8
      else if p = a + 3#64 then v.extractLsb' 24 8
      else if p = a + 2#64 then v.extractLsb' 16 8
      else if p = a + 1#64 then v.extractLsb' 8 8
      else if p = a then v.extractLsb' 0 8
      else m p := by
  intro p
  have ha (i : Nat) : BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
    simp [BitVec.ofNat_add]
  simp [writeByteList, storeBytes, List.ofFn_succ, writeMem1, ha]

theorem write64Mem_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 64) (agree : RAMAgrees canRead m s)
    (within : a.toNat + 8 ≤ 2 ^ 64) :
    RAMAgrees canRead
      (fun p =>
        if p = a + 7#64 then v.extractLsb' 56 8
        else if p = a + 6#64 then v.extractLsb' 48 8
        else if p = a + 5#64 then v.extractLsb' 40 8
        else if p = a + 4#64 then v.extractLsb' 32 8
        else if p = a + 3#64 then v.extractLsb' 24 8
        else if p = a + 2#64 then v.extractLsb' 16 8
        else if p = a + 1#64 then v.extractLsb' 8 8
        else if p = a then v.extractLsb' 0 8
        else m p)
      (putByteList s (storeBytes (n := 8) a v)) := by
  intro p hp
  dsimp only
  rw [← write64Mem_eq_byteList m a v p]
  exact storeBytes_agrees m s a 8 v agree within p hp

private theorem toNat_succ (a : Addr) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem readByte_ram_run {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (agree : RAMAgrees canRead m s) (mapped : canRead a 1 = true) :
    (PreSail.readByte (ue := exception) a.toNat).run s = .ok (m a) s := by
  have lookup := agree a mapped
  change s.mem[a.toNat]? = some (m a) at lookup
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

theorem readBytes_ram {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (agree : RAMAgrees canRead m s)
    (within : a.toNat + n ≤ 2 ^ 64) (mapped : canReadSpan canRead a n = true) :
    (PreSail.readBytes (ue := exception) n a.toNat).run s = .ok (readValue m a n, none) s := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [canReadSpan, Bool.and_eq_true] at mapped
    have atBase := readByte_ram_run m s a agree mapped.1
    change PreSail.readByte _ s = _ at atBase
    cases n with
    | zero =>
      rw [PreSail.readBytes]
      simp [EStateM.run, bind, EStateM.bind, atBase, pure, EStateM.pure, readValue]
    | succ n =>
      have next := toNat_succ a (by omega)
      have rest := ih (a + 1#64) (by omega) mapped.2
      rw [next] at rest
      change PreSail.readBytes _ _ s = _ at rest
      rw [PreSail.readBytes]
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]; rfl
      · omega

private theorem forM_writeByte (bytes : List (Nat × BitVec 8)) (s : SailMachine) :
    (bytes.forM (fun (a, v) => PreSail.writeByte (ue := exception) a v)).run s =
      .ok PUnit.unit (putByteList s bytes) := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => rcases p with ⟨a, v⟩; exact ih (putByte s a v)

theorem writeBytes_ram (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (PreSail.writeBytes (ue := exception) a.toNat v).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have h := forM_writeByte (storeBytes a v) s
  change ((storeBytes a v).forM (fun (a, v) => PreSail.writeByte a v) >>= fun _ =>
      pure true).run s = _
  simp only [EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]; rfl

theorem read_ram_plain {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (agree : RAMAgrees canRead m s)
    (within : a.toNat + n ≤ 2 ^ 64) (mapped : canReadSpan canRead a n = true) :
    (Functions.read_ram .Read_plain (.Physaddr a) n false).run s = .ok (readValue m a n, ()) s := by
  have read := readBytes_ram m s a n agree within mapped
  simp only [EStateM.run] at read
  simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, read, Functions.default_meta]

theorem write_ram_plain (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (Functions.write_ram .Write_plain (.Physaddr a) n v ()).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have write := writeBytes_ram s a n v
  simp only [EStateM.run] at write
  simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, write]

/-! ### Physical RAM, PMA, PMP, MMIO & Page Checks -/

structure PhysicalRAM (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + n ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s
  protection : (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s

structure ScalarDataRAM (s : SailMachine) (a : Addr) (n : Nat) : Prop where
  noPointerMask : s.regs.get? Register.mseccfg = some 0
  aligned : is_aligned_vaddr (.Virtaddr a) n = true
  singlePage : (split_on_page_boundary a n).run s = .ok (↑n, 0) s

theorem ordinary_mmio (s : SailMachine) (a : Addr) (n : Nat)
    (board : ScalarBoard s) (win : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have b1 : BitVec.toNat plat_clint_base = 0x02000000 := rfl
  have s1 : BitVec.toNat plat_clint_size = 0x000c0000 := rfl
  have b2 : BitVec.toNat plat_sig_base = 0x0c000000 := rfl
  have s2 : BitVec.toNat plat_sig_size = 0x20 := rfl
  have h1 := win.1; have h2 := win.2
  have hclint : (within_clint (.Physaddr a) n).run s = .ok false s := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hle
      apply decide_eq_false
      dsimp only [Sail.BitVec.toNatInt] at hle ⊢
      simp only [Int.ofNat_eq_natCast, b1, s1] at hle ⊢
      omega
  have hsig : (within_sig (.Physaddr a) n).run s = .ok false s := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hle
      apply decide_eq_false
      dsimp only [Sail.BitVec.toNatInt] at hle ⊢
      simp only [Int.ofNat_eq_natCast, b2, s2] at hle ⊢
      omega
  have hrvfi : get_config_rvfi () = false := rfl
  constructor <;>
  · simp only [within_mmio_readable, within_mmio_writable, hrvfi, Bool.false_eq_true, ↓reduceIte,
      run_orM, hclint, hsig, within_htif_readable, within_htif_writable, run_bind,
      run_readRegister s board.htif, run_pure, Bool.false_and]

private theorem RAMWindow.matched {a : Addr} {n : Nat} (win : RAMWindow a n) :
    matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
  have lower := win.1; have upper := win.2
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64) ≤ a := by simpa [BitVec.le_def] using lower
  have endLe : (0x80000000#64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]; change 0x80000000 ≤ a.toNat + n; omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x80000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]; omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide : 2 ^ 64 ∣ 2 ^ 65)
  simp [matching_pma_region, matching_pma_region_bits_range, bits_of_physaddr,
    zero_extend, Sail.BitVec.zeroExtend, to_bits, scalarRAMRegion, widthBits, region]

private theorem pma_aligned (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s) (win : RAMWindow a n)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have lookup := board.pma
  have matched := win.matched
  have hr : scalarRAMRegion.attributes.readable = true := rfl
  have hw : scalarRAMRegion.attributes.writable = true := rfl
  have hx : scalarRAMRegion.attributes.executable = true := rfl
  rcases allowed with rfl | rfl | rfl <;>
    simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, matched, override_PMA, hr, hw, hx, Functions.not,
      PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check,
      is_mag_applicable_access, aligned]

private theorem pmpAddr_zero (s : SailMachine) (i : Nat) (bound : i < 64)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    pmpReadAddrReg i s = .ok 0 s := by
  have cfgRead := run_readRegister s cfg
  have adrRead := run_readRegister s adrs
  simp only [EStateM.run] at cfgRead adrRead
  simp [pmpReadAddrReg, bind, EStateM.bind, pure, EStateM.pure, cfgRead, adrRead,
    sys_pmp_grain, GetElem?.getElem!, decidableGetElem?, bound]
  rfl

private theorem pmpMatch_off (p : physaddr) (n : BitVec 64) (addr prev : BitVec 64) :
    pmpMatchAddr p n 0#8 addr prev = pure .PMP_NoMatch := by
  cases p; rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem pmp_disabled (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s) :
    (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s := by
  have cfg := board.pmpConfig
  have adrs := board.pmpAddresses
  have cfgRead := run_readRegister s cfg
  have addrRead (i : Nat) (h : i < 64) := pmpAddr_zero s i h cfg adrs
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind,
    EStateM.bind, pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, pmpMatch_off,
    GetElem?.getElem!, show (Privilege.Machine == .Machine) = true from rfl]

theorem scalarPhysicalRAM (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (board : ScalarBoard s)
    (win : RAMWindow a n) (aligned : a.toNat % n = 0)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    PhysicalRAM s a n access :=
  ⟨win.noWrap,
   pma_aligned s a n access board win
     (by simp [is_aligned_paddr, Sail.BitVec.toNatInt, ← Int.ofNat_tmod, aligned]) allowed,
   pmp_disabled s a n access board⟩

theorem physicalRAM_pma (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : PhysicalRAM s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, attrs]

theorem ScalarBoard.toSailBoard {base : Addr} {textBytes : Nat} {m : SailMachine}
    (board : ScalarBoard m) (hba : base.toNat % 4 = 0) (hwin : RAMWindow base textBytes) :
    SailBoard base textBytes m := by
  refine ⟨hba, hwin.noWrap, board.bare, ?_⟩
  intro m' hsys _ off n hn hal hoff
  have board' := board.of_system hsys
  have hwinOff : RAMWindow (base + BitVec.ofNat 64 off) n := hwin.offset hoff
  have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    have hin := hwin.noWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmod : (base + BitVec.ofNat 64 off).toNat % n = 0 := by
    rw [hnat]
    rcases hn with rfl | rfl <;> omega
  have hram := scalarPhysicalRAM m' (base + BitVec.ofNat 64 off) n
    (.InstructionFetch ()) board' hwinOff hmod (Or.inr (Or.inr rfl))
  have hmmio := (ordinary_mmio m' (base + BitVec.ofNat 64 off) n board' hwinOff).1
  exact ⟨hram.inRange, hram.attributes, hram.protection, hmmio⟩

private theorem pageMask_toNat (a : Addr) :
    (a &&& 0xfffffffffffff000#64).toNat = a.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]
  change a.toNat &&& 0xfffffffffffff000 = _
  have hi := Nat.and_div_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := a.toNat) (b := 0xfffffffffffff000) (n := 12)
  have bound : a.toNat / 4096 < 2 ^ 52 := by have h := a.isLt; omega
  change (a.toNat &&& 0xfffffffffffff000) / 4096 = a.toNat / 4096 &&& (2 ^ 52 - 1) at hi
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow bound] at hi
  change (a.toNat &&& 0xfffffffffffff000) % 4096 = a.toNat % 4096 &&& 0 at lo
  rw [Nat.and_zero] at lo
  omega

theorem scalarDataRAM1 (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) :
    ScalarDataRAM s a 1 := by
  refine ⟨mask, ?_, ?_⟩
  · simp [is_aligned_vaddr, Sail.BitVec.toNatInt]
  · have h1 : Sail.BitVec.subInt (Sail.BitVec.addInt a ↑(1 : Nat)) 1 = a := by
      change (a + 1#64) - 1#64 = a
      exact BitVec.add_sub_cancel a 1#64
    unfold split_on_page_boundary
    rw [h1]
    simp [BEq.rfl]

theorem scalarDataRAM8_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 8 = 0) :
    ScalarDataRAM s a 8 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(8 : Nat) : Int) = Int.ofNat (a.toNat % 8) :=
      Int.ofNat_tmod a.toNat 8
    rw [ht, alignment]; rfl
  · have unshift : a + BitVec.ofNat 64 8 - 1 = a + BitVec.ofNat 64 7 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have bound := a.isLt
    have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat, pageMask_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 8 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact alignment
      omega
    have sameWidth : Sail.BitVec.addInt a ↑(8 : Nat) = a + BitVec.ofNat 64 8 := by simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 8 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    simp only [split_on_page_boundary, Functions.pagesize_bits, sameWidth, minusOne]
    have expectedMask : Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)) = 0xfffffffffffff000#64 := rfl
    change (if (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12))) ==
        ((a + BitVec.ofNat 64 8 - 1) &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)))
      then pure (↑(8 : Nat), 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl

theorem translateAddr_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (board : ScalarBoard s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, hStatus, hPriv, hMprv, effectivePrivilege, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

theorem transformDataAddress_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (board : ScalarBoard s) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMask := board.security
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have lg0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have lg1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have lg2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have sg0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have sg1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have sg2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simp [transform_effective_address, andM, orM, toBool, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, effectivePrivilege, translationMode,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl,
      hStatus, hMprv, hPriv, get_pmlen, is_pmm_applicable, get_pmm, hMask,
      _get_Seccfg_PMM, pmm_mode_backwards, pm_transform_PA, Functions.xlen,
      Sail.BitVec.extractLsb, BitVec.extractLsb, zero_extend, Sail.BitVec.zeroExtend,
      lg0, lg1, lg2, sg0, sg1, sg2]

/-! ### RAM Read/Write & Fetch Helpers -/

theorem checked_mem_read_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (checked_mem_read access .PBMT_PMA .Machine (.Physaddr a) n false false false false).run s =
      .ok (.Ok (readValue m a n, ())) s := by
  have pma := physicalRAM_pma s a n access ram
  have pmp := ram.protection
  have rd := read_ram_plain m s a n agree ram.inRange mapped
  simp only [EStateM.run] at pma pmp ordinary rd
  simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
    Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
    addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros, BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
  rw [sliceWidth]; simp

theorem mem_read_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (board : ScalarBoard s) (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have read := checked_mem_read_RAM m s a n access positive ram ordinary agree mapped
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, read]

theorem fetchBytes_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (start a : Addr) (n : Nat) (positive : 0 < n) (board : ScalarBoard s)
    (win : RAMWindow a n) (aligned : a.toNat % n = 0)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue m a n)) s := by
  have addr := translateAddr_bare s a (.InstructionFetch ()) (Or.inr (Or.inr rfl)) board
  have ram := scalarPhysicalRAM s a n (.InstructionFetch ()) board win aligned (Or.inr (Or.inr rfl))
  have ordinary := (ordinary_mmio s a n board win).1
  have read := mem_read_RAM m s a n (.InstructionFetch ()) positive board ram ordinary agree mapped
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

private theorem read32_append (m : Lantern.Reference.Memory) (pc : Addr) :
    BitVec.append (readValue m (pc + 2#64) 2) (readValue m pc 2) = readValue m pc 4 := by
  simp only [readValue, BitVec.add_assoc]
  rw [show (1#64 : BitVec 64) + 1#64 = 2#64 from rfl,
      show (1#64 : BitVec 64) + 2#64 = 3#64 from rfl,
      show (2#64 : BitVec 64) + 1#64 = 3#64 from rfl]
  exact BitVec.append_assoc'

private theorem halfAligned_of_mod2 {pc : Addr} (hmod2 : pc.toNat % 2 = 0) :
    Sail.BitVec.access pc 0 = 0#1 := by
  have hpc0 : pc[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [hmod2]
  exact congrArg BitVec.ofBool hpc0

private theorem mod4_of_is_aligned_vaddr4 {pc : Addr}
    (aligned : is_aligned_vaddr (.Virtaddr pc) 4 = true) : pc.toNat % 4 = 0 := by
  simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at aligned
  have h : (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = (↑(pc.toNat % 4) : Int) :=
    (Int.ofNat_tmod pc.toNat 4).symm
  change (↑pc.toNat : Int).tmod (↑(4 : Nat) : Int) = 0 at aligned
  rw [h] at aligned
  exact Int.ofNat.inj aligned

theorem fetch_RAM_rvc {canRead : Addr → Nat → Bool}
    (m : Lantern.Reference.Memory) (s : SailMachine) (pc : Addr)
    (board : ScalarBoard s) (regPC : s.regs.get? .PC = some pc)
    (hmod2 : pc.toNat % 2 = 0)
    (win2 : RAMWindow pc 2) (win4 : is_aligned_vaddr (.Virtaddr pc) 4 = true → RAMWindow pc 4)
    (agree : RAMAgrees canRead m s)
    (map2 : is_aligned_vaddr (.Virtaddr pc) 4 = false → canReadSpan canRead pc 2 = true)
    (map4 : is_aligned_vaddr (.Virtaddr pc) 4 = true → canReadSpan canRead pc 4 = true)
    (hrvc : isRVC (readValue m pc 2) = true) :
    (fetch ()).run s = .ok (.F_RVC (readValue m pc 2)) s := by
  have halfAligned := halfAligned_of_mod2 hmod2
  have readPC := run_readRegister s regPC
  have compressed := board.compressed
  have wordFetch := run_ziccif_ok s
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    have hmod4 := mod4_of_is_aligned_vaddr4 aligned
    have word := fetchBytes_RAM m s pc pc 4 (by decide) board (win4 aligned) hmod4 agree (map4 aligned)
    have joined := read32_append m pc
    have first : Sail.BitVec.extractLsb (readValue m pc 4) 15 0 = readValue m pc 2 := by
      rw [← joined]; exact BitVec.extractLsb'_append_eq_right
    have word' : (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (readValue m pc 4)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using word
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, word', first, hrvc, Functions.not]
  | false =>
    have low := fetchBytes_RAM m s pc pc 2 (by decide) board win2 hmod2 agree (map2 aligned)
    have low' : (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success (readValue m pc 2)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using low
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, aligned, low', hrvc, Functions.not]

theorem fetch_RAM_base {canRead : Addr → Nat → Bool}
    (m : Lantern.Reference.Memory) (s : SailMachine) (pc : Addr)
    (board : ScalarBoard s) (regPC : s.regs.get? .PC = some pc)
    (hmod2 : pc.toNat % 2 = 0)
    (win4 : RAMWindow pc 4) (agree : RAMAgrees canRead m s)
    (map4 : is_aligned_vaddr (.Virtaddr pc) 4 = true → canReadSpan canRead pc 4 = true)
    (map2a : is_aligned_vaddr (.Virtaddr pc) 4 = false → canReadSpan canRead pc 2 = true)
    (map2b : is_aligned_vaddr (.Virtaddr pc) 4 = false → canReadSpan canRead (pc + 2#64) 2 = true)
    (hrvc : isRVC (readValue m pc 2) = false) :
    (fetch ()).run s = .ok (.F_Base (readValue m pc 4)) s := by
  have halfAligned := halfAligned_of_mod2 hmod2
  have readPC := run_readRegister s regPC
  have compressed := board.compressed
  have wordFetch := run_ziccif_ok s
  have upper : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have joined := read32_append m pc
  have first : Sail.BitVec.extractLsb (readValue m pc 4) 15 0 = readValue m pc 2 := by
    rw [← joined]; exact BitVec.extractLsb'_append_eq_right
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    have hmod4 := mod4_of_is_aligned_vaddr4 aligned
    have word := fetchBytes_RAM m s pc pc 4 (by decide) board win4 hmod4 agree (map4 aligned)
    have word' : (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (readValue m pc 4)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using word
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, wordFetch, aligned, word', first, hrvc, Functions.not]
  | false =>
    have win2a : RAMWindow pc 2 := ⟨win4.1, by have := win4.2; omega⟩
    have win2b : RAMWindow (pc + 2#64) 2 := win4.offset (k := 2) (size := 2) (by omega)
    have hmod2b : (pc + 2#64).toNat % 2 = 0 := by
      have := win4.2
      have hlt : pc.toNat + 2 < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hlt]
      omega
    have low := fetchBytes_RAM m s pc pc 2 (by decide) board win2a hmod2 agree (map2a aligned)
    have high := fetchBytes_RAM m s pc (pc + 2#64) 2 (by decide) board win2b hmod2b agree (map2b aligned)
    have low' : (fetch_bytes pc pc 2).run s = .ok (.FetchBytes_Success (readValue m pc 2)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using low
    have high' : (fetch_bytes pc (pc + 2#64) 2).run s =
        .ok (.FetchBytes_Success (readValue m (pc + 2#64) 2)) s := by
      simpa [Nat.reduceMul, BitVec.setWidth_eq] using high
    simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
      run_map, run_exceptT_andM_pure, run_exceptT_orM_pure, Except.map,
      get_config_rvfi, ext_fetch_check_pc, readPC, halfAligned,
      compressed, aligned, low', upper, high', hrvc, Functions.not]
    exact joined

/-! ### Data Load/Store Execution (`1`-byte and `8`-byte) -/

theorem vmem_read_addr_1_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (board : ScalarBoard s) (win : RAMWindow a 1)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 1 = true) :
    (vmem_read_addr (.Virtaddr a) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (m a)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM1 s a board.security
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) board
  have ram := scalarPhysicalRAM s a 1 (.Load .Data) board win (Nat.mod_one _) (Or.inl rfl)
  have ordinary := (ordinary_mmio s a 1 board win).1
  have mread := mem_read_RAM m s a 1 (.Load .Data) (by decide) board ram ordinary agree allowed
  have read1 : readValue m a 1 = m a := rfl
  simp only [EStateM.run] at page addr mread
  have tr : (translate_and_read_value (.Virtaddr a) 1 (.Load .Data) false false false).run s =
      .ok (.Ok (.Physaddr a, m a)) s := by
    simp [translate_and_read_value, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, addr, mread, read1]
  simp only [EStateM.run] at tr
  simp [vmem_read_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, alignment, tr, sys_misaligned_order_decreasing,
    bits_of_virtaddr, zeros, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
    BitVec.zeroExtend]

theorem vmem_read_addr_8_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (board : ScalarBoard s) (win : RAMWindow a 8)
    (aligned : a.toNat % 8 = 0)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 8 = true) :
    (vmem_read_addr (.Virtaddr a) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (read64Mem m a)) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM8_of_aligned s a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) board
  have ram := scalarPhysicalRAM s a 8 (.Load .Data) board win aligned (Or.inl rfl)
  have ordinary := (ordinary_mmio s a 8 board win).1
  have rd := mem_read_RAM m s a 8 (.Load .Data) (by decide) board ram ordinary agree allowed
  rw [readValue_eight] at rd
  simp only [EStateM.run] at page addr rd
  simp [vmem_read_addr, translate_and_read_value, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, rd, sys_misaligned_order_decreasing,
    bits_of_virtaddr, PreSail.sail_assert, LeanRV64D.sail_assert,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

theorem execute_LOAD1_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (isUnsigned : Bool)
    (board : ScalarBoard m) (regs : RegistersAgree m s) (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v : Addr := if isUnsigned then (s.mem a).zeroExtend 64 else (s.mem a).signExtend 64
    RAMWindow a 1 → canReadSpan canRead a 1 = true →
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, isUnsigned, 1)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst v) := by
  intro a v win allowed
  have readBase := run_readGpr m s regs base
  have tf := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) board
  have vr := vmem_read_addr_1_RAM s.mem m a board win agree allowed
  have wr := run_writeGpr m dst v
  have hwidth : (1 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hext : extend_value isUnsigned (s.mem a) = v := by
    cases isUnsigned <;> rfl
  simp only [EStateM.run] at readBase tf vr wr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) isUnsigned 1).run m = _
  unfold execute_LOAD
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_read,
    readBase, tf, vr, hext, wr, RETIRE_SUCCESS, a]

theorem execute_LOAD8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    RAMWindow a 8 → a.toNat % 8 = 0 → canReadSpan canRead a 8 = true →
    (executeSupported (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8)))).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (read64Mem s.mem a)) := by
  intro a win aligned allowed
  have readBase := run_readGpr m s regs base
  have tf := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) board
  have vr := vmem_read_addr_8_RAM s.mem m a board win aligned agree allowed
  have wr := run_writeGpr m dst (read64Mem s.mem a)
  have hwidth : (8 : Int) ≤ ↑Functions.xlen_bytes := by decide
  simp only [EStateM.run] at readBase tf vr wr
  change (execute_LOAD imm (.Regidx base) (.Regidx dst) false 8).run m = _
  unfold execute_LOAD
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_read,
    readBase, tf, vr, extend_value, BitVec.signExtend_eq, wr, RETIRE_SUCCESS, a]

private theorem mem_write_ea_RAM (s : SailMachine) (a : Addr) (n : Nat)
    (board : ScalarBoard s) (win : RAMWindow a n) (aligned : a.toNat % n = 0) :
    (mem_write_ea (.Physaddr a) n (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a n (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
    addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    write_ram_ea, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv]

private theorem setWidth_extractLsb_self {n : Nat} (hn : 0 < n) (v : BitVec (8 * n)) :
    BitVec.setWidth (8 * n) (Sail.BitVec.extractLsb v (8 * (n : Int) - 1).toNat (0 * (n : Int)).toNat) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h1 : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
  have h2 : (0 * (n : Int)).toNat = 0 := by omega
  rw [h1, h2, Nat.zero_add, decide_eq_true hi, Bool.true_and]

private theorem mem_write_value_RAM (s : SailMachine) (a : Addr) (n : Nat) (hn : 0 < n)
    (v : BitVec (8 * n)) (board : ScalarBoard s) (win : RAMWindow a n) (aligned : a.toNat % n = 0) :
    (mem_write_value (.Physaddr a) n v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a n (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a n (.Store .Data) ram
  have pmp := ram.protection
  have ordinary := (ordinary_mmio s a n board win).2
  have wr := write_ram_plain s a n v
  have hsw := setWidth_extractLsb_self hn v
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv, pma, pmp, ordinary, hsw, wr,
    Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
    sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
    PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl]

theorem vmem_write_addr_RAM1 (m : SailMachine) (a : Addr) (v : BitVec 8)
    (board : ScalarBoard m) (win : RAMWindow a 1) :
    (vmem_write_addr (.Virtaddr a) 1 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByte m a.toNat v) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM1 m a board.security
  have page := dataRAM.singlePage
  have align := dataRAM.aligned
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) board
  have ea := mem_write_ea_RAM m a 1 board win (Nat.mod_one _)
  have wr := mem_write_value_RAM m a 1 (by decide) v board win (Nat.mod_one _)
  have hpb : putByteList m (storeBytes (n := 1) a v) = putByte m a.toNat v := by
    simp [putByteList, storeBytes, BitVec.extractLsb'_eq_self]
  change (mem_write_value (.Physaddr a) 1 v (.Store .Data) .PBMT_PMA false false false).run m =
    .ok (.Ok true) (putByteList m (storeBytes (n := 1) a v)) at wr
  rw [hpb] at wr
  have hslice : Sail.BitVec.extractLsb v 7 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at page addr ea wr
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, align, addr, ea, wr, sys_misaligned_order_decreasing,
    bits_of_virtaddr, is_store_conditional, PreSail.sail_assert,
    LeanRV64D.sail_assert, hslice]

theorem vmem_write_addr_RAM8 (m : SailMachine) (a : Addr) (v : BitVec 64)
    (board : ScalarBoard m) (win : RAMWindow a 8) (aligned : a.toNat % 8 = 0) :
    (vmem_write_addr (.Virtaddr a) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM8_of_aligned m a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) board
  have ea := mem_write_ea_RAM m a 8 board win aligned
  have wr := mem_write_value_RAM m a 8 (by decide) v board win aligned
  have hslice : Sail.BitVec.extractLsb v 63 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at page addr ea wr
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not,
    show (Privilege.Machine == .Machine) = true from rfl,
    hStatus, hMprv, hPriv, page, halign, addr, ea, wr, sys_misaligned_order_decreasing,
    bits_of_virtaddr, is_store_conditional, PreSail.sail_assert,
    LeanRV64D.sail_assert, hslice]

theorem execute_STORE1_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base src : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    RAMWindow a 1 →
    (executeSupported (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
      .ok (.Retire_Success ()) (putByte m a.toNat v) ∧
    ScalarBoard (putByte m a.toNat v) ∧
    RAMAgrees canRead (writeMem1 s.mem a v) (putByte m a.toNat v) := by
  intro a v win
  have readBase := run_readGpr m s regs base
  have readSrc := run_readGpr m s regs src
  have tf := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) board
  have vw := vmem_write_addr_RAM1 m a v board win
  have hwidth : (1 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hslice : Sail.BitVec.extractLsb (s.reg src) 7 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb', v]
  simp only [EStateM.run] at readBase readSrc tf vw
  simp only [a] at vw
  refine ⟨?_, board.of_regs_eq rfl, agree.putByte a v⟩
  change (execute_STORE imm (.Regidx src) (.Regidx base) 1).run m = _
  unfold execute_STORE
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_write,
    readBase, readSrc, tf, vw, hslice, RETIRE_SUCCESS, a]

theorem execute_STORE8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    RAMWindow a 8 → a.toNat % 8 = 0 →
    ∃ m', (executeSupported (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)))).run m =
        .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees canRead
        (fun p =>
          if p = a + 7#64 then v.extractLsb' 56 8
          else if p = a + 6#64 then v.extractLsb' 48 8
          else if p = a + 5#64 then v.extractLsb' 40 8
          else if p = a + 4#64 then v.extractLsb' 32 8
          else if p = a + 3#64 then v.extractLsb' 24 8
          else if p = a + 2#64 then v.extractLsb' 16 8
          else if p = a + 1#64 then v.extractLsb' 8 8
          else if p = a then v.extractLsb' 0 8
          else s.mem p) m' := by
  intro a v win aligned
  have readBase := run_readGpr m s regs base
  have readSrc := run_readGpr m s regs src
  have tf := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) board
  have vw := vmem_write_addr_RAM8 m a v board win aligned
  have hwidth : (8 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hslice : Sail.BitVec.extractLsb v 63 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at readBase readSrc tf vw
  refine ⟨putByteList m (storeBytes (n := 8) a v), ?_, putByteList_regs _ _,
    write64Mem_agrees s.mem m a v agree win.noWrap⟩
  change (execute_STORE imm (.Regidx src) (.Regidx base) 8).run m = _
  unfold execute_STORE
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_write,
    readBase, readSrc, tf, vw, hslice, RETIRE_SUCCESS, a, v]

/-! ### Additional Scalar Opcode Helpers (`AUIPC`, `BEQ`, `BNE`, `BGEU`, `JAL`, `JALR`) -/

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  exact congrArg BitVec.ofBool hb

theorem run_UTYPE_AUIPC (m : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (d : Reg) (imm : BitVec 20) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx d, .AUIPC)))).run m =
      .ok (.Retire_Success ()) (writeGpr m d (s.pc + (imm ++ 0#12).signExtend 64)) := by
  change (execute_UTYPE imm (.Regidx d) .AUIPC).run m = _
  unfold execute_UTYPE
  simp [run_map, run_writeGpr, RETIRE_SUCCESS, sign_extend, Sail.BitVec.signExtend,
    get_arch_pc, run_readRegister _ h.pc]

theorem run_BTYPE_BEQ (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BEQ)))).run m =
      .ok (.Retire_Success ())
        (if s.reg x = s.reg y then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BEQ).run m = _
  unfold execute_BTYPE
  by_cases heq : s.reg x = s.reg y
  · simp [heq, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · simp [heq, run_readGpr _ _ h, RETIRE_SUCCESS]

theorem run_BTYPE_BNE (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BNE)))).run m =
      .ok (.Retire_Success ())
        (if s.reg x ≠ s.reg y then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BNE).run m = _
  unfold execute_BTYPE
  by_cases heq : s.reg x = s.reg y
  · simp [heq, run_readGpr _ _ h, RETIRE_SUCCESS]
  · simp [heq, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]

theorem run_BTYPE_BGEU (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx y, .Regidx x, .BGEU)))).run m =
      .ok (.Retire_Success ())
        (if (s.reg y).toNat ≤ (s.reg x).toNat then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_BTYPE imm (.Regidx y) (.Regidx x) .BGEU).run m = _
  unfold execute_BTYPE
  by_cases hge : (s.reg y).toNat ≤ (s.reg x).toNat
  · have hz : zopz0zKzJ_u (s.reg x) (s.reg y) = true := by
      simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
      exact decide_eq_true (Int.ofNat_le.mpr hge)
    simp [hge, hz, run_readGpr _ _ h, run_readRegister _ h.pc,
      sign_extend, Sail.BitVec.signExtend, hJump]
  · have hz : zopz0zKzJ_u (s.reg x) (s.reg y) = false := by
      simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
      exact decide_eq_false (mt Int.ofNat_le.mp hge)
    simp [hge, hz, run_readGpr _ _ h, RETIRE_SUCCESS]

theorem run_JAL (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (d : Reg) (imm : BitVec 21) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (himm2 : (imm.signExtend 64).toNat % 2 = 0) (hpc2 : s.pc.toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JAL (imm, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + imm.signExtend 64)) d link) := by
  have hJump := run_jump_to m (s.pc + imm.signExtend 64)
    board.bare (access0_of_mod2 (mod2_add_even hpc2 himm2))
  change (execute_JAL imm (.Regidx d)).run m = _
  unfold execute_JAL
  simp [get_next_pc, sign_extend, Sail.BitVec.signExtend, run_readRegister _ h.pc,
    run_readRegister _ hlink, hJump, run_writeGpr, run_map]

theorem run_JALR_zero (m : SailMachine) (s : CPU) (h : RegistersAgree m s) (board : ScalarBoard m)
    (x d : Reg) (link : Addr) (hlink : m.regs.get? .nextPC = some link)
    (hx2 : (s.reg x).toNat % 2 = 0) :
    (executeSupported (.Make_instruction_J (.JALR (0#12, .Regidx x, .Regidx d)))).run m =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.reg x)) d link) := by
  have hMask : Sail.BitVec.update (s.reg x) 0 0#1 = s.reg x := by
    have h0 : (s.reg x)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [hx2]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    by_cases hne : i = 0
    · subst hne; simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', h0]
    · have hmaskBit : (18446744073709551614#64)[i] = true := by
        revert hi hne; revert i; decide
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', hmaskBit]
  have hJump := run_jump_to m (s.reg x) board.bare (access0_of_mod2 hx2)
  have hcf := run_zicfilp_off m board.bare
  have hElp : (update_elp_state (.Regidx x)).run m = .ok () m := by
    simp [update_elp_state, hcf]
  change (execute_JALR 0#12 (.Regidx x) (.Regidx d)).run m = _
  unfold execute_JALR
  simp [run_map, hElp, get_next_pc, sign_extend, Sail.BitVec.signExtend,
    run_readGpr _ _ h, run_readRegister _ hlink, hMask, hJump, run_writeGpr]

/-! ### `retireScalar` & `stepScalar` Wrappers -/

theorem retire_gpr {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (val : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (SailData.RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retire_gpr_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst val)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst val) := by
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  let written := writeGpr next dst val
  let m' := setPC written pc
  have hcpu : { cpuPut s dst val with pc := pc } = cpuPut (cpuAdvance s bytes) dst val := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst val)).trans (SystemRegistersAgree.setPC written pc))
  · rw [← hcpu]; exact (SailData.RegistersAgree.put (agree.regs.next pc) dst val).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

theorem retire_branch {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, ite_true, run_bind, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexec, Bool.false_eq_true, ite_false, run_bind, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl

theorem retire_branch_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (cond : Bool) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s bytes).pc) target
         else setNextPC m (cpuAdvance s bytes).pc)) :
    let nextPC := if cond then target else (cpuAdvance s bytes).pc
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := nextPC } := by
  intro nextPC
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  by_cases hc : cond = true
  · subst hc
    let after := setNextPC next target
    refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, ite_true, run_pure]
      rw [run_tick_pc _ target (lookup_setNextPC next target)]
    · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setNextPC next target)).trans (SystemRegistersAgree.setPC after target))
    · exact ((agree.regs.next fall).next target).setPC target
    · exact agree.ram.of_mem_eq rfl
  · have hc' : cond = false := Bool.eq_false_iff.mpr hc
    subst hc'
    refine ⟨setPC next fall, ?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
      simp only [hexpand, run_bind, hexec, Bool.false_eq_true, ite_false, run_pure]
      rw [run_tick_pc _ fall (lookup_setNextPC m fall)]
    · exact board.of_system ((SystemRegistersAgree.setNextPC m fall).trans
        (SystemRegistersAgree.setPC next fall))
    · exact (agree.regs.next fall).setPC fall
    · exact agree.ram.of_mem_eq rfl

theorem retire_jump_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s bytes).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ())
        (writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' { s with pc := target } := by
  let fall := (cpuAdvance s bytes).pc
  let next := setNextPC m fall
  let after := writeGpr (setNextPC next target) 0#5 fall
  have hafter : after = setNextPC next target := by simp [after, writeGpr]
  refine ⟨setPC after target, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    rw [show writeGpr (setNextPC (setNextPC m (cpuAdvance s bytes).pc) target) 0#5 (cpuAdvance s bytes).pc = after from hafter.symm]
    rw [run_tick_pc after target (by rw [hafter]; exact lookup_setNextPC next target)]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m fall).trans
      (SystemRegistersAgree.setNextPC next target)).trans (hafter ▸ SystemRegistersAgree.setPC (setNextPC next target) target))
  · exact hafter ▸ ((agree.regs.next fall).next target).setPC target
  · exact agree.ram.of_mem_eq (by rw [hafter]; rfl)

theorem retire_store_byte {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    execute_STORE1_RAM next s base src imm boardNext regsNext ramNext win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem retire_store_8 {canRead : Addr → Nat → Bool}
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
            else s.mem p } := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((SailData.RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem stepScalar_rvc {canRead : Addr → Nat → Bool}
    (m m' : SailMachine) (s : CPU) (agree : StateAgrees canRead m s)
    (board : ScalarBoard m) (hmod2 : s.pc.toNat % 2 = 0)
    (win2 : RAMWindow s.pc 2) (win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4)
    (map2 : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (map4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (hw : BitVec 16) (hread : readValue s.mem s.pc 2 = hw) (hrvc : isRVC hw = true)
    (inst : instruction) (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (hret : (retireScalar 2 inst).run m = .ok true m') :
    stepScalar.run m = .ok (some inst) m' := by
  have hfetch := fetch_RAM_rvc s.mem m s.pc board agree.regs.pc hmod2 win2 win4 agree.ram
    map2 map4 (hread ▸ hrvc)
  have hzca := board.compressed
  simp only [stepScalar, run_bind, hfetch, hread, hzca, Bool.not_true, Bool.false_eq_true,
    ite_false, hdec, hret, ite_true, run_pure]

theorem stepScalar_base {canRead : Addr → Nat → Bool}
    (m m' : SailMachine) (s : CPU) (agree : StateAgrees canRead m s)
    (board : ScalarBoard m) (hmod2 : s.pc.toNat % 2 = 0)
    (win4 : RAMWindow s.pc 4)
    (map4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan canRead s.pc 4 = true)
    (map2a : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead s.pc 2 = true)
    (map2b : is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan canRead (s.pc + 2#64) 2 = true)
    (w : BitVec 32) (hread : readValue s.mem s.pc 4 = w) (hrvc : isRVC (readValue s.mem s.pc 2) = false)
    (inst : instruction) (hdec : (ext_decode w).run m = .ok inst m)
    (hret : (retireScalar 4 inst).run m = .ok true m') :
    stepScalar.run m = .ok (some inst) m' := by
  have hfetch := fetch_RAM_base s.mem m s.pc board agree.regs.pc hmod2 win4 agree.ram
    map4 map2a map2b hrvc
  simp only [stepScalar, run_bind, hfetch, hread, hdec, hret, ite_true, run_pure]

/-! ### Generic Parameterized `GenericSailWalk` (`SailWalk` Deduplication) -/

inductive GenericSailWalk (instRet : instruction → Bool)
    (dataAccessesAt : CPU → instruction → List DataAccess)
    (cpuStep : CPU → instruction → CPU)
    (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      instRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = cpuStep s i →
      StateAgrees canRead m' s' →
      GenericSailWalk instRet dataAccessesAt cpuStep canRead m s m' s'
        [⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {i : instruction} {evs : List Event} :
      instRet i = false →
      stepScalar.run m = .ok (some i) m1 →
      s1 = cpuStep s i →
      StateAgrees canRead m1 s1 →
      GenericSailWalk instRet dataAccessesAt cpuStep canRead m1 s1 m' s' evs →
      GenericSailWalk instRet dataAccessesAt cpuStep canRead m s m' s'
        (⟨s.pc, s.reg 2#5, dataAccessesAt s i, none⟩ :: evs)

theorem GenericSailWalk.unique {instRet : instruction → Bool}
    {dataAccessesAt : CPU → instruction → List DataAccess}
    {cpuStep : CPU → instruction → CPU}
    {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : GenericSailWalk instRet dataAccessesAt cpuStep canRead m s m₁' s₁' evs₁)
    (w₂ : GenericSailWalk instRet dataAccessesAt cpuStep canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hret hstep hs hagree =>
    cases w₂ with
    | last _ hstep2 hs2 _ =>
      rw [hstep] at hstep2
      cases hstep2
      exact ⟨rfl, hs.trans hs2.symm, rfl⟩
    | step hnret hstep2 _ _ _ =>
      rw [hstep] at hstep2
      cases hstep2
      exact absurd hret (by simp [hnret])
  | step hnret hstep hs hagree _ ih =>
    cases w₂ with
    | last hret hstep2 _ _ =>
      rw [hstep] at hstep2
      cases hstep2
      exact absurd hret (by simp [hnret])
    | step _ hstep2 hs2 _ w₂' =>
      rw [hstep] at hstep2
      cases hstep2
      subst hs; subst hs2
      obtain ⟨rfl, rfl, rfl⟩ := ih w₂'
      exact ⟨rfl, rfl, rfl⟩

/-! ### Reusable Data-RAM Memory & Code-Fetch Lemmas (`SailData.Mem`) -/

namespace Mem

open Lantern.Reference

theorem addr_add_nat (a k : Nat) (hk : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

theorem addr_within_sub {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

def store64Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    Lantern.Reference.Memory := fun p =>
  if p = a + 7#64 then v.extractLsb' 56 8
  else if p = a + 6#64 then v.extractLsb' 48 8
  else if p = a + 5#64 then v.extractLsb' 40 8
  else if p = a + 4#64 then v.extractLsb' 32 8
  else if p = a + 3#64 then v.extractLsb' 24 8
  else if p = a + 2#64 then v.extractLsb' 16 8
  else if p = a + 1#64 then v.extractLsb' 8 8
  else if p = a then v.extractLsb' 0 8
  else m p

theorem store64Mem_outside (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 64)
    (hfit : Fits base 8) (p : Address) (hnot : ¬Within base 8 p) :
    store64Mem m (addr base) v p = m p := by
  have heq : ∀ j < 8, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heqp
    apply hnot
    rw [heqp]
    simpa only [Nat.add_zero] using addr_within_sub hfit (off := 0) (by omega) hj
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  have h4 := heq 4 (by omega); have h5 := heq 5 (by omega)
  have h6 := heq 6 (by omega); have h7 := heq 7 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store64Mem, h0, h1, h2, h3, h4, h5, h6, h7]

theorem store64Mem_byte (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 64)
    (hfit : Fits base 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 8, (addr base + BitVec.ofNat 64 k).toNat = base + k := by
    intro k hk
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : base < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by unfold Fits at hfit; omega : base + k < 2 ^ 64)]
  have haddr : ∀ k < 8, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k hk => by
    apply BitVec.eq_of_toNat_eq
    rw [hnat k hk, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  have hne : ∀ k < 8, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := fun k hk hne heq => by
    have h1 := congrArg BitVec.toNat heq
    rw [hnat k hk, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at h1
    omega
  rw [← haddr j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [store64Mem] <;> omega

theorem read64Mem_eq_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    (read64Mem m (addr a)).toNat = u64At m a := by
  have h1 : ∀ k < 8, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k _ =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hb : ∀ k, (m (addr (a + k))).toNat < 256 := fun k => (m _).isLt
  have hor : ∀ x y : Nat, y < 256 → (x <<< 8) ||| y = 256 * x + y := by
    intro x y hy
    rw [Nat.shiftLeft_eq, show x * 2 ^ 8 = 256 * x by omega]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 8
    · have h256 : (256 : Nat) = 2 ^ (8 - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h256x : 256 * x = (2 ^ (8 - k) * x) * 2 ^ k := by
        rw [h256]; exact Nat.mul_right_comm _ _ _
      have heq8k : 8 - k = (8 - k - 1) + 1 := by omega
      have hpow : 2 ^ (8 - k) = 2 * 2 ^ (8 - k - 1) := by
        calc 2 ^ (8 - k) = 2 ^ ((8 - k - 1) + 1) := congrArg (2 ^ ·) heq8k
          _ = 2 ^ (8 - k - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (8 - k - 1) := Nat.mul_comm _ _
      have h0 : (256 * x).testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h256x,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow, Nat.mul_assoc]
        simp [Nat.mul_mod_right]
      have h1' : (256 * x + y).testBit k = y.testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hadd : 256 * x + y = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by
          calc 256 * x + y = y + 256 * x := Nat.add_comm _ _
            _ = y + (2 ^ (8 - k) * x) * 2 ^ k := by rw [h256x]
            _ = y + ((2 * 2 ^ (8 - k - 1)) * x) * 2 ^ k := by rw [hpow]
            _ = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by rw [Nat.mul_assoc 2 _ x]
        rw [hadd, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp [Nat.add_mul_mod_self_left]
      rw [h0, h1', Bool.false_or]
    · have hy8 : y < 2 ^ 8 := hy
      have hpow_le : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : y < 2 ^ k := Nat.lt_of_lt_of_le hy8 hpow_le
      have hyk : y.testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      have h8k : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv0 : 256 * x / 2 ^ k = x / 2 ^ (k - 8) := by
        rw [h8k, show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_div_mul_left _ _ (by decide)]
      have hd : (256 * x + y) / 2 ^ k = (256 * x) / 2 ^ k := by
        have hx0 : 256 * x = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
          have hdm := (Nat.div_add_mod x (2 ^ (k - 8))).symm
          calc 256 * x = 2 ^ 8 * x := rfl
            _ = 2 ^ 8 * (2 ^ (k - 8) * (x / 2 ^ (k - 8)) + x % 2 ^ (k - 8)) := by rw [← hdm]
            _ = (2 ^ 8 * 2 ^ (k - 8)) * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
                rw [Nat.mul_add, Nat.mul_assoc]
            _ = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by rw [← h8k]
        have hsum : 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ k := by
          have hm : x % 2 ^ (k - 8) < 2 ^ (k - 8) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          calc 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ 8 * (x % 2 ^ (k - 8)) + 2 ^ 8 := by omega
            _ = 2 ^ 8 * (x % 2 ^ (k - 8) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 2 ^ 8 * 2 ^ (k - 8) := Nat.mul_le_mul_left _ hm
            _ = 2 ^ k := h8k.symm
        have hxy : 256 * x + y = (2 ^ 8 * (x % 2 ^ (k - 8)) + y) + (x / 2 ^ (k - 8)) * 2 ^ k := by
          rw [hx0, Nat.mul_comm (2 ^ k)]; omega
        rw [hxy, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsum, Nat.zero_add, hdiv0]
      have h1' : (256 * x + y).testBit k = (256 * x).testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd]
      rw [hyk, Bool.or_false, h1']
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
  dsimp only [addr] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  simp only [read64Mem,
    h1 1 (by omega), h1 2 (by omega), h1 3 (by omega), h1 4 (by omega),
    h1 5 (by omega), h1 6 (by omega), h1 7 (by omega),
    u64At, readLE, byteAt, addr,
    BitVec.append_eq, BitVec.toNat_append, UInt8.toNat]
  rw [show a + 1 + 1 = a + 2 from rfl,
    show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl,
    show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl,
    show a + 6 + 1 = a + 7 from rfl,
    show BitVec.ofNat 64 a = BitVec.ofNat 64 (a + 0) from rfl,
    hor _ _ hb6, hor _ _ hb5, hor _ _ hb4, hor _ _ hb3,
    hor _ _ hb2, hor _ _ hb1, hor _ _ hb0]
  omega

theorem readLE_lt (m : Lantern.Reference.Memory) (a n : Nat) :
    readLE m a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    unfold readLE
    have h1 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have h2 := ih (a + 1)
    rw [Nat.pow_succ']
    omega

theorem u64At_lt (m : Lantern.Reference.Memory) (a : Nat) :
    u64At m a < 2 ^ 64 := by
  simpa [u64At, show (256 : Nat) ^ 8 = 2 ^ 64 by decide] using readLE_lt m a 8

theorem read64Mem_eq_ofNat_u64At (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 8) :
    read64Mem m (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At m a hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

theorem u64At_store64Mem (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) :
    u64At (store64Mem m (addr a) v) a = v.toNat := by
  have hb (j : Nat) (hj : j < 8) :
      (byteAt (store64Mem m (addr a) v) (a + j)).toNat = (v.toNat / 256 ^ j) % 256 := by
    unfold byteAt
    rw [store64Mem_byte m a v hfit j hj]
    change (v.extractLsb' (8 * j) 8).toNat = (v.toNat / 256 ^ j) % 256
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      show (2 ^ (8 * j) : Nat) = 256 ^ j by
        rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
  have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
  have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [u64At, readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  omega

theorem readValue_code_2 (s : CPU) (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 1 < textBytes)
    (hMem : ∀ i < textBytes, s.mem (base + BitVec.ofNat 64 i) = byteAt i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 2 =
      ((byteAt (off + 1)).append (byteAt off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) hoff
  rw [readValue_two]
  dsimp only [read16Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add], h0, h1]

theorem readValue_code_4 (s : CPU) (base : Addr) (textBytes : Nat) (byteAt : Nat → BitVec 8)
    (off : Nat) (hoff : off + 3 < textBytes)
    (hMem : ∀ i < textBytes, s.mem (base + BitVec.ofNat 64 i) = byteAt i) :
    readValue s.mem (base + BitVec.ofNat 64 off) 4 =
      ((((byteAt (off + 3)).append (byteAt (off + 2))).append
        (byteAt (off + 1))).append (byteAt off)) := by
  have h0 := hMem off (by omega)
  have h1 := hMem (off + 1) (by omega)
  have h2 := hMem (off + 2) (by omega)
  have h3 := hMem (off + 3) hoff
  rw [readValue_four]
  dsimp only [read32Mem]
  rw [show (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 2#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show (base + BitVec.ofNat 64 off) + 3#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      h0, h1, h2, h3]

end Mem

end Lantern.Proofs.RISCV64.SailData
end
