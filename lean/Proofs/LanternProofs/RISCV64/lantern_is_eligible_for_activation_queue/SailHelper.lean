import LanternModels.RISCV64
import LanternReference.Common
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers

/-!
RV64GC Sail memory/execution bridge for `lantern_is_eligible_for_activation_queue`,
built directly on `LanternProofs.RISCV64.Helpers` (`RegistersAgree`, `BareMachine`,
`SystemRegistersAgree`, `exec_ITYPE`, `exec_SHIFTIOP`, `exec_BLTU`, `run_jump_to`, ...).
Adds `ScalarBoard`, `RAMWindow`, `RAMAgrees`, `execute_LOAD8_RAM`, `execute_STORE8_RAM`,
`exec_LUI`, and `exec_BNE`.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_eligible_for_activation_queue.SailPort

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers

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

def scalarRAMState : SailMachine :=
  let regs := (default : SailMachine).regs
    |>.insert Register.cur_privilege .Machine
    |>.insert Register.mstatus 0
    |>.insert Register.mseccfg 0
    |>.insert Register.pmpcfg_n (.replicate 64 0)
    |>.insert Register.pmpaddr_n (.replicate 64 0)
    |>.insert Register.htif_tohost_base none
    |>.insert Register.pma_regions [scalarRAMRegion]
  { (default : SailMachine) with regs }

def scalarBoardState : SailMachine :=
  { scalarRAMState with regs := scalarRAMState.regs.insert .misa 0x800000000014112d }

theorem scalarBoardState_board : ScalarBoard scalarBoardState := by
  constructor <;> simp [scalarBoardState, scalarRAMState, Std.ExtDHashMap.get?_insert]

theorem ScalarBoard.of_system {s next : SailMachine}
    (board : ScalarBoard s) (same : SystemRegistersAgree s next) : ScalarBoard next :=
  ⟨(same .misa ⟨by decide, by decide, rfl⟩).trans board.misa,
   (same .cur_privilege ⟨by decide, by decide, rfl⟩).trans board.privilege,
   (same .mstatus ⟨by decide, by decide, rfl⟩).trans board.status,
   (same .mseccfg ⟨by decide, by decide, rfl⟩).trans board.security,
   (same .pmpcfg_n ⟨by decide, by decide, rfl⟩).trans board.pmpConfig,
   (same .pmpaddr_n ⟨by decide, by decide, rfl⟩).trans board.pmpAddresses,
   (same .htif_tohost_base ⟨by decide, by decide, rfl⟩).trans board.htif,
   (same .pma_regions ⟨by decide, by decide, rfl⟩).trans board.pma⟩

theorem ScalarBoard.bare {s : SailMachine} (board : ScalarBoard s) : BareMachine s :=
  ⟨board.privilege, ⟨0, board.status, rfl⟩, ⟨0x800000000014112d, board.misa, rfl⟩, board.security⟩

theorem ScalarBoard.compressed {s : SailMachine} (board : ScalarBoard s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  run_zca_ok s board.bare

def RAMWindow (a : Addr) (n : Nat) : Prop :=
  0x80000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x100000000

theorem RAMWindow.noWrap {a : Addr} {n : Nat} (place : RAMWindow a n) :
    a.toNat + n ≤ 2 ^ 64 := by
  obtain ⟨_, h⟩ := place; omega

theorem RAMWindow.offset {a : Addr} {n k size : Nat} (place : RAMWindow a n)
    (within : k + size ≤ n) (positive : 0 < size) :
    RAMWindow (a + BitVec.ofNat 64 k) size := by
  have window := place.2
  have hlt1 : k < 2 ^ 64 := by omega
  have hlt2 : a.toNat + k < 2 ^ 64 := by omega
  have toNat : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  exact ⟨by rw [toNat]; exact Nat.le_trans place.1 (Nat.le_add_right _ _),
    by rw [toNat]; omega⟩

theorem RAMWindow.matched {a : Addr} {n : Nat} (place : RAMWindow a n) :
    matching_pma_region [scalarRAMRegion] (.Physaddr a) n = some scalarRAMRegion := by
  have lower := place.1
  have upper := place.2
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have endNat : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, size, Nat.mod_eq_of_lt (by omega)]
  have lowLe : (0x80000000#64) ≤ a := by simpa [BitVec.le_def] using lower
  have endLe : (0x80000000#64) ≤ a + BitVec.ofNat 64 n := by
    rw [BitVec.le_def, endNat]
    change 0x80000000 ≤ a.toNat + n
    omega
  have region : range_subset a (BitVec.ofNat 64 n) 0x80000000#64 0x80000000#64 = true := by
    have hLow := BitVec.toNat_sub_of_le lowLe
    have hEnd := BitVec.toNat_sub_of_le endLe
    simp [range_subset, zopz0zIzJ_u, Sail.BitVec.toNatInt, hLow, hEnd, endNat]
    omega
  have widthBits : Sail.get_slice_int 64 (n : Int) 0 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sail.get_slice_int, BitVec.extractLsb',
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    exact Nat.mod_mod_of_dvd n (by decide)
  have regionBits : zero_extend (m := 64) (bits_of_physaddr (.Physaddr a)) = a := rfl
  have baseEq : scalarRAMRegion.base = 0x80000000#64 := rfl
  have sizeEq : scalarRAMRegion.size = 0x80000000#64 := rfl
  change matching_pma_region_bits_range [scalarRAMRegion] _ _ = some scalarRAMRegion
  simp [matching_pma_region_bits_range, regionBits, widthBits, to_bits, baseEq, sizeEq, region]

theorem lookup_writeGpr_nextPC' (m : SailMachine) (d : Reg) (v : Addr) :
    (writeGpr m d v).regs.get? .nextPC = m.regs.get? .nextPC :=
  lookup_writeGpr_nextPC m d v

theorem run_retireScalar (m m' : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i : instruction) (target : Addr)
    (hrun : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, hrun,
    run_pure, run_tick_pc _ _ htarget]

theorem run_retireScalar_expanded (m m' : SailMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (i expanded : instruction) (target : Addr)
    (hexpand : (executeSupported i).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.ExecuteAs expanded) (setNextPC m (s.pc + BitVec.ofNat 64 bytes)))
    (hrun : (executeSupported expanded).run (setNextPC m (s.pc + BitVec.ofNat 64 bytes)) =
      .ok (.Retire_Success ()) m')
    (htarget : m'.regs.get? .nextPC = some target) :
    (retireScalar bytes i).run m = .ok true (setPC m' target) := by
  simp only [retireScalar, run_bind, run_get_arch_pc m s h, run_set_next_pc, hexpand, hrun,
    run_pure, run_tick_pc _ _ htarget]

theorem zicfilp_disabled_in_machine (m : SailMachine) (hb : BareMachine m) :
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m :=
  run_zicfilp_off m hb

theorem run_stepScalar_rvc (m m' : SailMachine) (bits : BitVec 16) (i : instruction)
    (hfetch : (fetch ()).run m = .ok (.F_RVC bits) m)
    (hzca : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (hdec : (ext_decode_compressed bits).run m = .ok i m)
    (hret : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  simp only [stepScalar, run_bind, hfetch, hzca, hdec, hret, run_pure, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true]

theorem run_stepScalar_base (m m' : SailMachine) (bits : BitVec 32) (i : instruction)
    (hfetch : (fetch ()).run m = .ok (.F_Base bits) m)
    (hdec : (ext_decode bits).run m = .ok i m)
    (hret : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  simp only [stepScalar, run_bind, hfetch, hdec, hret, run_pure, ite_true]

/-! ## RAM & Physical Checks -/

def canReadSpan (canRead : Addr → Nat → Bool) (a : Addr) : Nat → Bool
  | 0 => true
  | n + 1 => canRead a 1 && canReadSpan canRead (a + 1#64) n

def RAMAgrees (canRead : Addr → Nat → Bool) (m : Lantern.Reference.Memory) (s : SailMachine) : Prop :=
  ∀ a : Addr, canRead a 1 = true → s.mem.get? a.toNat = some (m a)

theorem RAMAgrees.of_mem_eq {canRead : Addr → Nat → Bool} {before after : SailMachine}
    {m : Lantern.Reference.Memory} (h : RAMAgrees canRead m before) (same : after.mem = before.mem) :
    RAMAgrees canRead m after := by
  intro a ha; rw [same]; exact h a ha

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

theorem readValue_two (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 2 = read16Mem m a := rfl
theorem readValue_four (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 4 = read32Mem m a := by
  simp [readValue, read32Mem, BitVec.add_assoc]
theorem readValue_eight (m : Lantern.Reference.Memory) (a : Addr) : readValue m a 8 = read64Mem m a := by
  simp [readValue, read64Mem, BitVec.add_assoc]

private theorem toNat_succ (a : Addr) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem readByte_run {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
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
    have atBase := readByte_run m s a agree mapped.1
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
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]
        rfl
      · omega

def write8Mem (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 8) : Lantern.Reference.Memory :=
  fun p => if p = a then v else m p

def writeByteList (m : Lantern.Reference.Memory) (bytes : List (Nat × BitVec 8)) : Lantern.Reference.Memory :=
  bytes.foldl (fun m (a, v) => write8Mem m (BitVec.ofNat 64 a) v) m

private def putByte (s : SailMachine) (address : Nat) (value : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert address value }

def putByteList (s : SailMachine) (bytes : List (Nat × BitVec 8)) : SailMachine :=
  bytes.foldl (fun s (a, v) => putByte s a v) s

@[simp] theorem putByteList_regs (s : SailMachine) (bytes : List (Nat × BitVec 8)) :
    (putByteList s bytes).regs = s.regs := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => exact ih (putByte s p.1 p.2)

private theorem writeByte_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 8) (agree : RAMAgrees canRead m s) :
    RAMAgrees canRead (write8Mem m a v) (putByte s a.toNat v) := by
  intro q hq
  by_cases same : q = a
  · subst q; simp [putByte, write8Mem]
  · have diff : q.toNat ≠ a.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    have diff' : a.toNat ≠ q.toNat := Ne.symm diff
    simpa [putByte, Std.ExtHashMap.getElem?_insert, diff, diff', write8Mem, same] using agree q hq

private theorem writeByteList_agrees {canRead : Addr → Nat → Bool}
    (bytes : List (Nat × BitVec 8)) (m : Lantern.Reference.Memory) (s : SailMachine)
    (agree : RAMAgrees canRead m s) (within : ∀ p ∈ bytes, p.1 < 2 ^ 64) :
    RAMAgrees canRead (writeByteList m bytes) (putByteList s bytes) := by
  induction bytes generalizing m s with
  | nil => exact agree
  | cons p bytes ih =>
    rcases p with ⟨a, v⟩
    have bound := within (a, v) List.mem_cons_self
    have step := writeByte_agrees m s (BitVec.ofNat 64 a) v agree
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at step
    exact ih (write8Mem m (BitVec.ofNat 64 a) v) (putByte s a v) step
      (fun q hq => within q (List.mem_cons_of_mem _ hq))

private theorem forM_writeByte (bytes : List (Nat × BitVec 8)) (s : SailMachine) :
    (bytes.forM (fun (a, v) => PreSail.writeByte (ue := exception) a v)).run s =
      .ok PUnit.unit (putByteList s bytes) := by
  induction bytes generalizing s with
  | nil => rfl
  | cons p bytes ih => rcases p with ⟨a, v⟩; exact ih (putByte s a v)

def storeBytes (a : Addr) {n : Nat} (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

theorem writeBytes_ram (s : SailMachine) (a : Addr) (n : Nat) (v : BitVec (8 * n)) :
    (PreSail.writeBytes (ue := exception) a.toNat v).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have h := forM_writeByte (storeBytes a v) s
  change ((storeBytes a v).forM (fun (a, v) => PreSail.writeByte a v) >>= fun _ =>
      pure true).run s = _
  simp only [EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]; rfl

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
  simp [writeByteList, storeBytes, List.ofFn_succ, write8Mem, ha]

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
    (htif : s.regs.get? Register.htif_tohost_base = some none)
    (noCLINT : ¬ (0x02000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x020c0000))
    (noSig : ¬ (0x0c000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x0c000020)) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have b1 : BitVec.toNat plat_clint_base = 0x02000000 := rfl
  have s1 : BitVec.toNat plat_clint_size = 0x000c0000 := rfl
  have b2 : BitVec.toNat plat_sig_base = 0x0c000000 := rfl
  have s2 : BitVec.toNat plat_sig_size = 0x20 := rfl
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
      run_readRegister s htif, run_pure, Bool.false_and]

theorem pma_aligned (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (regions : List PMA_Region) (region : PMA_Region)
    (lookup : s.regs.get? Register.pma_regions = some regions)
    (matched : matching_pma_region regions (.Physaddr a) n = some region)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : (access = .Load .Data ∧ region.attributes.readable = true) ∨
      (access = .Store .Data ∧ region.attributes.writable = true) ∨
      (access = .InstructionFetch () ∧ region.attributes.executable = true)) :
    (pmaCheck (.Physaddr a) n access .PBMT_PMA false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  rcases allowed with ⟨rfl, right⟩ | ⟨rfl, right⟩ | ⟨rfl, right⟩ <;>
    simp [pmaCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
      EStateM.get, lookup, matched, override_PMA, right, Functions.not,
      PreSail.sail_assert, LeanRV64D.sail_assert, mag_pma_check, is_mag_applicable_access, aligned]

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
theorem pmp_disabled (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload)
    (cfg : s.regs.get? Register.pmpcfg_n = some (.replicate 64 0))
    (adrs : s.regs.get? Register.pmpaddr_n = some (.replicate 64 0)) :
    (pmpCheck (.Physaddr a) n access .Machine).run s = .ok none s := by
  have cfgRead := run_readRegister s cfg
  have addrRead (i : Nat) (h : i < 64) := pmpAddr_zero s i h cfg adrs
  simp only [EStateM.run] at cfgRead
  simp [pmpCheck, sys_pmp_count, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, ForIn.forIn, ForIn'.forIn', IntRange.forIn',
    IntRange.forIn'.loop, Membership.mem, cfgRead, addrRead, pmpMatch_off,
    GetElem?.getElem!,
    show (Privilege.Machine == .Machine) = true from rfl]

theorem ScalarBoard.physical {s : SailMachine} (board : ScalarBoard s)
    {a : Addr} {n : Nat} (place : RAMWindow a n)
    (aligned : is_aligned_paddr (.Physaddr a) n = true)
    (allowed : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()) :
    PhysicalRAM s a n access := by
  refine ⟨place.noWrap, pma_aligned s a n access [scalarRAMRegion] scalarRAMRegion
    board.pma place.matched aligned ?_, pmp_disabled s a n access board.pmpConfig board.pmpAddresses⟩
  rcases allowed with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem ScalarBoard.ordinary {s : SailMachine} (board : ScalarBoard s)
    {a : Addr} {n : Nat} (place : RAMWindow a n) :
    (within_mmio_readable (.Physaddr a) n).run s = .ok false s ∧
    (within_mmio_writable (.Physaddr a) n).run s = .ok false s := by
  have h := place.1
  exact ordinary_mmio s a n board.htif (by omega) (by omega)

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

theorem scalarDataRAM8_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 8 = 0) :
    ScalarDataRAM s a 8 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(8 : Nat) : Int) = Int.ofNat (a.toNat % 8) := Int.ofNat_tmod a.toNat 8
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

private theorem bare_translation_mode : (Privilege.Machine == .Machine) = true := rfl
private theorem same_bare : (SATPMode.Bare != .Bare) = false := rfl
private theorem eq_bare : (SATPMode.Bare == .Bare) = true := rfl

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, effectivePrivilege, translationMode, Functions.not, bare_translation_mode, same_bare, eq_bare])

theorem physicalRAM_pma (s : SailMachine) (a : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (ram : PhysicalRAM s a n access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) n false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, attrs]

theorem translateAddr_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload)
    (scalar : access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ())
    (bare : BareMachine s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  rcases scalar with rfl | rfl | rfl <;>
    simp [translateAddr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, hStatus, hPriv, effectivePrivilege, hMprv, translationMode,
      is_shadow_stack_access, bits_of_virtaddr, init_ext_ptw,
      show (Privilege.Machine == .Machine) = true from rfl,
      show (SATPMode.Bare == .Bare) = true from rfl, zero_extend, Sail.BitVec.zeroExtend]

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
    read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
  have fullWidth : (8 * (n : Int)).toNat = 8 * n := by omega
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', fullWidth, zeros, BitVec.zeroExtend]
  have sliceWidth : (8 * (n : Int) - 1).toNat - (0 * (n : Int)).toNat + 1 = 8 * n := by omega
  rw [sliceWidth]; simp

theorem mem_read_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (n : Nat) (access : MemoryAccessType mem_payload) (positive : 0 < n)
    (bare : BareMachine s) (ram : PhysicalRAM s a n access)
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (mem_read access .PBMT_PMA (.Physaddr a) n false false false).run s =
      .ok (.Ok (readValue m a n)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have read := checked_mem_read_RAM m s a n access positive ram ordinary agree mapped
  simp only [EStateM.run] at read
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get,
    EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, read]

theorem fetchBytes_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (start a : Addr) (n : Nat) (positive : 0 < n) (bare : BareMachine s)
    (ram : PhysicalRAM s a n (.InstructionFetch ()))
    (ordinary : (within_mmio_readable (.Physaddr a) n).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (mapped : canReadSpan canRead a n = true) :
    (fetch_bytes start a n).run s = .ok (.FetchBytes_Success (readValue m a n)) s := by
  have addr := translateAddr_bare s a (.InstructionFetch ()) (Or.inr (Or.inr rfl)) bare
  have read := mem_read_RAM m s a n (.InstructionFetch ()) positive bare ram ordinary agree mapped
  simp only [EStateM.run] at addr read
  simp [fetch_bytes, ext_fetch_check_pc, SailME.run, PreSailME.run, ExceptT.run,
    ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, read]

def instructionBits (m : Lantern.Reference.Memory) (pc : Addr) : FetchResult :=
  if isRVC (read16Mem m pc) then .F_RVC (read16Mem m pc) else .F_Base (read32Mem m pc)

theorem halfwordAddress (a : Addr) (aligned : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have bitZero := Nat.mod_two_eq_zero_iff_testBit_zero.mp aligned
  unfold Sail.BitVec.access
  rw [getElem!_pos a 0 (by decide)]
  simp [BitVec.getElem_eq_testBit_toNat, bitZero]

theorem fetch_RAM {canRead : Addr → Nat → Bool} (s : SailMachine) (m : Lantern.Reference.Memory)
    (pc : Addr) (regPC : s.regs.get? .PC = some pc)
    (halfAligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (bare : BareMachine s) (agree : RAMAgrees canRead m s)
    (word : is_aligned_vaddr (.Virtaddr pc) 4 = true →
      PhysicalRAM s pc 4 (.InstructionFetch ()) ∧
      (within_mmio_readable (.Physaddr pc) 4).run s = .ok false s ∧
      canReadSpan canRead pc 4 = true)
    (low : is_aligned_vaddr (.Virtaddr pc) 4 = false →
      PhysicalRAM s pc 2 (.InstructionFetch ()) ∧
      (within_mmio_readable (.Physaddr pc) 2).run s = .ok false s ∧
      canReadSpan canRead pc 2 = true)
    (high : is_aligned_vaddr (.Virtaddr pc) 4 = false → isRVC (read16Mem m pc) = false →
      PhysicalRAM s (pc + 2#64) 2 (.InstructionFetch ()) ∧
      (within_mmio_readable (.Physaddr (pc + 2#64)) 2).run s = .ok false s ∧
      canReadSpan canRead (pc + 2#64) 2 = true) :
    (fetch ()).run s = .ok (instructionBits m pc) s := by
  have readPC := run_readRegister s regPC
  have wordFetch := run_ziccif_ok s
  have upper : Sail.BitVec.addInt pc 2 = pc + 2#64 := rfl
  have group (a b c d : BitVec 8) : (a.append b).append (c.append d) = ((a.append b).append c).append d :=
    BitVec.append_assoc'
  have joined : BitVec.append (read16Mem m (pc + 2#64)) (read16Mem m pc) = read32Mem m pc := by
    simp only [read32Mem, read16Mem, BitVec.add_assoc]; apply group
  have first : Sail.BitVec.extractLsb (read32Mem m pc) 15 0 = read16Mem m pc := by
    rw [← joined]; exact BitVec.extractLsb'_append_eq_right
  cases aligned : is_aligned_vaddr (.Virtaddr pc) 4 with
  | true =>
    have hw := word aligned
    have fb := fetchBytes_RAM m s pc pc 4 (by decide) bare hw.1 hw.2.1 agree hw.2.2
    rw [readValue_four] at fb
    change (fetch_bytes pc pc 4).run s = .ok (.FetchBytes_Success (read32Mem m pc)) s at fb
    cases short : isRVC (read16Mem m pc) <;>
      simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
        run_map, run_exceptT_andM_pure,
        run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc, readPC,
        halfAligned, compressed, wordFetch, aligned, fb, first, short, instructionBits, Functions.not]
  | false =>
    have hl := low aligned
    have fbLow := fetchBytes_RAM m s pc pc 2 (by decide) bare hl.1 hl.2.1 agree hl.2.2
    rw [readValue_two] at fbLow
    cases short : isRVC (read16Mem m pc) with
    | false =>
      have hh := high aligned short
      have fbHigh := fetchBytes_RAM m s pc (pc + 2#64) 2 (by decide) bare hh.1 hh.2.1 agree hh.2.2
      rw [readValue_two] at fbHigh
      simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
        run_map, run_exceptT_andM_pure,
        run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc, readPC,
        halfAligned, compressed, aligned, fbLow, upper, fbHigh, short,
        instructionBits, Functions.not]
      exact joined
    | true =>
      simp [fetch, SailME.run, PreSailME.run, liftM, lift_sail,
        ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift, ExceptT.run_map,
        run_map, run_exceptT_andM_pure,
        run_exceptT_orM_pure, Except.map, get_config_rvfi, ext_fetch_check_pc, readPC,
        halfAligned, compressed, aligned, fbLow, short, instructionBits, Functions.not]

theorem transformDataAddress_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine s) (mask : s.regs.get? Register.mseccfg = some 0) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simpState [transform_effective_address, andM, orM, toBool, hStatus, hMprv, hPriv, get_pmlen,
      is_pmm_applicable, get_pmm, mask, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

theorem vmem_read_addr_8_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (bare : BareMachine s) (dataRAM : ScalarDataRAM s a 8)
    (ram : PhysicalRAM s a 8 (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) 8).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 8 = true) :
    (vmem_read_addr (.Virtaddr a) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (read64Mem m a)) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have page := dataRAM.singlePage
  have alignment := dataRAM.aligned
  have addr := translateAddr_bare s a (.Load .Data) (Or.inl rfl) bare
  have rd := mem_read_RAM m s a 8 (.Load .Data) (by decide) bare ram ordinary agree allowed
  rw [readValue_eight] at rd
  simp only [EStateM.run] at page addr rd
  simpState [vmem_read_addr, translate_and_read_value, hStatus, hMprv, hPriv, page, alignment, addr, rd,
    sys_misaligned_order_decreasing, bits_of_virtaddr, PreSail.assert, PreSail.sail_assert,
    LeanRV64D.sail_assert, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]

theorem execute_LOAD8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    ScalarDataRAM m a 8 → PhysicalRAM m a 8 (.Load .Data) →
    (within_mmio_readable (.Physaddr a) 8).run m = .ok false m →
    canReadSpan canRead a 8 = true →
    (execute_LOAD imm (.Regidx base) (.Regidx dst) false 8).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (read64Mem s.mem a)) := by
  intro a dataRAM ram ordinary allowed
  have adr : (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Load .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    have rd := run_readGpr m s regs base
    have ta := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) bare dataRAM.noPointerMask
    simp only [EStateM.run] at rd ta
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, rd, ta, a]
  have val := vmem_read_addr_8_RAM s.mem m a bare dataRAM ram ordinary agree allowed
  have read : (vmem_read (.Regidx base) (imm.signExtend 64) 8 (.Load .Data) false false false).run m =
      .ok (.Ok (read64Mem s.mem a)) m := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_read, adr, val]; rfl
  have wr := run_writeGpr m dst (read64Mem s.mem a)
  have widthCheck : (8 : Int) ≤ Functions.xlen_bytes := by decide
  unfold execute_LOAD
  simp only [Int.toNat]
  simp only [run_bind, run_pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck, decide_true, ite_true, Bool.false_eq_true, ite_false,
    sign_extend, Sail.BitVec.signExtend, read, wr, RETIRE_SUCCESS, extend_value, BitVec.signExtend_eq]

theorem execute_STORE8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ScalarDataRAM m a 8 → PhysicalRAM m a 8 (.Store .Data) →
    (within_mmio_writable (.Physaddr a) 8).run m = .ok false m →
    ∃ m', (execute_STORE imm (.Regidx src) (.Regidx base) 8).run m = .ok (.Retire_Success ()) m' ∧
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
  intro a v dataRAM ram ordinary
  have adr : (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Store .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    have rd := run_readGpr m s regs base
    have ta := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) bare dataRAM.noPointerMask
    simp only [EStateM.run] at rd ta
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, rd, ta, a]
  have val : (vmem_write_addr (.Virtaddr a) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
    obtain ⟨status, hStatus, hMprv⟩ := bare.status
    have hPriv := bare.privilege
    have page := dataRAM.singlePage
    have alignment := dataRAM.aligned
    have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) bare
    have ea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m = .ok (.Ok ()) m := by
      have pma := physicalRAM_pma m a 8 (.Store .Data) ram
      have pmp := ram.protection
      simp only [EStateM.run] at pma pmp
      simpState [mem_write_ea, effectivePrivilege, default_meta,
        pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
        Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
        untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert,
        addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
        write_ram_ea, hStatus, hMprv, hPriv]
    have wr_plain := write_ram_plain m a 8 (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 63 0) 63 0)
    have hSb : storeBytes (n := 8) a (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 63 0) 63 0) =
        storeBytes (n := 8) a v := by
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
    have pma := physicalRAM_pma m a 8 (.Store .Data) ram
    have pmp := ram.protection
    have wr : (checked_mem_write (.Physaddr a) 8 (Sail.BitVec.extractLsb v 63 0)
        (.Store .Data) .PBMT_PMA .Machine () false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
      simp only [EStateM.run, hSb] at pma pmp ordinary wr_plain
      simp [checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
        pure, EStateM.pure, pma, pmp, ordinary, Functions.split_misaligned,
        Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
        write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
        addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl, wr_plain]
    have wmv : (mem_write_value (.Physaddr a) 8 (Sail.BitVec.extractLsb v 63 0)
        (.Store .Data) .PBMT_PMA false false false).run m =
        .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
      simp only [EStateM.run] at wr
      simpState [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
        hStatus, hMprv, hPriv, wr]
    simp only [EStateM.run] at page addr ea wmv
    simpState [vmem_write_addr, hStatus, hMprv, hPriv, page, alignment, addr, ea, wmv,
      sys_misaligned_order_decreasing, bits_of_virtaddr, is_store_conditional,
      PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert]
  have write : (vmem_write (.Regidx base) (imm.signExtend 64) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 8) a v)) := by
    simp only [EStateM.run, a] at adr val
    simpState [vmem_write, adr, val]; rfl
  refine ⟨putByteList m (storeBytes (n := 8) a v), ?_, putByteList_regs _ _,
    write64Mem_agrees s.mem m a v agree ram.inRange⟩
  have rd := run_readGpr m s regs src
  have widthCheck : (8 : Int) ≤ Functions.xlen_bytes := by decide
  simp [execute_STORE, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
    ExceptT.run_bind, ExceptT.run_pure, ExceptT.run_lift,
    PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck,
    sign_extend, Sail.BitVec.signExtend, rd, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb'_eq_self, write, v, RETIRE_SUCCESS]

/-! ## `LUI`, `BNE`, and `bv8_append_toNat` Lemmas -/

theorem exec_LUI (m : SailMachine) (s : CPU) (_hagree : RegistersAgree m s)
    (imm : BitVec 20) (rd : Reg) :
    let v : Addr := (imm ++ 0#12).signExtend 64
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd v) := by
  simp [executeSupported, executeScalar, execute_UTYPE, run_map, run_writeGpr,
    sign_extend, Sail.BitVec.signExtend, RETIRE_SUCCESS]

theorem exec_BNE (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (hb : BareMachine m) (imm : BitVec 13) (rs2 rs1 : Reg)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    (executeSupported (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)))).run m =
      .ok (.Retire_Success ())
        (if s.reg rs1 ≠ s.reg rs2 then setNextPC m (s.pc + imm.signExtend 64) else m) := by
  by_cases hne : s.reg rs1 ≠ s.reg rs2
  · simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, run_readRegister m hagree.pc,
      sign_extend, Sail.BitVec.signExtend, run_jump_to _ _ hb haligned, hne]
  · have heq : s.reg rs1 = s.reg rs2 := Classical.not_not.mp hne
    simp [executeSupported, executeScalar, execute_BTYPE,
      run_readGpr m s hagree, RETIRE_SUCCESS, heq]

end Lantern.RISCV64.lantern_is_eligible_for_activation_queue.SailPort
end
