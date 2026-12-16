import LanternProofs.SeenRebuild
import LanternProofs.RISCV64.SeenIndex.Replay

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

open Lantern.Reference.SeenProbe (WriteIndex holdsIndex)
private theorem addr_toNat_of_lt {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n := by
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem write32Mem_eq_byteList (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 32) :
    ∀ p, writeByteList m (storeBytes (n := 4) a v) p = store32Mem m a v p := by
  intro p
  have ha (i : Nat) : BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
    simp [BitVec.ofNat_add]
  simp [writeByteList, storeBytes, List.ofFn_succ, writeMem1, ha, store32Mem]

private theorem write32Mem_agrees {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (v : BitVec 32) (agree : RAMAgrees canRead m s)
    (within : a.toNat + 4 ≤ 2 ^ 64) :
    RAMAgrees canRead (store32Mem m a v) (putByteList s (storeBytes (n := 4) a v)) := by
  intro p hp
  rw [← write32Mem_eq_byteList m a v p]
  exact storeBytes_agrees m s a 4 v agree within p hp

private theorem addr_within_sub4 {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 4 ≤ len) (hj : j < 4) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem store32Mem_outside (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 32)
    (hfit : Fits base 4) (p : Address) (hnot : ¬Within base 4 p) :
    store32Mem m (addr base) v p = m p := by
  have heq : ∀ j < 4, p ≠ addr base + BitVec.ofNat 64 j := fun j hj heqp => by
    apply hnot
    rw [heqp]
    simpa only [Nat.add_zero] using addr_within_sub4 hfit (off := 0) (by omega) hj
  have h0 := heq 0 (by omega); have h1 := heq 1 (by omega)
  have h2 := heq 2 (by omega); have h3 := heq 3 (by omega)
  simp only [BitVec.add_zero] at h0
  simp [store32Mem, h0, h1, h2, h3]

private theorem store32Mem_byte (m : Lantern.Reference.Memory) (base : Nat) (v : BitVec 32)
    (hfit : Fits base 4) (j : Nat) (hj : j < 4) :
    store32Mem m (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hnat : ∀ k < 4, (addr base + BitVec.ofNat 64 k).toNat = base + k := fun k hk => by
    rw [addr_add_nat base k (by unfold Fits at hfit; omega)]
    exact addr_toNat_of_lt (by unfold Fits at hfit; omega)
  have hne : ∀ k < 4, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hkj heq
    have h1 := congrArg BitVec.toNat heq
    rw [hnat k hk, addr_toNat_of_lt (by unfold Fits at hfit; omega)] at h1
    omega
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · have h3 := hne 3 (by omega) (by omega)
    have h2 := hne 2 (by omega) (by omega)
    have h1 := hne 1 (by omega) (by omega)
    have ha0 : addr (base + 0) = addr base := by simp
    rw [ha0] at h3 h2 h1 ⊢
    simp only [store32Mem, h3, h2, h1, ↓reduceIte]
  · have h3 := hne 3 (by omega) (by omega)
    have h2 := hne 2 (by omega) (by omega)
    have ha1 : addr (base + 1) = addr base + 1#64 := (addr_add_nat base 1 (by unfold Fits at hfit; omega)).symm
    rw [ha1] at h3 h2 ⊢
    simp only [store32Mem, h3, h2, ↓reduceIte]
  · have h3 := hne 3 (by omega) (by omega)
    have ha2 : addr (base + 2) = addr base + 2#64 := (addr_add_nat base 2 (by unfold Fits at hfit; omega)).symm
    rw [ha2] at h3 ⊢
    simp only [store32Mem, h3, ↓reduceIte]
  · have ha3 : addr (base + 3) = addr base + 3#64 := (addr_add_nat base 3 (by unfold Fits at hfit; omega)).symm
    rw [ha3]
    simp only [store32Mem, ↓reduceIte]

private theorem pageMask_toNat4 (a : Addr) :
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

private theorem scalarDataRAM4_of_aligned (s : SailMachine) (a : Addr)
    (mask : s.regs.get? Register.mseccfg = some 0) (alignment : a.toNat % 4 = 0) :
    ScalarDataRAM s a 4 := by
  refine ⟨mask, ?_, ?_⟩
  · simp only [is_aligned_vaddr, Sail.BitVec.toNatInt]
    have ht : (Int.ofNat a.toNat).tmod (↑(4 : Nat) : Int) = Int.ofNat (a.toNat % 4) :=
      Int.ofNat_tmod a.toNat 4
    rw [ht, alignment]; rfl
  · have unshift : a + BitVec.ofNat 64 4 - 1 = a + BitVec.ofNat 64 3 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have bound := a.isLt
    have page : a &&& 0xfffffffffffff000#64 = (a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [unshift, pageMask_toNat4, pageMask_toNat4, BitVec.toNat_add, BitVec.toNat_ofNat]
      have lower : (a.toNat % 4096) % 4 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact alignment
      omega
    have sameWidth : Sail.BitVec.addInt a ↑(4 : Nat) = a + BitVec.ofNat 64 4 := by simp [Sail.BitVec.addInt]
    have minusOne (x : Addr) : Sail.BitVec.subInt x 1 = x - 1 := rfl
    have inPage : ((a &&& 0xfffffffffffff000#64) == ((a + BitVec.ofNat 64 4 - 1) &&& 0xfffffffffffff000#64)) = true :=
      beq_iff_eq.mpr page
    simp only [split_on_page_boundary, Functions.pagesize_bits, sameWidth, minusOne]
    have expectedMask : Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)) = 0xfffffffffffff000#64 := rfl
    change (if (a &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12))) ==
        ((a + BitVec.ofNat 64 4 - 1) &&& Sail.BitVec.updateSubrange (ones (n := 64)) ((12 - 1 : Int).toNat) 0 (zeros (n := 12)))
      then pure (↑(4 : Nat), 0) else _ : SailM (Int × Int)).run s = _
    rw [expectedMask, inPage]
    rfl

private theorem addInt_zero_local (x : Addr) : Sail.BitVec.addInt x 0 = x := by
  simp [Sail.BitVec.addInt]

private theorem setWidth_extractLsb_4 (v : BitVec 32) :
    BitVec.setWidth 32 (Sail.BitVec.extractLsb v 31 0) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

private theorem mem_write_ea_RAM4 (s : SailMachine) (a : Addr)
    (board : ScalarBoard s) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (mem_write_ea (.Physaddr a) 4 (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok ()) s := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 4 (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 4 (.Store .Data) ram
  have pmp := ram.protection
  simp only [EStateM.run] at pma pmp
  simp [mem_write_ea, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, pma, pmp, Functions.split_misaligned, Functions.bits_of_physaddr,
    Functions.misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags,
    untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
    addInt_zero_local, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
    write_ram_ea, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv]

private theorem mem_write_value_RAM4 (s : SailMachine) (a : Addr) (v : BitVec 32)
    (board : ScalarBoard s) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (mem_write_value (.Physaddr a) 4 v (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (putByteList s (storeBytes (n := 4) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have ram := scalarPhysicalRAM s a 4 (.Store .Data) board win aligned (Or.inr (Or.inl rfl))
  have pma := physicalRAM_pma s a 4 (.Store .Data) ram
  have pmp := ram.protection
  have ordinary := (ordinary_mmio s a 4 board win).2
  have wr := write_ram_plain s a 4 v
  have hslice : Sail.BitVec.extractLsb v 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  simp only [EStateM.run] at pma pmp ordinary wr
  simp [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
    checked_mem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
    ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, effectivePrivilege, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, hStatus, hMprv, hPriv, pma, pmp, ordinary, hslice, wr,
    Functions.split_misaligned, Functions.bits_of_physaddr, Functions.misaligned_order,
    sys_misaligned_order_decreasing, write_kind_of_flags, untilFuelM, untilFuelM.go,
    PreSail.sail_assert, LeanRV64D.sail_assert, addInt_zero_local,
    show (Splittability.CannotSplit == .CannotSplit) = true from rfl]

private theorem vmem_write_addr_RAM4 (m : SailMachine) (a : Addr) (v : BitVec 32)
    (board : ScalarBoard m) (win : RAMWindow a 4) (aligned : a.toNat % 4 = 0) :
    (vmem_write_addr (.Virtaddr a) 4 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes (n := 4) a v)) := by
  have hStatus := board.status
  have hPriv := board.privilege
  have hMprv : _get_Mstatus_MPRV 0#64 = 0#1 := rfl
  have dataRAM := scalarDataRAM4_of_aligned m a board.security aligned
  have page := dataRAM.singlePage
  have halign := dataRAM.aligned
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr (Or.inl rfl)) board
  have ea := mem_write_ea_RAM4 m a board win aligned
  have wr := mem_write_value_RAM4 m a v board win aligned
  have hslice : Sail.BitVec.extractLsb v 31 0 = v := by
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

private theorem execute_STORE4_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (board : ScalarBoard m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 32
    RAMWindow a 4 → a.toNat % 4 = 0 →
    ∃ m', (executeSupported (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 4)))).run m =
        .ok (.Retire_Success ()) m' ∧
      m'.regs = m.regs ∧
      RAMAgrees canRead (store32Mem s.mem a v) m' := by
  intro a v win aligned
  have readBase := run_readGpr m s regs base
  have readSrc := run_readGpr m s regs src
  have tf := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) board
  have vw := vmem_write_addr_RAM4 m a v board win aligned
  have hwidth : (4 : Int) ≤ ↑Functions.xlen_bytes := by decide
  have hslice : Sail.BitVec.extractLsb (s.reg src) 31 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb', v]
  simp only [EStateM.run] at readBase readSrc tf vw
  refine ⟨putByteList m (storeBytes (n := 4) a v), ?_, putByteList_regs _ _,
    write32Mem_agrees s.mem m a v agree win.noWrap⟩
  change (execute_STORE imm (.Regidx src) (.Regidx base) 4).run m = _
  unfold execute_STORE
  simp [SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, hwidth, sign_extend,
    Sail.BitVec.signExtend, get_transformed_data_addr, ext_data_get_addr, vmem_write,
    readBase, readSrc, tf, vw, hslice, RETIRE_SUCCESS, a, v]

theorem retire_store_4 {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 4)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 4 = 0) :
    let i := instruction.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 4))
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 32
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store32Mem s.mem a v } ∧
      SystemRegistersAgree m m' := by
  intro i a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE4_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [i, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl


theorem indexWrite (m : Lantern.Reference.Memory) (p n : Nat) (hf : Fits p 4) (hn : n < 2^32) :
    WriteIndex m p n (store32Mem m (addr p) ((addr n).setWidth 32)) := by
  refine ⟨(holdsIndex _ (store32Mem_byte m p _ hf)).trans ?_,store32Mem_outside m p _ hf⟩
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt hn]

end Lantern.Proofs.RISCV64.SeenIndex
