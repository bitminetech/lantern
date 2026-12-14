import LanternReference.IsEligibleForActivation
import LanternModels.RISCV64
import LanternModels.RISCV64.lantern_is_eligible_for_activationImage
import LanternProofs.RISCV64.Contract
import LanternProofs.RISCV64.Helpers

/-!
RV64GC / LP64D formal equivalence proof for `lantern_is_eligible_for_activation` (`<fork>.o`).

Proves `equal`, `publicTrace`, and `nonVacuity` across both presets (`mainnet`, `minimal`)
and all 8 forks (`phase0`..`gloas`) over the pinned `LeanRV64D` Sail semantics via
`Lantern.Proofs.RISCV64.Helpers`, covering all 7 `ARCHITECTURE.md` §8 guarantee groups.
-/
noncomputable section

namespace Lantern.RISCV64.lantern_is_eligible_for_activation

open Lantern.Reference Lantern.Reference.IsEligibleForActivation
open Lantern.Contract Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Models.RISCV64.lantern_is_eligible_for_activation
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

abbrev spec := Lantern.Reference.IsEligibleForActivation.spec

/-! ## Preset Code Images & Relocation -/

def presetRawBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def presetTextBytes : Preset → Nat
  | .mainnet => 38
  | .minimal => 36

/-- Fetch-aligned text size for Sail's 4-byte `fetch ()` at the final `c.jr ra`:
    `mainnet` ends at offset 36 (36 % 4 = 0, so Sail fetches `[36..39]`), padded with `0#8`. -/
def fetchTextBytes : Preset → Nat
  | .mainnet => 40
  | .minimal => 36

def relocOffset : Preset → Nat
  | .mainnet => 0x14
  | .minimal => 0x12

def tailOff : Preset → Nat
  | .mainnet => 14
  | .minimal => 12

/-- Linked RV64GC code byte at offset `i`, applying `R_RISCV_BRANCH` (`+10`) at `relocOffset p`. -/
def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  let b := presetRawBytes p
  let raw : UInt8 := b[i]!
  let patched : UInt8 :=
    if i = relocOffset p + 1 then raw ||| 0x05 else raw
  BitVec.ofNat 8 patched.toNat

abbrev linkedHalf (p : Preset) (off : Nat) : BitVec 16 := halfAt (linkedByte p) off
abbrev linkedWord (p : Preset) (off : Nat) : BitVec 32 := wordAt (linkedByte p) off

theorem relocation_spec :
    relocations0 = [⟨0x14, ".local+0x1e", "R_RISCV_BRANCH"⟩] ∧
    relocations1 = [⟨0x12, ".local+0x1c", "R_RISCV_BRANCH"⟩] ∧
    bytes0.size = 38 ∧ bytes1.size = 36 ∧
    (∀ i < 38, i ≠ 0x15 → linkedByte .mainnet i = BitVec.ofNat 8 bytes0[i]!.toNat) ∧
    (∀ i < 36, i ≠ 0x13 → linkedByte .minimal i = BitVec.ofNat 8 bytes1[i]!.toNat) ∧
    linkedWord .mainnet 0x14 =
      ((wordAt (fun j => BitVec.ofNat 8 bytes0[j]!.toNat) 0x14) ||| 0x00000500#32) ∧
    linkedWord .minimal 0x12 =
      ((wordAt (fun j => BitVec.ofNat 8 bytes1[j]!.toNat) 0x12) ||| 0x00000500#32) := by
  refine ⟨rfl, rfl, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro i _ hne
    simp [linkedByte, presetRawBytes, relocOffset, show i ≠ 21 from hne]
  · intro i _ hne
    simp [linkedByte, presetRawBytes, relocOffset, show i ≠ 19 from hne]

/-! ## Concrete Byte / Halfword / Word Values -/

private theorem mw_00 : linkedWord .mainnet 0 = 0x002908b7#32 := by decide
private theorem mw_04 : linkedWord .mainnet 4 = 0x1c088893#32 := by decide
private theorem mh_08 : linkedHalf .mainnet 8 = 0x98aa#16 := by decide
private theorem mw_0a : linkedWord .mainnet 10 = 0x0008b683#32 := by decide

private theorem nw_00 : linkedHalf .minimal 0 = 0x6889#16 := by decide
private theorem nw_02 : linkedWord .minimal 2 = 0xbc088893#32 := by decide
private theorem nh_06 : linkedHalf .minimal 6 = 0x98aa#16 := by decide
private theorem nw_08 : linkedWord .minimal 8 = 0x0008b683#32 := by decide

private theorem tw_0 (p : Preset) : linkedHalf p (tailOff p + 0) = 0x71b8#16 := by cases p <;> decide
private theorem tw_2 (p : Preset) : linkedHalf p (tailOff p + 2) = 0x75bc#16 := by cases p <;> decide
private theorem tw_4 (p : Preset) : linkedHalf p (tailOff p + 4) = 0x4801#16 := by cases p <;> decide
private theorem tw_6 (p : Preset) : linkedWord p (tailOff p + 6) = 0x00e6e563#32 := by cases p <;> decide
private theorem tw_10 (p : Preset) : linkedHalf p (tailOff p + 10) = 0x0785#16 := by cases p <;> decide
private theorem tw_12 (p : Preset) : linkedWord p (tailOff p + 12) = 0x0017b813#32 := by cases p <;> decide
private theorem tw_16 (p : Preset) : linkedWord p (tailOff p + 16) = 0x01063023#32 := by cases p <;> decide
private theorem tw_20 (p : Preset) : linkedHalf p (tailOff p + 20) = 0x4501#16 := by cases p <;> decide
private theorem tw_22 (p : Preset) : linkedHalf p (tailOff p + 22) = 0x8082#16 := by cases p <;> decide

/-! ## RAM Agreement & Scalar Data Load/Store Bridge -/

def addr (n : Nat) : Addr := BitVec.ofNat 64 n

def read64Mem (m : Lantern.Reference.Memory) (a : Addr) : BitVec 64 :=
  (((((((m (a + 7#64)).append (m (a + 6#64))).append (m (a + 5#64))).append (m (a + 4#64))).append
    (m (a + 3#64))).append (m (a + 2#64))).append (m (a + 1#64))).append (m a)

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

def RAMAgrees (canRead : Addr → Nat → Bool) (mem : Lantern.Reference.Memory) (s : SailMachine) : Prop :=
  ∀ p, canRead p 1 = true → s.mem.get? p.toNat = some (mem p)

private theorem RAMAgrees.of_mem_eq {canRead : Addr → Nat → Bool} {mem : Lantern.Reference.Memory}
    {m₁ m₂ : SailMachine} (h : RAMAgrees canRead mem m₁) (heq : m₂.mem = m₁.mem) :
    RAMAgrees canRead mem m₂ := fun p hp => by rw [heq]; exact h p hp

def canReadSpan (canRead : Addr → Nat → Bool) (a : Addr) : Nat → Bool
  | 0 => true
  | n + 1 => canRead a 1 && canReadSpan canRead (a + 1#64) n

private theorem canReadSpan_of {canRead : Addr → Nat → Bool} {a : Addr} :
    ∀ k, (∀ j < k, canRead (a + BitVec.ofNat 64 j) 1 = true) → canReadSpan canRead a k = true
  | 0, _ => rfl
  | k + 1, hb => by
    simp only [canReadSpan, Bool.and_eq_true]
    refine ⟨by simpa using hb 0 (by omega), canReadSpan_of k (fun j hj => ?_)⟩
    rw [BitVec.add_assoc, show (1#64 + BitVec.ofNat 64 j) = BitVec.ofNat 64 (j + 1) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact hb (j + 1) (by omega)

structure PhysicalDataRAM (m : SailMachine) (a : Addr) (access : MemoryAccessType mem_payload) : Prop where
  inRange : a.toNat + 8 ≤ 2 ^ 64
  attributes : (pmaCheck (.Physaddr a) 8 access .PBMT_PMA false).run m =
    .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m
  protection : (pmpCheck (.Physaddr a) 8 access .Machine).run m = .ok none m

structure ScalarDataBoard (base : Addr) (textBytes : Nat) (m : SailMachine) : Prop where
  fetchPermSys : ∀ (m' : SailMachine), SystemRegistersAgree m m' →
    ∀ (off n : Nat), n = 2 ∨ n = 4 → off % n = 0 → off + n ≤ textBytes →
      PhysicalFetchRAM m' (base + BitVec.ofNat 64 off) n
  dataPerm : ∀ (m' : SailMachine), SystemRegistersAgree m m' →
    ∀ (a : Addr) (acc : MemoryAccessType mem_payload),
      (acc = .Load .Data ∨ acc = .Store .Data) →
      a.toNat % 8 = 0 → 0x80000000 ≤ a.toNat → a.toNat + 8 ≤ 0x90000000 →
      PhysicalDataRAM m' a acc ∧
      (within_mmio_readable (.Physaddr a) 8).run m' = .ok false m' ∧
      (within_mmio_writable (.Physaddr a) 8).run m' = .ok false m'

private theorem scalarDataBoard_of_sys {base : Addr} {textBytes : Nat} {m m' : SailMachine}
    (h : ScalarDataBoard base textBytes m) (hsys : SystemRegistersAgree m m') :
    ScalarDataBoard base textBytes m' :=
  ⟨fun m'' hm'' => h.fetchPermSys m'' (hsys.trans hm''),
   fun m'' hm'' => h.dataPerm m'' (hsys.trans hm'')⟩

private theorem sailBoard_of_scalarData {base : Addr} {textBytes : Nat} {m : SailMachine}
    (hBase : base.toNat % 4 = 0) (hInRange : base.toNat + textBytes ≤ 2 ^ 64)
    (hBare : BareMachine m) (hData : ScalarDataBoard base textBytes m) :
    SailBoard base textBytes m :=
  ⟨hBase, hInRange, hBare, fun m' hm' _ => hData.fetchPermSys m' hm'⟩

private theorem bare_translation_mode : (Privilege.Machine == .Machine) = true := rfl
private theorem same_bare : (SATPMode.Bare != .Bare) = false := rfl
private theorem eq_bare : (SATPMode.Bare == .Bare) = true := rfl

local macro "simpState" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [$args,*, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, effectivePrivilege, translationMode, Functions.not,
    bare_translation_mode, same_bare, eq_bare])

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

private theorem dataSplit_of_aligned (s : SailMachine) (a : Addr) (alignment : a.toNat % 8 = 0) :
    is_aligned_vaddr (.Virtaddr a) 8 = true ∧
    (split_on_page_boundary a 8).run s = .ok (8, 0) s := by
  refine ⟨?_, ?_⟩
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

private theorem transformDataAddress_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine s) :
    (transform_effective_address (.Virtaddr a) access).run s = .ok (.Virtaddr a) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have hMask := bare.security
  have loadGuard0 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have loadGuard1 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have loadGuard2 : ((MemoryAccessType.Load .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  have storeGuard0 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .InstructionFetch ()) = true := rfl
  have storeGuard1 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Load .PageTableEntry) = true := rfl
  have storeGuard2 : ((MemoryAccessType.Store .Data : MemoryAccessType mem_payload) != .Store .PageTableEntry) = true := rfl
  rcases scalar with rfl | rfl <;>
    simpState [transform_effective_address, andM, orM, toBool, hStatus, hMprv, hPriv, get_pmlen,
      is_pmm_applicable, get_pmm, hMask, _get_Seccfg_PMM, pmm_mode_backwards,
      pm_transform_PA, Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb,
      zero_extend, Sail.BitVec.zeroExtend,
      loadGuard0, loadGuard1, loadGuard2, storeGuard0, storeGuard1, storeGuard2]

private theorem translateAddr_bare (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (scalar : access = .Load .Data ∨ access = .Store .Data)
    (bare : BareMachine s) :
    (translateAddr (.Virtaddr a) access).run s = .ok (.Ok (.Physaddr a, .PBMT_PMA, ())) s := by
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  rcases scalar with rfl | rfl <;>
    simpState [translateAddr, hStatus, hMprv, hPriv, is_shadow_stack_access, bits_of_virtaddr,
      init_ext_ptw, zero_extend, Sail.BitVec.zeroExtend]

private theorem physicalDataRAM_pma (s : SailMachine) (a : Addr)
    (access : MemoryAccessType mem_payload) (ram : PhysicalDataRAM s a access) :
    (check_pma_with_pmp_priority access .PBMT_PMA .Machine (.Physaddr a) 8 false).run s =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s := by
  have attrs := ram.attributes
  simp only [EStateM.run] at attrs
  simp [check_pma_with_pmp_priority, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, attrs]

private def readValue (m : Lantern.Reference.Memory) (a : Addr) : (n : Nat) → BitVec (8 * n)
  | 0 => 0
  | 1 => m a
  | n + 2 => (readValue m (a + 1#64) (n + 1)).append (m a)

private theorem readValue_eight (m : Lantern.Reference.Memory) (a : Addr) :
    readValue m a 8 = read64Mem m a := by
  simp [readValue, read64Mem, BitVec.add_assoc]

private theorem toNat_succ (a : Addr) (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem readByte_run {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (agree : RAMAgrees canRead m s) (mapped : canRead a 1 = true) :
    (PreSail.readByte (ue := exception) a.toNat).run s = .ok (m a) s := by
  have lookup : s.mem[a.toNat]? = some (m a) := agree a mapped
  simp [PreSail.readByte, EStateM.run, bind, EStateM.bind, get, MonadState.get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, lookup]

private theorem readBytes_ram {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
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
      · simp only [EStateM.run, bind, EStateM.bind, atBase, rest]; rfl
      · omega

private theorem mem_read_8_RAM {canRead : Addr → Nat → Bool} (m : Lantern.Reference.Memory)
    (s : SailMachine) (a : Addr) (bare : BareMachine s)
    (ram : PhysicalDataRAM s a (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr a) 8).run s = .ok false s)
    (agree : RAMAgrees canRead m s) (allowed : canReadSpan canRead a 8 = true) :
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr a) 8 false false false).run s =
      .ok (.Ok (read64Mem m a)) s := by
  have pma := physicalDataRAM_pma s a (.Load .Data) ram
  have pmp := ram.protection
  have rd : (Functions.read_ram .Read_plain (.Physaddr a) 8 false).run s =
      .ok (readValue m a 8, ()) s := by
    have hr := readBytes_ram m s a 8 agree ram.inRange allowed
    simp only [EStateM.run] at hr
    simp [Functions.read_ram, PreSail.sail_mem_read, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, hr, Functions.default_meta]
  have chk : (checked_mem_read (.Load .Data) .PBMT_PMA .Machine (.Physaddr a) 8 false false false false).run s =
      .ok (.Ok (readValue m a 8, ())) s := by
    simp only [EStateM.run] at pma pmp ordinary rd
    simp [checked_mem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, pma, pmp, ordinary, rd, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      read_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
      addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl, default_meta]
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros, BitVec.zeroExtend]
  have hrv := readValue_eight m a
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  simp only [EStateM.run] at chk
  simp [mem_read, mem_read_priv, mem_read_priv_meta, MemoryOpResult_drop_meta,
    effectivePrivilege, LeanRV64D.readReg, PreSail.readReg, get, MonadState.get, getThe,
    MonadStateOf.get, EStateM.get, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
    hStatus, hMprv, hPriv, chk, hrv]

private theorem execute_LOAD8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (base dst : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m)
    (hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (ram : PhysicalDataRAM m (s.reg base + imm.signExtend 64) (.Load .Data))
    (ordinary : (within_mmio_readable (.Physaddr (s.reg base + imm.signExtend 64)) 8).run m = .ok false m)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    (execute_LOAD imm (.Regidx base) (.Regidx dst) false 8).run m =
      .ok (.Retire_Success ()) (writeGpr m dst (read64Mem s.mem (s.reg base + imm.signExtend 64))) := by
  let a := s.reg base + imm.signExtend 64
  have adr : (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Load .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    have rd := run_readGpr m s regs base
    have ta := transformDataAddress_bare m a (.Load .Data) (Or.inl rfl) bare
    simp only [EStateM.run] at rd ta
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, rd, ta, a]
  have ⟨alignment, page⟩ := dataSplit_of_aligned m a hal
  have addr := translateAddr_bare m a (.Load .Data) (Or.inl rfl) bare
  have rd := mem_read_8_RAM s.mem m a bare ram ordinary agree allowed
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have val : (vmem_read_addr (.Virtaddr a) 8 (.Load .Data) false false false).run m =
      .ok (.Ok (read64Mem s.mem a)) m := by
    simp only [EStateM.run] at page addr rd
    simpState [vmem_read_addr, translate_and_read_value, hStatus, hMprv, hPriv, page, alignment, addr, rd,
      sys_misaligned_order_decreasing, bits_of_virtaddr, PreSail.assert, PreSail.sail_assert,
      LeanRV64D.sail_assert, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]
  have read : (vmem_read (.Regidx base) (imm.signExtend 64) 8 (.Load .Data) false false false).run m =
      .ok (.Ok (read64Mem s.mem a)) m := by
    simp only [EStateM.run] at adr val
    simpState [vmem_read, adr, val]
  have wr := run_writeGpr m dst (read64Mem s.mem a)
  have widthCheck : (8 : Int) ≤ Functions.xlen_bytes := by decide
  unfold execute_LOAD
  simp only [Int.toNat]
  simp only [run_bind, run_pure,
    PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck, decide_true, ite_true, Bool.false_eq_true, ite_false,
    sign_extend, Sail.BitVec.signExtend, read, wr, RETIRE_SUCCESS, extend_value, BitVec.signExtend_eq]
  rfl

private def putByte (s : SailMachine) (a : Nat) (b : BitVec 8) : SailMachine :=
  { s with mem := s.mem.insert a b }

private def putByteList (s : SailMachine) : List (Nat × BitVec 8) → SailMachine
  | [] => s
  | (a, b) :: bytes => putByteList (putByte s a b) bytes

private theorem putByteList_regs (s : SailMachine) : ∀ bytes, (putByteList s bytes).regs = s.regs
  | [] => rfl
  | (_, _) :: bytes => putByteList_regs (putByte s _ _) bytes

private theorem putByteList_mem_outside (x : Nat) :
    ∀ (bytes : List (Nat × BitVec 8)) (s : SailMachine),
      (∀ p ∈ bytes, p.1 ≠ x) → (putByteList s bytes).mem[x]? = s.mem[x]?
  | [], _, _ => rfl
  | (a, b) :: rest, s, hne => by
    have h1 : a ≠ x := hne (a, b) (by simp)
    have h2 := putByteList_mem_outside x rest (putByte s a b) (fun p hp => hne p (by simp [hp]))
    dsimp [putByteList]
    rw [h2]
    simp [putByte, Std.ExtHashMap.getElem?_insert, h1]

private def storeBytes (a : Addr) (v : BitVec 64) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin 8 => (a.toNat + i.val, v.extractLsb' (8 * i.val) 8))

private theorem putByteList_agrees {canRead : Addr → Nat → Bool}
    (bytes : List (Nat × BitVec 8)) (hfit : ∀ p ∈ bytes, p.1 < 2 ^ 64)
    (mem : Lantern.Reference.Memory) (s : SailMachine) (agree : RAMAgrees canRead mem s) :
    RAMAgrees canRead
      (bytes.foldl (fun m (p : Nat × BitVec 8) => fun x => if x = addr p.1 then p.2 else m x) mem)
      (putByteList s bytes) := by
  induction bytes generalizing mem s with
  | nil => exact agree
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    have ha : a < 2 ^ 64 := hfit (a, b) (by simp)
    apply ih (fun p hp => hfit p (by simp [hp]))
    intro p hp
    dsimp [putByte]
    by_cases heq : p = addr a
    · subst heq
      have htoNat : (addr a).toNat = a := by simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
      change ({ s with mem := s.mem.insert a b } : SailMachine).mem[(addr a).toNat]? = some _
      simp [htoNat]
    · have hne : p.toNat ≠ a := by
        intro h
        apply heq
        apply BitVec.eq_of_toNat_eq
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, h]
      change (s.mem.insert a b)[p.toNat]? = some _
      rw [Std.ExtHashMap.getElem?_insert, beq_false_of_ne (Ne.symm hne)]
      simp only [heq, ite_false]
      exact agree p hp

private theorem writeBytes_8_ram (s : SailMachine) (a : Addr) (v : BitVec 64) :
    (PreSail.writeBytes (ue := exception) (n := 8) a.toNat v).run s =
      .ok true (putByteList s (storeBytes a v)) := by
  have forM_wb : ∀ (bytes : List (Nat × BitVec 8)) (s0 : SailMachine),
      (bytes.forM (fun (k, w) => PreSail.writeByte (ue := exception) k w)).run s0 =
        .ok PUnit.unit (putByteList s0 bytes) := by
    intro bytes s0
    induction bytes generalizing s0 with
    | nil => rfl
    | cons p rest ih => rcases p with ⟨k, w⟩; exact ih (putByte s0 k w)
  have h := forM_wb (storeBytes a v) s
  change ((storeBytes a v).forM (fun (k, w) => PreSail.writeByte k w) >>= fun _ => pure true).run s = _
  simp only [EStateM.run, bind, EStateM.bind] at h ⊢
  rw [h]; rfl

private theorem foldl_storeBytes_eq (m : Lantern.Reference.Memory) (a : Addr) (v : BitVec 64) :
    ∀ p, ((storeBytes a v).foldl (fun acc (q : Nat × BitVec 8) => fun x => if x = addr q.1 then q.2 else acc x) m) p =
      store64Mem m a v p := by
  intro p
  have ha (i : Nat) : addr (a.toNat + i) = a + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha0 : addr a.toNat = a := ha 0 |>.trans (BitVec.add_zero a)
  simp [storeBytes, List.ofFn_succ, store64Mem, ha, ha0]

private theorem execute_STORE8_RAM {canRead : Addr → Nat → Bool} (m : SailMachine) (s : CPU)
    (src base : Reg) (imm : BitVec 12) (bare : BareMachine m) (regs : RegistersAgree m s)
    (agree : RAMAgrees canRead s.mem m)
    (hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (ram : PhysicalDataRAM m (s.reg base + imm.signExtend 64) (.Store .Data))
    (ordinary : (within_mmio_writable (.Physaddr (s.reg base + imm.signExtend 64)) 8).run m = .ok false m) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    (execute_STORE imm (.Regidx src) (.Regidx base) 8).run m =
      .ok (.Retire_Success ()) (putByteList m (storeBytes a v)) ∧
    (putByteList m (storeBytes a v)).regs = m.regs ∧
    RAMAgrees canRead (store64Mem s.mem a v) (putByteList m (storeBytes a v)) := by
  let a := s.reg base + imm.signExtend 64
  let v := s.reg src
  have adr : (get_transformed_data_addr (.Regidx base) (imm.signExtend 64) (.Store .Data) 8).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) m := by
    have rd := run_readGpr m s regs base
    have ta := transformDataAddress_bare m a (.Store .Data) (Or.inr rfl) bare
    simp only [EStateM.run] at rd ta
    simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, rd, ta, a]
  obtain ⟨status, hStatus, hMprv⟩ := bare.status
  have hPriv := bare.privilege
  have ⟨alignment, page⟩ := dataSplit_of_aligned m a hal
  have addr := translateAddr_bare m a (.Store .Data) (Or.inr rfl) bare
  have ram' : PhysicalDataRAM m a (.Store .Data) := ram
  have ord' : (within_mmio_writable (.Physaddr a) 8).run m = .ok false m := ordinary
  have pma := physicalDataRAM_pma m a (.Store .Data) ram'
  have pmp := ram'.protection
  have ea : (mem_write_ea (.Physaddr a) 8 (.Store .Data) .PBMT_PMA false false false).run m = .ok (.Ok ()) m := by
    simp only [EStateM.run] at pma pmp
    simpState [mem_write_ea, default_meta, pma, pmp, Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.assert, PreSail.sail_assert,
      LeanRV64D.sail_assert, addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl,
      write_ram_ea, hStatus, hMprv, hPriv]
  have wr_plain : (Functions.write_ram .Write_plain (.Physaddr a) 8
      (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 63 0) 63 0) ()).run m =
      .ok true (putByteList m (storeBytes a v)) := by
    have hEq : (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb v 63 0) 63 0) = v := by
      simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
    rw [hEq]
    have hw := writeBytes_8_ram m a v
    simp only [EStateM.run] at hw
    simp [Functions.write_ram, PreSail.sail_mem_write, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, hw]
  have wr : (checked_mem_write (.Physaddr a) 8 (Sail.BitVec.extractLsb v 63 0)
      (.Store .Data) .PBMT_PMA .Machine () false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run] at pma pmp ord' wr_plain
    simpState [checked_mem_write, pma, pmp, ord', Functions.split_misaligned,
      Functions.bits_of_physaddr, Functions.misaligned_order, sys_misaligned_order_decreasing,
      write_kind_of_flags, untilFuelM, untilFuelM.go, PreSail.sail_assert, LeanRV64D.sail_assert,
      addInt_zero, show (Splittability.CannotSplit == .CannotSplit) = true from rfl, wr_plain]
  have wmv : (mem_write_value (.Physaddr a) 8 (Sail.BitVec.extractLsb v 63 0)
      (.Store .Data) .PBMT_PMA false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run] at wr
    simpState [mem_write_value, mem_write_value_meta, mem_write_value_priv_meta, default_meta,
      hStatus, hMprv, hPriv, wr]
  have val : (vmem_write_addr (.Virtaddr a) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run] at page addr ea wmv
    simpState [vmem_write_addr, translate_and_write_value, hStatus, hMprv, hPriv,
      page, alignment, addr, ea, wmv, sys_misaligned_order_decreasing, bits_of_virtaddr,
      is_store_conditional, PreSail.assert, PreSail.sail_assert, LeanRV64D.sail_assert,
      Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.zeroExtend]
  have write : (vmem_write (.Regidx base) (imm.signExtend 64) 8 v (.Store .Data) false false false).run m =
      .ok (.Ok true) (putByteList m (storeBytes a v)) := by
    simp only [EStateM.run] at adr val
    simpState [vmem_write, adr, val]
  have rs := run_readGpr m s regs src
  have widthCheck : (8 : Int) ≤ Functions.xlen_bytes := by decide
  have hEx : Sail.BitVec.extractLsb (s.reg src) 63 0 = v := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb, v]
  refine ⟨?_, putByteList_regs m _, ?_⟩
  · simp [execute_STORE, SailME.run, PreSail.PreSailME.run, liftM, lift_sail,
      ExceptT.run_bind, ExceptT.run_lift,
      PreSail.sail_assert, LeanRV64D.sail_assert, widthCheck,
      sign_extend, Sail.BitVec.signExtend, rs, hEx, write, RETIRE_SUCCESS]; rfl
  · intro p hp
    rw [← foldl_storeBytes_eq s.mem a v p]
    apply putByteList_agrees (storeBytes a v) _ s.mem m agree p hp
    intro q hq
    rw [storeBytes, List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    have hi := i.isLt
    have hr : a.toNat + 8 ≤ 2 ^ 64 := ram'.inRange
    dsimp; omega

private theorem exec_UTYPE_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

/-! ## Instruction Decodes -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_lui_290 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x002908b7#32).run m =
      .ok (.Make_instruction_U (.UTYPE (0x290#20, .Regidx 17#5, .LUI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_1c0 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x1c088893#32).run m =
      .ok (.Make_instruction_I (.ITYPE (0x1c0#12, .Regidx 17#5, .Regidx 17#5, .ADDI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_lui_2 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x6889#16).run m =
      .ok (.Make_instruction_C (.C_LUI (2#6, .Regidx 17#5))) m := by
  have hne : (regidx.Regidx 17#5 != sp) = true := by simp [sp, bne_regidx]; decide
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_addi_bc0 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0xbc088893#32).run m =
      .ok (.Make_instruction_I (.ITYPE (0xbc0#12, .Regidx 17#5, .Regidx 17#5, .ADDI))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_add (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x98aa#16).run m =
      .ok (.Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, bne_regidx,
    run_andM, run_encdec_reg_ok, zreg, zero_extend, Sail.BitVec.zeroExtend,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_ld_a3 (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0008b683#32).run m =
      .ok (.Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_ld_a4 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x71b8#16).run m =
      .ok (.Make_instruction_C (.C_LD (0b01100#5, .Cregidx 3#3, .Cregidx 6#3))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, encdec_creg_backwards,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_c_ld_a5 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x75bc#16).run m =
      .ok (.Make_instruction_C (.C_LD (0b01101#5, .Cregidx 3#3, .Cregidx 7#3))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, encdec_creg_backwards,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb]

private theorem dec_c_li_a6 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4801#16).run m =
      .ok (.Make_instruction_C (.C_LI (0#6, .Regidx 16#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_bltu (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x00e6e563#32).run m =
      .ok (.Make_instruction_B (.BTYPE (10#13, .Regidx 14#5, .Regidx 13#5, .BLTU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_addi_a5 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x0785#16).run m =
      .ok (.Make_instruction_C (.C_ADDI (1#6, .Regidx 15#5))) m := by
  have hne : (regidx.Regidx 15#5 != zreg) = true := by simp [zreg, bne_regidx]; decide
  simp (config := {decide := true}) [encdec_compressed_backwards, run_andM, run_encdec_reg_ok,
    Functions.xlen, run_zca_ok m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, hne]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sltiu (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x0017b813#32).run m =
      .ok (.Make_instruction_I (.ITYPE (1#12, .Regidx 15#5, .Regidx 16#5, .SLTIU))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem dec_sd (m : SailMachine) (hb : BareMachine m) :
    (encdec_backwards 0x01063023#32).run m =
      .ok (.Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
    run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
  rfl

private theorem dec_c_li_a0 (m : SailMachine) (hb : BareMachine m) :
    (encdec_compressed_backwards 0x4501#16).run m =
      .ok (.Make_instruction_C (.C_LI (0#6, .Regidx 10#5))) m := by
  simp (config := {decide := true}) [encdec_compressed_backwards,
    run_andM, run_encdec_reg_ok, Functions.xlen, run_zca_ok m hb,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

/-! ## Symbolic Step Function, Deterministic `SailWalk`, and Contract Machine -/

def accessesOf (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8)) => [⟨false, s.reg 17, 8⟩]
  | .Make_instruction_C (.C_LD (0b01100#5, .Cregidx 3#3, .Cregidx 6#3)) => [⟨false, s.reg 11 + 96#64, 8⟩]
  | .Make_instruction_C (.C_LD (0b01101#5, .Cregidx 3#3, .Cregidx 7#3)) => [⟨false, s.reg 11 + 104#64, 8⟩]
  | .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8)) => [⟨true, s.reg 12, 8⟩]
  | _ => []

def cpuAdvance (s : CPU) (sz : Nat) : CPU :=
  { s with pc := s.pc + BitVec.ofNat 64 sz }

def cpuPut (s : CPU) (d : Reg) (v : Addr) : CPU :=
  writeRegCpu s d v

private def cregToReg : cregidx → Reg
  | .Cregidx c => BitVec.ofNat 5 (8 + c.toNat)

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (((imm.signExtend 20) +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) rd (if (s.reg rs1).toNat < (imm.signExtend 64).toNat then 1#64 else 0#64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + (imm.signExtend 12).signExtend 64)
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm.signExtend 12).signExtend 64)
  | .Make_instruction_C (.C_ADD (.Regidx rsd, .Regidx rs2)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + s.reg rs2)
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_C (.C_LD (uimm, .Cregidx 3#3, rdc)) =>
      cpuPut (cpuAdvance s 2) (cregToReg rdc)
        (read64Mem s.mem (s.reg 11 + ((uimm ++ 0#3).zeroExtend 12).signExtend 64))
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then
        { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)) =>
      { cpuAdvance s 4 with mem := store64Mem s.mem (s.reg base + imm.signExtend 64) (s.reg src) }
  | .Make_instruction_C (.C_JR (.Regidx 1#5)) =>
      { s with pc := s.reg 1 &&& ~~~(1 : Addr) }
  | _ => s

inductive SailWalk (canRead : Addr → Nat → Bool) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {ins : instruction} :
      isRetIns ins = true →
      stepScalar.run m = .ok (some ins) m' →
      s' = cpuStep s ins →
      RegistersAgree m' s' →
      RAMAgrees canRead s'.mem m' →
      SailWalk canRead m s m' s' [⟨s.pc, s.reg 2, accessesOf s ins, none⟩]
  | step {m m1 m' : SailMachine} {s s1 s' : CPU} {ins : instruction} {evs : List Event} :
      isRetIns ins = false →
      stepScalar.run m = .ok (some ins) m1 →
      s1 = cpuStep s ins →
      RegistersAgree m1 s1 →
      RAMAgrees canRead s1.mem m1 →
      SailWalk canRead m1 s1 m' s' evs →
      SailWalk canRead m s m' s' (⟨s.pc, s.reg 2, accessesOf s ins, none⟩ :: evs)

private theorem SailWalk.unique {canRead : Addr → Nat → Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : SailWalk canRead m s m₁' s₁' evs₁) (w₂ : SailWalk canRead m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hRet₁ hRun₁ hCpu₁ _ _ =>
    cases w₂ with
    | last _ hRun₂ hCpu₂ _ _ =>
      rw [hRun₁] at hRun₂
      simp only [EStateM.Result.ok.injEq, Option.some.injEq] at hRun₂
      rcases hRun₂ with ⟨rfl, rfl⟩
      subst hCpu₁; subst hCpu₂
      exact ⟨rfl, rfl, rfl⟩
    | step hNret₂ hRun₂ _ _ _ _ =>
      rw [hRun₁] at hRun₂
      simp only [EStateM.Result.ok.injEq, Option.some.injEq] at hRun₂
      rcases hRun₂ with ⟨hIns, _⟩
      rw [← hIns, hRet₁] at hNret₂
      cases hNret₂
  | step hNret₁ hRun₁ hCpu₁ _ _ rest₁ ih =>
    cases w₂ with
    | last hRet₂ hRun₂ _ _ _ =>
      rw [hRun₁] at hRun₂
      simp only [EStateM.Result.ok.injEq, Option.some.injEq] at hRun₂
      rcases hRun₂ with ⟨hIns, _⟩
      rw [hIns, hRet₂] at hNret₁
      cases hNret₁
    | step _ hRun₂ hCpu₂ _ _ rest₂ =>
      rw [hRun₁] at hRun₂
      simp only [EStateM.Result.ok.injEq, Option.some.injEq] at hRun₂
      rcases hRun₂ with ⟨rfl, rfl⟩
      subst hCpu₁; subst hCpu₂
      obtain ⟨hm, hs, hevs⟩ := ih rest₂
      exact ⟨hm, hs, by rw [hevs]⟩

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textBytes = presetTextBytes p ∧
  e.entryOffset = 0 ∧
  e.board = (SailBoard e.base (fetchTextBytes p) e.sail ∧
    ScalarDataBoard e.base (fetchTextBytes p) e.sail) ∧
  e.placed = (CodeLoaded e.base (fetchTextBytes p) (linkedByte p) e.sail ∧
    e.base.toNat % 4 = 0 ∧
    ∀ i < presetTextBytes p, e.cpu.mem (e.base + BitVec.ofNat 64 i) = linkedByte p i) ∧
  e.view = (RegistersAgree e.sail e.cpu ∧ RAMAgrees e.canRead e.cpu.mem e.sail) ∧
  e.imageRead = (∀ q, image e q → e.canRead q 1 = true) ∧
  (∀ q, e.canRead q 1 = true → 0x80000000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x90000000) ∧
  (∀ q, e.canWrite q 1 = true → 0x80000000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x90000000) ∧
  e.execRun = SailWalk e.canRead

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible e m a :=
    HasImage e a.preset ∧
    Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m
  stack := Lantern.Proofs.RISCV64.Contract.stack
  exec := Lantern.Proofs.RISCV64.Contract.Exec
  returned := Lantern.Proofs.RISCV64.Contract.Returned
  samePublic := Lantern.Proofs.RISCV64.Contract.SamePublic

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 13

/-! ## Arithmetic & Address Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem addr_within_sub {base aoff k n : Nat} (hfit : Fits base n)
    (hoff : aoff + k ≤ n) {j : Nat} (hj : j < k) :
    Within base n (addr (base + aoff) + BitVec.ofNat 64 j) := by
  have h1 : (addr (base + aoff) + BitVec.ofNat 64 j).toNat = base + aoff + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb1 : base + aoff < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb2 : j < 2 ^ 64 := by unfold Fits at hfit; omega
    have hb3 : base + aoff + j < 2 ^ 64 := by unfold Fits at hfit; omega
    rw [Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3]
  unfold Within; rw [h1]; omega

private theorem window_of_perm {e : Env} {a : Addr}
    (hfit : a.toNat + 8 ≤ 2 ^ 64)
    (hlo : ∀ q, e.canRead q 1 = true → 0x80000000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x90000000)
    (hc : ∀ j < 8, e.canRead (a + BitVec.ofNat 64 j) 1 = true) :
    0x80000000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x90000000 := by
  have w0 := hlo (a + 0#64) (hc 0 (by omega))
  have w7 := hlo (a + 7#64) (hc 7 (by omega))
  rw [BitVec.add_zero] at w0
  have h7 : (a + 7#64).toNat = a.toNat + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h7] at w7
  omega

private theorem append8_toNat {k : Nat} (hi : BitVec k) (lo : BitVec 8) :
    (hi.append lo).toNat = lo.toNat + 256 * hi.toNat := by
  have heq : hi.append lo = hi +++ lo := rfl
  rw [heq, BitVec.toNat_append]
  let hi' : BitVec (k + 8) := hi.setWidth (k + 8) <<< 8
  let lo' : BitVec (k + 8) := lo.setWidth (k + 8)
  have hMulLe : hi.toNat * 2 ^ 8 + 2 ^ 8 ≤ 2 ^ (k + 8) := by
    have := Nat.mul_le_mul_right (2 ^ 8) (Nat.succ_le_of_lt hi.isLt)
    rw [Nat.succ_mul, ← Nat.pow_add] at this
    exact this
  have hHiToNat : hi'.toNat = hi.toNat <<< 8 := by
    simp only [hi', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact Nat.mod_eq_of_lt (by omega)
  have hLoToNat : lo'.toNat = lo.toNat := by
    simp only [lo', BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
  have hAnd0 : hi' &&& lo' = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hiLt
    rw [BitVec.getLsbD_and, show (0 : BitVec (k + 8)).getLsbD i = false by simp]
    by_cases h8 : i < 8
    · have : hi'.getLsbD i = false := by simp [hi', BitVec.getLsbD_shiftLeft, h8]
      rw [this, Bool.false_and]
    · have : lo'.getLsbD i = false := by
        have hge := BitVec.getLsbD_of_ge lo i (by omega)
        simp [lo', hiLt, hge]
      rw [this, Bool.and_false]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero hi' lo' hAnd0
  have hOrToNat : (hi' ||| lo').toNat = hi.toNat <<< 8 ||| lo.toNat := by
    rw [BitVec.toNat_or, hHiToNat, hLoToNat]
  have hSumLt : hi.toNat * 2 ^ 8 + lo.toNat < 2 ^ (k + 8) := by
    have h2 := lo.isLt
    have h256 : (2 ^ 8 : Nat) = 256 := by decide
    omega
  rw [← hOrToNat, ← hAdd, BitVec.toNat_add, hHiToNat, hLoToNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hSumLt, show (2 ^ 8 : Nat) = 256 by decide]
  omega

private theorem read64Mem_toNat_eq (m : Lantern.Reference.Memory) (a : Nat) :
    (read64Mem m (addr a)).toNat = u64At m a := by
  have hb (k : Nat) : m (addr a + BitVec.ofNat 64 k) = (byteAt m (a + k)).toBitVec := by
    rw [addr_add_nat]; rfl
  have ha2 : a + 1 + 1 = a + 2 := by omega
  have ha3 : a + 2 + 1 = a + 3 := by omega
  have ha4 : a + 3 + 1 = a + 4 := by omega
  have ha5 : a + 4 + 1 = a + 5 := by omega
  have ha6 : a + 5 + 1 = a + 6 := by omega
  have ha7 : a + 6 + 1 = a + 7 := by omega
  simp only [read64Mem, u64At, readLE, Nat.add_zero, Nat.mul_zero, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7,
    ha2, ha3, ha4, ha5, ha6, ha7, append8_toNat, UInt8.toNat_toBitVec]
  rfl

private theorem store64Mem_outside (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (p : Addr) (hnw : ¬Within a 8 p) :
    store64Mem m (addr a) v p = m p := by
  have hne : ∀ j < 8, p ≠ addr a + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hnw; subst heq
    simpa [Nat.add_zero] using addr_within_sub (aoff := 0) (k := 8) hfit (by omega) hj
  simp [store64Mem, hne 7 (by omega), hne 6 (by omega), hne 5 (by omega),
    hne 4 (by omega), hne 3 (by omega), hne 2 (by omega), hne 1 (by omega),
    by simpa using hne 0 (by omega)]

private theorem store64Mem_byte (m : Lantern.Reference.Memory) (a : Nat) (v : BitVec 64)
    (hfit : Fits a 8) (j : Nat) (hj : j < 8) :
    store64Mem m (addr a) v (addr (a + j)) = v.extractLsb' (8 * j) 8 := by
  have htoNat (k : Nat) (hk : k < 8) : (addr a + BitVec.ofNat 64 k).toNat = a + k := by
    rw [addr_add_nat, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  have hinj (k : Nat) (hk : k < 8) : (addr (a + j) = addr a + BitVec.ofNat 64 k) ↔ j = k := by
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega), htoNat k hk] at ht
      omega
    · intro h; subst h; rw [addr_add_nat]
  simp only [store64Mem]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hinj]

private theorem u64_add_one_lt_one (x : Nat) (hx : x < 2 ^ 64) :
    ((BitVec.ofNat 64 x + 1#64).toNat < ((1#12 : BitVec 12).signExtend 64).toNat) ↔
      x = 18446744073709551615 := by
  have h1 : ((1#12 : BitVec 12).signExtend 64).toNat = 1 := rfl
  have hadd : (BitVec.ofNat 64 x + 1#64).toNat = (x + 1) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; rfl
  rw [h1, hadd]
  omega

private theorem eligibleBool_eq_branch (m : Lantern.Reference.Memory) (a : Args) :
    eligibleBool m a =
      if u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset) then
        decide (u64At m (a.validator + 104) = 18446744073709551615)
      else false := by
  rw [eligibleBool_eq]
  by_cases h : u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset)
  · simp [h]
  · simp [h]

private theorem mask1_eq_of_even (v : Addr) (heven : v.toNat % 2 = 0) :
    v &&& ~~~(1 : Addr) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    have hv0 : v.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
      exact Nat.mod_two_eq_zero_iff_testBit_zero.mp heven
    rw [hv0]; simp
  · have h1 : (1 : Addr).getLsbD i = false := by
      cases i with
      | zero => contradiction
      | succ k => simp [BitVec.getLsbD_one]
    rw [h1]; simp

private theorem storeBytes_not_code {e : Env} {m0 : Lantern.Reference.Memory} {a : Args}
    (hText : e.textBytes = presetTextBytes a.preset)
    (hBaseAlign : e.base.toNat % 4 = 0)
    (hInRange : e.base.toNat + fetchTextBytes a.preset ≤ 2 ^ 64)
    (hOAlign : a.out % 8 = 0) (hOFits : Fits a.out 8)
    (hApart : ∀ q, spec.writable m0 a q → ¬image e q)
    {v : BitVec 64} {i : Nat} (hi : i < fetchTextBytes a.preset)
    (q : Nat × BitVec 8) (hq : q ∈ storeBytes (addr a.out) v) :
    q.1 ≠ (e.base + BitVec.ofNat 64 i).toNat := by
  rw [storeBytes, List.mem_ofFn] at hq
  obtain ⟨j, rfl⟩ := hq
  have hj := j.isLt
  have hOutToNat : (addr a.out).toNat = a.out := by
    unfold Fits at hOFits
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
  have hCodeToNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hOutToNat, hCodeToNat]
  intro heq
  by_cases hip : i < presetTextBytes a.preset
  · apply hApart (e.base + BitVec.ofNat 64 i)
    · change Within a.out 8 (e.base + BitVec.ofNat 64 i)
      unfold Within
      rw [hCodeToNat]; omega
    · simp only [image, Within, hText, hCodeToNat]; omega
  · have hPre : a.preset = .mainnet := by
      cases hp : a.preset
      · rfl
      · simp [hp, presetTextBytes, fetchTextBytes] at hi hip; omega
    have h38 : i = 38 ∨ i = 39 := by
      simp [hPre, presetTextBytes, fetchTextBytes] at hi hip; omega
    apply hApart (e.base + BitVec.ofNat 64 36)
    · change Within a.out 8 (e.base + BitVec.ofNat 64 36)
      unfold Within
      have hc36 : (e.base + BitVec.ofNat 64 36).toNat = e.base.toNat + 36 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hPre, fetchTextBytes] at hInRange; omega),
          Nat.mod_eq_of_lt (by rw [hPre, fetchTextBytes] at hInRange; omega)]
      rw [hc36]
      rcases h38 with rfl | rfl <;> omega
    · simp only [image, Within, hText, hPre, presetTextBytes]
      have hc36 : (e.base + BitVec.ofNat 64 36).toNat = e.base.toNat + 36 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hPre, fetchTextBytes] at hInRange; omega),
          Nat.mod_eq_of_lt (by rw [hPre, fetchTextBytes] at hInRange; omega)]
      rw [hc36]; omega

/-! ## Step Combinators -/

private theorem step_rvc_expanded (m : SailMachine) (s : CPU) (eBase : Addr) (p : Preset)
    (off : Nat) (hw16 : BitVec 16) (ins exp : instruction) (d : Reg) (hd : d ≠ 0#5) (v : Addr)
    (hagree : RegistersAgree m s)
    (hboard : SailBoard eBase (fetchTextBytes p) m)
    (hload : CodeLoaded eBase (fetchTextBytes p) (linkedByte p) m)
    (hpc : s.pc = eBase + BitVec.ofNat 64 off)
    (hoff : off + 2 ≤ fetchTextBytes p)
    (heven : off % 2 = 0)
    (h4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → off + 4 ≤ fetchTextBytes p)
    (hhw : halfAt (linkedByte p) off = hw16)
    (hrvc : isRVC hw16 = true)
    (hdec : (encdec_compressed_backwards hw16).run m = .ok ins m)
    (hexpand : (executeSupported ins).run (setNextPC m (s.pc + 2#64)) =
      .ok (.ExecuteAs exp) (setNextPC m (s.pc + 2#64)))
    (hexec : (executeSupported exp).run (setNextPC m (s.pc + 2#64)) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + 2#64)) d v)) :
    let s' := cpuPut (cpuAdvance s 2) d v
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      RegistersAgree m' s' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      SystemRegistersAgree m m' ∧
      s'.pc = s.pc + 2#64 ∧
      s'.reg d = v ∧
      (∀ r, r ≠ d → s'.reg r = s.reg r) := by
  let m1 := setNextPC m (s.pc + 2#64)
  let m2 := writeGpr m1 d v
  let m' := setPC m2 (s.pc + 2#64)
  let s' := cpuPut (cpuAdvance s 2) d v
  have hsEq : s' = { writeRegCpu s d v with pc := s.pc + 2#64 } := by
    simp [s', cpuPut, cpuAdvance, writeRegCpu, hd]
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 d v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := hsEq ▸ ((hagree.next _).writeGpr d v).setPC _
  have hret := retire_expanded_reg m s hagree 2 ins exp d v hexpand hexec
  have hstep := stepScalar_of_rvc m m' s eBase (fetchTextBytes p) (linkedByte p) off hw16 ins
    hagree hboard hload hpc hoff heven h4 hhw hrvc hdec hret
  have hCpuEq : cpuPut (cpuAdvance s 2) d v = { writeRegCpu s d v with pc := s.pc + 2#64 } := hsEq
  refine ⟨m', hstep, hag', ?_, ?_, hsys, (by simp [cpuPut, cpuAdvance, writeRegCpu, hd]), ?_, ?_⟩
  · simp [m', m2, m1, setPC, writeGpr, setNextPC, hd]
  · rw [hCpuEq]; simp [writeRegCpu, hd]
  · rw [hCpuEq]; exact reg_writeRegCpu_self s hd v
  · intro r hne; rw [hCpuEq]; exact reg_writeRegCpu_other s hne v

private theorem step_base_reg (m : SailMachine) (s : CPU) (eBase : Addr) (p : Preset)
    (off : Nat) (w : BitVec 32) (ins : instruction) (d : Reg) (hd : d ≠ 0#5) (v : Addr)
    (hagree : RegistersAgree m s)
    (hboard : SailBoard eBase (fetchTextBytes p) m)
    (hload : CodeLoaded eBase (fetchTextBytes p) (linkedByte p) m)
    (hpc : s.pc = eBase + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ fetchTextBytes p)
    (heven : off % 2 = 0)
    (hw : wordAt (linkedByte p) off = w)
    (hnrvc : isRVC (halfAt (linkedByte p) off) = false)
    (hdec : (encdec_backwards w).run m = .ok ins m)
    (hexec : (executeSupported ins).run (setNextPC m (s.pc + 4#64)) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.pc + 4#64)) d v)) :
    let s' := cpuPut (cpuAdvance s 4) d v
    ∃ m', stepScalar.run m = .ok (some ins) m' ∧
      RegistersAgree m' s' ∧ m'.mem = m.mem ∧ s'.mem = s.mem ∧
      SystemRegistersAgree m m' ∧
      s'.pc = s.pc + 4#64 ∧
      s'.reg d = v ∧
      (∀ r, r ≠ d → s'.reg r = s.reg r) := by
  let m1 := setNextPC m (s.pc + 4#64)
  let m2 := writeGpr m1 d v
  let m' := setPC m2 (s.pc + 4#64)
  let s' := cpuPut (cpuAdvance s 4) d v
  have hsEq : s' = { writeRegCpu s d v with pc := s.pc + 4#64 } := by
    simp [s', cpuPut, cpuAdvance, writeRegCpu, hd]
  have hsys : SystemRegistersAgree m m' :=
    (SystemRegistersAgree.setNextPC m _).trans
      ((SystemRegistersAgree.writeGpr m1 d v).trans (SystemRegistersAgree.setPC m2 _))
  have hag' : RegistersAgree m' s' := hsEq ▸ ((hagree.next _).writeGpr d v).setPC _
  have hret := retire_alu_reg m s hagree 4 ins d v hexec
  have hstep := stepScalar_of_base m m' s eBase (fetchTextBytes p) (linkedByte p) off w ins
    hagree hboard hload hpc hoff heven hw hnrvc hdec hret
  have hCpuEq : cpuPut (cpuAdvance s 4) d v = { writeRegCpu s d v with pc := s.pc + 4#64 } := hsEq
  refine ⟨m', hstep, hag', ?_, ?_, hsys, (by simp [cpuPut, cpuAdvance, writeRegCpu, hd]), ?_, ?_⟩
  · simp [m', m2, m1, setPC, writeGpr, setNextPC, hd]
  · rw [hCpuEq]; simp [writeRegCpu, hd]
  · rw [hCpuEq]; exact reg_writeRegCpu_self s hd v
  · intro r hne; rw [hCpuEq]; exact reg_writeRegCpu_other s hne v

/-! ## Post-`sd` Final 3-Instruction Tail (`sd a6, 0(a2)` → `c.li a0, 0` → `c.jr ra`) -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem tail3_exec (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (mS : SailMachine) (sS : CPU)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hAgS : RegistersAgree mS sS)
    (hBoS : SailBoard e.base (fetchTextBytes a.preset) mS)
    (hDaS : ScalarDataBoard e.base (fetchTextBytes a.preset) mS)
    (hLoS : CodeLoaded e.base (fetchTextBytes a.preset) (linkedByte a.preset) mS)
    (hRaS : RAMAgrees e.canRead m0 mS)
    (hMeS : ∀ q, sS.mem q = m0 q)
    (hPcS : sS.pc = e.base + BitVec.ofNat 64 (tailOff a.preset + 16))
    (hA2S : sS.reg 12 = addr a.out)
    (hA6S : sS.reg 16 = (if eligibleBool m0 a then 1#64 else 0#64))
    (hR2S : sS.reg 2 = e.cpu.reg 2) (hR1S : sS.reg 1 = e.cpu.reg 1)
    (hPrS : ∀ r ∈ lp64dPreservedRegs, sS.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hOAlign : a.out % 8 = 0) (hOFits : Fits a.out 8)
    (hRaEven : (e.cpu.reg 1).toNat % 2 = 0)
    (hApart : ∀ q, spec.writable m0 a q → ¬image e q)
    (hWritePerm : ∀ q, spec.writable m0 a q → e.canRead q 1 = true ∧ e.canWrite q 1 = true)
    (hCanReadWin : ∀ q, e.canRead q 1 = true → 0x80000000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x90000000) :
    ∃ evs ms f, SailWalk e.canRead mS sS ms f evs ∧
      evs.length = 3 ∧
      (f.reg 10).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ q, ¬spec.writable m0 a q → f.mem q = m0 q) ∧
      HoldsU64 f.mem a.out (if eligibleBool m0 a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ q ∈ acc.addresses,
        stack e q ∨ (if acc.write then spec.writable m0 a q else spec.readable m0 a q)) ∧
      (project e f evs).reads = [] ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun q => !decide (stack e q) && !decide (image e q)) ∧
      (project e f evs).calls = [] := by
  let p := a.preset
  have hBaseAlign := hBoS.baseAligned
  have hInRange := hBoS.inRange
  have hOffBounds : tailOff p + 24 ≤ fetchTextBytes p := by cases p <;> decide
  have hOffMod : tailOff p % 2 = 0 := by cases p <;> decide
  have hOutFit : (addr a.out).toNat + 8 ≤ 2 ^ 64 := by
    unfold Fits at hOFits
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]
    omega
  have hOutRead : ∀ j < 8, e.canRead (addr a.out + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    (hWritePerm _ (addr_within_sub hOFits (aoff := 0) (k := 8) (by omega) hj)).1
  have hWinOut := window_of_perm hOutFit hCanReadWin hOutRead
  have hAlOut : (addr a.out).toNat % 8 = 0 := by
    unfold Fits at hOFits
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2 ^ 64)]; exact hOAlign
  -- S0 (tailOff + 16): sd a6, 0(a2) -> 0x01063023#32
  let insS0 : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 16#5, .Regidx 12#5, 8))
  let resBit : BitVec 64 := if eligibleBool m0 a then 1#64 else 0#64
  let sS1 := cpuStep sS insS0
  have hsS1Eq : sS1 = { cpuAdvance sS 4 with mem := store64Mem sS.mem (addr a.out) resBit } := by
    simp only [sS1, cpuStep, insS0, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    change { cpuAdvance sS 4 with mem := store64Mem sS.mem (sS.reg 12) (sS.reg 16) } = _
    rw [hA2S, hA6S]
  let nextS0 := setNextPC mS (sS.pc + 4#64)
  have hSysS0 : SystemRegistersAgree mS nextS0 := SystemRegistersAgree.setNextPC mS _
  have hBareS0 := bare_of_sys hBoS.bare hSysS0
  have hAgS0 := hAgS.next (sS.pc + 4#64)
  have hRaS0 : RAMAgrees e.canRead sS.mem nextS0 := fun q hq => by
    simp only [nextS0, setNextPC]; rw [hMeS q]; exact hRaS q hq
  have haS0 : sS.reg 12#5 + (0#12 : BitVec 12).signExtend 64 = addr a.out := by
    rw [show (12#5 : RISCV64.Reg) = 12 from rfl, hA2S, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hDataS0 := hDaS.dataPerm nextS0 hSysS0 (addr a.out) (.Store .Data) (Or.inr rfl) hAlOut hWinOut.1 hWinOut.2
  have hSt := execute_STORE8_RAM nextS0 sS 16#5 12#5 0#12 hBareS0 hAgS0 hRaS0
    (by rw [haS0]; exact hAlOut) (by rw [haS0]; exact hDataS0.1) (by rw [haS0]; exact hDataS0.2.2)
  rcases hSt with ⟨hRunS0, hRegsS0, hRamS0⟩
  let mS1raw := putByteList nextS0 (storeBytes (sS.reg 12#5 + (0#12 : BitVec 12).signExtend 64) (sS.reg 16#5))
  let mS1 := setPC mS1raw (sS.pc + 4#64)
  have hRunS0' : (executeSupported insS0).run nextS0 = .ok (.Retire_Success ()) mS1raw := by
    simpa [insS0, executeSupported, executeScalar, mS1raw] using hRunS0
  have hNpcS0 : mS1raw.regs.get? .nextPC = some (sS.pc + 4#64) := by
    simp only [mS1raw]; rw [hRegsS0]; exact lookup_setNextPC mS _
  have hRetS0 : (retireScalar 4 insS0).run mS = .ok true mS1 := by
    simp only [retireScalar, run_bind, run_get_arch_pc mS sS hAgS, run_set_next_pc,
      nextS0, hRunS0', run_pure, run_tick_pc _ _ hNpcS0, mS1]
  have hStepS0 : stepScalar.run mS = .ok (some insS0) mS1 :=
    stepScalar_of_base mS mS1 sS e.base (fetchTextBytes p) (linkedByte p) (tailOff p + 16)
      0x01063023#32 insS0 hAgS hBoS hLoS hPcS (by omega) (by omega) (tw_16 p)
      (by cases hp : a.preset <;> simp [p, hp] <;> decide) (dec_sd mS hBoS.bare) hRetS0
  have hSysS01 : SystemRegistersAgree nextS0 mS1raw := fun r _ => by simp only [mS1raw, hRegsS0]
  have hSysS1 : SystemRegistersAgree mS mS1 := hSysS0.trans (hSysS01.trans (SystemRegistersAgree.setPC mS1raw _))
  have hAgS1 : RegistersAgree mS1 sS1 := by
    have hAgS0' : RegistersAgree mS1raw sS :=
      ⟨by simp only [mS1raw, hRegsS0]; exact hAgS0.pc,
       fun r => by simp only [readGpr, mS1raw, hRegsS0]; exact hAgS0.gprs r⟩
    have h1 := hAgS0'.setPC (sS.pc + 4#64)
    refine ⟨by rw [hsS1Eq]; exact h1.pc, fun r => by rw [hsS1Eq]; exact h1.gprs r⟩
  have hRamS1 : RAMAgrees e.canRead sS1.mem mS1 := by
    rw [hsS1Eq]
    change RAMAgrees e.canRead (store64Mem sS.mem (addr a.out) resBit) mS1
    have hMemS1m : mS1.mem = mS1raw.mem := rfl
    have h1 := hRamS0.of_mem_eq hMemS1m
    rw [haS0, show (16#5 : RISCV64.Reg) = 16 from rfl, hA6S] at h1
    exact h1
  have hDaS1 : ScalarDataBoard e.base (fetchTextBytes p) mS1 := scalarDataBoard_of_sys hDaS hSysS1
  have hBoS1 : SailBoard e.base (fetchTextBytes p) mS1 :=
    sailBoard_of_scalarData hBaseAlign hInRange (bare_of_sys hBoS.bare hSysS1) hDaS1
  have hLoS1 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mS1 := by
    intro i hi
    have hEq := putByteList_mem_outside (e.base + BitVec.ofNat 64 i).toNat
      (storeBytes (sS.reg 12#5 + (0#12 : BitVec 12).signExtend 64) (sS.reg 16#5)) nextS0
      (by rw [haS0]; exact fun q hq => storeBytes_not_code hText hBaseAlign hInRange hOAlign hOFits hApart hi q hq)
    change mS1.mem[(e.base + BitVec.ofNat 64 i).toNat]? = some (linkedByte p i)
    simp only [mS1, setPC, mS1raw]
    rw [hEq]
    exact hLoS i hi
  have hPcS1 : sS1.pc = e.base + BitVec.ofNat 64 (tailOff p + 20) := by
    rw [hsS1Eq]; dsimp only [cpuAdvance]; rw [hPcS]
    exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 16) 4 hInRange (by omega)
  have hR1S1 : sS1.reg 1 = e.cpu.reg 1 := by rw [hsS1Eq]; exact hR1S
  have hR2S1 : sS1.reg 2 = e.cpu.reg 2 := by rw [hsS1Eq]; exact hR2S
  have hPrS1 : ∀ r ∈ lp64dPreservedRegs, sS1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr; rw [hsS1Eq]; exact hPrS r hr
  -- S1 (tailOff + 20): c.li a0, 0 -> 0x4501#16
  let insS1 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
  let expS1 : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 10#5, .ADDI))
  have hExpS1 : (executeSupported insS1).run (setNextPC mS1 (sS1.pc + 2#64)) =
      .ok (.ExecuteAs expS1) (setNextPC mS1 (sS1.pc + 2#64)) := rfl
  have hExecS1 : (executeSupported expS1).run (setNextPC mS1 (sS1.pc + 2#64)) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC mS1 (sS1.pc + 2#64)) 10 0#64) := by
    simpa [expS1, CPU.reg] using exec_ITYPE (setNextPC mS1 (sS1.pc + 2#64)) sS1 (hAgS1.next _)
      ((0#6).signExtend 12) 0 10 .ADDI
  let sS2 := cpuStep sS1 insS1
  have hsS2Eq : sS2 = cpuPut (cpuAdvance sS1 2) 10 0#64 := rfl
  obtain ⟨mS2, hStepS1, hAgS2, hMemS1m, hMemS1s, hSysS2, hPcS1s, hA0S2, hOtherS2⟩ :=
    step_rvc_expanded mS1 sS1 e.base p (tailOff p + 20) 0x4501#16 insS1 expS1 10 (by decide) 0#64
      hAgS1 hBoS1 hLoS1 hPcS1 (by omega) (by omega) (fun _ => by omega) (tw_20 p) (by decide)
      (dec_c_li_a0 mS1 hBoS1.bare) hExpS1 hExecS1
  have hRamS2 : RAMAgrees e.canRead sS2.mem mS2 := by
    rw [hsS2Eq, hMemS1s]; exact hRamS1.of_mem_eq hMemS1m
  have hBoS2 : SailBoard e.base (fetchTextBytes p) mS2 := board_of_sys hBoS1 hSysS2 hMemS1m
  have hLoS2 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mS2 := fun i hi => by rw [hMemS1m]; exact hLoS1 i hi
  have hPcS2 : sS2.pc = e.base + BitVec.ofNat 64 (tailOff p + 22) := by
    rw [hsS2Eq, hPcS1s, hPcS1]; exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 20) 2 hInRange (by omega)
  have hR1S2 : sS2.reg 1 = e.cpu.reg 1 := by rw [hsS2Eq, hOtherS2 _ (by decide)]; exact hR1S1
  have hR2S2 : sS2.reg 2 = e.cpu.reg 2 := by rw [hsS2Eq, hOtherS2 _ (by decide)]; exact hR2S1
  -- S2 (tailOff + 22): c.jr ra -> 0x8082#16
  let insS2 : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))
  obtain ⟨mS3, sS3raw, hStepS2, hAgS3raw, hMemS2m, hMemS2s, hPcS3raw, hOtherS3raw⟩ :=
    step_ret_ra mS2 sS2 e.base (fetchTextBytes p) (linkedByte p) (tailOff p + 22)
      hAgS2 hBoS2 hLoS2 hPcS2 (by omega) (by omega)
      (fun hal => by
        cases hp : a.preset
        · simp [p, hp, tailOff, fetchTextBytes]
        · exfalso
          have hPcMin : sS2.pc = e.base + 34#64 := by rw [hPcS2]; simp [p, hp, tailOff]
          have h36 : fetchTextBytes .minimal = 36 := rfl
          have hInMin : e.base.toNat + 36 ≤ 2 ^ 64 := by rw [← h36, ← hp]; exact hInRange
          have hModLt : e.base.toNat + 34 < 2 ^ 64 := by omega
          have hAdd34 : (e.base + 34#64).toNat = e.base.toNat + 34 := by
            rw [BitVec.toNat_add, show (34#64 : Addr).toNat = 34 from rfl, Nat.mod_eq_of_lt hModLt]
          have hMod4 : sS2.pc.toNat % 4 = 2 := by
            rw [hPcMin, hAdd34]
            omega
          have h4 : sS2.pc.toNat % 4 = 0 := by
            simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq] at hal
            change (Int.ofNat sS2.pc.toNat).tmod (Int.ofNat 4) = Int.ofNat 0 at hal
            have ht : (Int.ofNat sS2.pc.toNat).tmod (Int.ofNat 4) = Int.ofNat (sS2.pc.toNat % 4) := rfl
            rw [ht] at hal
            exact Int.ofNat.inj hal
          omega)
      (tw_22 p) (by rw [hR1S2]; exact hRaEven)
  let sS3 := cpuStep sS2 insS2
  have hsS3Eq : sS3 = { sS2 with pc := e.cpu.reg 1 } := by
    simp only [sS3, cpuStep, insS2]
    change { sS2 with pc := sS2.reg 1 &&& ~~~(1 : Addr) } = _
    rw [hR1S2, mask1_eq_of_even _ hRaEven]
  have hAgS3 : RegistersAgree mS3 sS3 := by
    refine ⟨?_, fun r => ?_⟩
    · rw [hsS3Eq]; dsimp only; rw [← hR1S2, ← hPcS3raw]; exact hAgS3raw.pc
    · rw [hsS3Eq]; change readGpr mS3 r = some (sS2.reg r); rw [← hOtherS3raw r]; exact hAgS3raw.gprs r
  have hRamS3 : RAMAgrees e.canRead sS3.mem mS3 := by
    rw [hsS3Eq]; exact hRamS2.of_mem_eq hMemS2m
  let evsTail : List Event :=
    [⟨sS.pc, sS.reg 2, accessesOf sS insS0, none⟩,
     ⟨sS1.pc, sS1.reg 2, accessesOf sS1 insS1, none⟩,
     ⟨sS2.pc, sS2.reg 2, accessesOf sS2 insS2, none⟩]
  have hWalk : SailWalk e.canRead mS sS mS3 sS3 evsTail :=
    .step rfl hStepS0 rfl hAgS1 hRamS1
      (.step rfl hStepS1 rfl hAgS2 hRamS2
        (.last rfl hStepS2 rfl hAgS3 hRamS3))
  have hMemS3 : sS3.mem = store64Mem sS.mem (addr a.out) resBit := by
    rw [hsS3Eq, hsS2Eq, hMemS1s, hsS1Eq]
  refine ⟨evsTail, mS3, sS3, hWalk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (sS3.reg 10).toNat = 0
    rw [hsS3Eq]; change (sS2.reg 10).toNat = 0
    rw [hsS2Eq, hA0S2]; rfl
  · refine ⟨by rw [hsS3Eq], fun r hr => ?_⟩
    have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hsS3Eq]; change sS2.reg (BitVec.ofNat 5 r) = _
    rw [hsS2Eq, hOtherS2 _ hne10]
    exact hPrS1 r hr
  · intro q hnw
    rw [hMemS3]
    have hnw' : ¬Within a.out 8 q := fun hw => hnw hw
    rw [store64Mem_outside sS.mem a.out resBit hOFits q hnw', hMeS q]
  · dsimp only [HoldsU64, u64At, readLE, Nat.add_zero, byteAt]
    rw [hMemS3]
    have hRefAddr : ∀ x, Lantern.Reference.addr x = addr x := fun _ => rfl
    simp only [hRefAddr]
    have h2 : a.out + 1 + 1 = a.out + 2 := by omega
    have h3 : a.out + 1 + 1 + 1 = a.out + 3 := by omega
    have h4 : a.out + 1 + 1 + 1 + 1 = a.out + 4 := by omega
    have h5 : a.out + 1 + 1 + 1 + 1 + 1 = a.out + 5 := by omega
    have h6 : a.out + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 6 := by omega
    have h7 : a.out + 1 + 1 + 1 + 1 + 1 + 1 + 1 = a.out + 7 := by omega
    have hb0 : store64Mem sS.mem (addr a.out) resBit (addr a.out) = resBit.extractLsb' 0 8 := by
      simpa using store64Mem_byte sS.mem a.out resBit hOFits 0 (by omega)
    have hbk (j : Nat) (hj : j < 8) :
        store64Mem sS.mem (addr a.out) resBit (addr (a.out + j)) = resBit.extractLsb' (8 * j) 8 :=
      store64Mem_byte sS.mem a.out resBit hOFits j hj
    by_cases hel : eligibleBool m0 a
    · simp only [resBit, hel, ite_true] at hb0 hbk ⊢
      rw [h7, h6, h5, h4, h3, h2, hb0,
        hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
        hbk 4 (by omega), hbk 5 (by omega), hbk 6 (by omega), hbk 7 (by omega)]
      decide
    · simp only [resBit, hel, Bool.false_eq_true, ite_false] at hb0 hbk ⊢
      rw [h7, h6, h5, h4, h3, h2, hb0,
        hbk 1 (by omega), hbk 2 (by omega), hbk 3 (by omega),
        hbk 4 (by omega), hbk 5 (by omega), hbk 6 (by omega), hbk 7 (by omega)]
      decide
  · intro ev hev
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · rw [hR2S]; simp
    · rw [hR2S1]; simp
    · rw [hR2S2]; simp
  · intro ev hev acc hacc q hq
    simp only [evsTail, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl
    · simp only [accessesOf, insS0, List.mem_singleton] at hacc
      subst hacc
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨j, hj, rfl⟩
      rw [hA2S]
      exact Or.inr (addr_within_sub hOFits (aoff := 0) (k := 8) (by omega) hj)
    · simp [accessesOf, insS1] at hacc
    · simp [accessesOf, insS2] at hacc
  · simp [project, dataBytes, evsTail, accessesOf, insS0, insS1, insS2]
  · simp only [project, dataBytes, evsTail, accessesOf, insS0, insS1, insS2,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [hA2S]
    rfl
  · simp [project, calls, evsTail]

/-! ## Common 24-Byte Tail Execution -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem tail_exec (e : Env) (m0 : Lantern.Reference.Memory) (a : Args)
    (mT : SailMachine) (sT : CPU)
    (hText : e.textBytes = presetTextBytes a.preset)
    (hTAgree : RegistersAgree mT sT)
    (hTBoard : SailBoard e.base (fetchTextBytes a.preset) mT)
    (hTData : ScalarDataBoard e.base (fetchTextBytes a.preset) mT)
    (hTLoad : CodeLoaded e.base (fetchTextBytes a.preset) (linkedByte a.preset) mT)
    (hTRam : RAMAgrees e.canRead m0 mT)
    (hTMems : ∀ q, sT.mem q = m0 q)
    (hTPc : sT.pc = e.base + BitVec.ofNat 64 (tailOff a.preset))
    (hTA1 : sT.reg 11 = addr a.validator)
    (hTA2 : sT.reg 12 = addr a.out)
    (hTA3 : (sT.reg 13).toNat = u64At m0 (a.state + finalizedEpochOffset a.preset))
    (hTR2 : sT.reg 2 = e.cpu.reg 2)
    (hTR1 : sT.reg 1 = e.cpu.reg 1)
    (hTPres : ∀ r ∈ lp64dPreservedRegs, sT.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hVAlign : a.validator % 8 = 0) (hVFits : Fits a.validator 128)
    (hOAlign : a.out % 8 = 0) (hOFits : Fits a.out 8)
    (hRaEven : (e.cpu.reg 1).toNat % 2 = 0)
    (hApart : ∀ q, spec.writable m0 a q → ¬image e q)
    (hReadPerm : ∀ p, spec.readable m0 a p → e.canRead p 1 = true)
    (hWritePerm : ∀ p, spec.writable m0 a p → e.canRead p 1 = true ∧ e.canWrite p 1 = true)
    (hCanReadWin : ∀ q, e.canRead q 1 = true → 0x80000000 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x90000000) :
    ∃ evs ms f, SailWalk e.canRead mT sT ms f evs ∧
      (evs.length = 7 ∨ evs.length = 9) ∧
      (f.reg 10).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m0 a p → f.mem p = m0 p) ∧
      HoldsU64 f.mem a.out (if eligibleBool m0 a then 1 else 0) ∧
      (∀ ev ∈ evs, (e.cpu.reg 2 - ev.sp).toNat = 0) ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m0 a p else spec.readable m0 a p)) ∧
      (project e f evs).reads =
        (([addr (a.validator + 96), addr (a.validator + 104)].flatMap
          fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
            fun q => !decide (stack e q) && !decide (image e q)) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun q => !decide (stack e q) && !decide (image e q)) ∧
      (project e f evs).calls = [] ∧
      evs.length =
        (if u64At m0 (a.state + finalizedEpochOffset a.preset) < u64At m0 (a.validator + 96) then 7 else 9) := by
  let p := a.preset
  have hBaseAlign := hTBoard.baseAligned
  have hInRange := hTBoard.inRange
  have hOffBounds : tailOff p + 24 ≤ fetchTextBytes p := by cases p <;> decide
  have hOffMod : tailOff p % 2 = 0 := by cases p <;> decide
  have hEligRead : ∀ j < 8, spec.readable m0 a (addr (a.validator + 96) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (addr_within_sub hVFits (aoff := 96) (k := 8) (by omega) hj)
  have hActRead : ∀ j < 8, spec.readable m0 a (addr (a.validator + 104) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (addr_within_sub hVFits (aoff := 104) (k := 8) (by omega) hj)
  have hSpanElig : canReadSpan e.canRead (addr (a.validator + 96)) 8 = true :=
    canReadSpan_of 8 fun j hj => hReadPerm _ (hEligRead j hj)
  have hSpanAct : canReadSpan e.canRead (addr (a.validator + 104)) 8 = true :=
    canReadSpan_of 8 fun j hj => hReadPerm _ (hActRead j hj)
  have hEligFit : (addr (a.validator + 96)).toNat + 8 ≤ 2 ^ 64 := by
    unfold Fits at hVFits
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 96 < 2 ^ 64)]
    omega
  have hActFit : (addr (a.validator + 104)).toNat + 8 ≤ 2 ^ 64 := by
    unfold Fits at hVFits
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 104 < 2 ^ 64)]
    omega
  have hWinElig := window_of_perm hEligFit hCanReadWin fun j hj => hReadPerm _ (hEligRead j hj)
  have hWinAct := window_of_perm hActFit hCanReadWin fun j hj => hReadPerm _ (hActRead j hj)
  have hAlElig : (addr (a.validator + 96)).toNat % 8 = 0 := by
    unfold Fits at hVFits
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 96 < 2 ^ 64)]; omega
  have hAlAct : (addr (a.validator + 104)).toNat % 8 = 0 := by
    unfold Fits at hVFits
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + 104 < 2 ^ 64)]; omega
  -- T0 (tailOff + 0): c.ld a4, 96(a1) -> 0x71b8#16
  let insT0 : instruction := .Make_instruction_C (.C_LD (0b01100#5, .Cregidx 3#3, .Cregidx 6#3))
  let sT1 := cpuStep sT insT0
  have hsT1Eq : sT1 = cpuPut (cpuAdvance sT 2) 14 (read64Mem sT.mem (addr (a.validator + 96))) := by
    simp only [sT1, cpuStep, insT0, cregToReg]
    rw [show ((8 + (6#3 : BitVec 3).toNat) : Nat) = 14 from rfl]
    change cpuPut (cpuAdvance sT 2) 14 (read64Mem sT.mem (sT.reg 11 + (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64)) = _
    rw [hTA1, show (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 = 96#64 from rfl,
      addr_add_nat]
  let nextT0 := setNextPC mT (sT.pc + 2#64)
  let mT1 := setPC (writeGpr nextT0 14 (read64Mem sT.mem (addr (a.validator + 96)))) (sT.pc + 2#64)
  have hSysT0 : SystemRegistersAgree mT nextT0 := SystemRegistersAgree.setNextPC mT _
  have hBareNextT0 : BareMachine nextT0 := bare_of_sys hTBoard.bare hSysT0
  have hAgreeNextT0 : RegistersAgree nextT0 sT := hTAgree.next _
  have hRamNextT0 : RAMAgrees e.canRead sT.mem nextT0 :=
    fun q hq => by simp only [nextT0, setNextPC]; rw [hTMems q]; exact hTRam q hq
  have haT0 : sT.reg 11 + (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 =
      addr (a.validator + 96) := by
    rw [hTA1, show (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 = 96#64 from rfl]
    exact addr_add_nat a.validator 96
  have hDataT0 := hTData.dataPerm nextT0 hSysT0 (addr (a.validator + 96)) (.Load .Data)
    (Or.inl rfl) hAlElig hWinElig.1 hWinElig.2
  have hExecT0 : (executeSupported (.Make_instruction_L
      (.LOAD (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12, .Regidx 11#5, .Regidx 14#5, false, 8)))).run nextT0 =
      .ok (.Retire_Success ()) (writeGpr nextT0 14 (read64Mem sT.mem (addr (a.validator + 96)))) := by
    have hL := execute_LOAD8_RAM nextT0 sT 11 14 (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12)
      hBareNextT0 hAgreeNextT0 hRamNextT0 (by rw [haT0]; exact hAlElig)
      (by rw [haT0]; exact hDataT0.1) (by rw [haT0]; exact hDataT0.2.1) (by rw [haT0]; exact hSpanElig)
    rw [haT0] at hL
    simpa [executeSupported, executeScalar] using hL
  have hExpT0 : (executeSupported insT0).run nextT0 =
      .ok (.ExecuteAs (.Make_instruction_L
        (.LOAD (((0b01100#5 : BitVec 5) ++ 0#3).zeroExtend 12, .Regidx 11#5, .Regidx 14#5, false, 8)))) nextT0 := rfl
  have hStepT0 : stepScalar.run mT = .ok (some insT0) mT1 :=
    stepScalar_of_rvc mT mT1 sT e.base (fetchTextBytes p) (linkedByte p) (tailOff p) 0x71b8#16 insT0
      hTAgree hTBoard hTLoad hTPc (by omega) hOffMod (fun _ => by omega) (tw_0 p) (by decide)
      (dec_c_ld_a4 mT hTBoard.bare)
      (retire_expanded_reg mT sT hTAgree 2 insT0 _ 14 _ hExpT0 hExecT0)
  have hSysT1 : SystemRegistersAgree mT mT1 :=
    hSysT0.trans ((SystemRegistersAgree.writeGpr nextT0 14 _).trans (SystemRegistersAgree.setPC _ _))
  have hAgreeT1 : RegistersAgree mT1 sT1 := by
    have h1 := (hAgreeNextT0.writeGpr 14 (read64Mem sT.mem (addr (a.validator + 96)))).setPC (sT.pc + 2#64)
    have hEq : sT1 = { writeRegCpu sT 14 (read64Mem sT.mem (addr (a.validator + 96))) with pc := sT.pc + 2#64 } := by
      simp [hsT1Eq, cpuPut, cpuAdvance, writeRegCpu]
    exact hEq ▸ h1
  have hBoardT1 : SailBoard e.base (fetchTextBytes p) mT1 :=
    board_of_sys hTBoard hSysT1 (by simp [mT1, nextT0, setPC, writeGpr, setNextPC])
  have hDataT1 : ScalarDataBoard e.base (fetchTextBytes p) mT1 := scalarDataBoard_of_sys hTData hSysT1
  have hLoadT1 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mT1 :=
    fun i hi => by simp only [mT1, nextT0, setPC, writeGpr, setNextPC]; exact hTLoad i hi
  have hRamT1 : RAMAgrees e.canRead m0 mT1 :=
    hTRam.of_mem_eq (by simp [mT1, nextT0, setPC, writeGpr, setNextPC])
  have hMemsT1 : ∀ q, sT1.mem q = m0 q := fun q => by
    have hm : sT1.mem q = sT.mem q := by simp [hsT1Eq, cpuPut, cpuAdvance, writeRegCpu]
    rw [hm, hTMems q]
  have hRamT1s : RAMAgrees e.canRead sT1.mem mT1 := fun q hq => by rw [hMemsT1 q]; exact hRamT1 q hq
  have hPcT1 : sT1.pc = e.base + BitVec.ofNat 64 (tailOff p + 2) := by
    rw [hsT1Eq]; change sT.pc + 2#64 = _
    rw [hTPc]; exact pc_add_eq e.base (fetchTextBytes p) (tailOff p) 2 hInRange (by omega)
  have hA4 : (sT1.reg 14).toNat = u64At m0 (a.validator + 96) := by
    have hReg : sT1.reg 14 = read64Mem sT.mem (addr (a.validator + 96)) := by
      rw [hsT1Eq]; exact reg_writeRegCpu_self sT (by decide) _
    rw [hReg, show read64Mem sT.mem (addr (a.validator + 96)) = read64Mem m0 (addr (a.validator + 96)) by
      simp [read64Mem, hTMems]]
    exact read64Mem_toNat_eq m0 (a.validator + 96)
  have hR1T1 : sT1.reg 1 = e.cpu.reg 1 := by
    rw [← hTR1, hsT1Eq]; apply reg_writeRegCpu_other; decide
  have hR2T1 : sT1.reg 2 = e.cpu.reg 2 := by
    rw [← hTR2, hsT1Eq]; apply reg_writeRegCpu_other; decide
  have hA1T1 : sT1.reg 11 = addr a.validator := by
    rw [← hTA1, hsT1Eq]; apply reg_writeRegCpu_other; decide
  have hA2T1 : sT1.reg 12 = addr a.out := by
    rw [← hTA2, hsT1Eq]; apply reg_writeRegCpu_other; decide
  have hA3T1 : sT1.reg 13 = sT.reg 13 := by
    rw [hsT1Eq]; apply reg_writeRegCpu_other; decide
  have hPresT1 : ∀ r ∈ lp64dPreservedRegs, sT1.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne : BitVec.ofNat 5 r ≠ 14#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← hTPres r hr, hsT1Eq]; exact reg_writeRegCpu_other sT hne _
  -- T1 (tailOff + 2): c.ld a5, 104(a1) -> 0x75bc#16
  let insT1 : instruction := .Make_instruction_C (.C_LD (0b01101#5, .Cregidx 3#3, .Cregidx 7#3))
  let sT2 := cpuStep sT1 insT1
  have hsT2Eq : sT2 = cpuPut (cpuAdvance sT1 2) 15 (read64Mem sT1.mem (addr (a.validator + 104))) := by
    simp only [sT2, cpuStep, insT1, cregToReg]
    rw [show ((8 + (7#3 : BitVec 3).toNat) : Nat) = 15 from rfl]
    change cpuPut (cpuAdvance sT1 2) 15 (read64Mem sT1.mem (sT1.reg 11 + (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64)) = _
    rw [hA1T1, show (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 = 104#64 from rfl,
      addr_add_nat]
  let nextT1 := setNextPC mT1 (sT1.pc + 2#64)
  let mT2 := setPC (writeGpr nextT1 15 (read64Mem sT1.mem (addr (a.validator + 104)))) (sT1.pc + 2#64)
  have hSysT1n : SystemRegistersAgree mT1 nextT1 := SystemRegistersAgree.setNextPC mT1 _
  have hAgreeNextT1 : RegistersAgree nextT1 sT1 := hAgreeT1.next _
  have hRamNextT1 : RAMAgrees e.canRead sT1.mem nextT1 :=
    fun q hq => by simp only [nextT1, setNextPC]; rw [hMemsT1 q]; exact hRamT1 q hq
  have haT1 : sT1.reg 11 + (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 =
      addr (a.validator + 104) := by
    rw [hA1T1, show (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12 : BitVec 12).signExtend 64 = 104#64 from rfl]
    exact addr_add_nat a.validator 104
  have hDataT1n := hDataT1.dataPerm nextT1 hSysT1n (addr (a.validator + 104)) (.Load .Data)
    (Or.inl rfl) hAlAct hWinAct.1 hWinAct.2
  have hExecT1 : (executeSupported (.Make_instruction_L
      (.LOAD (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12, .Regidx 11#5, .Regidx 15#5, false, 8)))).run nextT1 =
      .ok (.Retire_Success ()) (writeGpr nextT1 15 (read64Mem sT1.mem (addr (a.validator + 104)))) := by
    have hL := execute_LOAD8_RAM nextT1 sT1 11 15 (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12)
      (bare_of_sys hBoardT1.bare hSysT1n) hAgreeNextT1 hRamNextT1
      (by rw [haT1]; exact hAlAct) (by rw [haT1]; exact hDataT1n.1)
      (by rw [haT1]; exact hDataT1n.2.1) (by rw [haT1]; exact hSpanAct)
    rw [haT1] at hL
    simpa [executeSupported, executeScalar] using hL
  have hExpT1 : (executeSupported insT1).run nextT1 =
      .ok (.ExecuteAs (.Make_instruction_L
        (.LOAD (((0b01101#5 : BitVec 5) ++ 0#3).zeroExtend 12, .Regidx 11#5, .Regidx 15#5, false, 8)))) nextT1 := rfl
  have hStepT1 : stepScalar.run mT1 = .ok (some insT1) mT2 :=
    stepScalar_of_rvc mT1 mT2 sT1 e.base (fetchTextBytes p) (linkedByte p) (tailOff p + 2) 0x75bc#16 insT1
      hAgreeT1 hBoardT1 hLoadT1 hPcT1 (by omega) (by omega) (fun _ => by omega) (tw_2 p) (by decide)
      (dec_c_ld_a5 mT1 hBoardT1.bare)
      (retire_expanded_reg mT1 sT1 hAgreeT1 2 insT1 _ 15 _ hExpT1 hExecT1)
  have hSysT2 : SystemRegistersAgree mT1 mT2 :=
    hSysT1n.trans ((SystemRegistersAgree.writeGpr nextT1 15 _).trans (SystemRegistersAgree.setPC _ _))
  have hAgreeT2 : RegistersAgree mT2 sT2 := by
    have h1 := (hAgreeNextT1.writeGpr 15 (read64Mem sT1.mem (addr (a.validator + 104)))).setPC (sT1.pc + 2#64)
    have hEq : sT2 = { writeRegCpu sT1 15 (read64Mem sT1.mem (addr (a.validator + 104))) with pc := sT1.pc + 2#64 } := by
      simp [hsT2Eq, cpuPut, cpuAdvance, writeRegCpu]
    exact hEq ▸ h1
  have hBoardT2 : SailBoard e.base (fetchTextBytes p) mT2 :=
    board_of_sys hBoardT1 hSysT2 (by simp [mT2, nextT1, setPC, writeGpr, setNextPC])
  have hDataT2 : ScalarDataBoard e.base (fetchTextBytes p) mT2 := scalarDataBoard_of_sys hDataT1 hSysT2
  have hLoadT2 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mT2 :=
    fun i hi => by simp only [mT2, nextT1, setPC, writeGpr, setNextPC]; exact hLoadT1 i hi
  have hRamT2 : RAMAgrees e.canRead m0 mT2 :=
    hRamT1.of_mem_eq (by simp [mT2, nextT1, setPC, writeGpr, setNextPC])
  have hMemsT2 : ∀ q, sT2.mem q = m0 q := fun q => by
    have hm : sT2.mem q = sT1.mem q := by simp [hsT2Eq, cpuPut, cpuAdvance, writeRegCpu]
    rw [hm, hMemsT1 q]
  have hRamT2s : RAMAgrees e.canRead sT2.mem mT2 := fun q hq => by rw [hMemsT2 q]; exact hRamT2 q hq
  have hPcT2 : sT2.pc = e.base + BitVec.ofNat 64 (tailOff p + 4) := by
    rw [hsT2Eq]; change sT1.pc + 2#64 = _
    rw [hPcT1]; exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 2) 2 hInRange (by omega)
  have hA5 : (sT2.reg 15).toNat = u64At m0 (a.validator + 104) := by
    have hReg : sT2.reg 15 = read64Mem sT1.mem (addr (a.validator + 104)) := by
      rw [hsT2Eq]; exact reg_writeRegCpu_self sT1 (by decide) _
    rw [hReg, show read64Mem sT1.mem (addr (a.validator + 104)) = read64Mem m0 (addr (a.validator + 104)) by
      simp [read64Mem, hMemsT1]]
    exact read64Mem_toNat_eq m0 (a.validator + 104)
  have hR1T2 : sT2.reg 1 = e.cpu.reg 1 := by
    rw [← hR1T1, hsT2Eq]; apply reg_writeRegCpu_other; decide
  have hR2T2 : sT2.reg 2 = e.cpu.reg 2 := by
    rw [← hR2T1, hsT2Eq]; apply reg_writeRegCpu_other; decide
  have hA2T2 : sT2.reg 12 = addr a.out := by
    rw [← hA2T1, hsT2Eq]; apply reg_writeRegCpu_other; decide
  have hA3T2 : sT2.reg 13 = sT1.reg 13 := by
    rw [hsT2Eq]; apply reg_writeRegCpu_other; decide
  have hA4T2 : sT2.reg 14 = sT1.reg 14 := by
    rw [hsT2Eq]; apply reg_writeRegCpu_other; decide
  have hPresT2 : ∀ r ∈ lp64dPreservedRegs, sT2.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne : BitVec.ofNat 5 r ≠ 15#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [← hPresT1 r hr, hsT2Eq]; exact reg_writeRegCpu_other sT1 hne _
  -- T2 (tailOff + 4): c.li a6, 0 -> 0x4801#16
  let insT2 : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 16#5))
  let expT2 : instruction := .Make_instruction_I (.ITYPE ((0#6).signExtend 12, .Regidx 0#5, .Regidx 16#5, .ADDI))
  have hExpT2 : (executeSupported insT2).run (setNextPC mT2 (sT2.pc + 2#64)) =
      .ok (.ExecuteAs expT2) (setNextPC mT2 (sT2.pc + 2#64)) := rfl
  have hExecT2 : (executeSupported expT2).run (setNextPC mT2 (sT2.pc + 2#64)) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC mT2 (sT2.pc + 2#64)) 16 0#64) := by
    simpa [expT2, CPU.reg] using exec_ITYPE (setNextPC mT2 (sT2.pc + 2#64)) sT2 (hAgreeT2.next _)
      ((0#6).signExtend 12) 0 16 .ADDI
  let sT3 := cpuStep sT2 insT2
  have hsT3Eq : sT3 = cpuPut (cpuAdvance sT2 2) 16 0#64 := rfl
  obtain ⟨mT3, hStepT2, hAgreeT3, hMemT2m, hMemT2s, hSysT3, hPcT2s, hA6T3, hOtherT3⟩ :=
    step_rvc_expanded mT2 sT2 e.base p (tailOff p + 4) 0x4801#16 insT2 expT2 16 (by decide) 0#64
      hAgreeT2 hBoardT2 hLoadT2 hPcT2 (by omega) (by omega) (fun _ => by omega) (tw_4 p) (by decide)
      (dec_c_li_a6 mT2 hBoardT2.bare) hExpT2 hExecT2
  have hBoardT3 : SailBoard e.base (fetchTextBytes p) mT3 := board_of_sys hBoardT2 hSysT3 hMemT2m
  have hDataT3 : ScalarDataBoard e.base (fetchTextBytes p) mT3 := scalarDataBoard_of_sys hDataT2 hSysT3
  have hLoadT3 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mT3 := fun i hi => by rw [hMemT2m]; exact hLoadT2 i hi
  have hRamT3 : RAMAgrees e.canRead m0 mT3 := hRamT2.of_mem_eq hMemT2m
  have hMemsT3 : ∀ q, sT3.mem q = m0 q := fun q => by rw [hsT3Eq, hMemT2s, hMemsT2 q]
  have hRamT3s : RAMAgrees e.canRead sT3.mem mT3 := fun q hq => by rw [hMemsT3 q]; exact hRamT3 q hq
  have hPcT3 : sT3.pc = e.base + BitVec.ofNat 64 (tailOff p + 6) := by
    rw [hsT3Eq, hPcT2s, hPcT2]; exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 4) 2 hInRange (by omega)
  have hA2T3 : sT3.reg 12 = addr a.out := by rw [hsT3Eq, hOtherT3 _ (by decide)]; exact hA2T2
  have hA3T3 : sT3.reg 13 = sT2.reg 13 := by rw [hsT3Eq]; exact hOtherT3 _ (by decide)
  have hA4T3 : sT3.reg 14 = sT2.reg 14 := by rw [hsT3Eq]; exact hOtherT3 _ (by decide)
  have hA5T3 : sT3.reg 15 = sT2.reg 15 := by rw [hsT3Eq]; exact hOtherT3 _ (by decide)
  have hR1T3 : sT3.reg 1 = e.cpu.reg 1 := by rw [hsT3Eq, hOtherT3 _ (by decide)]; exact hR1T2
  have hR2T3 : sT3.reg 2 = e.cpu.reg 2 := by rw [hsT3Eq, hOtherT3 _ (by decide)]; exact hR2T2
  have hPresT3 : ∀ r ∈ lp64dPreservedRegs, sT3.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
    intro r hr
    have hne : BitVec.ofNat 5 r ≠ 16#5 := by
      simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hsT3Eq, hOtherT3 _ hne]; exact hPresT2 r hr
  -- T3 (tailOff + 6): bltu a3, a4, +10 -> 0x00e6e563#32
  let insT3 : instruction := .Make_instruction_B (.BTYPE (10#13, .Regidx 14#5, .Regidx 13#5, .BLTU))
  have hTargetEq : sT3.pc + (10#13 : BitVec 13).signExtend 64 = e.base + BitVec.ofNat 64 (tailOff p + 16) := by
    rw [hPcT3, show (10#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 10 from rfl]
    exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 6) 10 hInRange (by omega)
  have hTargetEven : Sail.BitVec.access (sT3.pc + (10#13 : BitVec 13).signExtend 64) 0 = 0#1 := by
    rw [hTargetEq]
    exact pc_access_even e.base (fetchTextBytes p) (tailOff p + 16) hBaseAlign hInRange (by omega) (by omega)
  have hLtEq : ((sT3.reg 13).toNat < (sT3.reg 14).toNat) ↔
      (u64At m0 (a.state + finalizedEpochOffset p) < u64At m0 (a.validator + 96)) := by
    rw [hA3T3, hA3T2, hA3T1, hTA3, hA4T3, hA4T2, hA4]
  let nextT3 := setNextPC mT3 (sT3.pc + 4#64)
  have hBExec := exec_BLTU nextT3 sT3 (hAgreeT3.next _) (bare_of_sys hBoardT3.bare (SystemRegistersAgree.setNextPC mT3 _))
    10#13 14#5 13#5 hTargetEven
  let mT4 :=
    if (sT3.reg 13).toNat < (sT3.reg 14).toNat then
      setPC (setNextPC nextT3 (sT3.pc + (10#13 : BitVec 13).signExtend 64)) (sT3.pc + (10#13 : BitVec 13).signExtend 64)
    else setPC nextT3 (sT3.pc + 4#64)
  let sT4 := cpuStep sT3 insT3
  have hsT4Eq : sT4 = if (sT3.reg 13).toNat < (sT3.reg 14).toNat then
      { sT3 with pc := sT3.pc + (10#13 : BitVec 13).signExtend 64 } else cpuAdvance sT3 4 := by
    simp [sT4, cpuStep, insT3, cpuAdvance]
  have hRetT3 : (retireScalar 4 insT3).run mT3 = .ok true mT4 := by
    by_cases hlt : (sT3.reg 13).toNat < (sT3.reg 14).toNat
    · have hlt' : (sT3.reg 13#5).toNat < (sT3.reg 14#5).toNat := hlt
      have hnpc : (setNextPC nextT3 (sT3.pc + (10#13 : BitVec 13).signExtend 64)).regs.get? .nextPC =
          some (sT3.pc + (10#13 : BitVec 13).signExtend 64) := lookup_setNextPC nextT3 _
      simp only [retireScalar, run_bind, run_get_arch_pc mT3 sT3 hAgreeT3, run_set_next_pc,
        insT3, nextT3, hBExec, ite_eq_left hlt', run_pure, run_tick_pc _ _ hnpc, mT4, ite_eq_left hlt]
    · have hlt' : ¬(sT3.reg 13#5).toNat < (sT3.reg 14#5).toNat := hlt
      have hnpc : nextT3.regs.get? .nextPC = some (sT3.pc + 4#64) := lookup_setNextPC mT3 _
      simp only [retireScalar, run_bind, run_get_arch_pc mT3 sT3 hAgreeT3, run_set_next_pc,
        insT3, nextT3, hBExec, ite_eq_right hlt', run_pure, run_tick_pc _ _ hnpc, mT4, ite_eq_right hlt]
  have hStepT3 : stepScalar.run mT3 = .ok (some insT3) mT4 :=
    stepScalar_of_base mT3 mT4 sT3 e.base (fetchTextBytes p) (linkedByte p) (tailOff p + 6) 0x00e6e563#32 insT3
      hAgreeT3 hBoardT3 hLoadT3 hPcT3 (by omega) (by omega) (tw_6 p) (by cases hp : a.preset <;> simp [p, hp] <;> decide) (dec_bltu mT3 hBoardT3.bare) hRetT3
  have hSysT4 : SystemRegistersAgree mT3 mT4 := by
    by_cases hlt : (sT3.reg 13).toNat < (sT3.reg 14).toNat
    · simp only [mT4, ite_eq_left hlt]
      exact (SystemRegistersAgree.setNextPC mT3 _).trans
        ((SystemRegistersAgree.setNextPC nextT3 _).trans (SystemRegistersAgree.setPC _ _))
    · simp only [mT4, ite_eq_right hlt]
      exact (SystemRegistersAgree.setNextPC mT3 _).trans (SystemRegistersAgree.setPC _ _)
  have hAgreeT4 : RegistersAgree mT4 sT4 := by
    by_cases hlt : (sT3.reg 13).toNat < (sT3.reg 14).toNat
    · simp only [mT4, hsT4Eq, ite_eq_left hlt]
      exact ((hAgreeT3.next _).next _).setPC _
    · simp only [mT4, hsT4Eq, cpuAdvance, ite_eq_right hlt]
      exact (hAgreeT3.next _).setPC _
  have hMemT4m : mT4.mem = mT3.mem := by
    simp only [mT4]; split <;> simp [nextT3, setPC, setNextPC]
  have hMemsT4 : ∀ q, sT4.mem q = m0 q := fun q => by
    have hm : sT4.mem q = sT3.mem q := by rw [hsT4Eq]; split <;> rfl
    rw [hm, hMemsT3 q]
  have hRamT4 : RAMAgrees e.canRead m0 mT4 := hRamT3.of_mem_eq hMemT4m
  have hRamT4s : RAMAgrees e.canRead sT4.mem mT4 := fun q hq => by rw [hMemsT4 q]; exact hRamT4 q hq
  have hBoardT4 : SailBoard e.base (fetchTextBytes p) mT4 := board_of_sys hBoardT3 hSysT4 hMemT4m
  have hDataT4 : ScalarDataBoard e.base (fetchTextBytes p) mT4 := scalarDataBoard_of_sys hDataT3 hSysT4
  have hLoadT4 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mT4 := fun i hi => by rw [hMemT4m]; exact hLoadT3 i hi
  by_cases hlt : (sT3.reg 13).toNat < (sT3.reg 14).toNat
  · have hNotLe : ¬u64At m0 (a.validator + 96) ≤ u64At m0 (a.state + finalizedEpochOffset p) := by
      have := hLtEq.mp hlt; omega
    have hElFalse : eligibleBool m0 a = false := by
      rw [eligibleBool_eq_branch]; simp [p, hNotLe]
    have hPcT4 : sT4.pc = e.base + BitVec.ofNat 64 (tailOff p + 16) := by
      simp only [hsT4Eq, ite_eq_left hlt, hTargetEq]
    have hA2T4 : sT4.reg 12 = addr a.out := by
      rw [hsT4Eq, ite_eq_left hlt]; exact hA2T3
    have hA6T4 : sT4.reg 16 = (if eligibleBool m0 a then 1#64 else 0#64) := by
      rw [hsT4Eq, ite_eq_left hlt]; change sT3.reg 16 = _
      rw [hsT3Eq, hA6T3, hElFalse]; simp
    have hR2T4 : sT4.reg 2 = e.cpu.reg 2 := by rw [hsT4Eq, ite_eq_left hlt]; exact hR2T3
    have hR1T4 : sT4.reg 1 = e.cpu.reg 1 := by rw [hsT4Eq, ite_eq_left hlt]; exact hR1T3
    have hPrT4 : ∀ r ∈ lp64dPreservedRegs, sT4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hsT4Eq, ite_eq_left hlt]; exact hPresT3 r hr
    obtain ⟨evsTail, ms, f, hRunTail, hLen, hRet0, hRet, hUnch, hHold, hSpTail, hAccTail, hRds, hWrs, hCls⟩ :=
      tail3_exec e m0 a mT4 sT4 hText hAgreeT4 hBoardT4 hDataT4 hLoadT4 hRamT4 hMemsT4 hPcT4
        hA2T4 hA6T4 hR2T4 hR1T4 hPrT4 hOAlign hOFits hRaEven hApart hWritePerm hCanReadWin
    have hWalk : SailWalk e.canRead mT sT ms f
        ([⟨sT.pc, sT.reg 2, accessesOf sT insT0, none⟩,
          ⟨sT1.pc, sT1.reg 2, accessesOf sT1 insT1, none⟩,
          ⟨sT2.pc, sT2.reg 2, accessesOf sT2 insT2, none⟩,
          ⟨sT3.pc, sT3.reg 2, accessesOf sT3 insT3, none⟩] ++ evsTail) :=
      .step rfl hStepT0 rfl hAgreeT1 hRamT1s
        (.step rfl hStepT1 rfl hAgreeT2 hRamT2s
          (.step rfl hStepT2 rfl hAgreeT3 hRamT3s
            (.step rfl hStepT3 rfl hAgreeT4 hRamT4s hRunTail)))
    refine ⟨_, ms, f, hWalk, Or.inl (by simp [hLen]), hRet0, hRet, hUnch, hHold, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hmem
      · rw [hTR2]; simp
      · rw [hR2T1]; simp
      · rw [hR2T2]; simp
      · rw [hR2T3]; simp
      · exact hSpTail ev hmem
    · intro ev hev acc hacc q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hmem
      · simp only [accessesOf, insT0, List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hTA1, addr_add_nat]
        exact Or.inr (Or.inr (addr_within_sub hVFits (aoff := 96) (k := 8) (by omega) hj))
      · simp only [accessesOf, insT1, List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hA1T1, addr_add_nat]
        exact Or.inr (Or.inr (addr_within_sub hVFits (aoff := 104) (k := 8) (by omega) hj))
      · simp [accessesOf, insT2] at hacc
      · simp [accessesOf, insT3] at hacc
      · exact hAccTail ev hmem acc hacc q hq
    · have hRdsPrefix : dataBytes e false
          [⟨sT.pc, sT.reg 2, accessesOf sT insT0, none⟩,
           ⟨sT1.pc, sT1.reg 2, accessesOf sT1 insT1, none⟩,
           ⟨sT2.pc, sT2.reg 2, accessesOf sT2 insT2, none⟩,
           ⟨sT3.pc, sT3.reg 2, accessesOf sT3 insT3, none⟩] =
          (([addr (a.validator + 96), addr (a.validator + 104)].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              fun q => !decide (stack e q) && !decide (image e q)) := by
        simp only [dataBytes, accessesOf, insT0, insT1, insT2, insT3,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hTA1, hA1T1, show addr a.validator + 96#64 = addr (a.validator + 96) from addr_add_nat _ 96,
          show addr a.validator + 104#64 = addr (a.validator + 104) from addr_add_nat _ 104]
        rfl
      have hRdsCat : ∀ l1 l2, dataBytes e false (l1 ++ l2) = dataBytes e false l1 ++ dataBytes e false l2 := by
        intro l1 l2; simp [dataBytes, List.flatMap_append, List.filter_append]
      have hRds' : dataBytes e false evsTail = [] := hRds
      change dataBytes e false (_ ++ evsTail) = _
      rw [hRdsCat, hRdsPrefix, hRds', List.append_nil]
    · simpa [project, dataBytes, List.flatMap_append, List.filter_append, accessesOf,
        insT0, insT1, insT2, insT3] using hWrs
    · simpa [project, calls] using hCls
    · simp [hLen, p, hLtEq.mp hlt]
  · have hLe : u64At m0 (a.validator + 96) ≤ u64At m0 (a.state + finalizedEpochOffset p) := by
      have := mt hLtEq.mpr hlt; omega
    have hPcT4 : sT4.pc = e.base + BitVec.ofNat 64 (tailOff p + 10) := by
      simp only [hsT4Eq, cpuAdvance, ite_eq_right hlt, hPcT3]
      exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 6) 4 hInRange (by omega)
    have hA2T4 : sT4.reg 12 = addr a.out := by rw [hsT4Eq, ite_eq_right hlt]; exact hA2T3
    have hR1T4 : sT4.reg 1 = e.cpu.reg 1 := by rw [hsT4Eq, ite_eq_right hlt]; exact hR1T3
    have hR2T4 : sT4.reg 2 = e.cpu.reg 2 := by rw [hsT4Eq, ite_eq_right hlt]; exact hR2T3
    have hPrT4 : ∀ r ∈ lp64dPreservedRegs, sT4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr; rw [hsT4Eq, ite_eq_right hlt]; exact hPresT3 r hr
    -- T4 (tailOff + 10): c.addi a5, 1 -> 0x0785#16
    let insT4 : instruction := .Make_instruction_C (.C_ADDI (1#6, .Regidx 15#5))
    let expT4 : instruction := .Make_instruction_I (.ITYPE ((1#6).signExtend 12, .Regidx 15#5, .Regidx 15#5, .ADDI))
    have hExpT4 : (executeSupported insT4).run (setNextPC mT4 (sT4.pc + 2#64)) =
        .ok (.ExecuteAs expT4) (setNextPC mT4 (sT4.pc + 2#64)) := rfl
    have hExecT4 : (executeSupported expT4).run (setNextPC mT4 (sT4.pc + 2#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC mT4 (sT4.pc + 2#64)) 15 (sT4.reg 15 + 1#64)) := by
      simpa [expT4, show ((1#6 : BitVec 6).signExtend 12).signExtend 64 = 1#64 from rfl] using
        exec_ITYPE (setNextPC mT4 (sT4.pc + 2#64)) sT4 (hAgreeT4.next _) ((1#6).signExtend 12) 15 15 .ADDI
    let sT5 := cpuStep sT4 insT4
    have hsT5Eq : sT5 = cpuPut (cpuAdvance sT4 2) 15 (sT4.reg 15 + 1#64) := rfl
    obtain ⟨mT5, hStepT4, hAgreeT5, hMemT4m2, hMemT4s, hSysT5, hPcT4s, hA5T5, hOtherT5⟩ :=
      step_rvc_expanded mT4 sT4 e.base p (tailOff p + 10) 0x0785#16 insT4 expT4 15 (by decide) (sT4.reg 15 + 1#64)
        hAgreeT4 hBoardT4 hLoadT4 hPcT4 (by omega) (by omega) (fun _ => by omega) (tw_10 p) (by decide)
        (dec_c_addi_a5 mT4 hBoardT4.bare) hExpT4 hExecT4
    have hBoardT5 : SailBoard e.base (fetchTextBytes p) mT5 := board_of_sys hBoardT4 hSysT5 hMemT4m2
    have hDataT5 : ScalarDataBoard e.base (fetchTextBytes p) mT5 := scalarDataBoard_of_sys hDataT4 hSysT5
    have hLoadT5 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mT5 := fun i hi => by rw [hMemT4m2]; exact hLoadT4 i hi
    have hRamT5 : RAMAgrees e.canRead m0 mT5 := hRamT4.of_mem_eq hMemT4m2
    have hPcT5 : sT5.pc = e.base + BitVec.ofNat 64 (tailOff p + 12) := by
      rw [hsT5Eq, hPcT4s, hPcT4]; exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 10) 2 hInRange (by omega)
    have hMemsT5 : ∀ q, sT5.mem q = m0 q := fun q => by rw [hsT5Eq, hMemT4s, hMemsT4 q]
    have hRamT5s : RAMAgrees e.canRead sT5.mem mT5 := fun q hq => by rw [hMemsT5 q]; exact hRamT5 q hq
    have hA2T5 : sT5.reg 12 = addr a.out := by rw [hsT5Eq, hOtherT5 _ (by decide)]; exact hA2T4
    have hR1T5 : sT5.reg 1 = e.cpu.reg 1 := by rw [hsT5Eq, hOtherT5 _ (by decide)]; exact hR1T4
    have hR2T5 : sT5.reg 2 = e.cpu.reg 2 := by rw [hsT5Eq, hOtherT5 _ (by decide)]; exact hR2T4
    have hPresT5 : ∀ r ∈ lp64dPreservedRegs, sT5.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne : BitVec.ofNat 5 r ≠ 15#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsT5Eq, hOtherT5 _ hne]; exact hPrT4 r hr
    -- T5 (tailOff + 12): sltiu a6, a5, 1 -> 0x0017b813#32
    let insT5 : instruction := .Make_instruction_I (.ITYPE (1#12, .Regidx 15#5, .Regidx 16#5, .SLTIU))
    let sltVal : Addr := if (sT5.reg 15).toNat < ((1#12 : BitVec 12).signExtend 64).toNat then 1#64 else 0#64
    have hExecT5 : (executeSupported insT5).run (setNextPC mT5 (sT5.pc + 4#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC mT5 (sT5.pc + 4#64)) 16 sltVal) := by
      simpa [insT5, sltVal] using exec_ITYPE (setNextPC mT5 (sT5.pc + 4#64)) sT5 (hAgreeT5.next _)
        1#12 15 16 .SLTIU
    let sT6 := cpuStep sT5 insT5
    have hsT6Eq : sT6 = cpuPut (cpuAdvance sT5 4) 16 sltVal := rfl
    obtain ⟨mT6, hStepT5, hAgreeT6, hMemT5m, hMemT5s, hSysT6, hPcT5s, hA6T6, hOtherT6⟩ :=
      step_base_reg mT5 sT5 e.base p (tailOff p + 12) 0x0017b813#32 insT5 16 (by decide) sltVal
        hAgreeT5 hBoardT5 hLoadT5 hPcT5 (by omega) (by omega) (tw_12 p) (by cases hp : a.preset <;> simp [p, hp] <;> decide)
        (dec_sltiu mT5 hBoardT5.bare) hExecT5
    have hBoardT6 : SailBoard e.base (fetchTextBytes p) mT6 := board_of_sys hBoardT5 hSysT6 hMemT5m
    have hDataT6 : ScalarDataBoard e.base (fetchTextBytes p) mT6 := scalarDataBoard_of_sys hDataT5 hSysT6
    have hLoadT6 : CodeLoaded e.base (fetchTextBytes p) (linkedByte p) mT6 := fun i hi => by rw [hMemT5m]; exact hLoadT5 i hi
    have hRamT6 : RAMAgrees e.canRead m0 mT6 := hRamT5.of_mem_eq hMemT5m
    have hPcT6 : sT6.pc = e.base + BitVec.ofNat 64 (tailOff p + 16) := by
      rw [hsT6Eq, hPcT5s, hPcT5]; exact pc_add_eq e.base (fetchTextBytes p) (tailOff p + 12) 4 hInRange (by omega)
    have hMemsT6 : ∀ q, sT6.mem q = m0 q := fun q => by rw [hsT6Eq, hMemT5s, hMemsT5 q]
    have hRamT6s : RAMAgrees e.canRead sT6.mem mT6 := fun q hq => by rw [hMemsT6 q]; exact hRamT6 q hq
    have hA2T6 : sT6.reg 12 = addr a.out := by rw [hsT6Eq, hOtherT6 _ (by decide)]; exact hA2T5
    have hR1T6 : sT6.reg 1 = e.cpu.reg 1 := by rw [hsT6Eq, hOtherT6 _ (by decide)]; exact hR1T5
    have hR2T6 : sT6.reg 2 = e.cpu.reg 2 := by rw [hsT6Eq, hOtherT6 _ (by decide)]; exact hR2T5
    have hPresT6 : ∀ r ∈ lp64dPreservedRegs, sT6.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne : BitVec.ofNat 5 r ≠ 16#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsT6Eq, hOtherT6 _ hne]; exact hPresT5 r hr
    have hSltEq : sltVal = (if eligibleBool m0 a then 1#64 else 0#64) := by
      have hReg15 : sT4.reg 15 = BitVec.ofNat 64 (u64At m0 (a.validator + 104)) := by
        apply BitVec.eq_of_toNat_eq
        have hs15 : sT4.reg 15 = sT2.reg 15 := by
          rw [hsT4Eq, ite_eq_right hlt]; change sT3.reg 15 = sT2.reg 15; exact hA5T3
        rw [hs15, hA5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m0 _)]
      have hS5Eq : sT5.reg 15 = BitVec.ofNat 64 (u64At m0 (a.validator + 104)) + 1#64 := by
        rw [hsT5Eq, hA5T5, hReg15]
      have hCond := u64_add_one_lt_one (u64At m0 (a.validator + 104)) (u64At_lt m0 _)
      rw [← hS5Eq] at hCond
      have hOne : ((1#12 : BitVec 12).signExtend 64).toNat = 1 := rfl
      have hCond' : (sT5.reg 15).toNat < 1 ↔ u64At m0 (a.validator + 104) = 18446744073709551615 := by
        simpa [hOne] using hCond
      rw [eligibleBool_eq_branch, ite_eq_left hLe]
      dsimp only [sltVal]; rw [hOne]
      by_cases hfar : u64At m0 (a.validator + 104) = 18446744073709551615
      · rw [ite_eq_left (hCond'.mpr hfar)]; simp [hfar]
      · have hNot : ¬(sT5.reg 15).toNat < 1 := mt hCond'.mp hfar
        rw [ite_eq_right hNot]; simp [hfar]
    have hA6Eq : sT6.reg 16 = (if eligibleBool m0 a then 1#64 else 0#64) := by
      rw [hsT6Eq]; simpa [hSltEq] using hA6T6
    obtain ⟨evsTail, ms, f, hRunTail, hLen, hRet0, hRet, hUnch, hHold, hSpTail, hAccTail, hRds, hWrs, hCls⟩ :=
      tail3_exec e m0 a mT6 sT6 hText hAgreeT6 hBoardT6 hDataT6 hLoadT6 hRamT6 hMemsT6 hPcT6
        hA2T6 hA6Eq hR2T6 hR1T6 hPresT6 hOAlign hOFits hRaEven hApart hWritePerm hCanReadWin
    have hWalk : SailWalk e.canRead mT sT ms f
        ([⟨sT.pc, sT.reg 2, accessesOf sT insT0, none⟩,
          ⟨sT1.pc, sT1.reg 2, accessesOf sT1 insT1, none⟩,
          ⟨sT2.pc, sT2.reg 2, accessesOf sT2 insT2, none⟩,
          ⟨sT3.pc, sT3.reg 2, accessesOf sT3 insT3, none⟩,
          ⟨sT4.pc, sT4.reg 2, accessesOf sT4 insT4, none⟩,
          ⟨sT5.pc, sT5.reg 2, accessesOf sT5 insT5, none⟩] ++ evsTail) :=
      .step rfl hStepT0 rfl hAgreeT1 hRamT1s
        (.step rfl hStepT1 rfl hAgreeT2 hRamT2s
          (.step rfl hStepT2 rfl hAgreeT3 hRamT3s
            (.step rfl hStepT3 rfl hAgreeT4 hRamT4s
              (.step rfl hStepT4 rfl hAgreeT5 hRamT5s
                (.step rfl hStepT5 rfl hAgreeT6 hRamT6s hRunTail)))))
    refine ⟨_, ms, f, hWalk, Or.inr (by simp [hLen]), hRet0, hRet, hUnch, hHold, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ev hev
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hmem
      · rw [hTR2]; simp
      · rw [hR2T1]; simp
      · rw [hR2T2]; simp
      · rw [hR2T3]; simp
      · rw [hR2T4]; simp
      · rw [hR2T5]; simp
      · exact hSpTail ev hmem
    · intro ev hev acc hacc q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl | rfl | rfl) | hmem
      · simp only [accessesOf, insT0, List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hTA1, addr_add_nat]
        exact Or.inr (Or.inr (addr_within_sub hVFits (aoff := 96) (k := 8) (by omega) hj))
      · simp only [accessesOf, insT1, List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hA1T1, addr_add_nat]
        exact Or.inr (Or.inr (addr_within_sub hVFits (aoff := 104) (k := 8) (by omega) hj))
      · simp [accessesOf, insT2] at hacc
      · simp [accessesOf, insT3] at hacc
      · simp [accessesOf, insT4] at hacc
      · simp [accessesOf, insT5] at hacc
      · exact hAccTail ev hmem acc hacc q hq
    · have hRdsPrefix : dataBytes e false
          [⟨sT.pc, sT.reg 2, accessesOf sT insT0, none⟩,
           ⟨sT1.pc, sT1.reg 2, accessesOf sT1 insT1, none⟩,
           ⟨sT2.pc, sT2.reg 2, accessesOf sT2 insT2, none⟩,
           ⟨sT3.pc, sT3.reg 2, accessesOf sT3 insT3, none⟩,
           ⟨sT4.pc, sT4.reg 2, accessesOf sT4 insT4, none⟩,
           ⟨sT5.pc, sT5.reg 2, accessesOf sT5 insT5, none⟩] =
          (([addr (a.validator + 96), addr (a.validator + 104)].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              fun q => !decide (stack e q) && !decide (image e q)) := by
        simp only [dataBytes, accessesOf, insT0, insT1, insT2, insT3, insT4, insT5,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hTA1, hA1T1, show addr a.validator + 96#64 = addr (a.validator + 96) from addr_add_nat _ 96,
          show addr a.validator + 104#64 = addr (a.validator + 104) from addr_add_nat _ 104]
        rfl
      have hRdsCat : ∀ l1 l2, dataBytes e false (l1 ++ l2) = dataBytes e false l1 ++ dataBytes e false l2 := by
        intro l1 l2; simp [dataBytes, List.flatMap_append, List.filter_append]
      have hRds' : dataBytes e false evsTail = [] := hRds
      change dataBytes e false (_ ++ evsTail) = _
      rw [hRdsCat, hRdsPrefix, hRds', List.append_nil]
    · simpa [project, dataBytes, List.flatMap_append, List.filter_append, accessesOf,
        insT0, insT1, insT2, insT3, insT4, insT5] using hWrs
    · simpa [project, calls] using hCls
    · have hNotLt : ¬u64At m0 (a.state + finalizedEpochOffset p) < u64At m0 (a.validator + 96) :=
        fun h => hlt (hLtEq.mpr h)
      simp [hLen, p, hNotLt]

/-! ## Main Preset-Split Execution Summary -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem exec_summary (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs ms f, SailWalk e.canRead e.sail e.cpu ms f evs ∧
      evs.length ≤ 13 ∧
      (f.reg 10).toNat = 0 ∧
      Returned e ⟨ms, f⟩ ∧
      (∀ p, ¬spec.writable m a p → f.mem p = m p) ∧
      HoldsU64 f.mem a.out (if eligibleBool m a then 1 else 0) ∧
      stackUse e evs ≤ e.bound ∧
      (∀ ev ∈ evs, ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      (project e f evs).reads =
        (([addr (a.state + finalizedEpochOffset a.preset),
           addr (a.validator + 96), addr (a.validator + 104)].flatMap
          fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
            fun q => !decide (stack e q) && !decide (image e q)) ∧
      (project e f evs).writes =
        (((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          fun q => !decide (stack e q) && !decide (image e q)) ∧
      (project e f evs).calls = [] ∧
      evs.length =
        (if u64At m (a.state + finalizedEpochOffset a.preset) < u64At m (a.validator + 96) then 11 else 13) := by
  rcases hEnt with ⟨hSAlign, hSFits, hVAlign, hVFits, hOAlign, hOFits, hApartOS, hApartOV⟩
  rcases hImg with ⟨hText, hOff, hBoardEq, hPlacedEq, hViewEq, _, hCanReadWin, _, _⟩
  have hBoard0 : SailBoard e.base (fetchTextBytes a.preset) e.sail := (hBoardEq ▸ hAdm.board).1
  have hData0 : ScalarDataBoard e.base (fetchTextBytes a.preset) e.sail := (hBoardEq ▸ hAdm.board).2
  have hLoad0 : CodeLoaded e.base (fetchTextBytes a.preset) (linkedByte a.preset) e.sail := (hPlacedEq ▸ hAdm.placed).1
  have hAgree0 : RegistersAgree e.sail e.cpu := (hViewEq ▸ hAdm.view).1
  have hRam0 : RAMAgrees e.canRead e.cpu.mem e.sail := (hViewEq ▸ hAdm.view).2
  have hBaseAlign : e.base.toNat % 4 = 0 := hBoard0.baseAligned
  have hInRange : e.base.toNat + fetchTextBytes a.preset ≤ 2 ^ 64 := hBoard0.inRange
  have hMem0 : ∀ q, e.cpu.mem q = m q := hAdm.memory
  have hPc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hA0 : e.cpu.reg 10 = addr a.state := hAdm.argRegs 0 (by simp [argsList])
  have hA1 : e.cpu.reg 11 = addr a.validator := hAdm.argRegs 1 (by simp [argsList])
  have hA2 : e.cpu.reg 12 = addr a.out := hAdm.argRegs 2 (by simp [argsList])
  have hFinRead : ∀ j < 8, spec.readable m a (addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j) :=
    fun j hj => Or.inl (addr_within_sub hSFits (aoff := finalizedEpochOffset a.preset) (k := 8)
      (by cases a.preset <;> simp [finalizedEpochOffset, beaconStateMinBytes]) hj)
  have hSpanFin : canReadSpan e.canRead (addr (a.state + finalizedEpochOffset a.preset)) 8 = true :=
    canReadSpan_of 8 fun j hj => hAdm.readPerm _ (hFinRead j hj)
  have hFinFit : (addr (a.state + finalizedEpochOffset a.preset)).toNat + 8 ≤ 2 ^ 64 := by
    have hLe : a.state + finalizedEpochOffset a.preset + 8 ≤ 2 ^ 64 := by
      unfold Fits at hSFits
      cases hPre : a.preset <;> simp [finalizedEpochOffset, beaconStateMinBytes, hPre] at hSFits ⊢ <;> omega
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hWinFin := window_of_perm hFinFit hCanReadWin fun j hj => hAdm.readPerm _ (hFinRead j hj)
  have hAlFin : (addr (a.state + finalizedEpochOffset a.preset)).toNat % 8 = 0 := by
    have hLt : a.state + finalizedEpochOffset a.preset < 2 ^ 64 := by
      unfold Fits at hSFits
      cases hPre : a.preset <;> simp [finalizedEpochOffset, beaconStateMinBytes, hPre] at hSFits ⊢ <;> omega
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    cases a.preset <;> simp [finalizedEpochOffset] <;> omega
  have hApart : ∀ q, spec.writable m a q → ¬image e q := hAdm.dataApart
  cases hPre : a.preset
  · -- `.mainnet` prefix (offsets `0, 4, 8, 10` -> tail at `14`)
    have hBoard0' : SailBoard e.base (fetchTextBytes .mainnet) e.sail := hPre ▸ hBoard0
    have hData0' : ScalarDataBoard e.base (fetchTextBytes .mainnet) e.sail := hPre ▸ hData0
    have hLoad0' : CodeLoaded e.base (fetchTextBytes .mainnet) (linkedByte .mainnet) e.sail := hPre ▸ hLoad0
    have hInRange' : e.base.toNat + fetchTextBytes .mainnet ≤ 2 ^ 64 := hPre ▸ hInRange
    -- Step 0 (0): lui a7, 0x290 -> 0x002908b7#32
    let ins0 : instruction := .Make_instruction_U (.UTYPE (0x290#20, .Regidx 17#5, .LUI))
    have hExec0 : (executeSupported ins0).run (setNextPC e.sail (e.cpu.pc + 4#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC e.sail (e.cpu.pc + 4#64)) 17 0x290000#64) := by
      simpa [ins0, show ((0x290#20 +++ 0#12 : BitVec 32).signExtend 64) = 0x290000#64 from rfl] using
        exec_UTYPE_LUI (setNextPC e.sail (e.cpu.pc + 4#64)) 0x290#20 17
    let s1 := cpuStep e.cpu ins0
    have hs1Eq : s1 = cpuPut (cpuAdvance e.cpu 4) 17 0x290000#64 := rfl
    obtain ⟨m1, hStep0, hAg1, hMem0m, hMem0s, hSys1, hPc0s, hA7_1, hOther1⟩ :=
      step_base_reg e.sail e.cpu e.base .mainnet 0 0x002908b7#32 ins0 17 (by decide) 0x290000#64
        hAgree0 hBoard0' hLoad0' hPc0 (by decide) (by decide) mw_00 (by decide)
        (dec_lui_290 e.sail hBoard0'.bare) hExec0
    have hBo1 : SailBoard e.base (fetchTextBytes .mainnet) m1 := board_of_sys hBoard0' hSys1 hMem0m
    have hDa1 : ScalarDataBoard e.base (fetchTextBytes .mainnet) m1 := scalarDataBoard_of_sys hData0' hSys1
    have hLo1 : CodeLoaded e.base (fetchTextBytes .mainnet) (linkedByte .mainnet) m1 := fun i hi => by rw [hMem0m]; exact hLoad0' i hi
    have hRa1 : RAMAgrees e.canRead m m1 := fun q hq => by rw [← hMem0 q]; exact (hRam0.of_mem_eq hMem0m) q hq
    have hRa1s : RAMAgrees e.canRead s1.mem m1 := fun q hq => by rw [hs1Eq, hMem0s, hMem0 q]; exact hRa1 q hq
    have hPc1 : s1.pc = e.base + BitVec.ofNat 64 4 := by
      rw [hs1Eq, hPc0s, hPc0]; exact pc_add_eq e.base (fetchTextBytes .mainnet) 0 4 hInRange' (by decide)
    -- Step 1 (4): addi a7, a7, 0x1c0 -> 0x1c088893#32
    let ins1 : instruction := .Make_instruction_I (.ITYPE (0x1c0#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
    have hExec1 : (executeSupported ins1).run (setNextPC m1 (s1.pc + 4#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m1 (s1.pc + 4#64)) 17 0x2901c0#64) := by
      have hEx := exec_ITYPE (setNextPC m1 (s1.pc + 4#64)) s1 (hAg1.next _) 0x1c0#12 17 17 .ADDI
      rw [hs1Eq, hA7_1] at hEx
      exact hEx
    let s2 := cpuStep s1 ins1
    have hs2Eq : s2 = cpuPut (cpuAdvance s1 4) 17 0x2901c0#64 := by
      change cpuPut (cpuAdvance s1 4) 17 (s1.reg 17 + (0x1c0#12 : BitVec 12).signExtend 64) = _
      rw [hs1Eq, hA7_1]; rfl
    obtain ⟨m2, hStep1, hAg2, hMem1m, hMem1s, hSys2, hPc1s, hA7_2, hOther2⟩ :=
      step_base_reg m1 s1 e.base .mainnet 4 0x1c088893#32 ins1 17 (by decide) 0x2901c0#64
        hAg1 hBo1 hLo1 hPc1 (by decide) (by decide) mw_04 (by decide) (dec_addi_1c0 m1 hBo1.bare) hExec1
    have hAg2' : RegistersAgree m2 s2 := hs2Eq ▸ hAg2
    have hBo2 : SailBoard e.base (fetchTextBytes .mainnet) m2 := board_of_sys hBo1 hSys2 hMem1m
    have hDa2 : ScalarDataBoard e.base (fetchTextBytes .mainnet) m2 := scalarDataBoard_of_sys hDa1 hSys2
    have hLo2 : CodeLoaded e.base (fetchTextBytes .mainnet) (linkedByte .mainnet) m2 := fun i hi => by rw [hMem1m]; exact hLo1 i hi
    have hRa2 : RAMAgrees e.canRead m m2 := hRa1.of_mem_eq hMem1m
    have hRa2s : RAMAgrees e.canRead s2.mem m2 := fun q hq => by rw [hs2Eq, hMem1s, hs1Eq, hMem0s, hMem0 q]; exact hRa2 q hq
    have hPc2 : s2.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs2Eq, hPc1s, hPc1]; exact pc_add_eq e.base (fetchTextBytes .mainnet) 4 4 hInRange' (by decide)
    -- Step 2 (8): c.add a7, a0 -> 0x98aa#16
    let ins2 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
    let exp2 : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))
    have hA7_2' : s2.reg 17 = 0x2901c0#64 := by rw [hs2Eq]; exact hA7_2
    have hA0_2 : s2.reg 10 = addr a.state := by
      rw [hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]; exact hA0
    have hExp2 : (executeSupported ins2).run (setNextPC m2 (s2.pc + 2#64)) =
        .ok (.ExecuteAs exp2) (setNextPC m2 (s2.pc + 2#64)) := rfl
    have hAdd2 : s2.reg 17 + s2.reg 10 = addr (a.state + 0x2901c0) := by
      rw [hA7_2', hA0_2, BitVec.add_comm, addr_add_nat]
    have hExec2 : (executeSupported exp2).run (setNextPC m2 (s2.pc + 2#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (s2.pc + 2#64)) 17 (addr (a.state + 0x2901c0))) := by
      have hR := exec_RTYPE (setNextPC m2 (s2.pc + 2#64)) s2 (hAg2'.next _) 10#5 17#5 17#5 .ADD
      change (executeSupported exp2).run (setNextPC m2 (s2.pc + 2#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (s2.pc + 2#64)) 17 (s2.reg 17 + s2.reg 10)) at hR
      rw [hAdd2] at hR; exact hR
    let s3 := cpuStep s2 ins2
    have hs3Eq : s3 = cpuPut (cpuAdvance s2 2) 17 (addr (a.state + 0x2901c0)) := by
      change cpuPut (cpuAdvance s2 2) 17 (s2.reg 17 + s2.reg 10) = _; rw [hAdd2]
    obtain ⟨m3, hStep2, hAg3, hMem2m, hMem2s, hSys3, hPc2s, hA7_3, hOther3⟩ :=
      step_rvc_expanded m2 s2 e.base .mainnet 8 0x98aa#16 ins2 exp2 17 (by decide) (addr (a.state + 0x2901c0))
        hAg2' hBo2 hLo2 hPc2 (by decide) (by decide) (fun _ => by decide) mh_08 (by decide)
        (dec_c_add m2 hBo2.bare) hExp2 hExec2
    have hAg3' : RegistersAgree m3 s3 := hs3Eq ▸ hAg3
    have hBo3 : SailBoard e.base (fetchTextBytes .mainnet) m3 := board_of_sys hBo2 hSys3 hMem2m
    have hDa3 : ScalarDataBoard e.base (fetchTextBytes .mainnet) m3 := scalarDataBoard_of_sys hDa2 hSys3
    have hLo3 : CodeLoaded e.base (fetchTextBytes .mainnet) (linkedByte .mainnet) m3 := fun i hi => by rw [hMem2m]; exact hLo2 i hi
    have hRa3 : RAMAgrees e.canRead m m3 := hRa2.of_mem_eq hMem2m
    have hMems3 : ∀ q, s3.mem q = m q := fun q => by
      rw [hs3Eq, hMem2s, hs2Eq, hMem1s, hs1Eq, hMem0s, hMem0 q]
    have hRa3s : RAMAgrees e.canRead s3.mem m3 := fun q hq => by rw [hMems3 q]; exact hRa3 q hq
    have hPc3 : s3.pc = e.base + BitVec.ofNat 64 10 := by
      rw [hs3Eq, hPc2s, hPc2]; exact pc_add_eq e.base (fetchTextBytes .mainnet) 8 2 hInRange' (by decide)
    -- Step 3 (10): ld a3, 0(a7) -> 0x0008b683#32
    let ins3 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))
    let loadAddr := addr (a.state + 0x2901c0)
    have hLoadAddrEq : loadAddr = addr (a.state + finalizedEpochOffset a.preset) := by
      simp [loadAddr, hPre, finalizedEpochOffset]
    have hA7_3' : s3.reg 17 = loadAddr := by rw [hs3Eq]; exact hA7_3
    have ha3 : s3.reg 17 + (0#12 : BitVec 12).signExtend 64 = loadAddr := by
      rw [hA7_3', show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hSpanFin' : canReadSpan e.canRead loadAddr 8 = true := hLoadAddrEq ▸ hSpanFin
    have hWinFin' : 0x80000000 ≤ loadAddr.toNat ∧ loadAddr.toNat + 8 ≤ 0x90000000 := hLoadAddrEq ▸ hWinFin
    have hAlFin' : loadAddr.toNat % 8 = 0 := hLoadAddrEq ▸ hAlFin
    have hRa3sn : RAMAgrees e.canRead s3.mem (setNextPC m3 (s3.pc + 4#64)) :=
      fun q hq => by simp only [setNextPC]; exact hRa3s q hq
    have hData3 := hDa3.dataPerm (setNextPC m3 (s3.pc + 4#64)) (SystemRegistersAgree.setNextPC m3 _)
      loadAddr (.Load .Data) (Or.inl rfl) hAlFin' hWinFin'.1 hWinFin'.2
    have hExec3 : (executeSupported ins3).run (setNextPC m3 (s3.pc + 4#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m3 (s3.pc + 4#64)) 13 (read64Mem s3.mem loadAddr)) := by
      have hL := execute_LOAD8_RAM (setNextPC m3 (s3.pc + 4#64)) s3 17 13 0#12
        (bare_of_sys hBo3.bare (SystemRegistersAgree.setNextPC m3 _)) (hAg3'.next _) hRa3sn
        (by rw [ha3]; exact hAlFin') (by rw [ha3]; exact hData3.1) (by rw [ha3]; exact hData3.2.1)
        (by rw [ha3]; exact hSpanFin')
      rw [ha3] at hL
      simpa [ins3, executeSupported, executeScalar] using hL
    let s4 := cpuStep s3 ins3
    have hs4Eq : s4 = cpuPut (cpuAdvance s3 4) 13 (read64Mem s3.mem loadAddr) := by
      change cpuPut (cpuAdvance s3 4) 13 (read64Mem s3.mem (s3.reg 17 + (0#12 : BitVec 12).signExtend 64)) = _
      rw [ha3]
    obtain ⟨m4, hStep3, hAg4, hMem3m, hMem3s, hSys4, hPc3s, hA3_4, hOther4⟩ :=
      step_base_reg m3 s3 e.base .mainnet 10 0x0008b683#32 ins3 13 (by decide) (read64Mem s3.mem loadAddr)
        hAg3' hBo3 hLo3 hPc3 (by decide) (by decide) mw_0a (by decide) (dec_ld_a3 m3 hBo3.bare) hExec3
    have hAg4' : RegistersAgree m4 s4 := hs4Eq ▸ hAg4
    have hBo4 : SailBoard e.base (fetchTextBytes a.preset) m4 := hPre.symm ▸ board_of_sys hBo3 hSys4 hMem3m
    have hDa4 : ScalarDataBoard e.base (fetchTextBytes a.preset) m4 := hPre.symm ▸ scalarDataBoard_of_sys hDa3 hSys4
    have hLo4 : CodeLoaded e.base (fetchTextBytes a.preset) (linkedByte a.preset) m4 :=
      hPre.symm ▸ fun i hi => by rw [hMem3m]; exact hLo3 i hi
    have hRa4 : RAMAgrees e.canRead m m4 := hRa3.of_mem_eq hMem3m
    have hMems4 : ∀ q, s4.mem q = m q := fun q => by rw [hs4Eq, hMem3s, hMems3 q]
    have hRa4s : RAMAgrees e.canRead s4.mem m4 := fun q hq => by rw [hMems4 q]; exact hRa4 q hq
    have hPc4 : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs4Eq, hPc3s, hPc3, hPre]; simpa [tailOff] using pc_add_eq e.base (fetchTextBytes .mainnet) 10 4 hInRange' (by decide)
    have hA1_4 : s4.reg 11 = addr a.validator := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
      exact hA1
    have hA2_4 : s4.reg 12 = addr a.out := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
      exact hA2
    have hR1_4 : s4.reg 1 = e.cpu.reg 1 := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
    have hR2_4 : s4.reg 2 = e.cpu.reg 2 := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
    have hPr_4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne17 : BitVec.ofNat 5 r ≠ 17#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4Eq, hOther4 _ hne13, hs3Eq, hOther3 _ hne17, hs2Eq, hOther2 _ hne17, hs1Eq, hOther1 _ hne17]
    have hA3Val : (s4.reg 13).toNat = u64At m (a.state + finalizedEpochOffset a.preset) := by
      rw [hs4Eq, hA3_4, show read64Mem s3.mem loadAddr = read64Mem m (addr (a.state + finalizedEpochOffset a.preset)) by
        rw [hLoadAddrEq]; simp [read64Mem, hMems3]]
      exact read64Mem_toNat_eq m (a.state + finalizedEpochOffset a.preset)
    obtain ⟨evsTail, ms, f, hWalkTail, hLenTail, hRet0, hRet, hUnch, hHold, hSpTail, hAccTail, hRdsTail, hWrsTail, hClsTail, hStepsTail⟩ :=
      tail_exec e m a m4 s4 hText hAg4' hBo4 hDa4 hLo4 hRa4 hMems4 hPc4 hA1_4 hA2_4 hA3Val hR2_4 hR1_4 hPr_4
        hVAlign hVFits hOAlign hOFits hAdm.raEven hApart hAdm.readPerm hAdm.writePerm hCanReadWin
    have hWalk : SailWalk e.canRead e.sail e.cpu ms f
        ([⟨e.cpu.pc, e.cpu.reg 2, accessesOf e.cpu ins0, none⟩,
          ⟨s1.pc, s1.reg 2, accessesOf s1 ins1, none⟩,
          ⟨s2.pc, s2.reg 2, accessesOf s2 ins2, none⟩,
          ⟨s3.pc, s3.reg 2, accessesOf s3 ins3, none⟩] ++ evsTail) :=
      .step rfl hStep0 rfl hAg1 hRa1s
        (.step rfl hStep1 rfl hAg2' hRa2s
          (.step rfl hStep2 rfl hAg3' hRa3s
            (.step rfl hStep3 rfl hAg4' hRa4s hWalkTail)))
    have hR1_1 : s1.reg 2 = e.cpu.reg 2 := by rw [hs1Eq]; exact hOther1 _ (by decide)
    have hR1_2 : s2.reg 2 = e.cpu.reg 2 := by rw [hs2Eq, hOther2 _ (by decide), hR1_1]
    have hR1_3 : s3.reg 2 = e.cpu.reg 2 := by rw [hs3Eq, hOther3 _ (by decide), hR1_2]
    refine ⟨_, ms, f, hWalk, by rcases hLenTail with h | h <;> simp [h], hRet0, hRet, hUnch, hHold, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hAll : ∀ ev ∈ ([⟨e.cpu.pc, e.cpu.reg 2, accessesOf e.cpu ins0, none⟩,
            ⟨s1.pc, s1.reg 2, accessesOf s1 ins1, none⟩,
            ⟨s2.pc, s2.reg 2, accessesOf s2 ins2, none⟩,
            ⟨s3.pc, s3.reg 2, accessesOf s3 ins3, none⟩] ++ evsTail),
          (e.cpu.reg 2 - ev.sp).toNat = 0 := by
        intro ev hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl) | hmem
        · simp
        · rw [hR1_1]; simp
        · rw [hR1_2]; simp
        · rw [hR1_3]; simp
        · exact hSpTail ev hmem
      exact stackUse_le_of_all e _ e.bound (fun ev hev => by rw [hAll ev hev]; omega)
    · intro ev hev acc hacc q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hmem
      · simp [accessesOf, ins0] at hacc
      · simp [accessesOf, ins1] at hacc
      · simp [accessesOf, ins2] at hacc
      · simp only [accessesOf, ins3, List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hA7_3', hLoadAddrEq]
        exact Or.inr (hFinRead j hj)
      · exact hAccTail ev hmem acc hacc q hq
    · have hRdsPrefix : dataBytes e false
          [⟨e.cpu.pc, e.cpu.reg 2, accessesOf e.cpu ins0, none⟩,
           ⟨s1.pc, s1.reg 2, accessesOf s1 ins1, none⟩,
           ⟨s2.pc, s2.reg 2, accessesOf s2 ins2, none⟩,
           ⟨s3.pc, s3.reg 2, accessesOf s3 ins3, none⟩] =
          (((List.range 8).map fun j => addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j).filter
            fun q => !decide (stack e q) && !decide (image e q)) := by
        simp only [dataBytes, accessesOf, ins0, ins1, ins2, ins3,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hA7_3', hLoadAddrEq]
        rfl
      have hRdsCat : ∀ l1 l2, dataBytes e false (l1 ++ l2) = dataBytes e false l1 ++ dataBytes e false l2 := by
        intro l1 l2; simp [dataBytes, List.flatMap_append, List.filter_append]
      have hRdsTail' : dataBytes e false evsTail =
          (([addr (a.validator + 96), addr (a.validator + 104)].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              fun q => !decide (stack e q) && !decide (image e q)) := hRdsTail
      change dataBytes e false (_ ++ evsTail) = _
      rw [hRdsCat, hRdsPrefix, hRdsTail', hPre]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    · simpa [project, dataBytes, List.flatMap_append, List.filter_append, accessesOf,
        ins0, ins1, ins2, ins3] using hWrsTail
    · simpa [project, calls] using hClsTail
    · rw [List.length_append, hStepsTail, hPre]
      simp only [List.length_cons, List.length_nil]
      split <;> omega
  · -- `.minimal` prefix (offsets `0, 2, 6, 8` -> tail at `12`)
    have hBoard0' : SailBoard e.base (fetchTextBytes .minimal) e.sail := hPre ▸ hBoard0
    have hData0' : ScalarDataBoard e.base (fetchTextBytes .minimal) e.sail := hPre ▸ hData0
    have hLoad0' : CodeLoaded e.base (fetchTextBytes .minimal) (linkedByte .minimal) e.sail := hPre ▸ hLoad0
    have hInRange' : e.base.toNat + fetchTextBytes .minimal ≤ 2 ^ 64 := hPre ▸ hInRange
    -- Step 0 (0): c.lui a7, 2 -> 0x6889#16
    let ins0 : instruction := .Make_instruction_C (.C_LUI (2#6, .Regidx 17#5))
    let exp0 : instruction := .Make_instruction_U (.UTYPE ((2#6).signExtend 20, .Regidx 17#5, .LUI))
    have hExp0 : (executeSupported ins0).run (setNextPC e.sail (e.cpu.pc + 2#64)) =
        .ok (.ExecuteAs exp0) (setNextPC e.sail (e.cpu.pc + 2#64)) := rfl
    have hExec0 : (executeSupported exp0).run (setNextPC e.sail (e.cpu.pc + 2#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC e.sail (e.cpu.pc + 2#64)) 17 0x2000#64) := by
      simpa [exp0, show (((2#6 : BitVec 6).signExtend 20 +++ 0#12 : BitVec 32).signExtend 64) = 0x2000#64 from rfl] using
        exec_UTYPE_LUI (setNextPC e.sail (e.cpu.pc + 2#64)) ((2#6).signExtend 20) 17
    let s1 := cpuStep e.cpu ins0
    have hs1Eq : s1 = cpuPut (cpuAdvance e.cpu 2) 17 0x2000#64 := rfl
    obtain ⟨m1, hStep0, hAg1, hMem0m, hMem0s, hSys1, hPc0s, hA7_1, hOther1⟩ :=
      step_rvc_expanded e.sail e.cpu e.base .minimal 0 0x6889#16 ins0 exp0 17 (by decide) 0x2000#64
        hAgree0 hBoard0' hLoad0' hPc0 (by decide) (by decide) (fun _ => by decide) nw_00 (by decide)
        (dec_c_lui_2 e.sail hBoard0'.bare) hExp0 hExec0
    have hBo1 : SailBoard e.base (fetchTextBytes .minimal) m1 := board_of_sys hBoard0' hSys1 hMem0m
    have hDa1 : ScalarDataBoard e.base (fetchTextBytes .minimal) m1 := scalarDataBoard_of_sys hData0' hSys1
    have hLo1 : CodeLoaded e.base (fetchTextBytes .minimal) (linkedByte .minimal) m1 := fun i hi => by rw [hMem0m]; exact hLoad0' i hi
    have hRa1 : RAMAgrees e.canRead m m1 := fun q hq => by rw [← hMem0 q]; exact (hRam0.of_mem_eq hMem0m) q hq
    have hRa1s : RAMAgrees e.canRead s1.mem m1 := fun q hq => by rw [hs1Eq, hMem0s, hMem0 q]; exact hRa1 q hq
    have hPc1 : s1.pc = e.base + BitVec.ofNat 64 2 := by
      rw [hs1Eq, hPc0s, hPc0]; exact pc_add_eq e.base (fetchTextBytes .minimal) 0 2 hInRange' (by decide)
    -- Step 1 (2): addi a7, a7, -0x440 -> 0xbc088893#32
    let ins1 : instruction := .Make_instruction_I (.ITYPE (0xbc0#12, .Regidx 17#5, .Regidx 17#5, .ADDI))
    have hExec1 : (executeSupported ins1).run (setNextPC m1 (s1.pc + 4#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m1 (s1.pc + 4#64)) 17 0x1bc0#64) := by
      have hEx := exec_ITYPE (setNextPC m1 (s1.pc + 4#64)) s1 (hAg1.next _) 0xbc0#12 17 17 .ADDI
      rw [hs1Eq, hA7_1] at hEx
      exact hEx
    let s2 := cpuStep s1 ins1
    have hs2Eq : s2 = cpuPut (cpuAdvance s1 4) 17 0x1bc0#64 := by
      change cpuPut (cpuAdvance s1 4) 17 (s1.reg 17 + (0xbc0#12 : BitVec 12).signExtend 64) = _
      rw [hs1Eq, hA7_1]; rfl
    obtain ⟨m2, hStep1, hAg2, hMem1m, hMem1s, hSys2, hPc1s, hA7_2, hOther2⟩ :=
      step_base_reg m1 s1 e.base .minimal 2 0xbc088893#32 ins1 17 (by decide) 0x1bc0#64
        hAg1 hBo1 hLo1 hPc1 (by decide) (by decide) nw_02 (by decide) (dec_addi_bc0 m1 hBo1.bare) hExec1
    have hAg2' : RegistersAgree m2 s2 := hs2Eq ▸ hAg2
    have hBo2 : SailBoard e.base (fetchTextBytes .minimal) m2 := board_of_sys hBo1 hSys2 hMem1m
    have hDa2 : ScalarDataBoard e.base (fetchTextBytes .minimal) m2 := scalarDataBoard_of_sys hDa1 hSys2
    have hLo2 : CodeLoaded e.base (fetchTextBytes .minimal) (linkedByte .minimal) m2 := fun i hi => by rw [hMem1m]; exact hLo1 i hi
    have hRa2 : RAMAgrees e.canRead m m2 := hRa1.of_mem_eq hMem1m
    have hRa2s : RAMAgrees e.canRead s2.mem m2 := fun q hq => by rw [hs2Eq, hMem1s, hs1Eq, hMem0s, hMem0 q]; exact hRa2 q hq
    have hPc2 : s2.pc = e.base + BitVec.ofNat 64 6 := by
      rw [hs2Eq, hPc1s, hPc1]; exact pc_add_eq e.base (fetchTextBytes .minimal) 2 4 hInRange' (by decide)
    -- Step 2 (6): c.add a7, a0 -> 0x98aa#16
    let ins2 : instruction := .Make_instruction_C (.C_ADD (.Regidx 17#5, .Regidx 10#5))
    let exp2 : instruction := .Make_instruction_R (.RTYPE (.Regidx 10#5, .Regidx 17#5, .Regidx 17#5, .ADD))
    have hA7_2' : s2.reg 17 = 0x1bc0#64 := by rw [hs2Eq]; exact hA7_2
    have hA0_2 : s2.reg 10 = addr a.state := by
      rw [hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]; exact hA0
    have hExp2 : (executeSupported ins2).run (setNextPC m2 (s2.pc + 2#64)) =
        .ok (.ExecuteAs exp2) (setNextPC m2 (s2.pc + 2#64)) := rfl
    have hAdd2 : s2.reg 17 + s2.reg 10 = addr (a.state + 0x1bc0) := by
      rw [hA7_2', hA0_2, BitVec.add_comm, addr_add_nat]
    have hExec2 : (executeSupported exp2).run (setNextPC m2 (s2.pc + 2#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (s2.pc + 2#64)) 17 (addr (a.state + 0x1bc0))) := by
      have hR := exec_RTYPE (setNextPC m2 (s2.pc + 2#64)) s2 (hAg2'.next _) 10#5 17#5 17#5 .ADD
      change (executeSupported exp2).run (setNextPC m2 (s2.pc + 2#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m2 (s2.pc + 2#64)) 17 (s2.reg 17 + s2.reg 10)) at hR
      rw [hAdd2] at hR; exact hR
    let s3 := cpuStep s2 ins2
    have hs3Eq : s3 = cpuPut (cpuAdvance s2 2) 17 (addr (a.state + 0x1bc0)) := by
      change cpuPut (cpuAdvance s2 2) 17 (s2.reg 17 + s2.reg 10) = _; rw [hAdd2]
    obtain ⟨m3, hStep2, hAg3, hMem2m, hMem2s, hSys3, hPc2s, hA7_3, hOther3⟩ :=
      step_rvc_expanded m2 s2 e.base .minimal 6 0x98aa#16 ins2 exp2 17 (by decide) (addr (a.state + 0x1bc0))
        hAg2' hBo2 hLo2 hPc2 (by decide) (by decide) (fun _ => by decide) nh_06 (by decide)
        (dec_c_add m2 hBo2.bare) hExp2 hExec2
    have hAg3' : RegistersAgree m3 s3 := hs3Eq ▸ hAg3
    have hBo3 : SailBoard e.base (fetchTextBytes .minimal) m3 := board_of_sys hBo2 hSys3 hMem2m
    have hDa3 : ScalarDataBoard e.base (fetchTextBytes .minimal) m3 := scalarDataBoard_of_sys hDa2 hSys3
    have hLo3 : CodeLoaded e.base (fetchTextBytes .minimal) (linkedByte .minimal) m3 := fun i hi => by rw [hMem2m]; exact hLo2 i hi
    have hRa3 : RAMAgrees e.canRead m m3 := hRa2.of_mem_eq hMem2m
    have hMems3 : ∀ q, s3.mem q = m q := fun q => by
      rw [hs3Eq, hMem2s, hs2Eq, hMem1s, hs1Eq, hMem0s, hMem0 q]
    have hRa3s : RAMAgrees e.canRead s3.mem m3 := fun q hq => by rw [hMems3 q]; exact hRa3 q hq
    have hPc3 : s3.pc = e.base + BitVec.ofNat 64 8 := by
      rw [hs3Eq, hPc2s, hPc2]; exact pc_add_eq e.base (fetchTextBytes .minimal) 6 2 hInRange' (by decide)
    -- Step 3 (8): ld a3, 0(a7) -> 0x0008b683#32
    let ins3 : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 17#5, .Regidx 13#5, false, 8))
    let loadAddr := addr (a.state + 0x1bc0)
    have hLoadAddrEq : loadAddr = addr (a.state + finalizedEpochOffset a.preset) := by
      simp [loadAddr, hPre, finalizedEpochOffset]
    have hA7_3' : s3.reg 17 = loadAddr := by rw [hs3Eq]; exact hA7_3
    have ha3 : s3.reg 17 + (0#12 : BitVec 12).signExtend 64 = loadAddr := by
      rw [hA7_3', show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hSpanFin' : canReadSpan e.canRead loadAddr 8 = true := hLoadAddrEq ▸ hSpanFin
    have hWinFin' : 0x80000000 ≤ loadAddr.toNat ∧ loadAddr.toNat + 8 ≤ 0x90000000 := hLoadAddrEq ▸ hWinFin
    have hAlFin' : loadAddr.toNat % 8 = 0 := hLoadAddrEq ▸ hAlFin
    have hRa3sn : RAMAgrees e.canRead s3.mem (setNextPC m3 (s3.pc + 4#64)) :=
      fun q hq => by simp only [setNextPC]; exact hRa3s q hq
    have hData3 := hDa3.dataPerm (setNextPC m3 (s3.pc + 4#64)) (SystemRegistersAgree.setNextPC m3 _)
      loadAddr (.Load .Data) (Or.inl rfl) hAlFin' hWinFin'.1 hWinFin'.2
    have hExec3 : (executeSupported ins3).run (setNextPC m3 (s3.pc + 4#64)) =
        .ok (.Retire_Success ()) (writeGpr (setNextPC m3 (s3.pc + 4#64)) 13 (read64Mem s3.mem loadAddr)) := by
      have hL := execute_LOAD8_RAM (setNextPC m3 (s3.pc + 4#64)) s3 17 13 0#12
        (bare_of_sys hBo3.bare (SystemRegistersAgree.setNextPC m3 _)) (hAg3'.next _) hRa3sn
        (by rw [ha3]; exact hAlFin') (by rw [ha3]; exact hData3.1) (by rw [ha3]; exact hData3.2.1)
        (by rw [ha3]; exact hSpanFin')
      rw [ha3] at hL
      simpa [ins3, executeSupported, executeScalar] using hL
    let s4 := cpuStep s3 ins3
    have hs4Eq : s4 = cpuPut (cpuAdvance s3 4) 13 (read64Mem s3.mem loadAddr) := by
      change cpuPut (cpuAdvance s3 4) 13 (read64Mem s3.mem (s3.reg 17 + (0#12 : BitVec 12).signExtend 64)) = _
      rw [ha3]
    obtain ⟨m4, hStep3, hAg4, hMem3m, hMem3s, hSys4, hPc3s, hA3_4, hOther4⟩ :=
      step_base_reg m3 s3 e.base .minimal 8 0x0008b683#32 ins3 13 (by decide) (read64Mem s3.mem loadAddr)
        hAg3' hBo3 hLo3 hPc3 (by decide) (by decide) nw_08 (by decide) (dec_ld_a3 m3 hBo3.bare) hExec3
    have hAg4' : RegistersAgree m4 s4 := hs4Eq ▸ hAg4
    have hBo4 : SailBoard e.base (fetchTextBytes a.preset) m4 := hPre.symm ▸ board_of_sys hBo3 hSys4 hMem3m
    have hDa4 : ScalarDataBoard e.base (fetchTextBytes a.preset) m4 := hPre.symm ▸ scalarDataBoard_of_sys hDa3 hSys4
    have hLo4 : CodeLoaded e.base (fetchTextBytes a.preset) (linkedByte a.preset) m4 :=
      hPre.symm ▸ fun i hi => by rw [hMem3m]; exact hLo3 i hi
    have hRa4 : RAMAgrees e.canRead m m4 := hRa3.of_mem_eq hMem3m
    have hMems4 : ∀ q, s4.mem q = m q := fun q => by rw [hs4Eq, hMem3s, hMems3 q]
    have hRa4s : RAMAgrees e.canRead s4.mem m4 := fun q hq => by rw [hMems4 q]; exact hRa4 q hq
    have hPc4 : s4.pc = e.base + BitVec.ofNat 64 (tailOff a.preset) := by
      rw [hs4Eq, hPc3s, hPc3, hPre]; simpa [tailOff] using pc_add_eq e.base (fetchTextBytes .minimal) 8 4 hInRange' (by decide)
    have hA1_4 : s4.reg 11 = addr a.validator := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
      exact hA1
    have hA2_4 : s4.reg 12 = addr a.out := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
      exact hA2
    have hR1_4 : s4.reg 1 = e.cpu.reg 1 := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
    have hR2_4 : s4.reg 2 = e.cpu.reg 2 := by
      rw [hs4Eq, hOther4 _ (by decide), hs3Eq, hOther3 _ (by decide), hs2Eq, hOther2 _ (by decide), hs1Eq, hOther1 _ (by decide)]
    have hPr_4 : ∀ r ∈ lp64dPreservedRegs, s4.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
      intro r hr
      have hne17 : BitVec.ofNat 5 r ≠ 17#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne13 : BitVec.ofNat 5 r ≠ 13#5 := by
        simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4Eq, hOther4 _ hne13, hs3Eq, hOther3 _ hne17, hs2Eq, hOther2 _ hne17, hs1Eq, hOther1 _ hne17]
    have hA3Val : (s4.reg 13).toNat = u64At m (a.state + finalizedEpochOffset a.preset) := by
      rw [hs4Eq, hA3_4, show read64Mem s3.mem loadAddr = read64Mem m (addr (a.state + finalizedEpochOffset a.preset)) by
        rw [hLoadAddrEq]; simp [read64Mem, hMems3]]
      exact read64Mem_toNat_eq m (a.state + finalizedEpochOffset a.preset)
    obtain ⟨evsTail, ms, f, hWalkTail, hLenTail, hRet0, hRet, hUnch, hHold, hSpTail, hAccTail, hRdsTail, hWrsTail, hClsTail, hStepsTail⟩ :=
      tail_exec e m a m4 s4 hText hAg4' hBo4 hDa4 hLo4 hRa4 hMems4 hPc4 hA1_4 hA2_4 hA3Val hR2_4 hR1_4 hPr_4
        hVAlign hVFits hOAlign hOFits hAdm.raEven hApart hAdm.readPerm hAdm.writePerm hCanReadWin
    have hWalk : SailWalk e.canRead e.sail e.cpu ms f
        ([⟨e.cpu.pc, e.cpu.reg 2, accessesOf e.cpu ins0, none⟩,
          ⟨s1.pc, s1.reg 2, accessesOf s1 ins1, none⟩,
          ⟨s2.pc, s2.reg 2, accessesOf s2 ins2, none⟩,
          ⟨s3.pc, s3.reg 2, accessesOf s3 ins3, none⟩] ++ evsTail) :=
      .step rfl hStep0 rfl hAg1 hRa1s
        (.step rfl hStep1 rfl hAg2' hRa2s
          (.step rfl hStep2 rfl hAg3' hRa3s
            (.step rfl hStep3 rfl hAg4' hRa4s hWalkTail)))
    have hR1_1 : s1.reg 2 = e.cpu.reg 2 := by rw [hs1Eq]; exact hOther1 _ (by decide)
    have hR1_2 : s2.reg 2 = e.cpu.reg 2 := by rw [hs2Eq, hOther2 _ (by decide), hR1_1]
    have hR1_3 : s3.reg 2 = e.cpu.reg 2 := by rw [hs3Eq, hOther3 _ (by decide), hR1_2]
    refine ⟨_, ms, f, hWalk, by rcases hLenTail with h | h <;> simp [h], hRet0, hRet, hUnch, hHold, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hAll : ∀ ev ∈ ([⟨e.cpu.pc, e.cpu.reg 2, accessesOf e.cpu ins0, none⟩,
            ⟨s1.pc, s1.reg 2, accessesOf s1 ins1, none⟩,
            ⟨s2.pc, s2.reg 2, accessesOf s2 ins2, none⟩,
            ⟨s3.pc, s3.reg 2, accessesOf s3 ins3, none⟩] ++ evsTail),
          (e.cpu.reg 2 - ev.sp).toNat = 0 := by
        intro ev hev
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with (rfl | rfl | rfl | rfl) | hmem
        · simp
        · rw [hR1_1]; simp
        · rw [hR1_2]; simp
        · rw [hR1_3]; simp
        · exact hSpTail ev hmem
      exact stackUse_le_of_all e _ e.bound (fun ev hev => by rw [hAll ev hev]; omega)
    · intro ev hev acc hacc q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with (rfl | rfl | rfl | rfl) | hmem
      · simp [accessesOf, ins0] at hacc
      · simp [accessesOf, ins1] at hacc
      · simp [accessesOf, ins2] at hacc
      · simp only [accessesOf, ins3, List.mem_singleton] at hacc; subst hacc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        rw [hA7_3', hLoadAddrEq]
        exact Or.inr (hFinRead j hj)
      · exact hAccTail ev hmem acc hacc q hq
    · have hRdsPrefix : dataBytes e false
          [⟨e.cpu.pc, e.cpu.reg 2, accessesOf e.cpu ins0, none⟩,
           ⟨s1.pc, s1.reg 2, accessesOf s1 ins1, none⟩,
           ⟨s2.pc, s2.reg 2, accessesOf s2 ins2, none⟩,
           ⟨s3.pc, s3.reg 2, accessesOf s3 ins3, none⟩] =
          (((List.range 8).map fun j => addr (a.state + finalizedEpochOffset a.preset) + BitVec.ofNat 64 j).filter
            fun q => !decide (stack e q) && !decide (image e q)) := by
        simp only [dataBytes, accessesOf, ins0, ins1, ins2, ins3,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hA7_3', hLoadAddrEq]
        rfl
      have hRdsCat : ∀ l1 l2, dataBytes e false (l1 ++ l2) = dataBytes e false l1 ++ dataBytes e false l2 := by
        intro l1 l2; simp [dataBytes, List.flatMap_append, List.filter_append]
      have hRdsTail' : dataBytes e false evsTail =
          (([addr (a.validator + 96), addr (a.validator + 104)].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              fun q => !decide (stack e q) && !decide (image e q)) := hRdsTail
      change dataBytes e false (_ ++ evsTail) = _
      rw [hRdsCat, hRdsPrefix, hRdsTail', hPre]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append]
    · simpa [project, dataBytes, List.flatMap_append, List.filter_append, accessesOf,
        ins0, ins1, ins2, ins3] using hWrsTail
    · simpa [project, calls] using hClsTail
    · rw [List.length_append, hStepsTail, hPre]
      simp only [List.length_cons, List.length_nil]
      split <;> omega

/-! ## `equal`, `publicTrace`, `nonVacuity` -/

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hEnt ⟨hImg, hAdm⟩
  obtain ⟨evs, ms, f, hWalk, hLen, hX10, hRet, hUnch, hHold, hStk, hAcc, _, _, hCls, _⟩ :=
    exec_summary e m a hEnt hImg hAdm
  have hExecEq : e.execRun = SailWalk e.canRead := hImg.2.2.2.2.2.2.2.2
  refine ⟨⟨⟨ms, f⟩, project e f evs, evs, hExecEq.symm ▸ hWalk, rfl⟩, ?_⟩
  rintro f' run' ⟨evs', hWalk', hProj'⟩
  rw [hExecEq] at hWalk'
  obtain ⟨hmEq, hfEq, hevsEq⟩ := SailWalk.unique hWalk hWalk'
  rw [← hfEq, ← hevsEq] at hProj'
  subst hProj'
  have hRet' : Returned e f' := by
    rcases f' with ⟨ms', fc'⟩
    dsimp only at hmEq hfEq
    rw [← hmEq, ← hfEq]
    exact hRet
  refine ⟨⟨⟨hX10, hHold⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet'⟩
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2; cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hW
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hWrite : acc.write = false := by
      have := hAccMem.2; cases hw : acc.write <;> simp_all
    rcases hAccMem.1 with ⟨ev, hev, hax⟩
    have hRes := hAcc ev hev acc hax p hpAcc
    rcases hRes with hS | hR
    · simp only [decide_eq_false_iff_not] at hNotStk; exact absurd hS hNotStk
    · rw [hWrite] at hR; exact Or.inl hR
  · intro p hnw _ _; exact hUnch p hnw
  · intro hnz; exact absurd hX10 hnz
  · intro _; rfl
  · intro c hc
    change c ∈ (project e f evs).calls at hc
    rw [hCls] at hc
    cases hc
  · change stackUse e evs ≤ 0
    have hb := hAdm.stackBound
    change e.bound = 0 at hb
    omega
  · exact hLen

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hImg₁, hAdm₁⟩ ⟨hImg₂, hAdm₂⟩
    hSame hAgree ⟨ev₁, hW₁, hP₁⟩ ⟨ev₂, hW₂, hP₂⟩
  change Env at e₁ e₂
  obtain ⟨evs₁, ms₁, fn₁, hw₁, _, _, _, _, _, _, _, hrds₁, hwrs₁, hcls₁, hsteps₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hImg₁ hAdm₁
  obtain ⟨evs₂, ms₂, fn₂, hw₂, _, _, _, _, _, _, _, hrds₂, hwrs₂, hcls₂, hsteps₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hImg₂ hAdm₂
  have hExecEq₁ : e₁.execRun = SailWalk e₁.canRead := hImg₁.2.2.2.2.2.2.2.2
  have hExecEq₂ : e₂.execRun = SailWalk e₂.canRead := hImg₂.2.2.2.2.2.2.2.2
  rw [hExecEq₁] at hW₁
  rw [hExecEq₂] at hW₂
  obtain ⟨_, hf₁, hevs₁⟩ := SailWalk.unique hw₁ hW₁
  obtain ⟨_, hf₂, hevs₂⟩ := SailWalk.unique hw₂ hW₂
  rw [← hf₁, ← hevs₁] at hP₁
  rw [← hf₂, ← hevs₂] at hP₂
  subst hP₁; subst hP₂
  obtain ⟨hBase, hText, _, hBound, _, _, hSp, _⟩ := hSame
  have hFilterEq : (l : List Lantern.Reference.Address) →
      l.filter (fun p => !decide (stack e₁ p) && !decide (image e₁ p)) =
      l.filter (fun p => !decide (stack e₂ p) && !decide (image e₂ p)) := by
    intro l
    apply List.filter_congr
    intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hiff : stack e₁ p ↔ stack e₂ p := by simp only [stack, hSp, hBound]
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hi : decide (image e₁ p) = decide (image e₂ p) := by
      have hiff : image e₁ p ↔ image e₂ p := by simp [image, hBase, hText]
      cases h1 : decide (image e₁ p) <;> cases h2 : decide (image e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    simp [hs, hi]
  have hReadsEq : (project e₁ fn₁ evs₁).reads = (project e₂ fn₂ evs₂).reads := by
    rw [hrds₁, hrds₂]; exact hFilterEq _
  have hWritesEq : (project e₁ fn₁ evs₁).writes = (project e₂ fn₂ evs₂).writes := by
    rw [hwrs₁, hwrs₂]; exact hFilterEq _
  have hCallsEq : (project e₁ fn₁ evs₁).calls = (project e₂ fn₂ evs₂).calls := by
    rw [hcls₁, hcls₂]
  have hFinAgree : u64At m₁ (a.state + finalizedEpochOffset a.preset) =
      u64At m₂ (a.state + finalizedEpochOffset a.preset) := by
    unfold u64At
    have hBytes : ∀ j < 8, byteAt m₁ (a.state + finalizedEpochOffset a.preset + j) =
        byteAt m₂ (a.state + finalizedEpochOffset a.preset + j) := by
      intro j hj
      have hr : spec.readable m₁ a (addr (a.state + finalizedEpochOffset a.preset + j)) := by
        rcases hEnt₁ with ⟨_, hSFits, _⟩
        refine Or.inl ?_
        simpa [addr_add_nat] using addr_within_sub hSFits (aoff := finalizedEpochOffset a.preset) (k := 8)
          (by cases a.preset <;> simp [finalizedEpochOffset, beaconStateMinBytes]) hj
      simp only [byteAt]; rw [hAgree (Lantern.Reference.addr _) hr (by dsimp only [spec, Spec.secret]; exact not_false)]
    have hb : ∀ k < 8, (byteAt m₁ (a.state + finalizedEpochOffset a.preset + k)).toNat =
        (byteAt m₂ (a.state + finalizedEpochOffset a.preset + k)).toNat :=
      fun k hk => congrArg UInt8.toNat (hBytes k hk)
    have hb0 : (byteAt m₁ (a.state + finalizedEpochOffset a.preset)).toNat =
        (byteAt m₂ (a.state + finalizedEpochOffset a.preset)).toNat := by
      simpa using hb 0 (by omega)
    simp only [readLE]
    rw [hb0, hb 1 (by omega),
      show a.state + finalizedEpochOffset a.preset + 1 + 1 = a.state + finalizedEpochOffset a.preset + 2 by omega, hb 2 (by omega),
      show a.state + finalizedEpochOffset a.preset + 2 + 1 = a.state + finalizedEpochOffset a.preset + 3 by omega, hb 3 (by omega),
      show a.state + finalizedEpochOffset a.preset + 3 + 1 = a.state + finalizedEpochOffset a.preset + 4 by omega, hb 4 (by omega),
      show a.state + finalizedEpochOffset a.preset + 4 + 1 = a.state + finalizedEpochOffset a.preset + 5 by omega, hb 5 (by omega),
      show a.state + finalizedEpochOffset a.preset + 5 + 1 = a.state + finalizedEpochOffset a.preset + 6 by omega, hb 6 (by omega),
      show a.state + finalizedEpochOffset a.preset + 6 + 1 = a.state + finalizedEpochOffset a.preset + 7 by omega, hb 7 (by omega)]
  have hEligAgree : u64At m₁ (a.validator + 96) = u64At m₂ (a.validator + 96) := by
    unfold u64At
    have hBytes : ∀ j < 8, byteAt m₁ (a.validator + 96 + j) = byteAt m₂ (a.validator + 96 + j) := by
      intro j hj
      rcases hEnt₁ with ⟨_, _, _, hVFits, _⟩
      have hr : spec.readable m₁ a (addr (a.validator + 96 + j)) :=
        Or.inr (by simpa [addr_add_nat] using addr_within_sub hVFits (aoff := 96) (k := 8) (by omega) hj)
      simp only [byteAt]; rw [hAgree (Lantern.Reference.addr _) hr (by dsimp only [spec, Spec.secret]; exact not_false)]
    have hb : ∀ k < 8, (byteAt m₁ (a.validator + 96 + k)).toNat =
        (byteAt m₂ (a.validator + 96 + k)).toNat :=
      fun k hk => congrArg UInt8.toNat (hBytes k hk)
    have hb0 : (byteAt m₁ (a.validator + 96)).toNat = (byteAt m₂ (a.validator + 96)).toNat := by
      simpa using hb 0 (by omega)
    simp only [readLE]
    rw [hb0, hb 1 (by omega),
      show a.validator + 96 + 1 + 1 = a.validator + 96 + 2 by omega, hb 2 (by omega),
      show a.validator + 96 + 2 + 1 = a.validator + 96 + 3 by omega, hb 3 (by omega),
      show a.validator + 96 + 3 + 1 = a.validator + 96 + 4 by omega, hb 4 (by omega),
      show a.validator + 96 + 4 + 1 = a.validator + 96 + 5 by omega, hb 5 (by omega),
      show a.validator + 96 + 5 + 1 = a.validator + 96 + 6 by omega, hb 6 (by omega),
      show a.validator + 96 + 6 + 1 = a.validator + 96 + 7 by omega, hb 7 (by omega)]
  have hStepsEq : (project e₁ fn₁ evs₁).steps = (project e₂ fn₂ evs₂).steps := by
    simp only [project]
    rw [hsteps₁, hsteps₂, hFinAgree, hEligAgree]
  refine ⟨hReadsEq, hWritesEq, hCallsEq, rfl, hStepsEq⟩

/-! ## `nonVacuity` Witness (`mkTestSail`, `.minimal`) -/

private def wArg : Args := ⟨.minimal, 0x80200000, 0x80300000, 0x80400000⟩

private def wMem : Lantern.Reference.Memory := fun p =>
  if 0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100024 then
    linkedByte .minimal (p.toNat - 0x80100000)
  else 0#8

private def wCpu : CPU where
  pc := 0x80100000#64
  regs := fun r =>
    if r = 1 then 0x80100000#64
    else if r = 2 then 0x80500000#64
    else if r = 10 then 0x80200000#64
    else if r = 11 then 0x80300000#64
    else if r = 12 then 0x80400000#64
    else 0#64
  mem := wMem

private theorem exists_zero_range (lo : Nat) : ∀ n (acc : Std.ExtHashMap Nat (BitVec 8)),
    ∃ m : Std.ExtHashMap Nat (BitVec 8),
      (∀ x, lo ≤ x → x < lo + n → m[x]? = some 0#8) ∧
      (∀ x, x < lo ∨ lo + n ≤ x → m[x]? = acc[x]?)
  | 0, acc => ⟨acc, fun _ h1 h2 => absurd h1 (by omega), fun _ _ => rfl⟩
  | n + 1, acc => by
    obtain ⟨m, hin, hout⟩ := exists_zero_range lo n acc
    refine ⟨m.insert (lo + n) 0#8, fun x h1 h2 => ?_, fun x hx => ?_⟩
    · by_cases hxn : x = lo + n
      · subst hxn; simp
      · have hne : lo + n ≠ x := by omega
        simp only [Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
        exact hin x h1 (by omega)
    · have hne : lo + n ≠ x := by omega
      simp only [Std.ExtHashMap.getElem?_insert, beq_false_of_ne hne]
      exact hout x (by omega)

private theorem wHashMem_exists : ∃ hm : Std.ExtHashMap Nat (BitVec 8),
    (∀ i < 36, hm[(0x80100000#64 + BitVec.ofNat 64 i).toNat]? = some (linkedByte .minimal i)) ∧
    (∀ q : Addr,
      (0x80100000 ≤ q.toNat ∧ q.toNat < 0x80100024) ∨
      (0x80200000 ≤ q.toNat ∧ q.toNat < 0x80201be8) ∨
      (0x80300000 ≤ q.toNat ∧ q.toNat < 0x80300080) ∨
      (0x80400000 ≤ q.toNat ∧ q.toNat < 0x80400008) →
      hm[q.toNat]? = some (wMem q)) := by
  obtain ⟨m1, h1i, h1o⟩ := exists_zero_range 0x80200000 7144 (mkCodeMem 36 (linkedByte .minimal))
  obtain ⟨m2, h2i, h2o⟩ := exists_zero_range 0x80300000 128 m1
  obtain ⟨m3, h3i, h3o⟩ := exists_zero_range 0x80400000 8 m2
  have h0 : (0x80100000#64 : BitVec 64).toNat = 0x80100000 := rfl
  have hCode : ∀ i < 36, m3[(0x80100000#64 + BitVec.ofNat 64 i).toNat]? = some (linkedByte .minimal i) := by
    intro i hi
    have had : (0x80100000#64 + BitVec.ofNat 64 i).toNat = 0x80100000 + i := by
      rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hOut : m3[0x80100000 + i]? = (mkCodeMem 36 (linkedByte .minimal))[0x80100000 + i]? := by
      rw [h3o _ (by omega), h2o _ (by omega), h1o _ (by omega)]
    rw [had, hOut, ← had]
    exact mkTestSail_codeLoaded 36 (linkedByte .minimal) wCpu (by decide) i hi
  refine ⟨m3, hCode, ?_⟩
  · intro q hq
    rcases hq with h1 | h2 | h3 | h4
    · have had : (0x80100000#64 + BitVec.ofNat 64 (q.toNat - 0x80100000)).toNat = q.toNat := by
        rw [BitVec.toNat_add, h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hcl := hCode (q.toNat - 0x80100000) (by omega)
      rw [had] at hcl
      rw [hcl]; simp [wMem, h1]
    · have hIn : m3[q.toNat]? = some 0#8 := by
        rw [h3o _ (by omega), h2o _ (by omega)]
        exact h1i q.toNat h2.1 (by omega)
      rw [hIn]; simp [wMem, show ¬(0x80100000 ≤ q.toNat ∧ q.toNat < 0x80100024) by omega]
    · have hIn : m3[q.toNat]? = some 0#8 := by
        rw [h3o _ (by omega)]
        exact h2i q.toNat h3.1 (by omega)
      rw [hIn]; simp [wMem, show ¬(0x80100000 ≤ q.toNat ∧ q.toNat < 0x80100024) by omega]
    · have hIn : m3[q.toNat]? = some 0#8 := h3i q.toNat h4.1 (by omega)
      rw [hIn]; simp [wMem, show ¬(0x80100000 ≤ q.toNat ∧ q.toNat < 0x80100024) by omega]

private noncomputable def wHashMem : Std.ExtHashMap Nat (BitVec 8) :=
  Classical.choose wHashMem_exists

private def wCanRead (p : Addr) (n : Nat) : Bool :=
  if n = 1 then
    decide (0x80100000 ≤ p.toNat ∧ p.toNat < 0x80100024) ||
    decide (0x80200000 ≤ p.toNat ∧ p.toNat < 0x80201be8) ||
    decide (0x80300000 ≤ p.toNat ∧ p.toNat < 0x80300080) ||
    decide (0x80400000 ≤ p.toNat ∧ p.toNat < 0x80400008)
  else false

private def wCanWrite (p : Addr) (n : Nat) : Bool :=
  if n = 1 then decide (0x80400000 ≤ p.toNat ∧ p.toNat < 0x80400008) else false

private theorem test_pma_gen (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m')
    (a : Addr) (n : Nat) (hn : n = 2 ∨ n = 4 ∨ n = 8) (acc : MemoryAccessType mem_payload)
    (hacc : acc = .Load .Data ∨ acc = .Store .Data ∨ acc = .InstructionFetch ())
    (hmod : a.toNat % n = 0) (hlo : 0x80000000 ≤ a.toNat) (hhi : a.toNat + n ≤ 0x90000000) :
    (pmaCheck (.Physaddr a) n acc .PBMT_PMA false).run m' =
      .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) m' := by
  have hpma : m'.regs.get? .pma_regions = some testPMA := by
    rw [hsys .pma_regions ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  have htb : to_bits (l := 64) n = BitVec.ofNat 64 n := by
    rcases hn with rfl | rfl | rfl <;> (apply BitVec.eq_of_toNat_eq; simp [to_bits, Sail.get_slice_int])
  have hle8 : n ≤ 8 := by rcases hn with rfl | rfl | rfl <;> omega
  have hzop : ∀ x y : BitVec 64, x.toNat ≤ y.toNat → zopz0zIzJ_u x y = true := by
    intro x y hxy
    simp only [zopz0zIzJ_u, Sail.BitVec.toNatInt]
    exact decide_eq_true (Int.ofNat_le.mpr hxy)
  have hsub : range_subset a (to_bits (l := 64) n) 0x80000000#64 0x10000000#64 = true := by
    rw [htb]
    simp only [range_subset, Bool.and_eq_true]
    have ha1 : (a - 0x80000000#64).toNat = a.toNat - 0x80000000 := by bv_omega
    have ha2 : (a + BitVec.ofNat 64 n - 0x80000000#64).toNat = a.toNat + n - 0x80000000 := by bv_omega
    have hb : (0x80000000#64 + 0x10000000#64 - 0x80000000#64 : BitVec 64).toNat = 0x10000000 := rfl
    refine ⟨hzop _ _ (by omega), hzop _ _ (by omega), hzop _ _ (by omega)⟩
  have hmatch : matching_pma_region testPMA (.Physaddr a) n = some testPMA.head! := by
    change (if range_subset (BitVec.setWidth 64 a) (to_bits n) 0x80000000#64 0x10000000#64 = true then
      some testPMA.head! else none) = some testPMA.head!
    rw [BitVec.setWidth_eq, hsub]; rfl
  have hal_paddr : is_aligned_paddr (.Physaddr a) n = true := by
    simp only [is_aligned_paddr, Sail.BitVec.toNatInt, beq_iff_eq]
    change (Int.ofNat a.toNat).tmod (Int.ofNat n) = 0
    have hmod' : (Int.ofNat a.toNat).tmod (Int.ofNat n) = Int.ofNat (a.toNat % n) := rfl
    rw [hmod', hmod]; rfl
  have hreg := run_readRegister m' hpma
  rcases hacc with rfl | rfl | rfl <;>
  · simp only [pmaCheck, SailME.run, PreSail.PreSailME.run, liftM, lift_sail, run_exceptT_lift,
      ExceptT.run_bind, ExceptT.run_pure, run_bind, run_map, hreg,
      hmatch, override_PMA, mag_pma_check, is_mag_applicable_access,
      hal_paddr, Bool.true_or, ↓reduceIte, run_pure]
    rfl

private theorem intRange_loop_0_15_data {m : SailMachine}
    (r : IntRange) (hst : r.start = 0) (hsp : r.stop = 15) (hstep : r.step = 1)
    (f : (i : Int) → i ∈ r → Unit → SailME (Option ExceptionType) (ForInStep Unit))
    (hf : ∀ i (hi : i ∈ r), (ExceptT.run (f i hi ())).run m = .ok (.ok (.yield ())) m) :
    ∀ cur : Int, 0 ≤ cur → (hmod : (cur - r.start) % r.step = 0) →
      ∀ k : Nat, (16 - cur).toNat = k →
      (ExceptT.run (IntRange.forIn'.loop r f () cur hmod)).run m = .ok (.ok ()) m := by
  intro cur h0 hmod k hk
  induction k generalizing cur with
  | zero =>
    rw [IntRange.forIn'.loop]
    have hgt : 15 < cur := by omega
    have hnot : ¬ cur ∈ r := by
      intro hc
      have := hc.1
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hsp] at this
      omega
    simp [hnot, ExceptT.run_pure]
  | succ k ih =>
    rw [IntRange.forIn'.loop]
    have hle : cur ≤ 15 := by omega
    have hmem : cur ∈ r := by
      refine ⟨?_, hmod⟩
      simp only [hstep, show (1 : Int) > 0 by decide, ↓reduceIte, hst, hsp]
      omega
    simp only [hmem, ↓reduceDIte, ExceptT.run_bind, run_bind, hf cur hmem]
    exact ih (cur + r.step) (by omega) _ (by omega)

private theorem test_pmp_gen (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m')
    (a : Addr) (n : Nat) (acc : MemoryAccessType mem_payload) :
    (pmpCheck (.Physaddr a) n acc .Machine).run m' = .ok none m' := by
  have hr1 : m'.regs.get? .pmpcfg_n = some (Vector.replicate 64 (0#8 : BitVec 8)) := by
    rw [hsys .pmpcfg_n ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  have hr2 : m'.regs.get? .pmpaddr_n = some (Vector.replicate 64 (0#64 : BitVec 64)) := by
    rw [hsys .pmpaddr_n ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  have hread : ∀ i : Nat, i < 64 → (pmpReadAddrReg i).run m' = .ok (0#64 : BitVec 64) m' := by
    intro i hi
    have hidx1 : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by simp [hi]
    have hidx2 : (Vector.replicate 64 (0#64 : BitVec 64))[i]! = 0#64 := by simp [hi]
    have hacc : Sail.BitVec.access (_get_Pmpcfg_ent_A 0#8) 1 = 0#1 := rfl
    have hgr : (sys_pmp_grain ≥b 1) = false := by decide
    simp only [pmpReadAddrReg, run_bind, run_readRegister m' hr1, hidx1,
      run_pure, run_readRegister m' hr2, hidx2, hacc, hgr, Bool.false_eq_true, ↓reduceIte]
  rw [pmpCheck]
  have hcnt : sys_pmp_count = 16 := by decide
  rw [hcnt]
  simp only [show ((16 : Int) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    SailME.run, PreSail.PreSailME.run, ExceptT.run_bind, run_bind]
  dsimp only [forIn, forIn']
  rw [IntRange.forIn']
  rw [intRange_loop_0_15_data _ rfl (by decide) rfl _ (fun i hi => by
    have hmem := hi.1
    simp only [show (1 : Int) > 0 by decide, ↓reduceIte] at hmem
    have hlt64 : i.toNat < 64 := by omega
    have hidx : (Vector.replicate 64 (0#8 : BitVec 8))[i]! = 0#8 := by
      have : (Vector.replicate 64 (0#8 : BitVec 8))[i.toNat]! = 0#8 := by simp [hlt64]
      exact this
    have hmatch : ∀ prev, (pmpMatchAddr (.Physaddr a) (to_bits n) 0#8 0#64 prev).run m' = .ok .PMP_NoMatch m' := fun _ => rfl
    have hzero : (zeros (n := 64) : BitVec 64) = 0#64 := rfl
    by_cases hgt : i > 0
    · have hb : (i>b0) = true := decide_eq_true hgt
      simp only [hb, ↓reduceIte, liftM, lift_sail, run_exceptT_lift, ExceptT.run_bind, ExceptT.run_pure,
        run_bind, run_map, hread _ (by omega : (i - 1).toNat < 64),
        run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure]
    · have hb : (i>b0) = false := decide_eq_false hgt
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hzero, liftM, lift_sail, run_exceptT_lift, ExceptT.run_bind,
        ExceptT.run_pure, run_bind, run_map, run_readRegister m' hr1, hidx, hread i.toNat hlt64, hmatch, run_pure])
    0 (Int.le_refl 0) rfl 16 rfl]
  simp [ExceptT.run_pure, show (Privilege.Machine == Privilege.Machine) = true from rfl]

private theorem test_mmio_gen (mem : Std.ExtHashMap Nat (BitVec 8)) (cpu : CPU)
    (m' : SailMachine) (hsys : SystemRegistersAgree (mkTestSail mem cpu) m')
    (a : Addr) (n : Nat) (hlo : 0x80000000 ≤ a.toNat) :
    (within_mmio_readable (.Physaddr a) n).run m' = .ok false m' ∧
    (within_mmio_writable (.Physaddr a) n).run m' = .ok false m' := by
  have hhtif : m'.regs.get? .htif_tohost_base = some none := by
    rw [hsys .htif_tohost_base ⟨by decide, by decide, rfl⟩]
    simp [mkTestSail, Std.ExtDHashMap.get?_insert]
  have hclint : (within_clint (.Physaddr a) n).run m' = .ok false m' := by
    cases hc : plat_have_clint
    · have hc' : Functions.not plat_have_clint = true := by simp [Functions.not, hc]
      simp [within_clint, hc']
    · simp only [within_clint, Functions.not, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hcb_le
      apply decide_eq_false
      have hcb : plat_clint_base.toNat + plat_clint_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hcb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hcb_le ⊢
      omega
  have hsig : (within_sig (.Physaddr a) n).run m' = .ok false m' := by
    cases hs : plat_have_sig
    · have hs' : Functions.not plat_have_sig = true := by simp [Functions.not, hs]
      simp [within_sig, hs']
    · simp only [within_sig, Functions.not, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        run_pure, EStateM.Result.ok.injEq, and_true, Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hsb_le
      apply decide_eq_false
      have hsb : plat_sig_base.toNat + plat_sig_size.toNat < 0x80000000 := by decide
      dsimp only [Sail.BitVec.toNatInt] at hsb_le ⊢
      simp only [Int.ofNat_eq_natCast] at hsb_le ⊢
      omega
  have hrvfi : get_config_rvfi () = false := rfl
  constructor <;>
    simp only [within_mmio_readable, within_mmio_writable, hrvfi, Bool.false_eq_true, ↓reduceIte,
      run_orM, hclint, hsig, within_htif_readable, within_htif_writable, run_bind,
      run_readRegister m' hhtif, run_pure, Bool.false_and]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let wSail := mkTestSail wHashMem wCpu
  let e : Env :=
    { sail := wSail
      cpu := wCpu
      base := 0x80100000#64
      textBytes := 36
      entryOffset := 0
      bound := 0
      calleeName := fun _ => ""
      view := RegistersAgree wSail wCpu ∧ RAMAgrees wCanRead wMem wSail
      board := SailBoard 0x80100000#64 36 wSail ∧ ScalarDataBoard 0x80100000#64 36 wSail
      placed := CodeLoaded 0x80100000#64 36 (linkedByte .minimal) wSail ∧
        (0x80100000#64 : Addr).toNat % 4 = 0 ∧
        ∀ i < 36, wCpu.mem (0x80100000#64 + BitVec.ofNat 64 i) = linkedByte .minimal i
      imageRead := ∀ q, Within 0x80100000 36 q → wCanRead q 1 = true
      canRead := wCanRead
      canWrite := wCanWrite
      execRun := SailWalk wCanRead }
  refine ⟨e, wMem, wArg, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; simp [wArg, beaconStateMinBytes],
      by decide, by unfold Fits; simp [wArg],
      by decide, by unfold Fits; simp [wArg],
      Or.inr (by simp [wArg, beaconStateMinBytes]), Or.inr (by simp [wArg])⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩, ?_⟩
    · intro q hq
      simp [e, wCanRead] at hq
      rcases hq with ((h1 | h2) | h3) | h4 <;> omega
    · intro q hq
      simp [e, wCanWrite] at hq
      omega
    · refine ⟨⟨mkTestSail_board wHashMem wCpu 36 (by decide), ?_⟩,
        ⟨mkTestSail_agree wHashMem wCpu, ?_⟩,
        ⟨?_, by decide, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun m' hsys off n hn hal hoff => ?_, fun m' hsys a acc hacc hal hlo hhi => ?_⟩
        · have hn' : n = 2 ∨ n = 4 ∨ n = 8 := by rcases hn with rfl | rfl <;> simp
          have had : (0x80100000#64 + BitVec.ofNat 64 off).toNat = 0x80100000 + off := by
            simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hmod : (0x80100000#64 + BitVec.ofNat 64 off).toNat % n = 0 := by
            rw [had]; rcases hn with rfl | rfl <;> omega
          exact ⟨by rw [had]; rcases hn with rfl | rfl <;> omega,
            test_pma_gen wHashMem wCpu m' hsys _ n hn' (.InstructionFetch ()) (Or.inr (Or.inr rfl)) hmod
              (by rw [had]; omega) (by rw [had]; rcases hn with rfl | rfl <;> omega),
            test_pmp_gen wHashMem wCpu m' hsys _ n (.InstructionFetch ()),
            (test_mmio_gen wHashMem wCpu m' hsys _ n (by rw [had]; omega)).1⟩
        · exact ⟨⟨by omega, test_pma_gen wHashMem wCpu m' hsys a 8 (Or.inr (Or.inr rfl)) acc
              (by rcases hacc with rfl | rfl <;> simp) hal hlo hhi,
            test_pmp_gen wHashMem wCpu m' hsys a 8 acc⟩,
            test_mmio_gen wHashMem wCpu m' hsys a 8 hlo⟩
      · intro q hq
        change wHashMem[q.toNat]? = some (wMem q)
        simp only [wCanRead, ite_true, Bool.or_eq_true, decide_eq_true_eq] at hq
        exact (Classical.choose_spec wHashMem_exists).2 q
          (by rcases hq with ((h1 | h2) | h3) | h4
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr h4)))
      · intro i hi
        exact (Classical.choose_spec wHashMem_exists).1 i hi
      · intro i hi
        have had : (0x80100000#64 + BitVec.ofNat 64 i).toNat = 0x80100000 + i := by
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp [wCpu, wMem, had]
        omega
      · intro q hq
        simp only [Within] at hq
        simp only [wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl (Or.inl (Or.inl (by simpa using hq)))
      · intro q; rfl
      · rfl
      · decide
      · intro i hi
        simp only [argsList, List.length_cons, List.length_nil] at hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          simp [e, wCpu, CPU.reg, argsList, wArg]
      · intro x hx
        simp only [argsList, wArg, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      · decide
      · rfl
      · exact ⟨by dsimp only [e, wCpu, CPU.reg, spec, Spec.stackBound, wArg]; decide,
          by simp [e, wCpu, CPU.reg]⟩
      · decide
      · intro q hstk
        exfalso; simp only [stack, e, wCpu] at hstk; omega
      · intro q hwr him
        change writable wMem wArg q at hwr
        unfold writable Within at hwr
        simp only [wArg] at hwr
        simp only [image, Within, e] at him
        have hb : (0x80100000#64 : Addr).toNat = 0x80100000 := rfl
        rw [hb] at him
        omega
      · intro q hstk
        exfalso; simp only [stack, e, wCpu] at hstk; omega
      · intro q hrd
        simp only [spec, wArg] at hrd
        simp only [e, wCanRead, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        rcases hrd with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
      · intro q hwr
        simp only [spec, wArg] at hwr
        simp only [e, wCanRead, wCanWrite, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨Or.inr hwr, hwr⟩

end Lantern.RISCV64.lantern_is_eligible_for_activation
