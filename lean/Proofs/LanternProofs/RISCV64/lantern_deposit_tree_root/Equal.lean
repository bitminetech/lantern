import LanternProofs.RISCV64.lantern_deposit_tree_root.Copy

set_option maxRecDepth 10000

/-!
RV64GC Sail equivalence to `Lantern.Reference.DepositTreeRoot.spec`, using
the pinned EthLib reference and pinned SHA-256 image. The linked caller has
three E1 call sites, 32 loop iterations and a zero success status.
-/

namespace Lantern.RISCV64.lantern_deposit_tree_root

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.CryptoCall
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.DepositTreeRoot (Args argsList spec entry readable writable)
open Lantern.Contract

/-! ## Section 1: Caller Image Constants & Decode Helpers -/

open LinkedImage

variable {shaOffset : Nat}

private def codeSize : Nat := callerSize

private def expectedHalfAt (off : Nat) : BitVec 16 :=
  patchedCallerBytes[off + 1]! ++ patchedCallerBytes[off]!

private def expectedWordAt (off : Nat) : BitVec 32 := wordOf patchedCallerBytes off

private theorem img_half (off : Nat) (hoff : off + 1 < codeSize) :
    halfAtFront shaOffset off = expectedHalfAt off := by
  have hb : codeSize ≤ e1Offset := by decide
  unfold halfAtFront expectedHalfAt
  rw [byteAtFront_caller (by omega : off + 1 < e1Offset),
    byteAtFront_caller (by omega : off < e1Offset)]

private theorem img_word (off : Nat) (hoff : off + 3 < codeSize) :
    wordAtFront shaOffset off = expectedWordAt off := by
  have hb : codeSize ≤ e1Offset := by decide
  exact wordAtFront_caller (by omega)

private theorem half_00 : expectedHalfAt 0x00 = 0x7131#16 := by decide
private theorem half_02 : expectedHalfAt 0x02 = 0xf086#16 := by decide
private theorem half_04 : expectedHalfAt 0x04 = 0xf4a6#16 := by decide
private theorem half_06 : expectedHalfAt 0x06 = 0xf8ca#16 := by decide
private theorem half_08 : expectedHalfAt 0x08 = 0xfcce#16 := by decide
private theorem half_0a : expectedHalfAt 0x0a = 0xe152#16 := by decide
private theorem half_0c : expectedHalfAt 0x0c = 0xe556#16 := by decide
private theorem half_0e : expectedHalfAt 0x0e = 0xe95a#16 := by decide
private theorem half_10 : expectedHalfAt 0x10 = 0xed5e#16 := by decide
private theorem half_12 : expectedHalfAt 0x12 = 0xf162#16 := by decide
private theorem half_14 : expectedHalfAt 0x14 = 0xf566#16 := by decide
private theorem half_16 : expectedHalfAt 0x16 = 0xf96a#16 := by decide
private theorem half_18 : expectedHalfAt 0x18 = 0x892a#16 := by decide
private theorem half_1a : expectedHalfAt 0x1a = 0x89ae#16 := by decide
private theorem half_1c : expectedHalfAt 0x1c = 0xe002#16 := by decide
private theorem half_1e : expectedHalfAt 0x1e = 0xe402#16 := by decide
private theorem half_20 : expectedHalfAt 0x20 = 0xe802#16 := by decide
private theorem half_22 : expectedHalfAt 0x22 = 0xec02#16 := by decide
private theorem half_24 : expectedHalfAt 0x24 = 0xf002#16 := by decide
private theorem half_26 : expectedHalfAt 0x26 = 0xf402#16 := by decide
private theorem half_28 : expectedHalfAt 0x28 = 0xf802#16 := by decide
private theorem half_2a : expectedHalfAt 0x2a = 0xfc02#16 := by decide
private theorem half_30 : expectedHalfAt 0x30 = 0x4b81#16 := by decide
private theorem half_3a : expectedHalfAt 0x3a = 0x0521#16 := by decide
private theorem half_3c : expectedHalfAt 0x3c = 0x858a#16 := by decide
private theorem half_46 : expectedHalfAt 0x46 = 0x850a#16 := by decide
private theorem half_48 : expectedHalfAt 0x48 = 0x100c#16 := by decide
private theorem half_4a : expectedHalfAt 0x4a = 0x0090#16 := by decide
private theorem half_54 : expectedHalfAt 0x54 = 0x6286#16 := by decide
private theorem half_56 : expectedHalfAt 0x56 = 0x6326#16 := by decide
private theorem half_58 : expectedHalfAt 0x58 = 0x63c6#16 := by decide
private theorem half_5a : expectedHalfAt 0x5a = 0x6e66#16 := by decide
private theorem half_5c : expectedHalfAt 0x5c = 0xe016#16 := by decide
private theorem half_5e : expectedHalfAt 0x5e = 0xe41a#16 := by decide
private theorem half_60 : expectedHalfAt 0x60 = 0xe81e#16 := by decide
private theorem half_62 : expectedHalfAt 0x62 = 0xec72#16 := by decide
private theorem half_64 : expectedHalfAt 0x64 = 0x1008#16 := by decide
private theorem half_66 : expectedHalfAt 0x66 = 0x85aa#16 := by decide
private theorem half_68 : expectedHalfAt 0x68 = 0x0090#16 := by decide
private theorem half_72 : expectedHalfAt 0x72 = 0x6286#16 := by decide
private theorem half_74 : expectedHalfAt 0x74 = 0x6326#16 := by decide
private theorem half_76 : expectedHalfAt 0x76 = 0x63c6#16 := by decide
private theorem half_78 : expectedHalfAt 0x78 = 0x6e66#16 := by decide
private theorem half_7a : expectedHalfAt 0x7a = 0xf016#16 := by decide
private theorem half_7c : expectedHalfAt 0x7c = 0xf41a#16 := by decide
private theorem half_7e : expectedHalfAt 0x7e = 0xf81e#16 := by decide
private theorem half_80 : expectedHalfAt 0x80 = 0xfc72#16 := by decide
private theorem half_86 : expectedHalfAt 0x86 = 0x0b85#16 := by decide
private theorem half_94 : expectedHalfAt 0x94 = 0xe096#16 := by decide
private theorem half_96 : expectedHalfAt 0x96 = 0xe482#16 := by decide
private theorem half_98 : expectedHalfAt 0x98 = 0xe882#16 := by decide
private theorem half_9a : expectedHalfAt 0x9a = 0xec82#16 := by decide
private theorem half_9c : expectedHalfAt 0x9c = 0x850a#16 := by decide
private theorem half_9e : expectedHalfAt 0x9e = 0x008c#16 := by decide
private theorem half_a0 : expectedHalfAt 0xa0 = 0x864e#16 := by decide
private theorem half_aa : expectedHalfAt 0xaa = 0x4501#16 := by decide
private theorem half_ac : expectedHalfAt 0xac = 0x7086#16 := by decide
private theorem half_ae : expectedHalfAt 0xae = 0x74a6#16 := by decide
private theorem half_b0 : expectedHalfAt 0xb0 = 0x7946#16 := by decide
private theorem half_b2 : expectedHalfAt 0xb2 = 0x79e6#16 := by decide
private theorem half_b4 : expectedHalfAt 0xb4 = 0x6a0a#16 := by decide
private theorem half_b6 : expectedHalfAt 0xb6 = 0x6aaa#16 := by decide
private theorem half_b8 : expectedHalfAt 0xb8 = 0x6b4a#16 := by decide
private theorem half_ba : expectedHalfAt 0xba = 0x6bea#16 := by decide
private theorem half_bc : expectedHalfAt 0xbc = 0x7c0a#16 := by decide
private theorem half_be : expectedHalfAt 0xbe = 0x7caa#16 := by decide
private theorem half_c0 : expectedHalfAt 0xc0 = 0x7d4a#16 := by decide
private theorem half_c2 : expectedHalfAt 0xc2 = 0x6129#16 := by decide
private theorem half_c4 : expectedHalfAt 0xc4 = 0x8082#16 := by decide

private theorem word_2c : expectedWordAt 0x2c = 0x00093a03#32 := by decide
private theorem word_32 : expectedWordAt 0x32 = 0x005b9293#32 := by decide
private theorem word_36 : expectedWordAt 0x36 = 0x00590533#32 := by decide
private theorem word_3e : expectedWordAt 0x3e = 0x001a7313#32 := by decide
private theorem word_42 : expectedWordAt 0x42 = 0x00031463#32 := by decide
private theorem word_4c : expectedWordAt 0x4c = 0x00000097#32 := by decide
private theorem word_50 : expectedWordAt 0x50 = 0x084080e7#32 := by decide
private theorem word_6a : expectedWordAt 0x6a = 0x00000097#32 := by decide
private theorem word_6e : expectedWordAt 0x6e = 0x066080e7#32 := by decide
private theorem word_82 : expectedWordAt 0x82 = 0x001a5a13#32 := by decide
private theorem word_88 : expectedWordAt 0x88 = 0x02000293#32 := by decide
private theorem word_8c : expectedWordAt 0x8c = 0xfa5be3e3#32 := by decide
private theorem word_90 : expectedWordAt 0x90 = 0x00093283#32 := by decide
private theorem word_a2 : expectedWordAt 0xa2 = 0x00000097#32 := by decide
private theorem word_a6 : expectedWordAt 0xa6 = 0x02e080e7#32 := by decide


private theorem caller_rvc_true (w : BitVec 16)
    (hw : isRVC w = true) : isRVC w = true := hw

private theorem ne_e1Base_lt {base : Addr} (hplaced : CodePlaced base shaOffset)
    {off : Nat} (hoff : off < 208) :
    base + BitVec.ofNat 64 off ≠ base + 208#64 := by
  intro h
  have hno := hplaced.full.noWrap
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
  omega

private theorem step_walk_cons' {base : Addr} {m m1 mf : SailMachine} {s s1 sf : CPU}
    {inst : instruction} {evs : List Event}
    (hplaced : CodePlaced base shaOffset) {off : Nat} (hoff : off < 208)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hs : stepScalar.run m = .ok (some inst) m1)
    (hr : isRetInst inst = false)
    (heq : s1 = cpuStep s inst)
    (hag : StateAgrees ramWindowPred m1 s1)
    (rest : SailWalk base (base + 208#64) (shaEntry base shaOffset) m1 s1 mf sf evs) :
    SailWalk base (base + 208#64) (shaEntry base shaOffset) m s mf sf (mkEvent s inst :: evs) :=
  SailWalk.step' (by rw [hpc]; exact ne_e1Base_lt hplaced hoff) hs hr heq hag rest

/-! ## Section 2: `fixEnv`, `RunEnv`, Memory, Stack, and Byte-Slice Helpers -/

private theorem hbase_2c : isRVC (expectedHalfAt 0x2c) = false := by decide
private theorem hbase_32 : isRVC (expectedHalfAt 0x32) = false := by decide
private theorem hbase_36 : isRVC (expectedHalfAt 0x36) = false := by decide
private theorem hbase_3e : isRVC (expectedHalfAt 0x3e) = false := by decide
private theorem hbase_42 : isRVC (expectedHalfAt 0x42) = false := by decide
private theorem hbase_4c : isRVC (expectedHalfAt 0x4c) = false := by decide
private theorem hbase_50 : isRVC (expectedHalfAt 0x50) = false := by decide
private theorem hbase_6a : isRVC (expectedHalfAt 0x6a) = false := by decide
private theorem hbase_6e : isRVC (expectedHalfAt 0x6e) = false := by decide
private theorem hbase_82 : isRVC (expectedHalfAt 0x82) = false := by decide
private theorem hbase_88 : isRVC (expectedHalfAt 0x88) = false := by decide
private theorem hbase_8c : isRVC (expectedHalfAt 0x8c) = false := by decide
private theorem hbase_90 : isRVC (expectedHalfAt 0x90) = false := by decide
private theorem hbase_a2 : isRVC (expectedHalfAt 0xa2) = false := by decide
private theorem hbase_a6 : isRVC (expectedHalfAt 0xa6) = false := by decide

def rootShaOffset (e : Lantern.Proofs.RISCV64.Contract.Env) : Nat := e.textBytes - shaImageSize

def fixEnv (e : Lantern.Proofs.RISCV64.Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.textBytes = textSize (rootShaOffset e) ∧
  e.base.toNat % 8 = 0 ∧
  e.calleeName = (fun a =>
    if a == e.base + 208#64 then "lantern_e1_hash2"
    else if a == shaEntry e.base (rootShaOffset e) then "crypto_sha256"
    else "") ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees ramWindowPred e.sail e.cpu ∧
  e.placed = CodePlaced e.base (rootShaOffset e) ∧
  e.imageRead = CodeLoaded e.base (rootShaOffset e) e.cpu.mem ∧
  e.canRead = ramWindowPred ∧
  e.canWrite = ramWindowPred ∧
  e.execRun = SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e))

structure RunEnv (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) : Prop where
  hfix : fixEnv e
  hadm : Admissible (argsList a) (spec.stackBound .riscv64 m a)
    (spec.readable m a) (spec.writable m a) e m
  hentry : spec.entry m a

private theorem runEnv_stackRAM {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    0x80000000 + 784 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := by
  have hsb : spec.stackBound .riscv64 m a = 784 := rfl
  simpa [hsb] using hr.hadm.stackRAM

private theorem sp1_ram {sp0 : Addr} (h : 0x80000000 + 784 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000) :
    0x80000000 + 592 ≤ (sp0 - 192#64).toNat ∧ (sp0 - 192#64).toNat ≤ 0x100000000 := by
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_toNat sp0 192 (by omega)]
  omega

private theorem sp1_al16 {sp0 : Addr} (hram : 0x80000000 + 784 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hal : sp0.toNat % 16 = 0) :
    (sp0 - 192#64).toNat % 16 = 0 := by
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_toNat sp0 192 (by omega)]
  omega

private theorem sp1_win {sp0 : Addr} (hram : 0x80000000 + 784 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (off size : Nat) (h1 : off + size ≤ 192) (hpos : 0 < size) :
    RAMWindow (sp0 - 192#64 + BitVec.ofNat 64 off) size := by
  unfold RAMWindow
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
      stack_sub_add_toNat sp0 192 off (by omega) (by omega)]
  exact ⟨by omega, by omega⟩

private theorem sp1_align {sp0 : Addr} (hram : 0x80000000 + 784 ≤ sp0.toNat ∧ sp0.toNat ≤ 0x100000000)
    (hal : sp0.toNat % 16 = 0) (off : Nat) (hoff : off ≤ 192) (hoff8 : off % 8 = 0) :
    (sp0 - 192#64 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
      stack_sub_add_toNat sp0 192 off (by omega) hoff]
  omega

private theorem codeLoaded_write64_caller {base sp0 : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base shaOffset mem) (hlo : 784 ≤ sp0.toNat)
    (hstkApart : ∀ p, Within (sp0 - 784#64).toNat 784 p → ¬Within base.toNat (textSize shaOffset) p)
    (hplaced : CodePlaced base shaOffset) (k : Nat) (hk : k + 8 ≤ 192) (v : BitVec 64) :
    CodeLoaded base shaOffset (store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v) := by
  apply CodeLoaded.congr hload _ hplaced.link
  intro i hi
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
      store64Mem_outside_sub mem sp0 192 k (by omega) hk v]
  intro j hj heq
  have hno := hplaced.full.noWrap
  have hmem_to : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show base.toNat + i < 2^64 by omega)]
  apply hstkApart (base + BitVec.ofNat 64 i) _ (by unfold Within; rw [hmem_to]; omega)
  unfold Within
  rw [show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl, stack_sub_toNat sp0 784 hlo,
      ← heq, stack_sub_add_toNat sp0 192 (k + j) (by omega) (by omega)]
  omega

private theorem within_sp1_of_buf32 {sp0 : Addr} (hlo : 784 ≤ sp0.toNat) (k : Nat) (hk : k + 32 ≤ 192)
    (p : Addr) (hp : Within ((sp0 - 192#64).toNat + k) 32 p) :
    Within (sp0 - 784#64).toNat 784 p := by
  unfold Within at hp ⊢
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_toNat sp0 192 (by omega)] at hp
  rw [show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl, stack_sub_toNat sp0 784 hlo]
  omega

private theorem sp1_toNat (sp0 : Addr) (hlo : 192 ≤ sp0.toNat) :
    (sp0 - 192#64).toNat = sp0.toNat - 192 :=
  stack_sub_toNat sp0 192 hlo

private theorem within_sp1_592_to_784 {sp0 : Addr} (hlo : 784 ≤ sp0.toNat) (p : Addr)
    (hp : Within (sp0 - 192#64 - 592#64).toNat 592 p) :
    Within (sp0 - 784#64).toNat 784 p := by
  unfold Within at hp ⊢
  have h1 : (sp0 - 192#64 - 592#64).toNat = sp0.toNat - 784 := by
    rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
        show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
        stack_sub_toNat (sp0 - BitVec.ofNat 64 192) 592 (by rw [stack_sub_toNat sp0 192 (by omega)]; omega),
        stack_sub_toNat sp0 192 (by omega)]
    omega
  have h2 : (sp0 - 784#64).toNat = sp0.toNat - 784 := by
    rw [show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl, stack_sub_toNat sp0 784 hlo]
  rw [h1] at hp; rw [h2]; omega

private theorem ramWindow_of_readPerm {e : Lantern.Proofs.RISCV64.Contract.Env}
    {r : Addr → Prop} (hcr : e.canRead = ramWindowPred)
    (hrp : ∀ p, r p → e.canRead p 1 = true) (b n : Nat) (hn : 0 < n) (hfit : Fits b n)
    (hr : ∀ j < n, r (addr (b + j))) : RAMWindow (addr b) n := by
  have hb0 : RAMWindow (addr b) 1 := by
    have h1 := hrp (addr b) (by simpa using hr 0 hn)
    rw [hcr, ramWindowPred, decide_eq_true_eq] at h1; exact h1
  have hbn : RAMWindow (addr (b + (n - 1))) 1 := by
    have h2 := hrp (addr (b + (n - 1))) (hr (n - 1) (by omega))
    rw [hcr, ramWindowPred, decide_eq_true_eq] at h2; exact h2
  unfold Fits at hfit
  have hto0 : (addr b).toNat = b := by
    unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hton : (addr (b + (n - 1))).toNat = b + (n - 1) := by
    unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := hb0.1; have h2 := hbn.2
  rw [hto0] at h1; rw [hton] at h2
  exact ⟨by rw [hto0]; exact h1, by rw [hto0]; omega⟩

private theorem readLE_congr (m₁ m₂ : Lantern.Reference.Memory) (base w off : Nat)
    (heq : ∀ j < w, m₁ (addr (base + off + j)) = m₂ (addr (base + off + j))) :
    readLE m₁ (base + off) w = readLE m₂ (base + off) w := by
  induction w generalizing off with
  | zero => rfl
  | succ w' ih =>
    unfold readLE
    have h0 : byteAt m₁ (base + off) = byteAt m₂ (base + off) :=
      UInt8.eq_of_toBitVec_eq (by simpa [byteAt] using heq 0 (by omega))
    have hrest : readLE m₁ (base + (off + 1)) w' = readLE m₂ (base + (off + 1)) w' :=
      ih (off + 1) (fun j hj => by
        rw [show base + (off + 1) + j = base + off + (j + 1) by omega]
        exact heq (j + 1) (by omega))
    rw [h0, show base + off + 1 = base + (off + 1) by omega, hrest]

private theorem within_784_iff_stack {e : Lantern.Proofs.RISCV64.Contract.Env}
    (hlo : 784 ≤ (e.cpu.reg 2#5).toNat) (hbd : e.bound = 784) (p : Addr) :
    Within (e.cpu.reg 2#5 - 784#64).toNat 784 p ↔ Lantern.Proofs.RISCV64.Contract.stack e p := by
  unfold Within Lantern.Proofs.RISCV64.Contract.stack
  rw [show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl,
      stack_sub_toNat _ 784 hlo, hbd, show (2 : Reg) = 2#5 from rfl]
  omega

private theorem and_not_one_eq_self (v : Addr) (hv : v.toNat % 2 = 0) :
    v &&& (~~~1#64) = v := by
  have h0 : v[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [hv]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hne : i = 0
  · subst hne; simp [h0]
  · have hmaskBit : (18446744073709551614#64 : BitVec 64)[i] = true := by revert hi hne; revert i; decide
    simp [hmaskBit]

private theorem cpuStep_utype (s : CPU) (imm : BitVec 20) (rd : Reg) :
    cpuStep s (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))) =
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64) := rfl
private theorem cpuStep_itype (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64) := rfl
private theorem cpuStep_itype_andi (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& imm.signExtend 64) := rfl
private theorem cpuStep_shiftiop_slli (s : CPU) (shamt : BitVec 6) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SLLI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 <<< shamt.toNat) := rfl
private theorem cpuStep_shiftiop_srli (s : CPU) (shamt : BitVec 6) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat) := rfl
private theorem cpuStep_rtype (s : CPU) (rs2 rs1 rd : Reg) :
    cpuStep s (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) =
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2) := rfl
private theorem cpuStep_jalr (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd))) =
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc := rfl
private theorem cpuStep_load8 (s : CPU) (imm : BitVec 12) (rs1 rd : Reg) :
    cpuStep s (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) =
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64)) := rfl
private theorem cpuStep_c_addi16sp (s : CPU) (nzimm : BitVec 6) :
    cpuStep s (.Make_instruction_C (.C_ADDI16SP nzimm)) =
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (nzimm +++ 0#4).signExtend 64) := rfl
private theorem cpuStep_c_addi4spn (s : CPU) (c : BitVec 3) (imm : BitVec 8) :
    cpuStep s (.Make_instruction_C (.C_ADDI4SPN (cregidx.Cregidx c, imm))) =
      cpuPut (cpuAdvance s 2) (BitVec.ofNat 5 (8 + c.toNat)) (s.reg 2#5 + (0#2 +++ (imm +++ 0#2)).zeroExtend 64) := rfl
private theorem cpuStep_c_li (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LI (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64) := rfl
private theorem cpuStep_c_addi (s : CPU) (imm : BitVec 6) (rsd : Reg) :
    cpuStep s (.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))) =
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64) := rfl
private theorem cpuStep_c_mv (s : CPU) (rd rs2 : Reg) :
    cpuStep s (.Make_instruction_C (.C_MV (.Regidx rd, .Regidx rs2))) =
      cpuPut (cpuAdvance s 2) rd (s.reg rs2) := rfl
private theorem cpuStep_c_ldsp (s : CPU) (imm : BitVec 6) (rd : Reg) :
    cpuStep s (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) =
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64)) := rfl
private theorem cpuStep_c_sdsp (s : CPU) (imm : BitVec 6) (rs2 : Reg) :
    cpuStep s (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) =
      { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) } := rfl
private theorem cpuStep_c_jr (s : CPU) (rs1 : Reg) :
    cpuStep s (.Make_instruction_C (.C_JR (.Regidx rs1))) = { s with pc := s.reg rs1 } := rfl

private theorem read64Mem_outside_tree {mem m : Lantern.Reference.Memory} {sp0 : Addr} {tree off : Nat}
    (hout : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → mem p = m p)
    (_hlo : 784 ≤ sp0.toNat) (hfit : Fits tree 1032) (hoff : off + 8 ≤ 1032)
    (htreeApart : ∀ p, Within (sp0 - 784#64).toNat 784 p → ¬Within tree 1032 p) :
    read64Mem mem (addr tree + BitVec.ofNat 64 off) =
      read64Mem m (addr tree + BitVec.ofNat 64 off) := by
  have hbyte (j : Nat) (hj : j < 8) :
      mem (addr tree + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        m (addr tree + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    apply hout
    intro hstk
    apply htreeApart _ hstk
    rw [BitVec.add_assoc, bv_ofNat_add, addr_add_nat tree (off + j) (by unfold Fits at hfit; omega)]
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
  simp only [read64Mem]
  rw [b7, b6, b5, b4, b3, b2, b1, b0]

private theorem bv8_append_toNat {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi.append lo).toNat = hi.toNat * 256 + lo.toNat := by
  change (hi +++ lo).toNat = hi.toNat * 256 + lo.toNat
  have hEq : hi +++ lo = (hi.setWidth (n + 8) <<< 8) ||| lo.setWidth (n + 8) := by
    apply BitVec.eq_of_getElem_eq
    intro k hk
    rw [BitVec.getElem_or, BitVec.getElem_append, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth, BitVec.getElem_setWidth]
    by_cases h8 : k < 8
    · simp [h8, BitVec.getLsbD_eq_getElem]
    · have hLo : lo.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      have hk' : k - 8 < n := by omega
      simp [h8, hLo, BitVec.getLsbD_eq_getElem, hk']
  have hAnd : (hi.setWidth (n + 8) <<< 8) &&& lo.setWidth (n + 8) = 0 := by
    apply BitVec.eq_of_getElem_eq
    intro k hk
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    by_cases h8 : k < 8
    · simp [h8]
    · have hLo : lo.getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h8, hLo]
  have hAdd := BitVec.add_eq_or_of_and_eq_zero _ _ hAnd
  rw [hEq, ← hAdd, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  have hHi : hi.toNat < 2 ^ n := hi.isLt
  have hLo : lo.toNat < 256 := lo.isLt
  have hPowLe : 2 ^ n ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPowLo : 256 ≤ 2 ^ (n + 8) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hHiLt : hi.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hHi hPowLe
  have hLoLt : lo.toNat < 2 ^ (n + 8) := Nat.lt_of_lt_of_le hLo hPowLo
  have hMulLt : hi.toNat * 256 < 2 ^ (n + 8) := by
    rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
    exact Nat.mul_lt_mul_of_pos_right hHi (by decide)
  have hPowSum : hi.toNat * 256 + lo.toNat < 2 ^ (n + 8) := by
    calc hi.toNat * 256 + lo.toNat < hi.toNat * 256 + 256 := Nat.add_lt_add_left hLo _
      _ = (hi.toNat + 1) * 256 := by omega
      _ ≤ 2 ^ n * 256 := Nat.mul_le_mul_right 256 hHi
      _ = 2 ^ (n + 8) := by rw [Nat.pow_add, show 2 ^ 8 = 256 by decide]
  rw [Nat.mod_eq_of_lt hHiLt, Nat.mod_eq_of_lt hLoLt,
    Nat.shiftLeft_eq, show 2 ^ 8 = 256 by decide,
    Nat.mod_eq_of_lt hMulLt, Nat.mod_eq_of_lt hPowSum]

private theorem readLE_lt_pow (m : Lantern.Reference.Memory) (a : Nat) : ∀ w, readLE m a w < 256 ^ w
  | 0 => by simp [readLE]
  | w + 1 => by
    unfold readLE
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have hr := readLE_lt_pow m (a + 1) w
    rw [Nat.pow_succ']
    omega

private theorem read64Mem_toNat_eq_readLE (m : Lantern.Reference.Memory) (ptr : Nat) (hfit : Fits ptr 8) :
    (read64Mem m (addr ptr)).toNat = readLE m ptr 8 := by
  unfold Fits at hfit
  have hbyte (j : Nat) (hj : j < 8) :
      (m (addr ptr + BitVec.ofNat 64 j)).toNat = (byteAt m (ptr + j)).toNat := by
    rw [addr_add_nat ptr j (by omega)]; rfl
  have b0 := hbyte 0 (by omega); have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega); have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega); have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega); have b7 := hbyte 7 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at b0
  unfold read64Mem
  repeat unfold readLE
  rw [bv8_append_toNat, bv8_append_toNat, bv8_append_toNat, bv8_append_toNat,
      bv8_append_toNat, bv8_append_toNat, bv8_append_toNat]
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3, b4, b5, b6, b7]
  omega

private theorem holdsBytes_congr {m1 m2 : Lantern.Reference.Memory} {a : Nat} {bs : ByteArray}
    (h : HoldsBytes m1 a bs)
    (heq : ∀ j < bs.size, m2 (addr (a + j)) = m1 (addr (a + j))) :
    HoldsBytes m2 a bs := by
  intro j
  have hj := j.isLt
  change byteAt m2 (a + j.val) = bs[j]
  have hb : byteAt m2 (a + j.val) = byteAt m1 (a + j.val) :=
    UInt8.eq_of_toBitVec_eq (heq j.val hj)
  rw [hb]
  exact h j

private theorem bytesAt_congr {m1 m2 : Lantern.Reference.Memory} {a n : Nat}
    (heq : ∀ j < n, m1 (addr (a + j)) = m2 (addr (a + j))) :
    bytesAt m1 a n = bytesAt m2 a n := by
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 _hi2
    have hi : i < n := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    exact UInt8.eq_of_toBitVec_eq (heq i hi)

private theorem bytesAt_eq_of_holdsBytes {m : Lantern.Reference.Memory} {a : Nat} {bs : ByteArray}
    (h : HoldsBytes m a bs) :
    bytesAt m a bs.size = bs := by
  unfold bytesAt
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi1 _hi2
    have hi : i < bs.size := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    apply UInt8.eq_of_toBitVec_eq
    have hfi := h ⟨i, hi⟩
    change byteAt m (a + i) = bs[i]'hi at hfi
    exact congrArg UInt8.toBitVec hfi

private theorem store64Mem_byte_hit (mem : Lantern.Reference.Memory) (base : Nat) (hfit : Fits base 8)
    (v : BitVec 64) (j : Nat) (hj : j < 8) :
    store64Mem mem (addr base) v (addr (base + j)) = v.extractLsb' (8 * j) 8 :=
  store64Mem_byte mem base v hfit j hj

private theorem store64Mem_byte_outside_nat (mem : Lantern.Reference.Memory) (base : Nat) (hfit : Fits base 8)
    (v : BitVec 64) (q : Nat) (hq : q < base ∨ base + 8 ≤ q) (hq2 : q < 2 ^ 64) :
    store64Mem mem (addr base) v (addr q) = mem (addr q) := by
  apply store64Mem_outside mem base v hfit
  unfold Within addr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq2]
  omega

private theorem holdsBytes_zero32_of_stores (mem : Lantern.Reference.Memory) (base : Nat) (hfit : Fits base 32) :
    HoldsBytes
      (store64Mem (store64Mem (store64Mem (store64Mem mem (addr base) 0#64)
        (addr base + 8#64) 0#64) (addr base + 16#64) 0#64) (addr base + 24#64) 0#64)
      base ⟨Array.replicate 32 0⟩ := by
  unfold Fits at hfit
  have ha8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by omega)
  have ha16 : addr base + 16#64 = addr (base + 16) := addr_add_nat base 16 (by omega)
  have ha24 : addr base + 24#64 = addr (base + 24) := addr_add_nat base 24 (by omega)
  rw [ha8, ha16, ha24]
  intro ⟨j, hj⟩
  change byteAt _ (base + j) = (⟨Array.replicate 32 0⟩ : ByteArray)[j]'hj
  have hj32 : j < 32 := by simpa [ByteArray.size] using hj
  have hrep : (⟨Array.replicate 32 0⟩ : ByteArray)[j]'hj = (0 : UInt8) := by
    change (Array.replicate 32 (0 : UInt8))[j]'hj = 0; simp
  rw [hrep]
  apply UInt8.eq_of_toBitVec_eq
  dsimp only [byteAt]
  by_cases h24 : 24 ≤ j
  · have hadd : base + j = (base + 24) + (j - 24) := by omega
    rw [hadd, store64Mem_byte_hit _ (base + 24) (by unfold Fits; omega) 0#64 (j - 24) (by omega)]
    rcases (by omega : j - 24 = 0 ∨ j - 24 = 1 ∨ j - 24 = 2 ∨ j - 24 = 3 ∨
      j - 24 = 4 ∨ j - 24 = 5 ∨ j - 24 = 6 ∨ j - 24 = 7) with
      h | h | h | h | h | h | h | h <;> simp [h]
  · rw [store64Mem_byte_outside_nat _ (base + 24) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
    by_cases h16 : 16 ≤ j
    · have hadd : base + j = (base + 16) + (j - 16) := by omega
      rw [hadd, store64Mem_byte_hit _ (base + 16) (by unfold Fits; omega) 0#64 (j - 16) (by omega)]
      rcases (by omega : j - 16 = 0 ∨ j - 16 = 1 ∨ j - 16 = 2 ∨ j - 16 = 3 ∨
        j - 16 = 4 ∨ j - 16 = 5 ∨ j - 16 = 6 ∨ j - 16 = 7) with
        h | h | h | h | h | h | h | h <;> simp [h]
    · rw [store64Mem_byte_outside_nat _ (base + 16) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
      by_cases h8 : 8 ≤ j
      · have hadd : base + j = (base + 8) + (j - 8) := by omega
        rw [hadd, store64Mem_byte_hit _ (base + 8) (by unfold Fits; omega) 0#64 (j - 8) (by omega)]
        rcases (by omega : j - 8 = 0 ∨ j - 8 = 1 ∨ j - 8 = 2 ∨ j - 8 = 3 ∨
          j - 8 = 4 ∨ j - 8 = 5 ∨ j - 8 = 6 ∨ j - 8 = 7) with
          h | h | h | h | h | h | h | h <;> simp [h]
      · rw [store64Mem_byte_outside_nat _ (base + 8) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
        rw [store64Mem_byte_hit _ base (by unfold Fits; omega) 0#64 j (by omega)]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          h | h | h | h | h | h | h | h <;> simp [h]

private theorem holdsBytes_u64WordBytes_of_stores (mem : Lantern.Reference.Memory) (base : Nat) (hfit : Fits base 32)
    (v : BitVec 64) :
    HoldsBytes
      (store64Mem (store64Mem (store64Mem (store64Mem mem (addr base) v)
        (addr base + 8#64) 0#64) (addr base + 16#64) 0#64) (addr base + 24#64) 0#64)
      base (DepositTreeRoot.u64WordBytes v.toNat) := by
  unfold Fits at hfit
  have ha8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by omega)
  have ha16 : addr base + 16#64 = addr (base + 16) := addr_add_nat base 16 (by omega)
  have ha24 : addr base + 24#64 = addr (base + 24) := addr_add_nat base 24 (by omega)
  rw [ha8, ha16, ha24]
  intro ⟨j, hj⟩
  change byteAt _ (base + j) = (DepositTreeRoot.u64WordBytes v.toNat)[j]'hj
  have hj32 : j < 32 := by simpa [DepositTreeRoot.u64WordBytes_size] using hj
  have hbyte : (DepositTreeRoot.u64WordBytes v.toNat)[j]'hj =
      if j < 8 then UInt8.ofNat (v.toNat / 256 ^ j) else 0 := by
    unfold DepositTreeRoot.u64WordBytes Lantern.Reference.u64Bytes
    have h8 : (⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray).size = 8 :=
      Array.size_ofFn
    have h24 : (⟨Array.replicate 24 (0 : UInt8)⟩ : ByteArray).size = 24 :=
      Array.size_replicate
    have hjApp : j < ((⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray) ++
        ⟨Array.replicate 24 (0 : UInt8)⟩).size := by
      rw [ByteArray.size_append, h8, h24]; exact hj32
    by_cases hj8 : j < 8
    · simp only [hj8, ↓reduceIte]
      change ((⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray) ++
        ⟨Array.replicate 24 (0 : UInt8)⟩)[j]'hjApp = _
      rw [ByteArray.getElem_append_left (by rw [h8]; omega)]
      change (Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val))[j]'(by rw [Array.size_ofFn]; exact hj8) = _
      simp
    · simp only [hj8, ↓reduceIte]
      change ((⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray) ++
        ⟨Array.replicate 24 (0 : UInt8)⟩)[j]'hjApp = _
      have hge8 : (⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray).size ≤ j := by
        rw [h8]; omega
      rw [ByteArray.getElem_append_right hge8]
      simp only [h8]
      change (Array.replicate 24 (0 : UInt8))[j - 8]'(by rw [Array.size_replicate]; omega) = 0
      simp
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte] at hbyte
    apply UInt8.eq_of_toBitVec_eq
    apply Eq.trans _ (congrArg UInt8.toBitVec hbyte).symm
    dsimp only [byteAt]
    rw [store64Mem_byte_outside_nat _ (base + 24) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
    rw [store64Mem_byte_outside_nat _ (base + 16) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
    rw [store64Mem_byte_outside_nat _ (base + 8) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
    rw [store64Mem_byte_hit mem base (by unfold Fits; omega) v j hj8]
    apply BitVec.eq_of_toNat_eq
    have hpow : 2 ^ (8 * j) = 256 ^ j := by
      rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]
    have hex : (v.extractLsb' (8 * j) 8).toNat = (v.toNat / 2 ^ (8 * j)) % 2 ^ 8 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    rw [hex, hpow]
    rfl
  · simp only [hj8, ↓reduceIte] at hbyte
    rw [hbyte]
    apply UInt8.eq_of_toBitVec_eq
    dsimp only [byteAt]
    by_cases h24 : 24 ≤ j
    · have hadd : base + j = (base + 24) + (j - 24) := by omega
      rw [hadd, store64Mem_byte_hit _ (base + 24) (by unfold Fits; omega) 0#64 (j - 24) (by omega)]
      rcases (by omega : j - 24 = 0 ∨ j - 24 = 1 ∨ j - 24 = 2 ∨ j - 24 = 3 ∨
        j - 24 = 4 ∨ j - 24 = 5 ∨ j - 24 = 6 ∨ j - 24 = 7) with
        h | h | h | h | h | h | h | h <;> simp [h]
    · rw [store64Mem_byte_outside_nat _ (base + 24) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
      by_cases h16 : 16 ≤ j
      · have hadd : base + j = (base + 16) + (j - 16) := by omega
        rw [hadd, store64Mem_byte_hit _ (base + 16) (by unfold Fits; omega) 0#64 (j - 16) (by omega)]
        rcases (by omega : j - 16 = 0 ∨ j - 16 = 1 ∨ j - 16 = 2 ∨ j - 16 = 3 ∨
          j - 16 = 4 ∨ j - 16 = 5 ∨ j - 16 = 6 ∨ j - 16 = 7) with
          h | h | h | h | h | h | h | h <;> simp [h]
      · rw [store64Mem_byte_outside_nat _ (base + 16) (by unfold Fits; omega) 0#64 (base + j) (by omega) (by omega)]
        have hadd : base + j = (base + 8) + (j - 8) := by omega
        rw [hadd, store64Mem_byte_hit _ (base + 8) (by unfold Fits; omega) 0#64 (j - 8) (by omega)]
        rcases (by omega : j - 8 = 0 ∨ j - 8 = 1 ∨ j - 8 = 2 ∨ j - 8 = 3 ∨
          j - 8 = 4 ∨ j - 8 = 5 ∨ j - 8 = 6 ∨ j - 8 = 7) with
          h | h | h | h | h | h | h | h <;> simp [h]

private theorem holdsBytes_store64_caller_disjoint {mem : Lantern.Reference.Memory} {sp0 : Addr}
    {ptr : Nat} {bs : ByteArray} (h : HoldsBytes mem ptr bs)
    (hlo : 192 ≤ sp0.toNat) (k : Nat) (hk : k + 8 ≤ 192) (v : BitVec 64)
    (hdisj : ∀ j < bs.size, ptr + j < sp0.toNat - 192 + k ∨ sp0.toNat - 192 + k + 8 ≤ ptr + j)
    (hfit_bs : Fits ptr bs.size) :
    HoldsBytes (store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v) ptr bs := by
  apply holdsBytes_congr h
  intro j hj
  rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
      addr_sub_add_eq sp0 192 k hlo (by omega)]
  have hfit_k : Fits (sp0.toNat - 192 + k) 8 := by have := sp0.isLt; unfold Fits; omega
  have hlt_q : ptr + j < 2 ^ 64 := by unfold Fits at hfit_bs; omega
  exact store64Mem_byte_outside_nat mem (sp0.toNat - 192 + k) hfit_k v (ptr + j) (hdisj j hj) hlt_q

private structure SavedSlots (mem : Lantern.Reference.Memory) (sp0 : Addr) (cpu0 : CPU) : Prop where
  ra : read64Mem mem (sp0 - 192#64 + 96#64) = cpu0.reg 1#5
  s1 : read64Mem mem (sp0 - 192#64 + 104#64) = cpu0.reg 9#5
  s2 : read64Mem mem (sp0 - 192#64 + 112#64) = cpu0.reg 18#5
  s3 : read64Mem mem (sp0 - 192#64 + 120#64) = cpu0.reg 19#5
  s4 : read64Mem mem (sp0 - 192#64 + 128#64) = cpu0.reg 20#5
  s5 : read64Mem mem (sp0 - 192#64 + 136#64) = cpu0.reg 21#5
  s6 : read64Mem mem (sp0 - 192#64 + 144#64) = cpu0.reg 22#5
  s7 : read64Mem mem (sp0 - 192#64 + 152#64) = cpu0.reg 23#5
  s8 : read64Mem mem (sp0 - 192#64 + 160#64) = cpu0.reg 24#5
  s9 : read64Mem mem (sp0 - 192#64 + 168#64) = cpu0.reg 25#5
  s10 : read64Mem mem (sp0 - 192#64 + 176#64) = cpu0.reg 26#5

private theorem savedSlots_store_lt96 {mem : Lantern.Reference.Memory} {sp0 : Addr} {cpu0 : CPU}
    (hs : SavedSlots mem sp0 cpu0) (hlo : 192 ≤ sp0.toNat) (k : Nat) (hk : k + 8 ≤ 96) (v : BitVec 64) :
    SavedSlots (store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v) sp0 cpu0 := by
  have hr (q : Nat) (hq1 : 96 ≤ q) (hq2 : q + 8 ≤ 192) :
      read64Mem (store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v) (sp0 - 192#64 + BitVec.ofNat 64 q) =
      read64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 q) := by
    rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl]
    exact read64Mem_store64Mem_disjoint_sub mem sp0 192 k q hlo (by omega) hq2 (Or.inl (by omega)) v
  refine
    { ra := by rw [show (96#64 : Addr) = BitVec.ofNat 64 96 from rfl, hr 96 (by omega) (by omega)]; exact hs.ra
      s1 := by rw [show (104#64 : Addr) = BitVec.ofNat 64 104 from rfl, hr 104 (by omega) (by omega)]; exact hs.s1
      s2 := by rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl, hr 112 (by omega) (by omega)]; exact hs.s2
      s3 := by rw [show (120#64 : Addr) = BitVec.ofNat 64 120 from rfl, hr 120 (by omega) (by omega)]; exact hs.s3
      s4 := by rw [show (128#64 : Addr) = BitVec.ofNat 64 128 from rfl, hr 128 (by omega) (by omega)]; exact hs.s4
      s5 := by rw [show (136#64 : Addr) = BitVec.ofNat 64 136 from rfl, hr 136 (by omega) (by omega)]; exact hs.s5
      s6 := by rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl, hr 144 (by omega) (by omega)]; exact hs.s6
      s7 := by rw [show (152#64 : Addr) = BitVec.ofNat 64 152 from rfl, hr 152 (by omega) (by omega)]; exact hs.s7
      s8 := by rw [show (160#64 : Addr) = BitVec.ofNat 64 160 from rfl, hr 160 (by omega) (by omega)]; exact hs.s8
      s9 := by rw [show (168#64 : Addr) = BitVec.ofNat 64 168 from rfl, hr 168 (by omega) (by omega)]; exact hs.s9
      s10 := by rw [show (176#64 : Addr) = BitVec.ofNat 64 176 from rfl, hr 176 (by omega) (by omega)]; exact hs.s10 }

private theorem savedSlots_outside {mem1 mem2 : Lantern.Reference.Memory} {sp0 : Addr} {cpu0 : CPU}
    (hs : SavedSlots mem1 sp0 cpu0) (hlo : 784 ≤ sp0.toNat)
    (heq : ∀ p, sp0.toNat - 192 + 96 ≤ p.toNat → p.toNat < sp0.toNat - 192 + 184 → mem2 p = mem1 p) :
    SavedSlots mem2 sp0 cpu0 := by
  have hr (q : Nat) (hq1 : 96 ≤ q) (hq2 : q + 8 ≤ 184) :
      read64Mem mem2 (sp0 - 192#64 + BitVec.ofNat 64 q) =
      read64Mem mem1 (sp0 - 192#64 + BitVec.ofNat 64 q) := by
    have hb (j : Nat) (hj : j < 8) :
        mem2 (sp0 - 192#64 + BitVec.ofNat 64 q + BitVec.ofNat 64 j) =
        mem1 (sp0 - 192#64 + BitVec.ofNat 64 q + BitVec.ofNat 64 j) := by
      apply heq
      · rw [BitVec.add_assoc, bv_ofNat_add, show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
            stack_sub_add_toNat sp0 192 (q + j) (by omega) (by omega)]
        omega
      · rw [BitVec.add_assoc, bv_ofNat_add, show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
            stack_sub_add_toNat sp0 192 (q + j) (by omega) (by omega)]
        omega
    have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
    have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
    have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at b0
    simp only [read64Mem]; rw [b7, b6, b5, b4, b3, b2, b1, b0]
  refine
    { ra := by rw [show (96#64 : Addr) = BitVec.ofNat 64 96 from rfl, hr 96 (by omega) (by omega)]; exact hs.ra
      s1 := by rw [show (104#64 : Addr) = BitVec.ofNat 64 104 from rfl, hr 104 (by omega) (by omega)]; exact hs.s1
      s2 := by rw [show (112#64 : Addr) = BitVec.ofNat 64 112 from rfl, hr 112 (by omega) (by omega)]; exact hs.s2
      s3 := by rw [show (120#64 : Addr) = BitVec.ofNat 64 120 from rfl, hr 120 (by omega) (by omega)]; exact hs.s3
      s4 := by rw [show (128#64 : Addr) = BitVec.ofNat 64 128 from rfl, hr 128 (by omega) (by omega)]; exact hs.s4
      s5 := by rw [show (136#64 : Addr) = BitVec.ofNat 64 136 from rfl, hr 136 (by omega) (by omega)]; exact hs.s5
      s6 := by rw [show (144#64 : Addr) = BitVec.ofNat 64 144 from rfl, hr 144 (by omega) (by omega)]; exact hs.s6
      s7 := by rw [show (152#64 : Addr) = BitVec.ofNat 64 152 from rfl, hr 152 (by omega) (by omega)]; exact hs.s7
      s8 := by rw [show (160#64 : Addr) = BitVec.ofNat 64 160 from rfl, hr 160 (by omega) (by omega)]; exact hs.s8
      s9 := by rw [show (168#64 : Addr) = BitVec.ofNat 64 168 from rfl, hr 168 (by omega) (by omega)]; exact hs.s9
      s10 := by rw [show (176#64 : Addr) = BitVec.ofNat 64 176 from rfl, hr 176 (by omega) (by omega)]; exact hs.s10 }

/-! ## Section 3: Concrete Event Sequences & Event Property Helpers -/

private def prologueEvents (base sp0 : Addr) (treePtr : Nat) : List Event :=
  let sp1 := sp0 - 192#64
  [ { pc := base + 0#64,  sp := sp0, accesses := [], target := none },
    { pc := base + 2#64,  sp := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩], target := none },
    { pc := base + 4#64,  sp := sp1, accesses := [⟨true, sp1 + 104#64, 8⟩], target := none },
    { pc := base + 6#64,  sp := sp1, accesses := [⟨true, sp1 + 112#64, 8⟩], target := none },
    { pc := base + 8#64,  sp := sp1, accesses := [⟨true, sp1 + 120#64, 8⟩], target := none },
    { pc := base + 10#64, sp := sp1, accesses := [⟨true, sp1 + 128#64, 8⟩], target := none },
    { pc := base + 12#64, sp := sp1, accesses := [⟨true, sp1 + 136#64, 8⟩], target := none },
    { pc := base + 14#64, sp := sp1, accesses := [⟨true, sp1 + 144#64, 8⟩], target := none },
    { pc := base + 16#64, sp := sp1, accesses := [⟨true, sp1 + 152#64, 8⟩], target := none },
    { pc := base + 18#64, sp := sp1, accesses := [⟨true, sp1 + 160#64, 8⟩], target := none },
    { pc := base + 20#64, sp := sp1, accesses := [⟨true, sp1 + 168#64, 8⟩], target := none },
    { pc := base + 22#64, sp := sp1, accesses := [⟨true, sp1 + 176#64, 8⟩], target := none },
    { pc := base + 24#64, sp := sp1, accesses := [], target := none },
    { pc := base + 26#64, sp := sp1, accesses := [], target := none },
    { pc := base + 28#64, sp := sp1, accesses := [⟨true, sp1 + 0#64, 8⟩], target := none },
    { pc := base + 30#64, sp := sp1, accesses := [⟨true, sp1 + 8#64, 8⟩], target := none },
    { pc := base + 32#64, sp := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
    { pc := base + 34#64, sp := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩], target := none },
    { pc := base + 36#64, sp := sp1, accesses := [⟨true, sp1 + 32#64, 8⟩], target := none },
    { pc := base + 38#64, sp := sp1, accesses := [⟨true, sp1 + 40#64, 8⟩], target := none },
    { pc := base + 40#64, sp := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩], target := none },
    { pc := base + 42#64, sp := sp1, accesses := [⟨true, sp1 + 56#64, 8⟩], target := none },
    { pc := base + 44#64, sp := sp1, accesses := [⟨false, addr treePtr + 0#64, 8⟩], target := none },
    { pc := base + 48#64, sp := sp1, accesses := [], target := none } ]

private def iterPreEvents (base sp0 : Addr) (odd : Bool) : List Event :=
  let sp1 := sp0 - 192#64
  [ { pc := base + 50#64, sp := sp1, accesses := [], target := none },
    { pc := base + 54#64, sp := sp1, accesses := [], target := none },
    { pc := base + 58#64, sp := sp1, accesses := [], target := none },
    { pc := base + 60#64, sp := sp1, accesses := [], target := none },
    { pc := base + 62#64, sp := sp1, accesses := [], target := none },
    { pc := base + 66#64, sp := sp1, accesses := [], target := none } ] ++
  (if odd then [] else
    [ { pc := base + 70#64, sp := sp1, accesses := [], target := none },
      { pc := base + 72#64, sp := sp1, accesses := [], target := none } ]) ++
  [ { pc := base + 74#64, sp := sp1, accesses := [], target := none },
    { pc := base + 76#64, sp := sp1, accesses := [], target := none },
    { pc := base + 80#64, sp := sp1, accesses := [], target := some (base + 208#64) } ]

private def iterMidEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 192#64
  [ { pc := base + 100#64, sp := sp1, accesses := [], target := none },
    { pc := base + 102#64, sp := sp1, accesses := [], target := none },
    { pc := base + 104#64, sp := sp1, accesses := [], target := none },
    { pc := base + 106#64, sp := sp1, accesses := [], target := none },
    { pc := base + 110#64, sp := sp1, accesses := [], target := some (base + 208#64) } ]

private def iterPostEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 192#64
  [ { pc := base + 130#64,  sp := sp1, accesses := [], target := none },
    { pc := base + 134#64, sp := sp1, accesses := [], target := none },
    { pc := base + 136#64, sp := sp1, accesses := [], target := none },
    { pc := base + 140#64, sp := sp1, accesses := [], target := none } ]

private def epiloguePreEvents (base sp0 : Addr) (treePtr : Nat) : List Event :=
  let sp1 := sp0 - 192#64
  [ { pc := base + 144#64, sp := sp1, accesses := [⟨false, addr treePtr + 0#64, 8⟩], target := none },
    { pc := base + 148#64, sp := sp1, accesses := [⟨true, sp1 + 64#64, 8⟩], target := none },
    { pc := base + 150#64, sp := sp1, accesses := [⟨true, sp1 + 72#64, 8⟩], target := none },
    { pc := base + 152#64, sp := sp1, accesses := [⟨true, sp1 + 80#64, 8⟩], target := none },
    { pc := base + 154#64, sp := sp1, accesses := [⟨true, sp1 + 88#64, 8⟩], target := none },
    { pc := base + 156#64, sp := sp1, accesses := [], target := none },
    { pc := base + 158#64, sp := sp1, accesses := [], target := none },
    { pc := base + 160#64, sp := sp1, accesses := [], target := none },
    { pc := base + 162#64, sp := sp1, accesses := [], target := none },
    { pc := base + 166#64, sp := sp1, accesses := [], target := some (base + 208#64) } ]

private def epiloguePostEvents (base sp0 : Addr) : List Event :=
  let sp1 := sp0 - 192#64
  [ { pc := base + 170#64, sp := sp1, accesses := [], target := none },
    { pc := base + 172#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none },
    { pc := base + 174#64, sp := sp1, accesses := [⟨false, sp1 + 104#64, 8⟩], target := none },
    { pc := base + 176#64, sp := sp1, accesses := [⟨false, sp1 + 112#64, 8⟩], target := none },
    { pc := base + 178#64, sp := sp1, accesses := [⟨false, sp1 + 120#64, 8⟩], target := none },
    { pc := base + 180#64, sp := sp1, accesses := [⟨false, sp1 + 128#64, 8⟩], target := none },
    { pc := base + 182#64, sp := sp1, accesses := [⟨false, sp1 + 136#64, 8⟩], target := none },
    { pc := base + 184#64, sp := sp1, accesses := [⟨false, sp1 + 144#64, 8⟩], target := none },
    { pc := base + 186#64, sp := sp1, accesses := [⟨false, sp1 + 152#64, 8⟩], target := none },
    { pc := base + 188#64, sp := sp1, accesses := [⟨false, sp1 + 160#64, 8⟩], target := none },
    { pc := base + 190#64, sp := sp1, accesses := [⟨false, sp1 + 168#64, 8⟩], target := none },
    { pc := base + 192#64, sp := sp1, accesses := [⟨false, sp1 + 176#64, 8⟩], target := none },
    { pc := base + 194#64, sp := sp1, accesses := [], target := none },
    { pc := base + 196#64, sp := sp0, accesses := [], target := none } ]

private def loopEvents (base sp0 : Addr) (shaOffset : Nat) (treePtr count h : Nat) : List (CPU × CPU) → List Event
  | [] => []
  | (ss1, ss2) :: rest =>
    let odd := decide ((count >>> h) % 2 = 1)
    let sp1 := sp0 - 192#64
    let leftPtr := if odd then treePtr + 8 + 32 * h else sp1.toNat
    let rightPtr := if odd then sp1.toNat else sp1.toNat + 32
    iterPreEvents base sp0 odd ++
    (preShaEvents (base + 208#64) (shaEntry base shaOffset) sp1 leftPtr rightPtr ++
     Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss1 64 ++
     Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp1) ++
    copyEvents base sp1 .node ++ iterMidEvents base sp0 ++
    (preShaEvents (base + 208#64) (shaEntry base shaOffset) sp1 (sp1.toNat + 32) (sp1.toNat + 32) ++
     Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ss2 64 ++
     Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp1) ++
    copyEvents base sp1 .zero ++ iterPostEvents base sp0 ++
    loopEvents base sp0 shaOffset treePtr count (h + 1) rest

private def fullEvents (base sp0 : Addr) (shaOffset : Nat) (treePtr count : Nat) (ssList : List (CPU × CPU)) (ssEpi : CPU) : List Event :=
  let sp1 := sp0 - 192#64
  prologueEvents base sp0 treePtr ++
  loopEvents base sp0 shaOffset treePtr count 0 ssList ++
  epiloguePreEvents base sp0 treePtr ++
  (preShaEvents (base + 208#64) (shaEntry base shaOffset) sp1 sp1.toNat (sp1.toNat + 64) ++
   Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart base shaOffset) ssEpi 64 ++
   Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (base + 208#64) sp1) ++
  epiloguePostEvents base sp0


/-! ## Section 4: `LoopInv`, `CallRecord`, and `caller_prologue` (`i00..i23`) -/

private structure LoopInv (e : Lantern.Proofs.RISCV64.Contract.Env)
    (m : Lantern.Reference.Memory) (a : Args) (h : Nat) (s : CPU) : Prop where
  pc : s.pc = e.base + BitVec.ofNat 64 (if h < 32 then 50 else 144)
  sp : s.reg 2#5 = e.cpu.reg 2#5 - 192#64
  gp_reg : s.reg 3#5 = e.cpu.reg 3#5
  tp_reg : s.reg 4#5 = e.cpu.reg 4#5
  s0_fp : s.reg 8#5 = e.cpu.reg 8#5
  s11_reg : s.reg 27#5 = e.cpu.reg 27#5
  s2 : s.reg 18#5 = addr a.tree
  s3 : s.reg 19#5 = addr a.out
  s4 : s.reg 20#5 = BitVec.ofNat 64 (DepositTreeRoot.countAt m a.tree >>> h)
  s7 : s.reg 23#5 = BitVec.ofNat 64 h
  saved : SavedSlots s.mem (e.cpu.reg 2#5) e.cpu
  loaded : CodeLoaded e.base (rootShaOffset e) s.mem
  outside : ∀ p, ¬Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → s.mem p = m p
  node : HoldsBytes s.mem (e.cpu.reg 2#5 - 192#64).toNat (DepositTreeRoot.loopRun m a.tree h).1
  zero : HoldsBytes s.mem ((e.cpu.reg 2#5 - 192#64).toNat + 32) (DepositTreeRoot.loopRun m a.tree h).2.1

private structure CallRecord (base sp0 : Addr) (shaOffset : Nat) (m : Lantern.Reference.Memory) (a : Args) (h : Nat)
    (ssPair : CPU × CPU) : Prop where
  ce1 : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
    (toCryptoCPU ssPair.1 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
    ((if decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1) then
        bytesAt m (a.tree + 8 + 32 * h) 32
      else (DepositTreeRoot.loopRun m a.tree h).1) ++
     (if decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1) then
        (DepositTreeRoot.loopRun m a.tree h).1
      else (DepositTreeRoot.loopRun m a.tree h).2.1))
  ss1_pc : ssPair.1.pc = shaEntry base shaOffset
  ss1_ra : ssPair.1.reg 1#5 = base + 314#64
  ss1_sp : ssPair.1.reg 2#5 = sp0 - 192#64 - 112#64
  ss1_a0 : ssPair.1.reg 10#5 = sp0 - 192#64 - 112#64 + 8#64
  ss1_a1 : ssPair.1.reg 11#5 = addr ((sp0 - 192#64).toNat + 64)
  ss1_off : read64Mem ssPair.1.mem (ssPair.1.reg 10#5 + 8#64) = 24#64
  ce2 : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
    (toCryptoCPU ssPair.2 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
    ((DepositTreeRoot.loopRun m a.tree h).2.1 ++ (DepositTreeRoot.loopRun m a.tree h).2.1)
  ss2_pc : ssPair.2.pc = shaEntry base shaOffset
  ss2_ra : ssPair.2.reg 1#5 = base + 314#64
  ss2_sp : ssPair.2.reg 2#5 = sp0 - 192#64 - 112#64
  ss2_a0 : ssPair.2.reg 10#5 = sp0 - 192#64 - 112#64 + 8#64
  ss2_a1 : ssPair.2.reg 11#5 = addr ((sp0 - 192#64).toNat + 64)
  ss2_off : read64Mem ssPair.2.mem (ssPair.2.reg 10#5 + 8#64) = 24#64

private theorem prologue_events_props {base sp0 : Addr} {treePtr : Nat}
    (hlo : 784 ≤ sp0.toNat) (hfit : Fits treePtr 1032) :
    (prologueEvents base sp0 treePtr).length = 24 ∧
    (∀ ev ∈ prologueEvents base sp0 treePtr,
      (sp0 - ev.sp).toNat ≤ 784 ∧ ev.target = none ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        Within (sp0 - 784#64).toNat 784 p ∨ (acc.write = false ∧ Within treePtr 1032 p)) := by
  refine ⟨rfl, ?_⟩
  have h192 : (sp0 - (sp0 - 192#64)).toNat = 192 := by
    rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl]
    have hle : sp0 - BitVec.ofNat 64 192 ≤ sp0 := by
      simp only [BitVec.le_def]; rw [stack_sub_toNat sp0 192 (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, stack_sub_toNat sp0 192 (by omega)]; omega
  have hstk_off (k : Nat) (hk : k + 8 ≤ 192) (p : Addr)
      (hp : p ∈ DataAccess.addresses ⟨true, sp0 - 192#64 + BitVec.ofNat 64 k, 8⟩) :
      Within (sp0 - 784#64).toNat 784 p := by
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    unfold Within
    rw [BitVec.add_assoc, bv_ofNat_add,
        show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
        show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl,
        stack_sub_toNat sp0 784 hlo, stack_sub_add_toNat sp0 192 (k + j) (by omega) (by omega)]
    omega
  have htree_off (p : Addr) (hp : p ∈ DataAccess.addresses ⟨false, addr treePtr + 0#64, 8⟩) :
      Within treePtr 1032 p := by
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [BitVec.add_assoc, BitVec.zero_add, addr_add_nat treePtr j (by unfold Fits at hfit; omega)]
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  intro ev hev
  simp only [prologueEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by simp [h192], rfl, ?_⟩
  all_goals intro acc hacc p hp
  all_goals simp only [List.mem_singleton, List.not_mem_nil] at hacc
  · subst acc; exact Or.inl (hstk_off 96 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 104 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 112 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 120 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 128 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 136 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 144 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 152 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 160 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 168 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 176 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 0 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 8 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 16 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 24 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 32 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 40 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 48 (by omega) p hp)
  · subst acc; exact Or.inl (hstk_off 56 (by omega) p hp)
  · subst acc; exact Or.inr ⟨rfl, htree_off p hp⟩

set_option maxHeartbeats 1200000 in
private theorem caller_prologue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ mP sP, ScalarBoard mP ∧ StateAgrees ramWindowPred mP sP ∧ LoopInv e m a 0 sP ∧
      ∀ mf sf evsTail, SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mP sP mf sf evsTail →
        SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) e.sail e.cpu mf sf
          (prologueEvents e.base (e.cpu.reg 2#5) a.tree ++ evsTail) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hb0 : ScalarBoard e.sail := by rw [← hf.2.2.2.2.1]; exact ha.board
  have hag0 : StateAgrees ramWindowPred e.sail e.cpu := by rw [← hf.2.2.2.2.2.1]; exact ha.view
  have hplaced : CodePlaced e.base (rootShaOffset e) := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hload0 : CodeLoaded e.base (rootShaOffset e) e.cpu.mem := by rw [← hf.2.2.2.2.2.2.2.1]; exact ha.imageRead
  have hpc0 : e.cpu.pc = e.base + 0#64 := by simpa [hf.1] using ha.pc
  have ha0_0 : e.cpu.reg 10#5 = addr a.tree := ha.argRegs 0 (by simp [argsList])
  have ha1_0 : e.cpu.reg 11#5 = addr a.out := ha.argRegs 1 (by simp [argsList])
  have hstkRam := runEnv_stackRAM hr
  have hsp_lo : 784 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hsp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.spAligned
  have hbd : e.bound = 784 := ha.stackBound
  have hstkApart : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within e.base.toNat (textSize (rootShaOffset e)) p := by
    intro p hp hw; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).1
      (by unfold Lantern.Proofs.RISCV64.Contract.image; rw [hf.2.1]; exact hw)
  have htreeApart : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within a.tree 1032 p := by
    intro p hp; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).2.1
  have hout0 : ∀ p, ¬Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → e.cpu.mem p = m p := by
    intro p _; exact ha.memory p
  let sp0 := e.cpu.reg 2#5
  have hsp_lo' : 784 ≤ sp0.toNat := hsp_lo
  have hsp_eq : e.cpu.reg 2#5 = sp0 := rfl
  -- Step 0: i00 @ 0x00: c.addi16sp -192
  obtain ⟨m1, hs1, hb1, hag1⟩ := step_rvc_addi16sp hb0 hag0 hplaced hbase8 hload0 0 hpc0
    (by decide) (by decide) 0x7131#16 ((img_half 0x00 (by decide)).trans half_00)
    (caller_rvc_true _ (by decide)) 0x34#6 (dec16_a e.sail hb0.bare).1
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = cpuStep e.cpu i00 := ⟨_, rfl⟩
  rw [← hs1_eq] at hag1
  have hs1_pc : s1.pc = e.base + 2#64 := by rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
  have hs1_sp : s1.reg 2#5 = sp0 - 192#64 := by
    rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_reg_eq _ (by decide), show ((0x34#6 : BitVec 6) +++ 0#4).signExtend 64 = -192#64 from by decide]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have hs1_reg {r : Reg} (hr2 : r ≠ 2#5) : s1.reg r = e.cpu.reg r := by
    rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_reg_ne _ hr2]; rfl
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq, cpuStep_c_addi16sp, cpuPut_mem]; rfl
  -- Helper for saving registers in i01..i11
  have mk_win (k : Nat) (hk : k + 8 ≤ 192) (imm : BitVec 6) (himm : (imm +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 k) :
      RAMWindow (sp0 - 192#64 + (imm +++ 0#3).zeroExtend 64) 8 := by
    rw [himm]; exact sp1_win hstkRam k 8 hk (by omega)
  have mk_al (k : Nat) (hk : k ≤ 192) (hk8 : k % 8 = 0) (imm : BitVec 6) (himm : (imm +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 k) :
      (sp0 - 192#64 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [himm]; exact sp1_align hstkRam hsp16 k hk hk8
  -- Step 1: i01 @ 0x02: c.sdsp ra, 96(sp)
  obtain ⟨m2, hs2, hb2, hag2⟩ := step_rvc_sdsp hb1 hag1 hplaced hbase8 (hs1_mem ▸ hload0) 2 hs1_pc
    (by decide) (by decide) 0xf086#16 ((img_half 0x02 (by decide)).trans half_02)
    (caller_rvc_true _ (by decide)) 0x0c#6 1#5 (dec16_a m1 hb1.bare).2.1
    (by rw [hs1_sp]; exact mk_win 96 (by omega) 0x0c#6 rfl) (by rw [hs1_sp]; exact mk_al 96 (by omega) (by decide) 0x0c#6 rfl)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = cpuStep s1 i01 := ⟨_, rfl⟩
  rw [← hs2_eq] at hag2
  have hs2_pc : s2.pc = e.base + 4#64 := by rw [hs2_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_reg (r : Reg) : s2.reg r = s1.reg r := by rw [hs2_eq, cpuStep_c_sdsp]; rfl
  have hs2_mem : s2.mem = store64Mem s1.mem (sp0 - 192#64 + 96#64) (e.cpu.reg 1#5) := by
    rw [hs2_eq, cpuStep_c_sdsp, hs1_sp, hs1_reg (by decide)]; rfl
  have hs2_load : CodeLoaded e.base (rootShaOffset e) s2.mem := by
    rw [hs2_mem]; exact codeLoaded_write64_caller (hs1_mem ▸ hload0) (by omega) hstkApart hplaced 96 (by omega) _
  -- Step 2: i02 @ 0x04: c.sdsp s1, 104(sp)
  obtain ⟨m3, hs3, hb3, hag3⟩ := step_rvc_sdsp hb2 hag2 hplaced hbase8 hs2_load 4 hs2_pc
    (by decide) (by decide) 0xf4a6#16 ((img_half 0x04 (by decide)).trans half_04)
    (caller_rvc_true _ (by decide)) 0x0d#6 9#5 (dec16_a m2 hb2.bare).2.2.1
    (by rw [hs2_reg, hs1_sp]; exact mk_win 104 (by omega) 0x0d#6 rfl) (by rw [hs2_reg, hs1_sp]; exact mk_al 104 (by omega) (by decide) 0x0d#6 rfl)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = cpuStep s2 i02 := ⟨_, rfl⟩
  rw [← hs3_eq] at hag3
  have hs3_pc : s3.pc = e.base + 6#64 := by rw [hs3_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs2_pc, BitVec.add_assoc]; rfl
  have hs3_reg (r : Reg) : s3.reg r = s2.reg r := by rw [hs3_eq, cpuStep_c_sdsp]; rfl
  have hs3_mem : s3.mem = store64Mem s2.mem (sp0 - 192#64 + 104#64) (e.cpu.reg 9#5) := by
    rw [hs3_eq, cpuStep_c_sdsp, hs2_reg, hs1_sp, hs2_reg, hs1_reg (by decide)]; rfl
  have hs3_load : CodeLoaded e.base (rootShaOffset e) s3.mem := by
    rw [hs3_mem]; exact codeLoaded_write64_caller hs2_load (by omega) hstkApart hplaced 104 (by omega) _
  -- Step 3: i03 @ 0x06: c.sdsp s2, 112(sp)
  obtain ⟨m4, hs4, hb4, hag4⟩ := step_rvc_sdsp hb3 hag3 hplaced hbase8 hs3_load 6 hs3_pc
    (by decide) (by decide) 0xf8ca#16 ((img_half 0x06 (by decide)).trans half_06)
    (caller_rvc_true _ (by decide)) 0x0e#6 18#5 (dec16_a m3 hb3.bare).2.2.2.1
    (by rw [hs3_reg, hs2_reg, hs1_sp]; exact mk_win 112 (by omega) 0x0e#6 rfl) (by rw [hs3_reg, hs2_reg, hs1_sp]; exact mk_al 112 (by omega) (by decide) 0x0e#6 rfl)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = cpuStep s3 i03 := ⟨_, rfl⟩
  rw [← hs4_eq] at hag4
  have hs4_pc : s4.pc = e.base + 8#64 := by rw [hs4_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs3_pc, BitVec.add_assoc]; rfl
  have hs4_reg (r : Reg) : s4.reg r = s3.reg r := by rw [hs4_eq, cpuStep_c_sdsp]; rfl
  have hs4_mem : s4.mem = store64Mem s3.mem (sp0 - 192#64 + 112#64) (e.cpu.reg 18#5) := by
    rw [hs4_eq, cpuStep_c_sdsp, hs3_reg, hs2_reg, hs1_sp, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs4_load : CodeLoaded e.base (rootShaOffset e) s4.mem := by
    rw [hs4_mem]; exact codeLoaded_write64_caller hs3_load (by omega) hstkApart hplaced 112 (by omega) _
  -- Step 4: i04 @ 0x08: c.sdsp s3, 120(sp)
  obtain ⟨m5, hs5, hb5, hag5⟩ := step_rvc_sdsp hb4 hag4 hplaced hbase8 hs4_load 8 hs4_pc
    (by decide) (by decide) 0xfcce#16 ((img_half 0x08 (by decide)).trans half_08)
    (caller_rvc_true _ (by decide)) 0x0f#6 19#5 (dec16_a m4 hb4.bare).2.2.2.2.1
    (by rw [hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 120 (by omega) 0x0f#6 rfl) (by rw [hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 120 (by omega) (by decide) 0x0f#6 rfl)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = cpuStep s4 i04 := ⟨_, rfl⟩
  rw [← hs5_eq] at hag5
  have hs5_pc : s5.pc = e.base + 10#64 := by rw [hs5_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_reg (r : Reg) : s5.reg r = s4.reg r := by rw [hs5_eq, cpuStep_c_sdsp]; rfl
  have hs5_mem : s5.mem = store64Mem s4.mem (sp0 - 192#64 + 120#64) (e.cpu.reg 19#5) := by
    rw [hs5_eq, cpuStep_c_sdsp, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs5_load : CodeLoaded e.base (rootShaOffset e) s5.mem := by
    rw [hs5_mem]; exact codeLoaded_write64_caller hs4_load (by omega) hstkApart hplaced 120 (by omega) _
  -- Step 5: i05 @ 0x0a: c.sdsp s4, 128(sp)
  obtain ⟨m6, hs6, hb6, hag6⟩ := step_rvc_sdsp hb5 hag5 hplaced hbase8 hs5_load 10 hs5_pc
    (by decide) (by decide) 0xe152#16 ((img_half 0x0a (by decide)).trans half_0a)
    (caller_rvc_true _ (by decide)) 0x10#6 20#5 (dec16_a m5 hb5.bare).2.2.2.2.2.1
    (by rw [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 128 (by omega) 0x10#6 rfl) (by rw [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 128 (by omega) (by decide) 0x10#6 rfl)
  obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = cpuStep s5 i05 := ⟨_, rfl⟩
  rw [← hs6_eq] at hag6
  have hs6_pc : s6.pc = e.base + 12#64 := by rw [hs6_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs5_pc, BitVec.add_assoc]; rfl
  have hs6_reg (r : Reg) : s6.reg r = s5.reg r := by rw [hs6_eq, cpuStep_c_sdsp]; rfl
  have hs6_mem : s6.mem = store64Mem s5.mem (sp0 - 192#64 + 128#64) (e.cpu.reg 20#5) := by
    rw [hs6_eq, cpuStep_c_sdsp, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs6_load : CodeLoaded e.base (rootShaOffset e) s6.mem := by
    rw [hs6_mem]; exact codeLoaded_write64_caller hs5_load (by omega) hstkApart hplaced 128 (by omega) _
  -- Step 6: i06 @ 0x0c: c.sdsp s5, 136(sp)
  obtain ⟨m7, hs7, hb7, hag7⟩ := step_rvc_sdsp hb6 hag6 hplaced hbase8 hs6_load 12 hs6_pc
    (by decide) (by decide) 0xe556#16 ((img_half 0x0c (by decide)).trans half_0c)
    (caller_rvc_true _ (by decide)) 0x11#6 21#5 (dec16_a m6 hb6.bare).2.2.2.2.2.2.1
    (by rw [hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 136 (by omega) 0x11#6 rfl) (by rw [hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 136 (by omega) (by decide) 0x11#6 rfl)
  obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = cpuStep s6 i06 := ⟨_, rfl⟩
  rw [← hs7_eq] at hag7
  have hs7_pc : s7.pc = e.base + 14#64 := by rw [hs7_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs6_pc, BitVec.add_assoc]; rfl
  have hs7_reg (r : Reg) : s7.reg r = s6.reg r := by rw [hs7_eq, cpuStep_c_sdsp]; rfl
  have hs7_mem : s7.mem = store64Mem s6.mem (sp0 - 192#64 + 136#64) (e.cpu.reg 21#5) := by
    rw [hs7_eq, cpuStep_c_sdsp, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs7_load : CodeLoaded e.base (rootShaOffset e) s7.mem := by
    rw [hs7_mem]; exact codeLoaded_write64_caller hs6_load (by omega) hstkApart hplaced 136 (by omega) _
  -- Step 7: i07 @ 0x0e: c.sdsp s6, 144(sp)
  obtain ⟨m8, hs8, hb8, hag8⟩ := step_rvc_sdsp hb7 hag7 hplaced hbase8 hs7_load 14 hs7_pc
    (by decide) (by decide) 0xe95a#16 ((img_half 0x0e (by decide)).trans half_0e)
    (caller_rvc_true _ (by decide)) 0x12#6 22#5 (dec16_a m7 hb7.bare).2.2.2.2.2.2.2.1
    (by rw [hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 144 (by omega) 0x12#6 rfl) (by rw [hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 144 (by omega) (by decide) 0x12#6 rfl)
  obtain ⟨s8, hs8_eq⟩ : ∃ s8, s8 = cpuStep s7 i07 := ⟨_, rfl⟩
  rw [← hs8_eq] at hag8
  have hs8_pc : s8.pc = e.base + 16#64 := by rw [hs8_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs7_pc, BitVec.add_assoc]; rfl
  have hs8_reg (r : Reg) : s8.reg r = s7.reg r := by rw [hs8_eq, cpuStep_c_sdsp]; rfl
  have hs8_mem : s8.mem = store64Mem s7.mem (sp0 - 192#64 + 144#64) (e.cpu.reg 22#5) := by
    rw [hs8_eq, cpuStep_c_sdsp, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs8_load : CodeLoaded e.base (rootShaOffset e) s8.mem := by
    rw [hs8_mem]; exact codeLoaded_write64_caller hs7_load (by omega) hstkApart hplaced 144 (by omega) _
  -- Step 8: i08 @ 0x10: c.sdsp s7, 152(sp)
  obtain ⟨m9, hs9, hb9, hag9⟩ := step_rvc_sdsp hb8 hag8 hplaced hbase8 hs8_load 16 hs8_pc
    (by decide) (by decide) 0xed5e#16 ((img_half 0x10 (by decide)).trans half_10)
    (caller_rvc_true _ (by decide)) 0x13#6 23#5 (dec16_a m8 hb8.bare).2.2.2.2.2.2.2.2.1
    (by rw [hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 152 (by omega) 0x13#6 rfl) (by rw [hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 152 (by omega) (by decide) 0x13#6 rfl)
  obtain ⟨s9, hs9_eq⟩ : ∃ s9, s9 = cpuStep s8 i08 := ⟨_, rfl⟩
  rw [← hs9_eq] at hag9
  have hs9_pc : s9.pc = e.base + 18#64 := by rw [hs9_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs9_reg (r : Reg) : s9.reg r = s8.reg r := by rw [hs9_eq, cpuStep_c_sdsp]; rfl
  have hs9_mem : s9.mem = store64Mem s8.mem (sp0 - 192#64 + 152#64) (e.cpu.reg 23#5) := by
    rw [hs9_eq, cpuStep_c_sdsp, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs9_load : CodeLoaded e.base (rootShaOffset e) s9.mem := by
    rw [hs9_mem]; exact codeLoaded_write64_caller hs8_load (by omega) hstkApart hplaced 152 (by omega) _
  -- Step 9: i09 @ 0x12: c.sdsp s8, 160(sp)
  obtain ⟨m10, hs10, hb10, hag10⟩ := step_rvc_sdsp hb9 hag9 hplaced hbase8 hs9_load 18 hs9_pc
    (by decide) (by decide) 0xf162#16 ((img_half 0x12 (by decide)).trans half_12)
    (caller_rvc_true _ (by decide)) 0x14#6 24#5 (dec16_a m9 hb9.bare).2.2.2.2.2.2.2.2.2.1
    (by rw [hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 160 (by omega) 0x14#6 rfl) (by rw [hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 160 (by omega) (by decide) 0x14#6 rfl)
  obtain ⟨s10, hs10_eq⟩ : ∃ s10, s10 = cpuStep s9 i09 := ⟨_, rfl⟩
  rw [← hs10_eq] at hag10
  have hs10_pc : s10.pc = e.base + 20#64 := by rw [hs10_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs9_pc, BitVec.add_assoc]; rfl
  have hs10_reg (r : Reg) : s10.reg r = s9.reg r := by rw [hs10_eq, cpuStep_c_sdsp]; rfl
  have hs10_mem : s10.mem = store64Mem s9.mem (sp0 - 192#64 + 160#64) (e.cpu.reg 24#5) := by
    rw [hs10_eq, cpuStep_c_sdsp, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs10_load : CodeLoaded e.base (rootShaOffset e) s10.mem := by
    rw [hs10_mem]; exact codeLoaded_write64_caller hs9_load (by omega) hstkApart hplaced 160 (by omega) _
  -- Step 10: i10 @ 0x14: c.sdsp s9, 168(sp)
  obtain ⟨m11, hs11, hb11, hag11⟩ := step_rvc_sdsp hb10 hag10 hplaced hbase8 hs10_load 20 hs10_pc
    (by decide) (by decide) 0xf566#16 ((img_half 0x14 (by decide)).trans half_14)
    (caller_rvc_true _ (by decide)) 0x15#6 25#5 (dec16_a m10 hb10.bare).2.2.2.2.2.2.2.2.2.2.1
    (by rw [hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 168 (by omega) 0x15#6 rfl) (by rw [hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 168 (by omega) (by decide) 0x15#6 rfl)
  obtain ⟨s11, hs11_eq⟩ : ∃ s11, s11 = cpuStep s10 i10 := ⟨_, rfl⟩
  rw [← hs11_eq] at hag11
  have hs11_pc : s11.pc = e.base + 22#64 := by rw [hs11_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs10_pc, BitVec.add_assoc]; rfl
  have hs11_reg (r : Reg) : s11.reg r = s10.reg r := by rw [hs11_eq, cpuStep_c_sdsp]; rfl
  have hs11_mem : s11.mem = store64Mem s10.mem (sp0 - 192#64 + 168#64) (e.cpu.reg 25#5) := by
    rw [hs11_eq, cpuStep_c_sdsp, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs11_load : CodeLoaded e.base (rootShaOffset e) s11.mem := by
    rw [hs11_mem]; exact codeLoaded_write64_caller hs10_load (by omega) hstkApart hplaced 168 (by omega) _
  -- Step 11: i11 @ 0x16: c.sdsp s10, 176(sp)
  obtain ⟨m12, hs12, hb12, hag12⟩ := step_rvc_sdsp hb11 hag11 hplaced hbase8 hs11_load 22 hs11_pc
    (by decide) (by decide) 0xf96a#16 ((img_half 0x16 (by decide)).trans half_16)
    (caller_rvc_true _ (by decide)) 0x16#6 26#5 (dec16_a m11 hb11.bare).2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_win 176 (by omega) 0x16#6 rfl) (by rw [hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]; exact mk_al 176 (by omega) (by decide) 0x16#6 rfl)
  obtain ⟨s12, hs12_eq⟩ : ∃ s12, s12 = cpuStep s11 i11 := ⟨_, rfl⟩
  rw [← hs12_eq] at hag12
  have hs12_pc : s12.pc = e.base + 24#64 := by rw [hs12_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs11_pc, BitVec.add_assoc]; rfl
  have hs12_reg (r : Reg) : s12.reg r = s11.reg r := by rw [hs12_eq, cpuStep_c_sdsp]; rfl
  have hs12_mem : s12.mem = store64Mem s11.mem (sp0 - 192#64 + 176#64) (e.cpu.reg 26#5) := by
    rw [hs12_eq, cpuStep_c_sdsp, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]; rfl
  have hs12_load : CodeLoaded e.base (rootShaOffset e) s12.mem := by
    rw [hs12_mem]; exact codeLoaded_write64_caller hs11_load (by omega) hstkApart hplaced 176 (by omega) _
  -- SavedSlots for s12
  have hsaved12 : SavedSlots s12.mem sp0 e.cpu := by
    have hit_k (mem : Lantern.Reference.Memory) (k : Nat) (hk : k + 8 ≤ 192) (v : BitVec 64) :
        read64Mem (store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v) (sp0 - 192#64 + BitVec.ofNat 64 k) = v :=
      read64Mem_store64Mem_hit mem _ (sp1_win hstkRam k 8 hk (by omega)) v
    have disj_k (mem : Lantern.Reference.Memory) (k1 k2 : Nat) (hk1 : k1 + 8 ≤ 192) (hk2 : k2 + 8 ≤ 192)
        (hd : k1 + 8 ≤ k2 ∨ k2 + 8 ≤ k1) (v : BitVec 64) :
        read64Mem (store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k1) v) (sp0 - 192#64 + BitVec.ofNat 64 k2) =
        read64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k2) := by
      rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl]
      exact read64Mem_store64Mem_disjoint_sub mem sp0 192 k1 k2 (by omega) hk1 hk2 hd v
    have s2_ra : read64Mem s2.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs2_mem]; exact hit_k _ 96 (by omega) _
    have s3_ra : read64Mem s3.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs3_mem, disj_k _ 104 96 (by omega) (by omega) (Or.inr (by omega))]; exact s2_ra
    have s3_s1 : read64Mem s3.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs3_mem]; exact hit_k _ 104 (by omega) _
    have s4_ra : read64Mem s4.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs4_mem, disj_k _ 112 96 (by omega) (by omega) (Or.inr (by omega))]; exact s3_ra
    have s4_s1 : read64Mem s4.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs4_mem, disj_k _ 112 104 (by omega) (by omega) (Or.inr (by omega))]; exact s3_s1
    have s4_s2 : read64Mem s4.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs4_mem]; exact hit_k _ 112 (by omega) _
    have s5_ra : read64Mem s5.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs5_mem, disj_k _ 120 96 (by omega) (by omega) (Or.inr (by omega))]; exact s4_ra
    have s5_s1 : read64Mem s5.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs5_mem, disj_k _ 120 104 (by omega) (by omega) (Or.inr (by omega))]; exact s4_s1
    have s5_s2 : read64Mem s5.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs5_mem, disj_k _ 120 112 (by omega) (by omega) (Or.inr (by omega))]; exact s4_s2
    have s5_s3 : read64Mem s5.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs5_mem]; exact hit_k _ 120 (by omega) _
    have s6_ra : read64Mem s6.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs6_mem, disj_k _ 128 96 (by omega) (by omega) (Or.inr (by omega))]; exact s5_ra
    have s6_s1 : read64Mem s6.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs6_mem, disj_k _ 128 104 (by omega) (by omega) (Or.inr (by omega))]; exact s5_s1
    have s6_s2 : read64Mem s6.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs6_mem, disj_k _ 128 112 (by omega) (by omega) (Or.inr (by omega))]; exact s5_s2
    have s6_s3 : read64Mem s6.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs6_mem, disj_k _ 128 120 (by omega) (by omega) (Or.inr (by omega))]; exact s5_s3
    have s6_s4 : read64Mem s6.mem (sp0 - 192#64 + 128#64) = e.cpu.reg 20#5 := by
      rw [hs6_mem]; exact hit_k _ 128 (by omega) _
    have s7_ra : read64Mem s7.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs7_mem, disj_k _ 136 96 (by omega) (by omega) (Or.inr (by omega))]; exact s6_ra
    have s7_s1 : read64Mem s7.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs7_mem, disj_k _ 136 104 (by omega) (by omega) (Or.inr (by omega))]; exact s6_s1
    have s7_s2 : read64Mem s7.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs7_mem, disj_k _ 136 112 (by omega) (by omega) (Or.inr (by omega))]; exact s6_s2
    have s7_s3 : read64Mem s7.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs7_mem, disj_k _ 136 120 (by omega) (by omega) (Or.inr (by omega))]; exact s6_s3
    have s7_s4 : read64Mem s7.mem (sp0 - 192#64 + 128#64) = e.cpu.reg 20#5 := by
      rw [hs7_mem, disj_k _ 136 128 (by omega) (by omega) (Or.inr (by omega))]; exact s6_s4
    have s7_s5 : read64Mem s7.mem (sp0 - 192#64 + 136#64) = e.cpu.reg 21#5 := by
      rw [hs7_mem]; exact hit_k _ 136 (by omega) _
    have s8_ra : read64Mem s8.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs8_mem, disj_k _ 144 96 (by omega) (by omega) (Or.inr (by omega))]; exact s7_ra
    have s8_s1 : read64Mem s8.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs8_mem, disj_k _ 144 104 (by omega) (by omega) (Or.inr (by omega))]; exact s7_s1
    have s8_s2 : read64Mem s8.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs8_mem, disj_k _ 144 112 (by omega) (by omega) (Or.inr (by omega))]; exact s7_s2
    have s8_s3 : read64Mem s8.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs8_mem, disj_k _ 144 120 (by omega) (by omega) (Or.inr (by omega))]; exact s7_s3
    have s8_s4 : read64Mem s8.mem (sp0 - 192#64 + 128#64) = e.cpu.reg 20#5 := by
      rw [hs8_mem, disj_k _ 144 128 (by omega) (by omega) (Or.inr (by omega))]; exact s7_s4
    have s8_s5 : read64Mem s8.mem (sp0 - 192#64 + 136#64) = e.cpu.reg 21#5 := by
      rw [hs8_mem, disj_k _ 144 136 (by omega) (by omega) (Or.inr (by omega))]; exact s7_s5
    have s8_s6 : read64Mem s8.mem (sp0 - 192#64 + 144#64) = e.cpu.reg 22#5 := by
      rw [hs8_mem]; exact hit_k _ 144 (by omega) _
    have s9_ra : read64Mem s9.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs9_mem, disj_k _ 152 96 (by omega) (by omega) (Or.inr (by omega))]; exact s8_ra
    have s9_s1 : read64Mem s9.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs9_mem, disj_k _ 152 104 (by omega) (by omega) (Or.inr (by omega))]; exact s8_s1
    have s9_s2 : read64Mem s9.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs9_mem, disj_k _ 152 112 (by omega) (by omega) (Or.inr (by omega))]; exact s8_s2
    have s9_s3 : read64Mem s9.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs9_mem, disj_k _ 152 120 (by omega) (by omega) (Or.inr (by omega))]; exact s8_s3
    have s9_s4 : read64Mem s9.mem (sp0 - 192#64 + 128#64) = e.cpu.reg 20#5 := by
      rw [hs9_mem, disj_k _ 152 128 (by omega) (by omega) (Or.inr (by omega))]; exact s8_s4
    have s9_s5 : read64Mem s9.mem (sp0 - 192#64 + 136#64) = e.cpu.reg 21#5 := by
      rw [hs9_mem, disj_k _ 152 136 (by omega) (by omega) (Or.inr (by omega))]; exact s8_s5
    have s9_s6 : read64Mem s9.mem (sp0 - 192#64 + 144#64) = e.cpu.reg 22#5 := by
      rw [hs9_mem, disj_k _ 152 144 (by omega) (by omega) (Or.inr (by omega))]; exact s8_s6
    have s9_s7 : read64Mem s9.mem (sp0 - 192#64 + 152#64) = e.cpu.reg 23#5 := by
      rw [hs9_mem]; exact hit_k _ 152 (by omega) _
    have s10_ra : read64Mem s10.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs10_mem, disj_k _ 160 96 (by omega) (by omega) (Or.inr (by omega))]; exact s9_ra
    have s10_s1 : read64Mem s10.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs10_mem, disj_k _ 160 104 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s1
    have s10_s2 : read64Mem s10.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs10_mem, disj_k _ 160 112 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s2
    have s10_s3 : read64Mem s10.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs10_mem, disj_k _ 160 120 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s3
    have s10_s4 : read64Mem s10.mem (sp0 - 192#64 + 128#64) = e.cpu.reg 20#5 := by
      rw [hs10_mem, disj_k _ 160 128 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s4
    have s10_s5 : read64Mem s10.mem (sp0 - 192#64 + 136#64) = e.cpu.reg 21#5 := by
      rw [hs10_mem, disj_k _ 160 136 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s5
    have s10_s6 : read64Mem s10.mem (sp0 - 192#64 + 144#64) = e.cpu.reg 22#5 := by
      rw [hs10_mem, disj_k _ 160 144 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s6
    have s10_s7 : read64Mem s10.mem (sp0 - 192#64 + 152#64) = e.cpu.reg 23#5 := by
      rw [hs10_mem, disj_k _ 160 152 (by omega) (by omega) (Or.inr (by omega))]; exact s9_s7
    have s10_s8 : read64Mem s10.mem (sp0 - 192#64 + 160#64) = e.cpu.reg 24#5 := by
      rw [hs10_mem]; exact hit_k _ 160 (by omega) _
    have s11_ra : read64Mem s11.mem (sp0 - 192#64 + 96#64) = e.cpu.reg 1#5 := by
      rw [hs11_mem, disj_k _ 168 96 (by omega) (by omega) (Or.inr (by omega))]; exact s10_ra
    have s11_s1 : read64Mem s11.mem (sp0 - 192#64 + 104#64) = e.cpu.reg 9#5 := by
      rw [hs11_mem, disj_k _ 168 104 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s1
    have s11_s2 : read64Mem s11.mem (sp0 - 192#64 + 112#64) = e.cpu.reg 18#5 := by
      rw [hs11_mem, disj_k _ 168 112 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s2
    have s11_s3 : read64Mem s11.mem (sp0 - 192#64 + 120#64) = e.cpu.reg 19#5 := by
      rw [hs11_mem, disj_k _ 168 120 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s3
    have s11_s4 : read64Mem s11.mem (sp0 - 192#64 + 128#64) = e.cpu.reg 20#5 := by
      rw [hs11_mem, disj_k _ 168 128 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s4
    have s11_s5 : read64Mem s11.mem (sp0 - 192#64 + 136#64) = e.cpu.reg 21#5 := by
      rw [hs11_mem, disj_k _ 168 136 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s5
    have s11_s6 : read64Mem s11.mem (sp0 - 192#64 + 144#64) = e.cpu.reg 22#5 := by
      rw [hs11_mem, disj_k _ 168 144 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s6
    have s11_s7 : read64Mem s11.mem (sp0 - 192#64 + 152#64) = e.cpu.reg 23#5 := by
      rw [hs11_mem, disj_k _ 168 152 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s7
    have s11_s8 : read64Mem s11.mem (sp0 - 192#64 + 160#64) = e.cpu.reg 24#5 := by
      rw [hs11_mem, disj_k _ 168 160 (by omega) (by omega) (Or.inr (by omega))]; exact s10_s8
    have s11_s9 : read64Mem s11.mem (sp0 - 192#64 + 168#64) = e.cpu.reg 25#5 := by
      rw [hs11_mem]; exact hit_k _ 168 (by omega) _
    exact
      { ra := by rw [hs12_mem, disj_k _ 176 96 (by omega) (by omega) (Or.inr (by omega))]; exact s11_ra
        s1 := by rw [hs12_mem, disj_k _ 176 104 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s1
        s2 := by rw [hs12_mem, disj_k _ 176 112 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s2
        s3 := by rw [hs12_mem, disj_k _ 176 120 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s3
        s4 := by rw [hs12_mem, disj_k _ 176 128 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s4
        s5 := by rw [hs12_mem, disj_k _ 176 136 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s5
        s6 := by rw [hs12_mem, disj_k _ 176 144 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s6
        s7 := by rw [hs12_mem, disj_k _ 176 152 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s7
        s8 := by rw [hs12_mem, disj_k _ 176 160 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s8
        s9 := by rw [hs12_mem, disj_k _ 176 168 (by omega) (by omega) (Or.inr (by omega))]; exact s11_s9
        s10 := by rw [hs12_mem]; exact hit_k _ 176 (by omega) _ }
  -- Step 12: i12 @ 0x18: c.mv s2, a0
  obtain ⟨m13, hs13, hb13, hag13⟩ := step_rvc_mv hb12 hag12 hplaced hbase8 hs12_load 24 hs12_pc
    (by decide) (by decide) 0x892a#16 ((img_half 0x18 (by decide)).trans half_18)
    (caller_rvc_true _ (by decide)) 18#5 10#5 (dec16_a m12 hb12.bare).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s13, hs13_eq⟩ : ∃ s13, s13 = cpuStep s12 i12 := ⟨_, rfl⟩
  rw [← hs13_eq] at hag13
  have hs13_pc : s13.pc = e.base + 26#64 := by rw [hs13_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs12_pc, BitVec.add_assoc]; rfl
  have hs13_s2 : s13.reg 18#5 = addr a.tree := by
    rw [hs13_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg,
      hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide), ha0_0]
  have hs13_reg {r : Reg} (hr18 : r ≠ 18#5) : s13.reg r = s12.reg r := by
    rw [hs13_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr18]; rfl
  have hs13_mem : s13.mem = s12.mem := by rw [hs13_eq, cpuStep_c_mv, cpuPut_mem]; rfl
  -- Step 13: i13 @ 0x1a: c.mv s3, a1
  obtain ⟨m14, hs14, hb14, hag14⟩ := step_rvc_mv hb13 hag13 hplaced hbase8 (hs13_mem ▸ hs12_load) 26 hs13_pc
    (by decide) (by decide) 0x89ae#16 ((img_half 0x1a (by decide)).trans half_1a)
    (caller_rvc_true _ (by decide)) 19#5 11#5 (dec16_a m13 hb13.bare).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨s14, hs14_eq⟩ : ∃ s14, s14 = cpuStep s13 i13 := ⟨_, rfl⟩
  rw [← hs14_eq] at hag14
  have hs14_pc : s14.pc = e.base + 28#64 := by rw [hs14_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs13_pc, BitVec.add_assoc]; rfl
  have hs14_s3 : s14.reg 19#5 = addr a.out := by
    rw [hs14_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs13_reg (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg,
      hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide), ha1_0]
  have hs14_reg {r : Reg} (hr19 : r ≠ 19#5) : s14.reg r = s13.reg r := by
    rw [hs14_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr19]; rfl
  have hs14_mem : s14.mem = s12.mem := by rw [hs14_eq, cpuStep_c_mv, cpuPut_mem]; exact hs13_mem
  have hsp14 : s14.reg 2#5 = sp0 - 192#64 := by
    rw [hs14_reg (by decide), hs13_reg (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg,
      hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  -- Steps 14..21: i14..i21 @ 0x1c..0x2a: c.sdsp x0, {0..56}(sp)
  obtain ⟨m15, hs15, hb15, hag15⟩ := step_rvc_sdsp hb14 hag14 hplaced hbase8 (hs14_mem ▸ hs12_load) 28 hs14_pc
    (by decide) (by decide) 0xe002#16 ((img_half 0x1c (by decide)).trans half_1c)
    (caller_rvc_true _ (by decide)) 0x00#6 0#5 (dec16_b m14 hb14.bare).1
    (by rw [hsp14]; exact mk_win 0 (by omega) 0x00#6 rfl) (by rw [hsp14]; exact mk_al 0 (by omega) (by decide) 0x00#6 rfl)
  obtain ⟨s15, hs15_eq⟩ : ∃ s15, s15 = cpuStep s14 i14 := ⟨_, rfl⟩
  rw [← hs15_eq] at hag15
  have hs15_pc : s15.pc = e.base + 30#64 := by rw [hs15_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs14_pc, BitVec.add_assoc]; rfl
  have hs15_reg (r : Reg) : s15.reg r = s14.reg r := by rw [hs15_eq, cpuStep_c_sdsp]; rfl
  have hs15_mem : s15.mem = store64Mem s12.mem (sp0 - 192#64 + 0#64) 0#64 := by
    rw [hs15_eq, cpuStep_c_sdsp, hsp14, hs14_mem]; rfl
  have hs15_load : CodeLoaded e.base (rootShaOffset e) s15.mem := by
    rw [hs15_mem]; exact codeLoaded_write64_caller hs12_load (by omega) hstkApart hplaced 0 (by omega) _
  obtain ⟨m16, hs16, hb16, hag16⟩ := step_rvc_sdsp hb15 hag15 hplaced hbase8 hs15_load 30 hs15_pc
    (by decide) (by decide) 0xe402#16 ((img_half 0x1e (by decide)).trans half_1e)
    (caller_rvc_true _ (by decide)) 0x01#6 0#5 (dec16_b m15 hb15.bare).2.1
    (by rw [hs15_reg, hsp14]; exact mk_win 8 (by omega) 0x01#6 rfl) (by rw [hs15_reg, hsp14]; exact mk_al 8 (by omega) (by decide) 0x01#6 rfl)
  obtain ⟨s16, hs16_eq⟩ : ∃ s16, s16 = cpuStep s15 i15 := ⟨_, rfl⟩
  rw [← hs16_eq] at hag16
  have hs16_pc : s16.pc = e.base + 32#64 := by rw [hs16_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs15_pc, BitVec.add_assoc]; rfl
  have hs16_reg (r : Reg) : s16.reg r = s15.reg r := by rw [hs16_eq, cpuStep_c_sdsp]; rfl
  have hs16_mem : s16.mem = store64Mem s15.mem (sp0 - 192#64 + 8#64) 0#64 := by
    rw [hs16_eq, cpuStep_c_sdsp, hs15_reg, hsp14]; rfl
  have hs16_load : CodeLoaded e.base (rootShaOffset e) s16.mem := by
    rw [hs16_mem]; exact codeLoaded_write64_caller hs15_load (by omega) hstkApart hplaced 8 (by omega) _
  obtain ⟨m17, hs17, hb17, hag17⟩ := step_rvc_sdsp hb16 hag16 hplaced hbase8 hs16_load 32 hs16_pc
    (by decide) (by decide) 0xe802#16 ((img_half 0x20 (by decide)).trans half_20)
    (caller_rvc_true _ (by decide)) 0x02#6 0#5 (dec16_b m16 hb16.bare).2.2.1
    (by rw [hs16_reg, hs15_reg, hsp14]; exact mk_win 16 (by omega) 0x02#6 rfl) (by rw [hs16_reg, hs15_reg, hsp14]; exact mk_al 16 (by omega) (by decide) 0x02#6 rfl)
  obtain ⟨s17, hs17_eq⟩ : ∃ s17, s17 = cpuStep s16 i16 := ⟨_, rfl⟩
  rw [← hs17_eq] at hag17
  have hs17_pc : s17.pc = e.base + 34#64 := by rw [hs17_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs16_pc, BitVec.add_assoc]; rfl
  have hs17_reg (r : Reg) : s17.reg r = s16.reg r := by rw [hs17_eq, cpuStep_c_sdsp]; rfl
  have hs17_mem : s17.mem = store64Mem s16.mem (sp0 - 192#64 + 16#64) 0#64 := by
    rw [hs17_eq, cpuStep_c_sdsp, hs16_reg, hs15_reg, hsp14]; rfl
  have hs17_load : CodeLoaded e.base (rootShaOffset e) s17.mem := by
    rw [hs17_mem]; exact codeLoaded_write64_caller hs16_load (by omega) hstkApart hplaced 16 (by omega) _
  obtain ⟨m18, hs18, hb18, hag18⟩ := step_rvc_sdsp hb17 hag17 hplaced hbase8 hs17_load 34 hs17_pc
    (by decide) (by decide) 0xec02#16 ((img_half 0x22 (by decide)).trans half_22)
    (caller_rvc_true _ (by decide)) 0x03#6 0#5 (dec16_b m17 hb17.bare).2.2.2.1
    (by rw [hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_win 24 (by omega) 0x03#6 rfl) (by rw [hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_al 24 (by omega) (by decide) 0x03#6 rfl)
  obtain ⟨s18, hs18_eq⟩ : ∃ s18, s18 = cpuStep s17 i17 := ⟨_, rfl⟩
  rw [← hs18_eq] at hag18
  have hs18_pc : s18.pc = e.base + 36#64 := by rw [hs18_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs17_pc, BitVec.add_assoc]; rfl
  have hs18_reg (r : Reg) : s18.reg r = s17.reg r := by rw [hs18_eq, cpuStep_c_sdsp]; rfl
  have hs18_mem : s18.mem = store64Mem s17.mem (sp0 - 192#64 + 24#64) 0#64 := by
    rw [hs18_eq, cpuStep_c_sdsp, hs17_reg, hs16_reg, hs15_reg, hsp14]; rfl
  have hs18_load : CodeLoaded e.base (rootShaOffset e) s18.mem := by
    rw [hs18_mem]; exact codeLoaded_write64_caller hs17_load (by omega) hstkApart hplaced 24 (by omega) _
  obtain ⟨m19, hs19, hb19, hag19⟩ := step_rvc_sdsp hb18 hag18 hplaced hbase8 hs18_load 36 hs18_pc
    (by decide) (by decide) 0xf002#16 ((img_half 0x24 (by decide)).trans half_24)
    (caller_rvc_true _ (by decide)) 0x04#6 0#5 (dec16_b m18 hb18.bare).2.2.2.2.1
    (by rw [hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_win 32 (by omega) 0x04#6 rfl) (by rw [hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_al 32 (by omega) (by decide) 0x04#6 rfl)
  obtain ⟨s19, hs19_eq⟩ : ∃ s19, s19 = cpuStep s18 i18 := ⟨_, rfl⟩
  rw [← hs19_eq] at hag19
  have hs19_pc : s19.pc = e.base + 38#64 := by rw [hs19_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs18_pc, BitVec.add_assoc]; rfl
  have hs19_reg (r : Reg) : s19.reg r = s18.reg r := by rw [hs19_eq, cpuStep_c_sdsp]; rfl
  have hs19_mem : s19.mem = store64Mem s18.mem (sp0 - 192#64 + 32#64) 0#64 := by
    rw [hs19_eq, cpuStep_c_sdsp, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; rfl
  have hs19_load : CodeLoaded e.base (rootShaOffset e) s19.mem := by
    rw [hs19_mem]; exact codeLoaded_write64_caller hs18_load (by omega) hstkApart hplaced 32 (by omega) _
  obtain ⟨m20, hs20, hb20, hag20⟩ := step_rvc_sdsp hb19 hag19 hplaced hbase8 hs19_load 38 hs19_pc
    (by decide) (by decide) 0xf402#16 ((img_half 0x26 (by decide)).trans half_26)
    (caller_rvc_true _ (by decide)) 0x05#6 0#5 (dec16_b m19 hb19.bare).2.2.2.2.2.1
    (by rw [hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_win 40 (by omega) 0x05#6 rfl) (by rw [hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_al 40 (by omega) (by decide) 0x05#6 rfl)
  obtain ⟨s20, hs20_eq⟩ : ∃ s20, s20 = cpuStep s19 i19 := ⟨_, rfl⟩
  rw [← hs20_eq] at hag20
  have hs20_pc : s20.pc = e.base + 40#64 := by rw [hs20_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs19_pc, BitVec.add_assoc]; rfl
  have hs20_reg (r : Reg) : s20.reg r = s19.reg r := by rw [hs20_eq, cpuStep_c_sdsp]; rfl
  have hs20_mem : s20.mem = store64Mem s19.mem (sp0 - 192#64 + 40#64) 0#64 := by
    rw [hs20_eq, cpuStep_c_sdsp, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; rfl
  have hs20_load : CodeLoaded e.base (rootShaOffset e) s20.mem := by
    rw [hs20_mem]; exact codeLoaded_write64_caller hs19_load (by omega) hstkApart hplaced 40 (by omega) _
  obtain ⟨m21, hs21, hb21, hag21⟩ := step_rvc_sdsp hb20 hag20 hplaced hbase8 hs20_load 40 hs20_pc
    (by decide) (by decide) 0xf802#16 ((img_half 0x28 (by decide)).trans half_28)
    (caller_rvc_true _ (by decide)) 0x06#6 0#5 (dec16_b m20 hb20.bare).2.2.2.2.2.2.1
    (by rw [hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_win 48 (by omega) 0x06#6 rfl) (by rw [hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_al 48 (by omega) (by decide) 0x06#6 rfl)
  obtain ⟨s21, hs21_eq⟩ : ∃ s21, s21 = cpuStep s20 i20 := ⟨_, rfl⟩
  rw [← hs21_eq] at hag21
  have hs21_pc : s21.pc = e.base + 42#64 := by rw [hs21_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs20_pc, BitVec.add_assoc]; rfl
  have hs21_reg (r : Reg) : s21.reg r = s20.reg r := by rw [hs21_eq, cpuStep_c_sdsp]; rfl
  have hs21_mem : s21.mem = store64Mem s20.mem (sp0 - 192#64 + 48#64) 0#64 := by
    rw [hs21_eq, cpuStep_c_sdsp, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; rfl
  have hs21_load : CodeLoaded e.base (rootShaOffset e) s21.mem := by
    rw [hs21_mem]; exact codeLoaded_write64_caller hs20_load (by omega) hstkApart hplaced 48 (by omega) _
  obtain ⟨m22, hs22, hb22, hag22⟩ := step_rvc_sdsp hb21 hag21 hplaced hbase8 hs21_load 42 hs21_pc
    (by decide) (by decide) 0xfc02#16 ((img_half 0x2a (by decide)).trans half_2a)
    (caller_rvc_true _ (by decide)) 0x07#6 0#5 (dec16_b m21 hb21.bare).2.2.2.2.2.2.2.1
    (by rw [hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_win 56 (by omega) 0x07#6 rfl) (by rw [hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; exact mk_al 56 (by omega) (by decide) 0x07#6 rfl)
  obtain ⟨s22, hs22_eq⟩ : ∃ s22, s22 = cpuStep s21 i21 := ⟨_, rfl⟩
  rw [← hs22_eq] at hag22
  have hs22_pc : s22.pc = e.base + 44#64 := by rw [hs22_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs21_pc, BitVec.add_assoc]; rfl
  have hs22_reg (r : Reg) : s22.reg r = s21.reg r := by rw [hs22_eq, cpuStep_c_sdsp]; rfl
  have hs22_mem : s22.mem = store64Mem s21.mem (sp0 - 192#64 + 56#64) 0#64 := by
    rw [hs22_eq, cpuStep_c_sdsp, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]; rfl
  have hs22_load : CodeLoaded e.base (rootShaOffset e) s22.mem := by
    rw [hs22_mem]; exact codeLoaded_write64_caller hs21_load (by omega) hstkApart hplaced 56 (by omega) _
  -- Step 22: i22 @ 0x2c: ld s4, 0(s2)
  have hs22_s2 : s22.reg 18#5 = addr a.tree := by
    rw [hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hs14_reg (by decide), hs13_s2]
  have htree_win : RAMWindow (s22.reg 18#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hs22_s2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow_of_readPerm hf.2.2.2.2.2.2.2.2.1 ha.readPerm a.tree 8 (by omega)
      (by have := he.2.1; unfold Fits at this ⊢; omega)
      (fun j hj => by
        change Within a.tree 1032 (addr (a.tree + j))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := he.2.1; unfold Fits at this; omega)]; omega)
  have htree_al : (s22.reg 18#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hs22_s2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := he.2.1; unfold Fits at this; omega)]
    exact he.1
  obtain ⟨m23, hs23, hb23, hag23⟩ := step_base_load8 hb22 hag22 hplaced hbase8 hs22_load 44 hs22_pc
    (by decide) (by decide) 0x00093a03#32 ((img_word 0x2c (by decide)).trans word_2c)
    (by rw [img_half 0x2c (by decide)]; exact hbase_2c) 0#12 18#5 20#5 (dec32_a m22 hb22.bare).1
    htree_win htree_al
  obtain ⟨s23, hs23_eq⟩ : ∃ s23, s23 = cpuStep s22 i22 := ⟨_, rfl⟩
  rw [← hs23_eq] at hag23
  have hs23_pc : s23.pc = e.base + 48#64 := by rw [hs23_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs22_pc, BitVec.add_assoc]; rfl
  have hs23_reg {r : Reg} (hr20 : r ≠ 20#5) : s23.reg r = s22.reg r := by
    rw [hs23_eq, cpuStep_load8, cpuPut_reg_ne _ hr20]; rfl
  have hs23_mem : s23.mem = s22.mem := by rw [hs23_eq, cpuStep_load8, cpuPut_mem]; rfl
  -- Step 23: i23 @ 0x30: c.li s7, 0
  obtain ⟨m24, hs24, hb24, hag24⟩ := step_rvc_li hb23 hag23 hplaced hbase8 (hs23_mem ▸ hs22_load) 48 hs23_pc
    (by decide) (by decide) 0x4b81#16 ((img_half 0x30 (by decide)).trans half_30)
    (caller_rvc_true _ (by decide)) 0#6 23#5 (dec16_b m23 hb23.bare).2.2.2.2.2.2.2.2.1
  obtain ⟨s24, hs24_eq⟩ : ∃ s24, s24 = cpuStep s23 i23 := ⟨_, rfl⟩
  rw [← hs24_eq] at hag24
  have hs24_pc : s24.pc = e.base + 50#64 := by rw [hs24_eq, cpuStep_c_li, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs23_pc, BitVec.add_assoc]; rfl
  have hs24_s7 : s24.reg 23#5 = 0#64 := by rw [hs24_eq, cpuStep_c_li, cpuPut_reg_eq _ (by decide)]; rfl
  have hs24_reg {r : Reg} (hr23 : r ≠ 23#5) : s24.reg r = s23.reg r := by
    rw [hs24_eq, cpuStep_c_li, cpuPut_reg_ne _ hr23]; rfl
  have hs24_mem : s24.mem = s22.mem := by rw [hs24_eq, cpuStep_c_li, cpuPut_mem]; exact hs23_mem
  -- Outside & LoopInv fields for s24
  have hout_step (mem : Lantern.Reference.Memory) (k : Nat) (hk : k + 8 ≤ 192) (v : BitVec 64)
      (hpre : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → mem p = m p) :
      ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v p = m p :=
    outside_within_store64Mem mem m sp0 192 784 (by omega) (by omega) hpre k hk v
  have hs12_out : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → s12.mem p = m p := by
    have o2 := hs2_mem ▸ hout_step s1.mem 96 (by omega) _ (hs1_mem ▸ hout0)
    have o3 := hs3_mem ▸ hout_step s2.mem 104 (by omega) _ o2
    have o4 := hs4_mem ▸ hout_step s3.mem 112 (by omega) _ o3
    have o5 := hs5_mem ▸ hout_step s4.mem 120 (by omega) _ o4
    have o6 := hs6_mem ▸ hout_step s5.mem 128 (by omega) _ o5
    have o7 := hs7_mem ▸ hout_step s6.mem 136 (by omega) _ o6
    have o8 := hs8_mem ▸ hout_step s7.mem 144 (by omega) _ o7
    have o9 := hs9_mem ▸ hout_step s8.mem 152 (by omega) _ o8
    have o10 := hs10_mem ▸ hout_step s9.mem 160 (by omega) _ o9
    have o11 := hs11_mem ▸ hout_step s10.mem 168 (by omega) _ o10
    exact hs12_mem ▸ hout_step s11.mem 176 (by omega) _ o11
  have hs22_out : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → s22.mem p = m p := by
    have o15 := hs15_mem ▸ hout_step s12.mem 0 (by omega) _ hs12_out
    have o16 := hs16_mem ▸ hout_step s15.mem 8 (by omega) _ o15
    have o17 := hs17_mem ▸ hout_step s16.mem 16 (by omega) _ o16
    have o18 := hs18_mem ▸ hout_step s17.mem 24 (by omega) _ o17
    have o19 := hs19_mem ▸ hout_step s18.mem 32 (by omega) _ o18
    have o20 := hs20_mem ▸ hout_step s19.mem 40 (by omega) _ o19
    have o21 := hs21_mem ▸ hout_step s20.mem 48 (by omega) _ o20
    exact hs22_mem ▸ hout_step s21.mem 56 (by omega) _ o21
  have hs22_saved : SavedSlots s22.mem sp0 e.cpu := by
    have sv15 : SavedSlots s15.mem sp0 e.cpu := hs15_mem ▸ savedSlots_store_lt96 hsaved12 (by omega) 0 (by omega) 0#64
    have sv16 : SavedSlots s16.mem sp0 e.cpu := hs16_mem ▸ savedSlots_store_lt96 sv15 (by omega) 8 (by omega) 0#64
    have sv17 : SavedSlots s17.mem sp0 e.cpu := hs17_mem ▸ savedSlots_store_lt96 sv16 (by omega) 16 (by omega) 0#64
    have sv18 : SavedSlots s18.mem sp0 e.cpu := hs18_mem ▸ savedSlots_store_lt96 sv17 (by omega) 24 (by omega) 0#64
    have sv19 : SavedSlots s19.mem sp0 e.cpu := hs19_mem ▸ savedSlots_store_lt96 sv18 (by omega) 32 (by omega) 0#64
    have sv20 : SavedSlots s20.mem sp0 e.cpu := hs20_mem ▸ savedSlots_store_lt96 sv19 (by omega) 40 (by omega) 0#64
    have sv21 : SavedSlots s21.mem sp0 e.cpu := hs21_mem ▸ savedSlots_store_lt96 sv20 (by omega) 48 (by omega) 0#64
    exact hs22_mem ▸ savedSlots_store_lt96 sv21 (by omega) 56 (by omega) 0#64
  have hs23_s4 : s23.reg 20#5 = BitVec.ofNat 64 (DepositTreeRoot.countAt m a.tree >>> 0) := by
    rw [hs23_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hs22_s2,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    have hm_read : read64Mem s22.mem (addr a.tree) = read64Mem m (addr a.tree) := by
      rw [← show addr a.tree + BitVec.ofNat 64 0 = addr a.tree from BitVec.add_zero _]
      exact read64Mem_outside_tree (off := 0) hs22_out (by omega) he.2.1 (by omega) htreeApart
    rw [hm_read, Nat.shiftRight_zero]
    apply BitVec.eq_of_toNat_eq
    have hlt_pow : readLE m a.tree 8 < 2 ^ 64 := by
      have hp := readLE_lt_pow m a.tree 8
      rw [show (256 : Nat) ^ 8 = 2 ^ 64 from by decide] at hp
      exact hp
    unfold DepositTreeRoot.countAt
    rw [read64Mem_toNat_eq_readLE m a.tree (by have := he.2.1; unfold Fits at this ⊢; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
  have hzero_bytes0 : HoldsBytes s22.mem (sp0 - 192#64).toNat ⟨Array.replicate 32 0⟩ := by
    have hsp1_eq : sp0 - 192#64 = addr (sp0 - 192#64).toNat := by
      apply BitVec.eq_of_toNat_eq; simp [addr]
    have hfit0 : Fits (sp0 - 192#64).toNat 32 := by
      have := sp0.isLt; unfold Fits; rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_toNat sp0 192 (by omega)]; omega
    have hbase0 := holdsBytes_zero32_of_stores s12.mem (sp0 - 192#64).toNat hfit0
    have h18_eq : s18.mem = store64Mem (store64Mem (store64Mem (store64Mem s12.mem
        (addr (sp0 - 192#64).toNat) 0#64) (addr (sp0 - 192#64).toNat + 8#64) 0#64)
        (addr (sp0 - 192#64).toNat + 16#64) 0#64) (addr (sp0 - 192#64).toNat + 24#64) 0#64 := by
      rw [hs18_mem, hs17_mem, hs16_mem, hs15_mem, ← hsp1_eq, BitVec.add_zero]
    have hb18 : HoldsBytes s18.mem (sp0 - 192#64).toNat ⟨Array.replicate 32 0⟩ := h18_eq ▸ hbase0
    have hdisj (k : Nat) (hk : 32 ≤ k) (j : Nat) (hj : j < (⟨Array.replicate 32 0⟩ : ByteArray).size) :
        (sp0 - 192#64).toNat + j < sp0.toNat - 192 + k ∨
        sp0.toNat - 192 + k + 8 ≤ (sp0 - 192#64).toNat + j := by
      have hj32 : j < 32 := by simpa [ByteArray.size] using hj
      rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_toNat sp0 192 (by omega)]
      left; omega
    have hb19 := hs19_mem ▸ holdsBytes_store64_caller_disjoint hb18 (by omega) 32 (by omega) 0#64 (hdisj 32 (by omega)) hfit0
    have hb20 := hs20_mem ▸ holdsBytes_store64_caller_disjoint hb19 (by omega) 40 (by omega) 0#64 (hdisj 40 (by omega)) hfit0
    have hb21 := hs21_mem ▸ holdsBytes_store64_caller_disjoint hb20 (by omega) 48 (by omega) 0#64 (hdisj 48 (by omega)) hfit0
    exact hs22_mem ▸ holdsBytes_store64_caller_disjoint hb21 (by omega) 56 (by omega) 0#64 (hdisj 56 (by omega)) hfit0
  have hzero_bytes32 : HoldsBytes s22.mem ((sp0 - 192#64).toNat + 32) ⟨Array.replicate 32 0⟩ := by
    have hfit32 : Fits ((sp0 - 192#64).toNat + 32) 32 := by
      have := sp0.isLt; unfold Fits; rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_toNat sp0 192 (by omega)]; omega
    have ha32 : addr ((sp0 - 192#64).toNat + 32) = sp0 - 192#64 + 32#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [addr, BitVec.toNat_ofNat, show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
          show (32#64 : Addr) = BitVec.ofNat 64 32 from rfl,
          stack_sub_add_toNat sp0 192 32 (by omega) (by omega),
          stack_sub_toNat sp0 192 (by omega), Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]
    have ha40 : addr ((sp0 - 192#64).toNat + 32) + 8#64 = sp0 - 192#64 + 40#64 := by
      rw [ha32, BitVec.add_assoc]; rfl
    have ha48 : addr ((sp0 - 192#64).toNat + 32) + 16#64 = sp0 - 192#64 + 48#64 := by
      rw [ha32, BitVec.add_assoc]; rfl
    have ha56 : addr ((sp0 - 192#64).toNat + 32) + 24#64 = sp0 - 192#64 + 56#64 := by
      rw [ha32, BitVec.add_assoc]; rfl
    have h22_eq : s22.mem = store64Mem (store64Mem (store64Mem (store64Mem s18.mem
        (addr ((sp0 - 192#64).toNat + 32)) 0#64) (addr ((sp0 - 192#64).toNat + 32) + 8#64) 0#64)
        (addr ((sp0 - 192#64).toNat + 32) + 16#64) 0#64) (addr ((sp0 - 192#64).toNat + 32) + 24#64) 0#64 := by
      rw [hs22_mem, hs21_mem, hs20_mem, hs19_mem, ← ha56, ← ha48, ← ha40, ← ha32]
    exact h22_eq ▸ holdsBytes_zero32_of_stores s18.mem ((sp0 - 192#64).toNat + 32) hfit32
  have hinv : LoopInv e m a 0 s24 :=
    { pc := by rw [hs24_pc]; rfl
      sp := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
      gp_reg := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hs14_reg (by decide), hs13_reg (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]
      tp_reg := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hs14_reg (by decide), hs13_reg (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]
      s0_fp := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hs14_reg (by decide), hs13_reg (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]
      s11_reg := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hs14_reg (by decide), hs13_reg (by decide), hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg (by decide)]
      s2 := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_s2]
      s3 := by rw [hs24_reg (by decide), hs23_reg (by decide), hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hs14_s3]
      s4 := by rw [hs24_reg (by decide), hs23_s4]
      s7 := hs24_s7
      saved := hs24_mem ▸ hs22_saved
      loaded := hs24_mem ▸ hs22_load
      outside := hs24_mem ▸ hs22_out
      node := hs24_mem ▸ hzero_bytes0
      zero := hs24_mem ▸ hzero_bytes32 }
  refine ⟨m24, s24, hb24, hag24, hinv, ?_⟩
  intro mf sf evsTail htail
  have hev0 : mkEvent e.cpu i00 = { pc := e.base + 0#64, sp := sp0, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hpc0, hsp_eq]
  have hev1 : mkEvent s1 i01 = { pc := e.base + 2#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 96#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs1_pc, hs1_sp]
  have hev2 : mkEvent s2 i02 = { pc := e.base + 4#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 104#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs2_pc, hs2_reg, hs1_sp]
  have hev3 : mkEvent s3 i03 = { pc := e.base + 6#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 112#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs3_pc, hs3_reg, hs2_reg, hs1_sp]
  have hev4 : mkEvent s4 i04 = { pc := e.base + 8#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 120#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs4_pc, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev5 : mkEvent s5 i05 = { pc := e.base + 10#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 128#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs5_pc, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev6 : mkEvent s6 i06 = { pc := e.base + 12#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 136#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs6_pc, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev7 : mkEvent s7 i07 = { pc := e.base + 14#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 144#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs7_pc, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev8 : mkEvent s8 i08 = { pc := e.base + 16#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 152#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs8_pc, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev9 : mkEvent s9 i09 = { pc := e.base + 18#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 160#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs9_pc, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev10 : mkEvent s10 i10 = { pc := e.base + 20#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 168#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs10_pc, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev11 : mkEvent s11 i11 = { pc := e.base + 22#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 176#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs11_pc, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev12 : mkEvent s12 i12 = { pc := e.base + 24#64, sp := sp0 - 192#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs12_pc, hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev13 : mkEvent s13 i13 = { pc := e.base + 26#64, sp := sp0 - 192#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs13_pc, hs13_reg, hs12_reg, hs11_reg, hs10_reg, hs9_reg, hs8_reg, hs7_reg, hs6_reg, hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_sp]
  have hev14 : mkEvent s14 i14 = { pc := e.base + 28#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs14_pc, hsp14]
  have hev15 : mkEvent s15 i15 = { pc := e.base + 30#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 8#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs15_pc, hs15_reg, hsp14]
  have hev16 : mkEvent s16 i16 = { pc := e.base + 32#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 16#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs16_pc, hs16_reg, hs15_reg, hsp14]
  have hev17 : mkEvent s17 i17 = { pc := e.base + 34#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 24#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs17_pc, hs17_reg, hs16_reg, hs15_reg, hsp14]
  have hev18 : mkEvent s18 i18 = { pc := e.base + 36#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 32#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs18_pc, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
  have hev19 : mkEvent s19 i19 = { pc := e.base + 38#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 40#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs19_pc, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
  have hev20 : mkEvent s20 i20 = { pc := e.base + 40#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 48#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs20_pc, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
  have hev21 : mkEvent s21 i21 = { pc := e.base + 42#64, sp := sp0 - 192#64, accesses := [⟨true, sp0 - 192#64 + 56#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs21_pc, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
  have hev22 : mkEvent s22 i22 = { pc := e.base + 44#64, sp := sp0 - 192#64, accesses := [⟨false, addr a.tree + 0#64, 8⟩], target := none } := by
    have hs22_sp : s22.reg 2#5 = sp0 - 192#64 := by
      rw [hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs22_pc, hs22_sp, hs22_s2]
  have hev23 : mkEvent s23 i23 = { pc := e.base + 48#64, sp := sp0 - 192#64, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs23_pc, hs23_reg, hs22_reg, hs21_reg, hs20_reg, hs19_reg, hs18_reg, hs17_reg, hs16_reg, hs15_reg, hsp14]
  simp only [prologueEvents, List.cons_append, List.nil_append]
  rw [← hev0, ← hev1, ← hev2, ← hev3, ← hev4, ← hev5, ← hev6, ← hev7, ← hev8, ← hev9, ← hev10, ← hev11,
      ← hev12, ← hev13, ← hev14, ← hev15, ← hev16, ← hev17, ← hev18, ← hev19, ← hev20, ← hev21, ← hev22, ← hev23]
  refine step_walk_cons' hplaced (off := 0) (by decide) hpc0 hs1 rfl hs1_eq hag1 ?_
  refine step_walk_cons' hplaced (off := 2) (by decide) hs1_pc hs2 rfl hs2_eq hag2 ?_
  refine step_walk_cons' hplaced (off := 4) (by decide) hs2_pc hs3 rfl hs3_eq hag3 ?_
  refine step_walk_cons' hplaced (off := 6) (by decide) hs3_pc hs4 rfl hs4_eq hag4 ?_
  refine step_walk_cons' hplaced (off := 8) (by decide) hs4_pc hs5 rfl hs5_eq hag5 ?_
  refine step_walk_cons' hplaced (off := 10) (by decide) hs5_pc hs6 rfl hs6_eq hag6 ?_
  refine step_walk_cons' hplaced (off := 12) (by decide) hs6_pc hs7 rfl hs7_eq hag7 ?_
  refine step_walk_cons' hplaced (off := 14) (by decide) hs7_pc hs8 rfl hs8_eq hag8 ?_
  refine step_walk_cons' hplaced (off := 16) (by decide) hs8_pc hs9 rfl hs9_eq hag9 ?_
  refine step_walk_cons' hplaced (off := 18) (by decide) hs9_pc hs10 rfl hs10_eq hag10 ?_
  refine step_walk_cons' hplaced (off := 20) (by decide) hs10_pc hs11 rfl hs11_eq hag11 ?_
  refine step_walk_cons' hplaced (off := 22) (by decide) hs11_pc hs12 rfl hs12_eq hag12 ?_
  refine step_walk_cons' hplaced (off := 24) (by decide) hs12_pc hs13 rfl hs13_eq hag13 ?_
  refine step_walk_cons' hplaced (off := 26) (by decide) hs13_pc hs14 rfl hs14_eq hag14 ?_
  refine step_walk_cons' hplaced (off := 28) (by decide) hs14_pc hs15 rfl hs15_eq hag15 ?_
  refine step_walk_cons' hplaced (off := 30) (by decide) hs15_pc hs16 rfl hs16_eq hag16 ?_
  refine step_walk_cons' hplaced (off := 32) (by decide) hs16_pc hs17 rfl hs17_eq hag17 ?_
  refine step_walk_cons' hplaced (off := 34) (by decide) hs17_pc hs18 rfl hs18_eq hag18 ?_
  refine step_walk_cons' hplaced (off := 36) (by decide) hs18_pc hs19 rfl hs19_eq hag19 ?_
  refine step_walk_cons' hplaced (off := 38) (by decide) hs19_pc hs20 rfl hs20_eq hag20 ?_
  refine step_walk_cons' hplaced (off := 40) (by decide) hs20_pc hs21 rfl hs21_eq hag21 ?_
  refine step_walk_cons' hplaced (off := 42) (by decide) hs21_pc hs22 rfl hs22_eq hag22 ?_
  refine step_walk_cons' hplaced (off := 44) (by decide) hs22_pc hs23 rfl hs23_eq hag23 ?_
  exact step_walk_cons' hplaced (off := 48) (by decide) hs23_pc hs24 rfl hs24_eq hag24 htail

/-! ## Section 5: `caller_iter` (`i24..i43` + 2 `eval_e1_call`s) and `caller_loop` -/

private theorem srli1_of_shiftRight {c h : Nat} (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 (c >>> h) >>> 1 : Addr) = BitVec.ofNat 64 (c >>> (h + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 : c >>> h < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self c _) hc
  have hlt2 : c >>> (h + 1) < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self c _) hc
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.shiftRight_eq_div_pow]

private theorem and_one_ofNat (x : Nat) :
    ((BitVec.ofNat 64 x : Addr) &&& 1#64) = if x % 2 = 1 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1#64 : Addr).toNat = 1 from rfl]
  by_cases hodd : x % 2 = 1
  · simp [hodd, Nat.and_one_is_mod]
  · have hev : x % 2 = 0 := by omega
    simp [hev, Nat.and_one_is_mod]

private theorem e1_call_events_props {base sp0 : Addr} {leftPtr rightPtr outPtr : Nat}
    {mPre mPost : SailMachine} {s0 sPost ss : CPU} {evs : List Event}
    (hlo : 784 ≤ sp0.toNat) (hfit : Fits base.toNat (textSize shaOffset))
    (hp : E1CallPost base (sp0 - 192#64) ra0 shaOffset leftPtr rightPtr outPtr mPre s0 mPost sPost ss evs)
    (hL : ∀ p, Within leftPtr 32 p →
      Within (sp0 - 784#64).toNat 784 p ∨ Within outPtr 32 p ∨ Within 0 0 p ∨ True)
    (hsub : ∀ p, Within leftPtr 32 p ∨ Within rightPtr 32 p →
      Within (sp0 - 784#64).toNat 784 p ∨ Within aTree 1032 p)
    (hout_loc : ∀ p, Within outPtr 32 p →
      Within (sp0 - 784#64).toNat 784 p ∨ Within aOut 32 p) :
    evs.length ≤ 34 + 2 * (Crypto.RISCV64.callCode 64).length ∧
    (∀ ev ∈ evs,
      (sp0 - ev.sp).toNat ≤ 784 ∧
      (ev.target = none ∨ ev.target = some (shaEntry base shaOffset)) ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        Within (sp0 - 784#64).toNat 784 p ∨ Within base.toNat (textSize shaOffset) p ∨
        (acc.write = false ∧ Within aTree 1032 p) ∨
        (acc.write = true ∧ Within aOut 32 p)) := by
  have _ := hfit; have _ := hL
  refine ⟨hp.evs_len, ?_⟩
  intro ev hev
  have hsp_b : (sp0 - ev.sp).toNat ≤ 784 := by
    have hb592 := hp.evs_sp_bound ev hev
    rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl] at hb592
    have hsp1_le : sp0 - BitVec.ofNat 64 192 ≤ sp0 := by
      simp only [BitVec.le_def]; rw [stack_sub_toNat sp0 192 (by omega)]; omega
    have h592_le : (sp0 - BitVec.ofNat 64 192) - ev.sp ≤ sp0 - BitVec.ofNat 64 192 := by
      rw [BitVec.le_def, stack_sub_toNat sp0 192 (by omega)]; omega
    have hev_le : ev.sp ≤ sp0 - BitVec.ofNat 64 192 := by
      by_contra hlt
      have hgt : (sp0 - BitVec.ofNat 64 192).toNat < ev.sp.toNat := by
        simp only [BitVec.le_def, Nat.not_le] at hlt; exact hlt
      have hwrap : ((sp0 - BitVec.ofNat 64 192) - ev.sp).toNat =
          2 ^ 64 + (sp0 - BitVec.ofNat 64 192).toNat - ev.sp.toNat := by
        rw [BitVec.toNat_sub]; have := ev.sp.isLt; omega
      rw [hwrap, stack_sub_toNat sp0 192 (by omega)] at hb592
      have := ev.sp.isLt; omega
    have hev_le2 : ev.sp ≤ sp0 := BitVec.le_trans hev_le hsp1_le
    rw [BitVec.toNat_sub_of_le hev_le2]
    rw [BitVec.toNat_sub_of_le hev_le, stack_sub_toNat sp0 192 (by omega)] at hb592
    omega
  refine ⟨hsp_b, hp.evs_targets ev hev, ?_⟩
  intro acc hacc p had
  rcases hp.evs_accesses ev hev acc hacc p had with hstk | himg | ⟨hw, hlr⟩ | ⟨hw, ho⟩
  · exact Or.inl (within_sp1_592_to_784 hlo p hstk)
  · exact Or.inr (Or.inl himg)
  · rcases hsub p hlr with hs | ht
    · exact Or.inl hs
    · exact Or.inr (Or.inr (Or.inl ⟨hw, ht⟩))
  · rcases hout_loc p ho with hs | ho2
    · exact Or.inl hs
    · exact Or.inr (Or.inr (Or.inr ⟨hw, ho2⟩))

private theorem loopRun_size_eq (m : Lantern.Reference.Memory) (treeAddr : Nat) :
    ∀ h, (DepositTreeRoot.loopRun m treeAddr h).2.2 = DepositTreeRoot.countAt m treeAddr >>> h
  | 0 => by simp [DepositTreeRoot.loopRun]
  | h + 1 => by
    simp only [DepositTreeRoot.loopRun, DepositTreeRoot.loopStep]
    rw [loopRun_size_eq m treeAddr h, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem loopStep_fst_eq (m : Lantern.Reference.Memory) (treeAddr h : Nat)
    (st : ByteArray × ByteArray × Nat) :
    (DepositTreeRoot.loopStep m treeAddr h st).1 =
      if st.2.2 % 2 = 1 then DepositTreeRoot.hashPairBytes (bytesAt m (treeAddr + 8 + 32 * h) 32) st.1
      else DepositTreeRoot.hashPairBytes st.1 st.2.1 := by
  rcases st with ⟨a, b, c⟩; rfl

private theorem cpuStep_btype_bne_reg (s : CPU) (imm : BitVec 13) (rs2 rs1 r : Reg) :
    (cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)))).reg r = s.reg r := by
  dsimp only [cpuStep]; split <;> rfl

private theorem cpuStep_btype_bne_mem (s : CPU) (imm : BitVec 13) (rs2 rs1 : Reg) :
    (cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)))).mem = s.mem := by
  dsimp only [cpuStep]; split <;> rfl

private theorem cpuStep_btype_bne_pc_true (s : CPU) (imm : BitVec 13) (rs2 rs1 : Reg)
    (h : s.reg rs1 ≠ s.reg rs2) :
    (cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)))).pc =
      s.pc + imm.signExtend 64 := by
  dsimp only [cpuStep]; split
  · rfl
  · contradiction

private theorem cpuStep_btype_bne_pc_false (s : CPU) (imm : BitVec 13) (rs2 rs1 : Reg)
    (h : ¬(s.reg rs1 ≠ s.reg rs2)) :
    (cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BNE)))).pc =
      (cpuAdvance s 4).pc := by
  dsimp only [cpuStep]; split
  · contradiction
  · rfl

private theorem cpuStep_btype_bltu_reg (s : CPU) (imm : BitVec 13) (rs2 rs1 r : Reg) :
    (cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))).reg r = s.reg r := by
  dsimp only [cpuStep]; split <;> rfl

private theorem cpuStep_btype_bltu_mem (s : CPU) (imm : BitVec 13) (rs2 rs1 : Reg) :
    (cpuStep s (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)))).mem = s.mem := by
  dsimp only [cpuStep]; split <;> rfl

private theorem copy_events_props {base sp0 : Addr} (hlo : 784 ≤ sp0.toNat)
    (slot : DigestSlot) (ev : Event) (he : ev ∈ copyEvents base (sp0 - 192#64) slot) :
    (sp0 - ev.sp).toNat ≤ 784 ∧ ev.target = none ∧
    ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses, Within (sp0 - 784#64).toNat 784 p := by
  have h192 : (sp0 - (sp0 - 192#64)).toNat ≤ 784 := by
    have hs : (sp0 - 192#64).toNat = sp0.toNat - 192 := sp1_toNat sp0 (by omega)
    have hle : sp0 - 192#64 ≤ sp0 := by simp only [BitVec.le_def]; rw [hs]; omega
    rw [BitVec.toNat_sub_of_le hle, hs]
    omega
  have hacc (write : Bool) (k : Nat) (hk : k + 8 ≤ 192) (p : Addr)
      (hp : p ∈ DataAccess.addresses ⟨write, sp0 - 192#64 + BitVec.ofNat 64 k, 8⟩) :
      Within (sp0 - 784#64).toNat 784 p := by
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    unfold Within
    rw [BitVec.add_assoc, bv_ofNat_add]
    change (sp0 - BitVec.ofNat 64 784).toNat ≤
      (sp0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 (k+j)).toNat ∧ _
    rw [stack_sub_toNat sp0 784 hlo, stack_sub_add_toNat sp0 192 (k+j) (by omega) (by omega)]
    omega
  simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨h192, rfl, ?_⟩
  all_goals intro acc ha p hp
  all_goals simp only [List.mem_singleton] at ha
  all_goals subst acc
  · exact hacc false 64 (by decide) p hp
  · exact hacc false 72 (by decide) p hp
  · exact hacc false 80 (by decide) p hp
  · exact hacc false 88 (by decide) p hp
  · exact hacc true slot.stackOffset (by cases slot <;> decide) p hp
  · exact hacc true (slot.stackOffset + 8) (by cases slot <;> decide) p hp
  · exact hacc true (slot.stackOffset + 16) (by cases slot <;> decide) p hp
  · exact hacc true (slot.stackOffset + 24) (by cases slot <;> decide) p hp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
private theorem caller_iter {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {h : Nat} (hh : h < 32) {mIn : SailMachine} {sIn : CPU}
    (hbIn : ScalarBoard mIn) (hagIn : StateAgrees ramWindowPred mIn sIn)
    (hinv : LoopInv e m a h sIn) :
    ∃ mOut sOut ssPair, ScalarBoard mOut ∧ StateAgrees ramWindowPred mOut sOut ∧
      LoopInv e m a (h + 1) sOut ∧
      CallRecord e.base (e.cpu.reg 2#5) (rootShaOffset e) m a h ssPair ∧
      (∀ ev ∈ loopEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h [ssPair],
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 784 ∧
        (ev.target = none ∨ ev.target = some (e.base + 208#64) ∨ ev.target = some (shaEntry e.base (rootShaOffset e))) ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
          Within (e.cpu.reg 2#5 - 784#64).toNat 784 p ∨ Within e.base.toNat (textSize (rootShaOffset e)) p ∨
          (acc.write = false ∧ Within a.tree 1032 p) ∨
          (acc.write = true ∧ Within a.out 32 p)) ∧
      (loopEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h [ssPair]).length ≤
        36 + 2 * (34 + 2 * (Crypto.RISCV64.callCode 64).length) ∧
      ∀ mf sf evsTail, SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mOut sOut mf sf evsTail →
        SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mIn sIn mf sf
          (loopEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h [ssPair] ++ evsTail) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hplaced : CodePlaced e.base (rootShaOffset e) := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have htext : 320 ≤ textSize (rootShaOffset e) := by
    have hh := hplaced.link.1
    unfold textSize e1Offset e1Size at *
    omega
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hstkRam := runEnv_stackRAM hr
  have hsp_lo : 784 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hsp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.spAligned
  have hbd : e.bound = 784 := ha.stackBound
  have hstkApart : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within e.base.toNat (textSize (rootShaOffset e)) p := by
    intro p hp hw; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).1
      (by unfold Lantern.Proofs.RISCV64.Contract.image; rw [hf.2.1]; exact hw)
  have htreeApart : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within a.tree 1032 p := by
    intro p hp; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).2.1
  have houtApart_stk : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within a.out 32 p := by
    intro p hp; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).2.2
  let sp0 := e.cpu.reg 2#5
  have hsp_lo' : 784 ≤ sp0.toNat := hsp_lo
  let sp1 := sp0 - 192#64
  have hsp1_ram := sp1_ram hstkRam
  have hsp1_al16 := sp1_al16 hstkRam hsp16
  have hsp1_to : sp1.toNat = sp0.toNat - 192 := sp1_toNat sp0 (by omega)
  have hsp1_8 : sp1.toNat % 8 = 0 := by have h16 := hsp1_al16; change sp1.toNat % 16 = 0 at h16; omega
  have haddr_sp1 : addr sp1.toNat = sp1 := by simp [addr]
  have haddr_sp1_32 : addr (sp1.toNat + 32) = sp1 + 32#64 := by
    apply BitVec.eq_of_toNat_eq
    unfold addr
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsp1_to, show (32#64 : Addr).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := sp0.isLt; omega)]
  have haddr_sp1_64 : addr (sp1.toNat + 64) = sp1 + 64#64 := by
    apply BitVec.eq_of_toNat_eq
    unfold addr
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsp1_to, show (64#64 : Addr).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := sp0.isLt; omega)]
  have hpc0 : sIn.pc = e.base + 50#64 := by simpa [hh] using hinv.pc
  have hsp_in : sIn.reg 2#5 = sp1 := hinv.sp
  -- Step 24: i24 @ 0x32 (50): slli t0, s7, 5
  obtain ⟨m25, hs25, hb25, hag25⟩ := step_base_slli hbIn hagIn hplaced hbase8 hinv.loaded 50 hpc0
    (by decide) (by decide) 0x005b9293#32 ((img_word 0x32 (by decide)).trans word_32)
    (by rw [img_half 0x32 (by decide)]; exact hbase_32) 5#6 23#5 5#5 (dec32_a mIn hbIn.bare).2.1
  obtain ⟨s25, hs25_eq⟩ : ∃ s25, s25 = cpuStep sIn i24 := ⟨_, rfl⟩
  rw [← hs25_eq] at hag25
  have hs25_pc : s25.pc = e.base + 54#64 := by rw [hs25_eq, cpuStep_shiftiop_slli, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
  have hs25_t0 : s25.reg 5#5 = BitVec.ofNat 64 (32 * h) := by
    rw [hs25_eq, cpuStep_shiftiop_slli, cpuPut_reg_eq _ (by decide), hinv.s7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : h < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 5 < 2 ^ 6),
        Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : h * 2 ^ 5 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 32 * h < 2 ^ 64)]
    omega
  have hs25_reg {r : Reg} (hr5 : r ≠ 5#5) : s25.reg r = sIn.reg r := by
    rw [hs25_eq, cpuStep_shiftiop_slli, cpuPut_reg_ne _ hr5]; rfl
  have hs25_mem : s25.mem = sIn.mem := by rw [hs25_eq, cpuStep_shiftiop_slli, cpuPut_mem]; rfl
  -- Step 25: i25 @ 0x36 (54): add a0, s2, t0
  obtain ⟨m26, hs26, hb26, hag26⟩ := step_base_add hb25 hag25 hplaced hbase8 (hs25_mem ▸ hinv.loaded) 54 hs25_pc
    (by decide) (by decide) 0x00590533#32 ((img_word 0x36 (by decide)).trans word_36)
    (by rw [img_half 0x36 (by decide)]; exact hbase_36) 5#5 18#5 10#5 (dec32_a m25 hb25.bare).2.2.1
  obtain ⟨s26, hs26_eq⟩ : ∃ s26, s26 = cpuStep s25 i25 := ⟨_, rfl⟩
  rw [← hs26_eq] at hag26
  have hs26_pc : s26.pc = e.base + 58#64 := by rw [hs26_eq, cpuStep_rtype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs25_pc, BitVec.add_assoc]; rfl
  have hs26_a0 : s26.reg 10#5 = addr a.tree + BitVec.ofNat 64 (32 * h) := by
    rw [hs26_eq, cpuStep_rtype, cpuPut_reg_eq _ (by decide), hs25_reg (by decide), hinv.s2, hs25_t0]
  have hs26_reg {r : Reg} (hr10 : r ≠ 10#5) : s26.reg r = s25.reg r := by
    rw [hs26_eq, cpuStep_rtype, cpuPut_reg_ne _ hr10]; rfl
  have hs26_mem : s26.mem = sIn.mem := by rw [hs26_eq, cpuStep_rtype, cpuPut_mem]; exact hs25_mem
  -- Step 26: i26 @ 0x3a (58): c.addi a0, 8
  obtain ⟨m27, hs27, hb27, hag27⟩ := step_rvc_addi hb26 hag26 hplaced hbase8 (hs26_mem ▸ hinv.loaded) 58 hs26_pc
    (by decide) (by decide) 0x0521#16 ((img_half 0x3a (by decide)).trans half_3a)
    (caller_rvc_true _ (by decide)) 8#6 10#5 (dec16_b m26 hb26.bare).2.2.2.2.2.2.2.2.2.1
  obtain ⟨s27, hs27_eq⟩ : ∃ s27, s27 = cpuStep s26 i26 := ⟨_, rfl⟩
  rw [← hs27_eq] at hag27
  have hs27_pc : s27.pc = e.base + 60#64 := by rw [hs27_eq, cpuStep_c_addi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs26_pc, BitVec.add_assoc]; rfl
  have hs27_a0 : s27.reg 10#5 = addr (a.tree + 8 + 32 * h) := by
    rw [hs27_eq, cpuStep_c_addi, cpuPut_reg_eq _ (by decide), hs26_a0,
        show (8#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 8 from rfl,
        BitVec.add_assoc, bv_ofNat_add, addr_add_nat a.tree (32 * h + 8) (by have := he.2.1; unfold Fits at this; omega)]
    congr 1; omega
  have hs27_reg {r : Reg} (hr10 : r ≠ 10#5) : s27.reg r = s26.reg r := by
    rw [hs27_eq, cpuStep_c_addi, cpuPut_reg_ne _ hr10]; rfl
  have hs27_mem : s27.mem = sIn.mem := by rw [hs27_eq, cpuStep_c_addi, cpuPut_mem]; exact hs26_mem
  -- Step 27: i27 @ 0x3c (60): c.mv a1, sp
  obtain ⟨m28, hs28, hb28, hag28⟩ := step_rvc_mv hb27 hag27 hplaced hbase8 (hs27_mem ▸ hinv.loaded) 60 hs27_pc
    (by decide) (by decide) 0x858a#16 ((img_half 0x3c (by decide)).trans half_3c)
    (caller_rvc_true _ (by decide)) 11#5 2#5 (dec16_b m27 hb27.bare).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s28, hs28_eq⟩ : ∃ s28, s28 = cpuStep s27 i27 := ⟨_, rfl⟩
  rw [← hs28_eq] at hag28
  have hs28_pc : s28.pc = e.base + 62#64 := by rw [hs28_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs27_pc, BitVec.add_assoc]; rfl
  have hs28_a1 : s28.reg 11#5 = sp1 := by
    rw [hs28_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hsp_in]
  have hs28_reg {r : Reg} (hr11 : r ≠ 11#5) : s28.reg r = s27.reg r := by
    rw [hs28_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr11]; rfl
  have hs28_mem : s28.mem = sIn.mem := by rw [hs28_eq, cpuStep_c_mv, cpuPut_mem]; exact hs27_mem
  -- Step 28: i28 @ 0x3e (62): andi t1, s4, 1
  obtain ⟨m29, hs29, hb29, hag29⟩ := step_base_andi hb28 hag28 hplaced hbase8 (hs28_mem ▸ hinv.loaded) 62 hs28_pc
    (by decide) (by decide) 0x001a7313#32 ((img_word 0x3e (by decide)).trans word_3e)
    (by rw [img_half 0x3e (by decide)]; exact hbase_3e) 1#12 20#5 6#5 (dec32_a m28 hb28.bare).2.2.2.1
  obtain ⟨s29, hs29_eq⟩ : ∃ s29, s29 = cpuStep s28 i28 := ⟨_, rfl⟩
  rw [← hs29_eq] at hag29
  have hs29_pc : s29.pc = e.base + 66#64 := by rw [hs29_eq, cpuStep_itype_andi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs28_pc, BitVec.add_assoc]; rfl
  have hs29_t1 : s29.reg 6#5 =
      if (DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1 then 1#64 else 0#64 := by
    rw [hs29_eq, cpuStep_itype_andi, cpuPut_reg_eq _ (by decide), hs28_reg (by decide), hs27_reg (by decide),
        hs26_reg (by decide), hs25_reg (by decide), hinv.s4,
        show (1#12 : BitVec 12).signExtend 64 = 1#64 from rfl, and_one_ofNat]
  have hs29_reg {r : Reg} (hr6 : r ≠ 6#5) : s29.reg r = s28.reg r := by
    rw [hs29_eq, cpuStep_itype_andi, cpuPut_reg_ne _ hr6]; rfl
  have hs29_mem : s29.mem = sIn.mem := by rw [hs29_eq, cpuStep_itype_andi, cpuPut_mem]; exact hs28_mem
  -- Step 29: i29 @ 0x42 (66): bne x0, t1, +8
  obtain ⟨m30, hs30, hb30, hag30⟩ := step_base_bne hb29 hag29 hplaced hbase8 (hs29_mem ▸ hinv.loaded) 66 hs29_pc
    (by decide) (by decide) 0x00031463#32 ((img_word 0x42 (by decide)).trans word_42)
    (by rw [img_half 0x42 (by decide)]; exact hbase_42) 8#13 0#5 6#5 (dec32_a m29 hb29.bare).2.2.2.2.1
    (by decide)
  obtain ⟨s30, hs30_eq⟩ : ∃ s30, s30 = cpuStep s29 i29 := ⟨_, rfl⟩
  rw [← hs30_eq] at hag30
  have hev24 : mkEvent sIn i24 = { pc := e.base + 50#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hpc0, hsp_in]
  have hev25 : mkEvent s25 i25 = { pc := e.base + 54#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs25_pc, hs25_reg, hsp_in]
  have hev26 : mkEvent s26 i26 = { pc := e.base + 58#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs26_pc, hs26_reg, hs25_reg, hsp_in]
  have hev27 : mkEvent s27 i27 = { pc := e.base + 60#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs27_pc, hs27_reg, hs26_reg, hs25_reg, hsp_in]
  have hev28 : mkEvent s28 i28 = { pc := e.base + 62#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs28_pc, hs28_reg, hs27_reg, hs26_reg, hs25_reg, hsp_in]
  have hev29 : mkEvent s29 i29 = { pc := e.base + 66#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs29_pc, hs29_reg, hs28_reg, hs27_reg, hs26_reg, hs25_reg, hsp_in]
  -- Branch merge to pc = e.base + 74#64 (0x4a)
  let odd : Bool := decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1)
  let leftPtr1 : Nat := if odd then a.tree + 8 + 32 * h else sp1.toNat
  let rightPtr1 : Nat := if odd then sp1.toNat else sp1.toNat + 32
  let evs6 : List Event :=
    [ { pc := e.base + 50#64, sp := sp1, accesses := [], target := none },
      { pc := e.base + 54#64, sp := sp1, accesses := [], target := none },
      { pc := e.base + 58#64, sp := sp1, accesses := [], target := none },
      { pc := e.base + 60#64, sp := sp1, accesses := [], target := none },
      { pc := e.base + 62#64, sp := sp1, accesses := [], target := none },
      { pc := e.base + 66#64, sp := sp1, accesses := [], target := none } ]
  let evsBranch : List Event := evs6 ++
    (if odd then [] else
      [ { pc := e.base + 70#64, sp := sp1, accesses := [], target := none },
        { pc := e.base + 72#64, sp := sp1, accesses := [], target := none } ])
  have hbranch : ∃ mM sM, ScalarBoard mM ∧ StateAgrees ramWindowPred mM sM ∧
      sM.pc = e.base + 74#64 ∧
      sM.reg 2#5 = sp1 ∧
      sM.reg 3#5 = e.cpu.reg 3#5 ∧
      sM.reg 4#5 = e.cpu.reg 4#5 ∧
      sM.reg 8#5 = e.cpu.reg 8#5 ∧
      sM.reg 27#5 = e.cpu.reg 27#5 ∧
      sM.reg 18#5 = addr a.tree ∧
      sM.reg 19#5 = addr a.out ∧
      sM.reg 20#5 = BitVec.ofNat 64 (DepositTreeRoot.countAt m a.tree >>> h) ∧
      sM.reg 23#5 = BitVec.ofNat 64 h ∧
      sM.reg 10#5 = addr leftPtr1 ∧
      sM.reg 11#5 = addr rightPtr1 ∧
      sM.mem = sIn.mem ∧
      (∀ mf sf evsTail, SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mM sM mf sf evsTail →
        SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mIn sIn mf sf (evsBranch ++ evsTail)) := by
    by_cases hodd : (DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1
    · have hodd_true : odd = true := by dsimp only [odd]; exact decide_eq_true hodd
      have hne0 : s29.reg 6#5 ≠ s29.reg 0#5 := by
        rw [hs29_t1, ite_eq_left_of_eq_true _ _ (eq_true hodd), hs29_reg (by decide), hs28_reg (by decide),
            hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), show sIn.reg 0#5 = 0#64 from rfl]
        decide
      have hs30_pc : s30.pc = e.base + 74#64 := by
        rw [hs30_eq, cpuStep_btype_bne_pc_true _ _ _ _ hne0, hs29_pc, BitVec.add_assoc,
            show (66#64 : Addr) + (8#13 : BitVec 13).signExtend 64 = 74#64 from rfl]
      have hs30_reg (r : Reg) : s30.reg r = s29.reg r := by
        rw [hs30_eq, cpuStep_btype_bne_reg]
      have hs30_mem : s30.mem = sIn.mem := by
        rw [hs30_eq, cpuStep_btype_bne_mem, hs29_mem]
      refine ⟨m30, s30, hb30, hag30, hs30_pc,
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hsp_in],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.gp_reg],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.tp_reg],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s0_fp],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s11_reg],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s2],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s3],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s4],
        by rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s7],
        by dsimp only [leftPtr1]; simp only [hodd_true, ↓reduceIte]; rw [hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_a0],
        by dsimp only [rightPtr1]; simp only [hodd_true, ↓reduceIte]; rw [haddr_sp1, hs30_reg, hs29_reg (by decide), hs28_a1],
        hs30_mem, ?_⟩
      intro mf sf evsTail htail
      dsimp only [evsBranch, evs6]
      simp only [hodd_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]
      rw [← hev24, ← hev25, ← hev26, ← hev27, ← hev28, ← hev29]
      refine step_walk_cons' hplaced (off := 50) (by decide) hpc0 hs25 rfl hs25_eq hag25 ?_
      refine step_walk_cons' hplaced (off := 54) (by decide) hs25_pc hs26 rfl hs26_eq hag26 ?_
      refine step_walk_cons' hplaced (off := 58) (by decide) hs26_pc hs27 rfl hs27_eq hag27 ?_
      refine step_walk_cons' hplaced (off := 60) (by decide) hs27_pc hs28 rfl hs28_eq hag28 ?_
      refine step_walk_cons' hplaced (off := 62) (by decide) hs28_pc hs29 rfl hs29_eq hag29 ?_
      exact step_walk_cons' hplaced (off := 66) (by decide) hs29_pc hs30 rfl hs30_eq hag30 htail
    · have hodd_false : odd = false := by dsimp only [odd]; exact decide_eq_false hodd
      have hev0 : ¬(s29.reg 6#5 ≠ s29.reg 0#5) := by
        rw [hs29_t1, ite_eq_right_of_eq_false _ _ (eq_false hodd), hs29_reg (by decide), hs28_reg (by decide),
            hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), show sIn.reg 0#5 = 0#64 from rfl]
        decide
      have hs30_pc : s30.pc = e.base + 70#64 := by
        rw [hs30_eq, cpuStep_btype_bne_pc_false _ _ _ _ hev0]; dsimp only [cpuAdvance]; rw [hs29_pc, BitVec.add_assoc]; rfl
      have hs30_reg (r : Reg) : s30.reg r = s29.reg r := by
        rw [hs30_eq, cpuStep_btype_bne_reg]
      have hs30_mem : s30.mem = sIn.mem := by
        rw [hs30_eq, cpuStep_btype_bne_mem, hs29_mem]
      -- Step 30: i30 @ 0x46 (70): c.mv a0, sp
      obtain ⟨m31, hs31, hb31, hag31⟩ := step_rvc_mv hb30 hag30 hplaced hbase8 (hs30_mem ▸ hinv.loaded) 70 hs30_pc
        (by decide) (by decide) 0x850a#16 ((img_half 0x46 (by decide)).trans half_46)
        (caller_rvc_true _ (by decide)) 10#5 2#5 (dec16_b m30 hb30.bare).2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨s31, hs31_eq⟩ : ∃ s31, s31 = cpuStep s30 i30 := ⟨_, rfl⟩
      rw [← hs31_eq] at hag31
      have hs31_pc : s31.pc = e.base + 72#64 := by rw [hs31_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs30_pc, BitVec.add_assoc]; rfl
      have hs31_a0 : s31.reg 10#5 = sp1 := by
        rw [hs31_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs30_reg, hs29_reg (by decide),
            hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hsp_in]
      have hs31_reg {r : Reg} (hr10 : r ≠ 10#5) : s31.reg r = s30.reg r := by
        rw [hs31_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr10]; rfl
      have hs31_mem : s31.mem = sIn.mem := by rw [hs31_eq, cpuStep_c_mv, cpuPut_mem]; exact hs30_mem
      -- Step 31: i31 @ 0x48 (72): c.addi4spn a1, sp, 32
      obtain ⟨m32, hs32, hb32, hag32⟩ := step_rvc_addi4spn hb31 hag31 hplaced hbase8 (hs31_mem ▸ hinv.loaded) 72 hs31_pc
        (by decide) (by decide) 0x100c#16 ((img_half 0x48 (by decide)).trans half_48)
        (caller_rvc_true _ (by decide)) 3#3 8#8 (dec16_b m31 hb31.bare).2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨s32, hs32_eq⟩ : ∃ s32, s32 = cpuStep s31 i31 := ⟨_, rfl⟩
      rw [← hs32_eq] at hag32
      have hs32_pc : s32.pc = e.base + 74#64 := by rw [hs32_eq, cpuStep_c_addi4spn, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs31_pc, BitVec.add_assoc]; rfl
      have hs32_a1 : s32.reg 11#5 = sp1 + 32#64 := by
        rw [hs32_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (3#3 : BitVec 3).toNat) = 11#5 from rfl,
            cpuPut_reg_eq _ (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide),
            hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hsp_in]
        rfl
      have hs32_reg {r : Reg} (hr11 : r ≠ 11#5) : s32.reg r = s31.reg r := by
        rw [hs32_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (3#3 : BitVec 3).toNat) = 11#5 from rfl,
            cpuPut_reg_ne _ hr11]; rfl
      have hs32_mem : s32.mem = sIn.mem := by rw [hs32_eq, cpuStep_c_addi4spn, cpuPut_mem]; exact hs31_mem
      have hev30 : mkEvent s30 i30 = { pc := e.base + 70#64, sp := sp1, accesses := [], target := none } := by
        simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs30_pc, hs30_reg, hs29_reg, hs28_reg, hs27_reg, hs26_reg, hs25_reg, hsp_in]
      have hev31 : mkEvent s31 i31 = { pc := e.base + 72#64, sp := sp1, accesses := [], target := none } := by
        simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs31_pc, hs31_reg, hs30_reg, hs29_reg, hs28_reg, hs27_reg, hs26_reg, hs25_reg, hsp_in]
      refine ⟨m32, s32, hb32, hag32, hs32_pc,
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hsp_in],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.gp_reg],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.tp_reg],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s0_fp],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s11_reg],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s2],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s3],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s4],
        by rw [hs32_reg (by decide), hs31_reg (by decide), hs30_reg, hs29_reg (by decide), hs28_reg (by decide), hs27_reg (by decide), hs26_reg (by decide), hs25_reg (by decide), hinv.s7],
        by dsimp only [leftPtr1]; simp only [hodd_false, Bool.false_eq_true, ↓reduceIte]; rw [hs32_reg (by decide), hs31_a0, haddr_sp1],
        by dsimp only [rightPtr1]; simp only [hodd_false, Bool.false_eq_true, ↓reduceIte]; rw [hs32_a1, haddr_sp1_32],
        hs32_mem, ?_⟩
      intro mf sf evsTail htail
      dsimp only [evsBranch, evs6]
      simp only [hodd_false, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [← hev24, ← hev25, ← hev26, ← hev27, ← hev28, ← hev29, ← hev30, ← hev31]
      refine step_walk_cons' hplaced (off := 50) (by decide) hpc0 hs25 rfl hs25_eq hag25 ?_
      refine step_walk_cons' hplaced (off := 54) (by decide) hs25_pc hs26 rfl hs26_eq hag26 ?_
      refine step_walk_cons' hplaced (off := 58) (by decide) hs26_pc hs27 rfl hs27_eq hag27 ?_
      refine step_walk_cons' hplaced (off := 60) (by decide) hs27_pc hs28 rfl hs28_eq hag28 ?_
      refine step_walk_cons' hplaced (off := 62) (by decide) hs28_pc hs29 rfl hs29_eq hag29 ?_
      refine step_walk_cons' hplaced (off := 66) (by decide) hs29_pc hs30 rfl hs30_eq hag30 ?_
      refine step_walk_cons' hplaced (off := 70) (by decide) hs30_pc hs31 rfl hs31_eq hag31 ?_
      exact step_walk_cons' hplaced (off := 72) (by decide) hs31_pc hs32 rfl hs32_eq hag32 htail
  obtain ⟨mM, sM, hbM, hagM, hsM_pc, hsM_sp, hsM_gp, hsM_tp, hsM_s0, hsM_s11, hsM_s2, hsM_s3, hsM_s4, hsM_s7,
      hsM_a0, hsM_a1, hsM_mem, hwalkM⟩ := hbranch
  -- Steps 32..34: i32 @ 0x4a (74), i33 @ 0x4c (76), i34 @ 0x50 (80)
  obtain ⟨m33, hs33, hb33, hag33⟩ := step_rvc_addi4spn hbM hagM hplaced hbase8 (hsM_mem ▸ hinv.loaded) 74 hsM_pc
    (by decide) (by decide) 0x0090#16 ((img_half 0x4a (by decide)).trans half_4a)
    (caller_rvc_true _ (by decide)) 4#3 16#8 (dec16_b mM hbM.bare).2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨s33, hs33_eq⟩ : ∃ s33, s33 = cpuStep sM i32 := ⟨_, rfl⟩
  rw [← hs33_eq] at hag33
  have hs33_pc : s33.pc = e.base + 76#64 := by rw [hs33_eq, cpuStep_c_addi4spn, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hsM_pc, BitVec.add_assoc]; rfl
  have hs33_a2 : s33.reg 12#5 = addr (sp1.toNat + 64) := by
    rw [hs33_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (4#3 : BitVec 3).toNat) = 12#5 from rfl, cpuPut_reg_eq _ (by decide), hsM_sp, haddr_sp1_64]; rfl
  have hs33_reg {r : Reg} (hr12 : r ≠ 12#5) : s33.reg r = sM.reg r := by
    rw [hs33_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (4#3 : BitVec 3).toNat) = 12#5 from rfl, cpuPut_reg_ne _ hr12]; rfl
  have hs33_mem : s33.mem = sIn.mem := by rw [hs33_eq, cpuStep_c_addi4spn, cpuPut_mem]; exact hsM_mem
  obtain ⟨m34, hs34, hb34, hag34⟩ := step_base_auipc hb33 hag33 hplaced hbase8 (hs33_mem ▸ hinv.loaded) 76 hs33_pc
    (by decide) (by decide) 0x00000097#32 ((img_word 0x4c (by decide)).trans word_4c)
    (by rw [img_half 0x4c (by decide)]; exact hbase_4c) 0#20 1#5 (dec32_a m33 hb33.bare).2.2.2.2.2.1
  obtain ⟨s34, hs34_eq⟩ : ∃ s34, s34 = cpuStep s33 i33 := ⟨_, rfl⟩
  rw [← hs34_eq] at hag34
  have hs34_pc : s34.pc = e.base + 80#64 := by rw [hs34_eq, cpuStep_utype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs33_pc, BitVec.add_assoc]; rfl
  have hs34_ra : s34.reg 1#5 = e.base + 76#64 := by
    rw [hs34_eq, cpuStep_utype, cpuPut_reg_eq _ (by decide), hs33_pc,
        show ((0#20 : BitVec 20) +++ 0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs34_reg {r : Reg} (hr1 : r ≠ 1#5) : s34.reg r = s33.reg r := by
    rw [hs34_eq, cpuStep_utype, cpuPut_reg_ne _ hr1]; rfl
  have hs34_mem : s34.mem = sIn.mem := by rw [hs34_eq, cpuStep_utype, cpuPut_mem]; exact hs33_mem
  have ht2_c1 : (s34.reg 1#5 + (0x084#12 : BitVec 12).signExtend 64).toNat % 2 = 0 := by
    rw [hs34_ra, BitVec.add_assoc, show (76#64 : Addr) + (0x084#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 208 from rfl]
    exact pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨m35, hs35, hb35, hag35⟩ := step_base_jalr hb34 hag34 hplaced hbase8 (hs34_mem ▸ hinv.loaded) 80 hs34_pc
    (by decide) (by decide) 0x084080e7#32 ((img_word 0x50 (by decide)).trans word_50)
    (by rw [img_half 0x50 (by decide)]; exact hbase_50) 0x084#12 1#5 1#5 (dec32_a m34 hb34.bare).2.2.2.2.2.2 ht2_c1
  obtain ⟨s35, hs35_eq⟩ : ∃ s35, s35 = cpuStep s34 i34 := ⟨_, rfl⟩
  rw [← hs35_eq] at hag35
  have hs35_pc : s35.pc = e.base + 208#64 := by
    rw [hs35_eq, cpuStep_jalr, cpuPut_pc, hs34_ra, BitVec.add_assoc,
        show (76#64 : Addr) + (0x084#12 : BitVec 12).signExtend 64 = 208#64 from rfl]
    exact and_not_one_eq_self _ (pc_mod2_at hplaced hbase8 (by omega) (by decide))
  have hs35_ra : s35.reg 1#5 = e.base + 84#64 := by
    rw [hs35_eq, cpuStep_jalr, cpuPut_reg_eq _ (by decide)]; dsimp only [cpuAdvance]; rw [hs34_pc, BitVec.add_assoc]; rfl
  have hs35_reg {r : Reg} (hr1 : r ≠ 1#5) : s35.reg r = s34.reg r := by
    rw [hs35_eq, cpuStep_jalr, cpuPut_reg_ne _ hr1]; rfl
  have hs35_mem : s35.mem = sIn.mem := by rw [hs35_eq, cpuStep_jalr, cpuPut_mem]; exact hs34_mem
  -- First `eval_e1_call`
  have htree_fit : Fits (a.tree + 8 + 32 * h) 32 := by have := he.2.1; unfold Fits at this ⊢; omega
  have hsp1_fit : Fits sp1.toNat 32 := by have := sp0.isLt; unfold Fits; rw [hsp1_to]; omega
  have hsp1_32_fit : Fits (sp1.toNat + 32) 32 := by have := sp0.isLt; unfold Fits; rw [hsp1_to]; omega
  have hleft1_8 : leftPtr1 % 8 = 0 := by
    dsimp only [leftPtr1]; split
    · have := he.1; omega
    · exact hsp1_8
  have hleft1_fit : Fits leftPtr1 32 := by
    dsimp only [leftPtr1]; split; exact htree_fit; exact hsp1_fit
  have hleft1_ram : RAMWindow (addr leftPtr1) 32 := by
    dsimp only [leftPtr1]; split
    · exact ramWindow_of_readPerm hf.2.2.2.2.2.2.2.2.1 ha.readPerm (a.tree + 8 + 32 * h) 32 (by omega) htree_fit
        (fun j hj => by
          change Within a.tree 1032 (addr (a.tree + 8 + 32 * h + j))
          unfold Within addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold Fits at htree_fit; omega)]; omega)
    · rw [haddr_sp1]; simpa [BitVec.add_zero] using sp1_win hstkRam 0 32 (by omega) (by omega)
  have hright1_8 : rightPtr1 % 8 = 0 := by
    dsimp only [rightPtr1]; split
    · exact hsp1_8
    · have := hsp1_8; omega
  have hright1_fit : Fits rightPtr1 32 := by
    dsimp only [rightPtr1]; split; exact hsp1_fit; exact hsp1_32_fit
  have hright1_ram : RAMWindow (addr rightPtr1) 32 := by
    dsimp only [rightPtr1]; split
    · rw [haddr_sp1]; simpa [BitVec.add_zero] using sp1_win hstkRam 0 32 (by omega) (by omega)
    · rw [haddr_sp1_32]; exact sp1_win hstkRam 32 32 (by omega) (by omega)
  have htemp_fit : Fits (sp1.toNat + 64) 32 := by have := sp0.isLt; unfold Fits; rw [hsp1_to]; omega
  have htemp_8 : (sp1.toNat + 64) % 8 = 0 := by omega
  have htemp_ram : RAMWindow (addr (sp1.toNat + 64)) 32 := by
    rw [haddr_sp1_64]; exact sp1_win hstkRam 64 32 (by omega) (by omega)
  have hcopy_ram : RAMWindow sp1 96 := by simpa [BitVec.add_zero] using sp1_win hstkRam 0 96 (by omega) (by omega)
  have hstack_32 (k : Nat) (hk : k + 32 ≤ 192) (p : Addr)
      (hw : Within (sp1.toNat + k) 32 p) : Within (sp0 - 784#64).toNat 784 p :=
    within_sp1_of_buf32 (by omega) k hk p hw
  have htemp_code : ∀ p, Within (sp1.toNat + 64) 32 p → ¬Within e.base.toNat (textSize (rootShaOffset e)) p :=
    fun p hp => hstkApart p (hstack_32 64 (by decide) p hp)
  have hcopy_code (slot : DigestSlot) : ∀ p, Within (sp1.toNat + slot.stackOffset) 32 p →
      ¬Within e.base.toNat (textSize (rootShaOffset e)) p :=
    fun p hp => hstkApart p (hstack_32 slot.stackOffset (by cases slot <;> decide) p hp)
  have hstk_e1_to : (sp1 - 592#64).toNat = sp0.toNat - 784 := by
    change (sp0 - 192#64 - 592#64).toNat = sp0.toNat - 784
    rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
        show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
        stack_sub_toNat (sp0 - BitVec.ofNat 64 192) 592 (by rw [stack_sub_toNat sp0 192 (by omega)]; omega),
        stack_sub_toNat sp0 192 (by omega)]
    omega
  have hstk784_to : (sp0 - 784#64).toNat = sp0.toNat - 784 := by
    rw [show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl, stack_sub_toNat sp0 784 (by omega)]
  have hstk_sub_784 (p : Addr) (hp : Within (sp1 - 592#64).toNat 592 p) :
      Within (sp0 - 784#64).toNat 784 p := by
    unfold Within at hp ⊢; rw [hstk_e1_to] at hp; rw [hstk784_to]; omega
  have hstk_e1_1 : ∀ p, Within (sp1 - 592#64).toNat 592 p →
      ¬Within e.base.toNat (textSize (rootShaOffset e)) p ∧ ¬Within leftPtr1 32 p ∧ ¬Within rightPtr1 32 p ∧ ¬Within (sp1.toNat + 64) 32 p := by
    intro p hp
    have hlt_sp1 : p.toNat < sp1.toNat := by
      unfold Within at hp; rw [hstk_e1_to] at hp; rw [hsp1_to]; omega
    refine ⟨hstkApart p (hstk_sub_784 p hp), ?_, ?_, fun h => by unfold Within at h; omega⟩
    · dsimp only [leftPtr1]; split
      · intro ht; exact htreeApart p (hstk_sub_784 p hp) (by unfold Within at ht ⊢; omega)
      · intro h; unfold Within at h; omega
    · dsimp only [rightPtr1]; split <;> (intro h; unfold Within at h; omega)
  have hentry1 : Lantern.Reference.E1Hash2.entry s35.mem ⟨leftPtr1, rightPtr1, sp1.toNat+64⟩ := by
    refine ⟨hleft1_8, hleft1_fit, hright1_8, hright1_fit, htemp_8, htemp_fit, ?_, ?_⟩
    · dsimp only [leftPtr1]; split
      · by_contra hn
        let b := max (a.tree + 8 + 32 * h) (sp1.toNat + 64)
        have hlt : b < 2^64 := by unfold b; unfold Fits at htree_fit htemp_fit; omega
        have hb : (addr b).toNat = b := Nat.mod_eq_of_lt hlt
        unfold Apart at hn
        apply htreeApart (addr b) (hstack_32 64 (by decide) (addr b) ?_)
        · unfold Within
          rw [hb]
          unfold b
          omega
        · unfold Within
          rw [hb]
          unfold b
          omega
      · unfold Apart; omega
    · dsimp only [rightPtr1]; split <;> unfold Apart <;> omega
  have hra84_even : (e.base + 84#64).toNat % 2 = 0 := pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨mC1Raw, sC1Raw, ss1, evs1, hpostC1⟩ := eval_e1_call hb35 hag35 hplaced hbase8 (hs35_mem ▸ hinv.loaded)
    hs35_pc hs35_ra hra84_even
    (by rw [hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_sp])
    hsp1_al16 hsp1_ram
    (by rw [hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_a0])
    hleft1_8 hleft1_fit hleft1_ram
    (by rw [hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_a1])
    hright1_8 hright1_fit hright1_ram
    (by rw [hs35_reg (by decide), hs34_reg (by decide), hs33_a2])
    htemp_8 htemp_fit htemp_ram hentry1 hstk_e1_1 htemp_code
  -- Node/Zero/Saved/Outside after Call 1
  have hC1_raw_sp : sC1Raw.reg 2#5 = sp1 := by
    rw [hpostC1.pres 2 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_sp]
  obtain ⟨sC1, hC1_eq⟩ : ∃ sC1, sC1 = copyCPU sC1Raw .node := ⟨_, rfl⟩
  have hC1_copy := replayCopy .node hplaced hbase8 hpostC1.loaded hpostC1.board hpostC1.agree
    hpostC1.pc hC1_raw_sp hcopy_ram hsp1_8 (hcopy_code .node)
  rw [← hC1_eq] at hC1_copy
  obtain ⟨mC1, hC1_board, hC1_agree, hC1_loaded, hC1_pc, hC1_pres, hC1_frame, hC1_walk⟩ := hC1_copy
  have hs35_node : bytesAt s35.mem sp1.toNat 32 = (DepositTreeRoot.loopRun m a.tree h).1 := by
    rw [hs35_mem]
    have hn := bytesAt_eq_of_holdsBytes hinv.node
    rw [(DepositTreeRoot.loopRun_sizes m a.tree h).1] at hn
    exact hn
  have hs35_zero : bytesAt s35.mem (sp1.toNat + 32) 32 = (DepositTreeRoot.loopRun m a.tree h).2.1 := by
    rw [hs35_mem]
    have hz := bytesAt_eq_of_holdsBytes hinv.zero
    rw [(DepositTreeRoot.loopRun_sizes m a.tree h).2] at hz
    exact hz
  have hs35_branch : bytesAt s35.mem (a.tree + 8 + 32 * h) 32 = bytesAt m (a.tree + 8 + 32 * h) 32 := by
    rw [hs35_mem]; apply bytesAt_congr; intro j hj
    apply hinv.outside
    intro hstk; apply htreeApart _ hstk
    have hlt_b : a.tree + 8 + 32 * h + j < 2 ^ 64 := by unfold Fits at htree_fit; omega
    unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) hlt_b]; omega
  have hdig1_eq : DepositTreeRoot.hashPairBytes (bytesAt s35.mem leftPtr1 32) (bytesAt s35.mem rightPtr1 32) =
      (DepositTreeRoot.loopRun m a.tree (h + 1)).1 := by
    change _ = (DepositTreeRoot.loopStep m a.tree h (DepositTreeRoot.loopRun m a.tree h)).1
    rw [loopStep_fst_eq, loopRun_size_eq]
    by_cases hodd : (DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1
    · have hodd_true : odd = true := by dsimp only [odd]; exact decide_eq_true hodd
      split
      · dsimp only [leftPtr1, rightPtr1]; simp only [hodd_true, ↓reduceIte, hs35_branch, hs35_node]
      · contradiction
    · have hodd_false : odd = false := by dsimp only [odd]; exact decide_eq_false hodd
      split
      · contradiction
      · dsimp only [leftPtr1, rightPtr1]; simp only [hodd_false, Bool.false_eq_true, ↓reduceIte, hs35_node, hs35_zero]
  have hC1_node : HoldsBytes sC1.mem sp1.toNat (DepositTreeRoot.loopRun m a.tree (h + 1)).1 := by
    have hdigest := bytesAt_eq_of_holdsBytes (hdig1_eq ▸ hpostC1.digest)
    rw [(DepositTreeRoot.loopRun_sizes m a.tree (h + 1)).1] at hdigest
    have hcopy := copyCPU_bytes .node hC1_raw_sp hcopy_ram
    rw [hdigest, ← hC1_eq] at hcopy
    simpa only [DigestSlot.stackOffset, Nat.add_zero] using hcopy
  have hC1_zero : HoldsBytes sC1.mem (sp1.toNat + 32) (DepositTreeRoot.loopRun m a.tree h).2.1 := by
    apply holdsBytes_congr hinv.zero
    intro j hj
    have hj32 : j < 32 := by simpa [(DepositTreeRoot.loopRun_sizes m a.tree h).2] using hj
    rw [← hs35_mem]
    rw [hC1_frame]
    apply hpostC1.outside
    · unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold Fits at hsp1_32_fit; omega)]; dsimp only [sp1, sp0]; omega
    · rw [hstk_e1_to]; unfold Within addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold Fits at hsp1_32_fit; omega), hsp1_to]
      dsimp only [sp1, sp0]; omega
    · simp only [DigestSlot.stackOffset]
      have hjaddr : (addr (sp1.toNat + 32 + j)).toNat = sp1.toNat + 32 + j :=
        Nat.mod_eq_of_lt (by unfold Fits at hsp1_32_fit; omega)
      change ¬Within (sp1.toNat + 0) 32 (addr (sp1.toNat + 32 + j))
      rw [Within, hjaddr]
      omega
  have hC1_outside : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → sC1.mem p = m p := by
    intro p hp
    rw [← hinv.outside p hp, ← hs35_mem]
    rw [hC1_frame]
    apply hpostC1.outside
    · intro h32; exact hp (within_sp1_of_buf32 (by omega) 64 (by omega) p h32)
    · intro h592; exact hp (hstk_sub_784 p h592)
    · intro h32; exact hp (hstack_32 0 (by decide) p h32)
  have hC1_saved : SavedSlots sC1.mem sp0 e.cpu := by
    apply savedSlots_outside (hs35_mem ▸ hinv.saved) (by omega)
    intro p hp1 hp2
    rw [hC1_frame]
    apply hpostC1.outside
    · unfold Within at hp1 ⊢; rw [hsp1_to]; omega
    · unfold Within; rw [hstk_e1_to]; omega
    · simp only [DigestSlot.stackOffset]
      unfold Within at hp1 ⊢
      rw [hsp1_to]
      omega
  -- Preserved regs after Call 1
  have hC1_sp : sC1.reg 2#5 = sp1 := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 2 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_sp]
  have hC1_gp : sC1.reg 3#5 = e.cpu.reg 3#5 := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 3 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_gp]
  have hC1_tp : sC1.reg 4#5 = e.cpu.reg 4#5 := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 4 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_tp]
  have hC1_s0 : sC1.reg 8#5 = e.cpu.reg 8#5 := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 8 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_s0]
  have hC1_s11 : sC1.reg 27#5 = e.cpu.reg 27#5 := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 27 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_s11]
  have hC1_s2 : sC1.reg 18#5 = addr a.tree := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 18 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_s2]
  have hC1_s3 : sC1.reg 19#5 = addr a.out := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 19 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_s3]
  have hC1_s4 : sC1.reg 20#5 = BitVec.ofNat 64 (DepositTreeRoot.countAt m a.tree >>> h) := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 20 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_s4]
  have hC1_s7 : sC1.reg 23#5 = BitVec.ofNat 64 h := by
    rw [hC1_pres _ (by decide) (by decide) (by decide) (by decide), hpostC1.pres 23 (by decide), hs35_reg (by decide), hs34_reg (by decide), hs33_reg (by decide), hsM_s7]
  -- Steps 35..39: i35 @ 0x64 (84)..i39 @ 0x6e (94)
  obtain ⟨m36, hs36, hb36, hag36⟩ := step_rvc_addi4spn hC1_board hC1_agree hplaced hbase8 hC1_loaded 100 hC1_pc
    (by decide) (by decide) 0x1008#16 ((img_half 0x64 (by decide)).trans half_64)
    (caller_rvc_true _ (by decide)) 2#3 8#8 (dec16_c mC1 hC1_board.bare).1
  obtain ⟨s36, hs36_eq⟩ : ∃ s36, s36 = cpuStep sC1 i35 := ⟨_, rfl⟩
  rw [← hs36_eq] at hag36
  have hs36_pc : s36.pc = e.base + 102#64 := by rw [hs36_eq, cpuStep_c_addi4spn, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hC1_pc, BitVec.add_assoc]; rfl
  have hs36_a0 : s36.reg 10#5 = addr (sp1.toNat + 32) := by
    rw [hs36_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (2#3 : BitVec 3).toNat) = 10#5 from rfl,
        cpuPut_reg_eq _ (by decide), hC1_sp, haddr_sp1_32]; rfl
  have hs36_reg {r : Reg} (hr10 : r ≠ 10#5) : s36.reg r = sC1.reg r := by
    rw [hs36_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (2#3 : BitVec 3).toNat) = 10#5 from rfl,
        cpuPut_reg_ne _ hr10]; rfl
  have hs36_mem : s36.mem = sC1.mem := by rw [hs36_eq, cpuStep_c_addi4spn, cpuPut_mem]; rfl
  obtain ⟨m37, hs37, hb37, hag37⟩ := step_rvc_mv hb36 hag36 hplaced hbase8 (hs36_mem ▸ hC1_loaded) 102 hs36_pc
    (by decide) (by decide) 0x85aa#16 ((img_half 0x66 (by decide)).trans half_66)
    (caller_rvc_true _ (by decide)) 11#5 10#5 (dec16_c m36 hb36.bare).2.1
  obtain ⟨s37, hs37_eq⟩ : ∃ s37, s37 = cpuStep s36 i36 := ⟨_, rfl⟩
  rw [← hs37_eq] at hag37
  have hs37_pc : s37.pc = e.base + 104#64 := by rw [hs37_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs36_pc, BitVec.add_assoc]; rfl
  have hs37_a1 : s37.reg 11#5 = addr (sp1.toNat + 32) := by
    rw [hs37_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs36_a0]
  have hs37_reg {r : Reg} (hr11 : r ≠ 11#5) : s37.reg r = s36.reg r := by
    rw [hs37_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr11]; rfl
  have hs37_mem : s37.mem = sC1.mem := by rw [hs37_eq, cpuStep_c_mv, cpuPut_mem]; exact hs36_mem
  obtain ⟨m38, hs38, hb38, hag38⟩ := step_rvc_addi4spn hb37 hag37 hplaced hbase8 (hs37_mem ▸ hC1_loaded) 104 hs37_pc
    (by decide) (by decide) 0x0090#16 ((img_half 0x68 (by decide)).trans half_68)
    (caller_rvc_true _ (by decide)) 4#3 16#8 (dec16_c m37 hb37.bare).2.2.1
  obtain ⟨s38, hs38_eq⟩ : ∃ s38, s38 = cpuStep s37 i37 := ⟨_, rfl⟩
  rw [← hs38_eq] at hag38
  have hs38_pc : s38.pc = e.base + 106#64 := by rw [hs38_eq, cpuStep_c_addi4spn, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs37_pc, BitVec.add_assoc]; rfl
  have hs38_a2 : s38.reg 12#5 = addr (sp1.toNat + 64) := by
    rw [hs38_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (4#3 : BitVec 3).toNat) = 12#5 from rfl, cpuPut_reg_eq _ (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_sp, haddr_sp1_64]; rfl
  have hs38_reg {r : Reg} (hr12 : r ≠ 12#5) : s38.reg r = s37.reg r := by
    rw [hs38_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (4#3 : BitVec 3).toNat) = 12#5 from rfl, cpuPut_reg_ne _ hr12]; rfl
  have hs38_mem : s38.mem = sC1.mem := by rw [hs38_eq, cpuStep_c_addi4spn, cpuPut_mem]; exact hs37_mem
  obtain ⟨m39, hs39, hb39, hag39⟩ := step_base_auipc hb38 hag38 hplaced hbase8 (hs38_mem ▸ hC1_loaded) 106 hs38_pc
    (by decide) (by decide) 0x00000097#32 ((img_word 0x6a (by decide)).trans word_6a)
    (by rw [img_half 0x6a (by decide)]; exact hbase_6a) 0#20 1#5 (dec32_a m38 hb38.bare).2.2.2.2.2.1
  obtain ⟨s39, hs39_eq⟩ : ∃ s39, s39 = cpuStep s38 i38 := ⟨_, rfl⟩
  rw [← hs39_eq] at hag39
  have hs39_pc : s39.pc = e.base + 110#64 := by rw [hs39_eq, cpuStep_utype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs38_pc, BitVec.add_assoc]; rfl
  have hs39_ra : s39.reg 1#5 = e.base + 106#64 := by
    rw [hs39_eq, cpuStep_utype, cpuPut_reg_eq _ (by decide), hs38_pc,
        show ((0#20 : BitVec 20) +++ 0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs39_reg {r : Reg} (hr1 : r ≠ 1#5) : s39.reg r = s38.reg r := by
    rw [hs39_eq, cpuStep_utype, cpuPut_reg_ne _ hr1]; rfl
  have hs39_mem : s39.mem = sC1.mem := by rw [hs39_eq, cpuStep_utype, cpuPut_mem]; exact hs38_mem
  have ht2_c2 : (s39.reg 1#5 + (0x066#12 : BitVec 12).signExtend 64).toNat % 2 = 0 := by
    rw [hs39_ra, BitVec.add_assoc, show (106#64 : Addr) + (0x066#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 208 from rfl]
    exact pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨m40, hs40, hb40, hag40⟩ := step_base_jalr hb39 hag39 hplaced hbase8 (hs39_mem ▸ hC1_loaded) 110 hs39_pc
    (by decide) (by decide) 0x066080e7#32 ((img_word 0x6e (by decide)).trans word_6e)
    (by rw [img_half 0x6e (by decide)]; exact hbase_6e) 0x066#12 1#5 1#5 (dec32_b m39 hb39.bare).1 ht2_c2
  obtain ⟨s40, hs40_eq⟩ : ∃ s40, s40 = cpuStep s39 i39 := ⟨_, rfl⟩
  rw [← hs40_eq] at hag40
  have hs40_pc : s40.pc = e.base + 208#64 := by
    rw [hs40_eq, cpuStep_jalr, cpuPut_pc, hs39_ra, BitVec.add_assoc,
        show (106#64 : Addr) + (0x066#12 : BitVec 12).signExtend 64 = 208#64 from rfl]
    exact and_not_one_eq_self _ (pc_mod2_at hplaced hbase8 (by omega) (by decide))
  have hs40_ra : s40.reg 1#5 = e.base + 114#64 := by
    rw [hs40_eq, cpuStep_jalr, cpuPut_reg_eq _ (by decide)]; dsimp only [cpuAdvance]; rw [hs39_pc, BitVec.add_assoc]; rfl
  have hs40_reg {r : Reg} (hr1 : r ≠ 1#5) : s40.reg r = s39.reg r := by
    rw [hs40_eq, cpuStep_jalr, cpuPut_reg_ne _ hr1]; rfl
  have hs40_mem : s40.mem = sC1.mem := by rw [hs40_eq, cpuStep_jalr, cpuPut_mem]; exact hs39_mem
  -- Second `eval_e1_call`
  have hsp1_32_ram : RAMWindow (addr (sp1.toNat + 32)) 32 := by
    rw [haddr_sp1_32]; exact sp1_win hstkRam 32 32 (by omega) (by omega)
  have hstk_e1_2 : ∀ p, Within (sp1 - 592#64).toNat 592 p →
      ¬Within e.base.toNat (textSize (rootShaOffset e)) p ∧ ¬Within (sp1.toNat + 32) 32 p ∧
      ¬Within (sp1.toNat + 32) 32 p ∧ ¬Within (sp1.toNat + 64) 32 p := by
    intro p hp
    have hlt_sp1 : p.toNat < sp1.toNat := by unfold Within at hp; rw [hstk_e1_to] at hp; rw [hsp1_to]; omega
    exact ⟨hstkApart p (hstk_sub_784 p hp), fun h => by unfold Within at h; omega,
           fun h => by unfold Within at h; omega, fun h => by unfold Within at h; omega⟩
  have hentry2 : Lantern.Reference.E1Hash2.entry s40.mem
      ⟨sp1.toNat + 32, sp1.toNat + 32, sp1.toNat + 64⟩ := by
    have hal : (sp1.toNat + 32) % 8 = 0 := by omega
    have hdisj : Apart (sp1.toNat + 32) 32 (sp1.toNat + 64) 32 := Or.inl (by omega)
    exact ⟨hal, hsp1_32_fit, hal, hsp1_32_fit, htemp_8, htemp_fit, hdisj, hdisj⟩
  have hra98_even : (e.base + 114#64).toNat % 2 = 0 := pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨mC2Raw, sC2Raw, ss2, evs2, hpostC2⟩ := eval_e1_call hb40 hag40 hplaced hbase8 (hs40_mem ▸ hC1_loaded)
    hs40_pc hs40_ra hra98_even
    (by rw [hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_sp])
    hsp1_al16 hsp1_ram
    (by rw [hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_a0])
    (by have := hsp1_8; omega) hsp1_32_fit hsp1_32_ram
    (by rw [hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_a1])
    (by have := hsp1_8; omega) hsp1_32_fit hsp1_32_ram
    (by rw [hs40_reg (by decide), hs39_reg (by decide), hs38_a2])
    htemp_8 htemp_fit htemp_ram hentry2 hstk_e1_2 htemp_code
  have hC2_raw_sp : sC2Raw.reg 2#5 = sp1 := by
    rw [hpostC2.pres 2 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_sp]
  obtain ⟨sC2, hC2_eq⟩ : ∃ sC2, sC2 = copyCPU sC2Raw .zero := ⟨_, rfl⟩
  have hC2_copy := replayCopy .zero hplaced hbase8 hpostC2.loaded hpostC2.board hpostC2.agree
    hpostC2.pc hC2_raw_sp hcopy_ram hsp1_8 (hcopy_code .zero)
  rw [← hC2_eq] at hC2_copy
  obtain ⟨mC2, hC2_board, hC2_agree, hC2_loaded, hC2_pc, hC2_pres, hC2_frame, hC2_walk⟩ := hC2_copy
  have hs40_zero : bytesAt s40.mem (sp1.toNat + 32) 32 = (DepositTreeRoot.loopRun m a.tree h).2.1 := by
    rw [hs40_mem]
    have hz := bytesAt_eq_of_holdsBytes hC1_zero
    rw [(DepositTreeRoot.loopRun_sizes m a.tree h).2] at hz
    exact hz
  have hdig2_eq : DepositTreeRoot.hashPairBytes (bytesAt s40.mem (sp1.toNat + 32) 32) (bytesAt s40.mem (sp1.toNat + 32) 32) =
      (DepositTreeRoot.loopRun m a.tree (h + 1)).2.1 := by
    rw [hs40_zero]; rfl
  have hC2_zero : HoldsBytes sC2.mem (sp1.toNat + 32) (DepositTreeRoot.loopRun m a.tree (h + 1)).2.1 := by
    have hdigest := bytesAt_eq_of_holdsBytes (hdig2_eq ▸ hpostC2.digest)
    rw [(DepositTreeRoot.loopRun_sizes m a.tree (h + 1)).2] at hdigest
    have hcopy := copyCPU_bytes .zero hC2_raw_sp hcopy_ram
    rw [hdigest, ← hC2_eq] at hcopy
    simpa only [DigestSlot.stackOffset, Nat.add_zero] using hcopy
  have hC2_node : HoldsBytes sC2.mem sp1.toNat (DepositTreeRoot.loopRun m a.tree (h + 1)).1 := by
    apply holdsBytes_congr hC1_node
    intro j hj
    have hj32 : j < 32 := by simpa [(DepositTreeRoot.loopRun_sizes m a.tree (h + 1)).1] using hj
    rw [← hs40_mem]
    rw [hC2_frame]
    apply hpostC2.outside
    · unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold Fits at hsp1_fit; omega)]; omega
    · rw [hstk_e1_to]; unfold Within addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by unfold Fits at hsp1_fit; omega), hsp1_to]
      dsimp only [sp1, sp0]; omega
    · simp only [DigestSlot.stackOffset]
      have hjaddr : (addr (sp1.toNat + j)).toNat = sp1.toNat + j :=
        Nat.mod_eq_of_lt (by unfold Fits at hsp1_fit; omega)
      change ¬Within (sp1.toNat + 32) 32 (addr (sp1.toNat + j))
      rw [Within, hjaddr]
      omega
  have hC2_outside : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → sC2.mem p = m p := by
    intro p hp
    rw [← hC1_outside p hp, ← hs40_mem]
    rw [hC2_frame]
    apply hpostC2.outside
    · intro h32; exact hp (within_sp1_of_buf32 (by omega) 64 (by omega) p h32)
    · intro h592; exact hp (hstk_sub_784 p h592)
    · intro h32; exact hp (hstack_32 32 (by decide) p h32)
  have hC2_saved : SavedSlots sC2.mem sp0 e.cpu := by
    apply savedSlots_outside (hs40_mem ▸ hC1_saved) (by omega)
    intro p hp1 hp2
    rw [hC2_frame]
    apply hpostC2.outside
    · unfold Within at hp1 ⊢; rw [hsp1_to]; omega
    · unfold Within; rw [hstk_e1_to]; omega
    · simp only [DigestSlot.stackOffset]
      unfold Within at hp1 ⊢
      rw [hsp1_to]
      omega
  -- Preserved regs after Call 2
  have hC2_sp : sC2.reg 2#5 = sp1 := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 2 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_sp]
  have hC2_gp : sC2.reg 3#5 = e.cpu.reg 3#5 := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 3 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_gp]
  have hC2_tp : sC2.reg 4#5 = e.cpu.reg 4#5 := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 4 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_tp]
  have hC2_s0 : sC2.reg 8#5 = e.cpu.reg 8#5 := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 8 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_s0]
  have hC2_s11 : sC2.reg 27#5 = e.cpu.reg 27#5 := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 27 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_s11]
  have hC2_s2 : sC2.reg 18#5 = addr a.tree := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 18 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_s2]
  have hC2_s3 : sC2.reg 19#5 = addr a.out := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 19 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_s3]
  have hC2_s4 : sC2.reg 20#5 = BitVec.ofNat 64 (DepositTreeRoot.countAt m a.tree >>> h) := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 20 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_s4]
  have hC2_s7 : sC2.reg 23#5 = BitVec.ofNat 64 h := by
    rw [hC2_pres _ (by decide) (by decide) (by decide) (by decide), hpostC2.pres 23 (by decide), hs40_reg (by decide), hs39_reg (by decide), hs38_reg (by decide), hs37_reg (by decide), hs36_reg (by decide), hC1_s7]
  -- Steps 40..43: i40 @ 0x82 (98)..i43 @ 0x8c (108)
  obtain ⟨m41, hs41, hb41, hag41⟩ := step_base_srli hC2_board hC2_agree hplaced hbase8 hC2_loaded 130 hC2_pc
    (by decide) (by decide) 0x001a5a13#32 ((img_word 0x82 (by decide)).trans word_82)
    (by rw [img_half 0x82 (by decide)]; exact hbase_82) 1#6 20#5 20#5 (dec32_b mC2 hC2_board.bare).2.1
  obtain ⟨s41, hs41_eq⟩ : ∃ s41, s41 = cpuStep sC2 i40 := ⟨_, rfl⟩
  rw [← hs41_eq] at hag41
  have hs41_pc : s41.pc = e.base + 134#64 := by rw [hs41_eq, cpuStep_shiftiop_srli, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hC2_pc, BitVec.add_assoc]; rfl
  have hs41_s4 : s41.reg 20#5 = BitVec.ofNat 64 (DepositTreeRoot.countAt m a.tree >>> (h + 1)) := by
    rw [hs41_eq, cpuStep_shiftiop_srli, cpuPut_reg_eq _ (by decide), hC2_s4, show (1#6 : BitVec 6).toNat = 1 from rfl]
    have hlt_pow : DepositTreeRoot.countAt m a.tree < 2 ^ 64 := by
      have hp := readLE_lt_pow m a.tree 8
      rw [show (256 : Nat) ^ 8 = 2 ^ 64 from by decide] at hp
      exact hp
    exact srli1_of_shiftRight hlt_pow
  have hs41_reg {r : Reg} (hr20 : r ≠ 20#5) : s41.reg r = sC2.reg r := by
    rw [hs41_eq, cpuStep_shiftiop_srli, cpuPut_reg_ne _ hr20]; rfl
  have hs41_mem : s41.mem = sC2.mem := by rw [hs41_eq, cpuStep_shiftiop_srli, cpuPut_mem]; rfl
  obtain ⟨m42, hs42, hb42, hag42⟩ := step_rvc_addi hb41 hag41 hplaced hbase8 (hs41_mem ▸ hC2_loaded) 134 hs41_pc
    (by decide) (by decide) 0x0b85#16 ((img_half 0x86 (by decide)).trans half_86)
    (caller_rvc_true _ (by decide)) 1#6 23#5 (dec16_c m41 hb41.bare).2.2.2.1
  obtain ⟨s42, hs42_eq⟩ : ∃ s42, s42 = cpuStep s41 i41 := ⟨_, rfl⟩
  rw [← hs42_eq] at hag42
  have hs42_pc : s42.pc = e.base + 136#64 := by rw [hs42_eq, cpuStep_c_addi, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs41_pc, BitVec.add_assoc]; rfl
  have hs42_s7 : s42.reg 23#5 = BitVec.ofNat 64 (h + 1) := by
    rw [hs42_eq, cpuStep_c_addi, cpuPut_reg_eq _ (by decide), hs41_reg (by decide), hC2_s7,
        show (1#6 : BitVec 6).signExtend 64 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hs42_reg {r : Reg} (hr23 : r ≠ 23#5) : s42.reg r = s41.reg r := by
    rw [hs42_eq, cpuStep_c_addi, cpuPut_reg_ne _ hr23]; rfl
  have hs42_mem : s42.mem = sC2.mem := by rw [hs42_eq, cpuStep_c_addi, cpuPut_mem]; exact hs41_mem
  obtain ⟨m43, hs43, hb43, hag43⟩ := step_base_addi hb42 hag42 hplaced hbase8 (hs42_mem ▸ hC2_loaded) 136 hs42_pc
    (by decide) (by decide) 0x02000293#32 ((img_word 0x88 (by decide)).trans word_88)
    (by rw [img_half 0x88 (by decide)]; exact hbase_88) 0x020#12 0#5 5#5 (dec32_b m42 hb42.bare).2.2.1
  obtain ⟨s43, hs43_eq⟩ : ∃ s43, s43 = cpuStep s42 i42 := ⟨_, rfl⟩
  rw [← hs43_eq] at hag43
  have hs43_pc : s43.pc = e.base + 140#64 := by rw [hs43_eq, cpuStep_itype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs42_pc, BitVec.add_assoc]; rfl
  have hs43_t0 : s43.reg 5#5 = 32#64 := by
    rw [hs43_eq, cpuStep_itype, cpuPut_reg_eq _ (by decide),
        show s42.reg 0#5 = 0#64 from by rw [hs42_reg (by decide), hs41_reg (by decide)]; rfl]
    rfl
  have hs43_reg {r : Reg} (hr5 : r ≠ 5#5) : s43.reg r = s42.reg r := by
    rw [hs43_eq, cpuStep_itype, cpuPut_reg_ne _ hr5]; rfl
  have hs43_mem : s43.mem = sC2.mem := by rw [hs43_eq, cpuStep_itype, cpuPut_mem]; exact hs42_mem
  have ht2_bltu : (s43.pc + (0x1fa6#13 : BitVec 13).signExtend 64).toNat % 2 = 0 := by
    rw [hs43_pc, BitVec.add_assoc, show (140#64 : Addr) + (0x1fa6#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 50 from rfl]
    exact pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨m44, hs44, hb44, hag44⟩ := step_base_bltu hb43 hag43 hplaced hbase8 (hs43_mem ▸ hC2_loaded) 140 hs43_pc
    (by decide) (by decide) 0xfa5be3e3#32 ((img_word 0x8c (by decide)).trans word_8c)
    (by rw [img_half 0x8c (by decide)]; exact hbase_8c) 0x1fa6#13 5#5 23#5 (dec32_b m43 hb43.bare).2.2.2.1 ht2_bltu
  obtain ⟨s44, hs44_eq⟩ : ∃ s44, s44 = cpuStep s43 i43 := ⟨_, rfl⟩
  rw [← hs44_eq] at hag44
  have hs44_pc : s44.pc = e.base + BitVec.ofNat 64 (if h + 1 < 32 then 50 else 144) := by
    have hlt_iff : (s43.reg 23#5).toNat < (s43.reg 5#5).toNat ↔ h + 1 < 32 := by
      rw [hs43_reg (by decide), hs42_s7, hs43_t0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : h + 1 < 2 ^ 64)]
      rfl
    rw [hs44_eq]; dsimp only [cpuStep]
    by_cases hlt : h + 1 < 32
    · have hcond : (s43.reg 23#5).toNat < (s43.reg 5#5).toNat := hlt_iff.mpr hlt
      simp only [hcond, ↓reduceIte, hlt, hs43_pc, BitVec.add_assoc]
      rw [show (140#64 : Addr) + (0x1fa6#13 : BitVec 13).signExtend 64 = BitVec.ofNat 64 50 from rfl]
    · have hcond : ¬((s43.reg 23#5).toNat < (s43.reg 5#5).toNat) := mt hlt_iff.mp hlt
      simp only [hcond, ↓reduceIte, hlt, cpuAdvance, hs43_pc, BitVec.add_assoc]; rfl
  have hs44_reg (r : Reg) : s44.reg r = s43.reg r := by
    rw [hs44_eq, cpuStep_btype_bltu_reg]
  have hs44_mem : s44.mem = sC2.mem := by
    rw [hs44_eq, cpuStep_btype_bltu_mem, hs43_mem]
  have hinv_out : LoopInv e m a (h + 1) s44 :=
    { pc := hs44_pc
      sp := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_sp]
      gp_reg := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_gp]
      tp_reg := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_tp]
      s0_fp := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_s0]
      s11_reg := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_s11]
      s2 := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_s2]
      s3 := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_reg (by decide), hC2_s3]
      s4 := by rw [hs44_reg, hs43_reg (by decide), hs42_reg (by decide), hs41_s4]
      s7 := by rw [hs44_reg, hs43_reg (by decide), hs42_s7]
      saved := hs44_mem ▸ hC2_saved
      loaded := hs44_mem ▸ hC2_loaded
      outside := hs44_mem ▸ hC2_outside
      node := hs44_mem ▸ hC2_node
      zero := hs44_mem ▸ hC2_zero }
  let ssPair : CPU × CPU := (ss1, ss2)
  have hrec : CallRecord e.base sp0 (rootShaOffset e) m a h ssPair :=
    { ce1 := by
        dsimp only [ssPair]
        by_cases hodd : (DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1
        · have ho : odd = true := by dsimp only [odd]; exact decide_eq_true hodd
          have hl : leftPtr1 = a.tree + 8 + 32 * h := by simp [leftPtr1, ho]
          have hr1 : rightPtr1 = sp1.toNat := by simp [rightPtr1, ho]
          have hce := hpostC1.call_entry
          rw [hl, hr1, hs35_branch, hs35_node] at hce
          simp only [decide_eq_true hodd, ↓reduceIte]
          exact hce
        · have ho : odd = false := by dsimp only [odd]; exact decide_eq_false hodd
          have hl : leftPtr1 = sp1.toNat := by simp [leftPtr1, ho]
          have hr1 : rightPtr1 = sp1.toNat + 32 := by simp [rightPtr1, ho]
          have hce := hpostC1.call_entry
          rw [hl, hr1, hs35_node, hs35_zero] at hce
          simp only [decide_eq_false hodd, Bool.false_eq_true, ↓reduceIte]
          exact hce
      ss1_pc := hpostC1.ss_pc
      ss1_ra := hpostC1.ss_ra
      ss1_sp := hpostC1.ss_sp
      ss1_a0 := hpostC1.ss_a0
      ss1_a1 := hpostC1.ss_a1
      ss1_off := hpostC1.ss_slotOff
      ce2 := by simpa [ssPair, hs40_zero] using hpostC2.call_entry
      ss2_pc := hpostC2.ss_pc
      ss2_ra := hpostC2.ss_ra
      ss2_sp := hpostC2.ss_sp
      ss2_a0 := hpostC2.ss_a0
      ss2_a1 := hpostC2.ss_a1
      ss2_off := hpostC2.ss_slotOff }
  have hc1_props := e1_call_events_props (ra0 := e.base + 84#64) (aTree := a.tree) (aOut := a.out)
    (by omega) hplaced.full.noWrap hpostC1 (fun _ _ => Or.inr (Or.inr (Or.inr trivial)))
    (fun p hlr => by
      rcases hlr with hL | hR
      · dsimp only [leftPtr1] at hL; split at hL
        · exact Or.inr (by unfold Within at hL ⊢; omega)
        · exact Or.inl (within_sp1_of_buf32 (by omega) 0 (by omega) p (by simpa only [Nat.add_zero] using hL))
      · dsimp only [rightPtr1] at hR; split at hR
        · exact Or.inl (within_sp1_of_buf32 (by omega) 0 (by omega) p (by simpa only [Nat.add_zero] using hR))
        · exact Or.inl (within_sp1_of_buf32 (by omega) 32 (by omega) p hR))
    (fun p ho => Or.inl (hstack_32 64 (by decide) p ho))
  have hc2_props := e1_call_events_props (ra0 := e.base + 114#64) (aTree := a.tree) (aOut := a.out)
    (by omega) hplaced.full.noWrap hpostC2 (fun _ _ => Or.inr (Or.inr (Or.inr trivial)))
    (fun p hlr => by
      rcases hlr with hL | hR <;> exact Or.inl (within_sp1_of_buf32 (by omega) 32 (by omega) p (by assumption)))
    (fun p ho => Or.inl (hstack_32 64 (by decide) p ho))
  have hc1_evs_eq : (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64)
        leftPtr1 rightPtr1 ++
      Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.1 64 ++
      Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) = evs1 := by
    change preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) sp1 leftPtr1 rightPtr1 ++
      Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ss1 64 ++
      Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) sp1 = evs1
    exact hpostC1.evs_eq.symm
  have hc2_evs_eq : (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64)
        ((sp0 - 192#64).toNat + 32) ((sp0 - 192#64).toNat + 32) ++
      Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.2 64 ++
      Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) = evs2 := by
    change preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) sp1 (sp1.toNat + 32) (sp1.toNat + 32) ++
      Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ss2 64 ++
      Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) sp1 = evs2
    exact hpostC2.evs_eq.symm
  have hlen_iter : (loopEvents e.base sp0 (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h [ssPair]).length ≤
      36 + 2 * (34 + 2 * (Crypto.RISCV64.callCode 64).length) := by
    dsimp only [loopEvents]
    change (iterPreEvents e.base sp0 odd ++
      (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64) leftPtr1 rightPtr1 ++
       Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.1 64 ++
       Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) ++
      copyEvents e.base sp1 .node ++ iterMidEvents e.base sp0 ++
      (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64) ((sp0 - 192#64).toNat + 32) ((sp0 - 192#64).toNat + 32) ++
       Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.2 64 ++
       Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) ++
      copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ []).length ≤ _
    rw [List.append_nil, hc1_evs_eq, hc2_evs_eq]
    simp only [List.length_append]
    have hpre_len : (iterPreEvents e.base sp0 odd).length ≤ 11 := by
      dsimp only [iterPreEvents]; split <;> simp
    have hmid_len : (iterMidEvents e.base sp0).length = 5 := rfl
    have hpost_len : (iterPostEvents e.base sp0).length = 4 := rfl
    have hc1_len := hc1_props.1
    have hc2_len := hc2_props.1
    have hcopy1_len : (copyEvents e.base sp1 .node).length = 8 := rfl
    have hcopy2_len : (copyEvents e.base sp1 .zero).length = 8 := rfl
    rw [hmid_len, hpost_len, hcopy1_len, hcopy2_len]
    omega
  have hev_props : ∀ ev ∈ loopEvents e.base sp0 (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h [ssPair],
      (sp0 - ev.sp).toNat ≤ 784 ∧
      (ev.target = none ∨ ev.target = some (e.base + 208#64) ∨ ev.target = some (shaEntry e.base (rootShaOffset e))) ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        Within (sp0 - 784#64).toNat 784 p ∨ Within e.base.toNat (textSize (rootShaOffset e)) p ∨
        (acc.write = false ∧ Within a.tree 1032 p) ∨
        (acc.write = true ∧ Within a.out 32 p) := by
    have h192 : (e.cpu.reg 2#5 - sp1).toNat ≤ 784 := by
      change (sp0 - sp1).toNat ≤ 784
      have hle : sp1 ≤ sp0 := by simp only [BitVec.le_def]; rw [hsp1_to]; omega
      rw [BitVec.toNat_sub_of_le hle, hsp1_to]; omega
    intro ev hev
    dsimp only [loopEvents] at hev
    change ev ∈ (iterPreEvents e.base sp0 odd ++
      (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64) leftPtr1 rightPtr1 ++
       Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.1 64 ++
       Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) ++
      copyEvents e.base sp1 .node ++ iterMidEvents e.base sp0 ++
      (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64) ((sp0 - 192#64).toNat + 32) ((sp0 - 192#64).toNat + 32) ++
       Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.2 64 ++
       Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) ++
      copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ []) at hev
    rw [List.append_nil, hc1_evs_eq, hc2_evs_eq] at hev
    simp only [List.mem_append] at hev
    rcases hev with (((((hpre | hc1) | hcopy1) | hmid) | hc2) | hcopy2) | hpost_ev
    · dsimp only [iterPreEvents] at hpre
      simp only [List.mem_append] at hpre
      rcases hpre with (h1 | h2) | h3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨h192, Or.inl rfl, fun _ h _ => by cases h⟩
      · split at h2
        · cases h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> exact ⟨h192, Or.inl rfl, fun _ h _ => by cases h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl
        · exact ⟨h192, Or.inl rfl, fun _ h _ => by cases h⟩
        · exact ⟨h192, Or.inl rfl, fun _ h _ => by cases h⟩
        · exact ⟨h192, Or.inr (Or.inl rfl), fun _ h _ => by cases h⟩
    · obtain ⟨hb, ht, ha_c⟩ := hc1_props.2 ev hc1
      refine ⟨hb, ?_, ha_c⟩
      rcases ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inr ht)
    · obtain ⟨hs, ht, hw⟩ := copy_events_props hsp_lo' .node ev hcopy1
      exact ⟨hs, Or.inl ht, fun acc ha p hp => Or.inl (hw acc ha p hp)⟩
    · simp only [iterMidEvents, List.mem_cons, List.not_mem_nil, or_false] at hmid
      rcases hmid with rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨h192, ?_, fun _ h _ => by cases h⟩
      all_goals try exact Or.inl rfl
      exact Or.inr (Or.inl rfl)
    · obtain ⟨hb, ht, ha_c⟩ := hc2_props.2 ev hc2
      refine ⟨hb, ?_, ha_c⟩
      rcases ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inr ht)
    · obtain ⟨hs, ht, hw⟩ := copy_events_props hsp_lo' .zero ev hcopy2
      exact ⟨hs, Or.inl ht, fun acc ha p hp => Or.inl (hw acc ha p hp)⟩
    · simp only [iterPostEvents, List.mem_cons, List.not_mem_nil, or_false] at hpost_ev
      rcases hpost_ev with rfl | rfl | rfl | rfl <;>
        exact ⟨h192, Or.inl rfl, fun _ h _ => by cases h⟩
  refine ⟨m44, s44, ssPair, hb44, hag44, hinv_out, hrec, hev_props, hlen_iter, ?_⟩
  intro mf sf evsTail htail
  have hev32 : mkEvent sM i32 = { pc := e.base + 74#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hsM_pc, hsM_sp]
  have hev33 : mkEvent s33 i33 = { pc := e.base + 76#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs33_pc, hs33_reg, hsM_sp]
  have hev34 : mkEvent s34 i34 = { pc := e.base + 80#64, sp := sp1, accesses := [], target := some (e.base + 208#64) } := by
    simp (discharger := decide) only [mkEvent, instrAccesses, instrTarget, hs34_pc, hs34_reg, hs33_reg, hsM_sp, hs34_ra]
    rw [BitVec.add_assoc, show (76#64 : Addr) + (0x084#12 : BitVec 12).signExtend 64 = 208#64 from rfl]
    exact congrArg (fun x : Addr => ({ pc := e.base + 80#64, sp := sp1, accesses := [], target := some x } : Event))
      (and_not_one_eq_self _ (pc_mod2_at hplaced hbase8 (by omega) (by decide)))
  have hev35 : mkEvent sC1 i35 = { pc := e.base + 100#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hC1_pc, hC1_sp, DigestSlot.pcOffset]
  have hev36 : mkEvent s36 i36 = { pc := e.base + 102#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs36_pc, hs36_reg, hC1_sp]
  have hev37 : mkEvent s37 i37 = { pc := e.base + 104#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs37_pc, hs37_reg, hs36_reg, hC1_sp]
  have hev38 : mkEvent s38 i38 = { pc := e.base + 106#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs38_pc, hs38_reg, hs37_reg, hs36_reg, hC1_sp]
  have hev39 : mkEvent s39 i39 = { pc := e.base + 110#64, sp := sp1, accesses := [], target := some (e.base + 208#64) } := by
    simp (discharger := decide) only [mkEvent, instrAccesses, instrTarget, hs39_pc, hs39_reg, hs38_reg, hs37_reg, hs36_reg, hC1_sp, hs39_ra]
    rw [BitVec.add_assoc, show (106#64 : Addr) + (0x066#12 : BitVec 12).signExtend 64 = 208#64 from rfl]
    exact congrArg (fun x : Addr => ({ pc := e.base + 110#64, sp := sp1, accesses := [], target := some x } : Event))
      (and_not_one_eq_self _ (pc_mod2_at hplaced hbase8 (by omega) (by decide)))
  have hev40 : mkEvent sC2 i40 = { pc := e.base + 130#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hC2_pc, hC2_sp, DigestSlot.pcOffset]
  have hev41 : mkEvent s41 i41 = { pc := e.base + 134#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs41_pc, hs41_reg, hC2_sp]
  have hev42 : mkEvent s42 i42 = { pc := e.base + 136#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs42_pc, hs42_reg, hs41_reg, hC2_sp]
  have hev43 : mkEvent s43 i43 = { pc := e.base + 140#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs43_pc, hs43_reg, hs42_reg, hs41_reg, hC2_sp]
  have hw40_43 : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mC2 sC2 mf sf (iterPostEvents e.base sp0 ++ evsTail) := by
    simp only [iterPostEvents, List.cons_append, List.nil_append]
    rw [← hev40, ← hev41, ← hev42, ← hev43]
    refine step_walk_cons' hplaced (off := 130) (by decide) hC2_pc hs41 rfl hs41_eq hag41 ?_
    refine step_walk_cons' hplaced (off := 134) (by decide) hs41_pc hs42 rfl hs42_eq hag42 ?_
    refine step_walk_cons' hplaced (off := 136) (by decide) hs42_pc hs43 rfl hs43_eq hag43 ?_
    exact step_walk_cons' hplaced (off := 140) (by decide) hs43_pc hs44 rfl hs44_eq hag44 htail
  have hw_c2 : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) m40 s40 mf sf
      (evs2 ++ copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ evsTail) := by
    rw [List.append_assoc]
    simpa only [List.append_assoc] using SailWalk.callE1 hs40_pc hpostC2.walk (hC2_walk _ _ _ hw40_43)
  have hw35_39 : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mC1 sC1 mf sf
      (iterMidEvents e.base sp0 ++ evs2 ++ copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ evsTail) := by
    simp only [iterMidEvents, List.cons_append, List.nil_append, List.append_assoc] at hw_c2 ⊢
    rw [← hev35, ← hev36, ← hev37, ← hev38, ← hev39]
    refine step_walk_cons' hplaced (off := 100) (by decide) hC1_pc hs36 rfl hs36_eq hag36 ?_
    refine step_walk_cons' hplaced (off := 102) (by decide) hs36_pc hs37 rfl hs37_eq hag37 ?_
    refine step_walk_cons' hplaced (off := 104) (by decide) hs37_pc hs38 rfl hs38_eq hag38 ?_
    refine step_walk_cons' hplaced (off := 106) (by decide) hs38_pc hs39 rfl hs39_eq hag39 ?_
    exact step_walk_cons' hplaced (off := 110) (by decide) hs39_pc hs40 rfl hs40_eq hag40 hw_c2
  have hw_c1 : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) m35 s35 mf sf
      (evs1 ++ copyEvents e.base sp1 .node ++ iterMidEvents e.base sp0 ++ evs2 ++ copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ evsTail) := by
    simpa only [List.append_assoc] using SailWalk.callE1 hs35_pc hpostC1.walk (hC1_walk _ _ _ hw35_39)
  have hw32_34 : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mM sM mf sf
      ([mkEvent sM i32, mkEvent s33 i33, mkEvent s34 i34] ++ evs1 ++ copyEvents e.base sp1 .node ++ iterMidEvents e.base sp0 ++ evs2 ++ copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ evsTail) := by
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hw_c1 ⊢
    refine step_walk_cons' hplaced (off := 74) (by decide) hsM_pc hs33 rfl hs33_eq hag33 ?_
    refine step_walk_cons' hplaced (off := 76) (by decide) hs33_pc hs34 rfl hs34_eq hag34 ?_
    exact step_walk_cons' hplaced (off := 80) (by decide) hs34_pc hs35 rfl hs35_eq hag35 hw_c1
  have hw_all := hwalkM mf sf _ hw32_34
  dsimp only [loopEvents]
  change SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mIn sIn mf sf
    ((iterPreEvents e.base sp0 odd ++
      (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64) leftPtr1 rightPtr1 ++
       Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.1 64 ++
       Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) ++
      copyEvents e.base sp1 .node ++ iterMidEvents e.base sp0 ++
      (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (sp0 - 192#64) ((sp0 - 192#64).toNat + 32) ((sp0 - 192#64).toNat + 32) ++
       Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.2 64 ++
       Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (sp0 - 192#64)) ++
      copyEvents e.base sp1 .zero ++ iterPostEvents e.base sp0 ++ []) ++ evsTail)
  rw [List.append_nil, hc1_evs_eq, hc2_evs_eq]
  have hpre_eq : iterPreEvents e.base sp0 odd = evsBranch ++ [mkEvent sM i32, mkEvent s33 i33, mkEvent s34 i34] := by
    dsimp only [iterPreEvents, evsBranch, evs6]
    rw [hev32, hev33, hev34, List.append_assoc]
  rw [hpre_eq]
  simpa only [List.append_assoc] using hw_all



set_option maxRecDepth 10000 in
private theorem caller_loop {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    (n h : Nat) (hn : h + n = 32) {mIn : SailMachine} {sIn : CPU}
    (hbIn : ScalarBoard mIn) (hagIn : StateAgrees ramWindowPred mIn sIn)
    (hinv : LoopInv e m a h sIn) :
    ∃ mOut sOut ssList, ScalarBoard mOut ∧ StateAgrees ramWindowPred mOut sOut ∧
      LoopInv e m a 32 sOut ∧
      ssList.length = n ∧
      (∀ i (hi : i < ssList.length), CallRecord e.base (e.cpu.reg 2#5) (rootShaOffset e) m a (h + i) ssList[i]) ∧
      (∀ ev ∈ loopEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h ssList,
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 784 ∧
        (ev.target = none ∨ ev.target = some (e.base + 208#64) ∨ ev.target = some (shaEntry e.base (rootShaOffset e))) ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
          Within (e.cpu.reg 2#5 - 784#64).toNat 784 p ∨ Within e.base.toNat (textSize (rootShaOffset e)) p ∨
          (acc.write = false ∧ Within a.tree 1032 p) ∨
          (acc.write = true ∧ Within a.out 32 p)) ∧
      (loopEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h ssList).length ≤
        n * (36 + 2 * (34 + 2 * (Crypto.RISCV64.callCode 64).length)) ∧
      ∀ mf sf evsTail, SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mOut sOut mf sf evsTail →
        SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mIn sIn mf sf
          (loopEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) h ssList ++ evsTail) := by
  induction n generalizing h mIn sIn with
  | zero =>
    have h32 : h = 32 := by omega
    subst h32
    refine ⟨mIn, sIn, [], hbIn, hagIn, hinv, rfl, fun i hi => by simp at hi,
      fun _ hev => by simp [loopEvents] at hev, by simp [loopEvents], fun _ _ _ hw => hw⟩
  | succ n' ih =>
    obtain ⟨m1, s1, ssPair, hb1, hag1, hinv1, hrec1, hev1, hlen1, hwalk1⟩ :=
      caller_iter hr (by omega : h < 32) hbIn hagIn hinv
    obtain ⟨mF, sF, ssRest, hbF, hagF, hinvF, hlenR, hrecR, hevR, hlenR_ev, hwalkR⟩ :=
      ih (h + 1) (by omega) hb1 hag1 hinv1
    refine ⟨mF, sF, ssPair :: ssRest, hbF, hagF, hinvF, by simp [hlenR], ?_, ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using hrec1
      | succ i' =>
        have hlt : i' < ssRest.length := by simp at hi; omega
        simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hrecR i' hlt
    · intro ev hev
      dsimp only [loopEvents] at hev
      rw [List.mem_append] at hev
      rcases hev with h_hd | h_tl
      · exact hev1 ev (by dsimp only [loopEvents]; simpa only [List.append_nil] using h_hd)
      · exact hevR ev h_tl
    · dsimp only [loopEvents]
      rw [List.length_append, Nat.succ_mul n']
      have hlen1' : (iterPreEvents e.base (e.cpu.reg 2#5) (decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1)) ++
          (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (e.cpu.reg 2#5 - 192#64)
             (if decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1) then a.tree + 8 + 32 * h
              else (e.cpu.reg 2#5 - 192#64).toNat)
             (if decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1) then (e.cpu.reg 2#5 - 192#64).toNat
              else (e.cpu.reg 2#5 - 192#64).toNat + 32) ++
           Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.1 64 ++
           Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (e.cpu.reg 2#5 - 192#64)) ++
          copyEvents e.base (e.cpu.reg 2#5 - 192#64) .node ++
          iterMidEvents e.base (e.cpu.reg 2#5) ++
          (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (e.cpu.reg 2#5 - 192#64)
             ((e.cpu.reg 2#5 - 192#64).toNat + 32) ((e.cpu.reg 2#5 - 192#64).toNat + 32) ++
           Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssPair.2 64 ++
           Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (e.cpu.reg 2#5 - 192#64)) ++
          copyEvents e.base (e.cpu.reg 2#5 - 192#64) .zero ++
          iterPostEvents e.base (e.cpu.reg 2#5)).length ≤ 36 + 2 * (34 + 2 * (Crypto.RISCV64.callCode 64).length) := by
        simpa only [loopEvents, List.append_nil] using hlen1
      omega
    · intro mf sf evsTail htail
      have hR := hwalkR mf sf evsTail htail
      have h1 := hwalk1 mf sf _ hR
      dsimp only [loopEvents] at h1 ⊢
      simpa only [List.append_nil, List.append_assoc] using h1


/-! ## Section 6: `caller_epilogue` (`i44..i67` + `eval_e1_call`) and `exec_full` -/

private structure EpiCallRecord (base sp0 : Addr) (shaOffset : Nat) (m : Lantern.Reference.Memory) (a : Args)
    (ssEpi : CPU) : Prop where
  ce : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
    (toCryptoCPU ssEpi (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
    ((DepositTreeRoot.loopRun m a.tree 32).1 ++ DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m a.tree))
  ss_pc : ssEpi.pc = shaEntry base shaOffset
  ss_ra : ssEpi.reg 1#5 = base + 314#64
  ss_sp : ssEpi.reg 2#5 = sp0 - 192#64 - 112#64
  ss_a0 : ssEpi.reg 10#5 = sp0 - 192#64 - 112#64 + 8#64
  ss_a1 : ssEpi.reg 11#5 = addr a.out
  ss_off : read64Mem ssEpi.mem (ssEpi.reg 10#5 + 8#64) = 24#64

set_option maxHeartbeats 2500000 in
private theorem caller_epilogue {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {mIn : SailMachine} {sIn : CPU}
    (hbIn : ScalarBoard mIn) (hagIn : StateAgrees ramWindowPred mIn sIn)
    (hinv : LoopInv e m a 32 sIn) :
    ∃ mF sF ssEpi,
      let evsEpi :=
        epiloguePreEvents e.base (e.cpu.reg 2#5) a.tree ++
        (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (e.cpu.reg 2#5 - 192#64)
          (e.cpu.reg 2#5 - 192#64).toNat ((e.cpu.reg 2#5 - 192#64).toNat + 64) ++
         Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
         Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (e.cpu.reg 2#5 - 192#64)) ++
        epiloguePostEvents e.base (e.cpu.reg 2#5)
      SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mIn sIn mF sF evsEpi ∧
      sF.pc = e.cpu.reg 1#5 ∧
      sF.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sF.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes sF.mem a.out (DepositTreeRoot.depositTreeRootBytes m a) ∧
      (∀ p, ¬Within a.out 32 p → ¬Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → sF.mem p = m p) ∧
      EpiCallRecord e.base (e.cpu.reg 2#5) (rootShaOffset e) m a ssEpi ∧
      (∀ ev ∈ evsEpi,
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 784 ∧
        (ev.target = none ∨ ev.target = some (e.base + 208#64) ∨ ev.target = some (shaEntry e.base (rootShaOffset e))) ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
          Within (e.cpu.reg 2#5 - 784#64).toNat 784 p ∨ Within e.base.toNat (textSize (rootShaOffset e)) p ∨
          (acc.write = false ∧ Within a.tree 1032 p) ∨
          (acc.write = true ∧ Within a.out 32 p)) ∧
      evsEpi.length ≤ 24 + (34 + 2 * (Crypto.RISCV64.callCode 64).length) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hplaced : CodePlaced e.base (rootShaOffset e) := by rw [← hf.2.2.2.2.2.2.1]; exact ha.placed
  have htext : 320 ≤ textSize (rootShaOffset e) := by
    have hh := hplaced.link.1
    unfold textSize e1Offset e1Size at *
    omega
  have hbase8 : e.base.toNat % 8 = 0 := hf.2.2.1
  have hstkRam := runEnv_stackRAM hr
  have hsp_lo : 784 ≤ (e.cpu.reg 2#5).toNat := by omega
  have hsp16 : (e.cpu.reg 2#5).toNat % 16 = 0 := ha.spAligned
  have hra2 : (e.cpu.reg 1#5).toNat % 2 = 0 := ha.raEven
  have hbd : e.bound = 784 := ha.stackBound
  have hstkApart : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within e.base.toNat (textSize (rootShaOffset e)) p := by
    intro p hp hw; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).1
      (by unfold Lantern.Proofs.RISCV64.Contract.image; rw [hf.2.1]; exact hw)
  have htreeApart : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within a.tree 1032 p := by
    intro p hp; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).2.1
  have houtApart_stk : ∀ p, Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → ¬Within a.out 32 p := by
    intro p hp; exact (ha.stackApart p ((within_784_iff_stack hsp_lo hbd p).mp hp)).2.2
  have houtApart_img : ∀ p, Within a.out 32 p → ¬Within e.base.toNat (textSize (rootShaOffset e)) p := by
    intro p hp hw; exact ha.dataApart p hp (by unfold Lantern.Proofs.RISCV64.Contract.image; rw [hf.2.1]; exact hw)
  let sp0 := e.cpu.reg 2#5
  have hsp_lo' : 784 ≤ sp0.toNat := hsp_lo
  let sp1 := sp0 - 192#64
  have hsp1_ram := sp1_ram hstkRam
  have hsp1_al16 := sp1_al16 hstkRam hsp16
  have hsp1_to : sp1.toNat = sp0.toNat - 192 := sp1_toNat sp0 (by omega)
  have hsp1_8 : sp1.toNat % 8 = 0 := by have h16 := hsp1_al16; change sp1.toNat % 16 = 0 at h16; omega
  have haddr_sp1 : addr sp1.toNat = sp1 := by simp [addr]
  have haddr_sp1_64 : addr (sp1.toNat + 64) = sp1 + 64#64 := by
    apply BitVec.eq_of_toNat_eq
    unfold addr
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, hsp1_to, show (64#64 : Addr).toNat = 64 from rfl,
        Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := sp0.isLt; omega)]
  have hpc0 : sIn.pc = e.base + 144#64 := by simpa using hinv.pc
  have hsp_in : sIn.reg 2#5 = sp1 := hinv.sp
  -- Step 44: i44 @ 0x90 (144): ld t0, 0(s2)
  have htree_win : RAMWindow (sIn.reg 18#5 + (0#12 : BitVec 12).signExtend 64) 8 := by
    rw [hinv.s2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    exact ramWindow_of_readPerm hf.2.2.2.2.2.2.2.2.1 ha.readPerm a.tree 8 (by omega)
      (by have := he.2.1; unfold Fits at this ⊢; omega)
      (fun j hj => by
        change Within a.tree 1032 (addr (a.tree + j))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := he.2.1; unfold Fits at this; omega)]; omega)
  have htree_al : (sIn.reg 18#5 + (0#12 : BitVec 12).signExtend 64).toNat % 8 = 0 := by
    rw [hinv.s2, show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := he.2.1; unfold Fits at this; omega)]
    exact he.1
  obtain ⟨m45, hs45, hb45, hag45⟩ := step_base_load8 hbIn hagIn hplaced hbase8 hinv.loaded 144 hpc0
    (by decide) (by decide) 0x00093283#32 ((img_word 0x90 (by decide)).trans word_90)
    (by rw [img_half 0x90 (by decide)]; exact hbase_90) 0#12 18#5 5#5 (dec32_b mIn hbIn.bare).2.2.2.2.1
    htree_win htree_al
  obtain ⟨s45, hs45_eq⟩ : ∃ s45, s45 = cpuStep sIn i44 := ⟨_, rfl⟩
  rw [← hs45_eq] at hag45
  have hs45_pc : s45.pc = e.base + 148#64 := by rw [hs45_eq, cpuStep_load8, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpc0, BitVec.add_assoc]; rfl
  have hs45_t0 : s45.reg 5#5 = read64Mem m (addr a.tree) := by
    rw [hs45_eq, cpuStep_load8, cpuPut_reg_eq _ (by decide), hinv.s2,
        show (0#12 : BitVec 12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
    rw [← show addr a.tree + BitVec.ofNat 64 0 = addr a.tree from BitVec.add_zero _]
    exact read64Mem_outside_tree (off := 0) hinv.outside (by omega) he.2.1 (by omega) htreeApart
  have hs45_reg {r : Reg} (hr5 : r ≠ 5#5) : s45.reg r = sIn.reg r := by
    rw [hs45_eq, cpuStep_load8, cpuPut_reg_ne _ hr5]; rfl
  have hs45_mem : s45.mem = sIn.mem := by rw [hs45_eq, cpuStep_load8, cpuPut_mem]; rfl
  have mk_win (k : Nat) (hk : k + 8 ≤ 192) (imm : BitVec 6) (himm : (imm +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 k) :
      RAMWindow (sp1 + (imm +++ 0#3).zeroExtend 64) 8 := by
    rw [himm]; exact sp1_win hstkRam k 8 hk (by omega)
  have mk_al (k : Nat) (hk : k ≤ 192) (hk8 : k % 8 = 0) (imm : BitVec 6) (himm : (imm +++ 0#3).zeroExtend 64 = BitVec.ofNat 64 k) :
      (sp1 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0 := by
    rw [himm]; exact sp1_align hstkRam hsp16 k hk hk8
  -- Steps 45..48: i45..i48 @ 0x94..0x9a (116..122)
  obtain ⟨m46, hs46, hb46, hag46⟩ := step_rvc_sdsp hb45 hag45 hplaced hbase8 (hs45_mem ▸ hinv.loaded) 148 hs45_pc
    (by decide) (by decide) 0xe096#16 ((img_half 0x94 (by decide)).trans half_94)
    (caller_rvc_true _ (by decide)) 0x08#6 5#5 (dec16_c m45 hb45.bare).2.2.2.2.1
    (by rw [hs45_reg (by decide), hsp_in]; exact mk_win 64 (by omega) 0x08#6 rfl)
    (by rw [hs45_reg (by decide), hsp_in]; exact mk_al 64 (by omega) (by decide) 0x08#6 rfl)
  obtain ⟨s46, hs46_eq⟩ : ∃ s46, s46 = cpuStep s45 i45 := ⟨_, rfl⟩
  rw [← hs46_eq] at hag46
  have hs46_pc : s46.pc = e.base + 150#64 := by rw [hs46_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs45_pc, BitVec.add_assoc]; rfl
  have hs46_reg (r : Reg) : s46.reg r = s45.reg r := by rw [hs46_eq, cpuStep_c_sdsp]; rfl
  have hs46_mem : s46.mem = store64Mem sIn.mem (sp1 + 64#64) (read64Mem m (addr a.tree)) := by
    rw [hs46_eq, cpuStep_c_sdsp, hs45_reg (by decide), hsp_in, hs45_t0, hs45_mem]; rfl
  have hs46_load : CodeLoaded e.base (rootShaOffset e) s46.mem := by
    rw [hs46_mem]; exact codeLoaded_write64_caller hinv.loaded (by omega) hstkApart hplaced 64 (by omega) _
  obtain ⟨m47, hs47, hb47, hag47⟩ := step_rvc_sdsp hb46 hag46 hplaced hbase8 hs46_load 150 hs46_pc
    (by decide) (by decide) 0xe482#16 ((img_half 0x96 (by decide)).trans half_96)
    (caller_rvc_true _ (by decide)) 0x09#6 0#5 (dec16_c m46 hb46.bare).2.2.2.2.2.1
    (by rw [hs46_reg, hs45_reg (by decide), hsp_in]; exact mk_win 72 (by omega) 0x09#6 rfl)
    (by rw [hs46_reg, hs45_reg (by decide), hsp_in]; exact mk_al 72 (by omega) (by decide) 0x09#6 rfl)
  obtain ⟨s47, hs47_eq⟩ : ∃ s47, s47 = cpuStep s46 i46 := ⟨_, rfl⟩
  rw [← hs47_eq] at hag47
  have hs47_pc : s47.pc = e.base + 152#64 := by rw [hs47_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs46_pc, BitVec.add_assoc]; rfl
  have hs47_reg (r : Reg) : s47.reg r = s46.reg r := by rw [hs47_eq, cpuStep_c_sdsp]; rfl
  have hs47_mem : s47.mem = store64Mem s46.mem (sp1 + 72#64) 0#64 := by
    rw [hs47_eq, cpuStep_c_sdsp, hs46_reg, hs45_reg (by decide), hsp_in]; rfl
  have hs47_load : CodeLoaded e.base (rootShaOffset e) s47.mem := by
    rw [hs47_mem]; exact codeLoaded_write64_caller hs46_load (by omega) hstkApart hplaced 72 (by omega) _
  obtain ⟨m48, hs48, hb48, hag48⟩ := step_rvc_sdsp hb47 hag47 hplaced hbase8 hs47_load 152 hs47_pc
    (by decide) (by decide) 0xe882#16 ((img_half 0x98 (by decide)).trans half_98)
    (caller_rvc_true _ (by decide)) 0x0a#6 0#5 (dec16_c m47 hb47.bare).2.2.2.2.2.2.1
    (by rw [hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]; exact mk_win 80 (by omega) 0x0a#6 rfl)
    (by rw [hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]; exact mk_al 80 (by omega) (by decide) 0x0a#6 rfl)
  obtain ⟨s48, hs48_eq⟩ : ∃ s48, s48 = cpuStep s47 i47 := ⟨_, rfl⟩
  rw [← hs48_eq] at hag48
  have hs48_pc : s48.pc = e.base + 154#64 := by rw [hs48_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs47_pc, BitVec.add_assoc]; rfl
  have hs48_reg (r : Reg) : s48.reg r = s47.reg r := by rw [hs48_eq, cpuStep_c_sdsp]; rfl
  have hs48_mem : s48.mem = store64Mem s47.mem (sp1 + 80#64) 0#64 := by
    rw [hs48_eq, cpuStep_c_sdsp, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]; rfl
  have hs48_load : CodeLoaded e.base (rootShaOffset e) s48.mem := by
    rw [hs48_mem]; exact codeLoaded_write64_caller hs47_load (by omega) hstkApart hplaced 80 (by omega) _
  obtain ⟨m49, hs49, hb49, hag49⟩ := step_rvc_sdsp hb48 hag48 hplaced hbase8 hs48_load 154 hs48_pc
    (by decide) (by decide) 0xec82#16 ((img_half 0x9a (by decide)).trans half_9a)
    (caller_rvc_true _ (by decide)) 0x0b#6 0#5 (dec16_c m48 hb48.bare).2.2.2.2.2.2.2.1
    (by rw [hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]; exact mk_win 88 (by omega) 0x0b#6 rfl)
    (by rw [hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]; exact mk_al 88 (by omega) (by decide) 0x0b#6 rfl)
  obtain ⟨s49, hs49_eq⟩ : ∃ s49, s49 = cpuStep s48 i48 := ⟨_, rfl⟩
  rw [← hs49_eq] at hag49
  have hs49_pc : s49.pc = e.base + 156#64 := by rw [hs49_eq, cpuStep_c_sdsp]; dsimp only [cpuAdvance]; rw [hs48_pc, BitVec.add_assoc]; rfl
  have hs49_reg (r : Reg) : s49.reg r = s48.reg r := by rw [hs49_eq, cpuStep_c_sdsp]; rfl
  have hs49_mem : s49.mem = store64Mem s48.mem (sp1 + 88#64) 0#64 := by
    rw [hs49_eq, cpuStep_c_sdsp, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]; rfl
  have hs49_load : CodeLoaded e.base (rootShaOffset e) s49.mem := by
    rw [hs49_mem]; exact codeLoaded_write64_caller hs48_load (by omega) hstkApart hplaced 88 (by omega) _
  -- Steps 49..53: i49 @ 0x9c (156)..i53 @ 0xa6 (134)
  obtain ⟨m50, hs50, hb50, hag50⟩ := step_rvc_mv hb49 hag49 hplaced hbase8 hs49_load 156 hs49_pc
    (by decide) (by decide) 0x850a#16 ((img_half 0x9c (by decide)).trans half_9c)
    (caller_rvc_true _ (by decide)) 10#5 2#5 (dec16_b m49 hb49.bare).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s50, hs50_eq⟩ : ∃ s50, s50 = cpuStep s49 i49 := ⟨_, rfl⟩
  rw [← hs50_eq] at hag50
  have hs50_pc : s50.pc = e.base + 158#64 := by rw [hs50_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs49_pc, BitVec.add_assoc]; rfl
  have hs50_a0 : s50.reg 10#5 = addr sp1.toNat := by
    rw [hs50_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in, haddr_sp1]
  have hs50_reg {r : Reg} (hr10 : r ≠ 10#5) : s50.reg r = s49.reg r := by
    rw [hs50_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr10]; rfl
  have hs50_mem : s50.mem = s49.mem := by rw [hs50_eq, cpuStep_c_mv, cpuPut_mem]; rfl
  obtain ⟨m51, hs51, hb51, hag51⟩ := step_rvc_addi4spn hb50 hag50 hplaced hbase8 (hs50_mem ▸ hs49_load) 158 hs50_pc
    (by decide) (by decide) 0x008c#16 ((img_half 0x9e (by decide)).trans half_9e)
    (caller_rvc_true _ (by decide)) 3#3 16#8 (dec16_c m50 hb50.bare).2.2.2.2.2.2.2.2.1
  obtain ⟨s51, hs51_eq⟩ : ∃ s51, s51 = cpuStep s50 i50 := ⟨_, rfl⟩
  rw [← hs51_eq] at hag51
  have hs51_pc : s51.pc = e.base + 160#64 := by rw [hs51_eq, cpuStep_c_addi4spn, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs50_pc, BitVec.add_assoc]; rfl
  have hs51_a1 : s51.reg 11#5 = addr (sp1.toNat + 64) := by
    rw [hs51_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (3#3 : BitVec 3).toNat) = 11#5 from rfl,
        cpuPut_reg_eq _ (by decide), hs50_reg (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide),
        hsp_in, haddr_sp1_64]; rfl
  have hs51_reg {r : Reg} (hr11 : r ≠ 11#5) : s51.reg r = s50.reg r := by
    rw [hs51_eq, cpuStep_c_addi4spn, show BitVec.ofNat 5 (8 + (3#3 : BitVec 3).toNat) = 11#5 from rfl,
        cpuPut_reg_ne _ hr11]; rfl
  have hs51_mem : s51.mem = s49.mem := by rw [hs51_eq, cpuStep_c_addi4spn, cpuPut_mem]; exact hs50_mem
  obtain ⟨m52, hs52, hb52, hag52⟩ := step_rvc_mv hb51 hag51 hplaced hbase8 (hs51_mem ▸ hs49_load) 160 hs51_pc
    (by decide) (by decide) 0x864e#16 ((img_half 0xa0 (by decide)).trans half_a0)
    (caller_rvc_true _ (by decide)) 12#5 19#5 (dec16_c m51 hb51.bare).2.2.2.2.2.2.2.2.2.1
  obtain ⟨s52, hs52_eq⟩ : ∃ s52, s52 = cpuStep s51 i51 := ⟨_, rfl⟩
  rw [← hs52_eq] at hag52
  have hs52_pc : s52.pc = e.base + 162#64 := by rw [hs52_eq, cpuStep_c_mv, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs51_pc, BitVec.add_assoc]; rfl
  have hs52_a2 : s52.reg 12#5 = addr a.out := by
    rw [hs52_eq, cpuStep_c_mv, cpuPut_reg_eq _ (by decide), hs51_reg (by decide), hs50_reg (by decide),
        hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hinv.s3]
  have hs52_reg {r : Reg} (hr12 : r ≠ 12#5) : s52.reg r = s51.reg r := by
    rw [hs52_eq, cpuStep_c_mv, cpuPut_reg_ne _ hr12]; rfl
  have hs52_mem : s52.mem = s49.mem := by rw [hs52_eq, cpuStep_c_mv, cpuPut_mem]; exact hs51_mem
  obtain ⟨m53, hs53, hb53, hag53⟩ := step_base_auipc hb52 hag52 hplaced hbase8 (hs52_mem ▸ hs49_load) 162 hs52_pc
    (by decide) (by decide) 0x00000097#32 ((img_word 0xa2 (by decide)).trans word_a2)
    (by rw [img_half 0xa2 (by decide)]; exact hbase_a2) 0#20 1#5 (dec32_a m52 hb52.bare).2.2.2.2.2.1
  obtain ⟨s53, hs53_eq⟩ : ∃ s53, s53 = cpuStep s52 i52 := ⟨_, rfl⟩
  rw [← hs53_eq] at hag53
  have hs53_pc : s53.pc = e.base + 166#64 := by rw [hs53_eq, cpuStep_utype, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs52_pc, BitVec.add_assoc]; rfl
  have hs53_ra : s53.reg 1#5 = e.base + 162#64 := by
    rw [hs53_eq, cpuStep_utype, cpuPut_reg_eq _ (by decide), hs52_pc,
        show ((0#20 : BitVec 20) +++ 0#12).signExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hs53_reg {r : Reg} (hr1 : r ≠ 1#5) : s53.reg r = s52.reg r := by
    rw [hs53_eq, cpuStep_utype, cpuPut_reg_ne _ hr1]; rfl
  have hs53_mem : s53.mem = s49.mem := by rw [hs53_eq, cpuStep_utype, cpuPut_mem]; exact hs52_mem
  have ht2_c3 : (s53.reg 1#5 + (0x02e#12 : BitVec 12).signExtend 64).toNat % 2 = 0 := by
    rw [hs53_ra, BitVec.add_assoc, show (162#64 : Addr) + (0x02e#12 : BitVec 12).signExtend 64 = BitVec.ofNat 64 208 from rfl]
    exact pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨m54, hs54, hb54, hag54⟩ := step_base_jalr hb53 hag53 hplaced hbase8 (hs53_mem ▸ hs49_load) 166 hs53_pc
    (by decide) (by decide) 0x02e080e7#32 ((img_word 0xa6 (by decide)).trans word_a6)
    (by rw [img_half 0xa6 (by decide)]; exact hbase_a6) 0x02e#12 1#5 1#5 (dec32_b m53 hb53.bare).2.2.2.2.2 ht2_c3
  obtain ⟨s54, hs54_eq⟩ : ∃ s54, s54 = cpuStep s53 i53 := ⟨_, rfl⟩
  rw [← hs54_eq] at hag54
  have hs54_pc : s54.pc = e.base + 208#64 := by
    rw [hs54_eq, cpuStep_jalr, cpuPut_pc, hs53_ra, BitVec.add_assoc,
        show (162#64 : Addr) + (0x02e#12 : BitVec 12).signExtend 64 = 208#64 from rfl]
    exact and_not_one_eq_self _ (pc_mod2_at hplaced hbase8 (by omega) (by decide))
  have hs54_ra : s54.reg 1#5 = e.base + 170#64 := by
    rw [hs54_eq, cpuStep_jalr, cpuPut_reg_eq _ (by decide)]; dsimp only [cpuAdvance]; rw [hs53_pc, BitVec.add_assoc]; rfl
  have hs54_reg {r : Reg} (hr1 : r ≠ 1#5) : s54.reg r = s53.reg r := by
    rw [hs54_eq, cpuStep_jalr, cpuPut_reg_ne _ hr1]; rfl
  have hs54_mem : s54.mem = s49.mem := by rw [hs54_eq, cpuStep_jalr, cpuPut_mem]; exact hs53_mem
  -- Epilogue `eval_e1_call`
  have hsp1_fit : Fits sp1.toNat 32 := by have := sp0.isLt; unfold Fits; rw [hsp1_to]; omega
  have hsp1_64_fit : Fits (sp1.toNat + 64) 32 := by have := sp0.isLt; unfold Fits; rw [hsp1_to]; omega
  have hsp1_ram0 : RAMWindow (addr sp1.toNat) 32 := by
    rw [haddr_sp1]; simpa [BitVec.add_zero] using sp1_win hstkRam 0 32 (by omega) (by omega)
  have hsp1_ram64 : RAMWindow (addr (sp1.toNat + 64)) 32 := by rw [haddr_sp1_64]; exact sp1_win hstkRam 64 32 (by omega) (by omega)
  have hout_ram : RAMWindow (addr a.out) 32 :=
    ramWindow_of_readPerm hf.2.2.2.2.2.2.2.2.1 (fun p hp => (ha.writePerm p hp).1) a.out 32 (by omega)
      (by have := he.2.2.2.1; unfold Fits at this ⊢; omega)
      (fun j hj => by
        change Within a.out 32 (addr (a.out + j))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := he.2.2.2.1; unfold Fits at this; omega)]; omega)
  have hstk_e1_to : (sp1 - 592#64).toNat = sp0.toNat - 784 := by
    change (sp0 - 192#64 - 592#64).toNat = sp0.toNat - 784
    rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl,
        show (592#64 : Addr) = BitVec.ofNat 64 592 from rfl,
        stack_sub_toNat (sp0 - BitVec.ofNat 64 192) 592 (by rw [stack_sub_toNat sp0 192 (by omega)]; omega),
        stack_sub_toNat sp0 192 (by omega)]
    omega
  have hstk784_to : (sp0 - 784#64).toNat = sp0.toNat - 784 := by
    rw [show (784#64 : Addr) = BitVec.ofNat 64 784 from rfl, stack_sub_toNat sp0 784 (by omega)]
  have hstk_sub_784 (p : Addr) (hp : Within (sp1 - 592#64).toNat 592 p) :
      Within (sp0 - 784#64).toNat 784 p := by
    unfold Within at hp ⊢; rw [hstk_e1_to] at hp; rw [hstk784_to]; omega
  have hstk_e1_3 : ∀ p, Within (sp1 - 592#64).toNat 592 p →
      ¬Within e.base.toNat (textSize (rootShaOffset e)) p ∧ ¬Within sp1.toNat 32 p ∧ ¬Within (sp1.toNat + 64) 32 p ∧ ¬Within a.out 32 p := by
    intro p hp
    have hlt_sp1 : p.toNat < sp1.toNat := by unfold Within at hp; rw [hstk_e1_to] at hp; rw [hsp1_to]; omega
    exact ⟨hstkApart p (hstk_sub_784 p hp), fun h => by unfold Within at h; omega,
           fun h => by unfold Within at h; omega, houtApart_stk p (hstk_sub_784 p hp)⟩
  have houtput_fit : Fits a.out 32 := he.2.2.2.1
  have ha_part (k : Nat) (hk : k + 32 ≤ 192) (hkfit : Fits (sp1.toNat + k) 32) :
      Apart (sp1.toNat + k) 32 a.out 32 := by
    by_contra hn
    let b := max (sp1.toNat + k) a.out
    have hlt : b < 2^64 := by unfold b; unfold Fits at hkfit houtput_fit; omega
    have hb : (addr b).toNat = b := Nat.mod_eq_of_lt hlt
    unfold Apart at hn
    have hstack : Within (sp1.toNat + k) 32 (addr b) := by
      simpa only [Within, hb] using (show sp1.toNat + k ≤ b ∧ b < sp1.toNat + k + 32 by unfold b; omega)
    have hout : Within a.out 32 (addr b) := by
      simpa only [Within, hb] using (show a.out ≤ b ∧ b < a.out + 32 by unfold b; omega)
    exact houtApart_stk (addr b) (within_sp1_of_buf32 (by omega) k hk (addr b) hstack) hout
  have hentry3 : Lantern.Reference.E1Hash2.entry s54.mem ⟨sp1.toNat, sp1.toNat+64, a.out⟩ := by
    have hal : (sp1.toNat + 64) % 8 = 0 := by omega
    refine ⟨hsp1_8, hsp1_fit, hal, hsp1_64_fit, he.2.2.1, houtput_fit, ?_, ha_part 64 (by decide) hsp1_64_fit⟩
    simpa only [Nat.add_zero] using ha_part 0 (by decide) (by simpa only [Nat.add_zero] using hsp1_fit)
  have hra138_even : (e.base + 170#64).toNat % 2 = 0 := pc_mod2_at hplaced hbase8 (by omega) (by decide)
  obtain ⟨mC3, sC3, ssEpi, evs3, hpostC3⟩ := eval_e1_call hb54 hag54 hplaced hbase8 (hs54_mem ▸ hs49_load)
    hs54_pc hs54_ra hra138_even
    (by rw [hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide), hs50_reg (by decide),
            hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in])
    hsp1_al16 hsp1_ram
    (by rw [hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide), hs50_a0])
    hsp1_8 hsp1_fit hsp1_ram0
    (by rw [hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_a1])
    (by have := hsp1_8; omega) hsp1_64_fit hsp1_ram64
    (by rw [hs54_reg (by decide), hs53_reg (by decide), hs52_a2])
    he.2.2.1 he.2.2.2.1 hout_ram hentry3 hstk_e1_3 houtApart_img
  -- Post-call bytes & outside & saved slots
  have h49_node : HoldsBytes s49.mem sp1.toNat (DepositTreeRoot.loopRun m a.tree 32).1 := by
    have hdisj (k : Nat) (hk : 64 ≤ k) (j : Nat) (hj : j < (DepositTreeRoot.loopRun m a.tree 32).1.size) :
        sp1.toNat + j < sp0.toNat - 192 + k ∨ sp0.toNat - 192 + k + 8 ≤ sp1.toNat + j := by
      have hj32 : j < 32 := by
        simpa [(DepositTreeRoot.loopRun_sizes m a.tree 32).1] using hj
      rw [hsp1_to]; left; omega
    have hfit_node : Fits sp1.toNat (DepositTreeRoot.loopRun m a.tree 32).1.size := by
      simpa [(DepositTreeRoot.loopRun_sizes m a.tree 32).1] using hsp1_fit
    have hn46 := hs46_mem ▸ holdsBytes_store64_caller_disjoint hinv.node (by omega) 64 (by omega) _ (hdisj 64 (by omega)) hfit_node
    have hn47 := hs47_mem ▸ holdsBytes_store64_caller_disjoint hn46 (by omega) 72 (by omega) _ (hdisj 72 (by omega)) hfit_node
    have hn48 := hs48_mem ▸ holdsBytes_store64_caller_disjoint hn47 (by omega) 80 (by omega) _ (hdisj 80 (by omega)) hfit_node
    exact hs49_mem ▸ holdsBytes_store64_caller_disjoint hn48 (by omega) 88 (by omega) _ (hdisj 88 (by omega)) hfit_node
  have h49_word : HoldsBytes s49.mem (sp1.toNat + 64) (DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m a.tree)) := by
    have hcnt_eq : (read64Mem m (addr a.tree)).toNat = DepositTreeRoot.countAt m a.tree :=
      read64Mem_toNat_eq_readLE m a.tree (by have := he.2.1; unfold Fits at this ⊢; omega)
    have ha72 : addr (sp1.toNat + 64) + 8#64 = sp1 + 72#64 := by rw [haddr_sp1_64, BitVec.add_assoc]; rfl
    have ha80 : addr (sp1.toNat + 64) + 16#64 = sp1 + 80#64 := by rw [haddr_sp1_64, BitVec.add_assoc]; rfl
    have ha88 : addr (sp1.toNat + 64) + 24#64 = sp1 + 88#64 := by rw [haddr_sp1_64, BitVec.add_assoc]; rfl
    have h49_eq : s49.mem = store64Mem (store64Mem (store64Mem (store64Mem sIn.mem
        (addr (sp1.toNat + 64)) (read64Mem m (addr a.tree)))
        (addr (sp1.toNat + 64) + 8#64) 0#64)
        (addr (sp1.toNat + 64) + 16#64) 0#64)
        (addr (sp1.toNat + 64) + 24#64) 0#64 := by
      rw [hs49_mem, hs48_mem, hs47_mem, hs46_mem, ← ha88, ← ha80, ← ha72, ← haddr_sp1_64]
    rw [← hcnt_eq, h49_eq]
    exact holdsBytes_u64WordBytes_of_stores sIn.mem (sp1.toNat + 64) hsp1_64_fit (read64Mem m (addr a.tree))
  have hs54_left : bytesAt s54.mem sp1.toNat 32 = (DepositTreeRoot.loopRun m a.tree 32).1 := by
    rw [hs54_mem]
    have hn := bytesAt_eq_of_holdsBytes h49_node
    rw [(DepositTreeRoot.loopRun_sizes m a.tree 32).1] at hn
    exact hn
  have hs54_right : bytesAt s54.mem (sp1.toNat + 64) 32 = DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m a.tree) := by
    rw [hs54_mem]
    simpa [DepositTreeRoot.u64WordBytes_size] using bytesAt_eq_of_holdsBytes h49_word
  have hC3_digest : HoldsBytes sC3.mem a.out (DepositTreeRoot.depositTreeRootBytes m a) := by
    rw [DepositTreeRoot.depositTreeRoot_eq_loop m a he, ← hs54_left, ← hs54_right]
    exact hpostC3.digest
  have h49_out : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → s49.mem p = m p := by
    have hout_step (mem : Lantern.Reference.Memory) (k : Nat) (hk : k + 8 ≤ 192) (v : BitVec 64)
        (hpre : ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → mem p = m p) :
        ∀ p, ¬Within (sp0 - 784#64).toNat 784 p → store64Mem mem (sp0 - 192#64 + BitVec.ofNat 64 k) v p = m p :=
      outside_within_store64Mem mem m sp0 192 784 (by omega) (by omega) hpre k hk v
    have o46 := hs46_mem ▸ hout_step sIn.mem 64 (by omega) _ hinv.outside
    have o47 := hs47_mem ▸ hout_step s46.mem 72 (by omega) _ o46
    have o48 := hs48_mem ▸ hout_step s47.mem 80 (by omega) _ o47
    exact hs49_mem ▸ hout_step s48.mem 88 (by omega) _ o48
  have hC3_out : ∀ p, ¬Within a.out 32 p → ¬Within (sp0 - 784#64).toNat 784 p → sC3.mem p = m p := by
    intro p ho hstk
    rw [← h49_out p hstk, ← hs54_mem]
    exact hpostC3.outside p ho (fun h592 => hstk (hstk_sub_784 p h592))
  have h49_saved : SavedSlots s49.mem sp0 e.cpu := by
    have sv46 := hs46_mem ▸ savedSlots_store_lt96 hinv.saved (by omega) 64 (by omega) (read64Mem m (addr a.tree))
    have sv47 := hs47_mem ▸ savedSlots_store_lt96 sv46 (by omega) 72 (by omega) 0#64
    have sv48 := hs48_mem ▸ savedSlots_store_lt96 sv47 (by omega) 80 (by omega) 0#64
    exact hs49_mem ▸ savedSlots_store_lt96 sv48 (by omega) 88 (by omega) 0#64
  have hC3_saved : SavedSlots sC3.mem sp0 e.cpu := by
    apply savedSlots_outside (hs54_mem ▸ h49_saved) (by omega)
    intro p hp1 hp2
    have hstk_p : Within (sp0 - 784#64).toNat 784 p := by
      unfold Within; rw [hstk784_to]; omega
    apply hpostC3.outside p (houtApart_stk p hstk_p)
    unfold Within; rw [hstk_e1_to, hsp1_to] at *; omega
  have hC3_sp : sC3.reg 2#5 = sp1 := by
    rw [hpostC3.pres 2 (by decide), hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide),
        hs50_reg (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hsp_in]
  have hC3_gp : sC3.reg 3#5 = e.cpu.reg 3#5 := by
    rw [hpostC3.pres 3 (by decide), hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide),
        hs50_reg (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hinv.gp_reg]
  have hC3_tp : sC3.reg 4#5 = e.cpu.reg 4#5 := by
    rw [hpostC3.pres 4 (by decide), hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide),
        hs50_reg (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hinv.tp_reg]
  have hC3_s0 : sC3.reg 8#5 = e.cpu.reg 8#5 := by
    rw [hpostC3.pres 8 (by decide), hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide),
        hs50_reg (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hinv.s0_fp]
  have hC3_s11 : sC3.reg 27#5 = e.cpu.reg 27#5 := by
    rw [hpostC3.pres 27 (by decide), hs54_reg (by decide), hs53_reg (by decide), hs52_reg (by decide), hs51_reg (by decide),
        hs50_reg (by decide), hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg (by decide), hinv.s11_reg]
  -- Step 54: i54 @ 0xaa (170): c.li a0, 0
  obtain ⟨m55, hs55, hb55, hag55⟩ := step_rvc_li hpostC3.board hpostC3.agree hplaced hbase8 hpostC3.loaded 170 hpostC3.pc
    (by decide) (by decide) 0x4501#16 ((img_half 0xaa (by decide)).trans half_aa)
    (caller_rvc_true _ (by decide)) 0#6 10#5 (dec16_c mC3 hpostC3.board.bare).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s55, hs55_eq⟩ : ∃ s55, s55 = cpuStep sC3 i54 := ⟨_, rfl⟩
  rw [← hs55_eq] at hag55
  have hs55_pc : s55.pc = e.base + 172#64 := by rw [hs55_eq, cpuStep_c_li, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hpostC3.pc, BitVec.add_assoc]; rfl
  have hs55_a0 : s55.reg 10#5 = 0#64 := by rw [hs55_eq, cpuStep_c_li, cpuPut_reg_eq _ (by decide)]; rfl
  have hs55_reg {r : Reg} (hr10 : r ≠ 10#5) : s55.reg r = sC3.reg r := by
    rw [hs55_eq, cpuStep_c_li, cpuPut_reg_ne _ hr10]; rfl
  have hs55_mem : s55.mem = sC3.mem := by rw [hs55_eq, cpuStep_c_li, cpuPut_mem]; rfl
  have hsp55 : s55.reg 2#5 = sp1 := by rw [hs55_reg (by decide), hC3_sp]
  -- Steps 55..65: i55..i65 @ 0xac..0xc0 (140..192): c.ldsp restores
  obtain ⟨m56, hs56, hb56, hag56⟩ := step_rvc_ldsp hb55 hag55 hplaced hbase8 (hs55_mem ▸ hpostC3.loaded) 172 hs55_pc
    (by decide) (by decide) 0x7086#16 ((img_half 0xac (by decide)).trans half_ac)
    (caller_rvc_true _ (by decide)) 0x0c#6 1#5 (dec16_d m55 hb55.bare).1
    (by rw [hsp55]; exact mk_win 96 (by omega) 0x0c#6 rfl) (by rw [hsp55]; exact mk_al 96 (by omega) (by decide) 0x0c#6 rfl)
  obtain ⟨s56, hs56_eq⟩ : ∃ s56, s56 = cpuStep s55 i55 := ⟨_, rfl⟩
  rw [← hs56_eq] at hag56
  have hs56_pc : s56.pc = e.base + 174#64 := by rw [hs56_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs55_pc, BitVec.add_assoc]; rfl
  have hs56_ra : s56.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs56_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hsp55, hs55_mem, show ((0x0c#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 96#64 from by decide]
    exact hC3_saved.ra
  have hs56_reg {r : Reg} (hr1 : r ≠ 1#5) : s56.reg r = s55.reg r := by rw [hs56_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr1]; rfl
  have hs56_mem : s56.mem = sC3.mem := by rw [hs56_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs55_mem
  obtain ⟨m57, hs57, hb57, hag57⟩ := step_rvc_ldsp hb56 hag56 hplaced hbase8 (hs56_mem ▸ hpostC3.loaded) 174 hs56_pc
    (by decide) (by decide) 0x74a6#16 ((img_half 0xae (by decide)).trans half_ae)
    (caller_rvc_true _ (by decide)) 0x0d#6 9#5 (dec16_d m56 hb56.bare).2.1
    (by rw [hs56_reg (by decide), hsp55]; exact mk_win 104 (by omega) 0x0d#6 rfl) (by rw [hs56_reg (by decide), hsp55]; exact mk_al 104 (by omega) (by decide) 0x0d#6 rfl)
  obtain ⟨s57, hs57_eq⟩ : ∃ s57, s57 = cpuStep s56 i56 := ⟨_, rfl⟩
  rw [← hs57_eq] at hag57
  have hs57_pc : s57.pc = e.base + 176#64 := by rw [hs57_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs56_pc, BitVec.add_assoc]; rfl
  have hs57_s1 : s57.reg 9#5 = e.cpu.reg 9#5 := by
    rw [hs57_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs56_reg (by decide), hsp55, hs56_mem, show ((0x0d#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 104#64 from by decide]
    exact hC3_saved.s1
  have hs57_reg {r : Reg} (hr9 : r ≠ 9#5) : s57.reg r = s56.reg r := by rw [hs57_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr9]; rfl
  have hs57_mem : s57.mem = sC3.mem := by rw [hs57_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs56_mem
  obtain ⟨m58, hs58, hb58, hag58⟩ := step_rvc_ldsp hb57 hag57 hplaced hbase8 (hs57_mem ▸ hpostC3.loaded) 176 hs57_pc
    (by decide) (by decide) 0x7946#16 ((img_half 0xb0 (by decide)).trans half_b0)
    (caller_rvc_true _ (by decide)) 0x0e#6 18#5 (dec16_d m57 hb57.bare).2.2.1
    (by rw [hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 112 (by omega) 0x0e#6 rfl) (by rw [hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 112 (by omega) (by decide) 0x0e#6 rfl)
  obtain ⟨s58, hs58_eq⟩ : ∃ s58, s58 = cpuStep s57 i57 := ⟨_, rfl⟩
  rw [← hs58_eq] at hag58
  have hs58_pc : s58.pc = e.base + 178#64 := by rw [hs58_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs57_pc, BitVec.add_assoc]; rfl
  have hs58_s2 : s58.reg 18#5 = e.cpu.reg 18#5 := by
    rw [hs58_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs57_mem, show ((0x0e#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 112#64 from by decide]
    exact hC3_saved.s2
  have hs58_reg {r : Reg} (hr18 : r ≠ 18#5) : s58.reg r = s57.reg r := by rw [hs58_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr18]; rfl
  have hs58_mem : s58.mem = sC3.mem := by rw [hs58_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs57_mem
  obtain ⟨m59, hs59, hb59, hag59⟩ := step_rvc_ldsp hb58 hag58 hplaced hbase8 (hs58_mem ▸ hpostC3.loaded) 178 hs58_pc
    (by decide) (by decide) 0x79e6#16 ((img_half 0xb2 (by decide)).trans half_b2)
    (caller_rvc_true _ (by decide)) 0x0f#6 19#5 (dec16_d m58 hb58.bare).2.2.2.1
    (by rw [hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 120 (by omega) 0x0f#6 rfl) (by rw [hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 120 (by omega) (by decide) 0x0f#6 rfl)
  obtain ⟨s59, hs59_eq⟩ : ∃ s59, s59 = cpuStep s58 i58 := ⟨_, rfl⟩
  rw [← hs59_eq] at hag59
  have hs59_pc : s59.pc = e.base + 180#64 := by rw [hs59_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs58_pc, BitVec.add_assoc]; rfl
  have hs59_s3 : s59.reg 19#5 = e.cpu.reg 19#5 := by
    rw [hs59_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs58_mem, show ((0x0f#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 120#64 from by decide]
    exact hC3_saved.s3
  have hs59_reg {r : Reg} (hr19 : r ≠ 19#5) : s59.reg r = s58.reg r := by rw [hs59_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr19]; rfl
  have hs59_mem : s59.mem = sC3.mem := by rw [hs59_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs58_mem
  obtain ⟨m60, hs60, hb60, hag60⟩ := step_rvc_ldsp hb59 hag59 hplaced hbase8 (hs59_mem ▸ hpostC3.loaded) 180 hs59_pc
    (by decide) (by decide) 0x6a0a#16 ((img_half 0xb4 (by decide)).trans half_b4)
    (caller_rvc_true _ (by decide)) 0x10#6 20#5 (dec16_d m59 hb59.bare).2.2.2.2.1
    (by rw [hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 128 (by omega) 0x10#6 rfl) (by rw [hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 128 (by omega) (by decide) 0x10#6 rfl)
  obtain ⟨s60, hs60_eq⟩ : ∃ s60, s60 = cpuStep s59 i59 := ⟨_, rfl⟩
  rw [← hs60_eq] at hag60
  have hs60_pc : s60.pc = e.base + 182#64 := by rw [hs60_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs59_pc, BitVec.add_assoc]; rfl
  have hs60_s4 : s60.reg 20#5 = e.cpu.reg 20#5 := by
    rw [hs60_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs59_mem, show ((0x10#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 128#64 from by decide]
    exact hC3_saved.s4
  have hs60_reg {r : Reg} (hr20 : r ≠ 20#5) : s60.reg r = s59.reg r := by rw [hs60_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr20]; rfl
  have hs60_mem : s60.mem = sC3.mem := by rw [hs60_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs59_mem
  obtain ⟨m61, hs61, hb61, hag61⟩ := step_rvc_ldsp hb60 hag60 hplaced hbase8 (hs60_mem ▸ hpostC3.loaded) 182 hs60_pc
    (by decide) (by decide) 0x6aaa#16 ((img_half 0xb6 (by decide)).trans half_b6)
    (caller_rvc_true _ (by decide)) 0x11#6 21#5 (dec16_d m60 hb60.bare).2.2.2.2.2.1
    (by rw [hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 136 (by omega) 0x11#6 rfl) (by rw [hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 136 (by omega) (by decide) 0x11#6 rfl)
  obtain ⟨s61, hs61_eq⟩ : ∃ s61, s61 = cpuStep s60 i60 := ⟨_, rfl⟩
  rw [← hs61_eq] at hag61
  have hs61_pc : s61.pc = e.base + 184#64 := by rw [hs61_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs60_pc, BitVec.add_assoc]; rfl
  have hs61_s5 : s61.reg 21#5 = e.cpu.reg 21#5 := by
    rw [hs61_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs60_mem, show ((0x11#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 136#64 from by decide]
    exact hC3_saved.s5
  have hs61_reg {r : Reg} (hr21 : r ≠ 21#5) : s61.reg r = s60.reg r := by rw [hs61_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr21]; rfl
  have hs61_mem : s61.mem = sC3.mem := by rw [hs61_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs60_mem
  obtain ⟨m62, hs62, hb62, hag62⟩ := step_rvc_ldsp hb61 hag61 hplaced hbase8 (hs61_mem ▸ hpostC3.loaded) 184 hs61_pc
    (by decide) (by decide) 0x6b4a#16 ((img_half 0xb8 (by decide)).trans half_b8)
    (caller_rvc_true _ (by decide)) 0x12#6 22#5 (dec16_d m61 hb61.bare).2.2.2.2.2.2.1
    (by rw [hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 144 (by omega) 0x12#6 rfl) (by rw [hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 144 (by omega) (by decide) 0x12#6 rfl)
  obtain ⟨s62, hs62_eq⟩ : ∃ s62, s62 = cpuStep s61 i61 := ⟨_, rfl⟩
  rw [← hs62_eq] at hag62
  have hs62_pc : s62.pc = e.base + 186#64 := by rw [hs62_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs61_pc, BitVec.add_assoc]; rfl
  have hs62_s6 : s62.reg 22#5 = e.cpu.reg 22#5 := by
    rw [hs62_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs61_mem, show ((0x12#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 144#64 from by decide]
    exact hC3_saved.s6
  have hs62_reg {r : Reg} (hr22 : r ≠ 22#5) : s62.reg r = s61.reg r := by rw [hs62_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr22]; rfl
  have hs62_mem : s62.mem = sC3.mem := by rw [hs62_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs61_mem
  obtain ⟨m63, hs63, hb63, hag63⟩ := step_rvc_ldsp hb62 hag62 hplaced hbase8 (hs62_mem ▸ hpostC3.loaded) 186 hs62_pc
    (by decide) (by decide) 0x6bea#16 ((img_half 0xba (by decide)).trans half_ba)
    (caller_rvc_true _ (by decide)) 0x13#6 23#5 (dec16_d m62 hb62.bare).2.2.2.2.2.2.2.1
    (by rw [hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 152 (by omega) 0x13#6 rfl) (by rw [hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 152 (by omega) (by decide) 0x13#6 rfl)
  obtain ⟨s63, hs63_eq⟩ : ∃ s63, s63 = cpuStep s62 i62 := ⟨_, rfl⟩
  rw [← hs63_eq] at hag63
  have hs63_pc : s63.pc = e.base + 188#64 := by rw [hs63_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs62_pc, BitVec.add_assoc]; rfl
  have hs63_s7 : s63.reg 23#5 = e.cpu.reg 23#5 := by
    rw [hs63_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs62_mem, show ((0x13#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 152#64 from by decide]
    exact hC3_saved.s7
  have hs63_reg {r : Reg} (hr23 : r ≠ 23#5) : s63.reg r = s62.reg r := by rw [hs63_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr23]; rfl
  have hs63_mem : s63.mem = sC3.mem := by rw [hs63_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs62_mem
  obtain ⟨m64, hs64, hb64, hag64⟩ := step_rvc_ldsp hb63 hag63 hplaced hbase8 (hs63_mem ▸ hpostC3.loaded) 188 hs63_pc
    (by decide) (by decide) 0x7c0a#16 ((img_half 0xbc (by decide)).trans half_bc)
    (caller_rvc_true _ (by decide)) 0x14#6 24#5 (dec16_d m63 hb63.bare).2.2.2.2.2.2.2.2.1
    (by rw [hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 160 (by omega) 0x14#6 rfl) (by rw [hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 160 (by omega) (by decide) 0x14#6 rfl)
  obtain ⟨s64, hs64_eq⟩ : ∃ s64, s64 = cpuStep s63 i63 := ⟨_, rfl⟩
  rw [← hs64_eq] at hag64
  have hs64_pc : s64.pc = e.base + 190#64 := by rw [hs64_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs63_pc, BitVec.add_assoc]; rfl
  have hs64_s8 : s64.reg 24#5 = e.cpu.reg 24#5 := by
    rw [hs64_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs63_mem, show ((0x14#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 160#64 from by decide]
    exact hC3_saved.s8
  have hs64_reg {r : Reg} (hr24 : r ≠ 24#5) : s64.reg r = s63.reg r := by rw [hs64_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr24]; rfl
  have hs64_mem : s64.mem = sC3.mem := by rw [hs64_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs63_mem
  obtain ⟨m65, hs65, hb65, hag65⟩ := step_rvc_ldsp hb64 hag64 hplaced hbase8 (hs64_mem ▸ hpostC3.loaded) 190 hs64_pc
    (by decide) (by decide) 0x7caa#16 ((img_half 0xbe (by decide)).trans half_be)
    (caller_rvc_true _ (by decide)) 0x15#6 25#5 (dec16_d m64 hb64.bare).2.2.2.2.2.2.2.2.2.1
    (by rw [hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 168 (by omega) 0x15#6 rfl) (by rw [hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 168 (by omega) (by decide) 0x15#6 rfl)
  obtain ⟨s65, hs65_eq⟩ : ∃ s65, s65 = cpuStep s64 i64 := ⟨_, rfl⟩
  rw [← hs65_eq] at hag65
  have hs65_pc : s65.pc = e.base + 192#64 := by rw [hs65_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs64_pc, BitVec.add_assoc]; rfl
  have hs65_s9 : s65.reg 25#5 = e.cpu.reg 25#5 := by
    rw [hs65_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs64_mem, show ((0x15#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 168#64 from by decide]
    exact hC3_saved.s9
  have hs65_reg {r : Reg} (hr25 : r ≠ 25#5) : s65.reg r = s64.reg r := by rw [hs65_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr25]; rfl
  have hs65_mem : s65.mem = sC3.mem := by rw [hs65_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs64_mem
  obtain ⟨m66, hs66, hb66, hag66⟩ := step_rvc_ldsp hb65 hag65 hplaced hbase8 (hs65_mem ▸ hpostC3.loaded) 192 hs65_pc
    (by decide) (by decide) 0x7d4a#16 ((img_half 0xc0 (by decide)).trans half_c0)
    (caller_rvc_true _ (by decide)) 0x16#6 26#5 (dec16_d m65 hb65.bare).2.2.2.2.2.2.2.2.2.2
    (by rw [hs65_reg (by decide), hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_win 176 (by omega) 0x16#6 rfl) (by rw [hs65_reg (by decide), hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55]; exact mk_al 176 (by omega) (by decide) 0x16#6 rfl)
  obtain ⟨s66, hs66_eq⟩ : ∃ s66, s66 = cpuStep s65 i65 := ⟨_, rfl⟩
  rw [← hs66_eq] at hag66
  have hs66_pc : s66.pc = e.base + 194#64 := by rw [hs66_eq, cpuStep_c_ldsp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs65_pc, BitVec.add_assoc]; rfl
  have hs66_s10 : s66.reg 26#5 = e.cpu.reg 26#5 := by
    rw [hs66_eq, cpuStep_c_ldsp, cpuPut_reg_eq _ (by decide), hs65_reg (by decide), hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55, hs65_mem, show ((0x16#6 : BitVec 6) +++ 0#3).zeroExtend 64 = 176#64 from by decide]
    exact hC3_saved.s10
  have hs66_reg {r : Reg} (hr26 : r ≠ 26#5) : s66.reg r = s65.reg r := by rw [hs66_eq, cpuStep_c_ldsp, cpuPut_reg_ne _ hr26]; rfl
  have hs66_mem : s66.mem = sC3.mem := by rw [hs66_eq, cpuStep_c_ldsp, cpuPut_mem]; exact hs65_mem
  -- Step 66: i66 @ 0xc2 (194): c.addi16sp +192
  obtain ⟨m67, hs67, hb67, hag67⟩ := step_rvc_addi16sp hb66 hag66 hplaced hbase8 (hs66_mem ▸ hpostC3.loaded) 194 hs66_pc
    (by decide) (by decide) 0x6129#16 ((img_half 0xc2 (by decide)).trans half_c2)
    (caller_rvc_true _ (by decide)) 0x0c#6 (dec16_c m66 hb66.bare).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s67, hs67_eq⟩ : ∃ s67, s67 = cpuStep s66 i66 := ⟨_, rfl⟩
  rw [← hs67_eq] at hag67
  have hs67_pc : s67.pc = e.base + 196#64 := by rw [hs67_eq, cpuStep_c_addi16sp, cpuPut_pc]; dsimp only [cpuAdvance]; rw [hs66_pc, BitVec.add_assoc]; rfl
  have hs67_sp : s67.reg 2#5 = sp0 := by
    rw [hs67_eq, cpuStep_c_addi16sp, cpuPut_reg_eq _ (by decide), hs66_reg (by decide), hs65_reg (by decide),
        hs64_reg (by decide), hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
        hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hsp55,
        show ((0x0c#6 : BitVec 6) +++ 0#4).signExtend 64 = 192#64 from by decide]
    exact BitVec.sub_add_cancel _ _
  have hs67_reg {r : Reg} (hr2 : r ≠ 2#5) : s67.reg r = s66.reg r := by rw [hs67_eq, cpuStep_c_addi16sp, cpuPut_reg_ne _ hr2]; rfl
  have hs67_mem : s67.mem = sC3.mem := by rw [hs67_eq, cpuStep_c_addi16sp, cpuPut_mem]; exact hs66_mem
  -- Step 67: i67 @ 0xc4 (196): c.jr ra
  have hs67_ra : s67.reg 1#5 = e.cpu.reg 1#5 := by
    rw [hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide), hs63_reg (by decide),
        hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_reg (by decide), hs58_reg (by decide),
        hs57_reg (by decide), hs56_ra]
  have ht2_ret : (s67.reg 1#5).toNat % 2 = 0 := by rw [hs67_ra]; exact hra2
  obtain ⟨mF, hs68, hbF, hagF⟩ := step_rvc_jr_ra hb67 hag67 hplaced hbase8 (hs67_mem ▸ hpostC3.loaded) 196 hs67_pc
    (by decide) (by decide) 0x8082#16 ((img_half 0xc4 (by decide)).trans half_c4)
    (caller_rvc_true _ (by decide)) (dec16_c m67 hb67.bare).2.2.2.2.2.2.2.2.2.2.2.2 ht2_ret
  obtain ⟨sF, hsF_eq⟩ : ∃ sF, sF = cpuStep s67 i67 := ⟨_, rfl⟩
  rw [← hsF_eq] at hagF
  have hsF_pc : sF.pc = e.cpu.reg 1#5 := by rw [hsF_eq, cpuStep_c_jr]; dsimp only; rw [hs67_ra]
  have hsF_reg (r : Reg) : sF.reg r = s67.reg r := by rw [hsF_eq, cpuStep_c_jr]; rfl
  have hsF_mem : sF.mem = sC3.mem := by rw [hsF_eq, cpuStep_c_jr]; exact hs67_mem
  -- Event proofs for epiloguePreEvents & epiloguePostEvents
  have hev44 : mkEvent sIn i44 = { pc := e.base + 144#64, sp := sp1, accesses := [⟨false, addr a.tree + 0#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hpc0, hsp_in, hinv.s2]
  have hev45 : mkEvent s45 i45 = { pc := e.base + 148#64, sp := sp1, accesses := [⟨true, sp1 + 64#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs45_pc, hs45_reg, hsp_in]
  have hev46 : mkEvent s46 i46 = { pc := e.base + 150#64, sp := sp1, accesses := [⟨true, sp1 + 72#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs46_pc, hs46_reg, hs45_reg, hsp_in]
  have hev47 : mkEvent s47 i47 = { pc := e.base + 152#64, sp := sp1, accesses := [⟨true, sp1 + 80#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs47_pc, hs47_reg, hs46_reg, hs45_reg, hsp_in]
  have hev48 : mkEvent s48 i48 = { pc := e.base + 154#64, sp := sp1, accesses := [⟨true, sp1 + 88#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs48_pc, hs48_reg, hs47_reg, hs46_reg, hs45_reg, hsp_in]
  have hev49 : mkEvent s49 i49 = { pc := e.base + 156#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs49_pc, hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg, hsp_in]
  have hev50 : mkEvent s50 i50 = { pc := e.base + 158#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs50_pc, hs50_reg, hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg, hsp_in]
  have hev51 : mkEvent s51 i51 = { pc := e.base + 160#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs51_pc, hs51_reg, hs50_reg, hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg, hsp_in]
  have hev52 : mkEvent s52 i52 = { pc := e.base + 162#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs52_pc, hs52_reg, hs51_reg, hs50_reg, hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg, hsp_in]
  have hev53 : mkEvent s53 i53 = { pc := e.base + 166#64, sp := sp1, accesses := [], target := some (e.base + 208#64) } := by
    simp (discharger := decide) only [mkEvent, instrAccesses, instrTarget, hs53_pc, hs53_reg, hs52_reg, hs51_reg, hs50_reg, hs49_reg, hs48_reg, hs47_reg, hs46_reg, hs45_reg, hsp_in, hs53_ra]
    rw [BitVec.add_assoc, show (162#64 : Addr) + (0x02e#12 : BitVec 12).signExtend 64 = 208#64 from rfl]
    exact congrArg (fun x : Addr => ({ pc := e.base + 166#64, sp := sp1, accesses := [], target := some x } : Event))
      (and_not_one_eq_self _ (pc_mod2_at hplaced hbase8 (by omega) (by decide)))
  have hev54 : mkEvent sC3 i54 = { pc := e.base + 170#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hpostC3.pc, hC3_sp]
  have hev55 : mkEvent s55 i55 = { pc := e.base + 172#64, sp := sp1, accesses := [⟨false, sp1 + 96#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs55_pc, hsp55]
  have hev56 : mkEvent s56 i56 = { pc := e.base + 174#64, sp := sp1, accesses := [⟨false, sp1 + 104#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs56_pc, hs56_reg, hsp55]
  have hev57 : mkEvent s57 i57 = { pc := e.base + 176#64, sp := sp1, accesses := [⟨false, sp1 + 112#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs57_pc, hs57_reg, hs56_reg, hsp55]
  have hev58 : mkEvent s58 i58 = { pc := e.base + 178#64, sp := sp1, accesses := [⟨false, sp1 + 120#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs58_pc, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev59 : mkEvent s59 i59 = { pc := e.base + 180#64, sp := sp1, accesses := [⟨false, sp1 + 128#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs59_pc, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev60 : mkEvent s60 i60 = { pc := e.base + 182#64, sp := sp1, accesses := [⟨false, sp1 + 136#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs60_pc, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev61 : mkEvent s61 i61 = { pc := e.base + 184#64, sp := sp1, accesses := [⟨false, sp1 + 144#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs61_pc, hs61_reg, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev62 : mkEvent s62 i62 = { pc := e.base + 186#64, sp := sp1, accesses := [⟨false, sp1 + 152#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs62_pc, hs62_reg, hs61_reg, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev63 : mkEvent s63 i63 = { pc := e.base + 188#64, sp := sp1, accesses := [⟨false, sp1 + 160#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs63_pc, hs63_reg, hs62_reg, hs61_reg, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev64 : mkEvent s64 i64 = { pc := e.base + 190#64, sp := sp1, accesses := [⟨false, sp1 + 168#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs64_pc, hs64_reg, hs63_reg, hs62_reg, hs61_reg, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev65 : mkEvent s65 i65 = { pc := e.base + 192#64, sp := sp1, accesses := [⟨false, sp1 + 176#64, 8⟩], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs65_pc, hs65_reg, hs64_reg, hs63_reg, hs62_reg, hs61_reg, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev66 : mkEvent s66 i66 = { pc := e.base + 194#64, sp := sp1, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs66_pc, hs66_reg, hs65_reg, hs64_reg, hs63_reg, hs62_reg, hs61_reg, hs60_reg, hs59_reg, hs58_reg, hs57_reg, hs56_reg, hsp55]
  have hev67 : mkEvent s67 i67 = { pc := e.base + 196#64, sp := sp0, accesses := [], target := none } := by
    simp (discharger := decide) [mkEvent, instrAccesses, instrTarget, hs67_pc, hs67_sp]
  have hw_post : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mC3 sC3 mF sF
      (epiloguePostEvents e.base sp0) := by
    have hlast : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) m67 s67 mF sF [mkEvent s67 i67] :=
      SailWalk.last' (by rw [hs67_pc]; exact ne_e1Base_lt hplaced (by decide)) hs68 rfl hsF_eq hagF
    simp only [epiloguePostEvents]
    rw [← hev54, ← hev55, ← hev56, ← hev57, ← hev58, ← hev59, ← hev60, ← hev61, ← hev62, ← hev63, ← hev64, ← hev65, ← hev66, ← hev67]
    refine step_walk_cons' hplaced (off := 170) (by decide) hpostC3.pc hs55 rfl hs55_eq hag55 ?_
    refine step_walk_cons' hplaced (off := 172) (by decide) hs55_pc hs56 rfl hs56_eq hag56 ?_
    refine step_walk_cons' hplaced (off := 174) (by decide) hs56_pc hs57 rfl hs57_eq hag57 ?_
    refine step_walk_cons' hplaced (off := 176) (by decide) hs57_pc hs58 rfl hs58_eq hag58 ?_
    refine step_walk_cons' hplaced (off := 178) (by decide) hs58_pc hs59 rfl hs59_eq hag59 ?_
    refine step_walk_cons' hplaced (off := 180) (by decide) hs59_pc hs60 rfl hs60_eq hag60 ?_
    refine step_walk_cons' hplaced (off := 182) (by decide) hs60_pc hs61 rfl hs61_eq hag61 ?_
    refine step_walk_cons' hplaced (off := 184) (by decide) hs61_pc hs62 rfl hs62_eq hag62 ?_
    refine step_walk_cons' hplaced (off := 186) (by decide) hs62_pc hs63 rfl hs63_eq hag63 ?_
    refine step_walk_cons' hplaced (off := 188) (by decide) hs63_pc hs64 rfl hs64_eq hag64 ?_
    refine step_walk_cons' hplaced (off := 190) (by decide) hs64_pc hs65 rfl hs65_eq hag65 ?_
    refine step_walk_cons' hplaced (off := 192) (by decide) hs65_pc hs66 rfl hs66_eq hag66 ?_
    exact step_walk_cons' hplaced (off := 194) (by decide) hs66_pc hs67 rfl hs67_eq hag67 hlast
  have hw_c3 : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) m54 s54 mF sF
      (evs3 ++ epiloguePostEvents e.base sp0) :=
    SailWalk.callE1 hs54_pc hpostC3.walk hw_post
  have hw_full : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) mIn sIn mF sF
      (epiloguePreEvents e.base sp0 a.tree ++ evs3 ++ epiloguePostEvents e.base sp0) := by
    simp only [epiloguePreEvents, List.cons_append, List.nil_append] at hw_c3 ⊢
    rw [← hev44, ← hev45, ← hev46, ← hev47, ← hev48, ← hev49, ← hev50, ← hev51, ← hev52, ← hev53]
    refine step_walk_cons' hplaced (off := 144) (by decide) hpc0 hs45 rfl hs45_eq hag45 ?_
    refine step_walk_cons' hplaced (off := 148) (by decide) hs45_pc hs46 rfl hs46_eq hag46 ?_
    refine step_walk_cons' hplaced (off := 150) (by decide) hs46_pc hs47 rfl hs47_eq hag47 ?_
    refine step_walk_cons' hplaced (off := 152) (by decide) hs47_pc hs48 rfl hs48_eq hag48 ?_
    refine step_walk_cons' hplaced (off := 154) (by decide) hs48_pc hs49 rfl hs49_eq hag49 ?_
    refine step_walk_cons' hplaced (off := 156) (by decide) hs49_pc hs50 rfl hs50_eq hag50 ?_
    refine step_walk_cons' hplaced (off := 158) (by decide) hs50_pc hs51 rfl hs51_eq hag51 ?_
    refine step_walk_cons' hplaced (off := 160) (by decide) hs51_pc hs52 rfl hs52_eq hag52 ?_
    refine step_walk_cons' hplaced (off := 162) (by decide) hs52_pc hs53 rfl hs53_eq hag53 ?_
    exact step_walk_cons' hplaced (off := 166) (by decide) hs53_pc hs54 rfl hs54_eq hag54 hw_c3
  have h192 : (sp0 - sp1).toNat = 192 := by
    dsimp only [sp1]; rw [show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl]
    have hle : sp0 - BitVec.ofNat 64 192 ≤ sp0 := by simp only [BitVec.le_def]; rw [stack_sub_toNat sp0 192 (by omega)]; omega
    rw [BitVec.toNat_sub_of_le hle, stack_sub_toNat sp0 192 (by omega)]; omega
  have hstk_off (k : Nat) (hk : k + 8 ≤ 192) {w : Bool} (p : Addr)
      (hp : p ∈ DataAccess.addresses ⟨w, sp1 + BitVec.ofNat 64 k, 8⟩) :
      Within (sp0 - 784#64).toNat 784 p := by
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    unfold Within
    dsimp only [sp1]
    rw [BitVec.add_assoc, bv_ofNat_add, hstk784_to,
        show (192#64 : Addr) = BitVec.ofNat 64 192 from rfl, stack_sub_add_toNat sp0 192 (k + j) (by omega) (by omega)]
    omega
  have hc3_props := e1_call_events_props (ra0 := e.base + 170#64) (aTree := a.tree) (aOut := a.out)
    (by omega) hplaced.full.noWrap hpostC3 (fun _ _ => Or.inr (Or.inr (Or.inr trivial)))
    (fun p hlr => by
      rcases hlr with hL | hR
      · exact Or.inl (within_sp1_of_buf32 (by omega) 0 (by omega) p (by simpa only [Nat.add_zero] using hL))
      · exact Or.inl (within_sp1_of_buf32 (by omega) 64 (by omega) p hR))
    (fun p ho => Or.inr ho)
  refine ⟨mF, sF, ssEpi, ?_, hsF_pc, ?_, ?_, hsF_mem ▸ hC3_digest, fun p ho hstk => hsF_mem ▸ hC3_out p ho hstk, ?_, ?_, ?_⟩
  · have h_epi_eq : (epiloguePreEvents e.base (e.cpu.reg 2#5) a.tree ++
        (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (e.cpu.reg 2#5 - 192#64)
          (e.cpu.reg 2#5 - 192#64).toNat ((e.cpu.reg 2#5 - 192#64).toNat + 64) ++
         Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
         Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (e.cpu.reg 2#5 - 192#64)) ++
        epiloguePostEvents e.base (e.cpu.reg 2#5)) =
        epiloguePreEvents e.base sp0 a.tree ++ evs3 ++ epiloguePostEvents e.base sp0 := by
      change epiloguePreEvents e.base sp0 a.tree ++
        (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) sp1 sp1.toNat (sp1.toNat + 64) ++
         Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
         Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) sp1) ++
        epiloguePostEvents e.base sp0 = _
      rw [← hpostC3.evs_eq]
    rw [h_epi_eq]
    simpa only [List.append_assoc] using hw_full
  · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
        hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
        hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hs55_a0]
  · intro r hr_mem
    simp only [lp64dPreservedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsF_reg _ ▸ hs67_sp
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
          hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hs55_reg (by decide), hC3_gp]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
          hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hs55_reg (by decide), hC3_tp]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
          hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hs55_reg (by decide), hC3_s0]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
          hs59_reg (by decide), hs58_reg (by decide), hs57_s1]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
          hs59_reg (by decide), hs58_s2]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide), hs59_s3]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_s4]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_s5]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_s6]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide), hs63_s7]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_s8]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_s9]
    · rw [hsF_reg, hs67_reg (by decide), hs66_s10]
    · rw [hsF_reg, hs67_reg (by decide), hs66_reg (by decide), hs65_reg (by decide), hs64_reg (by decide),
          hs63_reg (by decide), hs62_reg (by decide), hs61_reg (by decide), hs60_reg (by decide),
          hs59_reg (by decide), hs58_reg (by decide), hs57_reg (by decide), hs56_reg (by decide), hs55_reg (by decide), hC3_s11]
  · exact
      { ce := by simpa [hs54_left, hs54_right] using hpostC3.call_entry
        ss_pc := hpostC3.ss_pc
        ss_ra := hpostC3.ss_ra
        ss_sp := hpostC3.ss_sp
        ss_a0 := hpostC3.ss_a0
        ss_a1 := hpostC3.ss_a1
        ss_off := hpostC3.ss_slotOff }
  · have h192_le : (e.cpu.reg 2#5 - sp1).toNat ≤ 784 := by
      change (sp0 - sp1).toNat ≤ 784; rw [h192]; omega
    have h0_le : (e.cpu.reg 2#5 - sp0).toNat ≤ 784 := by
      change (sp0 - sp0).toNat ≤ 784; simp
    have hc3_eq : (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (e.cpu.reg 2#5 - 192#64)
        (e.cpu.reg 2#5 - 192#64).toNat ((e.cpu.reg 2#5 - 192#64).toNat + 64) ++
        Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
        Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (e.cpu.reg 2#5 - 192#64)) = evs3 := by
      change preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) sp1 sp1.toNat (sp1.toNat + 64) ++
        Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
        Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) sp1 = evs3
      exact hpostC3.evs_eq.symm
    intro ev hev
    simp only [List.mem_append, hc3_eq] at hev
    rcases hev with (hpre | hc3) | hpost_ev
    · simp only [epiloguePreEvents, List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨h192_le, ?_, ?_⟩
      all_goals try exact Or.inl rfl
      · intro acc hacc p hp
        simp only [List.mem_singleton] at hacc; subst acc
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        rw [BitVec.add_assoc, BitVec.zero_add, addr_add_nat a.tree j (by have := he.2.1; unfold Fits at this; omega)]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, by unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := he.2.1; unfold Fits at this; omega)]; omega⟩))
      · intro acc hacc p hp; simp only [List.mem_singleton] at hacc; subst acc; exact Or.inl (hstk_off 64 (by omega) p hp)
      · intro acc hacc p hp; simp only [List.mem_singleton] at hacc; subst acc; exact Or.inl (hstk_off 72 (by omega) p hp)
      · intro acc hacc p hp; simp only [List.mem_singleton] at hacc; subst acc; exact Or.inl (hstk_off 80 (by omega) p hp)
      · intro acc hacc p hp; simp only [List.mem_singleton] at hacc; subst acc; exact Or.inl (hstk_off 88 (by omega) p hp)
      · exact fun _ h _ => by cases h
      · exact fun _ h _ => by cases h
      · exact fun _ h _ => by cases h
      · exact fun _ h _ => by cases h
      · exact Or.inr (Or.inl rfl)
      · exact fun _ h _ => by cases h
    · obtain ⟨hb, ht, ha_c⟩ := hc3_props.2 ev hc3
      refine ⟨hb, ?_, ha_c⟩
      rcases ht with ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inr ht)
    · simp only [epiloguePostEvents, List.mem_cons, List.not_mem_nil, or_false] at hpost_ev
      rcases hpost_ev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨by first | exact h192_le | exact h0_le, Or.inl rfl, ?_⟩
      all_goals intro acc hacc p hp
      all_goals simp only [List.mem_singleton, List.not_mem_nil] at hacc
      · subst acc; exact Or.inl (hstk_off 96 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 104 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 112 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 120 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 128 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 136 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 144 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 152 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 160 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 168 (by omega) p hp)
      · subst acc; exact Or.inl (hstk_off 176 (by omega) p hp)
  · have hc3_eq : (preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) (e.cpu.reg 2#5 - 192#64)
        (e.cpu.reg 2#5 - 192#64).toNat ((e.cpu.reg 2#5 - 192#64).toNat + 64) ++
        Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
        Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) (e.cpu.reg 2#5 - 192#64)) = evs3 := by
      change preShaEvents (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) sp1 sp1.toNat (sp1.toNat + 64) ++
        Lantern.RISCV64.lantern_e1_hash2.cryptoEvents (cryptoPermStart e.base (rootShaOffset e)) ssEpi 64 ++
        Lantern.RISCV64.lantern_e1_hash2.epilogueEvents (e.base + 208#64) sp1 = evs3
      exact hpostC3.evs_eq.symm
    simp only [List.length_append, hc3_eq]
    have hpre_l : (epiloguePreEvents e.base (e.cpu.reg 2#5) a.tree).length = 10 := rfl
    have hpost_l : (epiloguePostEvents e.base (e.cpu.reg 2#5)).length = 14 := rfl
    have hc3_l := hc3_props.1
    rw [hpre_l, hpost_l]
    omega

private theorem exec_full {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a) :
    ∃ mF sF ssList ssEpi,
      let evs := fullEvents e.base (e.cpu.reg 2#5) (rootShaOffset e) a.tree (DepositTreeRoot.countAt m a.tree) ssList ssEpi
      SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) e.sail e.cpu mF sF evs ∧
      sF.pc = e.cpu.reg 1#5 ∧
      sF.reg 10#5 = 0#64 ∧
      (∀ r ∈ lp64dPreservedRegs, sF.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)) ∧
      HoldsBytes sF.mem a.out (DepositTreeRoot.depositTreeRootBytes m a) ∧
      (∀ p, ¬Within a.out 32 p → ¬Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → sF.mem p = m p) ∧
      ssList.length = 32 ∧
      (∀ i (hi : i < ssList.length), CallRecord e.base (e.cpu.reg 2#5) (rootShaOffset e) m a i ssList[i]) ∧
      EpiCallRecord e.base (e.cpu.reg 2#5) (rootShaOffset e) m a ssEpi ∧
      (∀ ev ∈ evs,
        (e.cpu.reg 2#5 - ev.sp).toNat ≤ 784 ∧
        (ev.target = none ∨ ev.target = some (e.base + 208#64) ∨ ev.target = some (shaEntry e.base (rootShaOffset e))) ∧
        ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
          Within (e.cpu.reg 2#5 - 784#64).toNat 784 p ∨ Within e.base.toNat (textSize (rootShaOffset e)) p ∨
          (acc.write = false ∧ Within a.tree 1032 p) ∨
          (acc.write = true ∧ Within a.out 32 p)) ∧
      evs.length ≤ 24 + 32 * (36 + 2 * (34 + 2 * (Crypto.RISCV64.callCode 64).length)) +
        (24 + (34 + 2 * (Crypto.RISCV64.callCode 64).length)) := by
  have hf := hr.hfix; have ha := hr.hadm; have he := hr.hentry
  have hstkRam := runEnv_stackRAM hr
  obtain ⟨mP, sP, hbP, hagP, hinvP, hwalkP⟩ := caller_prologue hr
  obtain ⟨mL, sL, ssList, hbL, hagL, hinvL, hlen_ss, hrecL, hevL, hlenL, hwalkL⟩ :=
    caller_loop hr 32 0 rfl hbP hagP hinvP
  obtain ⟨mF, sF, ssEpi, hwalkE, hsF_pc, hsF_a0, hsF_pres, hsF_dig, hsF_out, hrecE, hevE, hlenE⟩ :=
    caller_epilogue hr hbL hagL hinvL
  have hpro_props := prologue_events_props (base := e.base) (sp0 := e.cpu.reg 2#5) (treePtr := a.tree)
    (by omega) he.2.1
  have hwalk := hwalkP mF sF _ (hwalkL mF sF _ hwalkE)
  refine ⟨mF, sF, ssList, ssEpi, ?_, hsF_pc, hsF_a0, hsF_pres, hsF_dig, hsF_out, hlen_ss,
      fun i hi => by simpa using hrecL i hi, hrecE, ?_, ?_⟩
  · simpa only [fullEvents, List.append_assoc] using hwalk
  · intro ev hev
    dsimp only [fullEvents] at hev
    simp only [List.mem_append] at hev
    rcases hev with (((h1 | h2) | h3a) | h3b) | h3c
    · obtain ⟨hb, ht, ha_c⟩ := hpro_props.2 ev h1
      refine ⟨hb, Or.inl ht, ?_⟩
      intro acc hacc p hp
      rcases ha_c acc hacc p hp with hstk | htr
      · exact Or.inl hstk
      · exact Or.inr (Or.inr (Or.inl htr))
    · exact hevL ev h2
    · exact hevE ev (by simp only [List.mem_append]; exact Or.inl (Or.inl h3a))
    · exact hevE ev (by simp only [List.mem_append]; exact Or.inl (Or.inr h3b))
    · exact hevE ev (by simp only [List.mem_append]; exact Or.inr h3c)
  · dsimp only [fullEvents]
    simp only [List.length_append, Nat.add_assoc] at hlenE ⊢
    have hpro_len : (prologueEvents e.base (e.cpu.reg 2#5) a.tree).length = 24 := hpro_props.1
    rw [hpro_len]
    omega

/-! ## Section 7: `machine`, `stepBound`, `equal`, `publicTrace`, and `nonVacuity` -/

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.RISCV64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat :=
  24 + 32 * (36 + 2 * (34 + 2 * (Crypto.RISCV64.callCode 64).length)) +
    (24 + (34 + 2 * (Crypto.RISCV64.callCode 64).length))

private theorem runEnv_of_entry_adm {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args}
    (hentry : spec.entry m a) (hadm : machine.admissible e m a) : RunEnv e m a :=
  ⟨hadm.1, hadm.2, hentry⟩

private theorem ne_callee {base : Addr} (hplaced : CodePlaced base shaOffset) :
    shaEntry base shaOffset ≠ base + 208#64 := by
  have hno := hplaced.full.noWrap
  have hmin := hplaced.link.1
  have hsize : textSize shaOffset = shaOffset + 1344 := rfl
  change base + BitVec.ofNat 64 shaOffset ≠ base + 208#64
  intro h
  have hto := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hto
  unfold e1Offset e1Size at hmin
  rw [show (208#64 : Addr).toNat = 208 from rfl] at hto
  omega

private theorem equal_of_exec {e : Lantern.Proofs.RISCV64.Contract.Env}
    {m : Lantern.Reference.Memory} {a : Args} (hr : RunEnv e m a)
    {fSail : SailMachine} {fCpu : CPU} {evs : List Event}
    (hwalk : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) e.sail e.cpu fSail fCpu evs)
    (hfpc : fCpu.pc = e.cpu.reg 1#5)
    (hfa0 : fCpu.reg 10#5 = 0#64)
    (hfpres : ∀ r ∈ lp64dPreservedRegs, fCpu.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r))
    (hdig : HoldsBytes fCpu.mem a.out (DepositTreeRoot.depositTreeRootBytes m a))
    (hout : ∀ p, ¬Within a.out 32 p → ¬Within (e.cpu.reg 2#5 - 784#64).toNat 784 p → fCpu.mem p = m p)
    (hevs : ∀ ev ∈ evs,
      (e.cpu.reg 2#5 - ev.sp).toNat ≤ 784 ∧
      (ev.target = none ∨ ev.target = some (e.base + 208#64) ∨ ev.target = some (shaEntry e.base (rootShaOffset e))) ∧
      ∀ acc ∈ ev.accesses, ∀ p ∈ acc.addresses,
        Within (e.cpu.reg 2#5 - 784#64).toNat 784 p ∨ Within e.base.toNat (textSize (rootShaOffset e)) p ∨
        (acc.write = false ∧ Within a.tree 1032 p) ∨
        (acc.write = true ∧ Within a.out 32 p))
    (hstp : evs.length ≤ stepBound m a) :
    (∃ f run, machine.exec e f run) ∧
      ∀ f run, machine.exec e f run →
        spec.Guarantees .riscv64 stepBound (machine.stack e) m a run ∧ machine.returned e f := by
  have hplaced : CodePlaced e.base (rootShaOffset e) := by rw [← hr.hfix.2.2.2.2.2.2.1]; exact hr.hadm.placed
  have hbd : e.bound = 784 := hr.hadm.stackBound
  have hsp_lo : 784 ≤ (e.cpu.reg 2#5).toNat := by
    have := runEnv_stackRAM hr; omega
  let f0 : Lantern.Proofs.RISCV64.Contract.Final := ⟨fSail, fCpu⟩
  let run0 := project e fCpu evs
  refine ⟨⟨f0, run0, ⟨evs, by rw [hr.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk, rfl⟩⟩, ?_⟩
  intro f run hexec
  rcases hexec with ⟨evs', hexec', rfl⟩
  have hexec'' : SailWalk e.base (e.base + 208#64) (shaEntry e.base (rootShaOffset e)) e.sail e.cpu f.sail f.cpu evs' := by
    rw [← hr.hfix.2.2.2.2.2.2.2.2.2.2]; exact hexec'
  obtain ⟨_, hcpu, hevs_eq⟩ := SailWalk.unique hexec'' hwalk
  subst hevs_eq
  have hproj : project e f.cpu evs' = run0 := by rw [hcpu]
  rw [hproj]
  dsimp only [run0, project]
  refine ⟨?_, ?_⟩
  · refine
      { result := ⟨by simp [hfa0]; rfl, hdig⟩
        writes := fun p hp => by
          dsimp only [dataBytes] at hp
          rcases List.mem_filter.mp hp with ⟨hp1, hp2⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp2
          rcases List.mem_flatMap.mp hp1 with ⟨acc, hacc_f, hpad⟩
          rcases List.mem_filter.mp hacc_f with ⟨hacc_e, hwr⟩
          simp only [beq_iff_eq] at hwr
          rcases List.mem_flatMap.mp hacc_e with ⟨ev, hev_m, hacc_m⟩
          rcases (hevs ev hev_m).2.2 acc hacc_m p hpad with hstk | himg | ⟨hwf, _⟩ | ⟨_, ho⟩
          · exact absurd ((within_784_iff_stack hsp_lo hbd p).mp hstk) hp2.1
          · exact absurd (by simpa [Lantern.Proofs.RISCV64.Contract.image, hr.hfix.2.1] using himg) hp2.2
          · rw [hwr] at hwf; cases hwf
          · exact Or.inl ho
        reads := fun p hp => by
          dsimp only [dataBytes] at hp
          rcases List.mem_filter.mp hp with ⟨hp1, hp2⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp2
          rcases List.mem_flatMap.mp hp1 with ⟨acc, hacc_f, hpad⟩
          rcases List.mem_filter.mp hacc_f with ⟨hacc_e, _⟩
          rcases List.mem_flatMap.mp hacc_e with ⟨ev, hev_m, hacc_m⟩
          rcases (hevs ev hev_m).2.2 acc hacc_m p hpad with hstk | himg | ⟨_, hr_b⟩ | ⟨_, hw_b⟩
          · exact absurd ((within_784_iff_stack hsp_lo hbd p).mp hstk) hp2.1
          · exact absurd (by simpa [Lantern.Proofs.RISCV64.Contract.image, hr.hfix.2.1] using himg) hp2.2
          · exact Or.inl hr_b
          · exact Or.inr (Or.inl hw_b)
        unchanged := fun p hnw _ hns => hout p hnw (mt (within_784_iff_stack hsp_lo hbd p).mp hns)
        rollback := fun _ p hp => by cases hp
        noFailedEffects := fun _ => rfl
        calls := by
          intro c hc
          dsimp only [calls] at hc
          rcases List.mem_filterMap.mp hc with ⟨ev, hev_m, hce⟩
          rcases (hevs ev hev_m).2.1 with ht | ht | ht
          · rw [ht] at hce; cases hce
          · rw [ht] at hce
            have heq : e.calleeName (e.base + 208#64) = "lantern_e1_hash2" := by
              rw [hr.hfix.2.2.2.1]; simp
            simp only [Option.map_some, Option.some.injEq] at hce
            rw [← hce, heq]; simp [spec]
          · rw [ht] at hce
            have hne := ne_callee hplaced
            have heq : e.calleeName (shaEntry e.base (rootShaOffset e)) = "crypto_sha256" := by
              rw [hr.hfix.2.2.2.1]; simp [hne]
            simp only [Option.map_some, Option.some.injEq] at hce
            rw [← hce, heq]; simp [spec]
        stack := by
          change stackUse e evs' ≤ 784
          dsimp only [stackUse]
          have hfold : ∀ (l : List Event) (init : Nat), init ≤ 784 →
              (∀ ev ∈ l, (e.cpu.reg 2#5 - ev.sp).toNat ≤ 784) →
              (l.map fun ev => (e.cpu.reg 2#5 - ev.sp).toNat).foldl max init ≤ 784 := by
            intro l
            induction l with
            | nil => intro init hi _; exact hi
            | cons hd tl ih =>
              intro init hi hl
              simp only [List.map_cons, List.foldl_cons]
              exact ih (max init (e.cpu.reg 2#5 - hd.sp).toNat)
                (Nat.max_le.mpr ⟨hi, hl hd (List.mem_cons_self ..)⟩)
                (fun ev hev' => hl ev (List.mem_cons_of_mem _ hev'))
          rw [show (2 : Reg) = 2#5 from rfl]
          exact hfold evs' 0 (by omega) (fun ev hev_m => (hevs ev hev_m).1)
        steps := hstp
        effects := rfl }
  · dsimp only [machine, Lantern.Proofs.RISCV64.Contract.machine, Returned]
    rw [hcpu]
    exact ⟨hfpc, hfpres⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a hentry hadm
  change Lantern.Proofs.RISCV64.Contract.Env at e
  have hr := runEnv_of_entry_adm hentry hadm
  obtain ⟨_, _, _, _, hwalk, hfpc, hfa0, hfpres, hdig, hout, _, _, _, hevs, hstp⟩ :=
    exec_full hr
  exact equal_of_exec hr hwalk hfpc hfa0 hfpres hdig hout hevs hstp

private theorem loopRun_public_eq {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hm_tree : ∀ p, Within a.tree 1032 p → m₁ p = m₂ p) (he₁ : Fits a.tree 1032)
    (hcnt_eq : DepositTreeRoot.countAt m₁ a.tree = DepositTreeRoot.countAt m₂ a.tree)
    (k : Nat) (hk : k ≤ 32) :
    DepositTreeRoot.loopRun m₁ a.tree k = DepositTreeRoot.loopRun m₂ a.tree k := by
  induction k with
  | zero => unfold DepositTreeRoot.loopRun; rw [hcnt_eq]
  | succ k' ih =>
    unfold DepositTreeRoot.loopRun
    rw [ih (by omega)]
    unfold DepositTreeRoot.loopStep
    have hbr : bytesAt m₁ (a.tree + 8 + 32 * k') 32 = bytesAt m₂ (a.tree + 8 + 32 * k') 32 := by
      apply bytesAt_congr; intro j hj; apply hm_tree
      unfold Fits at he₁
      unfold Within addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hbr]

private theorem loopEvents_public_eq {base sp0 : Addr} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hm_tree : ∀ p, Within a.tree 1032 p → m₁ p = m₂ p)
    (he₁ : Fits a.tree 1032)
    (hcnt_eq : DepositTreeRoot.countAt m₁ a.tree = DepositTreeRoot.countAt m₂ a.tree)
    (hloop_eq : ∀ k ≤ 32, DepositTreeRoot.loopRun m₁ a.tree k = DepositTreeRoot.loopRun m₂ a.tree k)
    (n h : Nat) (hn : h + n = 32) (ss₁ ss₂ : List (CPU × CPU))
    (hl1 : ss₁.length = n) (hl2 : ss₂.length = n)
    (hr1 : ∀ i (hi : i < ss₁.length), CallRecord base sp0 shaOffset m₁ a (h + i) ss₁[i])
    (hr2 : ∀ i (hi : i < ss₂.length), CallRecord base sp0 shaOffset m₂ a (h + i) ss₂[i]) :
    loopEvents base sp0 shaOffset a.tree (DepositTreeRoot.countAt m₁ a.tree) h ss₁ =
      loopEvents base sp0 shaOffset a.tree (DepositTreeRoot.countAt m₂ a.tree) h ss₂ := by
  induction n generalizing h ss₁ ss₂ with
  | zero =>
    cases ss₁ with
    | nil =>
      cases ss₂ with
      | nil => rfl
      | cons _ _ => simp at hl2
    | cons _ _ => simp at hl1
  | succ n' ih =>
    cases ss₁ with
    | nil => simp at hl1
    | cons p₁ t₁ =>
      cases ss₂ with
      | nil => simp at hl2
      | cons p₂ t₂ =>
        have hr1_0 := hr1 0 (by simp)
        have hr2_0 := hr2 0 (by simp)
        simp only [Nat.add_zero] at hr1_0 hr2_0
        have hl_h := hloop_eq h (by omega)
        have hbr : bytesAt m₁ (a.tree + 8 + 32 * h) 32 = bytesAt m₂ (a.tree + 8 + 32 * h) 32 := by
          apply bytesAt_congr; intro j hj; apply hm_tree
          unfold Fits at he₁; unfold Within addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hpay1_eq : ((if decide ((DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1) then
            bytesAt m₁ (a.tree + 8 + 32 * h) 32 else (DepositTreeRoot.loopRun m₁ a.tree h).1) ++
            (if decide ((DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1) then
              (DepositTreeRoot.loopRun m₁ a.tree h).1 else (DepositTreeRoot.loopRun m₁ a.tree h).2.1)) =
            ((if decide ((DepositTreeRoot.countAt m₂ a.tree >>> h) % 2 = 1) then
              bytesAt m₂ (a.tree + 8 + 32 * h) 32 else (DepositTreeRoot.loopRun m₂ a.tree h).1) ++
            (if decide ((DepositTreeRoot.countAt m₂ a.tree >>> h) % 2 = 1) then
              (DepositTreeRoot.loopRun m₂ a.tree h).1 else (DepositTreeRoot.loopRun m₂ a.tree h).2.1)) := by
          rw [hcnt_eq, hbr, hl_h]
        have hb1_sz : ((if decide ((DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1) then
            bytesAt m₁ (a.tree + 8 + 32 * h) 32 else (DepositTreeRoot.loopRun m₁ a.tree h).1) ++
            (if decide ((DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1) then
              (DepositTreeRoot.loopRun m₁ a.tree h).1 else (DepositTreeRoot.loopRun m₁ a.tree h).2.1)).size = 64 := by
          by_cases hodd : (DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1
          · simp [hodd, ByteArray.size_append, bytesAt_size, (DepositTreeRoot.loopRun_sizes m₁ a.tree h).1]
          · simp [hodd, ByteArray.size_append, (DepositTreeRoot.loopRun_sizes m₁ a.tree h).1,
              (DepositTreeRoot.loopRun_sizes m₁ a.tree h).2]
        have hce1_2 : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
            (toCryptoCPU p₂.1 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
            ((if decide ((DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1) then
              bytesAt m₁ (a.tree + 8 + 32 * h) 32 else (DepositTreeRoot.loopRun m₁ a.tree h).1) ++
            (if decide ((DepositTreeRoot.countAt m₁ a.tree >>> h) % 2 = 1) then
              (DepositTreeRoot.loopRun m₁ a.tree h).1 else (DepositTreeRoot.loopRun m₁ a.tree h).2.1)) := by
          rw [hpay1_eq]; exact hr2_0.ce1
        have hcrypt1 := cryptoEvents_congr_of_call hb1_sz hb1_sz hr1_0.ce1 hce1_2
          hr1_0.ss1_pc hr2_0.ss1_pc hr1_0.ss1_ra hr2_0.ss1_ra hr1_0.ss1_sp hr2_0.ss1_sp
          hr1_0.ss1_a0 hr2_0.ss1_a0 hr1_0.ss1_a1 hr2_0.ss1_a1 hr1_0.ss1_off hr2_0.ss1_off
        have hpay2_eq : ((DepositTreeRoot.loopRun m₁ a.tree h).2.1 ++ (DepositTreeRoot.loopRun m₁ a.tree h).2.1) =
            ((DepositTreeRoot.loopRun m₂ a.tree h).2.1 ++ (DepositTreeRoot.loopRun m₂ a.tree h).2.1) := by
          rw [hl_h]
        have hb2_sz : ((DepositTreeRoot.loopRun m₁ a.tree h).2.1 ++ (DepositTreeRoot.loopRun m₁ a.tree h).2.1).size = 64 := by
          rw [ByteArray.size_append, (DepositTreeRoot.loopRun_sizes m₁ a.tree h).2]
        have hce2_2 : Crypto.RISCV64.CallEntry (shaEntry base shaOffset)
            (toCryptoCPU p₂.2 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart base shaOffset)))
            ((DepositTreeRoot.loopRun m₁ a.tree h).2.1 ++ (DepositTreeRoot.loopRun m₁ a.tree h).2.1) := by
          rw [hpay2_eq]; exact hr2_0.ce2
        have hcrypt2 := cryptoEvents_congr_of_call hb2_sz hb2_sz hr1_0.ce2 hce2_2
          hr1_0.ss2_pc hr2_0.ss2_pc hr1_0.ss2_ra hr2_0.ss2_ra hr1_0.ss2_sp hr2_0.ss2_sp
          hr1_0.ss2_a0 hr2_0.ss2_a0 hr1_0.ss2_a1 hr2_0.ss2_a1 hr1_0.ss2_off hr2_0.ss2_off
        have htl := ih (h + 1) (by omega) t₁ t₂ (by simp at hl1; omega) (by simp at hl2; omega)
          (fun i hi => by
            have hr := hr1 (i + 1) (by simp at hi ⊢; omega)
            rw [show h + (i + 1) = h + 1 + i by omega] at hr
            exact hr)
          (fun i hi => by
            have hr := hr2 (i + 1) (by simp at hi ⊢; omega)
            rw [show h + (i + 1) = h + 1 + i by omega] at hr
            exact hr)
        dsimp only [List.getElem_cons_zero] at hcrypt1 hcrypt2
        dsimp only [loopEvents]
        rw [htl, hcnt_eq, hcrypt1, hcrypt2]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hentry1 hentry2 hadm1 hadm2 hpub hnonsec hexec1 hexec2
  change Lantern.Proofs.RISCV64.Contract.Env at e₁ e₂
  have hr1 := runEnv_of_entry_adm hentry1 hadm1
  have hr2 := runEnv_of_entry_adm hentry2 hadm2
  obtain ⟨_, _, ssList1, ssEpi1, hwalk1', _, _, _, _, _, hlen1, hrecL1, hrecE1, _, _⟩ := exec_full hr1
  obtain ⟨_, _, ssList2, ssEpi2, hwalk2', _, _, _, _, _, hlen2, hrecL2, hrecE2, _, _⟩ := exec_full hr2
  rcases hexec1 with ⟨evs1, hwalk1, rfl⟩
  rcases hexec2 with ⟨evs2, hwalk2, rfl⟩
  have hwalk1a : SailWalk e₁.base (e₁.base + 208#64) (shaEntry e₁.base (rootShaOffset e₁)) e₁.sail e₁.cpu f₁.sail f₁.cpu evs1 := by
    rw [← hr1.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk1
  have hwalk2a : SailWalk e₂.base (e₂.base + 208#64) (shaEntry e₂.base (rootShaOffset e₂)) e₂.sail e₂.cpu f₂.sail f₂.cpu evs2 := by
    rw [← hr2.hfix.2.2.2.2.2.2.2.2.2.2]; exact hwalk2
  obtain ⟨_, _, hevs1⟩ := SailWalk.unique hwalk1a hwalk1'
  obtain ⟨_, _, hevs2⟩ := SailWalk.unique hwalk2a hwalk2'
  subst hevs1; subst hevs2
  have hbase_eq : e₁.base = e₂.base := hpub.1
  have hoff_eq : rootShaOffset e₁ = rootShaOffset e₂ := congrArg (· - shaImageSize) hpub.2.1
  have hsp_eq : e₁.cpu.reg 2#5 = e₂.cpu.reg 2#5 := hpub.2.2.2.2.2.2.1
  have hm_tree : ∀ p, Within a.tree 1032 p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun h => h)
  have hcnt_eq : DepositTreeRoot.countAt m₁ a.tree = DepositTreeRoot.countAt m₂ a.tree := by
    unfold DepositTreeRoot.countAt
    exact readLE_congr m₁ m₂ a.tree 8 0 fun j hj => by
      apply hm_tree; have hfit := hentry1.2.1; unfold Fits at hfit
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hloop_eq : ∀ k ≤ 32, DepositTreeRoot.loopRun m₁ a.tree k = DepositTreeRoot.loopRun m₂ a.tree k :=
    loopRun_public_eq hm_tree hentry1.2.1 hcnt_eq
  have hloop_evs : loopEvents e₁.base (e₁.cpu.reg 2#5) (rootShaOffset e₁) a.tree (DepositTreeRoot.countAt m₁ a.tree) 0 ssList1 =
      loopEvents e₂.base (e₂.cpu.reg 2#5) (rootShaOffset e₂) a.tree (DepositTreeRoot.countAt m₂ a.tree) 0 ssList2 := by
    rw [← hbase_eq, ← hsp_eq, ← hoff_eq]
    have hrecL1' : ∀ i (hi : i < ssList1.length), CallRecord e₁.base (e₁.cpu.reg 2#5) (rootShaOffset e₁) m₁ a (0 + i) ssList1[i] :=
      fun i hi => by simpa using hrecL1 i hi
    have hrecL2' : ∀ i (hi : i < ssList2.length), CallRecord e₁.base (e₁.cpu.reg 2#5) (rootShaOffset e₁) m₂ a (0 + i) ssList2[i] := by
      intro i hi; rw [hbase_eq, hsp_eq, hoff_eq]; simpa using hrecL2 i hi
    exact loopEvents_public_eq hm_tree hentry1.2.1 hcnt_eq hloop_eq 32 0 rfl ssList1 ssList2 hlen1 hlen2
      hrecL1' hrecL2'
  have hepi_pay_eq : ((DepositTreeRoot.loopRun m₁ a.tree 32).1 ++ DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m₁ a.tree)) =
      ((DepositTreeRoot.loopRun m₂ a.tree 32).1 ++ DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m₂ a.tree)) := by
    rw [hloop_eq 32 (by omega), hcnt_eq]
  have hb3_sz : ((DepositTreeRoot.loopRun m₁ a.tree 32).1 ++ DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m₁ a.tree)).size = 64 := by
    rw [ByteArray.size_append, (DepositTreeRoot.loopRun_sizes m₁ a.tree 32).1, DepositTreeRoot.u64WordBytes_size]
  have hce3_2 : Crypto.RISCV64.CallEntry (shaEntry e₁.base (rootShaOffset e₁))
      (toCryptoCPU ssEpi2 (Lantern.RISCV64.lantern_e1_hash2.shaPerm (cryptoPermStart e₁.base (rootShaOffset e₁))))
      ((DepositTreeRoot.loopRun m₁ a.tree 32).1 ++ DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m₁ a.tree)) := by
    rw [hepi_pay_eq, hbase_eq, hoff_eq]; exact hrecE2.ce
  have hcrypt3 := cryptoEvents_congr_of_call hb3_sz hb3_sz hrecE1.ce hce3_2
    hrecE1.ss_pc (by rw [hbase_eq, hoff_eq]; exact hrecE2.ss_pc)
    hrecE1.ss_ra (by rw [hbase_eq]; exact hrecE2.ss_ra)
    hrecE1.ss_sp (by rw [hsp_eq]; exact hrecE2.ss_sp)
    hrecE1.ss_a0 (by rw [hsp_eq]; exact hrecE2.ss_a0)
    hrecE1.ss_a1 hrecE2.ss_a1 hrecE1.ss_off hrecE2.ss_off
  have hevs_eq : fullEvents e₁.base (e₁.cpu.reg 2#5) (rootShaOffset e₁) a.tree (DepositTreeRoot.countAt m₁ a.tree) ssList1 ssEpi1 =
      fullEvents e₂.base (e₂.cpu.reg 2#5) (rootShaOffset e₂) a.tree (DepositTreeRoot.countAt m₂ a.tree) ssList2 ssEpi2 := by
    dsimp only [fullEvents]
    rw [hloop_evs, ← hbase_eq, ← hsp_eq, ← hoff_eq, hcrypt3]
  have hpred : ∀ q : Addr,
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₁ q)) =
      (!decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) &&
       !decide (Lantern.Proofs.RISCV64.Contract.image e₂ q)) := by
    intro q
    have hst : Lantern.Proofs.RISCV64.Contract.stack e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.stack e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.stack
      rw [show (2 : Reg) = 2#5 from rfl, hpub.2.2.2.1, hsp_eq]
    have him : Lantern.Proofs.RISCV64.Contract.image e₁ q ↔
        Lantern.Proofs.RISCV64.Contract.image e₂ q := by
      unfold Lantern.Proofs.RISCV64.Contract.image
      rw [hbase_eq, hpub.2.1]
    have hs_dec : decide (Lantern.Proofs.RISCV64.Contract.stack e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.stack e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.stack e₁ q
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hi_dec : decide (Lantern.Proofs.RISCV64.Contract.image e₁ q) =
        decide (Lantern.Proofs.RISCV64.Contract.image e₂ q) := by
      by_cases h : Lantern.Proofs.RISCV64.Contract.image e₁ q
      · simp [h, him.mp h]
      · simp [h, mt him.mpr h]
    rw [hs_dec, hi_dec]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp only [project, dataBytes]; rw [hevs_eq]; congr 1; funext q; exact hpred q
  · dsimp only [project, dataBytes]; rw [hevs_eq]; congr 1; funext q; exact hpred q
  · dsimp only [project, calls]; rw [hevs_eq, hr1.hfix.2.2.2.1, hr2.hfix.2.2.2.1, hbase_eq, hoff_eq]
  · dsimp only [project]; rw [hevs_eq]

/-! ## Non-Vacuity Witness -/

private def fillZeros (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    Nat → Std.ExtHashMap Nat (BitVec 8)
  | 0 => acc
  | n + 1 => (fillZeros acc base n).insert (base + n) 0#8

private theorem fillZeros_get? (acc : Std.ExtHashMap Nat (BitVec 8)) (base n k : Nat)
    (hk : base ≤ k ∧ k < base + n) :
    (fillZeros acc base n).get? k = some 0#8 := by
  induction n with
  | zero => omega
  | succ n' ih =>
    simp only [fillZeros, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases heq : base + n' = k
    · simp [heq]
    · simp [heq]; exact ih (by omega)

private def fillBytes (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) :
    List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | [] => acc
  | b :: rest => (fillBytes acc (base + 1) rest).insert base b

private theorem fillBytes_get?_hit (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length) :
    (fillBytes acc base bs).get? (base + i) = some (bs[i]'hi) := by
  induction bs generalizing base i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => simp [fillBytes, Std.ExtHashMap.get?_eq_getElem?]
    | succ i' =>
      simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      have hne : ¬(base = base + (i' + 1)) := by omega
      simp only [beq_iff_eq, hne, ↓reduceIte]
      have hlen : i' < rest.length := by simp at hi; omega
      have ih' := ih (base + 1) i' hlen
      rw [show base + 1 + i' = base + (i' + 1) by omega] at ih'
      simpa [Std.ExtHashMap.get?_eq_getElem?] using ih'

private theorem fillBytes_get?_miss (acc : Std.ExtHashMap Nat (BitVec 8)) (base : Nat)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < base ∨ base + bs.length ≤ k) :
    (fillBytes acc base bs).get? k = acc.get? k := by
  induction bs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [fillBytes, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    have hne : ¬(base = k) := by simp at hk; omega
    simp only [beq_iff_eq, hne, ↓reduceIte]
    have hk' : k < base + 1 ∨ base + 1 + rest.length ≤ k := by simp at hk; omega
    simpa [Std.ExtHashMap.get?_eq_getElem?] using ih (base + 1) hk'

private theorem list_getElem!_eq_loc (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) :
    l[i]! = l[i]'hi := by
  simp [getElem!_pos l i hi]

private def nvBase : Addr := 0x80000000#64
private def nvSp : Addr := 0x90000000#64
private def nvRa : Addr := 0x80200000#64
private def nvArgs : Args := ⟨0x81000000, 0x82000000⟩

-- Mainnet's verified linked SHA displacement serves as an admissible witness.
private def nvShaOffset : Nat := 801888
private def nvFront : List (BitVec 8) := frontBytes nvShaOffset
private def nvSha : List (BitVec 8) := Crypto.RISCV64.image.toList.map UInt8.toBitVec

private theorem nvFront_size : nvFront.length = 320 := frontBytes_length nvShaOffset

private theorem nvSha_size : nvSha.length = 1344 := by
  simp only [nvSha, List.length_map, Array.length_toList]
  decide

private theorem nvSha_byte {i : Nat} (hi : i < shaImageSize) :
    nvSha[i]! = Crypto.RISCV64.image[i]!.toBitVec := by
  have hlen : i < nvSha.length := by rw [nvSha_size]; exact hi
  have hsz : i < Crypto.RISCV64.image.size := by
    have he : Crypto.RISCV64.image.size = shaImageSize := by decide
    rwa [he]
  rw [getElem!_pos nvSha i hlen, getElem!_pos Crypto.RISCV64.image i hsz]
  simp [nvSha]

private def nvMem : Lantern.Reference.Memory := fun p =>
  if 0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 320 then
    nvFront[p.toNat - 0x80000000]!
  else if 0x80000000 + nvShaOffset ≤ p.toNat ∧
          p.toNat < 0x80000000 + nvShaOffset + shaImageSize then
    nvSha[p.toNat - (0x80000000 + nvShaOffset)]!
  else 0#8

private def nvSailMem : Std.ExtHashMap Nat (BitVec 8) :=
  let allRam := fillZeros ∅ 0x80000000 0x80000000
  let front := fillBytes allRam 0x80000000 nvFront
  fillBytes front (0x80000000 + nvShaOffset) nvSha

private def nvCpu : CPU :=
  { pc := nvBase
    regs := fun r =>
      if r = 1#5 then nvRa
      else if r = 2#5 then nvSp
      else if r = 10#5 then BitVec.ofNat 64 nvArgs.tree
      else if r = 11#5 then BitVec.ofNat 64 nvArgs.out
      else 0#64
    mem := nvMem }

private def nvSail : SailMachine :=
  scalarStateInit nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_board : ScalarBoard nvSail :=
  scalarStateInit_board nvCpu.pc nvCpu.reg nvSailMem

private theorem nvSail_view : StateAgrees ramWindowPred nvSail nvCpu := by
  refine ⟨scalarStateInit_regsAgree nvCpu nvSailMem, ?_⟩
  intro p hp
  rw [ramWindowPred, decide_eq_true_eq] at hp
  change nvSailMem.get? p.toNat = some (nvMem p)
  dsimp only [nvSailMem]
  let b := 0x80000000
  let c := b + nvShaOffset
  have hnc : b + 320 ≤ c := by decide
  let z := fillZeros ∅ b 0x80000000
  change (fillBytes (fillBytes z b nvFront) c nvSha).get? p.toNat = _
  by_cases hfront : b ≤ p.toNat ∧ p.toNat < b + 320
  · have hmiss := fillBytes_get?_miss (fillBytes z b nvFront) c nvSha p.toNat (Or.inl (by omega))
    have hlen : p.toNat - b < nvFront.length := by rw [nvFront_size]; omega
    have hhit := fillBytes_get?_hit z b nvFront (p.toNat - b) hlen
    rw [show b + (p.toNat - b) = p.toNat by omega] at hhit
    rw [hmiss, hhit]
    unfold nvMem
    rw [ite_eq_left hfront, list_getElem!_eq_loc _ _ hlen]
  · by_cases hsha : c ≤ p.toNat ∧ p.toNat < c + shaImageSize
    · have hlen : p.toNat - c < nvSha.length := by
        rw [nvSha_size]
        unfold shaImageSize at hsha
        omega
      have hhit := fillBytes_get?_hit (fillBytes z b nvFront) c nvSha (p.toNat - c) hlen
      rw [show c + (p.toNat - c) = p.toNat by omega] at hhit
      rw [hhit]
      unfold nvMem
      rw [ite_eq_right hfront, ite_eq_left hsha, list_getElem!_eq_loc _ _ hlen]
    · rw [fillBytes_get?_miss _ c nvSha p.toNat (by rw [nvSha_size]; unfold shaImageSize at hsha; omega)]
      rw [fillBytes_get?_miss _ b nvFront p.toNat (by rw [nvFront_size]; omega)]
      unfold z b
      rw [fillZeros_get? ∅ 0x80000000 0x80000000 p.toNat ⟨hp.1, by have := hp.2; omega⟩]
      unfold nvMem
      rw [ite_eq_right hfront, ite_eq_right hsha]

private theorem nvMem_codeLoaded : CodeLoaded nvBase nvShaOffset nvMem := by
  have haddr (i : Nat) (hi : i < textSize nvShaOffset) :
      (nvBase + BitVec.ofNat 64 i).toNat = 0x80000000 + i := by
    unfold textSize nvShaOffset shaImageSize at hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show nvBase.toNat = 0x80000000 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro i hi
    change i < 320 at hi
    unfold nvMem
    rw [haddr i (by unfold textSize nvShaOffset shaImageSize; omega),
      ite_eq_left (show 0x80000000 ≤ 0x80000000 + i ∧ 0x80000000 + i < 0x80000000 + 320 from by omega)]
    rw [Nat.add_sub_cancel_left]
    rfl
  · intro i hi
    unfold nvMem
    rw [haddr (nvShaOffset + i) (by unfold textSize; omega)]
    unfold nvShaOffset shaImageSize at *
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show 0x80000000 + (801888 + i) - (0x80000000 + 801888) = i by omega]
    exact nvSha_byte hi

private def nvEnv : Lantern.Proofs.RISCV64.Contract.Env :=
  { sail := nvSail
    cpu := nvCpu
    base := nvBase
    entryOffset := 0
    textBytes := textSize nvShaOffset
    bound := 784
    calleeName := fun a =>
      if a == nvBase + 208#64 then "lantern_e1_hash2"
      else if a == shaEntry nvBase nvShaOffset then "crypto_sha256"
      else ""
    board := ScalarBoard nvSail
    view := StateAgrees ramWindowPred nvSail nvCpu
    placed := CodePlaced nvBase nvShaOffset
    imageRead := CodeLoaded nvBase nvShaOffset nvCpu.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk nvBase (nvBase + 208#64) (shaEntry nvBase nvShaOffset) }

private theorem nvEnv_fix : fixEnv nvEnv :=
  ⟨rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvEntry : spec.entry nvMem nvArgs := by
  unfold spec entry nvArgs
  dsimp only
  refine ⟨by decide, by unfold Fits; omega, by decide, by unfold Fits; omega, ?_⟩
  unfold Apart; omega

private theorem nvAdm : machine.admissible nvEnv nvMem nvArgs := by
  refine ⟨nvEnv_fix, ?_⟩
  have hplaced : CodePlaced nvBase nvShaOffset :=
    ⟨⟨by decide, by decide⟩, by unfold linkable; decide⟩
  refine
    { board := nvSail_board
      view := nvSail_view
      placed := hplaced
      imageRead := nvMem_codeLoaded
      memory := fun _ => rfl
      pc := rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi2 : i = 0 ∨ i = 1 := by
          change i < [nvArgs.tree, nvArgs.out].length at hi
          simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi2 with rfl | rfl <;> rfl
      argFit := fun x hx => by
        simp only [argsList, nvArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      spAligned := by decide
      stackBound := rfl
      stackRAM := by decide
      raEven := by decide
      stackApart := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 803232 := rfl
        have hbd : nvEnv.bound = 784 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        refine ⟨?_, ?_, ?_⟩
        · unfold image Within; rw [hb_nat, htb]; omega
        · unfold spec readable nvArgs Within; simp only; omega
        · unfold spec writable nvArgs Within; simp only; omega
      dataApart := fun p hp => by
        have hb_nat : nvEnv.base.toNat = 0x80000000 := rfl
        have htb : nvEnv.textBytes = 803232 := rfl
        unfold spec writable nvArgs Within at hp
        simp only at hp
        unfold image Within; rw [hb_nat, htb]; omega
      stackPerm := fun p hp => by
        have hsp_nat : (nvEnv.cpu.reg 2).toNat = 0x90000000 := rfl
        have hbd : nvEnv.bound = 784 := rfl
        unfold stack at hp
        rw [hbd, hsp_nat] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩
      readPerm := fun p hp => by
        unfold spec readable nvArgs Within at hp
        dsimp only [nvArgs] at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact hcw
      writePerm := fun p hp => by
        unfold spec writable nvArgs Within at hp
        simp only at hp
        have hw : RAMWindow p 1 := ⟨by omega, by omega⟩
        have hcw : ramWindowPred p 1 = true := by rw [ramWindowPred, decide_eq_true_eq]; exact hw
        exact ⟨hcw, hcw⟩ }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨nvEnv, nvMem, nvArgs, nvEntry, nvAdm⟩


end Lantern.RISCV64.lantern_deposit_tree_root

