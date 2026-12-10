import LanternReference.ComputeForkVersion
import LanternModels.ARM64.lantern_compute_fork_versionImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
Formal verification of `lantern_compute_fork_version` on ARM64
(`Armv8.0-A`, AAPCS64), covering all 8 consensus forks (`phase0`..`gloas`)
across both `mainnet` and `minimal` presets.
-/
namespace Lantern.Proofs.ARM64.lantern_compute_fork_version

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_compute_fork_version
open Lantern.Reference
open Lantern.Reference.ComputeForkVersion
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeForkVersion.spec
abbrev argsList := Lantern.Reference.ComputeForkVersion.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 49

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

/-! ### Decoded AArch64 Instructions & Variants -/

-- +0x00: ldr x3, [x0]
private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
-- +0x04: mov x4, #(16 * k)
private def i1 (k : Nat) : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 4#5) (BitVec.ofNat 16 (16 * k)) 0
-- +0x08: cbz x4, +0x1c (-> +0x24)
private def i2 : Arm64.Instr := .cbz .W64 false (.gpr 4#5) 0x1c#64
-- +0x0c: ldr x5, [x1, x4]
private def i3 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 1#5) (.gpr 4#5) .UXTX 0)
-- +0x10: cmp x3, x5 (subs xzr, x3, x5)
private def i4 : Arm64.Instr := .addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 5#5) .LSL 0
-- +0x14: b.hs +0xc (-> +0x20)
private def i5 : Arm64.Instr := .bCond .CS 0xc#64
-- +0x18: sub x4, x4, #16
private def i6 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 4#5) (.gpr 4#5) 16#12 false
-- +0x1c: b -0x14 (-> +0x08)
private def i7 : Arm64.Instr := .b 0xffffffffffffffec#64
-- +0x20: sub x4, x4, #8
private def i8 : Arm64.Instr := .addSubImm .W64 .SUB (.gpr 4#5) (.gpr 4#5) 8#12 false
-- +0x24: ldr w5, [x1, x4]
private def i9 : Arm64.Instr := .ldr .W32 .W32 false (.gpr 5#5) (.RegOffset (.gpr 1#5) (.gpr 4#5) .UXTX 0)
-- +0x28: str w5, [x2]
private def i10 : Arm64.Instr := .str .W32 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
-- +0x2c: mov x0, #0
private def i11 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
-- +0x30: ret
private def i12 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : Arm64.decode words0[0] = some i0 := by decide
private theorem dec2 : Arm64.decode words0[2] = some i2 := by decide
private theorem dec3 : Arm64.decode words0[3] = some i3 := by decide
private theorem dec4 : Arm64.decode words0[4] = some i4 := by decide
private theorem dec5 : Arm64.decode words0[5] = some i5 := by decide
private theorem dec6 : Arm64.decode words0[6] = some i6 := by decide
private theorem dec7 : Arm64.decode words0[7] = some i7 := by decide
private theorem dec8 : Arm64.decode words0[8] = some i8 := by decide
private theorem dec9 : Arm64.decode words0[9] = some i9 := by decide
private theorem dec10 : Arm64.decode words0[10] = some i10 := by decide
private theorem dec11 : Arm64.decode words0[11] = some i11 := by decide
private theorem dec12 : Arm64.decode words0[12] = some i12 := by decide

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, some .phase0, _⟩ => words0
  | ⟨none, .mainnet, some .altair, _⟩ => words1
  | ⟨none, .mainnet, some .bellatrix, _⟩ => words2
  | ⟨none, .mainnet, some .capella, _⟩ => words3
  | ⟨none, .mainnet, some .deneb, _⟩ => words4
  | ⟨none, .mainnet, some .electra, _⟩ => words5
  | ⟨none, .mainnet, some .fulu, _⟩ => words6
  | ⟨none, .mainnet, some .gloas, _⟩ => words7
  | ⟨none, .minimal, some .phase0, _⟩ => words0
  | ⟨none, .minimal, some .altair, _⟩ => words1
  | ⟨none, .minimal, some .bellatrix, _⟩ => words2
  | ⟨none, .minimal, some .capella, _⟩ => words3
  | ⟨none, .minimal, some .deneb, _⟩ => words4
  | ⟨none, .minimal, some .electra, _⟩ => words5
  | ⟨none, .minimal, some .fulu, _⟩ => words6
  | ⟨none, .minimal, some .gloas, _⟩ => words7
  | _ => words0

def forkWords : Lantern.Models.Fork → Array (BitVec 32)
  | .phase0 => words0
  | .altair => words1
  | .bellatrix => words2
  | .capella => words3
  | .deneb => words4
  | .electra => words5
  | .fulu => words6
  | .gloas => words7

def HasImage (e : Env) (v : Variant) : Prop :=
  let ws := variantWords v
  e.prog = Arm64.Program.ofWords e.base ws.toList ∧
  e.textBytes = 4 * ws.size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Lantern.Models.Preset) (fk : Lantern.Models.Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private theorem variantWords_eq_forkWords {v : Variant} (hv : v ∈ variants)
    (fk : Lantern.Models.Fork) (hfk : v.fork = some fk) : variantWords v = forkWords fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases hfk <;> rfl

private theorem forkWords_size (fk : Lantern.Models.Fork) : (forkWords fk).size = 13 := by
  cases fk <;> decide

private theorem dec_forkWords_1 (fk : Lantern.Models.Fork) :
    Arm64.decode ((forkWords fk)[1]'(by rw [forkWords_size]; decide)) = some (i1 fk.number) := by
  cases fk <;> decide

private theorem forkWords_eq_words0 (fk : Lantern.Models.Fork) (idx : Nat)
    (h1 : idx ≠ 1) (h2 : idx < 13) :
    (forkWords fk)[idx]'(by rw [forkWords_size]; exact h2) =
      words0[idx]'(by rw [show words0.size = 13 from by decide]; exact h2) := by
  have hcases : idx = 0 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
      idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 := by omega
  cases fk <;> (rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

/-! ### Bitvector, Memory & Permission Helpers -/

private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem canWrite4_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 4 = true := by
  apply allPerm_of_forall 4
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem canRead8_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 8)
    (hperm : ∀ p, Within a 8 p → m.canRead p 1 = true) :
    m.canRead (addr a) 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  apply hperm
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem canRead4_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 4)
    (hperm : ∀ p, Within a 4 p → m.canRead p 1 = true) :
    m.canRead (addr a) 4 = true := by
  apply canRead4_of_canRead1
  intro j hj
  apply hperm
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem canWrite4_of_perm {m : Arm64.Memory} {a : Nat} (hfit : Fits a 4)
    (hperm : ∀ p, Within a 4 p → m.canRead p 1 = true ∧ m.canWrite p 1 = true) :
    m.canWrite (addr a) 4 = true := by
  apply canWrite4_of_canWrite1
  intro j hj
  refine (hperm _ ?_).2
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  unfold Within at ⊢; unfold Fits at hfit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addWithCarry64_sub_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  unfold AddWithCarry64
  dsimp only
  change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).msb = decide (y.toNat ≤ x.toNat)
  have hx := x.isLt
  have hy := y.isLt
  have hnoty : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  have hy65 : ((~~~y).setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_setWidth, hnoty]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~y).setWidth 65 + x.setWidth 65).toNat = 2 ^ 64 - 1 - y.toNat + x.toNat := by
    rw [BitVec.toNat_add, hy65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).toNat = 2 ^ 64 + x.toNat - y.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.msb_eq_decide, husum]
  by_cases h : y.toNat ≤ x.toNat
  · have hge : 2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat := by omega
    simp [h, hge]
  · have hlt : ¬(2 ^ 64 ≤ 2 ^ 64 + x.toNat - y.toNat) := by omega
    simp [h, hlt]

private theorem read8_write32_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 4)
    (v : BitVec 32) (j : Nat) (hj : j < 4) :
    (m.write32 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hAddr : ∀ k : Nat, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hInj : ∀ k < 4, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [hAddr k] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
    omega
  simp only [Arm64.Memory.write32]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      show addr (base + 0) = addr base + 0#64 by simp, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr (base + 1) = addr base + 1#64 by exact (hAddr 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (hAddr 2).symm, read8_write8_eq]
  · rw [show addr (base + 3) = addr base + 3#64 by exact (hAddr 3).symm, read8_write8_eq]

private theorem extractLsb_read32 (mem : Arm64.Memory) (src : Nat) (hfit : Fits src 4)
    (j : Nat) (hj : j < 4) :
    (mem.read32 (addr src)).extractLsb' (8 * j) 8 = mem.read8 (addr (src + j)) := by
  have hAddr : ∀ k < 4, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k hk =>
    addr_add_nat src k (by unfold Fits at hfit; omega)
  simp only [Arm64.Memory.read32]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hAddr 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hAddr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hAddr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hAddr 3 (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simp [hb]
  · simp [hb, show ¬(8 + b < 8) by omega]
  · simp [hb, show ¬(16 + b < 8) by omega, show ¬(16 + b - 8 < 8) by omega,
      show 16 + b - 8 - 8 = b by omega]
  · simp [hb, show ¬(24 + b < 8) by omega, show ¬(24 + b - 8 < 8) by omega,
      show ¬(24 + b - 8 - 8 < 8) by omega, show 24 + b - 8 - 8 - 8 = b by omega]

private theorem write32_read32_holdsVersion (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (src out : Nat)
    (hfit_s : Fits src 4) (hfit_o : Fits out 4) :
    HoldsVersion (fun p => (mem.write32 (addr out) (mem.read32 (addr src))).read8 p)
      out (versionAt m src) := by
  intro i
  unfold versionAt Lantern.Reference.byteAt
  simp only [Vector.getElem_ofFn, Fin.getElem_fin]
  congr 1
  rw [read8_write32_byte mem out hfit_o _ i.val i.isLt, extractLsb_read32 mem src hfit_s i.val i.isLt, hm]

private theorem read8_write32_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 4)
    (v : BitVec 32) (p : BitVec 64) (hOut : ¬Within base 4 p) :
    (m.write32 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 4, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hOut
    rw [heq, addr_add_nat base j (by unfold Fits at hFits; omega)]
    unfold Within at ⊢; unfold Fits at hFits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Arm64.Memory.write32]
  rw [read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (hNe 0 (by omega))]

private theorem codeLoaded_write32 {e : Contract.Env} {fk : Lantern.Models.Fork}
    {mem : Arm64.Memory} {out : Nat} (hfit_o : Fits out 4) (v : BitVec 32)
    (hprog : e.prog = Arm64.Program.ofWords e.base (forkWords fk).toList)
    (htb : e.textBytes = 52)
    (hapart : ∀ p, Within out 4 p → ¬Contract.image e p)
    (hload : e.prog.CodeLoaded mem) :
    e.prog.CodeLoaded (mem.write32 (addr out) v) := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨halign, hfit, hcells⟩ := hload
  refine ⟨halign, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hperm, hlazy⟩ := hcells i hi
  have hlen : e.prog.code.length = 52 := by
    rw [hprog]; simpa [Array.length_toList, forkWords_size] using
      ofWords_code_length e.base (forkWords fk).toList
  rw [hlen] at hi
  have hbase : e.prog.base = e.base := by rw [hprog]; rfl
  have hOut : ¬Within out 4 (e.prog.base + BitVec.ofNat 64 i) := fun hw => by
    apply hapart _ hw
    unfold Contract.image Within
    rw [hbase] at hfit
    rw [hlen] at hfit
    rw [hbase, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), htb]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [read8_write32_outside mem out hfit_o v _ hOut]; exact hread
  · simp only [Arm64.Memory.write32, perm_write8]; exact hperm
  · simp only [Arm64.Memory.write32]
    repeat (first | apply isLazyFree_write8_false | exact hlazy)

/-! ### Per-Instruction Step Lemmas -/

private theorem step_i0 (prog : Arm64.Program) (s : Arm64.State) (src : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = src) (hcan : s.mem.canRead src 8 = true) :
    let s' := prog.evalInst i0 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 3#5) = s.mem.read64 src ∧
    (∀ k : BitVec 5, k ≠ 3#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i0, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, Arm64.State.writeReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, hx0, BitVec.add_zero, hcan, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s _ (by decide) _

private theorem readReg64_advancePC (s : Arm64.State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem step_i1 (prog : Arm64.Program) (fkNum : Nat) (s : Arm64.State) :
    let s' := prog.evalInst (i1 fkNum) s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = (BitVec.ofNat 16 (16 * fkNum)).zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i1, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, BitVec.shiftLeft_zero]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i2 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i2 s
    s'.pc = (if s.readReg64 (.gpr 4#5) == 0#64 then s.pc + 0x1c#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hz : (s.readReg64 (.gpr 4#5) == 0#64) = true
  · have heq : prog.evalInst i2 s = s.setPC (s.pc + 0x1c#64) := by
      simp [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst i2 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i2, Arm64.execInstWithSvc, Arm64.State.readReg, hz]
    rw [heq]; simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i3 (prog : Arm64.Program) (s : Arm64.State) (b idx : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = b) (hx4 : s.readReg64 (.gpr 4#5) = idx)
    (hcan : s.mem.canRead (b + idx) 8 = true) :
    let s' := prog.evalInst i3 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = s.mem.read64 (b + idx) ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hext : extendVal .W64 idx .UXTX 0 = idx := by simp [extendVal]
  simp only [Arm64.Program.evalInst, i3, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, hx1, hx4, hext, Arm64.State.writeReg, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s _ (by decide) _

private theorem step_i4 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i4 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.pstate.c = decide ((s.readReg64 (.gpr 5#5)).toNat ≤ (s.readReg64 (.gpr 3#5)).toNat) ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hsh : shiftVal .W64 (s.readReg64 (.gpr 5#5)) .LSL 0 = s.readReg64 (.gpr 5#5) := by
    simp [shiftVal, shift64]
  simp only [Arm64.Program.evalInst, i4, Arm64.execInstWithSvc, execAddSubShift, evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState, Arm64.State.advancePC, hsh]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  exact addWithCarry64_sub_c (s.readReg64 (.gpr 3#5)) (s.readReg64 (.gpr 5#5))

private theorem step_i5 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i5 s
    s'.pc = (if s.pstate.c then s.pc + 0xc#64 else s.pc + 4#64) ∧
    s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  by_cases hc : s.pstate.c = true
  · have heq : prog.evalInst i5 s = s.setPC (s.pc + 0xc#64) := by
      simp [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have heq : prog.evalInst i5 s = s.advancePC := by
      simp [Arm64.Program.evalInst, i5, Arm64.execInstWithSvc, ConditionHolds, hc]
    rw [heq]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem sub_imm_eq_addWithCarry (x : BitVec 64) (imm : Nat) (himm : imm < 2 ^ 64) :
    (AddWithCarry64 x (~~~(BitVec.ofNat 64 imm)) true).1 = x - BitVec.ofNat 64 imm := by
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hnot : (~~~(BitVec.ofNat 64 imm)).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]
  change (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat % 2 ^ 64 =
    (x - BitVec.ofNat 64 imm).toNat
  have hn65 : ((~~~(BitVec.ofNat 64 imm)).setWidth 65).toNat = 2 ^ 64 - 1 - imm := by
    rw [BitVec.toNat_setWidth, hnot]; exact Nat.mod_eq_of_lt (by omega)
  have hx65 : (x.setWidth 65).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65).toNat =
      2 ^ 64 - 1 - imm + x.toNat := by
    rw [BitVec.toNat_add, hn65, hx65]; exact Nat.mod_eq_of_lt (by omega)
  have husum : (1#65 + ((~~~(BitVec.ofNat 64 imm)).setWidth 65 + x.setWidth 65)).toNat =
      2 ^ 64 - imm + x.toNat := by
    rw [BitVec.toNat_add, hsum, show (1#65 : BitVec 65).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [husum, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himm]

private theorem step_i6 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i6 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) - 16#64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (16#12 : BitVec 12).zeroExtend 64 = 16#64 := rfl
  have hsub := sub_imm_eq_addWithCarry (s.readReg64 (.gpr 4#5)) 16 (by decide)
  unfold Arm64.Program.evalInst i6 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i7 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i7 s
    s'.pc = s.pc + 0xffffffffffffffec#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hs : prog.evalInst i7 s = { s with pc := s.pc + 0xffffffffffffffec#64 } := rfl
  refine ⟨by rw [hs], by rw [hs], by rw [hs], by rw [hs], fun k => ?_⟩
  rw [hs]; simp [Arm64.State.readReg64]

private theorem step_i8 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i8 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 4#5) = s.readReg64 (.gpr 4#5) - 8#64 ∧
    (∀ k : BitVec 5, k ≠ 4#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have him : (8#12 : BitVec 12).zeroExtend 64 = 8#64 := rfl
  have hsub := sub_imm_eq_addWithCarry (s.readReg64 (.gpr 4#5)) 8 (by decide)
  unfold Arm64.Program.evalInst i8 Arm64.execInstWithSvc execAddSubImm evalAddSub
    Arm64.State.readReg Arm64.State.writeReg
  simp only [him, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 4#5 (by decide)]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i9 (prog : Arm64.Program) (s : Arm64.State) (b idx : BitVec 64)
    (hx1 : s.readReg64 (.gpr 1#5) = b) (hx4 : s.readReg64 (.gpr 4#5) = idx)
    (hcan : s.mem.canRead (b + idx) 4 = true) :
    let s' := prog.evalInst i9 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 5#5) = (s.mem.read32 (b + idx)).zeroExtend 64 ∧
    (∀ k : BitVec 5, k ≠ 5#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  have hext : extendVal .W64 idx .UXTX 0 = idx := by simp [extendVal]
  have htrunc : (((s.mem.read32 (b + idx)).zeroExtend 64).truncate 32).zeroExtend 64 =
      (s.mem.read32 (b + idx)).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  simp only [Arm64.Program.evalInst, i9, Arm64.execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, hx1, hx4, hext, Arm64.State.writeReg,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, hcan, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => ?_⟩
  · rw [readReg64_advancePC, writeReg64_readReg64_same _ 5#5 (by decide), htrunc]
  · rw [readReg64_advancePC]; exact writeReg64_readReg64_diff _ _ _ _ hk

private theorem step_i10 (prog : Arm64.Program) (s : Arm64.State) (dst : BitVec 64)
    (hx2 : s.readReg64 (.gpr 2#5) = dst) (hcan : s.mem.canWrite dst 4 = true) :
    let s' := prog.evalInst i10 s
    s'.pc = s.pc + 4#64 ∧
    s'.mem = s.mem.write32 dst ((s.readReg64 (.gpr 5#5)).truncate 32) ∧
    s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i10, Arm64.execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, hx2, BitVec.add_zero, Arm64.MemWidth.bytes,
    Arm64.Memory.writeSized, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i11 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i11 s
    s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    s'.readReg64 (.gpr 0#5) = 0#64 ∧
    (∀ k : BitVec 5, k ≠ 0#5 → s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp only [Arm64.Program.evalInst, i11, Arm64.execInstWithSvc, execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC]
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun k hk => writeReg64_readReg64_diff _ _ _ _ hk⟩
  exact writeReg64_readReg64_same s _ (by decide) _

private theorem step_i12 (prog : Arm64.Program) (s : Arm64.State) :
    let s' := prog.evalInst i12 s
    s'.pc = s.readReg64 (.gpr 30#5) ∧ s'.mem = s.mem ∧ s'.status = s.status ∧ s'.sp = s.sp ∧
    (∀ k : BitVec 5, s'.readReg64 (.gpr k) = s.readReg64 (.gpr k)) := by
  simp [Arm64.Program.evalInst, i12, Arm64.execInstWithSvc, Arm64.State.setPC]
  exact fun _ => rfl

/-! ### Epilogue & Loop Trace Evaluation -/

private theorem mem_dataBytes_iff (e : Contract.Env) (wr : Bool) (evs : List Event)
    (p : Lantern.Reference.Address) :
    p ∈ Contract.dataBytes e wr evs →
      ∃ acc ∈ evs.flatMap Event.accesses, acc.write = wr ∧ p ∈ DataAccess.addresses acc := by
  intro hp
  unfold Contract.dataBytes at hp
  simp only [List.mem_filter, List.mem_flatMap] at hp
  obtain ⟨⟨acc, ⟨hmem, hwr⟩, hp_acc⟩, _⟩ := hp
  exact ⟨acc, List.mem_flatMap.mpr hmem, by simpa using hwr, hp_acc⟩

private theorem dataBytes_eq_of_accesses (e₁ e₂ : Contract.Env) (wr : Bool)
    (evs₁ evs₂ : List Event)
    (hacc : evs₁.flatMap Event.accesses = evs₂.flatMap Event.accesses)
    (hbase : e₁.base = e₂.base) (htb : e₁.textBytes = e₂.textBytes)
    (hsb : e₁.stackBytes = e₂.stackBytes) (hsp : e₁.state.sp = e₂.state.sp) :
    Contract.dataBytes e₁ wr evs₁ = Contract.dataBytes e₂ wr evs₂ := by
  unfold Contract.dataBytes
  rw [hacc]
  congr 1
  funext p
  have hstk : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
    decide_eq_decide.mpr (by unfold Contract.stack; rw [hsp, hsb])
  have himg : decide (Contract.image e₁ p) = decide (Contract.image e₂ p) :=
    decide_eq_decide.mpr (by unfold Contract.image; rw [hbase, htb])
  rw [hstk, himg]

private def loopAccesses (m : Lantern.Reference.Memory) (a : Args) : Nat → List DataAccess
  | 0 => [⟨false, addr (a.config + 0), 4⟩, ⟨true, addr a.out, 4⟩]
  | k + 1 =>
    if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then
      [⟨false, addr (a.config + 16 * (k + 1)), 8⟩,
       ⟨false, addr (a.config + (16 * (k + 1) - 8)), 4⟩,
       ⟨true, addr a.out, 4⟩]
    else
      [⟨false, addr (a.config + 16 * (k + 1)), 8⟩] ++ loopAccesses m a k

private theorem loopAccesses_succ (m : Lantern.Reference.Memory) (a : Args) (k : Nat) :
    loopAccesses m a (k + 1) =
      if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then
        [⟨false, addr (a.config + 16 * (k + 1)), 8⟩,
         ⟨false, addr (a.config + (16 * (k + 1) - 8)), 4⟩,
         ⟨true, addr a.out, 4⟩]
      else
        [⟨false, addr (a.config + 16 * (k + 1)), 8⟩] ++ loopAccesses m a k := rfl

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat
  | 0 => 5
  | k + 1 =>
    if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then 9
    else 6 + loopSteps m a k

private theorem loopSteps_succ (m : Lantern.Reference.Memory) (a : Args) (k : Nat) :
    loopSteps m a (k + 1) =
      if u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch then 9
      else 6 + loopSteps m a k := rfl

private theorem loopSteps_le (m : Lantern.Reference.Memory) (a : Args) :
    ∀ k, loopSteps m a k ≤ 6 * k + 5
  | 0 => by simp [loopSteps]
  | k + 1 => by
    rw [loopSteps_succ]
    split
    · omega
    · have := loopSteps_le m a k; omega

private theorem eval_epilogue (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (s : Arm64.State) (off : Nat) (hoff : off ≤ 104)
    (hload : e.prog.CodeLoaded s.mem)
    (hprog : e.prog = Arm64.Program.ofWords e.base (forkWords a.fork).toList)
    (htb : e.textBytes = 52)
    (hmkEv : e.mkEvent = mkEv)
    (hrun : s.status = .Running)
    (hpc : s.pc = e.base + BitVec.ofNat 64 (4 * 9))
    (hx1 : s.readReg64 (.gpr 1#5) = addr a.config)
    (hx2 : s.readReg64 (.gpr 2#5) = addr a.out)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 off)
    (hsp : s.sp = e.state.sp)
    (hk_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s.readReg64 (.gpr k) = e.state.readReg64 (.gpr k))
    (hmem_eq : ∀ p, s.mem.read8 p = m p)
    (hm_eq : s.mem = e.state.mem)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
      evs.length = 4 ∧
      f.status = .Running ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      Returned e f ∧
      HoldsVersion (fun p => f.mem.read8 p) a.out (versionAt m (a.config + off)) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      evs.flatMap Event.accesses =
        [⟨false, addr (a.config + off), 4⟩, ⟨true, addr a.out, 4⟩] ∧
      (∀ ev ∈ evs, ev.target = none) ∧
      (∀ ev ∈ evs, ev.low = e.state.sp) := by
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  have hsrc_fit : Fits (a.config + off) 4 := by
    unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
  have hsrc_addr : addr a.config + BitVec.ofNat 64 off = addr (a.config + off) :=
    addr_add_nat a.config off (by unfold Fits configSize at hfit_c; omega)
  have hcanR : s.mem.canRead (addr (a.config + off)) 4 = true := by
    rw [hm_eq]
    apply canRead4_of_perm hsrc_fit
    intro p hp
    apply hadm.readPerm
    right
    unfold Within at hp ⊢
    unfold configSize at hfit_c ⊢
    omega
  have hcanW : s.mem.canWrite (addr a.out) 4 = true := by
    rw [hm_eq]
    apply canWrite4_of_perm hfit_o
    intro p hp
    exact hadm.writePerm p hp

  -- Step 9: ldr w5, [x1, x4]
  have hfetch9 : e.prog.fetchMem s.mem s.pc = some i9 := by
    have hdec : Arm64.decode ((forkWords a.fork)[9]'(by rw [forkWords_size]; decide)) = some i9 := by
      rw [forkWords_eq_words0 a.fork 9 (by decide) (by decide)]; exact dec9
    rw [← hdec, hpc, hprog]
    exact fetch_word_at e.base (forkWords a.fork) s.mem (hprog ▸ hload) ⟨9, by rw [forkWords_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i9 s := ⟨_, rfl⟩
  have hst9 := step_i9 e.prog s (addr a.config) (BitVec.ofNat 64 off) hx1 hx4 (by rw [hsrc_addr]; exact hcanR)
  rw [← hs1_eq] at hst9
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp0, hs1_x5_0, hs1_regs⟩ := hst9
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 10) := by
    rw [hs1_pc0, hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
  have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x5 : s1.readReg64 (.gpr 5#5) = (s.mem.read32 (addr (a.config + off))).zeroExtend 64 := by
    rw [hs1_x5_0, hsrc_addr]
  have hs1_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s1.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs1_regs k (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hk_kept k hk1 hk2]

  -- Step 10: str w5, [x2]
  have hfetch10 : e.prog.fetchMem s1.mem s1.pc = some i10 := by
    have hdec : Arm64.decode ((forkWords a.fork)[10]'(by rw [forkWords_size]; decide)) = some i10 := by
      rw [forkWords_eq_words0 a.fork 10 (by decide) (by decide)]; exact dec10
    rw [← hdec, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base (forkWords a.fork) s.mem (hprog ▸ hload) ⟨10, by rw [forkWords_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i10 s1 := ⟨_, rfl⟩
  have hst10 := step_i10 e.prog s1 (addr a.out) hs1_x2 (by rw [hs1_mem]; exact hcanW)
  rw [← hs2_eq] at hst10
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_regs⟩ := hst10
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 11) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have htrunc_x5 : (s1.readReg64 (.gpr 5#5)).truncate 32 = s.mem.read32 (addr (a.config + off)) := by
    rw [hs1_x5]; apply BitVec.eq_of_getElem_eq; intro i hi; simp
  have hs2_mem : s2.mem = s.mem.write32 (addr a.out) (s.mem.read32 (addr (a.config + off))) := by
    rw [hs2_mem0, hs1_mem, htrunc_x5]
  have hs2_load : e.prog.CodeLoaded s2.mem := by
    rw [hs2_mem]
    exact codeLoaded_write32 hfit_o (s.mem.read32 (addr (a.config + off))) hprog htb
      (fun p hp => hadm.dataApart p hp) hload
  have hs2_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s2.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs2_regs, hs1_kept k hk1 hk2]

  -- Step 11: mov x0, #0
  have hfetch11 : e.prog.fetchMem s2.mem s2.pc = some i11 := by
    have hdec : Arm64.decode ((forkWords a.fork)[11]'(by rw [forkWords_size]; decide)) = some i11 := by
      rw [forkWords_eq_words0 a.fork 11 (by decide) (by decide)]; exact dec11
    rw [← hdec, hs2_pc, hprog]
    exact fetch_word_at e.base (forkWords a.fork) s2.mem (hprog ▸ hs2_load) ⟨11, by rw [forkWords_size]; decide⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i11 s2 := ⟨_, rfl⟩
  have hst11 := step_i11 e.prog s2
  rw [← hs3_eq] at hst11
  obtain ⟨hs3_pc0, hs3_mem, hs3_run0, hs3_sp0, hs3_x0, hs3_regs⟩ := hst11
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 12) := by
    rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
  have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
  have hs3_kept : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat ≤ 30 →
      s3.readReg64 (.gpr k) = e.state.readReg64 (.gpr k) := fun k hk1 hk2 => by
    rw [hs3_regs k (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs2_kept k hk1 hk2]

  -- Step 12: ret
  have hfetch12 : e.prog.fetchMem s3.mem s3.pc = some i12 := by
    have hdec : Arm64.decode ((forkWords a.fork)[12]'(by rw [forkWords_size]; decide)) = some i12 := by
      rw [forkWords_eq_words0 a.fork 12 (by decide) (by decide)]; exact dec12
    rw [← hdec, hs3_pc, hs3_mem, hprog]
    exact fetch_word_at e.base (forkWords a.fork) s2.mem (hprog ▸ hs2_load) ⟨12, by rw [forkWords_size]; decide⟩
  obtain ⟨f, hf_eq⟩ : ∃ f, f = e.prog.evalInst i12 s3 := ⟨_, rfl⟩
  have hst12 := step_i12 e.prog s3
  rw [← hf_eq] at hst12
  obtain ⟨hf_pc, hf_mem, hf_run0, hf_sp0, hf_regs⟩ := hst12
  have hf_run : f.status = .Running := by rw [hf_run0, hs3_run]
  have hf_sp : f.sp = e.state.sp := by rw [hf_sp0, hs3_sp]

  let evs : List Event := [e.mkEvent i9 s, e.mkEvent i10 s1, e.mkEvent i11 s2, e.mkEvent i12 s3]
  have hwalk : DWalk e.prog e.mkEvent 0 s f evs := by
    refine dwalk_flat_step hrun hfetch9 rfl rfl ?_
    rw [← hs1_eq]
    refine dwalk_flat_step hs1_run hfetch10 rfl rfl ?_
    rw [← hs2_eq]
    refine dwalk_flat_step hs2_run hfetch11 rfl rfl ?_
    rw [← hs3_eq, hf_eq]
    exact DWalk.last hs3_run hfetch12 rfl (by rw [← hf_eq, hf_run])

  have hk_f : ∀ k : Nat, 18 ≤ k → k ≤ 30 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    change f.readReg64 (.gpr (BitVec.ofNat 5 k)) = e.state.readReg64 (.gpr (BitVec.ofNat 5 k))
    rw [hf_regs, hs3_kept _ (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; exact hk1)
      (by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)]; exact hk2)]

  have hext_i9 : extendVal .W64 (s.readReg64 (.gpr 4#5)) .UXTX 0 = BitVec.ofNat 64 off := by
    rw [hx4]; simp [extendVal]

  refine ⟨f, evs, hwalk, rfl, hf_run, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (f.readReg64 (.gpr 0#5)).toNat = 0; rw [hf_regs, hs3_x0]; rfl
  · refine ⟨?_, hf_sp, fun k hk1 hk2 => hk_f k (by omega) (by omega), hk_f 18 (by omega) (by omega)⟩
    rw [hf_pc, ← hf_regs 30#5]; exact hk_f 30 (by omega) (by omega)
  · have hm_f : ∀ p, f.mem.read8 p =
        (s.mem.write32 (addr a.out) (s.mem.read32 (addr (a.config + off)))).read8 p := fun p => by
      rw [hf_mem, hs3_mem, hs2_mem]
    intro i
    rw [show (fun p => f.mem.read8 p) = (fun p => (s.mem.write32 (addr a.out)
        (s.mem.read32 (addr (a.config + off)))).read8 p) from funext hm_f]
    exact write32_read32_holdsVersion s.mem m hmem_eq (a.config + off) a.out hsrc_fit hfit_o i
  · intro p hnw
    rw [hf_mem, hs3_mem, hs2_mem, read8_write32_outside s.mem a.out hfit_o _ p hnw, hmem_eq]
  · dsimp only [evs]
    rw [hmkEv]
    simp only [mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      i9, i10, i11, i12, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
      hx1, hext_i9, hsrc_addr, hs1_x2, BitVec.add_zero, List.cons_append, List.nil_append]
  · intro ev hev
    dsimp only [evs] at hev
    rw [hmkEv] at hev
    simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> rfl
  · intro ev hev
    dsimp only [evs] at hev
    rw [hmkEv] at hev
    simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;> simp [hsp, hs1_sp, hs2_sp, hs3_sp]

private theorem eval_loop (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : e.prog.CodeLoaded e.state.mem)
    (hprog : e.prog = Arm64.Program.ofWords e.base (forkWords a.fork).toList)
    (htb : e.textBytes = 52) (hmkEv : e.mkEvent = mkEv)
    (hmem_eq : ∀ p, e.state.mem.read8 p = m p)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∀ (k : Nat) (_hk : k ≤ 7) (s : Arm64.State),
      s.status = .Running →
      s.pc = e.base + BitVec.ofNat 64 (4 * 2) →
      s.mem = e.state.mem →
      s.readReg64 (.gpr 1#5) = addr a.config →
      s.readReg64 (.gpr 2#5) = addr a.out →
      s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) →
      s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * k) →
      s.sp = e.state.sp →
      (∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s.readReg64 (.gpr g) = e.state.readReg64 (.gpr g)) →
      ∃ f evs, DWalk e.prog e.mkEvent 0 s f evs ∧
        evs.length = loopSteps m a k ∧
        f.status = .Running ∧
        (f.readReg64 (argReg 0)).toNat = Status.OK ∧
        Returned e f ∧
        HoldsVersion (fun p => f.mem.read8 p) a.out
          (versionAt m (a.config + selectedVersionOffset m a.config (u64At m a.epoch) k)) ∧
        (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
        evs.flatMap Event.accesses = loopAccesses m a k ∧
        (∀ ev ∈ evs, ev.target = none) ∧
        (∀ ev ∈ evs, ev.low = e.state.sp)
  | 0, _, s, hrun, hpc, hmem, hx1, hx2, hx3, hx4, hsp, hk_kept => by
    have hload_s : e.prog.CodeLoaded s.mem := hmem ▸ hload
    -- Step 2: cbz x4, +0x1c (-> +0x24 = word 9)
    have hfetch2 : e.prog.fetchMem s.mem s.pc = some i2 := by
      have hdec : Arm64.decode ((forkWords a.fork)[2]'(by rw [forkWords_size]; decide)) = some i2 := by
        rw [forkWords_eq_words0 a.fork 2 (by decide) (by decide)]; exact dec2
      rw [← hdec, hpc, hmem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨2, by rw [forkWords_size]; decide⟩
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i2 s := ⟨_, rfl⟩
    have hst2 := step_i2 e.prog s
    rw [← hs1_eq] at hst2
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst2
    have hcond : (s.readReg64 (.gpr 4#5) == 0#64) = true := by rw [hx4]; rfl
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
      rw [hs1_pc0, hcond]; simp only [↓reduceIte]; rw [hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs, hx2]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 0 := by rw [hs1_regs, hx4]
    have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs1_regs, hk_kept g hg1 hg2]

    obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
        hacc_ep, hcalls_ep, hlow_ep⟩ :=
      eval_epilogue e m a s1 0 (by decide) (hs1_mem ▸ hload) hprog htb hmkEv hs1_run hs1_pc
        hs1_x1 hs1_x2 hs1_x4 hs1_sp hs1_kept (by rw [hs1_mem]; exact hmem_eq) hs1_mem hent hadm

    have hwalk : DWalk e.prog e.mkEvent 0 s f (e.mkEvent i2 s :: evs_ep) := by
      refine dwalk_flat_step hrun hfetch2 rfl rfl ?_
      rw [← hs1_eq]; exact hwalk_ep

    refine ⟨f, e.mkEvent i2 s :: evs_ep, hwalk, by simp [hlen_ep, loopSteps], hf_run, hf_ok, hf_ret, ?_, hf_nw, ?_, ?_, ?_⟩
    · simpa [selectedVersionOffset] using hf_hold
    · rw [List.flatMap_cons, hacc_ep, hmkEv]
      simp [mkEv, i2, dataAccesses, loopAccesses]
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rw [hmkEv]; rfl
      · exact hcalls_ep ev hev
    · intro ev hev
      simp only [List.mem_cons] at hev
      rcases hev with rfl | hev
      · rw [hmkEv]; exact hsp
      · exact hlow_ep ev hev

  | k + 1, hk, s, hrun, hpc, hmem, hx1, hx2, hx3, hx4, hsp, hk_kept => by
    have hfit_c : Fits a.config configSize := hent.2.2.2.1
    have hcmp_fit : Fits (a.config + 16 * (k + 1)) 8 := by
      unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
    have hcmp_addr : addr a.config + BitVec.ofNat 64 (16 * (k + 1)) = addr (a.config + 16 * (k + 1)) :=
      addr_add_nat a.config (16 * (k + 1)) (by unfold Fits configSize at hfit_c; omega)
    have hcanR_cmp : s.mem.canRead (addr (a.config + 16 * (k + 1))) 8 = true := by
      rw [hmem]
      apply canRead8_of_perm hcmp_fit
      intro p hp
      apply hadm.readPerm
      right
      unfold Within at hp ⊢
      unfold configSize at hfit_c ⊢
      omega

    -- Step 2: cbz x4, +0x1c (not taken)
    have hfetch2 : e.prog.fetchMem s.mem s.pc = some i2 := by
      have hdec : Arm64.decode ((forkWords a.fork)[2]'(by rw [forkWords_size]; decide)) = some i2 := by
        rw [forkWords_eq_words0 a.fork 2 (by decide) (by decide)]; exact dec2
      rw [← hdec, hpc, hmem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨2, by rw [forkWords_size]; decide⟩
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i2 s := ⟨_, rfl⟩
    have hst2 := step_i2 e.prog s
    rw [← hs1_eq] at hst2
    obtain ⟨hs1_pc0, hs1_mem0, hs1_run0, hs1_sp0, hs1_regs⟩ := hst2
    have hcond_f : (s.readReg64 (.gpr 4#5) == 0#64) = false := by
      rw [hx4]
      apply beq_false_of_ne
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at ht
      omega
    have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 3) := by
      rw [hs1_pc0, hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs1_mem : s1.mem = e.state.mem := by rw [hs1_mem0, hmem]
    have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun]
    have hs1_sp : s1.sp = e.state.sp := by rw [hs1_sp0, hsp]
    have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_regs, hx1]
    have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs, hx2]
    have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs1_regs, hx3]
    have hs1_x4 : s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs1_regs, hx4]
    have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs1_regs, hk_kept g hg1 hg2]

    -- Step 3: ldr x5, [x1, x4]
    have hfetch3 : e.prog.fetchMem s1.mem s1.pc = some i3 := by
      have hdec : Arm64.decode ((forkWords a.fork)[3]'(by rw [forkWords_size]; decide)) = some i3 := by
        rw [forkWords_eq_words0 a.fork 3 (by decide) (by decide)]; exact dec3
      rw [← hdec, hs1_pc, hs1_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨3, by rw [forkWords_size]; decide⟩
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst i3 s1 := ⟨_, rfl⟩
    have hst3 := step_i3 e.prog s1 (addr a.config) (BitVec.ofNat 64 (16 * (k + 1))) hs1_x1 hs1_x4
      (by rw [hcmp_addr, hs1_mem, ← hmem]; exact hcanR_cmp)
    rw [← hs2_eq] at hst3
    obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x5_0, hs2_regs⟩ := hst3
    have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 4) := by
      rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
    have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
    have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.config := by rw [hs2_regs 1#5 (by decide), hs1_x1]
    have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs 2#5 (by decide), hs1_x2]
    have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hs2_regs 3#5 (by decide), hs1_x3]
    have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [hs2_regs 4#5 (by decide), hs1_x4]
    have hs2_x5 : s2.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At m (a.config + 16 * (k + 1))) := by
      rw [hs2_x5_0, hcmp_addr, hs1_mem]
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At e.state.mem m hmem_eq (a.config + 16 * (k + 1)), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m _)]
    have hs2_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s2.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs2_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs1_kept g hg1 hg2]

    -- Step 4: cmp x3, x5
    have hfetch4 : e.prog.fetchMem s2.mem s2.pc = some i4 := by
      have hdec : Arm64.decode ((forkWords a.fork)[4]'(by rw [forkWords_size]; decide)) = some i4 := by
        rw [forkWords_eq_words0 a.fork 4 (by decide) (by decide)]; exact dec4
      rw [← hdec, hs2_pc, hs2_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨4, by rw [forkWords_size]; decide⟩
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = e.prog.evalInst i4 s2 := ⟨_, rfl⟩
    have hst4 := step_i4 e.prog s2
    rw [← hs3_eq] at hst4
    obtain ⟨hs3_pc0, hs3_mem0, hs3_run0, hs3_sp0, hs3_c0, hs3_regs⟩ := hst4
    have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (4 * 5) := by
      rw [hs3_pc0, hs2_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs3_mem : s3.mem = e.state.mem := by rw [hs3_mem0, hs2_mem]
    have hs3_run : s3.status = .Running := by rw [hs3_run0, hs2_run]
    have hs3_sp : s3.sp = e.state.sp := by rw [hs3_sp0, hs2_sp]
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.config := by rw [hs3_regs, hs2_x1]
    have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.out := by rw [hs3_regs, hs2_x2]
    have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs3_regs, hs2_x3]
    have hs3_x4 : s3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs3_regs, hs2_x4]
    have hs3_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s3.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs3_regs, hs2_kept g hg1 hg2]
    have hs3_c : s3.pstate.c = decide (u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch) := by
      rw [hs3_c0, hs2_x5, hs2_x3, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (u64At_lt m _), Nat.mod_eq_of_lt (u64At_lt m _)]

    -- Step 5: b.hs +0xc
    have hfetch5 : e.prog.fetchMem s3.mem s3.pc = some i5 := by
      have hdec : Arm64.decode ((forkWords a.fork)[5]'(by rw [forkWords_size]; decide)) = some i5 := by
        rw [forkWords_eq_words0 a.fork 5 (by decide) (by decide)]; exact dec5
      rw [← hdec, hs3_pc, hs3_mem, hprog]
      exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨5, by rw [forkWords_size]; decide⟩
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = e.prog.evalInst i5 s3 := ⟨_, rfl⟩
    have hst5 := step_i5 e.prog s3
    rw [← hs4_eq] at hst5
    obtain ⟨hs4_pc0, hs4_mem0, hs4_run0, hs4_sp0, hs4_regs⟩ := hst5
    have hs4_mem : s4.mem = e.state.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_run : s4.status = .Running := by rw [hs4_run0, hs3_run]
    have hs4_sp : s4.sp = e.state.sp := by rw [hs4_sp0, hs3_sp]
    have hs4_x1 : s4.readReg64 (.gpr 1#5) = addr a.config := by rw [hs4_regs, hs3_x1]
    have hs4_x2 : s4.readReg64 (.gpr 2#5) = addr a.out := by rw [hs4_regs, hs3_x2]
    have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs4_regs, hs3_x3]
    have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * (k + 1)) := by rw [hs4_regs, hs3_x4]
    have hs4_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
        s4.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
      rw [hs4_regs, hs3_kept g hg1 hg2]

    have hext_i3 : extendVal .W64 (s1.readReg64 (.gpr 4#5)) .UXTX 0 = BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [hs1_x4]; simp [extendVal]

    by_cases hle : u64At m (a.config + 16 * (k + 1)) ≤ u64At m a.epoch
    · -- Hit: b.hs taken -> +0x20 (word 8: sub x4, x4, #8) -> +0x24 (word 9)
      have hc_t : s3.pstate.c = true := by rw [hs3_c]; exact decide_eq_true hle
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 8) := by
        rw [hs4_pc0, hc_t]; simp only [↓reduceIte]
        rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

      -- Step 8: sub x4, x4, #8
      have hfetch8 : e.prog.fetchMem s4.mem s4.pc = some i8 := by
        have hdec : Arm64.decode ((forkWords a.fork)[8]'(by rw [forkWords_size]; decide)) = some i8 := by
          rw [forkWords_eq_words0 a.fork 8 (by decide) (by decide)]; exact dec8
        rw [← hdec, hs4_pc, hs4_mem, hprog]
        exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨8, by rw [forkWords_size]; decide⟩
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i8 s4 := ⟨_, rfl⟩
      have hst8 := step_i8 e.prog s4
      rw [← hs5_eq] at hst8
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst8
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 9) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.config := by rw [hs5_regs 1#5 (by decide), hs4_x1]
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by rw [hs5_regs 2#5 (by decide), hs4_x2]
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * (k + 1) - 8) := by
        rw [hs5_x4_0, hs4_x4]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) - 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
        omega
      have hs5_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
          s5.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
        rw [hs5_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs4_kept g hg1 hg2]

      obtain ⟨f, evs_ep, hwalk_ep, hlen_ep, hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
          hacc_ep, hcalls_ep, hlow_ep⟩ :=
        eval_epilogue e m a s5 (16 * (k + 1) - 8) (by omega) (hs5_mem ▸ hload) hprog htb hmkEv
          hs5_run hs5_pc hs5_x1 hs5_x2 hs5_x4 hs5_sp hs5_kept (by rw [hs5_mem]; exact hmem_eq) hs5_mem hent hadm

      let pre : List Event := [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i8 s4]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_ep) := by
        dsimp only [pre]
        refine dwalk_flat_step hrun hfetch2 rfl rfl ?_; rw [← hs1_eq]
        refine dwalk_flat_step hs1_run hfetch3 rfl rfl ?_; rw [← hs2_eq]
        refine dwalk_flat_step hs2_run hfetch4 rfl rfl ?_; rw [← hs3_eq]
        refine dwalk_flat_step hs3_run hfetch5 rfl rfl ?_; rw [← hs4_eq]
        refine dwalk_flat_step hs4_run hfetch8 rfl rfl ?_; rw [← hs5_eq]
        exact hwalk_ep

      refine ⟨f, pre ++ evs_ep, hwalk, by rw [List.length_append, hlen_ep, loopSteps_succ]; simp [pre, hle], hf_run, hf_ok, hf_ret, ?_, hf_nw, ?_, ?_, ?_⟩
      · simpa [selectedVersionOffset, hle] using hf_hold
      · rw [List.flatMap_append, hacc_ep, loopAccesses_succ]
        simp only [hle, ↓reduceIte]
        dsimp only [pre]
        rw [hmkEv]
        simp only [mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          i2, i3, i4, i5, i8, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
          hs1_x1, hext_i3, hcmp_addr, List.cons_append, List.nil_append]
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hcalls_ep ev hev
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl <;> simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp]
        · exact hlow_ep ev hev

    · -- Miss: fallthrough -> +0x18 (word 6: sub x4, x4, #16) -> +0x1c (word 7: b -0x14 -> word 2)
      have hc_f : s3.pstate.c = false := by rw [hs3_c]; exact decide_eq_false hle
      have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * 6) := by
        rw [hs4_pc0, hc_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs3_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)

      -- Step 6: sub x4, x4, #16
      have hfetch6 : e.prog.fetchMem s4.mem s4.pc = some i6 := by
        have hdec : Arm64.decode ((forkWords a.fork)[6]'(by rw [forkWords_size]; decide)) = some i6 := by
          rw [forkWords_eq_words0 a.fork 6 (by decide) (by decide)]; exact dec6
        rw [← hdec, hs4_pc, hs4_mem, hprog]
        exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨6, by rw [forkWords_size]; decide⟩
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = e.prog.evalInst i6 s4 := ⟨_, rfl⟩
      have hst6 := step_i6 e.prog s4
      rw [← hs5_eq] at hst6
      obtain ⟨hs5_pc0, hs5_mem0, hs5_run0, hs5_sp0, hs5_x4_0, hs5_regs⟩ := hst6
      have hs5_pc : s5.pc = e.base + BitVec.ofNat 64 (4 * 7) := by
        rw [hs5_pc0, hs4_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs5_mem : s5.mem = e.state.mem := by rw [hs5_mem0, hs4_mem]
      have hs5_run : s5.status = .Running := by rw [hs5_run0, hs4_run]
      have hs5_sp : s5.sp = e.state.sp := by rw [hs5_sp0, hs4_sp]
      have hs5_x1 : s5.readReg64 (.gpr 1#5) = addr a.config := by rw [hs5_regs 1#5 (by decide), hs4_x1]
      have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.out := by rw [hs5_regs 2#5 (by decide), hs4_x2]
      have hs5_x3 : s5.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
        rw [hs5_regs 3#5 (by decide), hs4_x3]
      have hs5_x4 : s5.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * k) := by
        rw [hs5_x4_0, hs4_x4]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 * (k + 1) < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
        omega
      have hs5_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
          s5.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
        rw [hs5_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs4_kept g hg1 hg2]

      -- Step 7: b -0x14 (-> word 2)
      have hfetch7 : e.prog.fetchMem s5.mem s5.pc = some i7 := by
        have hdec : Arm64.decode ((forkWords a.fork)[7]'(by rw [forkWords_size]; decide)) = some i7 := by
          rw [forkWords_eq_words0 a.fork 7 (by decide) (by decide)]; exact dec7
        rw [← hdec, hs5_pc, hs5_mem, hprog]
        exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨7, by rw [forkWords_size]; decide⟩
      obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = e.prog.evalInst i7 s5 := ⟨_, rfl⟩
      have hst7 := step_i7 e.prog s5
      rw [← hs6_eq] at hst7
      obtain ⟨hs6_pc0, hs6_mem0, hs6_run0, hs6_sp0, hs6_regs⟩ := hst7
      have hs6_pc : s6.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
        rw [hs6_pc0, hs5_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
      have hs6_mem : s6.mem = e.state.mem := by rw [hs6_mem0, hs5_mem]
      have hs6_run : s6.status = .Running := by rw [hs6_run0, hs5_run]
      have hs6_sp : s6.sp = e.state.sp := by rw [hs6_sp0, hs5_sp]
      have hs6_x1 : s6.readReg64 (.gpr 1#5) = addr a.config := by rw [hs6_regs, hs5_x1]
      have hs6_x2 : s6.readReg64 (.gpr 2#5) = addr a.out := by rw [hs6_regs, hs5_x2]
      have hs6_x3 : s6.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hs6_regs, hs5_x3]
      have hs6_x4 : s6.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * k) := by rw [hs6_regs, hs5_x4]
      have hs6_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
          s6.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
        rw [hs6_regs, hs5_kept g hg1 hg2]

      obtain ⟨f, evs_rec, hwalk_rec, hlen_rec, hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
          hacc_rec, hcalls_rec, hlow_rec⟩ :=
        eval_loop e m a hload hprog htb hmkEv hmem_eq hent hadm k (by omega) s6
          hs6_run hs6_pc hs6_mem hs6_x1 hs6_x2 hs6_x3 hs6_x4 hs6_sp hs6_kept

      let pre : List Event :=
        [e.mkEvent i2 s, e.mkEvent i3 s1, e.mkEvent i4 s2, e.mkEvent i5 s3, e.mkEvent i6 s4, e.mkEvent i7 s5]
      have hwalk : DWalk e.prog e.mkEvent 0 s f (pre ++ evs_rec) := by
        dsimp only [pre]
        refine dwalk_flat_step hrun hfetch2 rfl rfl ?_; rw [← hs1_eq]
        refine dwalk_flat_step hs1_run hfetch3 rfl rfl ?_; rw [← hs2_eq]
        refine dwalk_flat_step hs2_run hfetch4 rfl rfl ?_; rw [← hs3_eq]
        refine dwalk_flat_step hs3_run hfetch5 rfl rfl ?_; rw [← hs4_eq]
        refine dwalk_flat_step hs4_run hfetch6 rfl rfl ?_; rw [← hs5_eq]
        refine dwalk_flat_step hs5_run hfetch7 rfl rfl ?_; rw [← hs6_eq]
        exact hwalk_rec

      refine ⟨f, pre ++ evs_rec, hwalk, by rw [List.length_append, hlen_rec, loopSteps_succ]; simp [pre, hle], hf_run, hf_ok, hf_ret, ?_, hf_nw, ?_, ?_, ?_⟩
      · simpa [selectedVersionOffset, hle] using hf_hold
      · rw [List.flatMap_append, hacc_rec, loopAccesses_succ]
        simp only [hle, ↓reduceIte]
        dsimp only [pre]
        rw [hmkEv]
        simp only [mkEv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          i2, i3, i4, i5, i6, i7, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes,
          hs1_x1, hext_i3, hcmp_addr, List.cons_append, List.nil_append]
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hcalls_rec ev hev
      · intro ev hev
        rw [List.mem_append] at hev
        rcases hev with hev | hev
        · dsimp only [pre] at hev
          rw [hmkEv] at hev
          simp only [mkEv, List.mem_cons, List.not_mem_nil, or_false] at hev
          rcases hev with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hsp, hs1_sp, hs2_sp, hs3_sp, hs4_sp, hs5_sp]
        · exact hlow_rec ev hev

/-! ### Top-Level Entry Simulation & Contract Theorems -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 e.state f evs ∧
      evs.flatMap Event.accesses =
        [⟨false, addr a.epoch, 8⟩] ++ loopAccesses m a a.fork.number ∧
      evs.length = 2 + loopSteps m a a.fork.number ∧
      evs.length ≤ stepBound m a ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      HoldsVersion (fun p => f.mem.read8 p) a.out (ref m a) ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) ∧
      Contract.calls e evs = [] ∧
      Contract.stackUse e evs = 0 ∧
      Returned e f := by
  obtain ⟨v, hv, _, hfk, him⟩ := hvm
  have hvarWords := variantWords_eq_forkWords hv a.fork hfk
  have hprog : e.prog = Arm64.Program.ofWords e.base (forkWords a.fork).toList := by
    rw [him.1, hvarWords]
  have htb : e.textBytes = 52 := by
    rw [him.2.1, hvarWords, forkWords_size]
  have hmkEv := him.2.2.1
  have hpc0 : e.state.pc = e.base := by simpa [him.2.2.2] using hadm.pc
  have hload := hadm.loaded
  have hrun0 := hadm.running
  have hmem0 := hadm.memory
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.epoch := by
    simpa [argsList, ComputeForkVersion.argsList, argReg] using hadm.argRegs 0 (by simp [argsList, ComputeForkVersion.argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.config := by
    simpa [argsList, ComputeForkVersion.argsList, argReg] using hadm.argRegs 1 (by simp [argsList, ComputeForkVersion.argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.out := by
    simpa [argsList, ComputeForkVersion.argsList, argReg] using hadm.argRegs 2 (by simp [argsList, ComputeForkVersion.argsList])
  have hfit_e : Fits a.epoch 8 := hent.2.1
  have hcanR_e : e.state.mem.canRead (addr a.epoch) 8 = true :=
    canRead8_of_perm hfit_e (fun p hp => hadm.readPerm p (Or.inl hp))

  -- Step 0: ldr x3, [x0]
  have hfetch0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    have hdec : Arm64.decode ((forkWords a.fork)[0]'(by rw [forkWords_size]; decide)) = some i0 := by
      rw [forkWords_eq_words0 a.fork 0 (by decide) (by decide)]; exact dec0
    rw [← hdec, hpc0, hprog]
    simpa [BitVec.mul_zero, BitVec.add_zero] using
      fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨0, by rw [forkWords_size]; decide⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hst0 := step_i0 e.prog e.state (addr a.epoch) hx0 hcanR_e
  rw [← hs1_eq] at hst0
  obtain ⟨hs1_pc0, hs1_mem, hs1_run0, hs1_sp, hs1_x3_0, hs1_regs⟩ := hst0
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc0, hpc0]
  have hs1_run : s1.status = .Running := by rw [hs1_run0, hrun0]
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.config := by rw [hs1_regs 1#5 (by decide), hx1]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.out := by rw [hs1_regs 2#5 (by decide), hx2]
  have hs1_x3 : s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs1_x3_0]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At e.state.mem m hmem0 a.epoch, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (u64At_lt m _)]
  have hs1_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
      s1.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
    rw [hs1_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega)]

  -- Step 1: mov x4, #(16 * fk.number)
  have hfk_le : a.fork.number ≤ 7 := by cases a.fork <;> decide
  have hfetch1 : e.prog.fetchMem s1.mem s1.pc = some (i1 a.fork.number) := by
    rw [← dec_forkWords_1 a.fork, hs1_pc, hs1_mem, hprog]
    exact fetch_word_at e.base (forkWords a.fork) e.state.mem (hprog ▸ hload) ⟨1, by rw [forkWords_size]; decide⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = e.prog.evalInst (i1 a.fork.number) s1 := ⟨_, rfl⟩
  have hst1 := step_i1 e.prog a.fork.number s1
  rw [← hs2_eq] at hst1
  obtain ⟨hs2_pc0, hs2_mem0, hs2_run0, hs2_sp0, hs2_x4_0, hs2_regs⟩ := hst1
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2_pc0, hs1_pc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_mem : s2.mem = e.state.mem := by rw [hs2_mem0, hs1_mem]
  have hs2_run : s2.status = .Running := by rw [hs2_run0, hs1_run]
  have hs2_sp : s2.sp = e.state.sp := by rw [hs2_sp0, hs1_sp]
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.config := by rw [hs2_regs 1#5 (by decide), hs1_x1]
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by rw [hs2_regs 2#5 (by decide), hs1_x2]
  have hs2_x3 : s2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hs2_regs 3#5 (by decide), hs1_x3]
  have hs2_x4 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (16 * a.fork.number) := by
    rw [hs2_x4_0]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : 16 * a.fork.number < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : 16 * a.fork.number < 2 ^ 64)]
  have hs2_kept : ∀ g : BitVec 5, 18 ≤ g.toNat → g.toNat ≤ 30 →
      s2.readReg64 (.gpr g) = e.state.readReg64 (.gpr g) := fun g hg1 hg2 => by
    rw [hs2_regs g (by intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega), hs1_kept g hg1 hg2]

  obtain ⟨f, evs_lp, hwalk_lp, hlen_lp, _hf_run, hf_ok, hf_ret, hf_hold, hf_nw,
      hacc_lp, hcalls_lp, hlow_lp⟩ :=
    eval_loop e m a hload hprog htb hmkEv hmem0 hent hadm a.fork.number hfk_le s2
      hs2_run hs2_pc hs2_mem hs2_x1 hs2_x2 hs2_x3 hs2_x4 hs2_sp hs2_kept

  let evs := e.mkEvent i0 e.state :: e.mkEvent (i1 a.fork.number) s1 :: evs_lp
  have hwalk : DWalk e.prog e.mkEvent 0 e.state f evs := by
    refine dwalk_flat_step hrun0 hfetch0 rfl rfl ?_; rw [← hs1_eq]
    refine dwalk_flat_step hs1_run hfetch1 rfl rfl ?_; rw [← hs2_eq]
    exact hwalk_lp

  have hcalls : Contract.calls e evs = [] :=
    calls_eq_nil_of_all e evs fun ev hev => by
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | hev
      · rw [hmkEv]; rfl
      · rw [hmkEv]; rfl
      · exact hcalls_lp ev hev
  have hstk : Contract.stackUse e evs = 0 :=
    stackUse_eq_zero_of_sp e evs fun ev hev => by
      simp only [evs, List.mem_cons] at hev
      rcases hev with rfl | rfl | hev
      · rw [hmkEv]; rfl
      · rw [hmkEv]; exact hs1_sp
      · exact hlow_lp ev hev

  refine ⟨f, evs, hwalk, ?_, ?_, ?_, hf_ok, ?_, hf_nw, hcalls, hstk, hf_ret⟩
  · simp only [evs, List.flatMap_cons]
    rw [hacc_lp, hmkEv]
    simp [mkEv, i0, i1, dataAccesses, evalAddrMode, Arm64.MemWidth.bytes, hx0]
  · simp only [evs, List.length_cons, hlen_lp]; omega
  · have hls := loopSteps_le m a a.fork.number
    simp only [evs, List.length_cons, hlen_lp]
    dsimp only [stepBound]
    omega
  · rw [ref_eq_versionAt]; exact hf_hold

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨_hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hwalk, hacc, _hlen_eq, hlen, hf_ok, hf_hold, hf_nw, hcalls, hstk, hret⟩ :=
    eval_fn e m a hent hvm hadm
  have hfit_e : Fits a.epoch 8 := hent.2.1
  have hfit_c : Fits a.config configSize := hent.2.2.2.1
  have hfit_o : Fits a.out 4 := hent.2.2.2.2.2.1
  refine ⟨⟨f, Contract.project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj'⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj']
  refine ⟨{
    result := by
      dsimp only [spec, ComputeForkVersion.spec, Contract.project]
      exact ⟨hf_ok, hf_hold⟩
    writes := fun p hp => by
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e true evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      have hacc_w : acc = ⟨true, addr a.out, 4⟩ := by
        have hloop_w : ∀ k, k ≤ 7 → ∀ x ∈ loopAccesses m a k, x.write = true → x = ⟨true, addr a.out, 4⟩ := by
          intro k hk x hx hxw
          induction k with
          | zero =>
            simp only [loopAccesses, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> simp_all
          | succ k ih =>
            rw [loopAccesses_succ] at hx
            split at hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl <;> simp_all
            · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
              rcases hx with h1 | hx
              · rw [h1] at hxw; cases hxw
              · exact ih (by omega) hx
        rcases hmem with h1 | hmem
        · rw [h1] at hwr; cases hwr
        · exact hloop_w a.fork.number (by cases a.fork <;> decide) acc hmem hwr
      subst hacc_w
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
      obtain ⟨j, hj, rfl⟩ := hp_acc
      rw [addr_add_nat a.out j (by unfold Fits at hfit_o; omega)]
      left
      dsimp only [spec, ComputeForkVersion.spec, writable]
      unfold Within at ⊢; unfold Fits at hfit_o
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    reads := fun p hp => by
      obtain ⟨acc, hmem, hwr, hp_acc⟩ := mem_dataBytes_iff e false evs p hp
      rw [hacc] at hmem
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      have hloop_r : ∀ k, k ≤ 7 → ∀ x ∈ loopAccesses m a k, x.write = false →
          ∃ off len, off + len ≤ configSize ∧ x = ⟨false, addr (a.config + off), len⟩ := by
        intro k hk x hx hxr
        induction k with
        | zero =>
          simp only [loopAccesses, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨0, 4, by unfold configSize; omega, rfl⟩
          · cases hxr
        | succ k ih =>
          rw [loopAccesses_succ] at hx
          split at hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨16 * (k + 1), 8, by unfold configSize; omega, rfl⟩
            · exact ⟨16 * (k + 1) - 8, 4, by unfold configSize; omega, rfl⟩
            · cases hxr
          · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
            rcases hx with h1 | hx
            · exact ⟨16 * (k + 1), 8, by unfold configSize; omega, h1⟩
            · exact ih (by omega) hx
      left
      rcases hmem with h1 | hmem
      · rw [h1] at hp_acc
        left
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat a.epoch j (by unfold Fits at hfit_e; omega)]
        unfold Within at ⊢; unfold Fits at hfit_e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        obtain ⟨off, len, hsub, rfl⟩ := hloop_r a.fork.number (by cases a.fork <;> decide) acc hmem hwr
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_acc
        obtain ⟨j, hj, rfl⟩ := hp_acc
        rw [addr_add_nat (a.config + off) j (by unfold Fits at hfit_c; omega)]
        unfold Within at ⊢; unfold Fits at hfit_c
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
    unchanged := fun p hnw _ _ => hf_nw p hnw
    rollback := fun hnz => by
      dsimp only [Contract.project] at hnz
      exact absurd hf_ok hnz
    noFailedEffects := fun _ => rfl
    calls := fun c hc => by simp [Contract.project, hcalls] at hc
    stack := by
      dsimp only [spec, ComputeForkVersion.spec, Contract.project]
      rw [hstk]; exact Nat.le_refl 0
    steps := by dsimp only [Contract.project]; exact hlen
    effects := rfl
  }, hret⟩

private theorem u64At_eq_of_readable {m₁ m₂ : Lantern.Reference.Memory} {a : Nat}
    (hagree : ∀ p, Within a 8 p → m₁ p = m₂ p) (hfit : Fits a 8) :
    u64At m₁ a = u64At m₂ a := by
  unfold u64At
  have hle : ∀ n off, off + n ≤ 8 →
      readLE m₁ (a + off) n = readLE m₂ (a + off) n := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro off hbound
      unfold readLE Lantern.Reference.byteAt
      have hp : m₁ (addr (a + off)) = m₂ (addr (a + off)) := by
        apply hagree
        unfold Within at ⊢; unfold Fits at hfit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hp, show a + off + 1 = a + (off + 1) by omega, ih (off + 1) (by omega)]
  exact hle 8 0 (by omega)

private theorem loopAccesses_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j)) :
    ∀ k, k ≤ 7 → loopAccesses m₁ a k = loopAccesses m₂ a k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [loopAccesses_succ, loopAccesses_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · congr 1; exact loopAccesses_eq_of_agree m₁ m₂ a heq_ep heq_cfg k (by omega)

private theorem loopSteps_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch)
    (heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j)) :
    ∀ k, k ≤ 7 → loopSteps m₁ a k = loopSteps m₂ a k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [loopSteps_succ, loopSteps_succ, heq_ep, heq_cfg (k + 1) hk]
    split
    · rfl
    · congr 1; exact loopSteps_eq_of_agree m₁ m₂ a heq_ep heq_cfg k (by omega)

private theorem publicTrace_aux (e₁ e₂ : Contract.Env) (m₁ m₂ : Lantern.Reference.Memory)
    (a : Args) (f₁ f₂ : Arm64.State) (r₁ r₂ : Contract.Run)
    (hent₁ : spec.entry m₁ a) (hent₂ : spec.entry m₂ a)
    (hadm₁ : machine.admissible e₁ m₁ a) (hadm₂ : machine.admissible e₂ m₂ a)
    (hpub : SamePublic e₁ e₂)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex₁ : Exec e₁ f₁ r₁) (hex₂ : Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hadm₁ with ⟨⟨_hfix1, hadm1⟩, hvm1⟩
  rcases hadm₂ with ⟨⟨_hfix2, hadm2⟩, hvm2⟩
  rcases hex₁ with ⟨evs1', hw1', rfl⟩
  rcases hex₂ with ⟨evs2', hw2', rfl⟩
  obtain ⟨hbase, htb, _heoff, hsb, _hpc, hsp, _hreg⟩ := hpub
  obtain ⟨_f1', evs1, hwalk1, hacc1, hlen1, _hlen1, _, _, _, hcalls1, _, _⟩ :=
    eval_fn e₁ m₁ a hent₁ hvm1 hadm1
  obtain ⟨_f2', evs2, hwalk2, hacc2, hlen2, _hlen2, _, _, _, hcalls2, _, _⟩ :=
    eval_fn e₂ m₂ a hent₂ hvm2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk2 hw2'

  have heq_ep : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_readable (fun p hp => hnonsec p (Or.inl hp) False.elim) hent₁.2.1
  have heq_cfg : ∀ j, j ≤ 7 → u64At m₁ (a.config + 16 * j) = u64At m₂ (a.config + 16 * j) := by
    intro j hj
    have hfit_c : Fits a.config configSize := hent₁.2.2.2.1
    have hj7 : 16 * j + 8 ≤ 1928 := by omega
    have hfit_j : Fits (a.config + 16 * j) 8 := by
      unfold Fits at hfit_c ⊢; unfold configSize at hfit_c; omega
    exact u64At_eq_of_readable (fun p hp => by
      apply hnonsec p
      · right; unfold Within at hp ⊢; unfold configSize; omega
      · exact False.elim) hfit_j

  have hacc_eq : evs1.flatMap Event.accesses = evs2.flatMap Event.accesses := by
    rw [hacc1, hacc2, loopAccesses_eq_of_agree m₁ m₂ a heq_ep heq_cfg a.fork.number (by cases a.fork <;> decide)]
  have hdb : ∀ b, Contract.dataBytes e₁ b evs1 = Contract.dataBytes e₂ b evs2 := fun b =>
    dataBytes_eq_of_accesses e₁ e₂ b evs1 evs2 hacc_eq hbase htb hsb hsp

  have hlen_eq : evs1.length = evs2.length := by
    rw [hlen1, hlen2, loopSteps_eq_of_agree m₁ m₂ a heq_ep heq_cfg a.fork.number (by cases a.fork <;> decide)]
  dsimp only [Contract.project]
  exact ⟨hdb false, hdb true, by rw [hcalls1, hcalls2], rfl, hlen_eq⟩

theorem publicTrace : spec.PublicTrace machine := publicTrace_aux

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, .phase0, 0x20000, 0x30000, 0x40000⟩
  let base : BitVec 64 := 0x1000#64
  let prog := Arm64.Program.ofWords base words0.toList
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if h : base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length then
          some (some Perm.rx, prog.code[p.toNat - base.toNat]'(by omega))
        else if 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 then
          some (some Perm.ro, 0#8)
        else if 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize then
          some (some Perm.ro, 0#8)
        else if 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 4 then
          some (some Perm.rw, 0#8)
        else none }
  let regs0 : Arm64.RegFile :=
    (((Arm64.RegFile.empty.write 0#5 0x20000#64).write 1#5 0x30000#64).write 2#5 0x40000#64)
  let s : Arm64.State :=
    { regs := regs0
      sp := 0x10000#64
      pc := base
      mem := mem
      status := .Running }
  let e : Contract.Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 4 * words0.size
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hlen : prog.code.length = 52 := by
    change (Arm64.Program.ofWords base words0.toList).code.length = 52
    rw [ofWords_code_length]; decide
  have hloaded : prog.CodeLoaded mem := by
    have hcl := mkCodeMem_codeLoaded base words0 (by decide) (by decide)
    rw [Arm64.Program.CodeLoaded] at hcl ⊢
    obtain ⟨halign, hfit, hcells⟩ := hcl
    refine ⟨halign, hfit, fun i hi => ?_⟩
    have hi52 : i < 52 := by rw [← hlen]; exact hi
    have hbase_eq : prog.base = base := rfl
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
      rw [hbase_eq, BitVec.toNat_add]
      have hbt : base.toNat = 0x1000 := rfl
      have hi64 : i < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64, hbt]
      omega
    have hcond : base.toNat ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < base.toNat + prog.code.length := by
      rw [haddr]; exact ⟨Nat.le_add_right _ _, by omega⟩
    have hidx : (prog.base + BitVec.ofNat 64 i).toNat - base.toNat = i := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) = some (some Perm.rx, prog.code[i]) := by
      dsimp only [mem]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [hidx]
      rfl
    change mem.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
      mem.perm (prog.base + BitVec.ofNat 64 i) = some Perm.rx ∧
      mem.isLazyFree (prog.base + BitVec.ofNat 64 i) = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact ⟨trivial, rfl, rfl⟩
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨e, fun p => mem.read8 p, a,
    ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart configSize; dsimp [a]; omega⟩,
    ⟨⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], him⟩, ?_⟩,
    ⟨⟨none, .mainnet, some .phase0, 0⟩, by simp [variants], rfl, rfl, him⟩⟩
  refine
    { loaded := hloaded
      placed := by rw [show e.textBytes = 52 from by decide]; decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := fun i hi => by
        have hi3 : i < 3 := by simpa [argsList, ComputeForkVersion.argsList] using hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [e, s, regs0, argReg, argsList, ComputeForkVersion.argsList, a,
            Arm64.State.readReg64, Arm64.RegFile.write, Arm64.RegFile.read] <;> decide
      argFit := fun x hx => by
        simp only [argsList, ComputeForkVersion.argsList, a,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      dataApart := fun p hw hc => by
        change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 4 at hw
        unfold Contract.image Within at hc
        dsimp only [e, base] at hc
        change 0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52 at hc
        omega
      stackPerm := fun p hp => by simp [Contract.stack, e, s] at hp; omega
      readPerm := fun p hp => by
        rcases hp with he | hc
        · change 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8 at he
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [hnot_code, he]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
        · change 0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize at hc
          have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
            rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
          have hnot_e : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
          have hcell : mem.cells p = some (some Perm.ro, 0#8) := by
            dsimp only [mem]; simp [hnot_code, hnot_e, hc]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide
      writePerm := fun p hp => by
        change 0x40000 ≤ p.toNat ∧ p.toNat < 0x40000 + 4 at hp
        have hnot_code : ¬(base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + prog.code.length) := by
          rw [hlen]; change ¬(0x1000 ≤ p.toNat ∧ p.toNat < 0x1000 + 52); omega
        have hnot_e : ¬(0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 8) := by omega
        have hnot_c : ¬(0x30000 ≤ p.toNat ∧ p.toNat < 0x30000 + configSize) := by
          dsimp only [configSize]; omega
        have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
          dsimp only [mem]; simp [hnot_code, hnot_e, hnot_c, hp]
        dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
          Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
        rw [hcell]; decide }

end Lantern.Proofs.ARM64.lantern_compute_fork_version

namespace Lantern.ARM64.lantern_compute_fork_version

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeForkVersion.Args :=
  Lantern.Proofs.ARM64.lantern_compute_fork_version.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeForkVersion.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_compute_fork_version.stepBound

theorem equal :
    Lantern.Reference.ComputeForkVersion.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_compute_fork_version.equal

theorem publicTrace :
    Lantern.Reference.ComputeForkVersion.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_compute_fork_version.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeForkVersion.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_compute_fork_version.nonVacuity

end Lantern.ARM64.lantern_compute_fork_version
