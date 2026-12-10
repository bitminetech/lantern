import LanternReference.U256Lo
import LanternModels.X86_64.lantern_u256_loImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
Formal verification of `lantern_u256_lo` on x86-64 (`x86-64-v1`),
across `bellatrix` (`mainnet` and `minimal`) and all 3 OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_u256_lo

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_u256_lo
open Lantern.Reference
open Lantern.Reference.U256Lo
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.U256Lo.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 27

private def i0  : Instr := ⟨.mov .d (.reg .rcx false) (.imm 0x18#64), 5⟩
private def i5  : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rdi, index := some .rcx }), 4⟩
private def i9  : Instr := ⟨.bin .cmp .q (.reg .rax false) (.mem { base := some .rsi, index := some .rcx }), 4⟩
private def i13 : Instr := ⟨.jcc .b 11#64, 2⟩
private def i15 : Instr := ⟨.jcc .a 6#64, 2⟩
private def i17 : Instr := ⟨.bin .sub .q (.reg .rcx false) (.imm 8#64), 4⟩
private def i21 : Instr := ⟨.jcc .ae 0xffffffffffffffee#64, 2⟩
private def i23 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i25 : Instr := ⟨.ret, 1⟩
private def i26 : Instr := ⟨.mov .d (.reg .rax false) (.imm 1#64), 5⟩
private def i31 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 5  => some i5
  | 9  => some i9
  | 13 => some i13
  | 15 => some i15
  | 17 => some i17
  | 21 => some i21
  | 23 => some i23
  | 25 => some i25
  | 26 => some i26
  | 31 => some i31
  | _  => none

def HasImage (e : Contract.Env) (_v : Variant) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 32 := by decide

/-! ## Memory & BitVec Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem readN_toNat_eq (mem : Mem) (m : Lantern.Reference.Memory) (hm : ∀ p, mem.read p = m p) :
    ∀ (n : Nat) (_h : n ≤ 8) (a : Nat),
      (mem.readN (addr a) n).toNat = readLE m a n
  | 0, _, _ => by simp [Mem.readN, readLE]
  | n + 1, hn, a => by
    have ih := readN_toNat_eq mem m hm n (by omega) (a + 1)
    have hlt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 2 ^ 56 := by
      have : n ≤ 7 := by omega
      calc 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        _ ≤ 2 ^ (8 * 7) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 56 := by decide
    have hByte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      rw [hm (addr a)]; rfl
    have hAddr : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hShift : ((mem.readN (addr (a + 1)) n) <<< 8).toNat = 256 * readLE m (a + 1) n := by
      simp only [BitVec.toNat_shiftLeft, ih, Nat.shiftLeft_eq]
      rw [show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hOr : (((mem.readN (addr (a + 1)) n) <<< 8) ||| (mem.read (addr a)).setWidth 64).toNat =
        ((mem.readN (addr (a + 1)) n) <<< 8).toNat + (mem.read (addr a)).toNat := by
      have hByteLt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
      have hSW : ((mem.read (addr a)).setWidth 64).toNat = (mem.read (addr a)).toNat := by
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : (mem.read (addr a)).toNat < 2 ^ 64)]
      have hLoZero : ∀ i < 8, ((mem.readN (addr (a + 1)) n) <<< 8).getLsbD i = false := by
        intro i hi
        simp [BitVec.getLsbD_shiftLeft, hi]
      have hHiZero : ∀ i ≥ 8, ((mem.read (addr a)).setWidth 64).getLsbD i = false := by
        intro i hi
        have h1 : (mem.read (addr a)).getLsbD i = false :=
          BitVec.getLsbD_of_ge (mem.read (addr a)) i hi
        by_cases h64 : i < 64
        · simp [h64, h1]
        · exact BitVec.getLsbD_of_ge _ i (by omega)
      have hAnd0 : ((mem.readN (addr (a + 1)) n) <<< 8) &&& ((mem.read (addr a)).setWidth 64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases h8 : i < 8
        · simp [hLoZero i h8]
        · simp [hHiZero i (by omega)]
      have hAdd := BitVec.add_eq_or_of_and_eq_zero ((mem.readN (addr (a + 1)) n) <<< 8)
        ((mem.read (addr a)).setWidth 64) hAnd0
      rw [← hAdd, BitVec.toNat_add, hSW, hShift, Nat.mod_eq_of_lt (by omega)]
    simp only [Mem.readN, readLE]
    rw [hAddr, hOr, hShift, hByte]
    omega

private theorem readSize_q_toNat_eq (mem : Mem) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read p = m p) (a : Nat) :
    (mem.readSize .q (addr a)).toNat = u64At m a :=
  readN_toNat_eq mem m hm 8 (by omega) a

/-! ## Per-Instruction Step Lemmas -/

private theorem step_mov_ecx_24 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = 24#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i0 = ⟨.mov .d (.reg .rcx false) (.imm 0x18#64), 5⟩ from rfl]
  rw [step_mov_reg_imm .d .rcx 0x18#64 hL]
  have hv : Value.writeView .d (s.regs.get .rcx) (Value.trunc .d 0x18#64) = 24#64 := by
    simp [Value.writeView, Value.trunc]; decide
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [hv]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_rax_load (s : Cpu) (hlive : s.ms = none) :
    let ea := s.regs.get .rdi + s.regs.get .rcx
    let s' := X86.step i5 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q ea ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i5 = ⟨.mov .q (.reg .rax false) (.mem { base := some .rdi, index := some .rcx }), 4⟩ from rfl]
  rw [step_mov_reg_mem .q .rax { base := some .rdi, index := some .rcx } hL rfl]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Ea.addr, Ea.offset, Scale.toVal, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_cmp_rsi_rax (s : Cpu) (hlive : s.ms = none) :
    let lhs := s.regs.get .rax
    let rhs := s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)
    let s' := X86.step i9 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (lhs.toNat < rhs.toNat) ∧
    s'.flags.zf = decide (lhs = rhs) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i9 s =
      (s.setFlags (Flags.sub .q (s.regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .rcx)) s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i9, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Scale.toVal, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [Flags.sub, Flags.subCF, uval_q]
  · simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult,
      Flags.subResult, Value.isZero, trunc_q]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨fun h => by bv_omega, fun h => by rw [h]; bv_omega⟩

private theorem step_jcc_b (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 11#64) = true) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 11#64 else s.rip + 2#64) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i13 = ⟨.jcc .b 11#64, 2⟩ from rfl]
  rw [step_jcc .b 11#64 hL (fun h => hcan (by simpa [Cc.eval] using h))]
  refine ⟨hlive, rfl, ?_, rfl, rfl⟩
  cases hcf : s.flags.cf <;> simp [Cc.eval, hcf]

private theorem step_jcc_a (s : Cpu) (hlive : s.ms = none)
    (hcan : (!s.flags.cf && !s.flags.zf) = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf && !s.flags.zf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i15 = ⟨.jcc .a 6#64, 2⟩ from rfl]
  rw [step_jcc .a 6#64 hL (fun h => hcan (by simpa [Cc.eval] using h))]
  refine ⟨hlive, rfl, ?_, rfl, rfl⟩
  cases hcf : s.flags.cf <;> cases hzf : s.flags.zf <;> simp [Cc.eval, hcf, hzf]

private theorem step_sub_rcx_8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rcx).toNat < 8) ∧
    s'.regs.get .rcx = s.regs.get .rcx - 8#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i17 = ⟨.bin .sub .q (.reg .rcx false) (.imm 8#64), 4⟩ from rfl]
  rw [step_sub_reg_imm .q .rcx 8#64 hL]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.subCF, getReg_q, uval_q]
  · simp [Flags.subResult, getReg_q, Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_jcc_ae (s : Cpu) (hlive : s.ms = none)
    (hcan : !s.flags.cf = true → canonical (s.rip + 2#64 + 0xffffffffffffffee#64) = true) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if !s.flags.cf then s.rip + 2#64 + 0xffffffffffffffee#64 else s.rip + 2#64) ∧
    s'.flags = s.flags ∧ s'.regs = s.regs := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i21 = ⟨.jcc .ae 0xffffffffffffffee#64, 2⟩ from rfl]
  rw [step_jcc .ae 0xffffffffffffffee#64 hL (fun h => hcan (by simpa [Cc.eval] using h))]
  refine ⟨hlive, rfl, ?_, rfl, rfl⟩
  cases hcf : s.flags.cf <;> simp [Cc.eval, hcf]

private theorem step_xor_eax_0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i23 = ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ from rfl]
  rw [step_xor_reg_reg .d .rax .rax hL]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Value.trunc]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_eax_1 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i26 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 1#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : Live s := by simp [Live, hlive]
  rw [show i26 = ⟨.mov .d (.reg .rax false) (.imm 1#64), 5⟩ from rfl]
  rw [step_mov_reg_imm .d .rax 1#64 hL]
  have hv : Value.writeView .d (s.regs.get .rax) (Value.trunc .d 1#64) = 1#64 := by
    simp [Value.writeView, Value.trunc]; decide
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [hv]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hL : Live s := by simp [Live, hlive]
  rw [step_ret_taken hL (by simpa [Cpu.readMem] using hcan)]
  refine ⟨hlive, rfl, setReg_q_same s .rsp _, fun g hg => setReg_q_ne s .rsp g _ hg, rfl, rfl⟩

/-! ## Trace Projection & Public-Trace Helpers -/

private def nonStackCodeFilter (e : Contract.Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Contract.stack e p)) && !(decide (Contract.code e p))

private theorem nonStackCodeFilter_eq (e₁ e₂ : Contract.Env)
    (hbase : e₁.base = e₂.base) (hsz : e₁.textSize = e₂.textSize)
    (hbnd : e₁.bound = e₂.bound) (hrsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) :
    nonStackCodeFilter e₁ = nonStackCodeFilter e₂ := by
  funext p
  simp only [nonStackCodeFilter]
  have hs : Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    simp [Contract.stack, Contract.stackLow, hbnd, hrsp]
  have hc : Contract.code e₁ p ↔ Contract.code e₂ p := by
    simp [Contract.code, hbase, hsz]
  simp only [decide_eq_decide.mpr hs, decide_eq_decide.mpr hc]

private theorem dataBytes_eq_filter (e : Contract.Env) (b : Bool) (obs : List (Cpu × Instr)) :
    Contract.dataBytes e b obs =
      (((accessList obs).filter (·.write == b)).flatMap DataAccess.addresses).filter
        (nonStackCodeFilter e) := rfl

private theorem rsp_diff_le_8 (r : Val) : (r + 8 - r).toNat ≤ 8 := by bv_omega

private def acc8Addrs (p : Nat) : List Lantern.Reference.Address :=
  DataAccess.addresses ⟨false, addr p, 8⟩

private theorem acc8Addrs_within (base len off : Nat) (hFits : Fits base len)
    (hOff : off + 8 ≤ len) :
    ∀ p ∈ acc8Addrs (base + off), Within base len p := by
  intro p hp
  simp only [acc8Addrs, DataAccess.addresses, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  rw [addr_add_nat]
  unfold Within
  have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hFits; omega
  simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private def limbsLoFrom : Nat → Lantern.Reference.Memory → Args → Bool
  | 0, m, x => decide (u64At m x.a < u64At m x.b)
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    if ak < bk then true
    else if bk < ak then false
    else limbsLoFrom n m x

private def limbsReadsFrom : Nat → Lantern.Reference.Memory → Args → List Lantern.Reference.Address
  | 0, _, x => acc8Addrs x.a ++ acc8Addrs x.b
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    acc8Addrs (x.a + 8 * (n + 1)) ++ acc8Addrs (x.b + 8 * (n + 1)) ++
      if ak < bk ∨ bk < ak then [] else limbsReadsFrom n m x

private def limbsStepsFrom : Nat → Lantern.Reference.Memory → Args → Nat
  | 0, m, x =>
    let a0 := u64At m x.a
    let b0 := u64At m x.b
    if a0 < b0 then 5 else if b0 < a0 then 6 else 8
  | n + 1, m, x =>
    let ak := u64At m (x.a + 8 * (n + 1))
    let bk := u64At m (x.b + 8 * (n + 1))
    if ak < bk then 5 else if bk < ak then 6 else 6 + limbsStepsFrom n m x

private theorem limbsLoFrom_3_eq (m : Lantern.Reference.Memory) (x : Args) :
    limbsLoFrom 3 m x = u256Lo m x := by
  rw [u256Lo_eq_limbsLo]
  simp [limbsLoFrom, limbsLo]

private theorem limbsStepsFrom_le : ∀ (n : Nat) (m : Lantern.Reference.Memory) (x : Args),
    limbsStepsFrom n m x ≤ 6 * n + 8
  | 0, m, x => by
    unfold limbsStepsFrom; dsimp only
    split
    · omega
    · split <;> omega
  | n + 1, m, x => by
    have ih := limbsStepsFrom_le n m x
    unfold limbsStepsFrom; dsimp only
    split
    · omega
    · split <;> omega

private theorem limbsReadsFrom_readable : ∀ (n : Nat) (_hn : n ≤ 3) (m : Lantern.Reference.Memory)
    (x : Args) (_hent : spec.entry m x) (p : Lantern.Reference.Address),
    p ∈ limbsReadsFrom n m x → spec.readable m x p
  | 0, _, m, x, hent, p, hp => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    simp only [limbsReadsFrom, List.mem_append] at hp
    rcases hp with hp | hp
    · exact Or.inl (acc8Addrs_within x.a 32 0 ha_fit (by omega) p (by simpa using hp))
    · exact Or.inr (acc8Addrs_within x.b 32 0 hb_fit (by omega) p (by simpa using hp))
  | n + 1, hn, m, x, hent, p, hp => by
    have hent' := hent
    rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    simp only [limbsReadsFrom, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact Or.inl (acc8Addrs_within x.a 32 (8 * (n + 1)) ha_fit (by omega) p hp)
    · exact Or.inr (acc8Addrs_within x.b 32 (8 * (n + 1)) hb_fit (by omega) p hp)
    · split at hp
      · simp at hp
      · exact limbsReadsFrom_readable n (by omega) m x hent p hp

private theorem u64At_congr {m₁ m₂ : Lantern.Reference.Memory} (base len off : Nat)
    (hFits : Fits base len) (hOff : off + 8 ≤ len)
    (h : ∀ p, Within base len p → m₁ p = m₂ p) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  have hb : ∀ j < 8, byteAt m₁ (base + off + j) = byteAt m₂ (base + off + j) := by
    intro j hj
    apply congrArg (fun b => (⟨b⟩ : UInt8))
    apply h
    unfold Within
    have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hFits; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  have b0 : byteAt m₁ (base + off) = byteAt m₂ (base + off) := by simpa using hb 0 (by omega)
  have b1 : byteAt m₁ (base + off + 1) = byteAt m₂ (base + off + 1) := hb 1 (by omega)
  have b2 : byteAt m₁ (base + off + 2) = byteAt m₂ (base + off + 2) := hb 2 (by omega)
  have b3 : byteAt m₁ (base + off + 3) = byteAt m₂ (base + off + 3) := hb 3 (by omega)
  have b4 : byteAt m₁ (base + off + 4) = byteAt m₂ (base + off + 4) := hb 4 (by omega)
  have b5 : byteAt m₁ (base + off + 5) = byteAt m₂ (base + off + 5) := hb 5 (by omega)
  have b6 : byteAt m₁ (base + off + 6) = byteAt m₂ (base + off + 6) := hb 6 (by omega)
  have b7 : byteAt m₁ (base + off + 7) = byteAt m₂ (base + off + 7) := hb 7 (by omega)
  simp only [u64At, readLE, Nat.add_assoc] at *
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

private theorem limbsFrom_congr : ∀ (n : Nat) (_hn : n ≤ 3) {m₁ m₂ : Lantern.Reference.Memory}
    {a : Args} (_hent : spec.entry m₁ a) (_hmem : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p),
    limbsReadsFrom n m₁ a = limbsReadsFrom n m₂ a ∧ limbsStepsFrom n m₁ a = limbsStepsFrom n m₂ a
  | 0, _, m₁, m₂, a, hent, hmem => by
    rcases hent with ⟨_, ha_fit, _, hb_fit⟩
    have ha0 : u64At m₁ a.a = u64At m₂ a.a := by
      simpa using u64At_congr a.a 32 0 ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb0 : u64At m₁ a.b = u64At m₂ a.b := by
      simpa using u64At_congr a.b 32 0 hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha0, hb0]
  | n + 1, hn, m₁, m₂, a, hent, hmem => by
    have hent' := hent
    rcases hent' with ⟨_, ha_fit, _, hb_fit⟩
    have ih := limbsFrom_congr n (by omega) hent hmem
    have ha : u64At m₁ (a.a + 8 * (n + 1)) = u64At m₂ (a.a + 8 * (n + 1)) :=
      u64At_congr a.a 32 (8 * (n + 1)) ha_fit (by omega) (fun p hp => hmem p (Or.inl hp))
    have hb : u64At m₁ (a.b + 8 * (n + 1)) = u64At m₂ (a.b + 8 * (n + 1)) :=
      u64At_congr a.b 32 (8 * (n + 1)) hb_fit (by omega) (fun p hp => hmem p (Or.inr hp))
    simp [limbsReadsFrom, limbsStepsFrom, ha, hb, ih.1, ih.2]

/-! ## Exit Tails (`ret` returning 0 or 1) -/

private theorem eval_ret0 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (hFetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hLoad : bytesLoaded bytes0 e.base e.cpu.mem)
    (s : Cpu) (hs_live : s.ms = none) (hs_mem : s.mem = e.cpu.mem)
    (hs_rip : s.rip = e.base + 23#64) (hs_df : s.flags.df = false)
    (hs_rsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs_pres : ∀ r ∈ sysvCalleeSaved, s.regs.get r = e.cpu.regs.get r) :
    ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
      (f.regs.get .rax).toNat = 0 ∧ f.mem = e.cpu.mem ∧
      Returned e f ∧
      (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
      ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
        (nonStackCodeFilter e)) = [] ∧
      ((accessList (observe s (tr.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
        (nonStackCodeFilter e)) = [] ∧
      tr.length = 2 := by
  have hf0 : e.fetch s = some i23 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 23 i23 (hs_mem ▸ hLoad) hs_rip rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i23 s := ⟨_, rfl⟩
  have hst1 := step_xor_eax_0 s hs_live
  rw [← hs1_eq] at hst1
  have hs1_live : s1.ms = none := hst1.1
  have hs1_mem : s1.mem = e.cpu.mem := hst1.2.1.trans hs_mem
  have hs1_rip : s1.rip = e.base + 25#64 := by rw [hst1.2.2.1, hs_rip, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = false := hst1.2.2.2.1.trans hs_df
  have hs1_rax : s1.regs.get .rax = 0#64 := hst1.2.2.2.2.1
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp :=
    (hst1.2.2.2.2.2 .rsp (by decide)).trans hs_rsp
  have hs1_pres : ∀ r ∈ sysvCalleeSaved, s1.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hne : r ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hst1.2.2.2.2.2 r hne).trans (hs_pres r hr)
  have hf1 : e.fetch s1 = some i25 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 25 i25 (hs1_mem ▸ hLoad) hs1_rip rfl (by decide)
  have hcan : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hs1_mem, hs1_rsp]; exact hadm.returnCanonical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i25 s1 := ⟨_, rfl⟩
  have hst2 := step_ret s1 hs1_live hcan
  change f = X86.step ⟨.ret, 1⟩ s1 at hf_eq
  rw [← hf_eq] at hst2
  have hret := ret_accesses_filtered e s1 i25 rfl (by omega) (by omega) hs1_rsp
  have hobs : observe s ([(s.rip, i23), (s1.rip, i25)].map Prod.snd) = [(s, i23), (s1, i25)] := by
    simp [observe, hs1_eq]
  have ha23 : accessOf i23 s = [] := by simp [accessOf, i23, dataAccesses, operandAccess]
  refine ⟨f, [(s.rip, i23), (s1.rip, i25)], ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact .step hs_live hf0 (hs1_eq ▸ .step hs1_live hf1 (hf_eq ▸ .nil f))
  · have hne : (.rax : GPR) ≠ .rsp := by decide
    rw [hst2.2.2.2.1 .rax hne, hs1_rax]; rfl
  · exact hst2.2.2.2.2.1.trans hs1_mem
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hst2.2.1, hs1_mem, hs1_rsp]
    · rw [hst2.2.2.1, hs1_rsp]
    · intro r hr
      have hne : r ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hst2.2.2.2.1 r hne).trans (hs1_pres r hr)
    · exact hst2.2.2.2.2.2.trans hs1_df
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hs_rsp]; exact rsp_diff_le_8 _
    · rw [hs1_rsp]; exact rsp_diff_le_8 _
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  · rw [hobs]
    unfold nonStackCodeFilter
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, ha23, List.nil_append, List.append_nil]
    exact hret.2
  · rw [hobs]
    unfold nonStackCodeFilter
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, ha23, List.nil_append, List.append_nil]
    exact hret.1

private theorem eval_ret1 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (hFetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hLoad : bytesLoaded bytes0 e.base e.cpu.mem)
    (s : Cpu) (hs_live : s.ms = none) (hs_mem : s.mem = e.cpu.mem)
    (hs_rip : s.rip = e.base + 26#64) (hs_df : s.flags.df = false)
    (hs_rsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs_pres : ∀ r ∈ sysvCalleeSaved, s.regs.get r = e.cpu.regs.get r) :
    ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
      (f.regs.get .rax).toNat = 1 ∧ f.mem = e.cpu.mem ∧
      Returned e f ∧
      (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
      (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
      ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
        (nonStackCodeFilter e)) = [] ∧
      ((accessList (observe s (tr.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
        (nonStackCodeFilter e)) = [] ∧
      tr.length = 2 := by
  have hf0 : e.fetch s = some i26 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 26 i26 (hs_mem ▸ hLoad) hs_rip rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i26 s := ⟨_, rfl⟩
  have hst1 := step_mov_eax_1 s hs_live
  rw [← hs1_eq] at hst1
  have hs1_live : s1.ms = none := hst1.1
  have hs1_mem : s1.mem = e.cpu.mem := hst1.2.1.trans hs_mem
  have hs1_rip : s1.rip = e.base + 31#64 := by rw [hst1.2.2.1, hs_rip, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = false := hst1.2.2.2.1.trans hs_df
  have hs1_rax : s1.regs.get .rax = 1#64 := hst1.2.2.2.2.1
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp :=
    (hst1.2.2.2.2.2 .rsp (by decide)).trans hs_rsp
  have hs1_pres : ∀ r ∈ sysvCalleeSaved, s1.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hne : r ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hst1.2.2.2.2.2 r hne).trans (hs_pres r hr)
  have hf1 : e.fetch s1 = some i31 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 31 i31 (hs1_mem ▸ hLoad) hs1_rip rfl (by decide)
  have hcan : canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true := by
    rw [hs1_mem, hs1_rsp]; exact hadm.returnCanonical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = X86.step i31 s1 := ⟨_, rfl⟩
  have hst2 := step_ret s1 hs1_live hcan
  change f = X86.step ⟨.ret, 1⟩ s1 at hf_eq
  rw [← hf_eq] at hst2
  have hret := ret_accesses_filtered e s1 i31 rfl (by omega) (by omega) hs1_rsp
  have hobs : observe s ([(s.rip, i26), (s1.rip, i31)].map Prod.snd) = [(s, i26), (s1, i31)] := by
    simp [observe, hs1_eq]
  have ha26 : accessOf i26 s = [] := by simp [accessOf, i26, dataAccesses, operandAccess]
  refine ⟨f, [(s.rip, i26), (s1.rip, i31)], ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact .step hs_live hf0 (hs1_eq ▸ .step hs1_live hf1 (hf_eq ▸ .nil f))
  · have hne : (.rax : GPR) ≠ .rsp := by decide
    rw [hst2.2.2.2.1 .rax hne, hs1_rax]; rfl
  · exact hst2.2.2.2.2.1.trans hs1_mem
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hst2.2.1, hs1_mem, hs1_rsp]
    · rw [hst2.2.2.1, hs1_rsp]
    · intro r hr
      have hne : r ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hst2.2.2.2.1 r hne).trans (hs1_pres r hr)
    · exact hst2.2.2.2.2.2.trans hs1_df
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hs_rsp]; exact rsp_diff_le_8 _
    · rw [hs1_rsp]; exact rsp_diff_le_8 _
  · intro x hx
    rw [hobs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  · rw [hobs]
    unfold nonStackCodeFilter
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, ha26, List.nil_append, List.append_nil]
    exact hret.2
  · rw [hobs]
    unfold nonStackCodeFilter
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, ha26, List.nil_append, List.append_nil]
    exact hret.1

/-! ## Single Loop Iteration Lemma (`k ∈ {0, 8, 16, 24}`) -/

private theorem eval_iter (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (hFetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hLoad : bytesLoaded bytes0 e.base e.cpu.mem)
    (k : Nat) (hk : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24)
    (s : Cpu) (hs_live : s.ms = none) (hs_mem : s.mem = e.cpu.mem)
    (hs_rip : s.rip = e.base + 5#64) (hs_df : s.flags.df = false)
    (hs_rdi : s.regs.get .rdi = addr a.a) (hs_rsi : s.regs.get .rsi = addr a.b)
    (hs_rcx : s.regs.get .rcx = BitVec.ofNat 64 k)
    (hs_rsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hs_pres : ∀ r ∈ sysvCalleeSaved, s.regs.get r = e.cpu.regs.get r) :
    let ak := u64At m (a.a + k)
    let bk := u64At m (a.b + k)
    (ak < bk →
      ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
        (f.regs.get .rax).toNat = 1 ∧ f.mem = e.cpu.mem ∧
        Returned e f ∧
        (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
          (nonStackCodeFilter e)) = [] ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
          (nonStackCodeFilter e)) = (acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k)).filter (nonStackCodeFilter e) ∧
        tr.length = 5) ∧
    (bk < ak →
      ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
        (f.regs.get .rax).toNat = 0 ∧ f.mem = e.cpu.mem ∧
        Returned e f ∧
        (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
          (nonStackCodeFilter e)) = [] ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
          (nonStackCodeFilter e)) = (acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k)).filter (nonStackCodeFilter e) ∧
        tr.length = 6) ∧
    (ak = bk →
      (k = 0 →
        ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
          (f.regs.get .rax).toNat = 0 ∧ f.mem = e.cpu.mem ∧
          Returned e f ∧
          (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
          (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
          ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
            (nonStackCodeFilter e)) = [] ∧
          ((accessList (observe s (tr.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
            (nonStackCodeFilter e)) = (acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k)).filter (nonStackCodeFilter e) ∧
          tr.length = 8) ∧
      (k ≠ 0 →
        ∃ s' pre, Run e.fetch s pre s' ∧
          s' = List.foldl (fun cpu i => X86.step i cpu) s (pre.map Prod.snd) ∧
          (∀ x ∈ pre, isReturn x.2 = false ∧ isCall x.2 = false) ∧
          s'.ms = none ∧ s'.mem = e.cpu.mem ∧
          s'.rip = e.base + 5#64 ∧ s'.flags.df = false ∧
          s'.regs.get .rdi = addr a.a ∧ s'.regs.get .rsi = addr a.b ∧
          s'.regs.get .rcx = BitVec.ofNat 64 (k - 8) ∧
          s'.regs.get .rsp = e.cpu.regs.get .rsp ∧
          (∀ r ∈ sysvCalleeSaved, s'.regs.get r = e.cpu.regs.get r) ∧
          (∀ x ∈ observe s (pre.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
          (∀ x ∈ observe s (pre.map Prod.snd), isCall x.2 = false) ∧
          ((accessList (observe s (pre.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
            (nonStackCodeFilter e)) = [] ∧
          ((accessList (observe s (pre.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
            (nonStackCodeFilter e)) = (acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k)).filter (nonStackCodeFilter e) ∧
          pre.length = 6)) := by
  have hk_lt : k < 2 ^ 64 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have ha_ea : s.regs.get .rdi + s.regs.get .rcx = addr (a.a + k) := by
    rw [hs_rdi, hs_rcx, addr_add_nat]
  have hb_ea : s.regs.get .rsi + s.regs.get .rcx = addr (a.b + k) := by
    rw [hs_rsi, hs_rcx, addr_add_nat]
  -- Step 1: i5 at offset 5 -> offset 9
  have hf5 : e.fetch s = some i5 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 5 i5 (hs_mem ▸ hLoad) hs_rip rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i5 s := ⟨_, rfl⟩
  have hst1 := step_mov_rax_load s hs_live
  rw [← hs1_eq] at hst1
  have hs1_live : s1.ms = none := hst1.1
  have hs1_mem : s1.mem = e.cpu.mem := hst1.2.1.trans hs_mem
  have hs1_rip : s1.rip = e.base + 9#64 := by rw [hst1.2.2.1, hs_rip, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = false := hst1.2.2.2.1.trans hs_df
  have hs1_rax : s1.regs.get .rax = e.cpu.mem.readSize .q (addr (a.a + k)) := by
    rw [hst1.2.2.2.2.1, ha_ea, hs_mem]
  have hs1_rax_toNat : (s1.regs.get .rax).toNat = u64At m (a.a + k) := by
    rw [hs1_rax]; exact readSize_q_toNat_eq e.cpu.mem m hadm.memory (a.a + k)
  have hs1_rdi : s1.regs.get .rdi = addr a.a := (hst1.2.2.2.2.2 .rdi (by decide)).trans hs_rdi
  have hs1_rsi : s1.regs.get .rsi = addr a.b := (hst1.2.2.2.2.2 .rsi (by decide)).trans hs_rsi
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 k := (hst1.2.2.2.2.2 .rcx (by decide)).trans hs_rcx
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := (hst1.2.2.2.2.2 .rsp (by decide)).trans hs_rsp
  have hs1_pres : ∀ r ∈ sysvCalleeSaved, s1.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hne : r ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hst1.2.2.2.2.2 r hne).trans (hs_pres r hr)
  -- Step 2: i9 at offset 9 -> offset 13
  have hf9 : e.fetch s1 = some i9 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 9 i9 (hs1_mem ▸ hLoad) hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i9 s1 := ⟨_, rfl⟩
  have hst2 := step_cmp_rsi_rax s1 hs1_live
  rw [← hs2_eq] at hst2
  have hs2_live : s2.ms = none := hst2.1
  have hs2_mem : s2.mem = e.cpu.mem := hst2.2.1.trans hs1_mem
  have hs2_rip : s2.rip = e.base + 13#64 := by rw [hst2.2.2.1, hs1_rip, BitVec.add_assoc]; rfl
  have hs2_df : s2.flags.df = false := hst2.2.2.2.1.trans hs1_df
  have hs2_regs : s2.regs = s1.regs := hst2.2.2.2.2.2.2
  have hb_ea1 : s1.regs.get .rsi + s1.regs.get .rcx = addr (a.b + k) := by
    rw [hs1_rsi, hs1_rcx, addr_add_nat]
  have hrhs_toNat : (s1.mem.readSize .q (s1.regs.get .rsi + s1.regs.get .rcx)).toNat = u64At m (a.b + k) := by
    rw [hs1_mem, hb_ea1]; exact readSize_q_toNat_eq e.cpu.mem m hadm.memory (a.b + k)
  have hs2_cf : s2.flags.cf = decide (u64At m (a.a + k) < u64At m (a.b + k)) := by
    rw [hst2.2.2.2.2.1, hs1_rax_toNat, hrhs_toNat]
  have hs2_zf : s2.flags.zf = decide (u64At m (a.a + k) = u64At m (a.b + k)) := by
    rw [hst2.2.2.2.2.2.1, decide_eq_decide]
    constructor
    · intro h; rw [← hs1_rax_toNat, ← hrhs_toNat, h]
    · intro h; rw [← hs1_rax_toNat, ← hrhs_toNat] at h; exact BitVec.eq_of_toNat_eq h
  -- Step 3: i13 (jb +11) at offset 13 -> 26 if cf else 15
  have hf13 : e.fetch s2 = some i13 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 13 i13 (hs2_mem ▸ hLoad) hs2_rip rfl (by decide)
  have hcan26 : s2.flags.cf = true → canonical (s2.rip + 2#64 + 11#64) = true := by
    intro _
    rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
    change canonical (e.base + BitVec.ofNat 64 26) = true
    exact bytesLoaded_canonical_at hLoad 26 (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i13 s2 := ⟨_, rfl⟩
  have hst3 := step_jcc_b s2 hs2_live hcan26
  rw [← hs3_eq] at hst3
  have hs3_live : s3.ms = none := hst3.1
  have hs3_mem : s3.mem = e.cpu.mem := hst3.2.1.trans hs2_mem
  have hs3_flags : s3.flags = s2.flags := hst3.2.2.2.1
  have hs3_df : s3.flags.df = false := hs3_flags ▸ hs2_df
  have hs3_regs : s3.regs = s1.regs := hst3.2.2.2.2.trans hs2_regs
  have ha_i5 : accessOf i5 s = [⟨false, addr (a.a + k), 8⟩] := by
    simp [accessOf, i5, dataAccesses, operandAccess, Ea.addr, Ea.offset, Scale.toVal, ha_ea]
  have ha_i9 : accessOf i9 s1 = [⟨false, addr (a.b + k), 8⟩] := by
    simp [accessOf, i9, dataAccesses, operandAccess, Ea.addr, Ea.offset, Scale.toVal, hb_ea1]
  have ha_i13 : accessOf i13 s2 = [] := by simp [accessOf, i13, dataAccesses]
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: ak < bk
    intro hlt
    have hcf : s2.flags.cf = true := by rw [hs2_cf]; exact decide_eq_true hlt
    have hs3_rip : s3.rip = e.base + 26#64 := by
      simp [hst3.2.2.1, hcf, hs2_rip, BitVec.add_assoc]
    obtain ⟨f, tr, hrun_tail, hclo_tail, hrax_tail, hmem_tail, hret_tail, hstk_tail, hcall_tail,
      hwr_tail, hrd_tail, hlen_tail⟩ :=
      eval_ret1 e m a hadm hbound hFetch hLoad s3 hs3_live hs3_mem hs3_rip hs3_df
        (hs3_regs ▸ hs1_rsp) (fun r hr => hs3_regs ▸ hs1_pres r hr)
    have hobs_pre : observe s ([(s.rip, i5), (s1.rip, i9), (s2.rip, i13)].map Prod.snd) =
        [(s, i5), (s1, i9), (s2, i13)] := by simp [observe, ← hs1_eq, ← hs2_eq]
    have hfold3 : List.foldl (fun st i => X86.step i st) s
        ([(s.rip, i5), (s1.rip, i9), (s2.rip, i13)].map Prod.snd) = s3 := by
      simp [hs1_eq, hs2_eq, hs3_eq]
    refine ⟨f, [(s.rip, i5), (s1.rip, i9), (s2.rip, i13)] ++ tr, ?_, ?_, hrax_tail, hmem_tail,
      hret_tail, ?_, ?_, ?_, ?_, ?_⟩
    · exact .step hs_live hf5 (hs1_eq ▸ .step hs1_live hf9 (hs2_eq ▸ .step hs2_live hf13 (hs3_eq ▸ hrun_tail)))
    · unfold closes; simp only [isReturn, isCall]; exact hclo_tail
    · intro x hx
      rw [List.map_append, observe_append, hobs_pre, hfold3, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [hs_rsp]; exact rsp_diff_le_8 _
        · rw [hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs2_regs, hs1_rsp]; exact rsp_diff_le_8 _
      · exact hstk_tail x hx
    · intro x hx
      rw [List.map_append, observe_append, hobs_pre, hfold3, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      · exact hcall_tail x hx
    · rw [List.map_append, observe_append, hobs_pre, hfold3,
        show accessList ([(s, i5), (s1, i9), (s2, i13)] ++ observe s3 (tr.map Prod.snd)) =
          accessList [(s, i5), (s1, i9), (s2, i13)] ++ accessList (observe s3 (tr.map Prod.snd))
        from List.flatMap_append]
      have hacc_pre : accessList [(s, i5), (s1, i9), (s2, i13)] =
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }] := by
        simp [accessList, ha_i5, ha_i9, ha_i13]
      have hacc_wr : List.filter (fun (x : DataAccess) => x.write == true)
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }] = [] := rfl
      rw [hacc_pre, List.filter_append, hacc_wr, List.nil_append]
      exact hwr_tail
    · rw [List.map_append, observe_append, hobs_pre, hfold3,
        show accessList ([(s, i5), (s1, i9), (s2, i13)] ++ observe s3 (tr.map Prod.snd)) =
          accessList [(s, i5), (s1, i9), (s2, i13)] ++ accessList (observe s3 (tr.map Prod.snd))
        from List.flatMap_append]
      have hacc_pre : accessList [(s, i5), (s1, i9), (s2, i13)] =
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }] := by
        simp [accessList, ha_i5, ha_i9, ha_i13]
      have hacc_rd : (List.filter (fun (x : DataAccess) => x.write == false)
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }]).flatMap
            DataAccess.addresses = acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k) := rfl
      rw [hacc_pre, List.filter_append, List.flatMap_append, hacc_rd, List.filter_append, hrd_tail,
        List.append_nil, List.filter_append]
    · simp [hlen_tail]
  · -- Branch 2: bk < ak
    intro hgt
    have hcf : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hzf : s2.flags.zf = false := by rw [hs2_zf]; exact decide_eq_false (by omega)
    have hs3_rip : s3.rip = e.base + 15#64 := by
      simp [hst3.2.2.1, hcf, hs2_rip, BitVec.add_assoc]
    have hf15 : e.fetch s3 = some i15 := by
      rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 15 i15 (hs3_mem ▸ hLoad) hs3_rip rfl (by decide)
    have hcan23 : (!s3.flags.cf && !s3.flags.zf) = true → canonical (s3.rip + 2#64 + 6#64) = true := by
      intro _
      rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]
      change canonical (e.base + BitVec.ofNat 64 23) = true
      exact bytesLoaded_canonical_at hLoad 23 (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i15 s3 := ⟨_, rfl⟩
    have hst4 := step_jcc_a s3 hs3_live hcan23
    rw [← hs4_eq] at hst4
    have ha_true : (!s3.flags.cf && !s3.flags.zf) = true := by rw [hs3_flags, hcf, hzf]; rfl
    have hs4_live : s4.ms = none := hst4.1
    have hs4_mem : s4.mem = e.cpu.mem := hst4.2.1.trans hs3_mem
    have hs4_rip : s4.rip = e.base + 23#64 := by
      simp [hst4.2.2.1, ha_true, hs3_rip, BitVec.add_assoc]
    have hs4_df : s4.flags.df = false := hst4.2.2.2.1 ▸ hs3_df
    have hs4_regs : s4.regs = s1.regs := hst4.2.2.2.2.trans hs3_regs
    have ha_i15 : accessOf i15 s3 = [] := by simp [accessOf, i15, dataAccesses]
    obtain ⟨f, tr, hrun_tail, hclo_tail, hrax_tail, hmem_tail, hret_tail, hstk_tail, hcall_tail,
      hwr_tail, hrd_tail, hlen_tail⟩ :=
      eval_ret0 e m a hadm hbound hFetch hLoad s4 hs4_live hs4_mem hs4_rip hs4_df
        (hs4_regs ▸ hs1_rsp) (fun r hr => hs4_regs ▸ hs1_pres r hr)
    have hobs_pre : observe s ([(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15)].map Prod.snd) =
        [(s, i5), (s1, i9), (s2, i13), (s3, i15)] := by simp [observe, ← hs1_eq, ← hs2_eq, ← hs3_eq]
    have hfold4 : List.foldl (fun st i => X86.step i st) s
        ([(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15)].map Prod.snd) = s4 := by
      simp [hs1_eq, hs2_eq, hs3_eq, hs4_eq]
    refine ⟨f, [(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15)] ++ tr, ?_, ?_, hrax_tail, hmem_tail,
      hret_tail, ?_, ?_, ?_, ?_, ?_⟩
    · exact .step hs_live hf5 (hs1_eq ▸ .step hs1_live hf9 (hs2_eq ▸ .step hs2_live hf13
        (hs3_eq ▸ .step hs3_live hf15 (hs4_eq ▸ hrun_tail))))
    · unfold closes; simp only [isReturn, isCall]; exact hclo_tail
    · intro x hx
      rw [List.map_append, observe_append, hobs_pre, hfold4, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hs_rsp]; exact rsp_diff_le_8 _
        · rw [hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs2_regs, hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs3_regs, hs1_rsp]; exact rsp_diff_le_8 _
      · exact hstk_tail x hx
    · intro x hx
      rw [List.map_append, observe_append, hobs_pre, hfold4, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> rfl
      · exact hcall_tail x hx
    · rw [List.map_append, observe_append, hobs_pre, hfold4,
        show accessList ([(s, i5), (s1, i9), (s2, i13), (s3, i15)] ++ observe s4 (tr.map Prod.snd)) =
          accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15)] ++ accessList (observe s4 (tr.map Prod.snd))
        from List.flatMap_append]
      have hacc_pre : accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15)] =
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }] := by
        simp [accessList, ha_i5, ha_i9, ha_i13, ha_i15]
      have hacc_wr : List.filter (fun (x : DataAccess) => x.write == true)
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }] = [] := rfl
      rw [hacc_pre, List.filter_append, hacc_wr, List.nil_append]
      exact hwr_tail
    · rw [List.map_append, observe_append, hobs_pre, hfold4,
        show accessList ([(s, i5), (s1, i9), (s2, i13), (s3, i15)] ++ observe s4 (tr.map Prod.snd)) =
          accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15)] ++ accessList (observe s4 (tr.map Prod.snd))
        from List.flatMap_append]
      have hacc_pre : accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15)] =
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }] := by
        simp [accessList, ha_i5, ha_i9, ha_i13, ha_i15]
      have hacc_rd : (List.filter (fun (x : DataAccess) => x.write == false)
          [{ write := false, address := addr (a.a + k), bytes := 8 },
           { write := false, address := addr (a.b + k), bytes := 8 }]).flatMap
            DataAccess.addresses = acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k) := rfl
      rw [hacc_pre, List.filter_append, List.flatMap_append, hacc_rd, List.filter_append, hrd_tail,
        List.append_nil, List.filter_append]
    · simp [hlen_tail]
  · -- Branch 3: ak = bk
    intro heq_k
    have hcf : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hzf : s2.flags.zf = true := by rw [hs2_zf]; exact decide_eq_true heq_k
    have hs3_rip : s3.rip = e.base + 15#64 := by
      simp [hst3.2.2.1, hcf, hs2_rip, BitVec.add_assoc]
    have hf15 : e.fetch s3 = some i15 := by
      rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 15 i15 (hs3_mem ▸ hLoad) hs3_rip rfl (by decide)
    have hcan23 : (!s3.flags.cf && !s3.flags.zf) = true → canonical (s3.rip + 2#64 + 6#64) = true := by
      rw [hs3_flags, hcf, hzf]; simp
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i15 s3 := ⟨_, rfl⟩
    have hst4 := step_jcc_a s3 hs3_live hcan23
    rw [← hs4_eq] at hst4
    have ha_false : (!s3.flags.cf && !s3.flags.zf) = false := by rw [hs3_flags, hcf, hzf]; rfl
    have hs4_live : s4.ms = none := hst4.1
    have hs4_mem : s4.mem = e.cpu.mem := hst4.2.1.trans hs3_mem
    have hs4_rip : s4.rip = e.base + 17#64 := by
      simp [hst4.2.2.1, ha_false, hs3_rip, BitVec.add_assoc]
    have hs4_df : s4.flags.df = false := hst4.2.2.2.1 ▸ hs3_df
    have hs4_regs : s4.regs = s1.regs := hst4.2.2.2.2.trans hs3_regs
    -- Step 5: i17 (sub $8, %rcx) at offset 17 -> offset 21
    have hf17 : e.fetch s4 = some i17 := by
      rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 17 i17 (hs4_mem ▸ hLoad) hs4_rip rfl (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i17 s4 := ⟨_, rfl⟩
    have hst5 := step_sub_rcx_8 s4 hs4_live
    rw [← hs5_eq] at hst5
    have hs5_live : s5.ms = none := hst5.1
    have hs5_mem : s5.mem = e.cpu.mem := hst5.2.1.trans hs4_mem
    have hs5_rip : s5.rip = e.base + 21#64 := by rw [hst5.2.2.1, hs4_rip, BitVec.add_assoc]; rfl
    have hs5_df : s5.flags.df = false := hst5.2.2.2.1.trans hs4_df
    have hs5_cf : s5.flags.cf = decide (k < 8) := by
      rw [hst5.2.2.2.2.1, hs4_regs, hs1_rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
    have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 k - 8#64 := by
      rw [hst5.2.2.2.2.2.1, hs4_regs, hs1_rcx]
    have hs5_rdi : s5.regs.get .rdi = addr a.a :=
      (hst5.2.2.2.2.2.2 .rdi (by decide)).trans (hs4_regs ▸ hs1_rdi)
    have hs5_rsi : s5.regs.get .rsi = addr a.b :=
      (hst5.2.2.2.2.2.2 .rsi (by decide)).trans (hs4_regs ▸ hs1_rsi)
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp :=
      (hst5.2.2.2.2.2.2 .rsp (by decide)).trans (hs4_regs ▸ hs1_rsp)
    have hs5_pres : ∀ r ∈ sysvCalleeSaved, s5.regs.get r = e.cpu.regs.get r := by
      intro r hr
      have hne : r ≠ .rcx := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hst5.2.2.2.2.2.2 r hne).trans (hs4_regs ▸ hs1_pres r hr)
    -- Step 6: i21 (jae -18) at offset 21 -> 5 if ¬cf else 23
    have hf21 : e.fetch s5 = some i21 := by
      rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 21 i21 (hs5_mem ▸ hLoad) hs5_rip rfl (by decide)
    have hcan5 : !s5.flags.cf = true → canonical (s5.rip + 2#64 + 0xffffffffffffffee#64) = true := by
      intro _
      rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]
      change canonical (e.base + (21#64 + (2#64 + 0xffffffffffffffee#64))) = true
      have h5 : (21#64 + (2#64 + 0xffffffffffffffee#64) : Val) = 5#64 := by decide
      rw [h5]
      exact bytesLoaded_canonical_at hLoad 5 (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i21 s5 := ⟨_, rfl⟩
    have hst6 := step_jcc_ae s5 hs5_live hcan5
    rw [← hs6_eq] at hst6
    have hs6_live : s6.ms = none := hst6.1
    have hs6_mem : s6.mem = e.cpu.mem := hst6.2.1.trans hs5_mem
    have hs6_df : s6.flags.df = false := hst6.2.2.2.1 ▸ hs5_df
    have hs6_regs : s6.regs = s5.regs := hst6.2.2.2.2
    have ha_i15 : accessOf i15 s3 = [] := by simp [accessOf, i15, dataAccesses]
    have ha_i17 : accessOf i17 s4 = [] := by simp [accessOf, i17, dataAccesses, operandAccess]
    have ha_i21 : accessOf i21 s5 = [] := by simp [accessOf, i21, dataAccesses]
    refine ⟨?_, ?_⟩
    · intro hk0
      have hcf5 : s5.flags.cf = true := by rw [hs5_cf, hk0]; decide
      have hs6_rip : s6.rip = e.base + 23#64 := by
        simp [hst6.2.2.1, hcf5, hs5_rip, BitVec.add_assoc]
      obtain ⟨f, tr, hrun_tail, hclo_tail, hrax_tail, hmem_tail, hret_tail, hstk_tail, hcall_tail,
        hwr_tail, hrd_tail, hlen_tail⟩ :=
        eval_ret0 e m a hadm hbound hFetch hLoad s6 hs6_live hs6_mem hs6_rip hs6_df
          (hs6_regs ▸ hs5_rsp) (fun r hr => hs6_regs ▸ hs5_pres r hr)
      have hobs_pre : observe s ([(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15), (s4.rip, i17), (s5.rip, i21)].map Prod.snd) =
          [(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] := by
        simp [observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
      have hfold6 : List.foldl (fun st i => X86.step i st) s
          ([(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15), (s4.rip, i17), (s5.rip, i21)].map Prod.snd) = s6 := by
        simp [hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
      refine ⟨f, [(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15), (s4.rip, i17), (s5.rip, i21)] ++ tr,
        ?_, ?_, hrax_tail, hmem_tail, hret_tail, ?_, ?_, ?_, ?_, ?_⟩
      · exact .step hs_live hf5 (hs1_eq ▸ .step hs1_live hf9 (hs2_eq ▸ .step hs2_live hf13
          (hs3_eq ▸ .step hs3_live hf15 (hs4_eq ▸ .step hs4_live hf17 (hs5_eq ▸ .step hs5_live hf21
            (hs6_eq ▸ hrun_tail))))))
      · unfold closes; simp only [isReturn, isCall]; exact hclo_tail
      · intro x hx
        rw [List.map_append, observe_append, hobs_pre, hfold6, List.mem_append] at hx
        rcases hx with hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hs_rsp]; exact rsp_diff_le_8 _
          · rw [hs1_rsp]; exact rsp_diff_le_8 _
          · rw [hs2_regs, hs1_rsp]; exact rsp_diff_le_8 _
          · rw [hs3_regs, hs1_rsp]; exact rsp_diff_le_8 _
          · rw [hs4_regs, hs1_rsp]; exact rsp_diff_le_8 _
          · rw [hs5_rsp]; exact rsp_diff_le_8 _
        · exact hstk_tail x hx
      · intro x hx
        rw [List.map_append, observe_append, hobs_pre, hfold6, List.mem_append] at hx
        rcases hx with hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · exact hcall_tail x hx
      · rw [List.map_append, observe_append, hobs_pre, hfold6,
          show accessList ([(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] ++ observe s6 (tr.map Prod.snd)) =
            accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] ++ accessList (observe s6 (tr.map Prod.snd))
          from List.flatMap_append]
        have hacc_pre : accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] =
            [{ write := false, address := addr (a.a + k), bytes := 8 },
             { write := false, address := addr (a.b + k), bytes := 8 }] := by
          simp [accessList, ha_i5, ha_i9, ha_i13, ha_i15, ha_i17, ha_i21]
        have hacc_wr : List.filter (fun (x : DataAccess) => x.write == true)
            [{ write := false, address := addr (a.a + k), bytes := 8 },
             { write := false, address := addr (a.b + k), bytes := 8 }] = [] := rfl
        rw [hacc_pre, List.filter_append, hacc_wr, List.nil_append]
        exact hwr_tail
      · rw [List.map_append, observe_append, hobs_pre, hfold6,
          show accessList ([(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] ++ observe s6 (tr.map Prod.snd)) =
            accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] ++ accessList (observe s6 (tr.map Prod.snd))
          from List.flatMap_append]
        have hacc_pre : accessList [(s, i5), (s1, i9), (s2, i13), (s3, i15), (s4, i17), (s5, i21)] =
            [{ write := false, address := addr (a.a + k), bytes := 8 },
             { write := false, address := addr (a.b + k), bytes := 8 }] := by
          simp [accessList, ha_i5, ha_i9, ha_i13, ha_i15, ha_i17, ha_i21]
        have hacc_rd : (List.filter (fun (x : DataAccess) => x.write == false)
            [{ write := false, address := addr (a.a + k), bytes := 8 },
             { write := false, address := addr (a.b + k), bytes := 8 }]).flatMap
              DataAccess.addresses = acc8Addrs (a.a + k) ++ acc8Addrs (a.b + k) := rfl
        rw [hacc_pre, List.filter_append, List.flatMap_append, hacc_rd, List.filter_append, hrd_tail,
          List.append_nil, List.filter_append]
      · simp [hlen_tail]
    · intro hkne
      have hk8 : k = 8 ∨ k = 16 ∨ k = 24 := by rcases hk with rfl | rfl | rfl | rfl <;> simp_all
      have hcf5 : s5.flags.cf = false := by
        rw [hs5_cf]; rcases hk8 with rfl | rfl | rfl <;> decide
      have hs6_rip : s6.rip = e.base + 5#64 := by
        simp [hst6.2.2.1, hcf5, hs5_rip, BitVec.add_assoc]
      have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (k - 8) := by
        rw [hs6_regs, hs5_rcx]
        rcases hk8 with rfl | rfl | rfl <;> decide
      let pre : List (Val × Instr) := [(s.rip, i5), (s1.rip, i9), (s2.rip, i13), (s3.rip, i15), (s4.rip, i17), (s5.rip, i21)]
      refine ⟨s6, pre, ?_, ?_, ?_, hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_regs ▸ hs5_rdi,
        hs6_regs ▸ hs5_rsi, hs6_rcx, hs6_regs ▸ hs5_rsp, fun r hr => hs6_regs ▸ hs5_pres r hr,
        ?_, ?_, ?_, ?_, rfl⟩
      · exact .step hs_live hf5 (hs1_eq ▸ .step hs1_live hf9 (hs2_eq ▸ .step hs2_live hf13
          (hs3_eq ▸ .step hs3_live hf15 (hs4_eq ▸ .step hs4_live hf17 (hs5_eq ▸ .step hs5_live hf21
            (hs6_eq ▸ .nil s6))))))
      · simp [pre, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
      · intro x hx
        simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · intro x hx
        simp only [pre, observe, List.map_cons, List.map_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq,
          ← hs4_eq, ← hs5_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hs_rsp]; exact rsp_diff_le_8 _
        · rw [hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs2_regs, hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs3_regs, hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs4_regs, hs1_rsp]; exact rsp_diff_le_8 _
        · rw [hs5_rsp]; exact rsp_diff_le_8 _
      · intro x hx
        simp only [pre, observe, List.map_cons, List.map_nil, ← hs1_eq, ← hs2_eq, ← hs3_eq,
          ← hs4_eq, ← hs5_eq, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp [pre, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq,
          accessList, ha_i5, ha_i9, ha_i13, ha_i15, ha_i17, ha_i21]
      · simp [pre, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq,
          accessList, ha_i5, ha_i9, ha_i13, ha_i15, ha_i17, ha_i21, List.filter_append]
        rfl

/-! ## Inductive Loop Theorem (`n ≤ 3`) & Full Function Evaluation -/

private theorem closes_append_of_no_ret_call {d : Nat} :
    ∀ (pre rest : List (Val × Instr)),
      (∀ x ∈ pre, isReturn x.2 = false ∧ isCall x.2 = false) →
      closes d (pre ++ rest) = closes d rest
  | [], _, _ => rfl
  | x :: xs, rest, h => by
    have hx := h x (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hx.1, hx.2, Bool.false_eq_true, ↓reduceIte]
    exact closes_append_of_no_ret_call xs rest (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem eval_from (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (hFetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hLoad : bytesLoaded bytes0 e.base e.cpu.mem) :
    ∀ (n : Nat) (_hn : n ≤ 3) (s : Cpu),
      s.ms = none → s.mem = e.cpu.mem → s.rip = e.base + 5#64 → s.flags.df = false →
      s.regs.get .rdi = addr a.a → s.regs.get .rsi = addr a.b →
      s.regs.get .rcx = BitVec.ofNat 64 (8 * n) →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ r ∈ sysvCalleeSaved, s.regs.get r = e.cpu.regs.get r) →
      ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧
        (f.regs.get .rax).toNat = (if limbsLoFrom n m a then 1 else 0) ∧
        f.mem = e.cpu.mem ∧ Returned e f ∧
        (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 8) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
          (nonStackCodeFilter e)) = [] ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
          (nonStackCodeFilter e)) = (limbsReadsFrom n m a).filter (nonStackCodeFilter e) ∧
        tr.length = limbsStepsFrom n m a := by
  intro n
  induction n with
  | zero =>
    intro _ s hs_live hs_mem hs_rip hs_df hs_rdi hs_rsi hs_rcx hs_rsp hs_pres
    have iter := eval_iter e m a hadm hbound hFetch hLoad 0 (Or.inl rfl)
      s hs_live hs_mem hs_rip hs_df hs_rdi hs_rsi hs_rcx hs_rsp hs_pres
    by_cases hlt : u64At m a.a < u64At m a.b
    · obtain ⟨f, tr, hrun, hclo, hrax, hmem, hret, hstk, hcall, hwr, hrd, hlen⟩ :=
        iter.1 (by simpa using hlt)
      refine ⟨f, tr, hrun, hclo, ?_, hmem, hret, hstk, hcall, hwr, ?_, ?_⟩
      · simp [limbsLoFrom, hlt, hrax]
      · simpa [limbsReadsFrom] using hrd
      · simp [limbsStepsFrom, hlt, hlen]
    · by_cases hgt : u64At m a.b < u64At m a.a
      · obtain ⟨f, tr, hrun, hclo, hrax, hmem, hret, hstk, hcall, hwr, hrd, hlen⟩ :=
          iter.2.1 (by simpa using hgt)
        refine ⟨f, tr, hrun, hclo, ?_, hmem, hret, hstk, hcall, hwr, ?_, ?_⟩
        · simp [limbsLoFrom, hlt, hrax]
        · simpa [limbsReadsFrom] using hrd
        · simp [limbsStepsFrom, hlt, hgt, hlen]
      · have heq : u64At m (a.a + 0) = u64At m (a.b + 0) := by simp; omega
        obtain ⟨f, tr, hrun, hclo, hrax, hmem, hret, hstk, hcall, hwr, hrd, hlen⟩ :=
          (iter.2.2 heq).1 rfl
        refine ⟨f, tr, hrun, hclo, ?_, hmem, hret, hstk, hcall, hwr, ?_, ?_⟩
        · simp [limbsLoFrom, hlt, hrax]
        · simpa [limbsReadsFrom] using hrd
        · simp [limbsStepsFrom, hlt, hgt, hlen]
  | succ n ih =>
    intro hn s hs_live hs_mem hs_rip hs_df hs_rdi hs_rsi hs_rcx hs_rsp hs_pres
    have hk : 8 * (n + 1) = 0 ∨ 8 * (n + 1) = 8 ∨ 8 * (n + 1) = 16 ∨ 8 * (n + 1) = 24 := by
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> simp
    have iter := eval_iter e m a hadm hbound hFetch hLoad (8 * (n + 1)) hk
      s hs_live hs_mem hs_rip hs_df hs_rdi hs_rsi hs_rcx hs_rsp hs_pres
    by_cases hlt : u64At m (a.a + 8 * (n + 1)) < u64At m (a.b + 8 * (n + 1))
    · obtain ⟨f, tr, hrun, hclo, hrax, hmem, hret, hstk, hcall, hwr, hrd, hlen⟩ := iter.1 hlt
      refine ⟨f, tr, hrun, hclo, ?_, hmem, hret, hstk, hcall, hwr, ?_, ?_⟩
      · simp [limbsLoFrom, hlt, hrax]
      · simpa [limbsReadsFrom, hlt] using hrd
      · simp [limbsStepsFrom, hlt, hlen]
    · by_cases hgt : u64At m (a.b + 8 * (n + 1)) < u64At m (a.a + 8 * (n + 1))
      · obtain ⟨f, tr, hrun, hclo, hrax, hmem, hret, hstk, hcall, hwr, hrd, hlen⟩ := iter.2.1 hgt
        refine ⟨f, tr, hrun, hclo, ?_, hmem, hret, hstk, hcall, hwr, ?_, ?_⟩
        · simp [limbsLoFrom, hlt, hgt, hrax]
        · simpa [limbsReadsFrom, hgt] using hrd
        · simp [limbsStepsFrom, hlt, hgt, hlen]
      · have heq : u64At m (a.a + 8 * (n + 1)) = u64At m (a.b + 8 * (n + 1)) := by omega
        obtain ⟨s', pre, hrun_pre, hfold_pre, hno_ret, hs'_live, hs'_mem, hs'_rip, hs'_df,
          hs'_rdi, hs'_rsi, hs'_rcx, hs'_rsp, hs'_pres, hstk_pre, hcall_pre, hwr_pre, hrd_pre,
          hlen_pre⟩ := (iter.2.2 heq).2 (by omega)
        have hrcx' : s'.regs.get .rcx = BitVec.ofNat 64 (8 * n) := by
          simpa [show 8 * (n + 1) - 8 = 8 * n by omega] using hs'_rcx
        obtain ⟨f, tr_rest, hrun_rest, hclo_rest, hrax_rest, hmem_rest, hret_rest, hstk_rest,
          hcall_rest, hwr_rest, hrd_rest, hlen_rest⟩ :=
          ih (by omega) s' hs'_live hs'_mem hs'_rip hs'_df hs'_rdi hs'_rsi hrcx' hs'_rsp hs'_pres
        have hobs_split : observe s ((pre ++ tr_rest).map Prod.snd) =
            observe s (pre.map Prod.snd) ++ observe s' (tr_rest.map Prod.snd) := by
          rw [List.map_append, observe_append, ← hfold_pre]
        refine ⟨f, pre ++ tr_rest, Run.append hrun_pre hrun_rest, ?_, ?_, hmem_rest, hret_rest,
          ?_, ?_, ?_, ?_, ?_⟩
        · rw [closes_append_of_no_ret_call pre tr_rest hno_ret]; exact hclo_rest
        · simpa [limbsLoFrom, hlt, hgt] using hrax_rest
        · intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hx | hx
          · exact hstk_pre x hx
          · exact hstk_rest x hx
        · intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hx | hx
          · exact hcall_pre x hx
          · exact hcall_rest x hx
        · rw [hobs_split]
          have hacc : accessList (observe s (pre.map Prod.snd) ++ observe s' (tr_rest.map Prod.snd)) =
              accessList (observe s (pre.map Prod.snd)) ++ accessList (observe s' (tr_rest.map Prod.snd)) :=
            List.flatMap_append
          rw [hacc, List.filter_append, List.flatMap_append, List.filter_append, hwr_pre, hwr_rest]
          rfl
        · rw [hobs_split]
          have hacc : accessList (observe s (pre.map Prod.snd) ++ observe s' (tr_rest.map Prod.snd)) =
              accessList (observe s (pre.map Prod.snd)) ++ accessList (observe s' (tr_rest.map Prod.snd)) :=
            List.flatMap_append
          rw [hacc, List.filter_append, List.flatMap_append, List.filter_append, hrd_pre, hrd_rest,
            ← List.filter_append]
          simp [limbsReadsFrom, hlt, hgt, List.append_assoc]
        · simp [limbsStepsFrom, hlt, hgt, hlen_pre, hlen_rest]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8) (hfix : fixEnv e) (hent : spec.entry m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      (f.regs.get .rax).toNat = (if u256Lo m a then 1 else 0) ∧
      f.mem = e.cpu.mem ∧
      (∀ p, f.mem.read p = m p) ∧
      (Contract.project e f tr).reads = (limbsReadsFrom 3 m a).filter (nonStackCodeFilter e) ∧
      (Contract.project e f tr).writes = [] ∧
      (Contract.project e f tr).calls = [] ∧
      (Contract.project e f tr).effects = [] ∧
      (Contract.project e f tr).stack ≤ 8 ∧
      (Contract.project e f tr).steps = 1 + limbsStepsFrom 3 m a ∧
      1 + limbsStepsFrom 3 m a ≤ stepBound m a ∧
      Contract.Returned e f ∧
      (∀ p ∈ (Contract.project e f tr).reads, spec.readable m a p) := by
  rcases hfix with ⟨v, _hv, _hText, hOff, hFetch, hLoad, _hValid⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hLoad ▸ hadm.loaded
  have hpc0 : e.cpu.rip = e.base + 0#64 := by
    rw [hadm.pc, hOff]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.a := by
    have h := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs, addr] using h
  have hrsi0 : e.cpu.regs.get .rsi = addr a.b := by
    have h := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs, addr] using h
  -- Step 0: i0 (mov $24, %ecx) at offset 0 -> offset 5
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hFetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst0 := step_mov_ecx_24 e.cpu hadm.live
  rw [← hs1_eq] at hst0
  have hs1_live : s1.ms = none := hst0.1
  have hs1_mem : s1.mem = e.cpu.mem := hst0.2.1
  have hs1_rip : s1.rip = e.base + 5#64 := by rw [hst0.2.2.1, hpc0, BitVec.add_assoc]; rfl
  have hs1_df : s1.flags.df = false := hst0.2.2.2.1.trans hadm.direction
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (8 * 3) := hst0.2.2.2.2.1
  have hs1_rdi : s1.regs.get .rdi = addr a.a := (hst0.2.2.2.2.2 .rdi (by decide)).trans hrdi0
  have hs1_rsi : s1.regs.get .rsi = addr a.b := (hst0.2.2.2.2.2 .rsi (by decide)).trans hrsi0
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hst0.2.2.2.2.2 .rsp (by decide)
  have hs1_pres : ∀ r ∈ sysvCalleeSaved, s1.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hne : r ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hst0.2.2.2.2.2 r hne
  have ha_i0 : accessOf i0 e.cpu = [] := by simp [accessOf, i0, dataAccesses, operandAccess]
  obtain ⟨f, tr, hrun, hclo, hrax, hmem, hret, hstk, hcall, hwr, hrd, hlen⟩ :=
    eval_from e m a hadm hbound hFetch hload0 3 (Nat.le_refl 3) s1 hs1_live hs1_mem hs1_rip hs1_df
      hs1_rdi hs1_rsi hs1_rcx hs1_rsp hs1_pres
  let fullTr := (e.cpu.rip, i0) :: tr
  have hfullRun : Run e.fetch e.cpu fullTr f := .step hadm.live hf0 (hs1_eq ▸ hrun)
  have hfullClo : closes 0 fullTr = true := by
    dsimp only [fullTr]; unfold closes; simp only [isReturn, isCall]; exact hclo
  have hfullObs : observe e.cpu (fullTr.map Prod.snd) = (e.cpu, i0) :: observe s1 (tr.map Prod.snd) := by
    simp [fullTr, observe, hs1_eq]
  have hrd_full : (Contract.project e f fullTr).reads = (limbsReadsFrom 3 m a).filter (nonStackCodeFilter e) := by
    change dataBytes e false (observe e.cpu (fullTr.map Prod.snd)) = _
    rw [dataBytes_eq_filter, hfullObs]
    simpa [accessList, ha_i0] using hrd
  refine ⟨f, fullTr, hfullRun, hfullClo, ?_, hmem, fun p => by rw [hmem, hadm.memory],
    hrd_full, ?_, ?_, rfl, ?_, ?_, ?_, hret, ?_⟩
  · rw [hrax, limbsLoFrom_3_eq]
  · change dataBytes e true (observe e.cpu (fullTr.map Prod.snd)) = []
    rw [dataBytes_eq_filter, hfullObs]
    simpa [accessList, ha_i0] using hwr
  · apply calls_eq_nil_of_no_call
    intro x hx
    rw [hfullObs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact hcall x hx
  · apply stackUse_le_of_all
    intro x hx
    rw [hfullObs, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact rsp_diff_le_8 _
    · exact hstk x hx
  · change fullTr.length = 1 + limbsStepsFrom 3 m a
    simp [fullTr, hlen, Nat.add_comm]
  · have hle := limbsStepsFrom_le 3 m a
    change 1 + limbsStepsFrom 3 m a ≤ 27
    omega
  · intro p hp
    rw [hrd_full, List.mem_filter] at hp
    exact limbsReadsFrom_readable 3 (Nat.le_refl 3) m a hent p hp.1

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hb⟩
  obtain ⟨f, tr, hrun, hclo, hstat, _, hmem, hrd_eq, hwr_eq, hcl_eq, heff_eq, hstk_le,
    hstp_eq, hstp_le, hret, hrd_sub⟩ := eval_fn e m a hadm hb hfix hent
  refine ⟨⟨f, Contract.project e f tr, ⟨tr, hrun, hclo, rfl⟩⟩, ?_⟩
  rintro f' run ⟨tr', hrun', hclo', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hclo hrun' hclo'
  refine ⟨?_, hret⟩
  exact
    { result := ⟨hmem, hstat⟩
      writes := fun p hp => by rw [hwr_eq] at hp; cases hp
      reads := fun p hp => Or.inl (hrd_sub p hp)
      unchanged := fun p _ _ _ => hmem p
      rollback := fun _ p hst => False.elim hst
      noFailedEffects := fun _ => heff_eq
      calls := fun c hc => by rw [hcl_eq] at hc; cases hc
      stack := hstk_le
      steps := by change (Contract.project e f tr).steps ≤ stepBound m a; rw [hstp_eq]; exact hstp_le
      effects := heff_eq }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hmem hex1 hex2
  obtain ⟨f1', tr1, hrun1, hclo1, _, _, _, hrd1, hwr1, hcl1, heff1, _, hstp1, _, _, _⟩ :=
    eval_fn e₁ m₁ a hadm1 hb1 hfix1 hent1
  obtain ⟨f2', tr2, hrun2, hclo2, _, _, _, hrd2, hwr2, hcl2, heff2, _, hstp2, _, _, _⟩ :=
    eval_fn e₂ m₂ a hadm2 hb2 hfix2 hent2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclo1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclo2 hr2' hc2'
  have hfilt : nonStackCodeFilter e₁ = nonStackCodeFilter e₂ :=
    nonStackCodeFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  have hc := limbsFrom_congr 3 (Nat.le_refl 3) hent1 (fun p hp => hmem p hp id)
  refine ⟨?_, ?_, hcl1.trans hcl2.symm, heff1.trans heff2.symm, ?_⟩
  · rw [hrd1, hrd2, hfilt, hc.1]
  · rw [hwr1, hwr2]
  · rw [hstp1, hstp2, hc.2]

private theorem bytes0_mem_read_all :
    ∀ k : Fin bytes0.size,
      let base : Val := 0x1000#64
      let mem : Mem :=
        { bytes := (List.finRange bytes0.size).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
      canonical (base + BitVec.ofNat 64 k.val) = true ∧
      mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes0[k.val].toNat := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x30000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let cpu : Cpu :=
    { regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.a)).set .rsi (addr a.b)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun _ => True
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Contract.Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv0 : ⟨none, .mainnet, some .bellatrix, 0⟩ ∈ variants := by decide
  have himg0 : HasImage e ⟨none, .mainnet, some .bellatrix, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hrsp_val : e.cpu.regs.get .rsp = 0x10008#64 := by decide
  have hbase_val : e.base = 0x1000#64 := rfl
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨none, .mainnet, some .bellatrix, 0⟩, hv0, himg0⟩, ?_, rfl⟩⟩
  · refine ⟨by decide, by unfold Fits; simp [a], by decide, by unfold Fits; simp [a]⟩
  · refine
      { valid := trivial
        loaded := ⟨by decide, bytes0_mem_read_all⟩
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := by simpa [argsList] using hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · change e.cpu.regs.get .rdi = BitVec.ofNat 64 a.a; decide
          · change e.cpu.regs.get .rsi = BitVec.ofNat 64 a.b; decide
        direction := rfl
        aligned := by rw [hrsp_val]; decide
        stackFits := by rw [hrsp_val]; decide
        returnCanonical := by decide
        stackApart := fun p hp => by
          have hbnd : e.bound = 8 := rfl
          unfold Contract.stack Contract.stackLow at hp
          rw [hrsp_val, hbnd] at hp
          have h1 : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by bv_omega
          refine ⟨?_, ?_, ?_⟩
          · have hsz : e.textSize = 32 := bytes0_size
            unfold Contract.code; rw [hbase_val, hsz]; bv_omega
          · intro hr; simp only [spec, readable, Within, a] at hr; rcases hr with h | h <;> omega
          · intro hw; exact hw
        dataApart := fun _ hw _ => hw
        codePerm := fun _ _ => ⟨trivial, by simpa [auth, e, bytes0_size]⟩
        stackPerm := fun p hp => ⟨trivial, by
          simp only [Contract.stack, Contract.stackLow, e, cpu] at hp
          exact hp⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => False.elim hw }

end Lantern.Proofs.X86_64.lantern_u256_lo

namespace Lantern.X86_64.lantern_u256_lo

abbrev machine : Lantern.Contract.Machine Lantern.Reference.U256Lo.Args :=
  Lantern.Proofs.X86_64.lantern_u256_lo.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.U256Lo.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_u256_lo.stepBound

theorem equal :
    Lantern.Reference.U256Lo.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_u256_lo.equal

theorem publicTrace :
    Lantern.Reference.U256Lo.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_u256_lo.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.U256Lo.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_u256_lo.nonVacuity

end Lantern.X86_64.lantern_u256_lo
