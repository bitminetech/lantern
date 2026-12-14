import LanternReference.HasEth1WithdrawalCredential
import LanternModels.X86_64.lantern_has_eth1_withdrawal_credentialImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_has_eth1_withdrawal_credential` on x86-64 (`x86-64-v1`),
across forks `capella`..`gloas`, both presets (`mainnet`, `minimal`), and all 3 OSes
(`linux`, `windows`, `macos`), covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_has_eth1_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.HasEth1WithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.HasEth1WithdrawalCredential.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

def i0 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
def i2 : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi, disp := 0x30#64 }) (.imm 1#64), 4⟩
def i6 : Instr := ⟨.setcc .e (.reg .rax false), 3⟩
def i9 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
def i12 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
def i14 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 2  => some i2
  | 6  => some i6
  | 9  => some i9
  | 12 => some i12
  | 14 => some i14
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

private theorem bytes0_size : bytes0.size = 15 := by decide

/-! ## Memory & Arithmetic Helpers -/

private theorem addr_add_nat (a b : Nat) : addr a + BitVec.ofNat 64 b = addr (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem readLE_lt (m : Lantern.Reference.Memory) (a : Nat) : ∀ n, readLE m a n < 256 ^ n
  | 0 => by simp [readLE]
  | n + 1 => by
    have ih := readLE_lt m (a + 1) n
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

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
        intro i _
        rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        by_cases hi : i < 8
        · simp [hLoZero i hi]
        · simp [hHiZero i (by omega)]
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0, BitVec.toNat_add, hShift, hSW,
        Nat.mod_eq_of_lt (by omega)]
    change ((mem.readN (addr a + 1) n <<< 8) ||| (mem.read (addr a)).setWidth 64).toNat = _
    rw [hAddr, hOr, hShift, hByte, readLE, Nat.add_comm]

private theorem readSize_q_toNat_eq (mem : Mem) (m : Lantern.Reference.Memory) (hm : ∀ p, mem.read p = m p)
    (a : Nat) : (mem.readSize .q (addr a)).toNat = u64At m a :=
  readN_toNat_eq mem m hm 8 (by omega) a

private theorem writeN_read_outside (mem : Mem) (v : Val) (n a : Nat) (ha : a + n ≤ 2 ^ 64) :
    ∀ p, ¬Within a n p → (mem.writeN (addr a) v n).read p = mem.read p := by
  induction n generalizing mem v a with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p hp
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hp0 : p ≠ addr a := by
      intro hEq; apply hp; rw [hEq]
      unfold Within
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64)]
      omega
    have hpRest : ¬Within (a + 1) n p := by
      intro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩
    change ((mem.write (addr a) (v.setWidth 8)).writeN (addr a + 1) (v >>> 8) n).read p = mem.read p
    rw [hAdd, ih _ (v >>> 8) (a + 1) (by omega) p hpRest, Mem.read_write_ne _ _ _ _ hp0]

private theorem writeN_read_inside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_ha : a + n ≤ 2 ^ 64) (i : Nat) (_hi : i < n),
      (mem.writeN (addr a) v n).read (addr (a + i)) = (v >>> (8 * i)).setWidth 8
  | 0, _, _, _, hi => by omega
  | n + 1, a, h, 0, _ => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hp : ¬Within (a + 1) n (addr a) := by
      intro ⟨h1, _⟩
      simp only [addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    change ((mem.write (addr a) (v.setWidth 8)).writeN (addr a + 1) (v >>> 8) n).read (addr a) =
      (v >>> 0).setWidth 8
    rw [hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) _ hp, Mem.read_write_same,
      BitVec.ushiftRight_zero]
  | n + 1, a, h, i + 1, hi => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_nat a 1
    have hIdx : a + (i + 1) = (a + 1) + i := by omega
    rw [Mem.writeN, hAdd, hIdx, writeN_read_inside _ (v >>> 8) n (a + 1) (by omega) i (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem readLE_writeN (mem : Mem) (v : Val) (a : Nat) (ha : a + 8 ≤ 2 ^ 64) :
    readLE (fun p => (mem.writeN (addr a) v 8).read p) a 8 = v.toNat := by
  have b (i : Nat) (hi : i < 8) :
      (byteAt (fun p => (mem.writeN (addr a) v 8).read p) (a + i)).toNat =
        (v.toNat / 256 ^ i) % 256 := by
    have hr := writeN_read_inside mem v 8 a ha i hi
    show ((mem.writeN (addr a) v 8).read (addr (a + i))).toNat = _
    rw [hr, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ (8 * i) : Nat) = 256 ^ i by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have b0 := b 0 (by omega); have b1 := b 1 (by omega)
  have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega)
  have b6 := b 6 (by omega); have b7 := b 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  omega

/-! ## Single-Instruction Step Lemmas -/

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_xor_eax_end (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) :=
  step_xor_eax s hlive

private theorem isZero_b_sub_byte (x : BitVec 8) :
    Value.isZero .b (Flags.subResult .b (x.setWidth 64) 1#64) = decide (x = 0x01#8) := by
  revert x; decide

private theorem step_cmpb (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i2 s
    let lhs := s.mem.read (s.regs.get .rdi + 0x30#64)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (lhs = 0x01#8) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htrunc1 : Value.trunc .b 1#64 = 1#64 := by decide
  have heq : X86.step i2 s =
      (s.setFlags (Flags.sub .b
        (s.mem.readSize .b (s.regs.get .rdi + 0x30#64))
        1#64 s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i2, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, htrunc1]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.sub, Flags.fromResult]
  have hread : s.mem.readSize .b (s.regs.get .rdi + 0x30#64) =
      (s.mem.read (s.regs.get .rdi + 0x30#64)).setWidth 64 := by
    simp [Mem.readSize, Mem.readN]
  rw [hread]
  exact isZero_b_sub_byte _

private theorem step_sete_al (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i6 s
    let res : Val := if s.flags.zf then 1#64 else 0#64
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = res ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i6 s =
      (s.setReg .q .rax (Value.writeView .b (s.regs.get .rax)
        (if Cc.e.eval s.flags then 1#64 else 0#64))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i6, Op.lockIllegal, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, hrax]
    cases hz : s.flags.zf <;> simp [Cc.eval, hz] <;> decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_store_out (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i9 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i9 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i9, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i14 s
    s'.ms = none ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) ∧
    s'.mem = s.mem ∧ s'.flags.df = s.flags.df := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i14 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i14, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, ?_, ?_, rfl, rfl⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

/-! ## Filter Helpers for Trace Projection -/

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

private theorem rsp_diff_le_8 (r : Val) : (r + 8 - r).toNat ≤ 8 := by bv_omega

private theorem dataBytes_eq_filter (e : Contract.Env) (obs : List (Cpu × Instr)) :
    Contract.dataBytes e false obs =
      (((accessList obs).filter (·.write == false)).flatMap DataAccess.addresses).filter
        (nonStackCodeFilter e) := rfl

/-! ## Symbolic Execution & Trace Projection -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = 8)
    (hfix : fixEnv e) (hent : spec.entry m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (if hasEth1Bool m a then 1 else 0) ∧
      (∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem.read p = m p) ∧
      (∀ p ∈ (Contract.project e f tr).writes, spec.writable m a p) ∧
      (∀ p ∈ (Contract.project e f tr).reads, spec.readable m a p ∨ spec.writable m a p) ∧
      (Contract.project e f tr).calls = [] ∧
      (Contract.project e f tr).stack ≤ 8 ∧
      tr.length = 6 ∧
      Returned e f ∧
      ((Contract.project e f tr).reads = [addr (a.validator + 48)].filter (nonStackCodeFilter e) ∧
       (Contract.project e f tr).writes = (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) ∧
       (Contract.project e f tr).calls = [] ∧
       (Contract.project e f tr).effects = [] ∧
       (Contract.project e f tr).steps = 6) := by
  rcases hfix with ⟨_, _, htext_sz, hentry, hfetch, hload, _⟩
  rw [bytes0_size] at htext_sz
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have hpc_add : ∀ k n : Nat,
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    intro k n; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.validator := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  rcases hent with ⟨_, hval_fit, _, hout_fit, _⟩
  have hval48_addr : addr a.validator + 0x30#64 = addr (a.validator + 48) := by
    simpa using addr_add_nat a.validator 48
  -- Step 0: i0 (xor %eax, %eax) at offset 0 -> offset 2
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  let s1 := X86.step i0 e.cpu
  have hs1 := step_xor_eax e.cpu hadm.live
  have hs1_live : s1.ms = none := hs1.1
  have hs1_mem : s1.mem = e.cpu.mem := hs1.2.1
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 2 := by rw [hs1.2.2.1, hpc0, hpc_add]
  have hs1_df : s1.flags.df = false := hs1.2.2.2.1.trans hadm.direction
  have hs1_rax : s1.regs.get .rax = 0#64 := hs1.2.2.2.2.1
  have hs1_rdi : s1.regs.get .rdi = addr a.validator := (hs1.2.2.2.2.2 .rdi (by decide)).trans hrdi0
  have hs1_rsi : s1.regs.get .rsi = addr a.out := (hs1.2.2.2.2.2 .rsi (by decide)).trans hrsi0
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1.2.2.2.2.2 .rsp (by decide)
  have hs1_pres : ∀ r ∈ sysvCalleeSaved, s1.regs.get r = e.cpu.regs.get r := by
    intro r hr; apply hs1.2.2.2.2.2
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- Step 1: i2 (cmpb $0x1, 0x30(%rdi)) at offset 2 -> offset 6
  have hf1 : e.fetch s1 = some i2 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 2 i2 (hs1_mem ▸ hload0) hs1_rip rfl (by decide)
  let s2 := X86.step i2 s1
  have hs2 := step_cmpb s1 hs1_live
  have hs2_live : s2.ms = none := hs2.1
  have hs2_mem : s2.mem = e.cpu.mem := hs2.2.1.trans hs1_mem
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 6 := by rw [hs2.2.2.1, hs1_rip, hpc_add]
  have hs2_df : s2.flags.df = false := hs2.2.2.2.1.trans hs1_df
  have hs2_zf : s2.flags.zf = decide (m (addr (a.validator + 48)) = 0x01#8) := by
    rw [hs2.2.2.2.2.1, hs1_mem, hs1_rdi, hval48_addr, hadm.memory]
  have hs2_regs : s2.regs = s1.regs := hs2.2.2.2.2.2
  -- Step 2: i6 (sete %al) at offset 6 -> offset 9
  have hf2 : e.fetch s2 = some i6 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 6 i6 (hs2_mem ▸ hload0) hs2_rip rfl (by decide)
  let s3 := X86.step i6 s2
  have hs3 := step_sete_al s2 hs2_live (hs2_regs ▸ hs1_rax)
  have hs3_live : s3.ms = none := hs3.1
  have hs3_mem : s3.mem = e.cpu.mem := hs3.2.1.trans hs2_mem
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 9 := by rw [hs3.2.2.1, hs2_rip, hpc_add]
  have hs3_df : s3.flags.df = false := hs3.2.2.2.1.trans hs2_df
  let outVal : Val := if hasEth1Bool m a then 1#64 else 0#64
  have hs3_rax : s3.regs.get .rax = outVal := by
    rw [hs3.2.2.2.2.1, hs2_zf, ← hasEth1Bool_eq]
  have hs3_rsi : s3.regs.get .rsi = addr a.out :=
    (hs3.2.2.2.2.2 .rsi (by decide)).trans (hs2_regs ▸ hs1_rsi)
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp :=
    (hs3.2.2.2.2.2 .rsp (by decide)).trans (hs2_regs ▸ hs1_rsp)
  have hs3_pres : ∀ r ∈ sysvCalleeSaved, s3.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have h1 := hs3.2.2.2.2.2 r (by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rw [h1, hs2_regs]
    exact hs1_pres r hr
  -- Step 3: i9 (movq %rax, (%rsi)) at offset 9 -> offset 12
  have hf3 : e.fetch s3 = some i9 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 9 i9 (hs3_mem ▸ hload0) hs3_rip rfl (by decide)
  let s4 := X86.step i9 s3
  have hs4 := step_store_out s3 hs3_live
  have hs4_live : s4.ms = none := hs4.1
  have hs4_mem : s4.mem = e.cpu.mem.writeN (addr a.out) outVal 8 := by
    rw [hs4.2.1, hs3_mem, hs3_rsi, hs3_rax]; rfl
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 12 := by rw [hs4.2.2.1, hs3_rip, hpc_add]
  have hs4_df : s4.flags.df = false := hs4.2.2.2.1.trans hs3_df
  have hs4_regs : s4.regs = s3.regs := hs4.2.2.2.2
  have hout_no_stack : ∀ p, Within a.out 8 p → ¬Contract.stack e p := by
    intro p hp hs; exact (hadm.stackApart p hs).2.2 hp
  have hout_no_code : ∀ p, Within a.out 8 p → ¬Contract.code e p := by
    intro p hp hc; exact hadm.dataApart p hp hc
  have hs4_load : bytesLoaded bytes0 e.base s4.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hc : Contract.code e (e.base + BitVec.ofNat 64 k.val) := by
      unfold Contract.code; rw [htext_sz]
      have hk15 : k.val < 15 := by simpa [bytes0_size] using k.isLt
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact hk15
    have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := fun hw => hout_no_code _ hw hc
    rw [hs4_mem, writeN_read_outside _ outVal 8 a.out hout_fit _ hnw]
    exact (hload0.2 k).2
  -- Step 4: i12 (xor %eax, %eax) at offset 12 -> offset 14
  have hf4 : e.fetch s4 = some i12 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 12 i12 hs4_load hs4_rip rfl (by decide)
  let s5 := X86.step i12 s4
  have hs5 := step_xor_eax_end s4 hs4_live
  have hs5_live : s5.ms = none := hs5.1
  have hs5_mem : s5.mem = s4.mem := hs5.2.1
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 14 := by rw [hs5.2.2.1, hs4_rip, hpc_add]
  have hs5_df : s5.flags.df = false := hs5.2.2.2.1.trans hs4_df
  have hs5_rax : s5.regs.get .rax = 0#64 := hs5.2.2.2.2.1
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp :=
    (hs5.2.2.2.2.2 .rsp (by decide)).trans (hs4_regs ▸ hs3_rsp)
  have hs5_pres : ∀ r ∈ sysvCalleeSaved, s5.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have h1 := hs5.2.2.2.2.2 r (by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    rw [h1, hs4_regs]
    exact hs3_pres r hr
  -- Step 5: i14 (ret) at offset 14
  have hf5 : e.fetch s5 = some i14 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 14 i14 (hs5_mem ▸ hs4_load) hs5_rip rfl (by decide)
  have hrsp_no_out : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Contract.stack Contract.stackLow
      rw [hbound]
      have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
          BitVec.ofNat 64 j := by bv_omega
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact hout_no_stack _ hw hstk
  have hret_eq : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply BitVec.eq_of_toNat_eq
    have haddr_rsp : addr (e.cpu.regs.get .rsp).toNat = e.cpu.regs.get .rsp :=
      BitVec.eq_of_toNat_eq (by simp [addr])
    rw [hs5_mem, hs4_mem, hs5_rsp, ← haddr_rsp]
    rw [readSize_q_toNat_eq _ _ (fun _ => rfl), readSize_q_toNat_eq e.cpu.mem _ (fun _ => rfl)]
    have hb (j : Nat) (hj : j < 8) :
        byteAt (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) ((e.cpu.regs.get .rsp).toNat + j) =
          byteAt (fun p => e.cpu.mem.read p) ((e.cpu.regs.get .rsp).toNat + j) := by
      have had : addr ((e.cpu.regs.get .rsp).toNat + j) = e.cpu.regs.get .rsp + BitVec.ofNat 64 j := by
        rw [← addr_add_nat, haddr_rsp]
      simp only [byteAt, had]
      exact congrArg (fun b => (⟨b⟩ : UInt8))
        (writeN_read_outside _ outVal 8 a.out hout_fit _ (hrsp_no_out j hj))
    have b0 := hb 0 (by omega); have b1 := hb 1 (by omega)
    have b2 := hb 2 (by omega); have b3 := hb 3 (by omega)
    have b4 := hb 4 (by omega); have b5 := hb 5 (by omega)
    have b6 := hb 6 (by omega); have b7 := hb 7 (by omega)
    simp only [Nat.add_zero] at b0
    simp only [u64At, readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hcan_ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hret_eq]; exact hadm.returnCanonical
  let f := X86.step i14 s5
  have hf_step := step_ret s5 hs5_live hcan_ret
  have hrun : Run e.fetch e.cpu
      [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i6), (s3.rip, i9), (s4.rip, i12), (s5.rip, i14)] f :=
    .step hadm.live hf0 (.step hs1_live hf1 (.step hs2_live hf2 (.step hs3_live hf3
      (.step hs4_live hf4 (.step hs5_live hf5 (.nil f))))))
  have hclo : closes 0
      [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i6), (s3.rip, i9), (s4.rip, i12), (s5.rip, i14)] = true := by
    rfl
  have hrax_f : (f.regs.get .rax).toNat = Status.OK := by
    have hr := hf_step.2.2.2.1 .rax (by decide)
    rw [hr, hs5_rax]; rfl
  have hmem_f : f.mem = e.cpu.mem.writeN (addr a.out) outVal 8 := hf_step.2.2.2.2.1.trans (hs5_mem.trans hs4_mem)
  have hhold_f : HoldsU64 f.mem.read a.out (if hasEth1Bool m a then 1 else 0) := by
    refine ⟨by cases hasEth1Bool m a <;> decide, ?_⟩
    simp only [u64At, hmem_f]
    rw [readLE_writeN e.cpu.mem outVal a.out hout_fit]
    cases hb : hasEth1Bool m a <;> simp [outVal, hb]
  have hinch_f : ∀ p, ¬spec.writable m a p → ¬Contract.stack e p → f.mem.read p = m p := by
    intro p hnw _
    rw [hmem_f, writeN_read_outside _ outVal 8 a.out hout_fit p hnw, hadm.memory]
  have hret_f : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf_step.2.1, hret_eq]
    · rw [hf_step.2.2.1, hs5_rsp]
    · intro r hr
      have hne : r ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hf_step.2.2.2.1 r hne).trans (hs5_pres r hr)
    · exact hf_step.2.2.2.2.2.trans hs5_df
  -- Trace projection
  let tr := [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i6), (s3.rip, i9), (s4.rip, i12), (s5.rip, i14)]
  let obs := observe e.cpu (tr.map Prod.snd)
  have hobs : obs = [(e.cpu, i0), (s1, i2), (s2, i6), (s3, i9), (s4, i12), (s5, i14)] := rfl
  have ha0 : accessOf i0 e.cpu = [] := by simp [accessOf, i0, dataAccesses, operandAccess]
  have ha1 : accessOf i2 s1 = [⟨false, addr (a.validator + 48), 1⟩] := by
    simp [accessOf, i2, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs1_rdi, hval48_addr]
  have ha2 : accessOf i6 s2 = [] := by simp [accessOf, i6, dataAccesses, operandAccess]
  have ha3 : accessOf i9 s3 = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, i9, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs3_rsi]
  have ha4 : accessOf i12 s4 = [] := by simp [accessOf, i12, dataAccesses, operandAccess]
  have ha5 : accessOf i14 s5 = [⟨false, s5.regs.get .rsp, 8⟩] := rfl
  have hreads_all : (Contract.project e f tr).reads = [addr (a.validator + 48)].filter (nonStackCodeFilter e) := by
    change dataBytes e false obs = _
    rw [dataBytes_eq_filter, hobs]
    have hret_nil : (DataAccess.addresses ⟨false, s5.regs.get .rsp, 8⟩).filter (nonStackCodeFilter e) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨j, hj, rfl⟩
      have hstk : Contract.stack e (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold Contract.stack Contract.stackLow
        rw [hs5_rsp, hbound]
        have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
            BitVec.ofNat 64 j := by bv_omega
        rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hj
      simp [nonStackCodeFilter, hstk]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have haddr1 : DataAccess.addresses ⟨false, addr (a.validator + 48), 1⟩ = [addr (a.validator + 48)] := by
      simp [DataAccess.addresses]
    rw [haddr1, List.cons_append, List.nil_append, List.filter_cons, hret_nil]
  have hwrites_all : (Contract.project e f tr).writes =
      (List.range 8).map (fun j => addr a.out + BitVec.ofNat 64 j) := by
    change Contract.dataBytes e true obs = _
    unfold Contract.dataBytes
    rw [hobs]
    simp only [accessList, List.flatMap_cons, List.flatMap_nil, ha0, ha1, ha2, ha3, ha4, ha5,
      List.cons_append, List.nil_append, List.append_nil, List.filter_cons, List.filter_nil,
      beq_self_eq_true, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      DataAccess.addresses]
    rw [List.filter_eq_self]
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have hw : Within a.out 8 (addr a.out + BitVec.ofNat 64 j) := by
      rw [addr_add_nat]; unfold Within
      have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact hj
    simp [hout_no_stack _ hw, hout_no_code _ hw]
  have hcalls_all : (Contract.project e f tr).calls = [] := by
    change Contract.calls e obs = []
    rw [hobs]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hstk_all : (Contract.project e f tr).stack ≤ 8 := by
    change Contract.stackUse e obs ≤ 8
    rw [hobs]
    apply stackUse_le_of_all
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rsp_diff_le_8 _
    · rw [hs1_rsp]; exact rsp_diff_le_8 _
    · rw [hs2_regs, hs1_rsp]; exact rsp_diff_le_8 _
    · rw [hs3_rsp]; exact rsp_diff_le_8 _
    · rw [hs4_regs, hs3_rsp]; exact rsp_diff_le_8 _
    · rw [hs5_rsp]; exact rsp_diff_le_8 _
  refine ⟨f, tr, hrun, hclo, hrax_f, hhold_f, hinch_f, ?_, ?_, hcalls_all, hstk_all, rfl, hret_f,
    hreads_all, hwrites_all, hcalls_all, rfl, rfl⟩
  · intro p hp; rw [hwrites_all] at hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    change Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    rw [addr_add_nat]; unfold Within
    have hlt : a.out + j < 2 ^ 64 := by unfold Fits at hout_fit; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hj
  · intro p hp; rw [hreads_all] at hp
    simp only [List.mem_filter, List.mem_singleton] at hp
    rcases hp with ⟨rfl, _⟩
    left
    change Within a.validator 128 (addr (a.validator + 48))
    unfold Within
    have hlt : a.validator + 48 < 2 ^ 64 := by unfold Fits at hval_fit; omega
    simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-! ## Top-Level Theorems (`equal`, `publicTrace`, `nonVacuity`) -/

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hb⟩
  obtain ⟨f, tr, hrun, hclo, hstat, hres, hinch, hwr, hrd, hcl, hstk, hlen, hret, _⟩ :=
    eval_fn e m a hadm hb hfix hent
  refine ⟨⟨f, Contract.project e f tr, ⟨tr, hrun, hclo, rfl⟩⟩, ?_⟩
  rintro f' run ⟨tr', hrun', hclo', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hclo hrun' hclo'
  refine ⟨?_, hret⟩
  exact
    { result := ⟨hstat, hres⟩
      writes := fun p hp => Or.inl (hwr p hp)
      reads := fun p hp =>
        match hrd p hp with
        | Or.inl h => Or.inl h
        | Or.inr h => Or.inr (Or.inl h)
      unchanged := fun p hnw _ hns => hinch p hnw hns
      rollback := fun hnz p hst => False.elim hst
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcl] at hc; cases hc
      stack := hstk
      steps := by change tr.length ≤ 6; rw [hlen]; exact Nat.le_refl _
      effects := rfl }

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub _hmem hex1 hex2
  obtain ⟨f1', tr1, hrun1, hclo1, _, _, _, _, _, _, _, _, _, htr1⟩ :=
    eval_fn e₁ m₁ a hadm1 hb1 hfix1 hent1
  obtain ⟨f2', tr2, hrun2, hclo2, _, _, _, _, _, _, _, _, _, htr2⟩ :=
    eval_fn e₂ m₂ a hadm2 hb2 hfix2 hent2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclo1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclo2 hr2' hc2'
  rcases htr1 with ⟨hrd1, hwr1, hcl1, heff1, hst1⟩
  rcases htr2 with ⟨hrd2, hwr2, hcl2, heff2, hst2⟩
  have hfilt : nonStackCodeFilter e₁ = nonStackCodeFilter e₂ :=
    nonStackCodeFilter_eq e₁ e₂ hpub.1 hpub.2.1 hpub.2.2.2.1 hpub.2.2.2.2.2.1
  refine ⟨?_, ?_, hcl1.trans hcl2.symm, heff1.trans heff2.symm, hst1.trans hst2.symm⟩
  · rw [hrd1, hrd2, hfilt]
  · rw [hwr1, hwr2]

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
    { regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.validator)).set .rsi (addr a.out)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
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
  have hv0 : ⟨none, .mainnet, some .capella, 0⟩ ∈ variants := by decide
  have himg0 : HasImage e ⟨none, .mainnet, some .capella, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨none, .mainnet, some .capella, 0⟩, hv0, himg0⟩, ?_, rfl⟩⟩
  · refine ⟨by decide, by unfold Fits; simp [a], by decide, by unfold Fits; simp [a], ?_⟩
    unfold Apart; simp [a]
  · refine
      { valid := trivial
        loaded := ⟨by decide, bytes0_mem_read_all⟩
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu, argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := ⟨by decide, by decide⟩
        returnCanonical := by decide
        stackApart := fun p hp => by
          have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
            simpa [Contract.stack, Contract.stackLow, e, cpu, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x1000#64).toNat < 15
            bv_omega
          · change ¬Within 0x20000 128 p
            unfold Within
            bv_omega
          · change ¬Within 0x30000 8 p
            unfold Within
            bv_omega
        dataApart := fun p hp => by
          change Within 0x30000 8 p at hp
          change ¬(p - 0x1000#64).toNat < 15
          unfold Within at hp
          bv_omega
        codePerm := fun p hp => ⟨trivial, hp⟩
        stackPerm := fun p hp => ⟨trivial, Or.inr hp⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hp => ⟨trivial, Or.inl hp⟩ }

end Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential

namespace Lantern.X86_64.lantern_has_eth1_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.HasEth1WithdrawalCredential.Args :=
  Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.HasEth1WithdrawalCredential.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.HasEth1WithdrawalCredential.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.HasEth1WithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.HasEth1WithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_has_eth1_withdrawal_credential.nonVacuity

end Lantern.X86_64.lantern_has_eth1_withdrawal_credential
