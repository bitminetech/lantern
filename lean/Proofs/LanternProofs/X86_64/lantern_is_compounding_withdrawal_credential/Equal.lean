import LanternReference.IsCompoundingWithdrawalCredential
import LanternModels.X86_64.lantern_is_compounding_withdrawal_credentialImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_compounding_withdrawal_credential`.
-/
namespace Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_compounding_withdrawal_credential
open Lantern.Reference
open Lantern.Reference.IsCompoundingWithdrawalCredential
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

def stepBound : Memory → Args → Nat := fun _ _ => 6

private def i0  : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i2  : Instr := ⟨.bin .cmp .b (.mem { base := some .rdi }) (.imm 2#64), 3⟩
private def i5  : Instr := ⟨.setcc .e (.reg .rax false), 3⟩
private def i8  : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private def i11 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i13 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 2  => some i2
  | 5  => some i5
  | 8  => some i8
  | 11 => some i11
  | 13 => some i13
  | _  => none

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 14 := rfl

private theorem addr_add_one (a : Nat) : addr a + 1 = addr (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem writeN_read_outside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (p : Lantern.Reference.Address),
      ¬Within a n p → (mem.writeN (addr a) v n).read p = mem.read p
  | 0, _, _, _, _ => rfl
  | n + 1, a, h, p, hp => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
    have hp1 : ¬Within (a + 1) n p := by
      intro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩
    have hNe : p ≠ addr a := by
      intro heq
      apply hp
      rw [heq, addr]
      change a ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < a + (n + 1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_refl _, by omega⟩
    rw [Mem.writeN, hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) p hp1,
      Mem.read_write_ne _ _ _ _ hNe]

private theorem writeN_read_inside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (i : Nat) (_hi : i < n),
      (mem.writeN (addr a) v n).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8)
  | 0, _, _, i, hi => by omega
  | n + 1, a, h, 0, _ => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
    have hp : ¬Within (a + 1) n (addr (a + 0)) := by
      intro ⟨h1, _⟩
      simp only [Nat.add_zero, addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    rw [Mem.writeN, hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) _ hp]
    simp
  | n + 1, a, h, i + 1, hi => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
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

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem setReg_b_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .b r v).regs.get r = Value.writeView .b (s.regs.get r) v := by
  cases r <;> rfl

private theorem setReg_b_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .b r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem flags_sub_b_zf (b : BitVec 8) (f : Flags) :
    (Flags.sub .b (b.setWidth 64) 2#64 f).zf = decide (b = 2#8) := by
  unfold Flags.sub Flags.fromResult Flags.subResult Value.isZero Value.trunc Size.mask
  dsimp only
  by_cases h : b = 2#8
  · subst h; decide
  · have hne : ((b.setWidth 64 - 2#64) &&& 255#64) &&& 255#64 ≠ 0#64 := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      have hb : b.toNat < 256 := b.isLt
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat] at h1
      rw [show (255 % 2 ^ 64 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h1
      rw [show (2#8 : BitVec 8).toNat = 2 from rfl]
      omega
    simp [hne, h]

private theorem writeView_b_zero (c : Bool) :
    Value.writeView .b 0#64 (if c then 1#64 else 0#64) = (if c then 1#64 else 0#64) := by
  cases c <;> decide

private theorem step_xor_eax (s : Cpu) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), len⟩ s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]
    simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i2 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i2 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.mem.read (s.regs.get .rdi) = 2#8) ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .b 2#64 = 2#64 := by decide
  have heq : X86.step i2 s =
      (s.setFlags (Flags.sub .b (s.mem.readSize .b (s.regs.get .rdi)) 2#64 s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, i2, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, rfl⟩
  have hread : s.mem.readSize .b (s.regs.get .rdi) = (s.mem.read (s.regs.get .rdi)).setWidth 64 := by
    simp [Mem.readSize, Mem.readN]
  rw [Cpu.setRip_flags, Cpu.setFlags_flags, hread, flags_sub_b_zf]

private theorem step_i5 (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i5 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (if s.flags.zf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i5 s =
      (s.setReg .b .rax (if s.flags.zf then 1#64 else 0#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i5, Op.lockIllegal, Cpu.writeOperand, Cc.eval]
    by_cases hzf : s.flags.zf <;> simp [hzf]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_b_val, hrax, writeView_b_zero]
  · intro g hg; rw [Cpu.setRip_regs, setReg_b_ne _ _ _ _ hg]

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧
    s'.mem = s.mem.writeN (s.regs.get .rsi) (s.regs.get .rax) 8 ∧
    s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.writeMem .q (s.regs.get .rsi) (s.regs.get .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i8, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i13 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, i13, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem addr_span_8 (base : Val) :
    (List.range 8).map (fun j => base + BitVec.ofNat 64 j) =
      [base, base + 1, base + 2, base + 3, base + 4, base + 5, base + 6, base + 7] := by
  simp [List.range_succ, BitVec.add_zero]

private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length = 6 ∧
      f.mem = e.cpu.mem.writeN (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) 8 ∧
      f.regs.get .rax = 0#64 ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
        [e.cpu.regs.get .rdi].filter (fun p => !decide (stack e p) && !decide (code e p)) ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
          (fun p => !decide (stack e p) && !decide (code e p)) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
  rcases hfix with ⟨htext, hentryOff, hfetch, hload, _⟩
  have hloaded : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload]; exact hadm.loaded
  have hfit_out : Fits a.out 8 := hentry.2.2.2.1
  have hrdi : e.cpu.regs.get .rdi = addr a.withdrawal_credentials := by
    have h := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h
  have hrsi : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentryOff]
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hloaded hpc0 rfl (by decide)
  -- Step 0: xor eax, eax
  let s1 := X86.step i0 e.cpu
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrax1, hother1⟩ := step_xor_eax e.cpu 2 hadm.live
  have hpc1 : s1.rip = e.base + BitVec.ofNat 64 2 := by
    rw [show s1.rip = e.cpu.rip + 2#64 from hrip1, hpc0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by
    rw [show s1.mem = e.cpu.mem from hmem1]; exact hloaded
  have hf1 : e.fetch s1 = some i2 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 2 i2 hload1 hpc1 rfl (by decide)
  have hrdi1 : s1.regs.get .rdi = addr a.withdrawal_credentials := by
    rw [show s1.regs.get .rdi = e.cpu.regs.get .rdi from hother1 .rdi (by decide), hrdi]
  have hrsi1 : s1.regs.get .rsi = addr a.out := by
    rw [show s1.regs.get .rsi = e.cpu.regs.get .rsi from hother1 .rsi (by decide), hrsi]
  have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (X86.step i0 e.cpu).regs.get .rsp = _
    exact hother1 .rsp (by decide)
  -- Step 1: cmpb $2, (%rdi)
  let s2 := X86.step i2 s1
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hzf2, hregs2⟩ := step_i2 s1 hlive1
  have hpc2 : s2.rip = e.base + BitVec.ofNat 64 5 := by
    change (X86.step i2 s1).rip = _
    rw [hrip2, hpc1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by
    change bytesLoaded bytes0 e.base (X86.step i2 s1).mem
    rw [hmem2]; exact hload1
  have hf2 : e.fetch s2 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 5 i5 hload2 hpc2 rfl (by decide)
  have hzf2' : s2.flags.zf = isCompoundingBool m a := by
    change (X86.step i2 s1).flags.zf = _
    rw [hzf2, show s1.mem = e.cpu.mem from hmem1, hrdi1, hadm.memory (addr a.withdrawal_credentials), isCompoundingBool_eq]
  have hrax2 : s2.regs.get .rax = 0#64 := by
    change (X86.step i2 s1).regs.get .rax = _
    rw [hregs2]; exact hrax1
  -- Step 2: sete %al
  let s3 := X86.step i5 s2
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hrax3, hother3⟩ := step_i5 s2 hlive2 hrax2
  have hpc3 : s3.rip = e.base + BitVec.ofNat 64 8 := by
    change (X86.step i5 s2).rip = _
    rw [hrip3, hpc2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload3 : bytesLoaded bytes0 e.base s3.mem := by
    change bytesLoaded bytes0 e.base (X86.step i5 s2).mem
    rw [hmem3]; exact hload2
  have hf3 : e.fetch s3 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 8 i8 hload3 hpc3 rfl (by decide)
  have hrax3' : s3.regs.get .rax = (if isCompoundingBool m a then 1#64 else 0#64) := by
    change (X86.step i5 s2).regs.get .rax = _
    rw [hrax3, hzf2']
  have hrsi3 : s3.regs.get .rsi = addr a.out := by
    change (X86.step i5 s2).regs.get .rsi = _
    rw [hother3 .rsi (by decide), hregs2]; exact hrsi1
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (X86.step i5 s2).regs.get .rsp = _
    rw [hother3 .rsp (by decide), hregs2]; exact hrsp1
  -- Step 3: mov %rax, (%rsi)
  let s4 := X86.step i8 s3
  obtain ⟨hlive4, hmem4, hrip4, hdf4, hregs4⟩ := step_i8 s3 hlive3
  have hpc4 : s4.rip = e.base + BitVec.ofNat 64 11 := by
    change (X86.step i8 s3).rip = _
    rw [hrip4, hpc3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmem4_eq : s4.mem = e.cpu.mem.writeN (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) 8 := by
    change (X86.step i8 s3).mem = _
    rw [hmem4, hmem3, hmem2, show s1.mem = e.cpu.mem from hmem1, hrsi3, hrax3']
  have hdisj_code : ∀ k < bytes0.size, ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hwin
    exact hadm.dataApart (e.base + BitVec.ofNat 64 k) hwin (by
      show (e.base + BitVec.ofNat 64 k - e.base).toNat < e.textSize
      rw [htext, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by rw [bytes0_size] at hk; omega)]
      exact hk)
  have hload4 : bytesLoaded bytes0 e.base s4.mem := by
    refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
    rw [hmem4_eq, writeN_read_outside _ _ 8 a.out hfit_out _ (hdisj_code k.val k.isLt)]
    exact (hloaded.2 k).2
  have hf4 : e.fetch s4 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s4 11 i11 hload4 hpc4 rfl (by decide)
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (X86.step i8 s3).regs.get .rsp = _
    rw [hregs4]; exact hrsp3
  -- Step 4: xor eax, eax
  let s5 := X86.step i11 s4
  obtain ⟨hlive5, hmem5, hrip5, hdf5, hrax5, hother5⟩ := step_xor_eax s4 2 hlive4
  have hpc5 : s5.rip = e.base + BitVec.ofNat 64 13 := by
    have h5 : s5.rip = s4.rip + 2#64 := hrip5
    rw [h5, hpc4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hload5 : bytesLoaded bytes0 e.base s5.mem := by
    rw [show s5.mem = s4.mem from hmem5]; exact hload4
  have hf5 : e.fetch s5 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s5 13 i13 hload5 hpc5 rfl (by decide)
  have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (X86.step ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ s4).regs.get .rsp = _
    rw [hother5 .rsp (by decide)]; exact hrsp4
  have hret_mem_eq : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have hm : s5.mem = s4.mem := hmem5
    rw [hm, hmem4_eq, hrsp5]
    have hdisj : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj hw
      apply (hadm.stackApart (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) ?_).2.2 hw
      show (e.cpu.regs.get .rsp + BitVec.ofNat 64 j - stackLow e).toNat < e.bound
      have hb8 : e.bound = 8 := by rw [hbound]; rfl
      rw [hb8, stackLow, hb8]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
      rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hreadN_eq : ∀ n (hn : n ≤ 8) (off : Nat) (hoff : off + n ≤ 8),
        (e.cpu.mem.writeN (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) 8).readN
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) n =
        e.cpu.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) n := by
      intro n
      induction n with
      | zero => intro _ _ _; simp [Mem.readN]
      | succ n ih =>
        intro hn off hoff
        simp only [Mem.readN]
        have h1 := writeN_read_outside e.cpu.mem (if isCompoundingBool m a then 1#64 else 0#64)
          8 a.out hfit_out _ (hdisj off (by omega))
        have h2 := ih (by omega) (off + 1) (by omega)
        have hadd : e.cpu.regs.get .rsp + BitVec.ofNat 64 off + 1 =
            e.cpu.regs.get .rsp + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [h1, hadd, h2]
    simp only [Mem.readSize]
    have h8 := hreadN_eq 8 (Nat.le_refl _) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h8
    exact h8
  have hcanon5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hret_mem_eq]; exact hadm.returnCanonical
  -- Step 5: ret
  let s6 := X86.step i13 s5
  obtain ⟨hlive6, hmem6, hrip6, hrsp6, hdf6, hother6⟩ := step_i13 s5 hlive5 hcanon5
  -- Assemble Run
  let trace : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i5), (s3.rip, i8), (s4.rip, i11), (s5.rip, i13)]
  have hrun : Run e.fetch e.cpu trace s6 :=
    .step hadm.live hf0
      (.step hlive1 hf1
        (.step hlive2 hf2
          (.step hlive3 hf3
            (.step hlive4 hf4
              (.step hlive5 hf5 (.nil s6))))))
  have hcloses : closes 0 trace = true := rfl
  have hret : Returned e s6 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (X86.step i13 s5).rip = _; rw [hrip6, hret_mem_eq]
    · change (X86.step i13 s5).regs.get .rsp = _; rw [hrsp6, hrsp5]; rfl
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        intro heq; subst heq; simp [sysvCalleeSaved] at hg
      have hne_rax : g ≠ .rax := by
        intro heq; subst heq; simp [sysvCalleeSaved] at hg
      change (X86.step i13 s5).regs.get g = _
      rw [hother6 g hne_rsp, show s5.regs.get g = s4.regs.get g from hother5 g hne_rax, hregs4, hother3 g hne_rax, hregs2]; exact hother1 g hne_rax
    · change (X86.step i13 s5).flags.df = false
      rw [hdf6, show s5.flags.df = s4.flags.df from hdf5, hdf4, hdf3, hdf2, show s1.flags.df = e.cpu.flags.df from hdf1, hadm.direction]
  have hmem6_eq : s6.mem = e.cpu.mem.writeN (addr a.out) (if isCompoundingBool m a then 1#64 else 0#64) 8 := by
    change (X86.step i13 s5).mem = _
    rw [hmem6]; rw [show s5.mem = s4.mem from hmem5]; exact hmem4_eq
  have hrax6 : s6.regs.get .rax = 0#64 := by
    change (X86.step i13 s5).regs.get .rax = _
    rw [hother6 .rax (by decide)]; exact hrax5
  -- Trace observations
  have hobs_eq : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i2), (s2, i5), (s3, i8), (s4, i11), (s5, i13)] := by
    simp only [trace, List.map, observe]; rfl
  have hrsp_eqs : s1.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s2.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s5.regs.get .rsp = e.cpu.regs.get .rsp :=
    ⟨hrsp1, by change (X86.step i2 s1).regs.get .rsp = _; rw [hregs2]; exact hrsp1, hrsp3, hrsp4, hrsp5⟩
  have hret_filt : dataBytes e false [(s5, i13)] = [] := by
    have hbd8 : e.bound = 8 := by rw [hbound]; rfl
    have hbd_lt : e.bound < 2 ^ 64 := by rw [hbd8]; decide
    exact (ret_accesses_filtered e s5 i13 rfl (by rw [hbd8]; exact Nat.le_refl _) hbd_lt hrsp5).1
  have hacc_i0 : accessOf i0 e.cpu = [] := rfl
  have hacc_i5 : accessOf i5 s2 = [] := rfl
  have hacc_i11 : accessOf i11 s4 = [] := rfl
  have hacc_i2 : accessOf i2 s1 = [⟨false, s1.regs.get .rdi, 1⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.offset, i2]
  have hacc_i8 : accessOf i8 s3 = [⟨true, s3.regs.get .rsi, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.offset, i8]
  have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
      [e.cpu.regs.get .rdi].filter (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_eq]
    have hsplit : [(e.cpu, i0), (s1, i2), (s2, i5), (s3, i8), (s4, i11), (s5, i13)] =
        [(e.cpu, i0), (s1, i2), (s2, i5), (s3, i8), (s4, i11)] ++ [(s5, i13)] := rfl
    rw [hsplit, dataBytes_append, hret_filt, List.append_nil]
    simp [dataBytes, accessList, hacc_i0, hacc_i2, hacc_i5, hacc_i8, hacc_i11,
      DataAccess.addresses, hrdi1, hrdi]
  have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rsi + BitVec.ofNat 64 k)).filter
        (fun p => !decide (stack e p) && !decide (code e p)) := by
    rw [hobs_eq]
    have hacc_i13 : accessOf i13 s5 = [⟨false, s5.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i13]
    simp [dataBytes, accessList, hacc_i0, hacc_i2, hacc_i5, hacc_i8, hacc_i11, hacc_i13,
      DataAccess.addresses, hrsi3, hrsi, addr_span_8]
  have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
    rw [hobs_eq]
    simp [calls, callName, i0, i2, i5, i8, i11, i13]
  have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
    rw [hobs_eq]
    apply stackUse_eq_of_const _ _ 8
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · bv_omega
      · rw [hrsp_eqs.1]; bv_omega
      · rw [hrsp_eqs.2.1]; bv_omega
      · rw [hrsp_eqs.2.2.1]; bv_omega
      · rw [hrsp_eqs.2.2.2.1]; bv_omega
      · rw [hrsp_eqs.2.2.2.2]; bv_omega
    · simp
  refine ⟨s6, trace, hrun, hcloses, rfl, hmem6_eq, hrax6, hret, hreads, hwrites, hcalls, hstack⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  obtain ⟨f, trace, hrun, hcloses, hlen, hmem, hrax, hret, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hfix hadm_base hbound hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcloses, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcloses' hrun hcloses
  refine ⟨?_, hret⟩
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := ?_
      calls := ?_
      stack := ?_
      steps := ?_
      effects := ?_ }
  · refine ⟨?_, ?_⟩
    · simp [project, hrax, Status.OK]
    · simp only [HoldsU64, project]
      refine ⟨by split <;> decide, ?_⟩
      rw [hmem]
      change readLE (fun p => (e.cpu.mem.writeN (addr a.out)
        (if isCompoundingBool m a then 1#64 else 0#64) 8).read p) a.out 8 = _
      rw [readLE_writeN _ _ _ hentry.2.2.2.1]
      split <;> simp
  · intro p hp
    simp only [project, hwrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨k, hk, rfl⟩, _⟩
    have hrsi : e.cpu.regs.get .rsi = addr a.out := by
      have h := hadm_base.argValues 1 (by simp [argsList])
      simpa [argsList, sysvArgRegs] using h
    rw [hrsi]
    left
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 k)
    unfold Within
    have hfit : Fits a.out 8 := hentry.2.2.2.1
    have hout64 : a.out < 2 ^ 64 := by unfold Fits at hfit; omega
    have hk64 : k < 2 ^ 64 := by omega
    have hsum64 : a.out + k < 2 ^ 64 := by unfold Fits at hfit; omega
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hout64, Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hsum64]
    omega
  · intro p hp
    simp only [project, hreads, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, _⟩
    have hrdi : e.cpu.regs.get .rdi = addr a.withdrawal_credentials := by
      have h := hadm_base.argValues 0 (by simp [argsList])
      simpa [argsList, sysvArgRegs] using h
    rw [hrdi]
    left
    show Within a.withdrawal_credentials 32 (addr a.withdrawal_credentials)
    unfold Within
    have hfit : Fits a.withdrawal_credentials 32 := hentry.2.1
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
    omega
  · intro p hnw _ _
    simp only [project]
    rw [hmem]
    have hnw' : ¬Within a.out 8 p := hnw
    rw [writeN_read_outside _ _ 8 a.out hentry.2.2.2.1 p hnw']
    exact hadm_base.memory p
  · intro _ p hst; cases hst
  · intro _; rfl
  · intro c hc; simp only [project, hcalls] at hc; cases hc
  · simp only [project, hstack]; exact Nat.le_refl _
  · simp only [project, hlen, stepBound]; exact Nat.le_refl _
  · simp only [project]; trivial

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 hadm1 hadm2 hpub _ hex1 hex2
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  rcases hadm1 with ⟨hfix1, hadm1_base, hbound1⟩
  rcases hadm2 with ⟨hfix2, hadm2_base, hbound2⟩
  obtain ⟨f1', tr1, hrun1, hcl1, hlen1, _, hrax1, _, hreads1, hwrites1, hcalls1, _⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1_base hbound1 he1
  obtain ⟨f2', tr2, hrun2, hcl2, hlen2, _, hrax2, _, hreads2, hwrites2, hcalls2, _⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2_base hbound2 he2
  rcases hex1 with ⟨tr1', hrun1', hcl1', rfl⟩
  rcases hex2 with ⟨tr2', hrun2', hcl2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1' hcl1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2' hcl2' hrun2 hcl2
  rcases hpub with ⟨hbase, htext, _, hbd, _, hrsp, _, hargs⟩
  have hrdi : e₁.cpu.regs.get .rdi = e₂.cpu.regs.get .rdi := hargs .rdi (by simp [sysvArgRegs])
  have hrsi : e₁.cpu.regs.get .rsi = e₂.cpu.regs.get .rsi := hargs .rsi (by simp [sysvArgRegs])
  have hfilt_eq : ∀ (xs : List Lantern.Reference.Address),
      xs.filter (fun p => !decide (stack e₁ p) && !decide (code e₁ p)) =
      xs.filter (fun p => !decide (stack e₂ p) && !decide (code e₂ p)) := by
    intro xs
    congr 1
    funext p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      rw [decide_eq_decide]; simp [stack, stackLow, hrsp, hbd]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      rw [decide_eq_decide]; simp [code, hbase, htext]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [project, hreads1, hreads2, hrdi]; exact hfilt_eq _
  · simp only [project, hwrites1, hwrites2, hrsi]; exact hfilt_eq _
  · simp [project, hcalls1, hcalls2]
  · rfl
  · simp [project, hlen1, hlen2]

section Witness

private def wBase : Val := 0x100000#64
private def wRsp  : Val := 0x300008#64
private def wArgs : Args := ⟨0x200000, 0x200100⟩

private def wMem : Mem :=
  { bytes := (List.range bytes0.size).map fun i => (wBase + BitVec.ofNat 64 i, bytes0[i]!.toBitVec) }

private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.withdrawal_credentials, rsi := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Contract.Env where
  base := wBase
  textSize := bytes0.size
  fetch := fetchAt bytes0 instrAt wBase
  loaded := bytesLoaded bytes0 wBase
  valid := True
  calleeName := fun _ => ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - wBase).toNat < bytes0.size }
  bound := 8
  entryOffset := 0

private theorem wLoaded : bytesLoaded bytes0 wBase wMem := by
  refine ⟨by decide, fun k => ⟨?_, ?_⟩⟩
  · have hDec : ∀ j : Fin bytes0.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin bytes0.size, wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 (bytes0[j.val]).toNat := by decide
    exact hDec k

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wM wArgs
    unfold entry Fits Apart wArgs
    decide
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by decide
        argValues := by
          intro i hi
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun p hs => ⟨trivial, Or.inr (by
          simpa [stack, stackLow, wEnv, wCpu, Regs.get, wRsp] using hs)⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hp
      have h1 : (p - 0x300008#64).toNat < 8 := by
        simpa [stack, stackLow, wEnv, wCpu, Regs.get, wRsp] using hp
      have hP1 : p = 0x300008#64 + (p - 0x300008#64) := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hp' : 0x300008 ≤ p.toNat ∧ p.toNat < 0x300010 := by
        rw [hP1, BitVec.toNat_add, show (0x300008#64 : Val).toNat = 0x300008 by decide,
          Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        have hc1 : (p - wBase).toNat < bytes0.size := hc
        have hP2 : p = wBase + (p - wBase) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
        have hc' : 0x100000 ≤ p.toNat ∧ p.toNat < 0x10000e := by
          have hsz : (p - wBase).toNat < 14 := hc1
          rw [hP2, BitVec.toNat_add, show wBase.toNat = 0x100000 by decide,
            Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      · intro hr
        change Within 0x200000 32 p at hr
        simp only [Within] at hr
        omega
      · intro hw
        change Within 0x200100 8 p at hw
        simp only [Within] at hw
        omega
    · intro p hw hc
      change Within 0x200100 8 p at hw
      simp only [Within] at hw
      have hc1 : (p - wBase).toNat < bytes0.size := hc
      have hP2 : p = wBase + (p - wBase) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hc' : 0x100000 ≤ p.toNat ∧ p.toNat < 0x10000e := by
        have hsz : (p - wBase).toNat < 14 := hc1
        rw [hP2, BitVec.toNat_add, show wBase.toNat = 0x100000 by decide,
          Nat.mod_eq_of_lt (by omega)]
        omega
      omega

end Witness

end Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential

namespace Lantern.X86_64.lantern_is_compounding_withdrawal_credential

abbrev machine : Lantern.Contract.Machine Lantern.Reference.IsCompoundingWithdrawalCredential.Args :=
  Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.IsCompoundingWithdrawalCredential.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.stepBound

theorem equal :
    Lantern.Reference.IsCompoundingWithdrawalCredential.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.equal

theorem publicTrace :
    Lantern.Reference.IsCompoundingWithdrawalCredential.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.IsCompoundingWithdrawalCredential.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_is_compounding_withdrawal_credential.nonVacuity

end Lantern.X86_64.lantern_is_compounding_withdrawal_credential
