import LanternReference.ComputeAttestationSubnetPrefixBits
import LanternModels.X86_64.lantern_compute_attestation_subnet_prefix_bitsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_compute_attestation_subnet_prefix_bits` (`fork` object, 25 bytes,
16 variants across `mainnet`/`minimal` and `phase0`..`gloas`).
-/
namespace Lantern.X86_64.lantern_compute_attestation_subnet_prefix_bits

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_attestation_subnet_prefix_bits
open Lantern.Reference
open Lantern.Reference.ComputeAttestationSubnetPrefixBits
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec

def argsList (a : Args) : List Nat := [a.config, a.out]

private def i0  : Instr := ⟨.mov .q (.reg .rax false) (.mem { base := some .rdi, disp := 368#64 }), 7⟩
private def i7  : Instr := ⟨.bin .add .q (.reg .rax false) (.imm 6#64), 4⟩
private def i11 : Instr := ⟨.jcc .b 6#64, 2⟩
private def i13 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax false), 3⟩
private def i16 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i18 : Instr := ⟨.ret, 1⟩
private def i19 : Instr := ⟨.mov .d (.reg .rax false) (.imm 4#64), 5⟩
private def i24 : Instr := ⟨.ret, 1⟩

def instrAt (off : Nat) : Option Instr :=
  match off with
  | 0  => some i0
  | 7  => some i7
  | 11 => some i11
  | 13 => some i13
  | 16 => some i16
  | 18 => some i18
  | 19 => some i19
  | 24 => some i24
  | _  => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 6

private theorem bytes0_size : bytes0.size = 25 := by decide

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem readN_congr (m1 m2 : Mem) (a : Val) (n : Nat)
    (h : ∀ k, k < n → m1.read (a + BitVec.ofNat 64 k) = m2.read (a + BitVec.ofNat 64 k)) :
    m1.readN a n = m2.readN a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.readN
    have h0 : m1.read a = m2.read a := by simpa using h 0 (by omega)
    have hrest : m1.readN (a + 1) n = m2.readN (a + 1) n := by
      apply ih
      intro k hk
      have hk1 := h (k + 1) (by omega)
      have heq : a + BitVec.ofNat 64 (k + 1) = (a + 1) + BitVec.ofNat 64 k := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [h0, hrest]

private theorem readSize_q_congr (m1 m2 : Mem) (a : Val)
    (h : ∀ k, k < 8 → m1.read (a + BitVec.ofNat 64 k) = m2.read (a + BitVec.ofNat 64 k)) :
    m1.readSize .q a = m2.readSize .q a :=
  readN_congr m1 m2 a 8 h

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 368#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 368#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ (s.regs.get .rax).toNat + 6) ∧
    s'.regs.get .rax = s.regs.get .rax + 6#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax) 6#64 s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax) 6#64)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q, Flags.add, Flags.addResult, Flags.addCF, trunc_q, uval_q,
    show (6#64 : Val).toNat = 6 from rfl]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i11 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i11 s = s.setRip (s.rip + 2#64 + 6#64) := by
      simp [X86.step, hstop, i11, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step i11 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i11, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, ite_eq_right hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i13 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i13, Op.lockIllegal, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  simp only [getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i16 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i16 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, i16, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]
    simp [Value.trunc]
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s = (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      ((s.setReg .q .rsp (s.regs.get .rsp + 8#64)).setRip
        (s.mem.readSize .q (s.regs.get .rsp))) := by
    simp [X86.step, hstop, hcanon, Cpu.readMem, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, ?_, rfl, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem dataAccesses_i0 (s : Cpu) :
    accessOf i0 s = [{ write := false, address := s.regs.get .rdi + 368#64, bytes := 8 }] := by
  simp [accessOf, i0, dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem dataAccesses_i7 (s : Cpu) : accessOf i7 s = [] := by
  simp [accessOf, i7, dataAccesses, operandAccess]

private theorem dataAccesses_i11 (s : Cpu) : accessOf i11 s = [] := by
  simp [accessOf, i11, dataAccesses]

private theorem dataAccesses_i13 (s : Cpu) :
    accessOf i13 s = [{ write := true, address := s.regs.get .rsi, bytes := 8 }] := by
  simp [accessOf, i13, dataAccesses, operandAccess, Ea.addr, Ea.offset]

private theorem dataAccesses_i16 (s : Cpu) : accessOf i16 s = [] := by
  simp [accessOf, i16, dataAccesses, operandAccess]

private theorem dataAccesses_i19 (s : Cpu) : accessOf i19 s = [] := by
  simp [accessOf, i19, dataAccesses, operandAccess]

private theorem mem_load_unchanged (mem1 mem2 : Mem) (base : Val) (bytes : ByteArray)
    (hload : bytesLoaded bytes base mem1)
    (heq : ∀ k : Fin bytes.size,
      mem2.read (base + BitVec.ofNat 64 k.val) = mem1.read (base + BitVec.ofNat 64 k.val)) :
    bytesLoaded bytes base mem2 := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  rw [heq k]
  exact (hload.2 k).2

private def expectedReads (e : Env) (a : Args) : List Lantern.Reference.Address :=
  (DataAccess.addresses ⟨false, addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS), 8⟩).filter
    fun p => !(decide (stack e p)) && !(decide (code e p))

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  if 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
  then []
  else (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
    fun p => !(decide (stack e p)) && !(decide (code e p))

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = expectedReads e a ∧
      (project e f trace).writes = expectedWrites e m a ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps =
        (if 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
         then 5 else 6) := by
  rcases hfix with ⟨htext, hfetch, hload, hoff, hvalid⟩
  rcases hent with ⟨hcfg_al, hcfg_fit, hcnt, hout_al, hout_fit, hapart⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := by
    rw [← hload]; exact hadm.loaded
  have hrip0 : e.cpu.rip = e.base + 0#64 := by simpa [hoff] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.config := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hcfg_extra_fit : Fits (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) 8 := by
    unfold Fits CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *
    omega
  have haddr_extra : addr a.config + 368#64 = addr (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    have h1 : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS < 2 ^ 64 := by
      unfold Fits at hcfg_extra_fit; omega
    simpa [CONFIG_ATTESTATION_SUBNET_EXTRA_BITS] using
      addr_add_nat a.config CONFIG_ATTESTATION_SUBNET_EXTRA_BITS h1

  -- Step 0: mov 368(%rdi), %rax
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hrip0 rfl (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  obtain ⟨hlive1, hmem1, hrip1, hdf1, hrax1, hreg1⟩ := hs1_eq ▸ step_i0 e.cpu hadm.live
  change s1.ms = none at hlive1; change s1.mem = e.cpu.mem at hmem1
  change s1.rip = e.cpu.rip + 7#64 at hrip1; change s1.flags.df = e.cpu.flags.df at hdf1
  change s1.regs.get .rax = e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + 368#64) at hrax1
  change ∀ g, g ≠ .rax → s1.regs.get g = e.cpu.regs.get g at hreg1
  have hload1 : bytesLoaded bytes0 e.base s1.mem := hmem1 ▸ hload0
  have hrip1' : s1.rip = e.base + 7#64 := by
    rw [hrip1, hrip0, BitVec.add_assoc]; rfl
  have hrax1_val : s1.regs.get .rax = BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)) := by
    rw [hrax1, hrdi, haddr_extra]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hadm.memory hcfg_extra_fit
  have hrax1_toNat : (s1.regs.get .rax).toNat = u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    rw [hrax1_val, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Lantern.Reference.ComputeAttestationSubnetPrefixBits.u64At_lt m _)]

  -- Step 1: add $6, %rax
  have hf1 : e.fetch s1 = some i7 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 7 i7 hload1 hrip1' rfl (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  obtain ⟨hlive2, hmem2, hrip2, hdf2, hcf2, hrax2, hreg2⟩ := hs2_eq ▸ step_i7 s1 hlive1
  change s2.ms = none at hlive2; change s2.mem = s1.mem at hmem2
  change s2.rip = s1.rip + 4#64 at hrip2; change s2.flags.df = s1.flags.df at hdf2
  change s2.flags.cf = decide (2 ^ 64 ≤ (s1.regs.get .rax).toNat + 6) at hcf2
  change s2.regs.get .rax = s1.regs.get .rax + 6#64 at hrax2
  change ∀ g, g ≠ .rax → s2.regs.get g = s1.regs.get g at hreg2
  have hload2 : bytesLoaded bytes0 e.base s2.mem := hmem2 ▸ hload1
  have hrip2' : s2.rip = e.base + 11#64 := by
    rw [hrip2, hrip1', BitVec.add_assoc]; rfl
  have hcf2' : s2.flags.cf = decide (2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
    rw [hcf2, hrax1_toNat]; rfl

  -- Step 2: jb +6
  have hf2 : e.fetch s2 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 11 i11 hload2 hrip2' rfl (by rw [bytes0_size]; decide)
  have hcan_jcc : s2.flags.cf = true → canonical (s2.rip + 2#64 + 6#64) = true := by
    intro _
    rw [hrip2', BitVec.add_assoc, BitVec.add_assoc]
    exact bytesLoaded_canonical_at hload2 19 (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i11 s2 := ⟨_, rfl⟩
  obtain ⟨hlive3, hmem3, hrip3, hdf3, hreg3⟩ := hs3_eq ▸ step_i11 s2 hlive2 hcan_jcc
  change s3.ms = none at hlive3; change s3.mem = s2.mem at hmem3
  change s3.rip = (if s2.flags.cf then s2.rip + 2#64 + 6#64 else s2.rip + 2#64) at hrip3
  change s3.flags.df = s2.flags.df at hdf3; change s3.regs = s2.regs at hreg3
  have hload3 : bytesLoaded bytes0 e.base s3.mem := hmem3 ▸ hload2

  by_cases hov : 2 ^ 64 ≤ u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT
  · -- Overflow branch: jb taken -> offset 19 (mov $4, %eax) -> offset 24 (ret)
    have hcf_true : s2.flags.cf = true := by rw [hcf2']; exact decide_eq_true hov
    have hrip3' : s3.rip = e.base + 19#64 := by
      simp only [hrip3, hcf_true, ↓reduceIte, hrip2', BitVec.add_assoc]; rfl
    have hf3 : e.fetch s3 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 19 i19 hload3 hrip3' rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i19 s3 := ⟨_, rfl⟩
    obtain ⟨hlive4, hmem4, hrip4, hdf4, hrax4, hreg4⟩ := hs4_eq ▸ step_i19 s3 hlive3
    change s4.ms = none at hlive4; change s4.mem = s3.mem at hmem4
    change s4.rip = s3.rip + 5#64 at hrip4; change s4.flags.df = s3.flags.df at hdf4
    change s4.regs.get .rax = 4#64 at hrax4; change ∀ g, g ≠ .rax → s4.regs.get g = s3.regs.get g at hreg4
    have hload4 : bytesLoaded bytes0 e.base s4.mem := hmem4 ▸ hload3
    have hrip4' : s4.rip = e.base + 24#64 := by
      rw [hrip4, hrip3', BitVec.add_assoc]; rfl
    have hf4 : e.fetch s4 = some i24 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 24 i24 hload4 hrip4' rfl (by rw [bytes0_size]; decide)
    have hmem4_eq : s4.mem = e.cpu.mem := by rw [hmem4, hmem3, hmem2, hmem1]
    have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hreg4 .rsp (by decide), hreg3, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
    have hcanon_ret : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hmem4_eq, hrsp4]; exact hadm.returnCanonical
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i24 s4 := ⟨_, rfl⟩
    obtain ⟨hlive5, hmem5, hrip5, hrsp5, hdf5, hreg5⟩ := hs5_eq ▸ step_ret s4 hlive4 hcanon_ret
    change s5.ms = none at hlive5; change s5.mem = s4.mem at hmem5
    change s5.rip = s4.mem.readSize .q (s4.regs.get .rsp) at hrip5
    change s5.regs.get .rsp = s4.regs.get .rsp + 8#64 at hrsp5
    change s5.flags.df = s4.flags.df at hdf5; change ∀ g, g ≠ .rsp → s5.regs.get g = s4.regs.get g at hreg5

    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i11), (s3.rip, i19), (s4.rip, i24)]
    have hrun : Run e.fetch e.cpu trace s5 := by
      refine Run.step hadm.live hf0 ?_
      rw [← hs1_eq]; refine Run.step hlive1 hf1 ?_
      rw [← hs2_eq]; refine Run.step hlive2 hf2 ?_
      rw [← hs3_eq]; refine Run.step hlive3 hf3 ?_
      rw [← hs4_eq]; refine Run.step hlive4 hf4 ?_
      rw [← hs5_eq]; exact Run.nil s5
    have hcl : closes 0 trace = true := rfl
    have hmem5_eq : s5.mem = e.cpu.mem := by rw [hmem5, hmem4_eq]
    have hafter : ∀ p, s5.mem.read p = m p := fun p => by rw [hmem5_eq, hadm.memory p]
    have hobs : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i0), (s1, i7), (s2, i11), (s3, i19), (s4, i24)] := by
      simp [trace, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq]
    have hstack_eq : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
      rw [hobs]
      refine stackUse_eq_of_const e _ 8 ?_ (by simp)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · bv_omega
      · rw [hreg1 .rsp (by decide)]; bv_omega
      · rw [hreg2 .rsp (by decide), hreg1 .rsp (by decide)]; bv_omega
      · rw [hreg3, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]; bv_omega
      · rw [hrsp4]; bv_omega
    have hwrites_nil : dataBytes e true (observe e.cpu (trace.map Prod.snd)) = [] := by
      rw [hobs]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i7, i11, i19, i24]
    have hcalls_nil : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
      rw [hobs]
      refine calls_eq_nil_of_no_call e _ ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hb_eq : e.bound = 8 := hbound
    have hret_filt := ret_accesses_filtered e s4 i24 rfl (by rw [hb_eq]; decide) (by rw [hb_eq]; decide) hrsp4
    have hreads_eq : (project e s5 trace).reads = expectedReads e a := by
      dsimp only [project, expectedReads]
      rw [hobs, show [(e.cpu, i0), (s1, i7), (s2, i11), (s3, i19), (s4, i24)] =
          [(e.cpu, i0)] ++ ([(s1, i7), (s2, i11), (s3, i19)] ++ [(s4, i24)]) from rfl,
        dataBytes_append, dataBytes_append]
      have hnil_mid : dataBytes e false [(s1, i7), (s2, i11), (s3, i19)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i7, i11, i19]
      have hnil_ret : dataBytes e false [(s4, i24)] = [] := by
        simpa [dataBytes, accessList] using hret_filt.1
      rw [hnil_mid, hnil_ret, List.nil_append, List.append_nil]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset,
        DataAccess.addresses, hrdi, haddr_extra]
    have hreads_sub : ∀ p ∈ dataBytes e false (observe e.cpu (trace.map Prod.snd)), spec.readable m a p := by
      intro p hp
      change p ∈ (project e s5 trace).reads at hp
      rw [hreads_eq] at hp
      simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      have hwithin := within_of_add hcfg_extra_fit hj
      unfold Within CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at hwithin
      change a.config ≤ _ ∧ _ < a.config + CONFIG_SIZE
      unfold CONFIG_ATTESTATION_SUBNET_EXTRA_BITS CONFIG_SIZE
      omega
    have hwrites_eq : (project e s5 trace).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites]
      rw [hwrites_nil, ite_eq_left hov]
    refine ⟨s5, trace, hrun, hcl, ?_, ?_, hreads_eq, hwrites_eq, hcalls_nil, rfl, by
      dsimp only [project, trace]; rw [ite_eq_left hov]; rfl⟩
    · refine
        { result := by
            have hst : (project e s5 trace).status = Status.INVALID_OVERFLOW := by
              dsimp only [project]; rw [hreg5 .rax (by decide), hrax4]; rfl
            rw [Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec_result_eq m a _ _,
              result_overflow hcnt hov]
            exact hst
          writes := fun p hp => by dsimp only [project] at hp; rw [hwrites_nil] at hp; cases hp
          reads := fun p hp => Or.inl (hreads_sub p hp)
          unchanged := fun p _ _ _ => by dsimp only [project]; exact hafter p
          rollback := fun _ p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls_nil] at hc; cases hc
          stack := by dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl 8
          steps := by dsimp only [project]; change 5 ≤ 6; omega
          effects := rfl }
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrip5, hmem4_eq, hrsp4]
      · rw [hrsp5, hrsp4]; rfl
      · intro g hg
        have hg_rsp : g ≠ .rsp := by revert g hg; decide
        have hg_rax : g ≠ .rax := by revert g hg; decide
        rw [hreg5 g hg_rsp, hreg4 g hg_rax, hreg3, hreg2 g hg_rax, hreg1 g hg_rax]
      · rw [hdf5, hdf4, hdf3, hdf2, hdf1, hadm.direction]

  · -- Success branch: jb not taken -> offset 13 -> offset 16 -> offset 18 (ret)
    have hlt : u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT < 2 ^ 64 := by
      omega
    have hcf_false : s2.flags.cf = false := by
      rw [hcf2']; exact decide_eq_false (by intro h; exact hov h)
    have hrip3' : s3.rip = e.base + 13#64 := by
      simp only [hrip3, hcf_false, Bool.false_eq_true, ↓reduceIte, hrip2', BitVec.add_assoc]; rfl
    have hf3 : e.fetch s3 = some i13 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 13 i13 hload3 hrip3' rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i13 s3 := ⟨_, rfl⟩
    obtain ⟨hlive4, hmem4, hrip4, hdf4, hreg4⟩ := hs4_eq ▸ step_i13 s3 hlive3
    change s4.ms = none at hlive4; change s4.mem = s3.mem.writeSize .q (s3.regs.get .rsi) (s3.regs.get .rax) at hmem4
    change s4.rip = s3.rip + 3#64 at hrip4; change s4.flags.df = s3.flags.df at hdf4
    change ∀ g, s4.regs.get g = s3.regs.get g at hreg4
    have hrsi3 : s3.regs.get .rsi = addr a.out := by
      rw [hreg3, hreg2 .rsi (by decide), hreg1 .rsi (by decide), hrsi]
    have hrax3_val : s3.regs.get .rax = BitVec.ofNat 64 (u64At m (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) + CEILLOG2_ATTESTATION_SUBNET_COUNT) := by
      rw [hreg3, hrax2, hrax1_val]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Lantern.Reference.ComputeAttestationSubnetPrefixBits.u64At_lt m _),
        show (6#64 : Val).toNat = 6 from rfl, BitVec.toNat_ofNat]
      unfold CEILLOG2_ATTESTATION_SUBNET_COUNT at hlt ⊢
      rw [Nat.mod_eq_of_lt hlt]
    have hmem3_eq : s3.mem = e.cpu.mem := by rw [hmem3, hmem2, hmem1]
    have hnot_code_out : ∀ k : Fin bytes0.size,
        ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
      intro k hk
      apply hadm.dataApart _ hk
      have hlt_sz : (e.base + BitVec.ofNat 64 k.val - e.base).toNat = k.val := by
        have hk_lt : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk_lt]
      rw [code, hlt_sz, htext]
      exact k.isLt
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by
      refine mem_load_unchanged s3.mem s4.mem e.base bytes0 hload3 fun k => ?_
      rw [hmem4, hrsi3]
      exact writeSize_q_unchanged s3.mem a.out _ hout_fit _ (hnot_code_out k)
    have hrip4' : s4.rip = e.base + 16#64 := by
      rw [hrip4, hrip3', BitVec.add_assoc]; rfl

    -- Step 4: xor %eax, %eax
    have hf4 : e.fetch s4 = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 16 i16 hload4 hrip4' rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i16 s4 := ⟨_, rfl⟩
    obtain ⟨hlive5, hmem5, hrip5, hdf5, hrax5, hreg5⟩ := hs5_eq ▸ step_i16 s4 hlive4
    change s5.ms = none at hlive5; change s5.mem = s4.mem at hmem5
    change s5.rip = s4.rip + 2#64 at hrip5; change s5.flags.df = s4.flags.df at hdf5
    change s5.regs.get .rax = 0#64 at hrax5; change ∀ g, g ≠ .rax → s5.regs.get g = s4.regs.get g at hreg5
    have hload5 : bytesLoaded bytes0 e.base s5.mem := hmem5 ▸ hload4
    have hrip5' : s5.rip = e.base + 18#64 := by
      rw [hrip5, hrip4', BitVec.add_assoc]; rfl

    -- Step 5: ret
    have hf5 : e.fetch s5 = some i18 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 18 i18 hload5 hrip5' rfl (by rw [bytes0_size]; decide)
    have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hreg5 .rsp (by decide), hreg4, hreg3, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
    have hnot_out_rsp : ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        unfold stack stackLow
        rw [hbound]
        have h1 : e.cpu.regs.get .rsp + 8 - 8#64 = e.cpu.regs.get .rsp := by bv_omega
        rw [show BitVec.ofNat 64 (spec.stackBound .x86_64 m a) = 8#64 from rfl, h1]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        exact hj
      exact (hadm.stackApart _ hstk).2.2
    have hret_slot_eq : s5.mem.readSize .q (s5.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hmem5, hmem4, hmem3_eq, hrsi3, hrsp5]
      apply readSize_q_congr
      intro j hj
      exact writeSize_q_unchanged e.cpu.mem a.out _ hout_fit _ (hnot_out_rsp j hj)
    have hcanon_ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hret_slot_eq]; exact hadm.returnCanonical
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i18 s5 := ⟨_, rfl⟩
    obtain ⟨hlive6, hmem6, hrip6, hrsp6, hdf6, hreg6⟩ := hs6_eq ▸ step_ret s5 hlive5 hcanon_ret
    change s6.ms = none at hlive6; change s6.mem = s5.mem at hmem6
    change s6.rip = s5.mem.readSize .q (s5.regs.get .rsp) at hrip6
    change s6.regs.get .rsp = s5.regs.get .rsp + 8#64 at hrsp6
    change s6.flags.df = s5.flags.df at hdf6; change ∀ g, g ≠ .rsp → s6.regs.get g = s5.regs.get g at hreg6

    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i11), (s3.rip, i13), (s4.rip, i16), (s5.rip, i18)]
    have hrun : Run e.fetch e.cpu trace s6 := by
      refine Run.step hadm.live hf0 ?_
      rw [← hs1_eq]; refine Run.step hlive1 hf1 ?_
      rw [← hs2_eq]; refine Run.step hlive2 hf2 ?_
      rw [← hs3_eq]; refine Run.step hlive3 hf3 ?_
      rw [← hs4_eq]; refine Run.step hlive4 hf4 ?_
      rw [← hs5_eq]; refine Run.step hlive5 hf5 ?_
      rw [← hs6_eq]; exact Run.nil s6
    have hcl : closes 0 trace = true := rfl
    have hmem6_eq : s6.mem = e.cpu.mem.writeSize .q (addr a.out) (s3.regs.get .rax) := by
      rw [hmem6, hmem5, hmem4, hmem3_eq, hrsi3]
    have hobs : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i0), (s1, i7), (s2, i11), (s3, i13), (s4, i16), (s5, i18)] := by
      simp [trace, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq]
    have hstack_eq : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
      rw [hobs]
      refine stackUse_eq_of_const e _ 8 ?_ (by simp)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · bv_omega
      · rw [hreg1 .rsp (by decide)]; bv_omega
      · rw [hreg2 .rsp (by decide), hreg1 .rsp (by decide)]; bv_omega
      · rw [hreg3, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]; bv_omega
      · rw [hreg4 .rsp, hreg3, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]; bv_omega
      · rw [hrsp5]; bv_omega
    have hcalls_nil : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
      rw [hobs]
      refine calls_eq_nil_of_no_call e _ ?_
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hb_eq : e.bound = 8 := hbound
    have hret_filt := ret_accesses_filtered e s5 i18 rfl (by rw [hb_eq]; decide) (by rw [hb_eq]; decide) hrsp5
    have hreads_eq : (project e s6 trace).reads = expectedReads e a := by
      dsimp only [project, expectedReads]
      rw [hobs, show [(e.cpu, i0), (s1, i7), (s2, i11), (s3, i13), (s4, i16), (s5, i18)] =
          [(e.cpu, i0)] ++ ([(s1, i7), (s2, i11), (s3, i13), (s4, i16)] ++ [(s5, i18)]) from rfl,
        dataBytes_append, dataBytes_append]
      have hnil_mid : dataBytes e false [(s1, i7), (s2, i11), (s3, i13), (s4, i16)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i7, i11, i13, i16]
      have hnil_ret : dataBytes e false [(s5, i18)] = [] := by
        simpa [dataBytes, accessList] using hret_filt.1
      rw [hnil_mid, hnil_ret, List.nil_append, List.append_nil]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset,
        DataAccess.addresses, hrdi, haddr_extra]
    have hwrites_eq : (project e s6 trace).writes = expectedWrites e m a := by
      dsimp only [project, expectedWrites]
      rw [hobs, show [(e.cpu, i0), (s1, i7), (s2, i11), (s3, i13), (s4, i16), (s5, i18)] =
          [(e.cpu, i0), (s1, i7), (s2, i11)] ++ ([(s3, i13)] ++ [(s4, i16), (s5, i18)]) from rfl,
        dataBytes_append, dataBytes_append]
      have hnil1 : dataBytes e true [(e.cpu, i0), (s1, i7), (s2, i11)] = [] := by
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i7, i11]
      have hnil2 : dataBytes e true [(s4, i16), (s5, i18)] = [] := by
        have hnil16 : dataBytes e true [(s4, i16)] = [] := by
          simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i16]
        have hnil_ret : dataBytes e true [(s5, i18)] = [] := by
          simpa [dataBytes, accessList] using hret_filt.2
        rw [show [(s4, i16), (s5, i18)] = [(s4, i16)] ++ [(s5, i18)] from rfl,
          dataBytes_append, hnil16, hnil_ret, List.nil_append]
      rw [hnil1, hnil2, List.nil_append, List.append_nil, ite_eq_right hov]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i13, Ea.addr, Ea.offset,
        DataAccess.addresses, hrsi3]
    have hreads_sub : ∀ p ∈ dataBytes e false (observe e.cpu (trace.map Prod.snd)), spec.readable m a p := by
      intro p hp
      change p ∈ (project e s6 trace).reads at hp
      rw [hreads_eq] at hp
      simp only [expectedReads, DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      have hwithin := within_of_add hcfg_extra_fit hj
      unfold Within CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at hwithin
      change a.config ≤ _ ∧ _ < a.config + CONFIG_SIZE
      unfold CONFIG_ATTESTATION_SUBNET_EXTRA_BITS CONFIG_SIZE
      omega
    have hwrites_sub : ∀ p ∈ dataBytes e true (observe e.cpu (trace.map Prod.snd)), spec.writable m a p := by
      intro p hp
      change p ∈ (project e s6 trace).writes at hp
      rw [hwrites_eq] at hp
      dsimp only [expectedWrites] at hp
      simp only [hov, ↓reduceIte] at hp
      simp only [DataAccess.addresses, List.mem_filter, List.mem_map,
        List.mem_range, Bool.and_eq_true] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
      exact within_of_add hout_fit hj
    refine ⟨s6, trace, hrun, hcl, ?_, ?_, hreads_eq, hwrites_eq, hcalls_nil, rfl, by
      dsimp only [project, trace]; rw [ite_eq_right hov]; rfl⟩
    · refine
        { result := by
            rw [Lantern.Reference.ComputeAttestationSubnetPrefixBits.spec_result_eq m a _ _,
              result_no_overflow hcnt hlt]
            refine ⟨?_, ?_⟩
            · dsimp only [project]; rw [hreg6 .rax (by decide), hrax5]; rfl
            · refine ⟨hlt, ?_⟩
              dsimp only [project]; rw [hmem6_eq]
              change readLE (e.cpu.mem.writeN (addr a.out) (s3.regs.get .rax) 8).read a.out 8 = _
              rw [readLE_write8 e.cpu.mem a.out _ hout_fit, hrax3_val, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold CEILLOG2_ATTESTATION_SUBNET_COUNT at hlt; omega)]
          writes := fun p hp => Or.inl (hwrites_sub p hp)
          reads := fun p hp => Or.inl (hreads_sub p hp)
          unchanged := fun p hnw _ _ => by
            dsimp only [project]
            rw [hmem6_eq]
            change (e.cpu.mem.writeN (addr a.out) (s3.regs.get .rax) 8).read p = m p
            rw [writeN_read_outside_within e.cpu.mem (s3.regs.get .rax) 8 a.out hout_fit p hnw, hadm.memory p]
          rollback := fun _ p hst => False.elim hst
          noFailedEffects := fun _ => rfl
          calls := fun c hc => by dsimp only [project] at hc; rw [hcalls_nil] at hc; cases hc
          stack := by dsimp only [project]; rw [hstack_eq]; exact Nat.le_refl 8
          steps := by dsimp only [project]; change 6 ≤ 6; omega
          effects := rfl }
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrip6, hret_slot_eq]
      · rw [hrsp6, hrsp5]; rfl
      · intro g hg
        have hg_rsp : g ≠ .rsp := by revert g hg; decide
        have hg_rax : g ≠ .rax := by revert g hg; decide
        rw [hreg6 g hg_rsp, hreg5 g hg_rax, hreg4 g, hreg3, hreg2 g hg_rax, hreg1 g hg_rax]
      · rw [hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hadm.direction]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem publicTrace_core (e₁ e₂ : Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (f₁ f₂ : Cpu) (r₁ r₂ : Run)
    (hent1 : spec.entry m₁ a) (hent2 : spec.entry m₂ a)
    (hfix1 : fixEnv e₁) (hadm1 : Admissible (argsList a) (spec.readable m₁ a) (spec.writable m₁ a) e₁ m₁)
    (hb1 : e₁.bound = spec.stackBound .x86_64 m₁ a)
    (hfix2 : fixEnv e₂) (hadm2 : Admissible (argsList a) (spec.readable m₂ a) (spec.writable m₂ a) e₂ m₂)
    (hb2 : e₂.bound = spec.stackBound .x86_64 m₂ a)
    (hpub : SamePublic e₁ e₂)
    (hnonsec : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p)
    (hex1 : Exec e₁ f₁ r₁) (hex2 : Exec e₂ f₂ r₂) :
    r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧
      r₁.effects = r₂.effects ∧ r₁.steps = r₂.steps := by
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hp₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hp₂⟩
  obtain ⟨f₁', tr₁', hr₁', hc₁', _, _, hrds₁, hwr₁, hcl₁, heff₁, hst₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hr₂', hc₂', _, _, hrds₂, hwr₂, hcl₂, heff₂, hst₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hr₁' hc₁'
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hr₂' hc₂'
  rw [hp₁, hp₂]
  have hcfg_extra_fit : Fits (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) 8 := by
    obtain ⟨_, hcfg_fit, _⟩ := hent1
    unfold Fits CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
  have hu64_eq : u64At m₁ (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) =
      u64At m₂ (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS) := by
    have hcongr : ∀ (n b : Nat),
        (∀ j < n, m₁ (addr (b + j)) = m₂ (addr (b + j))) →
        readLE m₁ b n = readLE m₂ b n := by
      intro n
      induction n with
      | zero => intro b _; rfl
      | succ n ih =>
        intro b hb
        unfold readLE byteAt
        have h0 : m₁ (addr b) = m₂ (addr b) := by simpa using hb 0 (by omega)
        have hrest : readLE m₁ (b + 1) n = readLE m₂ (b + 1) n := by
          apply ih
          intro j hj
          have h1 := hb (j + 1) (by omega)
          rwa [show b + (j + 1) = (b + 1) + j by omega] at h1
        rw [h0, hrest]
    apply hcongr 8 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS)
    intro j hj
    apply hnonsec
    · have h1 : a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j < 2 ^ 64 := by
        unfold Fits at hcfg_extra_fit; omega
      change a.config ≤ (BitVec.ofNat 64 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j)).toNat ∧
        (BitVec.ofNat 64 (a.config + CONFIG_ATTESTATION_SUBNET_EXTRA_BITS + j)).toNat < a.config + CONFIG_SIZE
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
      unfold CONFIG_SIZE CONFIG_ATTESTATION_SUBNET_EXTRA_BITS at *; omega
    · exact id
  rcases hpub with ⟨hbase, hts, _, hbd, _, hrsp, _, _⟩
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p; simp only [stack, stackLow, hrsp, hbd]
  have hcd_eq : ∀ p, code e₁ p ↔ code e₂ p := by
    intro p; simp only [code, hbase, hts]
  have hfilt_eq : ∀ (p : Lantern.Reference.Address),
      (!(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (!(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro p
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      by_cases h1 : stack e₁ p
      · simp [h1, (hstk_eq p).mp h1]
      · simp [h1, mt (hstk_eq p).mpr h1]
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      by_cases h1 : code e₁ p
      · simp [h1, (hcd_eq p).mp h1]
      · simp [h1, mt (hcd_eq p).mpr h1]
    rw [hs, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrds₁, hrds₂]; exact List.filter_congr fun p _ => hfilt_eq p
  · rw [hwr₁, hwr₂]; dsimp only [expectedWrites]; rw [hu64_eq]
    split
    · rfl
    · exact List.filter_congr fun p _ => hfilt_eq p
  · rw [hcl₁, hcl₂]
  · rw [heff₁, heff₂]
  · rw [hst₁, hst₂, hu64_eq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hnonsec hex1 hex2
  exact publicTrace_core e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hfix1 hadm1 hb1 hfix2 hadm2 hb2 hpub hnonsec hex1 hex2

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x21000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := (mkCodeMem base bytes0).write (addr (a.config + CONFIG_ATTESTATION_SUBNET_COUNT)) 64#8
  let regs : Regs :=
    ((({} : Regs).set .rsp rsp).set .rdi (addr a.config)).set .rsi (addr a.out)
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - 8#64)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - 8#64)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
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
  have hload0 : bytesLoaded bytes0 base (mkCodeMem base bytes0) :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hload : bytesLoaded bytes0 base mem := by
    refine mem_load_unchanged (mkCodeMem base bytes0) mem base bytes0 hload0 fun k => ?_
    have hne : base + BitVec.ofNat 64 k.val ≠ addr (a.config + CONFIG_ATTESTATION_SUBNET_COUNT) := by
      intro heq
      have hkt := congrArg BitVec.toNat heq
      have hk : k.val < 25 := by rw [← bytes0_size]; exact k.isLt
      simp only [base, a, CONFIG_ATTESTATION_SUBNET_COUNT, addr, Lantern.Reference.addr,
        BitVec.toNat_add, BitVec.toNat_ofNat] at hkt
      omega
    exact Mem.read_write_ne _ _ _ _ hne
  have hcnt : u64At mem.read (a.config + CONFIG_ATTESTATION_SUBNET_COUNT) = ATTESTATION_SUBNET_COUNT := by
    decide
  refine ⟨e, mem.read, a,
    ⟨by decide, by unfold Fits CONFIG_SIZE; decide, hcnt,
     by decide, by unfold Fits; decide, by unfold Apart CONFIG_SIZE; decide⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => simp [argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := ⟨by decide, by decide⟩
      returnCanonical := by decide
      stackApart := fun p hp => by
        change (p - (rsp + 8 - 8#64)).toNat < 8 at hp
        have hsp : rsp + 8 - 8#64 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · intro hc
          change (p - 0x1000#64).toNat < 25 at hc
          rw [BitVec.toNat_sub, show (0x1000#64 : Val).toNat = 0x1000 from rfl] at hc
          have plt := p.isLt
          have hlo := hp_nat.1
          omega
        · intro h1
          have h1' : 0x20000 ≤ p.toNat ∧ p.toNat < 0x20000 + 1928 := h1
          have hhi := hp_nat.2
          omega
        · intro h2
          have h2' : 0x21000 ≤ p.toNat ∧ p.toNat < 0x21000 + 8 := h2
          have hhi := hp_nat.2
          omega
      dataApart := fun p hp hc => by
        have hp' : 0x21000 ≤ p.toNat ∧ p.toNat < 0x21000 + 8 := hp
        change (p - 0x1000#64).toNat < 25 at hc
        rw [BitVec.toNat_sub, show (0x1000#64 : Val).toNat = 0x1000 from rfl] at hc
        have plt := p.isLt
        have hlo := hp'.1
        omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.X86_64.lantern_compute_attestation_subnet_prefix_bits
