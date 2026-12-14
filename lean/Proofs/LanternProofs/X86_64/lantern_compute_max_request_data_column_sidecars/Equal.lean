import LanternReference.ComputeMaxRequestDataColumnSidecars
import LanternModels.X86_64.lantern_compute_max_request_data_column_sidecarsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_max_request_data_column_sidecars` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across both presets (`mainnet`, `minimal`)
and `fulu`/`gloas` forks, covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_max_request_data_column_sidecars
open Lantern.Reference
open Lantern.Reference.ComputeMaxRequestDataColumnSidecars
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

private theorem bytes0_size : bytes0.size = 29 := by decide

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 320#64 }), 7⟩
private def i7  : Instr := ⟨.mov .d (.reg .rcx) (.imm 128#64), 5⟩
private def i12 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
private def i15 : Instr := ⟨.jcc .b 6#64, 2⟩
private def i17 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i20 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i22 : Instr := ⟨.ret, 1⟩
private def i23 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i28 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 7  => some i7
  | 12 => some i12
  | 15 => some i15
  | 17 => some i17
  | 20 => some i20
  | 22 => some i22
  | 23 => some i23
  | 28 => some i28
  | _  => none

def HasImage (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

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

private theorem setReg_d_val (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .d r v).regs.get r = Value.trunc .d v := by
  cases r <;> rfl

private theorem setReg_d_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .d r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' _ hne.symm

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 320#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 320#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = 128#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      (s.setReg .d .rcx (Value.trunc .d 128#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_i12 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i12 s
    let lo := s.regs.get .rax
    let b := s.regs.get .rcx
    let p := lo.toNat * b.toNat
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    s'.flags.cf = (BitVec.ofNat 64 (p / 2 ^ 64) != 0) ∧
    s'.regs.get .rax = BitVec.ofNat 64 (p % 2 ^ 64) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i12 s =
      let a := s.getReg .q .rcx
      let lo := s.getReg .q .rax
      let (l, h) := Value.mulPair .q lo a
      let ovf := Value.mulOverflow .q lo a
      let s4 := s.undefBit.2.undefBit.2.undefBit.2.undefBit.2
      ((s4.setFlags (Flags.mulFlags ovf s.undefBit.1 s.undefBit.2.undefBit.1
        s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags)).setMdPair .q l h).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, Cpu.readOperand]
  rw [heq]
  simp only [getReg_q, uval_q, Size.bits, Cpu.setMdPair, Value.mulPair, Value.mulOverflow,
    Flags.mulFlags, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  refine ⟨hlive, rfl, trivial, rfl, rfl, ?_, ?_⟩
  · rw [setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]
  · intro g hrax hrdx
    rw [setReg_q_ne _ .rdx g _ hrdx, setReg_q_ne _ .rax g _ hrax]

private theorem step_i15 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 6#64) = true) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 6#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have hc : canonical (s.rip + 2#64 + 6#64) = true := hcan hcf
    have heq : X86.step i15 s = { s with rip := s.rip + 2#64 + 6#64 } := by
      simp [X86.step, hstop, i15, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hc]
    rw [heq]
    simp [hcf, hlive]
  · have hcf' : s.flags.cf = false := Bool.eq_false_iff.mpr hcf
    have heq : X86.step i15 s = { s with rip := s.rip + 2#64 } := by
      simp [X86.step, hstop, i15, Op.lockIllegal, Cc.eval, hcf', Cpu.setRip]
    rw [heq]
    simp [hcf', hlive]

private theorem step_i17 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i17 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i17 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i17, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i20 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i20 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i20 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i20, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; rfl
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]; rfl

private theorem step_i23 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i23 s = (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i23, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_d_val]; decide
  · intro g hg; rw [Cpu.setRip_regs, setReg_d_ne _ _ _ _ hg]

private theorem step_ret (i : Instr) (hi : i = i22 ∨ i = i28) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    rcases hi with rfl | rfl <;> simp [X86.step, hstop, i22, i28, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, setReg_q_same s .rsp _, rfl, fun g hg => setReg_q_ne _ _ _ _ hg⟩

private theorem mul_ovf_decide (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 ((x * 128) / 2 ^ 64) != 0) = decide (2 ^ 64 ≤ x * 128) := by
  have hlt : (x * 128) / 2 ^ 64 < 2 ^ 64 := by
    have hmul : x * 128 < 2 ^ 64 * 128 := Nat.mul_lt_mul_of_pos_right hx (by decide)
    omega
  by_cases hge : 2 ^ 64 ≤ x * 128
  · have hpos : 0 < (x * 128) / 2 ^ 64 := Nat.div_pos hge (by decide)
    have hne : BitVec.ofNat 64 ((x * 128) / 2 ^ 64) ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
      change (x * 128) / 2 ^ 64 = 0 at ht
      omega
    simp [hge, hne]
  · have hz : (x * 128) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, hz]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      (Contract.project e f trace).reads =
        (((List.range 8).map fun k => addr (a.config + 320) + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) ∧
      (Contract.project e f trace).writes =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          (((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
            fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)))
        else []) ∧
      (Contract.project e f trace).calls = [] ∧
      (Contract.project e f trace).steps =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 7 else 6) ∧
      spec.Guarantees .x86_64 stepBound (Contract.stack e) m a (Contract.project e f trace) ∧
      Contract.Returned e f := by
  rcases hfix with ⟨htext_eq, hfetch_eq, hload_eq, hcent, hval⟩
  have hm := hadm.memory
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_eq]; exact hadm.loaded
  have harg0 : e.cpu.regs.get .rdi = addr a.config := by
    have h0 := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h0
  have harg1 : e.cpu.regs.get .rsi = addr a.out := by
    have h1 := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs] using h1
  rcases hent with ⟨_, _, hfit_cfg, hfit_out, _hapart⟩
  have hfit_field : Fits (a.config + 320) 8 := by
    unfold Fits at hfit_cfg ⊢; unfold configSize at hfit_cfg; omega
  have hcfg_add : addr a.config + 320#64 = addr (a.config + 320) :=
    addr_add_nat a.config 320 (by unfold Fits at hfit_cfg; unfold configSize at hfit_cfg; omega)
  have hf_at : ∀ s off i, s.mem = e.cpu.mem → s.rip = e.base + BitVec.ofNat 64 off →
      instrAt off = some i → off + i.len ≤ 29 → e.fetch s = some i := by
    intro s off i hsm hsr hi hfit
    rw [hfetch_eq]
    exact fetchAt_of_loaded bytes0 instrAt e.base s off i
      (hsm ▸ hload0) hsr hi (by rw [bytes0_size]; exact hfit) (by omega)
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hcent]
  -- Step 0: mov 0x140(%rdi), %rax
  have hf0 : e.fetch e.cpu = some i0 := hf_at e.cpu 0 i0 rfl hrip0 rfl (by decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 := hs1_eq ▸ step_i0 e.cpu hadm.live
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 7 := by
    rw [hs1.2.2.1, hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs1.2.2.2.2.1, harg0, hcfg_add]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.config + 320) hm hfit_field
  -- Step 1: mov $128, %ecx
  have hf7 : e.fetch s1 = some i7 := hf_at s1 7 i7 hs1.2.1 hs1_rip rfl (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hs2 := hs2_eq ▸ step_i7 s1 hs1.1
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 12 := by
    rw [hs2.2.2.1, hs1_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At m (a.config + 320)) := by
    rw [hs2.2.2.2.2.2 .rax (by decide), hs1_rax]
  have hs2_rcx : s2.regs.get .rcx = 128#64 := hs2.2.2.2.2.1
  -- Step 2: mul %rcx
  have hmem2 : s2.mem = e.cpu.mem := hs2.2.1.trans hs1.2.1
  have hf12 : e.fetch s2 = some i12 := hf_at s2 12 i12 hmem2 hs2_rip rfl (by decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i12 s2 := ⟨_, rfl⟩
  have hs3 := hs3_eq ▸ step_i12 s2 hs2.1
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 15 := by
    rw [hs3.2.2.1, hs2_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx64 : u64At m (a.config + 320) < 2 ^ 64 := Mem.u64At_lt m (a.config + 320)
  have hs2_rax_nat : (s2.regs.get .rax).toNat = u64At m (a.config + 320) := by
    rw [hs2_rax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]
  have hs2_rcx_nat : (s2.regs.get .rcx).toNat = 128 := by rw [hs2_rcx]; decide
  have hcf_eq : s3.flags.cf = decide (2 ^ 64 ≤ u64At m (a.config + 320) * 128) := by
    rw [hs3.2.2.2.2.1, hs2_rax_nat, hs2_rcx_nat]
    exact mul_ovf_decide (u64At m (a.config + 320)) hx64
  have hmem3 : s3.mem = e.cpu.mem := hs3.2.1.trans hmem2
  have hf15 : e.fetch s3 = some i15 := hf_at s3 15 i15 hmem3 hs3_rip rfl (by decide)
  have hcan_br : s3.flags.cf = true → canonical (s3.rip + 2#64 + 6#64) = true := by
    intro _
    rw [hs3_rip, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bytesLoaded_canonical_at hload0 23 (by rw [bytes0_size]; decide)
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i15 s3 := ⟨_, rfl⟩
  have hs4 := hs4_eq ▸ step_i15 s3 hs3.1 hcan_br
  have hstack_eq8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hread_i0 : ((accessOf i0 e.cpu).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
      fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) =
      ((List.range 8).map fun k => addr (a.config + 320) + BitVec.ofNat 64 k).filter
        fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)) := by
    have hacc : accessOf i0 e.cpu = [⟨false, e.cpu.regs.get .rdi + 320#64, 8⟩] := by
      simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset]
    rw [hacc, harg0, hcfg_add]
    simp [DataAccess.addresses]
  have hwrite_i0 : ((accessOf i0 e.cpu).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
      fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q))) = [] := by
    simp [accessOf, dataAccesses, i0, operandAccess]
  have hread_mem_ok : ∀ q ∈ ((List.range 8).map fun k => addr (a.config + 320) + BitVec.ofNat 64 k).filter
      fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)),
      spec.readable m a q ∨ spec.writable m a q ∨ spec.resourceFootprint m a q := by
    intro q hq
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨⟨k, hk, rfl⟩, _⟩
    left
    change Within a.config configSize (addr (a.config + 320) + BitVec.ofNat 64 k)
    rw [← hcfg_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      addr_add_nat a.config (320 + k) (by unfold Fits configSize at hfit_cfg; omega)]
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hfit_cfg; omega)]
    unfold configSize; omega
  have hbound8 : 8 ≤ e.bound := by rw [hbound]; change 8 ≤ 8; decide
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound]; change 8 < 2 ^ 64; decide
  by_cases hlt : u64At m (a.config + 320) * 128 < 2 ^ 64
  · -- Branch: no overflow (7 steps)
    have hcf_false : s3.flags.cf = false := by
      rw [hcf_eq]; simp [show ¬(2 ^ 64 ≤ u64At m (a.config + 320) * 128) by omega]
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 17 := by
      rw [hs4.2.2.1, hcf_false, ite_eq_right Bool.false_ne_true, hs3_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (u64At m (a.config + 320) * 128) := by
      rw [hs4.2.2.2.2, hs3.2.2.2.2.2.1, hs2_rax_nat, hs2_rcx_nat, Nat.mod_eq_of_lt hlt]
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by
      rw [hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsi (by decide) (by decide),
        hs2.2.2.2.2.2 .rsi (by decide), hs1.2.2.2.2.2 .rsi (by decide), harg1]
    have hmem4 : s4.mem = e.cpu.mem := hs4.2.1.trans hmem3
    have hf17 : e.fetch s4 = some i17 := hf_at s4 17 i17 hmem4 hs4_rip rfl (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i17 s4 := ⟨_, rfl⟩
    have hs5 := hs5_eq ▸ step_i17 s4 hs4.1
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 20 := by
      rw [hs5.2.2.1, hs4_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs5_mem : s5.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128)) := by
      rw [hs5.2.1, hs4_rsi, hs4_rax, hmem4]
    have hf20_load : bytesLoaded bytes0 e.base s5.mem := by
      refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
      rw [hs5_mem]
      have hk64 : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
      have hnw : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        exact hadm.dataApart (e.base + BitVec.ofNat 64 k.val) hw (by
          change ((e.base + BitVec.ofNat 64 k.val) - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hk64, htext_eq]
          exact k.isLt)
      rw [writeSize_q_unchanged e.cpu.mem a.out _ hfit_out _ hnw]
      exact (hload0.2 k).2
    have hf20 : e.fetch s5 = some i20 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 20 i20
        hf20_load hs5_rip rfl (by rw [bytes0_size]; decide) (by omega)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i20 s5 := ⟨_, rfl⟩
    have hs6 := hs6_eq ▸ step_i20 s5 hs5.1
    have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 22 := by
      rw [hs6.2.2.1, hs5_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hf22 : e.fetch s6 = some i22 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded bytes0 instrAt e.base s6 22 i22
        (hs6.2.1 ▸ hf20_load) hs6_rip rfl (by rw [bytes0_size]; decide) (by omega)
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs6.2.2.2.2.2 .rsp (by decide), hs5.2.2.2.2, hs4.2.2.2.2,
        hs3.2.2.2.2.2.2 .rsp (by decide) (by decide), hs2.2.2.2.2.2 .rsp (by decide),
        hs1.2.2.2.2.2 .rsp (by decide)]
    have hrsp_nw : ∀ j < 8, ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj hw
      have hstk : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - stackLow e).toNat < e.bound
        have hlow : stackLow e = e.cpu.regs.get .rsp := by
          unfold stackLow; rw [hbound]; exact BitVec.add_sub_cancel _ _
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), hbound]
        exact hj
      exact (hadm.stackApart _ hstk).2.2 hw
    have hs6_ret_read : s6.mem.readSize .q (s6.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs6.2.1, hs5_mem, hs6_rsp]
      change (e.cpu.mem.writeSize .q (addr a.out) _).readN (e.cpu.regs.get .rsp) 8 =
        e.cpu.mem.readN (e.cpu.regs.get .rsp) 8
      exact readN_congr _ _ _ 8 fun k hk =>
        writeSize_q_unchanged e.cpu.mem a.out _ hfit_out _ (hrsp_nw k hk)
    have hcan6 : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
      rw [hs6_ret_read]; exact hadm.returnCanonical
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i22 s6 := ⟨_, rfl⟩
    have hs7 := hs7_eq ▸ step_ret i22 (Or.inl rfl) s6 hs6.1 hcan6
    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i12), (s3.rip, i15),
       (s4.rip, i17), (s5.rip, i20), (s6.rip, i22)]
    have hrun : Run e.fetch e.cpu trace s7 :=
      .step hadm.live hf0 (hs1_eq ▸ .step hs1.1 hf7 (hs2_eq ▸ .step hs2.1 hf12
        (hs3_eq ▸ .step hs3.1 hf15 (hs4_eq ▸ .step hs4.1 hf17
          (hs5_eq ▸ .step hs5.1 hf20 (hs6_eq ▸ .step hs6.1 hf22 (hs7_eq ▸ .nil _)))))))
    have hcl : closes 0 trace = true := by
      simp [trace, closes, isReturn, isCall, i0, i7, i12, i15, i17, i20, i22]
    have hobs : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i17), (s5, i20), (s6, i22)] := by
      simp [trace, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
    have hret_flt := ret_accesses_filtered e s6 i22 rfl hbound8 hbound_lt hs6_rsp
    have hreads : (Contract.project e s7 trace).reads =
        ((List.range 8).map fun k => addr (a.config + 320) + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)) := by
      change Contract.dataBytes e false (observe e.cpu (trace.map Prod.snd)) = _
      rw [hobs]
      rw [show [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i17), (s5, i20), (s6, i22)] =
          [(e.cpu, i0)] ++ [(s1, i7), (s2, i12), (s3, i15)] ++ [(s4, i17)] ++ [(s5, i20)] ++ [(s6, i22)] from rfl]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append]
      have hno1 : Contract.dataBytes e false [(s1, i7), (s2, i12), (s3, i15)] = [] :=
        dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
          simp [accessList, accessOf, dataAccesses, i7, i12, i15, operandAccess] at hx)
      have hno2 : Contract.dataBytes e false [(s4, i17)] = [] := by
        simp [Contract.dataBytes, accessList, accessOf, dataAccesses, i17, operandAccess]
      have hno3 : Contract.dataBytes e false [(s5, i20)] = [] := by
        simp [Contract.dataBytes, accessList, accessOf, dataAccesses, i20, operandAccess]
      have hno4 : Contract.dataBytes e false [(s6, i22)] = [] := hret_flt.1
      rw [hno1, hno2, hno3, hno4, List.append_nil, List.append_nil, List.append_nil, List.append_nil]
      simpa [Contract.dataBytes, accessList] using hread_i0
    have hwrites : (Contract.project e s7 trace).writes =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          (((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
            fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)))
        else []) := by
      simp only [hlt, ↓reduceIte]
      change Contract.dataBytes e true (observe e.cpu (trace.map Prod.snd)) = _
      rw [hobs]
      rw [show [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i17), (s5, i20), (s6, i22)] =
          [(e.cpu, i0)] ++ [(s1, i7), (s2, i12), (s3, i15)] ++ [(s4, i17)] ++ [(s5, i20)] ++ [(s6, i22)] from rfl]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append]
      have hno0 : Contract.dataBytes e true [(e.cpu, i0)] = [] := by
        simpa [Contract.dataBytes, accessList] using hwrite_i0
      have hno1 : Contract.dataBytes e true [(s1, i7), (s2, i12), (s3, i15)] = [] :=
        dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
          simp [accessList, accessOf, dataAccesses, i7, i12, i15, operandAccess] at hx)
      have hno3 : Contract.dataBytes e true [(s5, i20)] = [] := by
        simp [Contract.dataBytes, accessList, accessOf, dataAccesses, i20, operandAccess]
      have hno4 : Contract.dataBytes e true [(s6, i22)] = [] := hret_flt.2
      rw [hno0, hno1, hno3, hno4, List.nil_append, List.nil_append, List.append_nil, List.append_nil]
      have hacc4 : accessOf i17 s4 = [⟨true, s4.regs.get .rsi, 8⟩] := by
        simp [accessOf, dataAccesses, i17, operandAccess, Ea.addr, Ea.offset]
      simp [Contract.dataBytes, accessList, hacc4, hs4_rsi, DataAccess.addresses]
    have hcalls : (Contract.project e s7 trace).calls = [] := by
      change Contract.calls e (observe e.cpu (trace.map Prod.snd)) = []
      rw [hobs]
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isCall, i0, i7, i12, i15, i17, i20, i22])
    have hsteps : (Contract.project e s7 trace).steps =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 7 else 6) := by
      simp [Contract.project, trace, hlt]
    have hafter : ∀ p, s7.mem.read p =
        (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128))).read p := by
      intro p; rw [hs7.1, hs6.2.1, hs5_mem]
    have hstatus : (s7.regs.get .rax).toNat = Status.OK := by
      rw [hs7.2.2.2.2 .rax (by decide), hs6.2.2.2.2.1]; decide
    have hholds : HoldsU64 (Contract.project e s7 trace).after a.out (u64At m (a.config + 320) * 128) := by
      refine ⟨hlt, ?_⟩
      change u64At s7.mem.read a.out = u64At m (a.config + 320) * 128
      have heq_m : s7.mem.read =
          (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128))).read :=
        funext hafter
      rw [heq_m]
      change readLE (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (u64At m (a.config + 320) * 128)) 8).read a.out 8 = _
      rw [readLE_write8 e.cpu.mem a.out _ hfit_out, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hguar : spec.Guarantees .x86_64 stepBound (Contract.stack e) m a (Contract.project e s7 trace) :=
      { result := (result_no_overflow hlt).mpr ⟨hstatus, hholds⟩
        writes := fun q hq => by
          rw [hwrites, ite_eq_left hlt] at hq
          simp only [List.mem_filter, List.mem_map, List.mem_range] at hq
          rcases hq with ⟨⟨k, hk, rfl⟩, _⟩
          left; exact within_of_add hfit_out hk
        reads := fun q hq => by
          rw [hreads] at hq
          exact hread_mem_ok q hq
        unchanged := fun q hnw _ _ => by
          change s7.mem.read q = m q
          rw [hafter q]
          rw [writeSize_q_unchanged e.cpu.mem a.out _ hfit_out q hnw, hm q]
        rollback := fun hne => absurd hstatus hne
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by
          change Contract.stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ spec.stackBound .x86_64 m a
          rw [hobs]
          have hstk8 : Contract.stackUse e [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i17), (s5, i20), (s6, i22)] = 8 := by
            apply stackUse_eq_of_const e _ 8 _ (by simp)
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hstack_eq8
            · rw [hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs3.2.2.2.2.2.2 .rsp (by decide) (by decide), hs2.2.2.2.2.2 .rsp (by decide),
                hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide) (by decide),
                hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs5.2.2.2.2, hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide) (by decide),
                hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs6_rsp]; exact hstack_eq8
          rw [hstk8]; change 8 ≤ 8; omega
        steps := by rw [hsteps, ite_eq_left hlt]; dsimp only [stepBound]; omega
        effects := rfl }
    have hret : Contract.Returned e s7 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs7.2.1, hs6_ret_read]
      · rw [hs7.2.2.1, hs6_rsp]; rfl
      · intro g hg
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        have hne_rsp : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rcx : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rdx : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs7.2.2.2.2 g hne_rsp, hs6.2.2.2.2.2 g hne_rax, hs5.2.2.2.2, hs4.2.2.2.2,
          hs3.2.2.2.2.2.2 g hne_rax hne_rdx, hs2.2.2.2.2.2 g hne_rcx, hs1.2.2.2.2.2 g hne_rax]
      · rw [hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1,
          hs2.2.2.2.1, hs1.2.2.2.1, hadm.direction]
    exact ⟨s7, trace, hrun, hcl, hreads, hwrites, hcalls, hsteps, hguar, hret⟩
  · -- Branch: overflow (6 steps)
    have hge : 2 ^ 64 ≤ u64At m (a.config + 320) * 128 := by omega
    have hcf_true : s3.flags.cf = true := by rw [hcf_eq]; simp [hge]
    have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 23 := by
      rw [hs4.2.2.1, hcf_true]; simp only [↓reduceIte]; rw [hs3_rip, BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem4 : s4.mem = e.cpu.mem := hs4.2.1.trans hmem3
    have hf23 : e.fetch s4 = some i23 := hf_at s4 23 i23 hmem4 hs4_rip rfl (by decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i23 s4 := ⟨_, rfl⟩
    have hs5 := hs5_eq ▸ step_i23 s4 hs4.1
    have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 28 := by
      rw [hs5.2.2.1, hs4_rip, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmem5 : s5.mem = e.cpu.mem := hs5.2.1.trans hmem4
    have hf28 : e.fetch s5 = some i28 := hf_at s5 28 i28 hmem5 hs5_rip rfl (by decide)
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5.2.2.2.2.2 .rsp (by decide), hs4.2.2.2.2,
        hs3.2.2.2.2.2.2 .rsp (by decide) (by decide), hs2.2.2.2.2.2 .rsp (by decide),
        hs1.2.2.2.2.2 .rsp (by decide)]
    have hcan5 : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hmem5, hs5_rsp]; exact hadm.returnCanonical
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i28 s5 := ⟨_, rfl⟩
    have hs6 := hs6_eq ▸ step_ret i28 (Or.inr rfl) s5 hs5.1 hcan5
    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i7), (s2.rip, i12), (s3.rip, i15),
       (s4.rip, i23), (s5.rip, i28)]
    have hrun : Run e.fetch e.cpu trace s6 :=
      .step hadm.live hf0 (hs1_eq ▸ .step hs1.1 hf7 (hs2_eq ▸ .step hs2.1 hf12
        (hs3_eq ▸ .step hs3.1 hf15 (hs4_eq ▸ .step hs4.1 hf23
          (hs5_eq ▸ .step hs5.1 hf28 (hs6_eq ▸ .nil _))))))
    have hcl : closes 0 trace = true := by
      simp [trace, closes, isReturn, isCall, i0, i7, i12, i15, i23, i28]
    have hobs : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i23), (s5, i28)] := by
      simp [trace, observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
    have hret_flt := ret_accesses_filtered e s5 i28 rfl hbound8 hbound_lt hs5_rsp
    have hreads : (Contract.project e s6 trace).reads =
        ((List.range 8).map fun k => addr (a.config + 320) + BitVec.ofNat 64 k).filter
          fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)) := by
      change Contract.dataBytes e false (observe e.cpu (trace.map Prod.snd)) = _
      rw [hobs]
      rw [show [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i23), (s5, i28)] =
          [(e.cpu, i0)] ++ [(s1, i7), (s2, i12), (s3, i15), (s4, i23)] ++ [(s5, i28)] from rfl]
      rw [dataBytes_append, dataBytes_append]
      have hno1 : Contract.dataBytes e false [(s1, i7), (s2, i12), (s3, i15), (s4, i23)] = [] :=
        dataBytes_eq_nil_of_no_access e false _ (fun x hx => by
          simp [accessList, accessOf, dataAccesses, i7, i12, i15, i23, operandAccess] at hx)
      have hno2 : Contract.dataBytes e false [(s5, i28)] = [] := hret_flt.1
      rw [hno1, hno2, List.append_nil, List.append_nil]
      simpa [Contract.dataBytes, accessList] using hread_i0
    have hwrites : (Contract.project e s6 trace).writes =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then
          (((List.range 8).map fun k => addr a.out + BitVec.ofNat 64 k).filter
            fun q => !(decide (Contract.stack e q)) && !(decide (Contract.code e q)))
        else []) := by
      simp only [hlt, ↓reduceIte]
      change Contract.dataBytes e true (observe e.cpu (trace.map Prod.snd)) = []
      rw [hobs]
      rw [show [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i23), (s5, i28)] =
          [(e.cpu, i0)] ++ [(s1, i7), (s2, i12), (s3, i15), (s4, i23)] ++ [(s5, i28)] from rfl]
      rw [dataBytes_append, dataBytes_append]
      have hno0 : Contract.dataBytes e true [(e.cpu, i0)] = [] := by
        simpa [Contract.dataBytes, accessList] using hwrite_i0
      have hno1 : Contract.dataBytes e true [(s1, i7), (s2, i12), (s3, i15), (s4, i23)] = [] :=
        dataBytes_eq_nil_of_no_access e true _ (fun x hx => by
          simp [accessList, accessOf, dataAccesses, i7, i12, i15, i23, operandAccess] at hx)
      have hno2 : Contract.dataBytes e true [(s5, i28)] = [] := hret_flt.2
      rw [hno0, hno1, hno2]; rfl
    have hcalls : (Contract.project e s6 trace).calls = [] := by
      change Contract.calls e (observe e.cpu (trace.map Prod.snd)) = []
      rw [hobs]
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [isCall, i0, i7, i12, i15, i23, i28])
    have hsteps : (Contract.project e s6 trace).steps =
        (if u64At m (a.config + 320) * 128 < 2 ^ 64 then 7 else 6) := by
      simp [Contract.project, trace, hlt]
    have hafter : ∀ p, s6.mem.read p = m p := fun p => by
      rw [hs6.1, hmem5, hm p]
    have hstatus : (s6.regs.get .rax).toNat = Status.INVALID_OVERFLOW := by
      rw [hs6.2.2.2.2 .rax (by decide), hs5.2.2.2.2.1]; decide
    have hguar : spec.Guarantees .x86_64 stepBound (Contract.stack e) m a (Contract.project e s6 trace) :=
      { result := (result_overflow hge).mpr ⟨hstatus, hafter⟩
        writes := fun q hq => by rw [hwrites, ite_eq_right hlt] at hq; cases hq
        reads := fun q hq => by rw [hreads] at hq; exact hread_mem_ok q hq
        unchanged := fun q _ _ _ => hafter q
        rollback := fun _ p hp => False.elim hp
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by rw [hcalls] at hc; cases hc
        stack := by
          change Contract.stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ spec.stackBound .x86_64 m a
          rw [hobs]
          have hstk8 : Contract.stackUse e [(e.cpu, i0), (s1, i7), (s2, i12), (s3, i15), (s4, i23), (s5, i28)] = 8 := by
            apply stackUse_eq_of_const e _ 8 _ (by simp)
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hstack_eq8
            · rw [hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs3.2.2.2.2.2.2 .rsp (by decide) (by decide), hs2.2.2.2.2.2 .rsp (by decide),
                hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs4.2.2.2.2, hs3.2.2.2.2.2.2 .rsp (by decide) (by decide),
                hs2.2.2.2.2.2 .rsp (by decide), hs1.2.2.2.2.2 .rsp (by decide)]; exact hstack_eq8
            · rw [hs5_rsp]; exact hstack_eq8
          rw [hstk8]; change 8 ≤ 8; omega
        steps := by rw [hsteps, ite_eq_right hlt]; dsimp only [stepBound]; omega
        effects := rfl }
    have hret : Contract.Returned e s6 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs6.2.1, hmem5, hs5_rsp]
      · rw [hs6.2.2.1, hs5_rsp]; rfl
      · intro g hg
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        have hne_rsp : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rcx : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rdx : g ≠ .rdx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs6.2.2.2.2 g hne_rsp, hs5.2.2.2.2.2 g hne_rax, hs4.2.2.2.2,
          hs3.2.2.2.2.2.2 g hne_rax hne_rdx, hs2.2.2.2.2.2 g hne_rcx, hs1.2.2.2.2.2 g hne_rax]
      · rw [hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1,
          hs2.2.2.2.1, hs1.2.2.2.1, hadm.direction]
    exact ⟨s6, trace, hrun, hcl, hreads, hwrites, hcalls, hsteps, hguar, hret⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, _, _, _, _, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub hnonsec hex1 hex2
  rcases hpub with ⟨hbase, htext, hentry_off, hbd, hrip, hrsp, _hdf, _hargs⟩
  obtain ⟨f₁', tr₁', hrun1, hcl1, hrds1, hwrs1, hcl1', hst1, _, _⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun2, hcl2, hrds2, hwrs2, hcl2', hst2, _, _⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨t₁, ht1, hc1, hp1⟩
  rcases hex2 with ⟨t₂, ht2, hc2, hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 ht1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 ht2 hc2
  rw [hp1, hp2]
  have hfit_cfg := hent1.2.2.1
  have hu64_eq : u64At m₁ (a.config + 320) = u64At m₂ (a.config + 320) := by
    unfold u64At
    have hbyte : ∀ j < 8, byteAt m₁ (a.config + 320 + j) = byteAt m₂ (a.config + 320 + j) := by
      intro j hj
      unfold byteAt
      congr 1
      apply hnonsec
      · change Within a.config configSize (addr (a.config + 320 + j))
        unfold Within addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize at hfit_cfg; omega)]
        unfold configSize; omega
      · exact id
    have hb0 := hbyte 0 (by omega); have hb1_ := hbyte 1 (by omega)
    have hb2_ := hbyte 2 (by omega); have hb3_ := hbyte 3 (by omega)
    have hb4_ := hbyte 4 (by omega); have hb5_ := hbyte 5 (by omega)
    have hb6_ := hbyte 6 (by omega); have hb7_ := hbyte 7 (by omega)
    simp only [Nat.add_zero] at hb0
    simp only [readLE, Nat.add_assoc, hb0, hb1_, hb2_, hb3_, hb4_, hb5_, hb6_, hb7_]
  let e1 : Contract.Env := e₁
  let e2 : Contract.Env := e₂
  have hfilter_eq : ∀ q : Lantern.Reference.Address,
      (!(decide (Contract.stack e1 q)) && !(decide (Contract.code e1 q))) =
      (!(decide (Contract.stack e2 q)) && !(decide (Contract.code e2 q))) := by
    intro q
    have hstk : decide (Contract.stack e1 q) = decide (Contract.stack e2 q) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [Contract.stack, Contract.stackLow, e1, e2, hrsp, hbd]
    have hcd : decide (Contract.code e1 q) = decide (Contract.code e2 q) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      simp only [Contract.code, e1, e2, hbase, htext]
    rw [hstk, hcd]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hrds1, hrds2]; exact List.filter_congr fun q _ => hfilter_eq q
  · rw [hwrs1, hwrs2, hu64_eq]
    split
    · exact List.filter_congr fun q _ => hfilter_eq q
    · rfl
  · rw [hcl1', hcl2']
  · rw [hst1, hst2, hu64_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x21000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.config)).set .rsi (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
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
  refine ⟨e, mem.read, a, ⟨by decide, by decide,
    by unfold Fits configSize; decide, by unfold Fits; decide,
    by unfold Apart configSize; dsimp [a]; omega⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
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
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 29; bv_omega
        · rintro ⟨h1, h2⟩; dsimp [a, configSize] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 29
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars

namespace Lantern.X86_64.lantern_compute_max_request_data_column_sidecars

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeMaxRequestDataColumnSidecars.Args :=
  Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.ComputeMaxRequestDataColumnSidecars.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars.stepBound

theorem equal :
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars.equal

theorem publicTrace :
    Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.ComputeMaxRequestDataColumnSidecars.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compute_max_request_data_column_sidecars.nonVacuity

end Lantern.X86_64.lantern_compute_max_request_data_column_sidecars
