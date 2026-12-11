import LanternReference.IsSlashableAttestationData
import LanternModels.X86_64.lantern_is_slashable_attestation_dataImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_is_slashable_attestation_data` (`fork` object, 73 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_is_slashable_attestation_data

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_slashable_attestation_data
open Lantern.Reference
open Lantern.Reference.IsSlashableAttestationData
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsSlashableAttestationData.spec
abbrev argsList := Lantern.Reference.IsSlashableAttestationData.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 107

private theorem bytes0_size : bytes0.size = 73 := by decide

private abbrev i00 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i02 : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
private abbrev i04 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, index := some .rcx }), 4⟩
private abbrev i08 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsi, index := some .rcx }), 4⟩
private abbrev i0c : Instr := ⟨.jcc .ne 0xf#64, 2⟩
private abbrev i0e : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8#64), 4⟩
private abbrev i12 : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 0x80#64), 7⟩
private abbrev i19 : Instr := ⟨.jcc .b 0xffffffffffffffe9#64, 2⟩
private abbrev i1b : Instr := ⟨.jmp (.rel 0x11#64), 2⟩
private abbrev i1d : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 0x58#64 }), 4⟩
private abbrev i21 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsi, disp := 0x58#64 }), 4⟩
private abbrev i25 : Instr := ⟨.jcc .ne 7#64, 2⟩
private abbrev i27 : Instr := ⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩
private abbrev i2c : Instr := ⟨.jmp (.rel 0x15#64), 2⟩
private abbrev i2e : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 0x30#64 }), 4⟩
private abbrev i32 : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsi, disp := 0x30#64 }), 4⟩
private abbrev i36 : Instr := ⟨.jcc .ae 0xb#64, 2⟩
private abbrev i38 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 0x58#64 }), 4⟩
private abbrev i3c : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rdi, disp := 0x58#64 }), 4⟩
private abbrev i40 : Instr := ⟨.setcc .b (.reg .rax), 3⟩
private abbrev i43 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private abbrev i46 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i48 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0x00 => some i00
  | 0x02 => some i02
  | 0x04 => some i04
  | 0x08 => some i08
  | 0x0c => some i0c
  | 0x0e => some i0e
  | 0x12 => some i12
  | 0x19 => some i19
  | 0x1b => some i1b
  | 0x1d => some i1d
  | 0x21 => some i21
  | 0x25 => some i25
  | 0x27 => some i27
  | 0x2c => some i2c
  | 0x2e => some i2e
  | 0x32 => some i32
  | 0x36 => some i36
  | 0x38 => some i38
  | 0x3c => some i3c
  | 0x40 => some i40
  | 0x43 => some i43
  | 0x46 => some i46
  | 0x48 => some i48
  | _    => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop := HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

/-! ### Instruction Step Lemmas -/

private theorem step_xor_zero_d (r : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_xor_reg_reg .d r r (len := len) hlive
  rw [h]
  have hxor : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    have hx : s.getReg .d r ^^^ s.getReg .d r = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_xor, Nat.xor_self]; rfl)
    rw [hx]; simp [Value.trunc]
  have hwv : ∀ old : Val, Value.writeView .d old 0#64 = 0#64 := fun old => by
    simp [Value.writeView, Value.trunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hxor, hwv]; exact Regs.get_set_same _ _ _
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_mov_rm_ea (dst : GPR) (ea : Ea) (len : Nat) (hl : ea.lock = false)
    (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.reg dst) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_mem .q dst ea (len := len) hlive hl
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_cmp_rm_ea (dst : GPR) (ea : Ea) (len : Nat) (hl : ea.lock = false)
    (s : Cpu) (hlive : s.ms = none) :
    let rhs := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    let s' := X86.step ⟨.bin .cmp .q (.reg dst) (.mem ea), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.zf = decide (s.regs.get dst = rhs) ∧
    s'.flags.cf = decide ((s.regs.get dst).toNat < rhs.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .cmp .q (.reg dst) (.mem ea), len⟩ s =
      let a := s.getReg .q dst
      let b := s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
      ((s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 len)) := by
    simp [X86.step, hstop, Op.lockIllegal, hl, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, getReg_q, trunc_q]
    by_cases h1 : s.regs.get dst = s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))
    · rw [h1, BitVec.sub_self]; simp
    · have hnz : s.regs.get dst - s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) ≠ 0#64 := by
        intro hsub; apply h1; bv_omega
      simp [hnz, h1]
  · simp only [Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_add_ri (dst : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = s.regs.get dst + v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .add .q (.reg dst) (.imm v), len⟩ s =
      let a := s.getReg .q dst
      let b := Value.trunc .q v
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (Flags.addResult .q a b)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.addResult, getReg_q, Value.writeView, Cpu.setReg, Cpu.setRip_regs, Regs.get_set_same]
  · intro g hg; simp [Cpu.setReg, Cpu.setRip_regs, Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_cmp_ri (r : GPR) (v : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .cmp .q (.reg r) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get r).toNat < v.toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_cmp_reg_imm .q r v (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [Flags.sub, Flags.subCF, getReg_q, uval_q]

private theorem step_jcc_taken (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = true) (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun _ => hcan)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jcc_fall (c : Cc) (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hev : c.eval s.flags = false) :
    let s' := X86.step ⟨.jcc c d, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jcc c d (len := len) hlive (fun h => by simp [hev] at h)
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_jmp_inst (d : Val) (len : Nat) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s' := X86.step ⟨.jmp (.rel d), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_jmp_rel d (len := len) hlive hcan
  rw [h]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_mov_d_one (dst : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm 1#64), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = 1#64 ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d dst 1#64 (len := len) hlive
  rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Value.trunc, Size.mask]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_setb_rax (s : Cpu) (hlive : s.ms = none) (hrax : s.regs.get .rax = 0#64) :
    let s' := X86.step i40 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = (if s.flags.cf then 1#64 else 0#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i40 s =
      (s.setReg .b .rax (if Cc.b.eval s.flags then 1#64 else 0#64)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Cpu.setRip_regs, Cpu.setReg, regs_set_same, hrax, Cc.eval]
    by_cases hcf : s.flags.cf <;> simp [hcf] <;> decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_mov_mr (base src : GPR) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .q (.mem { base := some base }) (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get base) (s.regs.get src) ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have h := step_mov_mem_reg .q { base := some base } src (len := len) hlive rfl
  rw [h]
  exact ⟨hlive, by simp [Ea.addr, Ea.offset, getReg_q], rfl, rfl, fun _ => rfl⟩

private theorem step_ret_inst (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i48 s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have h := step_ret_taken (len := 1) hlive (by simpa [Cpu.readMem] using hcan)
  rw [h]
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · simp [Cpu.setReg, Value.writeView]
  · intro g hg; simp [Cpu.setReg, Regs.get_set_ne _ _ _ _ hg.symm]

/-! ### Trace, Reads, Writes, and Public-Trace Helpers -/

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private def rawRead8 (a : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map fun j => addr a + BitVec.ofNat 64 j

private theorem rawRead8_within {base off total : Nat} (hfit : Fits base total)
    (hoff : off + 8 ≤ total) {p : Lantern.Reference.Address}
    (hp : p ∈ rawRead8 (base + off)) : Within base total p := by
  rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
  have hj8 : j < 8 := List.mem_range.mp hj
  rw [addr_add_nat (base + off) j (by unfold Fits at hfit; omega)]
  have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  exact ⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega,
         by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega⟩

private theorem rawRead8_mem_within {a : Nat} (hfit : Fits a 8) {p : Lantern.Reference.Address}
    (hp : p ∈ rawRead8 a) : Within a 8 p := by
  simpa using rawRead8_within hfit (off := 0) (by omega) hp

private theorem readLE_congr_mem (m₁ m₂ : Lantern.Reference.Memory) (x : Nat) :
    ∀ w, (∀ i < w, m₁ (addr (x + i)) = m₂ (addr (x + i))) → readLE m₁ x w = readLE m₂ x w
  | 0, _ => rfl
  | w + 1, h => by
    have h0 : m₁ (addr x) = m₂ (addr x) := by simpa using h 0 (by omega)
    have hb : byteAt m₁ x = byteAt m₂ x := UInt8.eq_of_toBitVec_eq h0
    have ht := readLE_congr_mem m₁ m₂ (x + 1) w fun i hi => by
      have hi' := h (i + 1) (by omega)
      rwa [show x + (i + 1) = (x + 1) + i by omega] at hi'
    simp [readLE, hb, ht]

private theorem u64At_congr_within {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    {base off : Nat} (hbase : base = a.data1 ∨ base = a.data2)
    (hfit : Fits base 128) (hoff : off + 8 ≤ 128) :
    u64At m₁ (base + off) = u64At m₂ (base + off) := by
  apply readLE_congr_mem
  intro i hi
  apply hagree
  have hlt : base + off + i < 2 ^ 64 := by unfold Fits at hfit; omega
  have hw : Within base 128 (addr (base + off + i)) := by
    simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  rcases hbase with rfl | rfl
  · left; exact hw
  · right; exact hw

private def loopRawReads (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Lantern.Reference.Address
  | _, 0 => []
  | k, r + 1 =>
    rawRead8 (a.data1 + 8 * k) ++ rawRead8 (a.data2 + 8 * k) ++
      if u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k) then
        loopRawReads m a (k + 1) r
      else []

private def tail3RawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  rawRead8 (a.data1 + 0x30) ++ rawRead8 (a.data2 + 0x30) ++
    if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) then
      rawRead8 (a.data2 + 0x58) ++ rawRead8 (a.data1 + 0x58)
    else []

private def postRawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  if wordsEqual m a.data1 a.data2 then
    tail3RawReads m a
  else
    rawRead8 (a.data1 + 0x58) ++ rawRead8 (a.data2 + 0x58) ++
      if u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58) then []
      else tail3RawReads m a

private def expectedRawReads (m : Lantern.Reference.Memory) (a : Args) : List Lantern.Reference.Address :=
  loopRawReads m a 0 16 ++ postRawReads m a

private def loopSteps (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → Nat
  | _, 0 => 1
  | k, r + 1 =>
    if u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k) then
      6 + loopSteps m a (k + 1) r
    else 3

private def tail3Steps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) then 6 else 3

private def postSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if wordsEqual m a.data1 a.data2 then tail3Steps m a
  else if u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58) then 5
  else 3 + tail3Steps m a

private def expectedSteps (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  2 + loopSteps m a 0 16 + postSteps m a + 3

private theorem loopRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → loopRawReads m₁ a k r = loopRawReads m₂ a k r
  | _, 0, _ => rfl
  | k, r + 1, hkr => by
    have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * k) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * k) (by omega)
    simp only [loopRawReads, hu1, hu2]
    split
    · rw [loopRawReads_congr hagree hfit1 hfit2 (k + 1) r (by omega)]
    · rfl

private theorem loopSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → loopSteps m₁ a k r = loopSteps m₂ a k r
  | _, 0, _ => rfl
  | k, r + 1, hkr => by
    have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * k) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * k) (by omega)
    simp only [loopSteps, hu1, hu2]
    split
    · rw [loopSteps_congr hagree hfit1 hfit2 (k + 1) r (by omega)]
    · rfl

private theorem wordsEqual_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    wordsEqual m₁ a.data1 a.data2 = wordsEqual m₂ a.data1 a.data2 := by
  apply Bool.eq_iff_iff.mpr
  rw [wordsEqual_eq_true_iff, wordsEqual_eq_true_iff]
  constructor <;> intro h i hi
  · have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * i) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * i) (by omega)
    rw [← hu1, ← hu2]; exact h i hi
  · have hu1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 8 * i) (by omega)
    have hu2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 8 * i) (by omega)
    rw [hu1, hu2]; exact h i hi

private theorem expectedRawReads_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    expectedRawReads m₁ a = expectedRawReads m₂ a := by
  have h1 := loopRawReads_congr hagree hfit1 hfit2 0 16 (by omega)
  have hw := wordsEqual_congr hagree hfit1 hfit2
  have hs1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x30) (by omega)
  have hs2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x30) (by omega)
  have ht1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x58) (by omega)
  have ht2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x58) (by omega)
  simp only [expectedRawReads, postRawReads, tail3RawReads, h1, hw, hs1, hs2, ht1, ht2]

private theorem expectedSteps_congr {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    expectedSteps m₁ a = expectedSteps m₂ a := by
  have h1 := loopSteps_congr hagree hfit1 hfit2 0 16 (by omega)
  have hw := wordsEqual_congr hagree hfit1 hfit2
  have hs1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x30) (by omega)
  have hs2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x30) (by omega)
  have ht1 := u64At_congr_within hagree (Or.inl rfl) hfit1 (off := 0x58) (by omega)
  have ht2 := u64At_congr_within hagree (Or.inr rfl) hfit2 (off := 0x58) (by omega)
  simp only [expectedSteps, postSteps, tail3Steps, h1, hw, hs1, hs2, ht1, ht2]

private theorem loopRawReads_readable {m : Lantern.Reference.Memory} {a : Args}
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128) :
    ∀ k r, k + r ≤ 16 → ∀ p ∈ loopRawReads m a k r, spec.readable m a p
  | _, 0, _, _, hp => by simp [loopRawReads] at hp
  | k, r + 1, hkr, p, hp => by
    simp only [loopRawReads, List.mem_append] at hp
    rcases hp with (h1 | h2) | hrest
    · exact Or.inl (rawRead8_within hfit1 (off := 8 * k) (by omega) h1)
    · exact Or.inr (rawRead8_within hfit2 (off := 8 * k) (by omega) h2)
    · split at hrest
      · exact loopRawReads_readable hfit1 hfit2 (k + 1) r (by omega) p hrest
      · simp at hrest

private theorem expectedRawReads_readable {m : Lantern.Reference.Memory} {a : Args}
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    {p : Lantern.Reference.Address} (hp : p ∈ expectedRawReads m a) :
    spec.readable m a p := by
  simp only [expectedRawReads, List.mem_append] at hp
  rcases hp with hl | hp
  · exact loopRawReads_readable hfit1 hfit2 0 16 (by omega) p hl
  · have htail : ∀ q ∈ tail3RawReads m a, spec.readable m a q := by
      intro q hq
      simp only [tail3RawReads, List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · exact Or.inl (rawRead8_within hfit1 (off := 0x30) (by omega) h1)
      · exact Or.inr (rawRead8_within hfit2 (off := 0x30) (by omega) h2)
      · split at h3
        · rcases List.mem_append.mp h3 with h3a | h3b
          · exact Or.inr (rawRead8_within hfit2 (off := 0x58) (by omega) h3a)
          · exact Or.inl (rawRead8_within hfit1 (off := 0x58) (by omega) h3b)
        · simp at h3
    simp only [postRawReads] at hp
    split at hp
    · exact htail p hp
    · simp only [List.mem_append] at hp
      rcases hp with (h1 | h2) | h3
      · exact Or.inl (rawRead8_within hfit1 (off := 0x58) (by omega) h1)
      · exact Or.inr (rawRead8_within hfit2 (off := 0x58) (by omega) h2)
      · split at h3
        · simp at h3
        · exact htail p h3

private theorem expectedSteps_le_bound {m : Lantern.Reference.Memory} {a : Args} :
    expectedSteps m a ≤ stepBound m a := by
  have hgen : ∀ k r, loopSteps m a k r ≤ 6 * r + 1 := by
    intro k r
    induction r generalizing k with
    | zero => simp [loopSteps]
    | succ r ih =>
      unfold loopSteps
      split
      · have := ih (k + 1); omega
      · omega
  by_cases hw : wordsEqual m a.data1 a.data2 = true
  · have hidx : 6 < 16 := by decide
    have h6 := (wordsEqual_eq_true_iff m a.data1 a.data2).mp hw 6 hidx
    have h30 : u64At m (a.data1 + 0x30) = u64At m (a.data2 + 0x30) := by
      simpa using h6
    have hlt_irrefl : ¬(u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) := by
      rw [h30]; exact Nat.lt_irrefl _
    have hloop := hgen 0 16
    simp only [expectedSteps, postSteps, tail3Steps, hw, hlt_irrefl, ↓reduceIte, stepBound]
    omega
  · have hwf : wordsEqual m a.data1 a.data2 = false := Bool.eq_false_iff.mpr hw
    have hfalse : ∀ k r, k + r = 16 →
        (∃ j, k ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j)) →
        loopSteps m a k r ≤ 6 * r - 3 := by
      intro k r
      induction r generalizing k with
      | zero => rintro hkr ⟨j, hkj, hj16, _⟩; omega
      | succ r ih =>
        rintro hkr ⟨j, hkj, hj16, hjne⟩
        unfold loopSteps
        split
        · rename_i heq
          have hjne_k : j ≠ k := fun h => hjne (by rw [h]; exact heq)
          have h1 := ih (k + 1) (by omega) ⟨j, by omega, hj16, hjne⟩
          omega
        · omega
    have hex : ∃ j, 0 ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j) := by
      rcases Classical.em (∃ j, 0 ≤ j ∧ j < 16 ∧ u64At m (a.data1 + 8 * j) ≠ u64At m (a.data2 + 8 * j)) with hex | hnone
      · exact hex
      · exfalso
        have hall : ∀ j < 16, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
          intro j hj
          by_cases h : u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j)
          · exact h
          · exact absurd ⟨j, Nat.zero_le _, hj, h⟩ hnone
        have ht := (wordsEqual_eq_true_iff m a.data1 a.data2).mpr hall
        rw [ht] at hwf
        cases hwf
    have hloop := hfalse 0 16 (by omega) hex
    simp only [expectedSteps, postSteps, hwf, Bool.false_eq_true, ↓reduceIte, stepBound]
    split
    · omega
    · unfold tail3Steps; split <;> omega

private theorem readSize_q_congr_within (m1 m2 : Mem) (base : Val)
    (hfit : base.toNat + 8 ≤ 2 ^ 64)
    (hagree : ∀ p, Within base.toNat 8 p → m1.read p = m2.read p) :
    m1.readSize .q base = m2.readSize .q base := by
  unfold Mem.readSize Size.bytes
  have hrec : ∀ n ≤ 8, ∀ off : Nat, off + n ≤ 8 →
      m1.readN (base + BitVec.ofNat 64 off) n = m2.readN (base + BitVec.ofNat 64 off) n := by
    intro n hn
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro off hoff
      have ih' := ih (by omega) (off + 1) (by omega)
      have hadd : base + BitVec.ofNat 64 off + 1 = base + BitVec.ofNat 64 (off + 1) := by
        rw [show (1 : Val) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwin : Within base.toNat 8 (base + BitVec.ofNat 64 off) := by
        unfold Within
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : base.toNat + off < 2 ^ 64)]
        omega
      simp only [Mem.readN, hadd, ih', hagree _ hwin]
  simpa using hrec 8 (Nat.le_refl 8) 0 (by omega)

private theorem u64At_eq_ofNat_iff (m : Lantern.Reference.Memory) (a b : Nat) :
    BitVec.ofNat 64 (u64At m a) = BitVec.ofNat 64 (u64At m b) ↔ u64At m a = u64At m b := by
  have ha := Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m a
  have hb := Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m b
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  · intro h; rw [h]

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hloaded : bytesLoaded bytes0 e.base e.cpu.mem) :
    ∀ r k, 0 < r → k + r = 16 →
      ∀ s : Cpu,
        s.ms = none →
        s.mem = e.cpu.mem →
        s.rip = e.base + 4#64 →
        s.flags.df = false →
        s.regs.get .rax = 0#64 →
        s.regs.get .rcx = BitVec.ofNat 64 (8 * k) →
        s.regs.get .rdi = addr a.data1 →
        s.regs.get .rsi = addr a.data2 →
        s.regs.get .rdx = addr a.out →
        s.regs.get .rsp = e.cpu.regs.get .rsp →
        (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
        (∀ j < k, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j)) →
        (∀ p, e.cpu.mem.read p = m p) →
        ∃ f trace,
          Run e.fetch s trace f ∧
          f.ms = none ∧
          f.mem = e.cpu.mem ∧
          f.rip = e.base + (if wordsEqual m a.data1 a.data2 then 0x2e#64 else 0x1d#64) ∧
          f.flags.df = false ∧
          f.regs.get .rax = 0#64 ∧
          f.regs.get .rdi = addr a.data1 ∧
          f.regs.get .rsi = addr a.data2 ∧
          f.regs.get .rdx = addr a.out ∧
          f.regs.get .rsp = e.cpu.regs.get .rsp ∧
          (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
          (∀ p ∈ trace, isCall p.2 = false ∧ isReturn p.2 = false) ∧
          dataBytes e false (observe s (trace.map Prod.snd)) =
            (loopRawReads m a k r).filter (pubFilter e) ∧
          dataBytes e true (observe s (trace.map Prod.snd)) = [] ∧
          calls e (observe s (trace.map Prod.snd)) = [] ∧
          (∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
          trace.length = loopSteps m a k r := by
  intro r
  induction r with
  | zero =>
    intro k hr _ _ _ _ _ _ _ _ _ _ _ _ _ _
    omega
  | succ r ih =>
    intro k _ hk s hslive hsmem hsrip hsdf hsrax hsrcx hsrdi hsrsi hsrdx hsrsp hscal hinv hm
    have hload_s : bytesLoaded bytes0 e.base s.mem := by rw [hsmem]; exact hloaded
    have hk_lt : k < 16 := by omega
    have hfit_k1 : Fits (a.data1 + 8 * k) 8 := by unfold Fits at hfit1 ⊢; omega
    have hfit_k2 : Fits (a.data2 + 8 * k) 8 := by unfold Fits at hfit2 ⊢; omega
    have hrcx_off : addr a.data1 + s.regs.get .rcx = addr (a.data1 + 8 * k) := by
      rw [hsrcx, addr_add_nat a.data1 (8 * k) (by unfold Fits at hfit1; omega)]
    have hrcx_off2 : addr a.data2 + s.regs.get .rcx = addr (a.data2 + 8 * k) := by
      rw [hsrcx, addr_add_nat a.data2 (8 * k) (by unfold Fits at hfit2; omega)]
    -- Step 0: 0x04 mov (%rdi,%rcx), %r8
    have hf0 : e.fetch s = some i04 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 4 i04 hload_s hsrip rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i04 s := ⟨_, rfl⟩
    have hs1 := step_mov_rm_ea .r8 { base := some .rdi, index := some .rcx } 4 rfl s hslive
    rw [← hs1_eq] at hs1
    rcases hs1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_r8, hs1_other⟩
    have hs1_ea : Ea.addr { base := some .rdi, index := some .rcx } s (s.rip + BitVec.ofNat 64 4) =
        addr (a.data1 + 8 * k) := by
      simp [Ea.addr, Ea.offset, Scale.toVal, hsrdi, hrcx_off]
    rw [hs1_ea] at hs1_r8
    have hs1_rip8 : s1.rip = e.base + 8#64 := by
      rw [hs1_rip, hsrip, BitVec.add_assoc]; rfl
    -- Step 1: 0x08 cmp (%rsi,%rcx), %r8
    have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1_mem]; exact hload_s
    have hf1 : e.fetch s1 = some i08 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 8 i08 hload1 hs1_rip8 rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i08 s1 := ⟨_, rfl⟩
    have hs2 := step_cmp_rm_ea .r8 { base := some .rsi, index := some .rcx } 4 rfl s1 hs1_live
    rw [← hs2_eq] at hs2
    rcases hs2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_zf, _, hs2_other⟩
    have hs2_ea : Ea.addr { base := some .rsi, index := some .rcx } s1 (s1.rip + BitVec.ofNat 64 4) =
        addr (a.data2 + 8 * k) := by
      simp [Ea.addr, Ea.offset, Scale.toVal, hs1_other .rsi (by decide), hs1_other .rcx (by decide), hsrsi, hrcx_off2]
    rw [hs2_ea] at hs2_zf
    have hs2_ripC : s2.rip = e.base + 0xc#64 := by
      rw [hs2_rip, hs1_rip8, BitVec.add_assoc]; rfl
    have hr8_eq : s1.regs.get .r8 = BitVec.ofNat 64 (u64At m (a.data1 + 8 * k)) := by
      rw [hs1_r8, hsmem]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm hfit_k1
    have hrhs_eq : s1.mem.readSize .q (addr (a.data2 + 8 * k)) =
        BitVec.ofNat 64 (u64At m (a.data2 + 8 * k)) := by
      rw [hs1_mem, hsmem]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm hfit_k2
    have hzf_val : s2.flags.zf = decide (u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k)) := by
      rw [hs2_zf, hr8_eq, hrhs_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact u64At_eq_ofNat_iff m _ _
    have hacc04 : accessOf i04 s = [⟨false, addr (a.data1 + 8 * k), 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs1_ea]; rfl
    have hacc08 : accessOf i08 s1 = [⟨false, addr (a.data2 + 8 * k), 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs2_ea]; rfl
    have hdb04 : dataBytes e false [(s, i04)] = (rawRead8 (a.data1 + 8 * k)).filter (pubFilter e) ∧
        dataBytes e true [(s, i04)] = [] := by
      constructor
      · simp only [dataBytes, accessList, hacc04, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          DataAccess.addresses]; rfl
      · simp [dataBytes, accessList, hacc04]
    have hdb08 : dataBytes e false [(s1, i08)] = (rawRead8 (a.data2 + 8 * k)).filter (pubFilter e) ∧
        dataBytes e true [(s1, i08)] = [] := by
      constructor
      · simp only [dataBytes, accessList, hacc08, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          DataAccess.addresses]; rfl
      · simp [dataBytes, accessList, hacc08]
    -- Step 2: 0x0c jne +0xf -> 0x1d
    have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem, hs1_mem]; exact hload_s
    have hf2 : e.fetch s2 = some i0c := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s2 0xc i0c hload2 hs2_ripC rfl
        (by rw [bytes0_size]; decide)
    by_cases heq_w : u64At m (a.data1 + 8 * k) = u64At m (a.data2 + 8 * k)
    · have hne_eval : Cc.ne.eval s2.flags = false := by simp [Cc.eval, hzf_val, heq_w]
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i0c s2 := ⟨_, rfl⟩
      have hs3 := step_jcc_fall .ne 0xf#64 2 s2 hs2_live hne_eval
      rw [← hs3_eq] at hs3
      rcases hs3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_other⟩
      have hs3_ripE : s3.rip = e.base + 0xe#64 := by
        rw [hs3_rip, hs2_ripC, BitVec.add_assoc]; rfl
      -- Step 3: 0x0e add $8, %rcx
      have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3_mem]; exact hload2
      have hf3 : e.fetch s3 = some i0e := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s3 0xe i0e hload3 hs3_ripE rfl
          (by rw [bytes0_size]; decide)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i0e s3 := ⟨_, rfl⟩
      have hs4 := step_add_ri .rcx 8#64 4 s3 hs3_live
      rw [← hs4_eq] at hs4
      rcases hs4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_rcx, hs4_other⟩
      have hs4_rip12 : s4.rip = e.base + 0x12#64 := by
        rw [hs4_rip, hs3_ripE, BitVec.add_assoc]; rfl
      have hrcx_s3 : s3.regs.get .rcx = BitVec.ofNat 64 (8 * k) := by
        rw [hs3_other .rcx, hs2_other .rcx, hs1_other .rcx (by decide), hsrcx]
      have hs4_rcx_val : s4.regs.get .rcx = BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hs4_rcx, hrcx_s3, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
      -- Step 4: 0x12 cmp $0x80, %rcx
      have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hload3
      have hf4 : e.fetch s4 = some i12 := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s4 0x12 i12 hload4 hs4_rip12 rfl
          (by rw [bytes0_size]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i12 s4 := ⟨_, rfl⟩
      have hs5 := step_cmp_ri .rcx 0x80#64 7 s4 hs4_live
      rw [← hs5_eq] at hs5
      rcases hs5 with ⟨hs5_live, hs5_mem, hs5_rip, hs5_df, hs5_cf, hs5_other⟩
      have hs5_rip19 : s5.rip = e.base + 0x19#64 := by
        rw [hs5_rip, hs4_rip12, BitVec.add_assoc]; rfl
      have hcf_val : s5.flags.cf = decide (8 * (k + 1) < 0x80) := by
        rw [hs5_cf, hs4_rcx_val]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by decide : 0x80 < 2 ^ 64)]
      -- Step 5: 0x19 jb -0x17
      have hload5 : bytesLoaded bytes0 e.base s5.mem := by rw [hs5_mem]; exact hload4
      have hf5 : e.fetch s5 = some i19 := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s5 0x19 i19 hload5 hs5_rip19 rfl
          (by rw [bytes0_size]; decide)
      have hinv' : ∀ j < k + 1, u64At m (a.data1 + 8 * j) = u64At m (a.data2 + 8 * j) := by
        intro j hj
        by_cases hjk : j < k
        · exact hinv j hjk
        · have : j = k := by omega
          subst this; exact heq_w
      cases r with
      | zero =>
        have hk15 : k = 15 := by omega
        have hcf_false : Cc.b.eval s5.flags = false := by simp [Cc.eval, hcf_val, hk15]
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i19 s5 := ⟨_, rfl⟩
        have hs6 := step_jcc_fall .b 0xffffffffffffffe9#64 2 s5 hs5_live hcf_false
        rw [← hs6_eq] at hs6
        rcases hs6 with ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_other⟩
        have hs6_rip1B : s6.rip = e.base + 0x1b#64 := by
          rw [hs6_rip, hs5_rip19, BitVec.add_assoc]; rfl
        have hload6 : bytesLoaded bytes0 e.base s6.mem := by rw [hs6_mem]; exact hload5
        have hf6 : e.fetch s6 = some i1b := by
          rw [hfetch]
          exact fetchAt_of_loaded bytes0 instrAt e.base s6 0x1b i1b hload6 hs6_rip1B rfl
            (by rw [bytes0_size]; decide)
        have htarget2E : s6.rip + BitVec.ofNat 64 2 + 0x11#64 = e.base + 0x2e#64 := by
          rw [hs6_rip1B, BitVec.add_assoc, BitVec.add_assoc]; rfl
        have hcan2E : canonical (s6.rip + BitVec.ofNat 64 2 + 0x11#64) = true := by
          rw [htarget2E]
          exact bytesLoaded_canonical_at hloaded 0x2e (by rw [bytes0_size]; decide)
        obtain ⟨s7, hs7_eq⟩ : ∃ s7, s7 = X86.step i1b s6 := ⟨_, rfl⟩
        have hs7 := step_jmp_inst 0x11#64 2 s6 hs6_live hcan2E
        rw [← hs7_eq] at hs7
        rcases hs7 with ⟨hs7_live, hs7_mem, hs7_rip, hs7_df, hs7_other⟩
        have hw_true : wordsEqual m a.data1 a.data2 = true :=
          (wordsEqual_eq_true_iff m a.data1 a.data2).mpr (by simpa [hk15] using hinv')
        have htr := run_cons hslive hf0 hsrip hs1_eq
          (run_cons hs1_live hf1 hs1_rip8 hs2_eq
            (run_cons hs2_live hf2 hs2_ripC hs3_eq
              (run_cons hs3_live hf3 hs3_ripE hs4_eq
                (run_cons hs4_live hf4 hs4_rip12 hs5_eq
                  (run_cons hs5_live hf5 hs5_rip19 hs6_eq
                    (run_cons hs6_live hf6 hs6_rip1B hs7_eq (.nil s7)))))))
        refine ⟨s7, _, htr, hs7_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs7_mem, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hsmem]
        · rw [hs7_rip, htarget2E, hw_true]; rfl
        · rw [hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hsdf]
        · rw [hs7_other .rax, hs6_other .rax, hs5_other .rax, hs4_other .rax (by decide),
            hs3_other .rax, hs2_other .rax, hs1_other .rax (by decide), hsrax]
        · rw [hs7_other .rdi, hs6_other .rdi, hs5_other .rdi, hs4_other .rdi (by decide),
            hs3_other .rdi, hs2_other .rdi, hs1_other .rdi (by decide), hsrdi]
        · rw [hs7_other .rsi, hs6_other .rsi, hs5_other .rsi, hs4_other .rsi (by decide),
            hs3_other .rsi, hs2_other .rsi, hs1_other .rsi (by decide), hsrsi]
        · rw [hs7_other .rdx, hs6_other .rdx, hs5_other .rdx, hs4_other .rdx (by decide),
            hs3_other .rdx, hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
        · rw [hs7_other .rsp, hs6_other .rsp, hs5_other .rsp, hs4_other .rsp (by decide),
            hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
        · intro g hg
          have hne8 : g ≠ .r8 := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rcx : g ≠ .rcx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs7_other g, hs6_other g, hs5_other g, hs4_other g hne_rcx,
            hs3_other g, hs2_other g, hs1_other g hne8, hscal g hg]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
        · have hobs : observe s [i04, i08, i0c, i0e, i12, i19, i1b] =
              [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] := by
            simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
          simp only [List.map_cons, List.map_nil, hobs]
          rw [show [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] =
              [(s, i04)] ++ [(s1, i08)] ++ [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] by rfl]
          rw [dataBytes_append, dataBytes_append, hdb04.1, hdb08.1]
          have hnil : dataBytes e false [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] = [] := by
            apply dataBytes_eq_nil_of_no_access
            intro x hx
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              accessOf, dataAccesses, operandAccess] at hx
            cases hx
          rw [hnil, List.append_nil, ← List.filter_append]
          simp only [loopRawReads, heq_w, ↓reduceIte, List.append_nil]
        · have hobs : observe s [i04, i08, i0c, i0e, i12, i19, i1b] =
              [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] := by
            simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
          simp only [List.map_cons, List.map_nil, hobs]
          rw [show [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] =
              [(s, i04)] ++ [(s1, i08)] ++ [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] by rfl]
          rw [dataBytes_append, dataBytes_append, hdb04.2, hdb08.2]
          have hnil : dataBytes e true [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] = [] := by
            apply dataBytes_eq_nil_of_no_access
            intro x hx
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              accessOf, dataAccesses, operandAccess] at hx
            cases hx
          rw [hnil]; rfl
        · apply calls_eq_nil_of_no_call
          intro x hx
          have hy := observe_mem_snd hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h | h | h | h | h | h <;> (rw [h]; rfl)
        · have hobs : observe s [i04, i08, i0c, i0e, i12, i19, i1b] =
              [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19), (s6, i1b)] := by
            simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
          simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hsrsp
          · rw [hs1_other .rsp (by decide), hsrsp]
          · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
          · rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
          · rw [hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
          · rw [hs5_other .rsp, hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
          · rw [hs6_other .rsp, hs5_other .rsp, hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
        · simp [loopSteps, heq_w]
      | succ r' =>
        have hlt_80 : 8 * (k + 1) < 0x80 := by omega
        have hcf_true : Cc.b.eval s5.flags = true := by simp [Cc.eval, hcf_val, hlt_80]
        have htarget04 : s5.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe9#64 = e.base + 4#64 := by
          rw [hs5_rip19, BitVec.add_assoc, BitVec.add_assoc]; rfl
        have hcan04 : canonical (s5.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe9#64) = true := by
          rw [htarget04]
          exact bytesLoaded_canonical_at hloaded 4 (by rw [bytes0_size]; decide)
        obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i19 s5 := ⟨_, rfl⟩
        have hs6 := step_jcc_taken .b 0xffffffffffffffe9#64 2 s5 hs5_live hcf_true hcan04
        rw [← hs6_eq] at hs6
        rcases hs6 with ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_other⟩
        have hs6_mem_eq : s6.mem = e.cpu.mem := by
          rw [hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hsmem]
        have hs6_rip4 : s6.rip = e.base + 4#64 := by rw [hs6_rip, htarget04]
        have hs6_df_eq : s6.flags.df = false := by
          rw [hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hsdf]
        have hs6_rax : s6.regs.get .rax = 0#64 := by
          rw [hs6_other .rax, hs5_other .rax, hs4_other .rax (by decide),
            hs3_other .rax, hs2_other .rax, hs1_other .rax (by decide), hsrax]
        have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (8 * (k + 1)) := by
          rw [hs6_other .rcx, hs5_other .rcx, hs4_rcx_val]
        have hs6_rdi : s6.regs.get .rdi = addr a.data1 := by
          rw [hs6_other .rdi, hs5_other .rdi, hs4_other .rdi (by decide),
            hs3_other .rdi, hs2_other .rdi, hs1_other .rdi (by decide), hsrdi]
        have hs6_rsi : s6.regs.get .rsi = addr a.data2 := by
          rw [hs6_other .rsi, hs5_other .rsi, hs4_other .rsi (by decide),
            hs3_other .rsi, hs2_other .rsi, hs1_other .rsi (by decide), hsrsi]
        have hs6_rdx : s6.regs.get .rdx = addr a.out := by
          rw [hs6_other .rdx, hs5_other .rdx, hs4_other .rdx (by decide),
            hs3_other .rdx, hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
        have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs6_other .rsp, hs5_other .rsp, hs4_other .rsp (by decide),
            hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
        have hs6_cal : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := by
          intro g hg
          have hne8 : g ≠ .r8 := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rcx : g ≠ .rcx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs6_other g, hs5_other g, hs4_other g hne_rcx,
            hs3_other g, hs2_other g, hs1_other g hne8, hscal g hg]
        obtain ⟨f, tr_rest, hrun_rest, hflive, hfmem, hfrip, hfdf, hfrax, hfrdi, hfrsi, hfrdx,
          hfrsp, hfcal, hfncr, hfreads, hfwrites, hfcalls, hfrsp_obs, hflen⟩ :=
          ih (k + 1) (by omega) (by omega) s6 hs6_live hs6_mem_eq hs6_rip4 hs6_df_eq hs6_rax hs6_rcx
            hs6_rdi hs6_rsi hs6_rdx hs6_rsp hs6_cal hinv' hm
        have htr := run_cons hslive hf0 hsrip hs1_eq
          (run_cons hs1_live hf1 hs1_rip8 hs2_eq
            (run_cons hs2_live hf2 hs2_ripC hs3_eq
              (run_cons hs3_live hf3 hs3_ripE hs4_eq
                (run_cons hs4_live hf4 hs4_rip12 hs5_eq
                  (run_cons hs5_live hf5 hs5_rip19 hs6_eq hrun_rest)))))
        have hfold6 : ([i04, i08, i0c, i0e, i12, i19].foldl (fun st i => X86.step i st) s) = s6 := by
          simp only [List.foldl_cons, List.foldl_nil, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq]
        have hobs_pre : observe s [i04, i08, i0c, i0e, i12, i19] =
            [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] := by
          simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
        have hobs_split : observe s (([i04, i08, i0c, i0e, i12, i19] ++ tr_rest.map Prod.snd)) =
            [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] ++
            observe s6 (tr_rest.map Prod.snd) := by
          rw [observe_append, hfold6, hobs_pre]
        refine ⟨f, _, htr, hflive, hfmem, hfrip, hfdf, hfrax, hfrdi, hfrsi, hfrdx, hfrsp, hfcal,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | hp
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
          · exact hfncr p hp
        · simp only [List.map_cons]
          rw [show [i04, i08, i0c, i0e, i12, i19] ++ tr_rest.map Prod.snd =
              i04 :: i08 :: i0c :: i0e :: i12 :: i19 :: tr_rest.map Prod.snd from rfl] at hobs_split
          rw [hobs_split]
          rw [show [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] =
              [(s, i04)] ++ [(s1, i08)] ++ [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] by rfl]
          rw [dataBytes_append, dataBytes_append, dataBytes_append, hdb04.1, hdb08.1, hfreads]
          have hnil : dataBytes e false [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] = [] := by
            apply dataBytes_eq_nil_of_no_access
            intro x hx
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              accessOf, dataAccesses, operandAccess] at hx
            cases hx
          rw [hnil, List.append_nil]
          simp only [loopRawReads, heq_w, ↓reduceIte, List.filter_append, List.append_assoc]
        · simp only [List.map_cons]
          rw [show [i04, i08, i0c, i0e, i12, i19] ++ tr_rest.map Prod.snd =
              i04 :: i08 :: i0c :: i0e :: i12 :: i19 :: tr_rest.map Prod.snd from rfl] at hobs_split
          rw [hobs_split, dataBytes_append, hfwrites, List.append_nil]
          rw [show [(s, i04), (s1, i08), (s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] =
              [(s, i04)] ++ [(s1, i08)] ++ [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] by rfl]
          rw [dataBytes_append, dataBytes_append, hdb04.2, hdb08.2]
          have hnil : dataBytes e true [(s2, i0c), (s3, i0e), (s4, i12), (s5, i19)] = [] := by
            apply dataBytes_eq_nil_of_no_access
            intro x hx
            simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              accessOf, dataAccesses, operandAccess] at hx
            cases hx
          rw [hnil]; rfl
        · simp only [List.map_cons]
          rw [show [i04, i08, i0c, i0e, i12, i19] ++ tr_rest.map Prod.snd =
              i04 :: i08 :: i0c :: i0e :: i12 :: i19 :: tr_rest.map Prod.snd from rfl] at hobs_split
          rw [hobs_split, calls_append, hfcalls, List.append_nil]
          apply calls_eq_nil_of_no_call
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        · simp only [List.map_cons]
          rw [show [i04, i08, i0c, i0e, i12, i19] ++ tr_rest.map Prod.snd =
              i04 :: i08 :: i0c :: i0e :: i12 :: i19 :: tr_rest.map Prod.snd from rfl] at hobs_split
          intro x hx
          rw [hobs_split, List.mem_append] at hx
          rcases hx with hx | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hsrsp
            · rw [hs1_other .rsp (by decide), hsrsp]
            · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
            · rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
            · rw [hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
            · rw [hs5_other .rsp, hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
          · exact hfrsp_obs x hx
        · simp [loopSteps, heq_w, hflen]; omega
    · have hne_eval : Cc.ne.eval s2.flags = true := by simp [Cc.eval, hzf_val, heq_w]
      have htarget1D : s2.rip + BitVec.ofNat 64 2 + 0xf#64 = e.base + 0x1d#64 := by
        rw [hs2_ripC, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hcan1D : canonical (s2.rip + BitVec.ofNat 64 2 + 0xf#64) = true := by
        rw [htarget1D]
        exact bytesLoaded_canonical_at hloaded 0x1d (by rw [bytes0_size]; decide)
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i0c s2 := ⟨_, rfl⟩
      have hs3 := step_jcc_taken .ne 0xf#64 2 s2 hs2_live hne_eval hcan1D
      rw [← hs3_eq] at hs3
      rcases hs3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_other⟩
      have hwf : wordsEqual m a.data1 a.data2 = false :=
        wordsEqual_eq_false_of_ne m a.data1 a.data2 k hk_lt heq_w
      have htr := run_cons hslive hf0 hsrip hs1_eq
        (run_cons hs1_live hf1 hs1_rip8 hs2_eq
          (run_cons hs2_live hf2 hs2_ripC hs3_eq (.nil s3)))
      refine ⟨s3, _, htr, hs3_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs3_mem, hs2_mem, hs1_mem, hsmem]
      · rw [hs3_rip, htarget1D, hwf]; rfl
      · rw [hs3_df, hs2_df, hs1_df, hsdf]
      · rw [hs3_other .rax, hs2_other .rax, hs1_other .rax (by decide), hsrax]
      · rw [hs3_other .rdi, hs2_other .rdi, hs1_other .rdi (by decide), hsrdi]
      · rw [hs3_other .rsi, hs2_other .rsi, hs1_other .rsi (by decide), hsrsi]
      · rw [hs3_other .rdx, hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
      · rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · intro g hg
        have hne8 : g ≠ .r8 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs3_other g, hs2_other g, hs1_other g hne8, hscal g hg]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · have hobs : observe s [i04, i08, i0c] = [(s, i04), (s1, i08), (s2, i0c)] := by
          simp only [observe, hs1_eq, hs2_eq]
        simp only [List.map_cons, List.map_nil, hobs]
        rw [show [(s, i04), (s1, i08), (s2, i0c)] = [(s, i04)] ++ [(s1, i08)] ++ [(s2, i0c)] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb04.1, hdb08.1]
        have hnil : dataBytes e false [(s2, i0c)] = [] := by
          apply dataBytes_eq_nil_of_no_access
          intro x hx; simp [accessList, accessOf, dataAccesses] at hx
        rw [hnil, List.append_nil, ← List.filter_append]
        simp only [loopRawReads, heq_w, ↓reduceIte, List.append_nil]
      · have hobs : observe s [i04, i08, i0c] = [(s, i04), (s1, i08), (s2, i0c)] := by
          simp only [observe, hs1_eq, hs2_eq]
        simp only [List.map_cons, List.map_nil, hobs]
        rw [show [(s, i04), (s1, i08), (s2, i0c)] = [(s, i04)] ++ [(s1, i08)] ++ [(s2, i0c)] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb04.2, hdb08.2]
        have hnil : dataBytes e true [(s2, i0c)] = [] := by
          apply dataBytes_eq_nil_of_no_access
          intro x hx; simp [accessList, accessOf, dataAccesses] at hx
        rw [hnil]; rfl
      · apply calls_eq_nil_of_no_call
        intro x hx
        have hy := observe_mem_snd hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with h | h | h <;> (rw [h]; rfl)
      · have hobs : observe s [i04, i08, i0c] = [(s, i04), (s1, i08), (s2, i0c)] := by
          simp only [observe, hs1_eq, hs2_eq]
        simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl)
        · exact hsrsp
        · rw [hs1_other .rsp (by decide), hsrsp]
        · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · simp [loopSteps, heq_w]

private theorem eval_epilogue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit_out : Fits a.out 8)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hloaded : bytesLoaded bytes0 e.base e.cpu.mem)
    (htext : e.textSize = bytes0.size)
    (hbound : e.bound = 8) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp_fit_hi : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hret_can : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hrsp_apart : ∀ p, stack e p → ¬writable m a p)
    (hdata_apart : ∀ p, writable m a p → ¬code e p)
    (s : Cpu) (hslive : s.ms = none) (hsmem : s.mem = e.cpu.mem)
    (hsrip : s.rip = e.base + 0x43#64) (hsdf : s.flags.df = false)
    (hsrax : s.regs.get .rax = if ref m a then 1#64 else 0#64)
    (hsrdx : s.regs.get .rdx = addr a.out) (hsrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hscal : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) :
    ∃ f trace,
      Run e.fetch s trace f ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      f.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) ∧
      Returned e f ∧
      (∀ p ∈ trace, isCall p.2 = false) ∧
      trace.length = 3 ∧
      (∀ t ∈ trace.take 2, isReturn t.2 = false) ∧
      (∃ pc_ret i_ret, trace.drop 2 = [(pc_ret, i_ret)] ∧ isReturn i_ret = true) ∧
      dataBytes e false (observe s (trace.map Prod.snd)) = [] ∧
      dataBytes e true (observe s (trace.map Prod.snd)) =
        (rawRead8 a.out).filter (pubFilter e) ∧
      calls e (observe s (trace.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  have hload_s : bytesLoaded bytes0 e.base s.mem := by rw [hsmem]; exact hloaded
  -- Step 0: 0x43 mov %rax, (%rdx)
  have hf0 : e.fetch s = some i43 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s 0x43 i43 hload_s hsrip rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i43 s := ⟨_, rfl⟩
  have hs1 := step_mov_mr .rdx .rax 3 s hslive
  rw [← hs1_eq] at hs1
  rcases hs1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_other⟩
  have hs1_rip46 : s1.rip = e.base + 0x46#64 := by
    rw [hs1_rip, hsrip, BitVec.add_assoc]; rfl
  have hs1_mem_eq : s1.mem = e.cpu.mem.writeSize .q (addr a.out) (if ref m a then 1#64 else 0#64) := by
    rw [hs1_mem, hsmem, hsrdx, hsrax]
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by
    rw [hs1_mem_eq]
    refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
    rw [writeSize_q_unchanged e.cpu.mem a.out _ hfit_out _]
    · exact (hloaded.2 k).2
    · intro hw
      apply hdata_apart _ hw
      unfold code
      have hk73 : k.val < 73 := Nat.lt_of_lt_of_eq k.isLt bytes0_size
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rw [htext]; exact k.isLt
  -- Step 1: 0x46 xor %eax, %eax
  have hf1 : e.fetch s1 = some i46 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 0x46 i46 hload1 hs1_rip46 rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i46 s1 := ⟨_, rfl⟩
  have hs2 := step_xor_zero_d .rax 2 s1 hs1_live
  rw [← hs2_eq] at hs2
  rcases hs2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_rax, hs2_other⟩
  have hs2_rip48 : s2.rip = e.base + 0x48#64 := by
    rw [hs2_rip, hs1_rip46, BitVec.add_assoc]; rfl
  -- Step 2: 0x48 ret
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem]; exact hload1
  have hf2 : e.fetch s2 = some i48 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 0x48 i48 hload2 hs2_rip48 rfl
      (by rw [bytes0_size]; decide)
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_other .rsp (by decide), hs1_other .rsp, hsrsp]
  have hret_mem : s2.mem.readSize .q (s2.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs2_mem, hs1_mem_eq, hs2_rsp]
    apply readSize_q_congr_within _ _ _ hrsp_fit_hi
    intro p hp
    apply writeSize_q_unchanged e.cpu.mem a.out _ hfit_out p
    intro hw
    apply hrsp_apart p _ hw
    unfold stack stackLow
    rw [hbound]
    have heq : p - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = p - e.cpu.regs.get .rsp := by
      congr 1; bv_omega
    rw [heq]
    have hge : (e.cpu.regs.get .rsp).toNat ≤ p.toNat := hp.1
    have hlt : p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := hp.2
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)]
    omega
  have hs2_ret_can : canonical (s2.mem.readSize .q (s2.regs.get .rsp)) = true := by
    rw [hret_mem]; exact hret_can
  obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i48 s2 := ⟨_, rfl⟩
  have hs3 := step_ret_inst s2 hs2_live hs2_ret_can
  rw [← hs3_eq] at hs3
  rcases hs3 with ⟨hs3_mem, hs3_rip, hs3_rsp, hs3_df, hs3_other⟩
  have htr := run_cons hslive hf0 hsrip hs1_eq
    (run_cons hs1_live hf1 hs1_rip46 hs2_eq
      (run_cons hs2_live hf2 hs2_rip48 hs3_eq (.nil s3)))
  have hacc43 : accessOf i43 s = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hsrdx]
  have hret_filt : dataBytes e false [(s2, i48)] = [] ∧ dataBytes e true [(s2, i48)] = [] :=
    ret_accesses_filtered e s2 i48 rfl (by rw [hbound]; decide) hbound_lt hs2_rsp
  refine ⟨s3, _, htr, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs3_other .rax (by decide), hs2_rax]; rfl
  · rw [hs3_mem, hs2_mem, hs1_mem_eq]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs3_rip, hret_mem]
    · rw [hs3_rsp, hs2_rsp]; rfl
    · intro g hg
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs3_other g hne_rsp, hs2_other g hne_rax, hs1_other g, hscal g hg]
    · rw [hs3_df, hs2_df, hs1_df, hsdf]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> rfl
  · intro t ht
    simp only [List.take, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · exact ⟨e.base + 0x48#64, i48, rfl, rfl⟩
  · have hobs : observe s [i43, i46, i48] = [(s, i43), (s1, i46), (s2, i48)] := by
      simp only [observe, hs1_eq, hs2_eq]
    simp only [List.map_cons, List.map_nil, hobs]
    rw [show [(s, i43), (s1, i46), (s2, i48)] = [(s, i43)] ++ [(s1, i46)] ++ [(s2, i48)] by rfl]
    rw [dataBytes_append, dataBytes_append, hret_filt.1]
    have h43_f : dataBytes e false [(s, i43)] = [] := by
      simp [dataBytes, accessList, hacc43]
    have h46_f : dataBytes e false [(s1, i46)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    rw [h43_f, h46_f]; rfl
  · have hobs : observe s [i43, i46, i48] = [(s, i43), (s1, i46), (s2, i48)] := by
      simp only [observe, hs1_eq, hs2_eq]
    simp only [List.map_cons, List.map_nil, hobs]
    rw [show [(s, i43), (s1, i46), (s2, i48)] = [(s, i43)] ++ [(s1, i46)] ++ [(s2, i48)] by rfl]
    rw [dataBytes_append, dataBytes_append, hret_filt.2]
    have h46_t : dataBytes e true [(s1, i46)] = [] := by
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
    rw [h46_t, List.append_nil, List.append_nil]
    simp only [dataBytes, accessList, hacc43, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]; rfl
  · apply calls_eq_nil_of_no_call
    intro x hx
    have hy := observe_mem_snd hx
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h | h <;> (rw [h]; rfl)
  · have hobs : observe s [i43, i46, i48] = [(s, i43), (s1, i46), (s2, i48)] := by
      simp only [observe, hs1_eq, hs2_eq]
    simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl)
    · exact hsrsp
    · rw [hs1_other .rsp, hsrsp]
    · exact hs2_rsp

private theorem eval_tail3 (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hloaded : bytesLoaded bytes0 e.base e.cpu.mem)
    (s : Cpu) (hslive : s.ms = none) (hsmem : s.mem = e.cpu.mem)
    (hsrip : s.rip = e.base + 0x2e#64) (hsdf : s.flags.df = false)
    (hsrax : s.regs.get .rax = 0#64)
    (hsrdi : s.regs.get .rdi = addr a.data1) (hsrsi : s.regs.get .rsi = addr a.data2)
    (hsrdx : s.regs.get .rdx = addr a.out) (hsrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hscal : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hm : ∀ p, e.cpu.mem.read p = m p) :
    ∃ f trace,
      Run e.fetch s trace f ∧
      f.ms = none ∧
      f.mem = e.cpu.mem ∧
      f.rip = e.base + 0x43#64 ∧
      f.flags.df = false ∧
      f.regs.get .rax =
        (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
            u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then 1#64 else 0#64) ∧
      f.regs.get .rdx = addr a.out ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      (∀ p ∈ trace, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      dataBytes e false (observe s (trace.map Prod.snd)) =
        (tail3RawReads m a).filter (pubFilter e) ∧
      dataBytes e true (observe s (trace.map Prod.snd)) = [] ∧
      calls e (observe s (trace.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      trace.length = tail3Steps m a := by
  have hload_s : bytesLoaded bytes0 e.base s.mem := by rw [hsmem]; exact hloaded
  have hfit_s1 : Fits (a.data1 + 0x30) 8 := by unfold Fits at hfit1 ⊢; omega
  have hfit_s2 : Fits (a.data2 + 0x30) 8 := by unfold Fits at hfit2 ⊢; omega
  have hfit_t1 : Fits (a.data1 + 0x58) 8 := by unfold Fits at hfit1 ⊢; omega
  have hfit_t2 : Fits (a.data2 + 0x58) 8 := by unfold Fits at hfit2 ⊢; omega
  -- 0x2e: mov 0x30(%rdi), %r8
  have hf0 : e.fetch s = some i2e := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s 0x2e i2e hload_s hsrip rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i2e s := ⟨_, rfl⟩
  have hs1 := step_mov_rm_ea .r8 { base := some .rdi, disp := 0x30#64 } 4 rfl s hslive
  rw [← hs1_eq] at hs1
  rcases hs1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_r8, hs1_other⟩
  have hs1_ea : Ea.addr { base := some .rdi, disp := 0x30#64 } s (s.rip + BitVec.ofNat 64 4) =
      addr (a.data1 + 0x30) := by
    simp [Ea.addr, Ea.offset, hsrdi, addr_add_nat a.data1 0x30 (by unfold Fits at hfit1; omega)]
  rw [hs1_ea] at hs1_r8
  have hs1_rip32 : s1.rip = e.base + 0x32#64 := by
    rw [hs1_rip, hsrip, BitVec.add_assoc]; rfl
  -- 0x32: cmp 0x30(%rsi), %r8
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1_mem]; exact hload_s
  have hf1 : e.fetch s1 = some i32 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 0x32 i32 hload1 hs1_rip32 rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i32 s1 := ⟨_, rfl⟩
  have hs2 := step_cmp_rm_ea .r8 { base := some .rsi, disp := 0x30#64 } 4 rfl s1 hs1_live
  rw [← hs2_eq] at hs2
  rcases hs2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, _, hs2_cf, hs2_other⟩
  have hs2_ea : Ea.addr { base := some .rsi, disp := 0x30#64 } s1 (s1.rip + BitVec.ofNat 64 4) =
      addr (a.data2 + 0x30) := by
    simp [Ea.addr, Ea.offset, hs1_other .rsi (by decide), hsrsi,
      addr_add_nat a.data2 0x30 (by unfold Fits at hfit2; omega)]
  rw [hs2_ea] at hs2_cf
  have hs2_rip36 : s2.rip = e.base + 0x36#64 := by
    rw [hs2_rip, hs1_rip32, BitVec.add_assoc]; rfl
  have hcf1_val : s2.flags.cf = decide (u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)) := by
    rw [hs2_cf, hs1_r8, hs1_mem, hsmem]
    rw [readSize_q_u64At e.cpu.mem m _ hm hfit_s1, readSize_q_u64At e.cpu.mem m _ hm hfit_s2]
  have hacc2e : accessOf i2e s = [⟨false, addr (a.data1 + 0x30), 8⟩] := by
    dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs1_ea]; rfl
  have hacc32 : accessOf i32 s1 = [⟨false, addr (a.data2 + 0x30), 8⟩] := by
    dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs2_ea]; rfl
  have hdb2e : dataBytes e false [(s, i2e)] = (rawRead8 (a.data1 + 0x30)).filter (pubFilter e) ∧
      dataBytes e true [(s, i2e)] = [] := by
    constructor
    · simp only [dataBytes, accessList, hacc2e, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          DataAccess.addresses]; rfl
    · simp [dataBytes, accessList, hacc2e]
  have hdb32 : dataBytes e false [(s1, i32)] = (rawRead8 (a.data2 + 0x30)).filter (pubFilter e) ∧
      dataBytes e true [(s1, i32)] = [] := by
    constructor
    · simp only [dataBytes, accessList, hacc32, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          DataAccess.addresses]; rfl
    · simp [dataBytes, accessList, hacc32]
  -- 0x36: jae +0xb -> 0x43
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem, hs1_mem]; exact hload_s
  have hf2 : e.fetch s2 = some i36 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 0x36 i36 hload2 hs2_rip36 rfl
      (by rw [bytes0_size]; decide)
  by_cases hs_lt : u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30)
  · have hae_false : Cc.ae.eval s2.flags = false := by simp [Cc.eval, hcf1_val, hs_lt]
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i36 s2 := ⟨_, rfl⟩
    have hs3 := step_jcc_fall .ae 0xb#64 2 s2 hs2_live hae_false
    rw [← hs3_eq] at hs3
    rcases hs3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_other⟩
    have hs3_rip38 : s3.rip = e.base + 0x38#64 := by
      rw [hs3_rip, hs2_rip36, BitVec.add_assoc]; rfl
    -- 0x38: mov 0x58(%rsi), %r8
    have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3_mem]; exact hload2
    have hf3 : e.fetch s3 = some i38 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 0x38 i38 hload3 hs3_rip38 rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i38 s3 := ⟨_, rfl⟩
    have hs4 := step_mov_rm_ea .r8 { base := some .rsi, disp := 0x58#64 } 4 rfl s3 hs3_live
    rw [← hs4_eq] at hs4
    rcases hs4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_r8, hs4_other⟩
    have hs4_ea : Ea.addr { base := some .rsi, disp := 0x58#64 } s3 (s3.rip + BitVec.ofNat 64 4) =
        addr (a.data2 + 0x58) := by
      simp [Ea.addr, Ea.offset, hs3_other .rsi, hs2_other .rsi, hs1_other .rsi (by decide), hsrsi,
        addr_add_nat a.data2 0x58 (by unfold Fits at hfit2; omega)]
    rw [hs4_ea] at hs4_r8
    have hs4_rip3C : s4.rip = e.base + 0x3c#64 := by
      rw [hs4_rip, hs3_rip38, BitVec.add_assoc]; rfl
    -- 0x3c: cmp 0x58(%rdi), %r8
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hload3
    have hf4 : e.fetch s4 = some i3c := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 0x3c i3c hload4 hs4_rip3C rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i3c s4 := ⟨_, rfl⟩
    have hs5 := step_cmp_rm_ea .r8 { base := some .rdi, disp := 0x58#64 } 4 rfl s4 hs4_live
    rw [← hs5_eq] at hs5
    rcases hs5 with ⟨hs5_live, hs5_mem, hs5_rip, hs5_df, _, hs5_cf, hs5_other⟩
    have hs5_ea : Ea.addr { base := some .rdi, disp := 0x58#64 } s4 (s4.rip + BitVec.ofNat 64 4) =
        addr (a.data1 + 0x58) := by
      simp [Ea.addr, Ea.offset, hs4_other .rdi (by decide), hs3_other .rdi,
        hs2_other .rdi, hs1_other .rdi (by decide), hsrdi,
        addr_add_nat a.data1 0x58 (by unfold Fits at hfit1; omega)]
    rw [hs5_ea] at hs5_cf
    have hs5_rip40 : s5.rip = e.base + 0x40#64 := by
      rw [hs5_rip, hs4_rip3C, BitVec.add_assoc]; rfl
    have hcf2_val : s5.flags.cf = decide (u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58)) := by
      rw [hs5_cf, hs4_r8, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hsmem]
      rw [readSize_q_u64At e.cpu.mem m _ hm hfit_t2, readSize_q_u64At e.cpu.mem m _ hm hfit_t1]
    -- 0x40: setb %al
    have hload5 : bytesLoaded bytes0 e.base s5.mem := by rw [hs5_mem]; exact hload4
    have hf5 : e.fetch s5 = some i40 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 0x40 i40 hload5 hs5_rip40 rfl
        (by rw [bytes0_size]; decide)
    have hs5_rax0 : s5.regs.get .rax = 0#64 := by
      rw [hs5_other .rax, hs4_other .rax (by decide), hs3_other .rax,
        hs2_other .rax, hs1_other .rax (by decide), hsrax]
    obtain ⟨s6, hs6_eq⟩ : ∃ s6, s6 = X86.step i40 s5 := ⟨_, rfl⟩
    have hs6 := step_setb_rax s5 hs5_live hs5_rax0
    rw [← hs6_eq] at hs6
    rcases hs6 with ⟨hs6_live, hs6_mem, hs6_rip, hs6_df, hs6_rax, hs6_other⟩
    have hs6_rip43 : s6.rip = e.base + 0x43#64 := by
      rw [hs6_rip, hs5_rip40, BitVec.add_assoc]; rfl
    have hacc38 : accessOf i38 s3 = [⟨false, addr (a.data2 + 0x58), 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs4_ea]; rfl
    have hacc3c : accessOf i3c s4 = [⟨false, addr (a.data1 + 0x58), 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs5_ea]; rfl
    have hdb38 : dataBytes e false [(s3, i38)] = (rawRead8 (a.data2 + 0x58)).filter (pubFilter e) := by
      simp only [dataBytes, accessList, hacc38, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]; rfl
    have hdb3c : dataBytes e false [(s4, i3c)] = (rawRead8 (a.data1 + 0x58)).filter (pubFilter e) := by
      simp only [dataBytes, accessList, hacc3c, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses]; rfl
    have htr := run_cons hslive hf0 hsrip hs1_eq
      (run_cons hs1_live hf1 hs1_rip32 hs2_eq
        (run_cons hs2_live hf2 hs2_rip36 hs3_eq
          (run_cons hs3_live hf3 hs3_rip38 hs4_eq
            (run_cons hs4_live hf4 hs4_rip3C hs5_eq
              (run_cons hs5_live hf5 hs5_rip40 hs6_eq (.nil s6))))))
    refine ⟨s6, _, htr, hs6_live, ?_, hs6_rip43, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hsmem]
    · rw [hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hsdf]
    · rw [hs6_rax, hcf2_val]; simp [hs_lt]
    · rw [hs6_other .rdx (by decide), hs5_other .rdx, hs4_other .rdx (by decide),
        hs3_other .rdx, hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
    · rw [hs6_other .rsp (by decide), hs5_other .rsp, hs4_other .rsp (by decide),
        hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
    · intro g hg
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_r8 : g ≠ .r8 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_other g hne_rax, hs5_other g, hs4_other g hne_r8,
        hs3_other g, hs2_other g, hs1_other g hne_r8, hscal g hg]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · have hobs : observe s [i2e, i32, i36, i38, i3c, i40] =
          [(s, i2e), (s1, i32), (s2, i36), (s3, i38), (s4, i3c), (s5, i40)] := by
        simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
      simp only [List.map_cons, List.map_nil, hobs]
      rw [show [(s, i2e), (s1, i32), (s2, i36), (s3, i38), (s4, i3c), (s5, i40)] =
          [(s, i2e)] ++ [(s1, i32)] ++ [(s2, i36)] ++ [(s3, i38)] ++ [(s4, i3c)] ++ [(s5, i40)] by rfl]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hdb2e.1, hdb32.1, hdb38, hdb3c]
      have hnil36 : dataBytes e false [(s2, i36)] = [] := by
        apply dataBytes_eq_nil_of_no_access; intro x hx
        simp [accessList, accessOf, dataAccesses] at hx
      have hnil40 : dataBytes e false [(s5, i40)] = [] := by
        apply dataBytes_eq_nil_of_no_access; intro x hx
        simp [accessList, accessOf, dataAccesses, operandAccess] at hx
      rw [hnil36, hnil40, List.append_nil, List.append_nil]
      simp only [tail3RawReads, hs_lt, ↓reduceIte, List.filter_append, List.append_assoc]
    · have hobs : observe s [i2e, i32, i36, i38, i3c, i40] =
          [(s, i2e), (s1, i32), (s2, i36), (s3, i38), (s4, i3c), (s5, i40)] := by
        simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
      simp only [List.map_cons, List.map_nil, hobs]
      rw [show [(s, i2e), (s1, i32), (s2, i36), (s3, i38), (s4, i3c), (s5, i40)] =
          [(s, i2e)] ++ [(s1, i32)] ++ [(s2, i36)] ++ [(s3, i38)] ++ [(s4, i3c)] ++ [(s5, i40)] by rfl]
      rw [dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append, dataBytes_append,
        hdb2e.2, hdb32.2]
      have hnil36 : dataBytes e true [(s2, i36)] = [] := by
        apply dataBytes_eq_nil_of_no_access; intro x hx
        simp [accessList, accessOf, dataAccesses] at hx
      have hnil38 : dataBytes e true [(s3, i38)] = [] := by
        simp [dataBytes, accessList, hacc38]
      have hnil3c : dataBytes e true [(s4, i3c)] = [] := by
        simp [dataBytes, accessList, hacc3c]
      have hnil40 : dataBytes e true [(s5, i40)] = [] := by
        apply dataBytes_eq_nil_of_no_access; intro x hx
        simp [accessList, accessOf, dataAccesses, operandAccess] at hx
      rw [hnil36, hnil38, hnil3c, hnil40]; rfl
    · apply calls_eq_nil_of_no_call
      intro x hx
      have hy := observe_mem_snd hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h | h | h | h <;> (rw [h]; rfl)
    · have hobs : observe s [i2e, i32, i36, i38, i3c, i40] =
          [(s, i2e), (s1, i32), (s2, i36), (s3, i38), (s4, i3c), (s5, i40)] := by
        simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq]
      simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hsrsp
      · rw [hs1_other .rsp (by decide), hsrsp]
      · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · rw [hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · rw [hs5_other .rsp, hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
    · simp [tail3Steps, hs_lt]
  · -- jae taken -> 0x43
    have hae_true : Cc.ae.eval s2.flags = true := by simp [Cc.eval, hcf1_val, hs_lt]
    have htarget43 : s2.rip + BitVec.ofNat 64 2 + 0xb#64 = e.base + 0x43#64 := by
      rw [hs2_rip36, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hcan43 : canonical (s2.rip + BitVec.ofNat 64 2 + 0xb#64) = true := by
      rw [htarget43]
      exact bytesLoaded_canonical_at hloaded 0x43 (by rw [bytes0_size]; decide)
    obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i36 s2 := ⟨_, rfl⟩
    have hs3 := step_jcc_taken .ae 0xb#64 2 s2 hs2_live hae_true hcan43
    rw [← hs3_eq] at hs3
    rcases hs3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_other⟩
    have htr := run_cons hslive hf0 hsrip hs1_eq
      (run_cons hs1_live hf1 hs1_rip32 hs2_eq
        (run_cons hs2_live hf2 hs2_rip36 hs3_eq (.nil s3)))
    refine ⟨s3, _, htr, hs3_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs3_mem, hs2_mem, hs1_mem, hsmem]
    · rw [hs3_rip, htarget43]
    · rw [hs3_df, hs2_df, hs1_df, hsdf]
    · rw [hs3_other .rax, hs2_other .rax, hs1_other .rax (by decide), hsrax]
      simp [hs_lt]
    · rw [hs3_other .rdx, hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
    · rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
    · intro g hg
      have hne_r8 : g ≠ .r8 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs3_other g, hs2_other g, hs1_other g hne_r8, hscal g hg]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    · have hobs : observe s [i2e, i32, i36] = [(s, i2e), (s1, i32), (s2, i36)] := by
        simp only [observe, hs1_eq, hs2_eq]
      simp only [List.map_cons, List.map_nil, hobs]
      rw [show [(s, i2e), (s1, i32), (s2, i36)] = [(s, i2e)] ++ [(s1, i32)] ++ [(s2, i36)] by rfl]
      rw [dataBytes_append, dataBytes_append, hdb2e.1, hdb32.1]
      have hnil36 : dataBytes e false [(s2, i36)] = [] := by
        apply dataBytes_eq_nil_of_no_access; intro x hx
        simp [accessList, accessOf, dataAccesses] at hx
      rw [hnil36, List.append_nil, ← List.filter_append]
      simp only [tail3RawReads, hs_lt, ↓reduceIte, List.append_nil]
    · have hobs : observe s [i2e, i32, i36] = [(s, i2e), (s1, i32), (s2, i36)] := by
        simp only [observe, hs1_eq, hs2_eq]
      simp only [List.map_cons, List.map_nil, hobs]
      rw [show [(s, i2e), (s1, i32), (s2, i36)] = [(s, i2e)] ++ [(s1, i32)] ++ [(s2, i36)] by rfl]
      rw [dataBytes_append, dataBytes_append, hdb2e.2, hdb32.2]
      have hnil36 : dataBytes e true [(s2, i36)] = [] := by
        apply dataBytes_eq_nil_of_no_access; intro x hx
        simp [accessList, accessOf, dataAccesses] at hx
      rw [hnil36]; rfl
    · apply calls_eq_nil_of_no_call
      intro x hx
      have hy := observe_mem_snd hx
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h | h | h <;> (rw [h]; rfl)
    · have hobs : observe s [i2e, i32, i36] = [(s, i2e), (s1, i32), (s2, i36)] := by
        simp only [observe, hs1_eq, hs2_eq]
      simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact hsrsp
      · rw [hs1_other .rsp (by decide), hsrsp]
      · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
    · simp [tail3Steps, hs_lt]

private theorem eval_post (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfit1 : Fits a.data1 128) (hfit2 : Fits a.data2 128)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (hloaded : bytesLoaded bytes0 e.base e.cpu.mem)
    (s : Cpu) (hslive : s.ms = none) (hsmem : s.mem = e.cpu.mem)
    (hsrip : s.rip = e.base + (if wordsEqual m a.data1 a.data2 then 0x2e#64 else 0x1d#64))
    (hsdf : s.flags.df = false) (hsrax : s.regs.get .rax = 0#64)
    (hsrdi : s.regs.get .rdi = addr a.data1) (hsrsi : s.regs.get .rsi = addr a.data2)
    (hsrdx : s.regs.get .rdx = addr a.out) (hsrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hscal : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hm : ∀ p, e.cpu.mem.read p = m p) :
    ∃ f trace,
      Run e.fetch s trace f ∧
      f.ms = none ∧
      f.mem = e.cpu.mem ∧
      f.rip = e.base + 0x43#64 ∧
      f.flags.df = false ∧
      f.regs.get .rax = (if ref m a then 1#64 else 0#64) ∧
      f.regs.get .rdx = addr a.out ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      (∀ p ∈ trace, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      dataBytes e false (observe s (trace.map Prod.snd)) =
        (postRawReads m a).filter (pubFilter e) ∧
      dataBytes e true (observe s (trace.map Prod.snd)) = [] ∧
      calls e (observe s (trace.map Prod.snd)) = [] ∧
      (∀ x ∈ observe s (trace.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      trace.length = postSteps m a := by
  by_cases hw : wordsEqual m a.data1 a.data2 = true
  · have hsrip2e : s.rip = e.base + 0x2e#64 := by simpa [hw] using hsrip
    obtain ⟨f, tr, hrun, hflive, hfmem, hfrip, hfdf, hfrax, hfrdx, hfrsp, hfcal, hfncr,
      hfreads, hfwrites, hfcalls, hfrsp_obs, hflen⟩ :=
      eval_tail3 e m a hfit1 hfit2 hfetch hloaded s hslive hsmem hsrip2e hsdf hsrax hsrdi hsrsi
        hsrdx hsrsp hscal hm
    have href_eq : (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
          u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then (1#64 : Val) else 0#64) =
        (if ref m a then 1#64 else 0#64) := by
      rw [ref_eq]
      simp [hw, ATTESTATION_DATA_SOURCE_EPOCH_OFFSET, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
      by_cases h1 : u64At m (a.data1 + 48) < u64At m (a.data2 + 48) <;>
        by_cases h2 : u64At m (a.data2 + 88) < u64At m (a.data1 + 88) <;>
        simp [h1, h2]
    refine ⟨f, tr, hrun, hflive, hfmem, hfrip, hfdf, hfrax.trans href_eq, hfrdx, hfrsp, hfcal,
      hfncr, ?_, hfwrites, hfcalls, hfrsp_obs, ?_⟩
    · simp only [postRawReads, hw, ↓reduceIte]; exact hfreads
    · simp only [postSteps, hw, ↓reduceIte]; exact hflen
  · have hwf : wordsEqual m a.data1 a.data2 = false := Bool.eq_false_iff.mpr hw
    have hsrip1d : s.rip = e.base + 0x1d#64 := by simpa [hwf] using hsrip
    have hload_s : bytesLoaded bytes0 e.base s.mem := by rw [hsmem]; exact hloaded
    have hfit_t1 : Fits (a.data1 + 0x58) 8 := by unfold Fits at hfit1 ⊢; omega
    have hfit_t2 : Fits (a.data2 + 0x58) 8 := by unfold Fits at hfit2 ⊢; omega
    -- 0x1d: mov 0x58(%rdi), %r8
    have hf0 : e.fetch s = some i1d := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 0x1d i1d hload_s hsrip1d rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i1d s := ⟨_, rfl⟩
    have hs1 := step_mov_rm_ea .r8 { base := some .rdi, disp := 0x58#64 } 4 rfl s hslive
    rw [← hs1_eq] at hs1
    rcases hs1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_r8, hs1_other⟩
    have hs1_ea : Ea.addr { base := some .rdi, disp := 0x58#64 } s (s.rip + BitVec.ofNat 64 4) =
        addr (a.data1 + 0x58) := by
      simp [Ea.addr, Ea.offset, hsrdi, addr_add_nat a.data1 0x58 (by unfold Fits at hfit1; omega)]
    rw [hs1_ea] at hs1_r8
    have hs1_rip21 : s1.rip = e.base + 0x21#64 := by
      rw [hs1_rip, hsrip1d, BitVec.add_assoc]; rfl
    -- 0x21: cmp 0x58(%rsi), %r8
    have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1_mem]; exact hload_s
    have hf1 : e.fetch s1 = some i21 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 0x21 i21 hload1 hs1_rip21 rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i21 s1 := ⟨_, rfl⟩
    have hs2 := step_cmp_rm_ea .r8 { base := some .rsi, disp := 0x58#64 } 4 rfl s1 hs1_live
    rw [← hs2_eq] at hs2
    rcases hs2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_zf, _, hs2_other⟩
    have hs2_ea : Ea.addr { base := some .rsi, disp := 0x58#64 } s1 (s1.rip + BitVec.ofNat 64 4) =
        addr (a.data2 + 0x58) := by
      simp [Ea.addr, Ea.offset, hs1_other .rsi (by decide), hsrsi,
        addr_add_nat a.data2 0x58 (by unfold Fits at hfit2; omega)]
    rw [hs2_ea] at hs2_zf
    have hs2_rip25 : s2.rip = e.base + 0x25#64 := by
      rw [hs2_rip, hs1_rip21, BitVec.add_assoc]; rfl
    have hzf_val : s2.flags.zf = decide (u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)) := by
      rw [hs2_zf, hs1_r8, hs1_mem, hsmem]
      rw [readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm hfit_t1,
          readSize_q_eq_ofNat_u64At e.cpu.mem m _ hm hfit_t2]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact u64At_eq_ofNat_iff m _ _
    have hacc1d : accessOf i1d s = [⟨false, addr (a.data1 + 0x58), 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs1_ea]; rfl
    have hacc21 : accessOf i21 s1 = [⟨false, addr (a.data2 + 0x58), 8⟩] := by
      dsimp only [accessOf, dataAccesses, operandAccess, Size.bytes]; rw [hs2_ea]; rfl
    have hdb1d : dataBytes e false [(s, i1d)] = (rawRead8 (a.data1 + 0x58)).filter (pubFilter e) ∧
        dataBytes e true [(s, i1d)] = [] := by
      constructor
      · simp only [dataBytes, accessList, hacc1d, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          DataAccess.addresses]; rfl
      · simp [dataBytes, accessList, hacc1d]
    have hdb21 : dataBytes e false [(s1, i21)] = (rawRead8 (a.data2 + 0x58)).filter (pubFilter e) ∧
        dataBytes e true [(s1, i21)] = [] := by
      constructor
      · simp only [dataBytes, accessList, hacc21, List.filter_cons, beq_self_eq_true, ↓reduceIte,
          List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          DataAccess.addresses]; rfl
      · simp [dataBytes, accessList, hacc21]
    -- 0x25: jne +7 -> 0x2e
    have hload2 : bytesLoaded bytes0 e.base s2.mem := by rw [hs2_mem, hs1_mem]; exact hload_s
    have hf2 : e.fetch s2 = some i25 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s2 0x25 i25 hload2 hs2_rip25 rfl
        (by rw [bytes0_size]; decide)
    by_cases ht_eq : u64At m (a.data1 + 0x58) = u64At m (a.data2 + 0x58)
    · have hne_false : Cc.ne.eval s2.flags = false := by simp [Cc.eval, hzf_val, ht_eq]
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i25 s2 := ⟨_, rfl⟩
      have hs3 := step_jcc_fall .ne 7#64 2 s2 hs2_live hne_false
      rw [← hs3_eq] at hs3
      rcases hs3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_other⟩
      have hs3_rip27 : s3.rip = e.base + 0x27#64 := by
        rw [hs3_rip, hs2_rip25, BitVec.add_assoc]; rfl
      -- 0x27: mov $1, %eax
      have hload3 : bytesLoaded bytes0 e.base s3.mem := by rw [hs3_mem]; exact hload2
      have hf3 : e.fetch s3 = some i27 := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s3 0x27 i27 hload3 hs3_rip27 rfl
          (by rw [bytes0_size]; decide)
      obtain ⟨s4, hs4_eq⟩ : ∃ s4, s4 = X86.step i27 s3 := ⟨_, rfl⟩
      have hs4 := step_mov_d_one .rax 5 s3 hs3_live
      rw [← hs4_eq] at hs4
      rcases hs4 with ⟨hs4_live, hs4_mem, hs4_rip, hs4_df, hs4_rax, hs4_other⟩
      have hs4_rip2C : s4.rip = e.base + 0x2c#64 := by
        rw [hs4_rip, hs3_rip27, BitVec.add_assoc]; rfl
      -- 0x2c: jmp +0x15 -> 0x43
      have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hs4_mem]; exact hload3
      have hf4 : e.fetch s4 = some i2c := by
        rw [hfetch]
        exact fetchAt_of_loaded bytes0 instrAt e.base s4 0x2c i2c hload4 hs4_rip2C rfl
          (by rw [bytes0_size]; decide)
      have htarget43 : s4.rip + BitVec.ofNat 64 2 + 0x15#64 = e.base + 0x43#64 := by
        rw [hs4_rip2C, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hcan43 : canonical (s4.rip + BitVec.ofNat 64 2 + 0x15#64) = true := by
        rw [htarget43]
        exact bytesLoaded_canonical_at hloaded 0x43 (by rw [bytes0_size]; decide)
      obtain ⟨s5, hs5_eq⟩ : ∃ s5, s5 = X86.step i2c s4 := ⟨_, rfl⟩
      have hs5 := step_jmp_inst 0x15#64 2 s4 hs4_live hcan43
      rw [← hs5_eq] at hs5
      rcases hs5 with ⟨hs5_live, hs5_mem, hs5_rip, hs5_df, hs5_other⟩
      have href_true : ref m a = true := by
        rw [ref_eq]; simp [hwf, ht_eq, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
      have htr := run_cons hslive hf0 hsrip1d hs1_eq
        (run_cons hs1_live hf1 hs1_rip21 hs2_eq
          (run_cons hs2_live hf2 hs2_rip25 hs3_eq
            (run_cons hs3_live hf3 hs3_rip27 hs4_eq
              (run_cons hs4_live hf4 hs4_rip2C hs5_eq (.nil s5)))))
      refine ⟨s5, _, htr, hs5_live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hsmem]
      · rw [hs5_rip, htarget43]
      · rw [hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hsdf]
      · rw [hs5_other .rax, hs4_rax, href_true]; rfl
      · rw [hs5_other .rdx, hs4_other .rdx (by decide), hs3_other .rdx,
          hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
      · rw [hs5_other .rsp, hs4_other .rsp (by decide), hs3_other .rsp,
          hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · intro g hg
        have hne_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_r8 : g ≠ .r8 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5_other g, hs4_other g hne_rax, hs3_other g, hs2_other g, hs1_other g hne_r8, hscal g hg]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
      · have hobs : observe s [i1d, i21, i25, i27, i2c] =
            [(s, i1d), (s1, i21), (s2, i25), (s3, i27), (s4, i2c)] := by
          simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
        simp only [List.map_cons, List.map_nil, hobs]
        rw [show [(s, i1d), (s1, i21), (s2, i25), (s3, i27), (s4, i2c)] =
            [(s, i1d)] ++ [(s1, i21)] ++ [(s2, i25), (s3, i27), (s4, i2c)] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb1d.1, hdb21.1]
        have hnil : dataBytes e false [(s2, i25), (s3, i27), (s4, i2c)] = [] := by
          apply dataBytes_eq_nil_of_no_access; intro x hx
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            accessOf, dataAccesses] at hx
          cases hx
        rw [hnil, List.append_nil, ← List.filter_append]
        simp only [postRawReads, hwf, ht_eq, ↓reduceIte, Bool.false_eq_true, List.append_nil]
      · have hobs : observe s [i1d, i21, i25, i27, i2c] =
            [(s, i1d), (s1, i21), (s2, i25), (s3, i27), (s4, i2c)] := by
          simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
        simp only [List.map_cons, List.map_nil, hobs]
        rw [show [(s, i1d), (s1, i21), (s2, i25), (s3, i27), (s4, i2c)] =
            [(s, i1d)] ++ [(s1, i21)] ++ [(s2, i25), (s3, i27), (s4, i2c)] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb1d.2, hdb21.2]
        have hnil : dataBytes e true [(s2, i25), (s3, i27), (s4, i2c)] = [] := by
          apply dataBytes_eq_nil_of_no_access; intro x hx
          simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            accessOf, dataAccesses] at hx
          cases hx
        rw [hnil]; rfl
      · apply calls_eq_nil_of_no_call; intro x hx
        have hy := observe_mem_snd hx
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with h | h | h | h | h <;> (rw [h]; rfl)
      · have hobs : observe s [i1d, i21, i25, i27, i2c] =
            [(s, i1d), (s1, i21), (s2, i25), (s3, i27), (s4, i2c)] := by
          simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
        simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (rfl | rfl | rfl | rfl | rfl)
        · exact hsrsp
        · rw [hs1_other .rsp (by decide), hsrsp]
        · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
        · rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
        · rw [hs4_other .rsp (by decide), hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      · simp [postSteps, hwf, ht_eq]
    · -- jne taken -> 0x2e
      have hne_true : Cc.ne.eval s2.flags = true := by simp [Cc.eval, hzf_val, ht_eq]
      have htarget2E : s2.rip + BitVec.ofNat 64 2 + 7#64 = e.base + 0x2e#64 := by
        rw [hs2_rip25, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hcan2E : canonical (s2.rip + BitVec.ofNat 64 2 + 7#64) = true := by
        rw [htarget2E]
        exact bytesLoaded_canonical_at hloaded 0x2e (by rw [bytes0_size]; decide)
      obtain ⟨s3, hs3_eq⟩ : ∃ s3, s3 = X86.step i25 s2 := ⟨_, rfl⟩
      have hs3 := step_jcc_taken .ne 7#64 2 s2 hs2_live hne_true hcan2E
      rw [← hs3_eq] at hs3
      rcases hs3 with ⟨hs3_live, hs3_mem, hs3_rip, hs3_df, hs3_other⟩
      have hs3_mem_eq : s3.mem = e.cpu.mem := by rw [hs3_mem, hs2_mem, hs1_mem, hsmem]
      have hs3_rip2e : s3.rip = e.base + 0x2e#64 := by rw [hs3_rip, htarget2E]
      have hs3_df_eq : s3.flags.df = false := by
        rw [hs3_df, hs2_df, hs1_df, hsdf]
      have hs3_rax : s3.regs.get .rax = 0#64 := by
        rw [hs3_other .rax, hs2_other .rax, hs1_other .rax (by decide), hsrax]
      have hs3_rdi : s3.regs.get .rdi = addr a.data1 := by
        rw [hs3_other .rdi, hs2_other .rdi, hs1_other .rdi (by decide), hsrdi]
      have hs3_rsi : s3.regs.get .rsi = addr a.data2 := by
        rw [hs3_other .rsi, hs2_other .rsi, hs1_other .rsi (by decide), hsrsi]
      have hs3_rdx : s3.regs.get .rdx = addr a.out := by
        rw [hs3_other .rdx, hs2_other .rdx, hs1_other .rdx (by decide), hsrdx]
      have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs3_other .rsp, hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
      have hs3_cal : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hne_r8 : g ≠ .r8 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs3_other g, hs2_other g, hs1_other g hne_r8, hscal g hg]
      obtain ⟨f, tr_tail, hrun_tail, hflive, hfmem, hfrip, hfdf, hfrax, hfrdx, hfrsp, hfcal, hfncr,
        hfreads, hfwrites, hfcalls, hfrsp_obs, hflen⟩ :=
        eval_tail3 e m a hfit1 hfit2 hfetch hloaded s3 hs3_live hs3_mem_eq hs3_rip2e hs3_df_eq hs3_rax
          hs3_rdi hs3_rsi hs3_rdx hs3_rsp hs3_cal hm
      have href_eq : (if u64At m (a.data1 + 0x30) < u64At m (a.data2 + 0x30) ∧
            u64At m (a.data2 + 0x58) < u64At m (a.data1 + 0x58) then (1#64 : Val) else 0#64) =
          (if ref m a then 1#64 else 0#64) := by
        rw [ref_eq]
        simp [hwf, ht_eq, ATTESTATION_DATA_SOURCE_EPOCH_OFFSET, ATTESTATION_DATA_TARGET_EPOCH_OFFSET]
        by_cases h1 : u64At m (a.data1 + 48) < u64At m (a.data2 + 48) <;>
          by_cases h2 : u64At m (a.data2 + 88) < u64At m (a.data1 + 88) <;>
          simp [h1, h2]
      have htr := run_cons hslive hf0 hsrip1d hs1_eq
        (run_cons hs1_live hf1 hs1_rip21 hs2_eq
          (run_cons hs2_live hf2 hs2_rip25 hs3_eq hrun_tail))
      have hfold3 : ([i1d, i21, i25].foldl (fun st i => X86.step i st) s) = s3 := by
        simp only [List.foldl_cons, List.foldl_nil, hs1_eq, hs2_eq, hs3_eq]
      have hobs_pre : observe s [i1d, i21, i25] = [(s, i1d), (s1, i21), (s2, i25)] := by
        simp only [observe, hs1_eq, hs2_eq]
      have hobs_split : observe s ([i1d, i21, i25] ++ tr_tail.map Prod.snd) =
          [(s, i1d), (s1, i21), (s2, i25)] ++ observe s3 (tr_tail.map Prod.snd) := by
        rw [observe_append, hfold3, hobs_pre]
      refine ⟨f, _, htr, hflive, hfmem, hfrip, hfdf, hfrax.trans href_eq, hfrdx, hfrsp, hfcal,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | hp
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact hfncr p hp
      · simp only [List.map_cons]
        rw [show [i1d, i21, i25] ++ tr_tail.map Prod.snd =
            i1d :: i21 :: i25 :: tr_tail.map Prod.snd from rfl] at hobs_split
        rw [hobs_split]
        rw [show [(s, i1d), (s1, i21), (s2, i25)] = [(s, i1d)] ++ [(s1, i21)] ++ [(s2, i25)] by rfl]
        rw [dataBytes_append, dataBytes_append, dataBytes_append, hdb1d.1, hdb21.1, hfreads]
        have hnil25 : dataBytes e false [(s2, i25)] = [] := by
          apply dataBytes_eq_nil_of_no_access; intro x hx
          simp [accessList, accessOf, dataAccesses] at hx
        rw [hnil25, List.append_nil]
        simp only [postRawReads, hwf, ht_eq, Bool.false_eq_true, ↓reduceIte,
          List.filter_append, List.append_assoc]
      · simp only [List.map_cons]
        rw [show [i1d, i21, i25] ++ tr_tail.map Prod.snd =
            i1d :: i21 :: i25 :: tr_tail.map Prod.snd from rfl] at hobs_split
        rw [hobs_split, dataBytes_append, hfwrites, List.append_nil]
        rw [show [(s, i1d), (s1, i21), (s2, i25)] = [(s, i1d)] ++ [(s1, i21)] ++ [(s2, i25)] by rfl]
        rw [dataBytes_append, dataBytes_append, hdb1d.2, hdb21.2]
        have hnil25 : dataBytes e true [(s2, i25)] = [] := by
          apply dataBytes_eq_nil_of_no_access; intro x hx
          simp [accessList, accessOf, dataAccesses] at hx
        rw [hnil25]; rfl
      · simp only [List.map_cons]
        rw [show [i1d, i21, i25] ++ tr_tail.map Prod.snd =
            i1d :: i21 :: i25 :: tr_tail.map Prod.snd from rfl] at hobs_split
        rw [hobs_split, calls_append, hfcalls, List.append_nil]
        apply calls_eq_nil_of_no_call; intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      · simp only [List.map_cons]
        rw [show [i1d, i21, i25] ++ tr_tail.map Prod.snd =
            i1d :: i21 :: i25 :: tr_tail.map Prod.snd from rfl] at hobs_split
        intro x hx
        rw [hobs_split, List.mem_append] at hx
        rcases hx with hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hsrsp
          · rw [hs1_other .rsp (by decide), hsrsp]
          · rw [hs2_other .rsp, hs1_other .rsp (by decide), hsrsp]
        · exact hfrsp_obs x hx
      · simp [postSteps, hwf, ht_eq, hflen]; omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = (expectedRawReads m a).filter (pubFilter e) ∧
      (project e f trace).writes = (rawRead8 a.out).filter (pubFilter e) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = expectedSteps m a := by
  rcases hent with ⟨_, _, _, hfit1, hfit2, hfit_out, _, _⟩
  rcases hfix with ⟨htext, hfetch, hloaded, hentry, _⟩
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hloaded]; exact hadm.loaded
  have hlive := hadm.live
  have hpc : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, hentry]
  have hdf := hadm.direction
  have hm := hadm.memory
  have hrsp_fit_hi : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := hadm.stackFits.2
  have hret_can := hadm.returnCanonical
  have hbound_8 : e.bound = 8 := hbound
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound_8]; decide
  have hrsp_apart : ∀ p, stack e p → ¬writable m a p := fun p hp => (hadm.stackApart p hp).2.2
  have hdata_apart : ∀ p, writable m a p → ¬code e p := hadm.dataApart
  have hrdi : e.cpu.regs.get .rdi = addr a.data1 := by
    have h0 := hadm.argValues 0 (by simp [Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [Lantern.Reference.IsSlashableAttestationData.argsList, sysvArgRegs, addr] using h0
  have hrsi : e.cpu.regs.get .rsi = addr a.data2 := by
    have h1 := hadm.argValues 1 (by simp [Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [Lantern.Reference.IsSlashableAttestationData.argsList, sysvArgRegs, addr] using h1
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    have h2 := hadm.argValues 2 (by simp [Lantern.Reference.IsSlashableAttestationData.argsList])
    simpa [Lantern.Reference.IsSlashableAttestationData.argsList, sysvArgRegs, addr] using h2
  -- Step 0: 0x00 xor %eax, %eax
  have hf0 : e.fetch e.cpu = some i00 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i00 hload hpc rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = X86.step i00 e.cpu := ⟨_, rfl⟩
  have hs1 := step_xor_zero_d .rax 2 e.cpu hlive
  rw [← hs1_eq] at hs1
  rcases hs1 with ⟨hs1_live, hs1_mem, hs1_rip, hs1_df, hs1_rax, hs1_other⟩
  have hs1_rip2 : s1.rip = e.base + 2#64 := by rw [hs1_rip, hpc, BitVec.add_assoc]; rfl
  -- Step 1: 0x02 xor %ecx, %ecx
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by rw [hs1_mem]; exact hload
  have hf1 : e.fetch s1 = some i02 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 2 i02 hload1 hs1_rip2 rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2, s2 = X86.step i02 s1 := ⟨_, rfl⟩
  have hs2 := step_xor_zero_d .rcx 2 s1 hs1_live
  rw [← hs2_eq] at hs2
  rcases hs2 with ⟨hs2_live, hs2_mem, hs2_rip, hs2_df, hs2_rcx, hs2_other⟩
  have hs2_rip4 : s2.rip = e.base + 4#64 := by rw [hs2_rip, hs1_rip2, BitVec.add_assoc]; rfl
  have hs2_mem_eq : s2.mem = e.cpu.mem := by rw [hs2_mem, hs1_mem]
  have hs2_df_eq : s2.flags.df = false := by rw [hs2_df, hs1_df, hdf]
  have hs2_rax : s2.regs.get .rax = 0#64 := by rw [hs2_other .rax (by decide), hs1_rax]
  have hs2_rdi : s2.regs.get .rdi = addr a.data1 := by
    rw [hs2_other .rdi (by decide), hs1_other .rdi (by decide), hrdi]
  have hs2_rsi : s2.regs.get .rsi = addr a.data2 := by
    rw [hs2_other .rsi (by decide), hs1_other .rsi (by decide), hrsi]
  have hs2_rdx : s2.regs.get .rdx = addr a.out := by
    rw [hs2_other .rdx (by decide), hs1_other .rdx (by decide), hrdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_other .rsp (by decide), hs1_other .rsp (by decide)]
  have hs2_cal : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_rax : g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rcx : g ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_other g hne_rcx, hs1_other g hne_rax]
  -- Loop from s2 (k = 0, r = 16)
  obtain ⟨s_mid, tr_loop, hrun_loop, hmlive, hmmem, hmrip, hmdf, hmrax, hmrdi, hmrsi, hmrdx,
    hmrsp, hmcal, hmncr, hmreads, hmwrites, hmcalls, hmrsp_obs, hmlen⟩ :=
    eval_loop e m a hfit1 hfit2 hfetch hload 16 0 (by omega) (by omega) s2 hs2_live hs2_mem_eq hs2_rip4
      hs2_df_eq hs2_rax hs2_rcx hs2_rdi hs2_rsi hs2_rdx hs2_rsp hs2_cal (fun _ hj => by omega) hm
  -- Post-loop from s_mid
  obtain ⟨s_epi, tr_post, hrun_post, helive, hemem, herip, hedf, herax, herdx, hersp, hecal, hencr,
    hereads, hewrites, hecalls, hersp_obs, helen⟩ :=
    eval_post e m a hfit1 hfit2 hfetch hload s_mid hmlive hmmem hmrip hmdf hmrax hmrdi hmrsi
      hmrdx hmrsp hmcal hm
  -- Epilogue from s_epi
  obtain ⟨f, tr_epi, hrun_epi, hfax, hfmem, hfret, hfnc_epi, hflen_epi, htake2, hdrop2,
    hfreads_epi, hfwrites_epi, hfcalls_epi, hfrsp_obs_epi⟩ :=
    eval_epilogue e m a hfit_out hfetch hload htext hbound_8 hbound_lt hrsp_fit_hi hret_can
      hrsp_apart hdata_apart s_epi helive hemem herip hedf herax herdx hersp hecal
  let tr := [(e.cpu.rip, i00), (s1.rip, i02)] ++ tr_loop ++ tr_post ++ tr_epi
  have hrun : Run e.fetch e.cpu tr f := by
    have hrun_tail := Run.append (Run.append hrun_loop hrun_post) hrun_epi
    have hrun_all := run_cons hlive hf0 rfl hs1_eq (run_cons hs1_live hf1 rfl hs2_eq hrun_tail)
    simpa [tr, List.append_assoc] using hrun_all
  have hcl : closes 0 tr = true := by
    rcases hdrop2 with ⟨pc_ret, i_ret, hdrop_eq, hret_i⟩
    have hsplit_epi : tr_epi = tr_epi.take 2 ++ [(pc_ret, i_ret)] := by
      rw [← hdrop_eq, List.take_append_drop]
    have htr_eq : tr = ([(e.cpu.rip, i00), (s1.rip, i02)] ++ tr_loop ++ tr_post ++ tr_epi.take 2) ++
        [(pc_ret, i_ret)] := by
      have h1 := congrArg (fun x => [(e.cpu.rip, i00), (s1.rip, i02)] ++ tr_loop ++ tr_post ++ x) hsplit_epi
      simpa only [tr, List.append_assoc] using h1
    rw [htr_eq]
    apply closes_append_ret _ hret_i
    intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((rfl | rfl) | hp) | hp) | hp
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact hmncr p hp
    · exact hencr p hp
    · have hci : isCall p.2 = false := hfnc_epi p (List.mem_of_mem_take hp)
      exact ⟨hci, htake2 p hp⟩
  have hfold_pre : ([i00, i02].foldl (fun st i => X86.step i st) e.cpu) = s2 := by
    simp only [List.foldl_cons, List.foldl_nil, hs1_eq, hs2_eq]
  have hobs_pre : observe e.cpu [i00, i02] = [(e.cpu, i00), (s1, i02)] := by
    simp only [observe, hs1_eq]
  have hfold_loop : (tr_loop.map Prod.snd).foldl (fun st i => X86.step i st) s2 = s_mid :=
    run_foldl_eq hrun_loop
  have hfold_post : (tr_post.map Prod.snd).foldl (fun st i => X86.step i st) s_mid = s_epi :=
    run_foldl_eq hrun_post
  have hobs_tr : observe e.cpu (tr.map Prod.snd) =
      [(e.cpu, i00), (s1, i02)] ++
      observe s2 (tr_loop.map Prod.snd) ++
      observe s_mid (tr_post.map Prod.snd) ++
      observe s_epi (tr_epi.map Prod.snd) := by
    dsimp only [tr]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [observe_append, hfold_pre, hobs_pre, observe_append, hfold_loop, observe_append, hfold_post]
  have hreads_eq : (project e f tr).reads = (expectedRawReads m a).filter (pubFilter e) := by
    change dataBytes e false (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs_tr, dataBytes_append, dataBytes_append, dataBytes_append, hmreads, hereads, hfreads_epi]
    have hnil0 : dataBytes e false [(e.cpu, i00), (s1, i02)] = [] := by
      apply dataBytes_eq_nil_of_no_access; intro x hx
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        accessOf, dataAccesses] at hx
      cases hx
    rw [hnil0, List.nil_append, List.append_nil, ← List.filter_append]
    rfl
  have hwrites_eq : (project e f tr).writes = (rawRead8 a.out).filter (pubFilter e) := by
    change dataBytes e true (observe e.cpu (tr.map Prod.snd)) = _
    rw [hobs_tr, dataBytes_append, dataBytes_append, dataBytes_append, hmwrites, hewrites, hfwrites_epi]
    have hnil0 : dataBytes e true [(e.cpu, i00), (s1, i02)] = [] := by
      apply dataBytes_eq_nil_of_no_access; intro x hx
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        accessOf, dataAccesses] at hx
      cases hx
    rw [hnil0]; simp
  have hcalls_eq : (project e f tr).calls = [] := by
    change calls e (observe e.cpu (tr.map Prod.snd)) = []
    rw [hobs_tr, calls_append, calls_append, calls_append, hmcalls, hecalls, hfcalls_epi]
    have hnil0 : calls e [(e.cpu, i00), (s1, i02)] = [] := by
      apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    rw [hnil0]; rfl
  have hsteps_eq : (project e f tr).steps = expectedSteps m a := by
    change tr.length = expectedSteps m a
    dsimp only [tr]
    simp only [List.length_append, List.length_cons, List.length_nil, hmlen, helen, hflen_epi, expectedSteps]
  have hrsp_all : ∀ x ∈ observe e.cpu (tr.map Prod.snd),
      (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
    intro x hx
    have hx_rsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hobs_tr] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((rfl | rfl) | hx) | hx) | hx
      · rfl
      · exact hs1_other .rsp (by decide)
      · exact hmrsp_obs x hx
      · exact hersp_obs x hx
      · exact hfrsp_obs_epi x hx
    rw [hx_rsp]
    have h8 : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [h8]; decide
  have hstack_eq : (project e f tr).stack = 8 := by
    change stackUse e (observe e.cpu (tr.map Prod.snd)) = 8
    exact stackUse_eq_of_const e _ 8 hrsp_all (by rw [hobs_tr]; simp)
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hfax, ?_⟩
      change (if ref m a then 1 else 0) < 2 ^ 64 ∧ u64At f.mem.read a.out = (if ref m a then 1 else 0)
      refine ⟨by cases ref m a <;> decide, ?_⟩
      rw [hfmem]
      change u64At (e.cpu.mem.writeN (addr a.out) (if ref m a then 1#64 else 0#64) 8).read a.out = _
      unfold u64At
      rw [readLE_write8 e.cpu.mem a.out _ hfit_out]
      cases ref m a <;> decide
    · intro p hp
      rw [hwrites_eq, List.mem_filter] at hp
      left; exact rawRead8_mem_within hfit_out hp.1
    · intro p hp
      rw [hreads_eq, List.mem_filter] at hp
      left; exact expectedRawReads_readable hfit1 hfit2 hp.1
    · intro p hnw _ _
      change f.mem.read p = m p
      rw [hfmem, writeSize_q_unchanged e.cpu.mem a.out _ hfit_out p hnw, hm p]
    · intro hne
      exact absurd hfax hne
    · intro _; rfl
    · intro c hc; rw [hcalls_eq] at hc; cases hc
    · rw [hstack_eq, ← hbound, hbound_8]; decide
    · rw [hsteps_eq]; exact expectedSteps_le_bound
    · rfl
  exact ⟨f, tr, hrun, hcl, hguar, hfret, hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec hex1 hex2
  rcases hex1 with ⟨tr1, hr1, hc1, hproj1⟩
  rcases hex2 with ⟨tr2, hr2, hc2, hproj2⟩
  obtain ⟨f1', tr1', hr1', hc1', _, _, hreads1, hwrites1, hcalls1, heff1, hsteps1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f2', tr2', hr2', hc2', _, _, hreads2, hwrites2, hcalls2, heff2, hsteps2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hr1 hc1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hr2 hc2 hr2' hc2'
  rw [hproj1, hproj2]
  have hagree : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp id
  have hfit1 : Fits a.data1 128 := hent1.2.2.2.1
  have hfit2 : Fits a.data2 128 := hent1.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hreads1, hreads2, pubFilter_eq hpub, expectedRawReads_congr hagree hfit1 hfit2]
  · rw [hwrites1, hwrites2, pubFilter_eq hpub]
  · rw [hcalls1, hcalls2]
  · rw [heff1, heff2]
  · rw [hsteps1, hsteps2, expectedSteps_congr hagree hfit1 hfit2]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let d1 : Nat := 0x2000
  let d2 : Nat := 0x3000
  let out : Nat := 0x4000
  let rsp : Val := 0x10008#64
  let retAddr : Val := 0x20000#64
  let a : Args := ⟨d1, d2, out⟩
  let mem : Mem := (mkCodeMem base bytes0).writeSize .q rsp retAddr
  let regs : Regs :=
    ((((default : Regs).set .rsp rsp).set .rdi (addr d1)).set .rsi (addr d2)).set .rdx (addr out)
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority := ⟨fun _ => true, fun _ => true, fun _ => true⟩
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
  refine ⟨e, mem.read, a, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Fits, Apart, ATTESTATION_DATA_BYTES, a, d1, d2, out]
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    have hload0 : bytesLoaded bytes0 base (mkCodeMem base bytes0) :=
      mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
    have hload : bytesLoaded bytes0 base mem := by
      refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
      rw [show mem = (mkCodeMem base bytes0).writeSize .q (addr 0x10008) retAddr from rfl]
      rw [writeSize_q_unchanged _ 0x10008 retAddr (by unfold Fits; decide)]
      · exact (hload0.2 k).2
      · intro hw
        have hk73 : k.val < 73 := Nat.lt_of_lt_of_eq k.isLt bytes0_size
        have h1 : (base + BitVec.ofNat 64 k.val).toNat < 0x1049 := by
          simp [base, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have h2 : 0x10008 ≤ (base + BitVec.ofNat 64 k.val).toNat := hw.1
        omega
    have hret : mem.readSize .q rsp = retAddr := by
      unfold Mem.readSize Size.bytes
      have hreadLE := readN_toNat_eq_readLE mem mem.read 0x10008 8 (fun _ => rfl)
        (by decide) (by decide)
      have hwr : readLE mem.read 0x10008 8 = retAddr.toNat := by
        simpa [mem, Mem.writeSize, Size.bytes, addr] using
          readLE_write8 (mkCodeMem base bytes0) 0x10008 retAddr (by unfold Fits; decide)
      apply BitVec.eq_of_toNat_eq
      change (mem.readN (addr 0x10008) 8).toNat = retAddr.toNat
      rw [hreadLE, hwr]
    refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp [Lantern.Reference.IsSlashableAttestationData.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            simp [Lantern.Reference.IsSlashableAttestationData.argsList] at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · simp [cpu, regs, Lantern.Reference.IsSlashableAttestationData.argsList,
              sysvArgRegs, a, d1, d2, out, Regs.get]; decide
          · simp [cpu, regs, Lantern.Reference.IsSlashableAttestationData.argsList,
              sysvArgRegs, a, d1, d2, out, Regs.get]; decide
          · simp [cpu, regs, Lantern.Reference.IsSlashableAttestationData.argsList,
              sysvArgRegs, a, d1, d2, out, Regs.get]; decide
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          change canonical (mem.readSize .q rsp) = true
          rw [hret]; decide
        stackApart := fun p hp => by
          have hp_range : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
            unfold stack stackLow at hp
            have hlo : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound = 0x10008#64 := by decide
            have h8 : e.bound = 8 := rfl
            rw [hlo, h8] at hp
            have := p.isLt
            bv_omega
          refine ⟨?_, ?_, ?_⟩
          · intro hc
            unfold code at hc
            have hsz : e.textSize = 73 := bytes0_size
            have hbase : e.base = 0x1000#64 := rfl
            rw [hsz, hbase] at hc
            have hlt : (p - 0x1000#64).toNat < 73 := hc
            have hsub := BitVec.toNat_sub_of_le (show (0x1000#64 : Val) ≤ p by
              rw [BitVec.le_def]; change 0x1000 ≤ p.toNat; omega)
            rw [hsub, show (0x1000#64 : Val).toNat = 4096 by rfl] at hlt
            omega
          · rintro (hr | hr) <;>
              (simp only [Within, a, d1, d2, ATTESTATION_DATA_BYTES] at hr; omega)
          · intro hw
            change 0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + 8 at hw
            omega
        dataApart := fun p hp hc => by
          change 0x4000 ≤ p.toNat ∧ p.toNat < 0x4000 + 8 at hp
          unfold code at hc
          have hsz : e.textSize = 73 := bytes0_size
          have hbase : e.base = 0x1000#64 := rfl
          rw [hsz, hbase] at hc
          have hlt : (p - 0x1000#64).toNat < 73 := hc
          have hsub := BitVec.toNat_sub_of_le (show (0x1000#64 : Val) ≤ p by
            rw [BitVec.le_def]; change 0x1000 ≤ p.toNat; omega)
          rw [hsub] at hlt
          change p.toNat - 4096 < 73 at hlt
          omega
        codePerm := fun _ _ => ⟨rfl, rfl⟩
        stackPerm := fun _ _ => ⟨rfl, rfl⟩
        readPerm := fun _ _ => rfl
        writePerm := fun _ _ => ⟨rfl, rfl⟩ }

end Lantern.X86_64.lantern_is_slashable_attestation_data
