import LanternReference.ComputeSubnetForBlobSidecar
import LanternModels.X86_64.lantern_compute_subnet_for_blob_sidecarImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_compute_subnet_for_blob_sidecar` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0), across `deneb` and `electra` forks,
both presets (`mainnet`, `minimal`), and all 3 OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_compute_subnet_for_blob_sidecar
open Lantern.Reference
open Lantern.Reference.ComputeSubnetForBlobSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev Args := Lantern.Reference.ComputeSubnetForBlobSidecar.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

def variantBytes (v : Variant) : ByteArray :=
  if v.imageIdx = 0 then bytes0 else bytes1

def forkBytes (fk : Fork) : ByteArray :=
  if fk = .electra then bytes1 else bytes0

theorem variantBytes_eq_forkBytes {v : Variant} (hv : v ∈ variants) :
    ∀ fk, v.fork = some fk → variantBytes v = forkBytes fk := by
  intro fk hfk
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> rfl

private theorem variant_imageIdx_eq {v : Variant} (hv : v ∈ variants) {fk : Fork}
    (hfk : v.fork = some fk) :
    decide (v.imageIdx ≠ 0) = decide (fk = .electra) := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> cases hfk <;> decide

private def i0 (isElectra : Bool) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := if isElectra then 0x410#64 else 0x408#64 }), 7⟩
private def i7  : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i10 : Instr := ⟨.jcc .e 0x11#64, 2⟩
private def i12 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i15 : Instr := ⟨.mov .q (.reg .r8) (.reg .rdx), 3⟩
private def i18 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i20 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def i23 : Instr := ⟨.mov .q (.mem { base := some .r8 }) (.reg .rdx), 3⟩
private def i26 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i28 : Instr := ⟨.ret, 1⟩
private def i29 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i34 : Instr := ⟨.ret, 1⟩

def instrAt (isElectra : Bool) : Nat → Option Instr
  | 0  => some (i0 isElectra)
  | 7  => some i7
  | 10 => some i10
  | 12 => some i12
  | 15 => some i15
  | 18 => some i18
  | 20 => some i20
  | 23 => some i23
  | 26 => some i26
  | 28 => some i28
  | 29 => some i29
  | 34 => some i34
  | _  => none

def HasImage (e : Contract.Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  let isElectra := decide (v.imageIdx ≠ 0)
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt isElectra) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Contract.Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

private theorem forkBytes_size (fk : Fork) : (forkBytes fk).size = 35 := by
  unfold forkBytes; split <;> decide

private theorem step_i0 (isElectra : Bool) (s : Cpu) (hlive : s.ms = none) :
    let disp : Val := if isElectra then 0x410#64 else 0x408#64
    let s' := X86.step (i0 isElectra) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi + disp) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i0 isElectra) s =
      (s.setReg .q .rcx (s.mem.readSize .q
        (s.regs.get .rsi + (if isElectra then 0x410#64 else 0x408#64)))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i7 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i7 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (s.regs.get .rcx == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i7 s =
      let res := Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i7, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

private theorem step_i10 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.zf = true → canonical (s.rip + 2#64 + 0x11#64) = true) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.zf then s.rip + 2#64 + 0x11#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hzf : s.flags.zf = true
  · have heq : X86.step i10 s = s.setRip (s.rip + 2#64 + 0x11#64) := by
      simp [X86.step, hstop, i10, Op.lockIllegal, Cc.eval, hzf, Cpu.setRipChecked, hcan hzf, Cpu.setRip]
    rw [heq, hzf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step i10 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i10, Op.lockIllegal, Cc.eval, hzf, Cpu.setRip]
    rw [heq, ite_eq_right hzf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i12 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i12 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i12, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i15 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = s.regs.get .rdx ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s = (s.setReg .q .r8 (s.getReg .q .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i15, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i18 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i18 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i18 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))
        s.undefBit.1 s.flags)).setReg .d .rdx
        (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i18, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_i20 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step i20 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0
    apply hrcx
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i20 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, i20, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_i23 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .r8) (s.regs.get .rdx) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i23 s =
      (s.writeMem .q (s.regs.get .r8) (s.getReg .q .rdx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i23, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i26 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i26 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i26 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i26, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i29 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i29 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i29 s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i29, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]
    decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (i : Instr) (hi : i = ⟨.ret, 1⟩) (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i s
    s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  subst hi
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · simp [setReg_q_same]
  · intro g hg; simp [setReg_q_ne _ _ _ _ hg]

private theorem mem_writeSize_preserves_loaded {bs : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (hbs : bs.size = 35) (ha : Fits a 8)
    (hloaded : bytesLoaded bs base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by rw [hbs]; decide))]
    exact k.isLt

private def runTrace (e : Contract.Env) (fk : Fork) (isZero : Bool) : List (Val × Instr) :=
  let isEl := decide (fk = .electra)
  if isZero then
    [(e.base, i0 isEl), (e.base + 7#64, i7), (e.base + 10#64, i10),
     (e.base + 29#64, i29), (e.base + 34#64, i34)]
  else
    [(e.base, i0 isEl), (e.base + 7#64, i7), (e.base + 10#64, i10),
     (e.base + 12#64, i12), (e.base + 15#64, i15), (e.base + 18#64, i18),
     (e.base + 20#64, i20), (e.base + 23#64, i23), (e.base + 26#64, i26),
     (e.base + 28#64, i28)]

private theorem eval_core (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (isZero : Bool) (hisZ : isZero = decide (subnetCount m a = 0))
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f,
      Run e.fetch e.cpu (runTrace e a.fork isZero) f ∧
      closes 0 (runTrace e a.fork isZero) = true ∧
      (f.regs.get .rax).toNat = (if subnetCount m a = 0 then Status.INVALID_OVERFLOW else Status.OK) ∧
      Returned e f ∧
      (subnetCount m a ≠ 0 →
        HoldsU64 f.mem.read a.out (u64At m a.blobIndex % subnetCount m a) ∧
        f.mem = e.cpu.mem.writeSize .q (addr a.out)
          (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a))) ∧
      (subnetCount m a = 0 → f.mem = e.cpu.mem) := by
  obtain ⟨v, hv, _, hfk, him⟩ := hvm
  have hvarBytes := variantBytes_eq_forkBytes hv a.fork hfk
  have hisElectra := variant_imageIdx_eq hv hfk
  have hts : e.textSize = 35 := by
    rw [him.1, hvarBytes, forkBytes_size]
  have hload : bytesLoaded (forkBytes a.fork) e.base e.cpu.mem := by
    have hl := hadm.loaded
    rw [him.2.2.2.1, hvarBytes] at hl
    exact hl
  have hfetch_eq : e.fetch = fetchAt (forkBytes a.fork) (instrAt (decide (a.fork = .electra))) e.base := by
    rw [him.2.2.1, hvarBytes, hisElectra]
  have hlive := hadm.live
  have hrip0 : e.cpu.rip = e.base := by simpa [him.2.1] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.blobIndex := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.config := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList])
  have hmem0 := hadm.memory
  have hretcan := hadm.returnCanonical
  have hdf := hadm.direction

  have hfit_b : Fits a.blobIndex 8 := hent.2.2.1
  have hfit_c : Fits a.config configSize := hent.2.2.2.2.1
  have hfit_o : Fits a.out 8 := hent.2.2.2.2.2.2.1
  have hoff : subnetCountOffset a.fork + 8 ≤ configSize := by
    rcases hent.1 with h | h <;> rw [h] <;> decide
  have hcnt_fit : Fits (a.config + subnetCountOffset a.fork) 8 := by
    unfold Fits at hfit_c ⊢; omega
  have hdisp_addr : e.cpu.regs.get .rsi +
      (if decide (a.fork = .electra) then 0x410#64 else 0x408#64) =
      addr (a.config + subnetCountOffset a.fork) := by
    rw [hrsi]
    rcases hent.1 with h | h
    · simp only [h, decide_eq_true_eq, show (Fork.deneb = Fork.electra) ↔ False by decide,
        ↓reduceIte, subnetCountOffset, blobSidecarSubnetCountOffset]
      exact addr_add_nat a.config 0x408 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountOffset] at hcnt_fit; omega)
    · simp only [h, decide_eq_true_eq, ↓reduceIte, subnetCountOffset, blobSidecarSubnetCountElectraOffset]
      exact addr_add_nat a.config 0x410 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountElectraOffset] at hcnt_fit; omega)

  -- Step 0: mov rcx, [rsi + disp]
  have hf0 : e.fetch e.cpu = some (i0 (decide (a.fork = .electra))) := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded _ _ _ e.cpu 0 _ hload (by simpa using hrip0) rfl
      (by rw [forkBytes_size]; cases a.fork <;> decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step (i0 (decide (a.fork = .electra))) e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 (decide (a.fork = .electra)) e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rcx0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 7#64 := by rw [hs1_rip0, hrip0]
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
    rw [hs1_rcx0, hdisp_addr]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hcnt_fit
  have hs1_rdi : s1.regs.get .rdi = addr a.blobIndex := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs1_regs g (by simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]

  -- Step 1: test rcx, rcx
  have hf7 : e.fetch s1 = some i7 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded _ _ _ s1 7 _ (by rw [hs1_mem]; exact hload) hs1_rip rfl
      (by rw [forkBytes_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hst2 := step_i7 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_zf0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 10#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_zf : s2.flags.zf = decide (subnetCount m a = 0) := by
    rw [hs2_zf0, hs1_rcx]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    · intro hz; rw [hz]
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by rw [hs2_regs, hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.blobIndex := by rw [hs2_regs, hs1_rdi]
  have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs, hs1_rdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2_regs, hs1_cs g hg]

  -- Step 2: je +0x11
  have hcan29 : canonical (s2.rip + 2#64 + 0x11#64) = true := by
    have h29 : s2.rip + 2#64 + 0x11#64 = e.base + BitVec.ofNat 64 29 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h29]
    exact bytesLoaded_canonical_at hload 29 (by rw [forkBytes_size]; decide)
  have hf10 : e.fetch s2 = some i10 := by
    rw [hfetch_eq]
    exact fetchAt_of_loaded _ _ _ s2 10 _ (by rw [hs2_mem, hs1_mem]; exact hload) hs2_rip rfl
      (by rw [forkBytes_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i10 s2 := ⟨_, rfl⟩
  have hst3 := step_i10 s2 hs2_live (fun _ => hcan29)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem0, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_mem0, hs2_mem, hs1_mem]
  have hs3_load : bytesLoaded (forkBytes a.fork) e.base s3.mem := hs3_mem ▸ hload
  have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by rw [hs3_regs, hs2_rcx]
  have hs3_rdi : s3.regs.get .rdi = addr a.blobIndex := by rw [hs3_regs, hs2_rdi]
  have hs3_rdx : s3.regs.get .rdx = addr a.out := by rw [hs3_regs, hs2_rdx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs, hs2_cs g hg]

  by_cases hz : subnetCount m a = 0
  · -- Zero branch (`count = 0`)
    have hzf_t : s2.flags.zf = true := by rw [hs2_zf]; exact decide_eq_true hz
    have hs3_rip : s3.rip = e.base + 29#64 := by
      rw [hs3_rip0, hzf_t, ite_eq_left rfl, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf29 : e.fetch s3 = some i29 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s3 29 _ hs3_load hs3_rip rfl (by rw [forkBytes_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i29 s3 := ⟨_, rfl⟩
    have hst4 := step_i29 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 34#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_load : bytesLoaded (forkBytes a.fork) e.base s4.mem := hs4_mem ▸ hload
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hf34 : e.fetch s4 = some i34 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s4 34 _ hs4_load hs4_rip rfl (by rw [forkBytes_size]; decide)
    have hs4_can : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_rsp, hs4_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i34 s4 := ⟨_, rfl⟩
    have hstf := step_ret i34 rfl s4 hs4_live hs4_can
    rw [← hf_eq] at hstf
    obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0 (decide (a.fork = .electra))), (s1.rip, i7), (s2.rip, i10),
         (s3.rip, i29), (s4.rip, i34)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf7
          (hs2_eq ▸ .step hs2_live hf10
            (hs3_eq ▸ .step hs3_live hf29
              (hs4_eq ▸ .step hs4_live hf34 (hf_eq ▸ .nil f)))))
    have htr_eq : [(e.cpu.rip, i0 (decide (a.fork = .electra))), (s1.rip, i7), (s2.rip, i10),
        (s3.rip, i29), (s4.rip, i34)] = runTrace e a.fork isZero := by
      unfold runTrace
      have hisZ_t : isZero = true := by rw [hisZ, decide_eq_true hz]
      rw [hisZ_t, ite_eq_left rfl, hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · have hisZ_t : isZero = true := by rw [hisZ, decide_eq_true hz]
      simp [runTrace, hisZ_t, closes, isReturn, isCall, i0, i7, i10, i29, i34]
    · simp only [hz, ↓reduceIte, Status.INVALID_OVERFLOW]
      rw [hf_regs .rax (by decide), hs4_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs4_rsp, hs4_mem]
      · rw [hf_rsp, hs4_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs4_cs g hg]
      · rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro hneg; exact absurd hz hneg
    · intro _; rw [hf_mem, hs4_mem]

  · -- Nonzero branch (`count ≠ 0`)
    have hzf_f : s2.flags.zf = false := by rw [hs2_zf]; exact decide_eq_false hz
    have hs3_rip : s3.rip = e.base + 12#64 := by
      rw [hs3_rip0, hzf_f, ite_eq_right (by decide), hs2_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 3: mov rax, [rdi]
    have hf12 : e.fetch s3 = some i12 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s3 12 _ hs3_load hs3_rip rfl (by rw [forkBytes_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i12 s3 := ⟨_, rfl⟩
    have hst4 := step_i12 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rax0, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 15#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem]
    have hs4_load : bytesLoaded (forkBytes a.fork) e.base s4.mem := hs4_mem ▸ hload
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (u64At m a.blobIndex) := by
      rw [hs4_rax0, hs3_mem, hs3_rdi]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.blobIndex hmem0 hfit_b
    have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs4_regs .rcx (by decide), hs3_rcx]
    have hs4_rdx : s4.regs.get .rdx = addr a.out := by rw [hs4_regs .rdx (by decide), hs3_rdx]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    -- Step 4: mov r8, rdx
    have hf15 : e.fetch s4 = some i15 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s4 15 _ hs4_load hs4_rip rfl (by rw [forkBytes_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i15 s4 := ⟨_, rfl⟩
    have hst5 := step_i15 s4 hs4_live
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df, hs5_r80, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 18#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_load : bytesLoaded (forkBytes a.fork) e.base s5.mem := hs5_mem ▸ hload
    have hs5_r8 : s5.regs.get .r8 = addr a.out := by rw [hs5_r80, hs4_rdx]
    have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 (u64At m a.blobIndex) := by
      rw [hs5_regs .rax (by decide), hs4_rax]
    have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs5_regs .rcx (by decide), hs4_rcx]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .r8 := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg', hs4_cs g hg]
    -- Step 5: xor edx, edx
    have hf18 : e.fetch s5 = some i18 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s5 18 _ hs5_load hs5_rip rfl (by rw [forkBytes_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i18 s5 := ⟨_, rfl⟩
    have hst6 := step_i18 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df, hs6_rdx, hs6_regs⟩ := hst6
    have hs6_rip : s6.rip = e.base + 20#64 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem = e.cpu.mem := by rw [hs6_mem0, hs5_mem]
    have hs6_load : bytesLoaded (forkBytes a.fork) e.base s6.mem := hs6_mem ▸ hload
    have hs6_r8 : s6.regs.get .r8 = addr a.out := by rw [hs6_regs .r8 (by decide), hs5_r8]
    have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 (u64At m a.blobIndex) := by
      rw [hs6_regs .rax (by decide), hs5_rax]
    have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs6_regs .rcx (by decide), hs5_rcx]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_regs g hg', hs5_cs g hg]
    -- Step 6: div rcx
    have hf20 : e.fetch s6 = some i20 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s6 20 _ hs6_load hs6_rip rfl (by rw [forkBytes_size]; decide)
    have hrcx_nz : s6.regs.get .rcx ≠ 0#64 := by
      rw [hs6_rcx]
      intro h0
      apply hz
      have := congrArg BitVec.toNat h0
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i20 s6 := ⟨_, rfl⟩
    have hst7 := step_i20 s6 hs6_live hs6_rdx hrcx_nz
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, hs7_mem0, hs7_rip0, hs7_df, hs7_rdx0, hs7_regs⟩ := hst7
    have hs7_rip : s7.rip = e.base + 23#64 := by
      rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = e.cpu.mem := by rw [hs7_mem0, hs6_mem]
    have hs7_load : bytesLoaded (forkBytes a.fork) e.base s7.mem := hs7_mem ▸ hload
    have hs7_rdx : s7.regs.get .rdx = BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a) := by
      rw [hs7_rdx0, hs6_rax, hs6_rcx, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (ComputeSubnetForBlobSidecar.u64At_lt m a.blobIndex),
        Nat.mod_eq_of_lt (subnetCount_lt m a)]
    have hs7_r8 : s7.regs.get .r8 = addr a.out := by rw [hs7_regs .r8 (by decide) (by decide), hs6_r8]
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7_regs .rsp (by decide) (by decide), hs6_rsp]
    have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg1 : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs7_regs g hg1 hg2, hs6_cs g hg]
    -- Step 7: mov [r8], rdx
    have hf23 : e.fetch s7 = some i23 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s7 23 _ hs7_load hs7_rip rfl (by rw [forkBytes_size]; decide)
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i23 s7 := ⟨_, rfl⟩
    have hst8 := step_i23 s7 hs7_live
    rw [← hs8_eq] at hst8
    obtain ⟨hs8_live, hs8_mem0, hs8_rip0, hs8_df, hs8_regs⟩ := hst8
    have hs8_rip : s8.rip = e.base + 26#64 := by
      rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_mem : s8.mem = e.cpu.mem.writeSize .q (addr a.out)
        (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a)) := by
      rw [hs8_mem0, hs7_mem, hs7_r8, hs7_rdx]
    have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < (forkBytes a.fork).size) := by
      intro q hq hc
      exact hadm.dataApart q hq (by change (q - e.base).toNat < e.textSize; rw [hts]; rw [forkBytes_size] at hc; exact hc)
    have hs8_load : bytesLoaded (forkBytes a.fork) e.base s8.mem := by
      rw [hs8_mem]
      exact mem_writeSize_preserves_loaded (forkBytes_size a.fork) hfit_o hload hapart_code
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs, hs7_rsp]
    have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs8_regs, hs7_cs g hg]
    -- Step 8: xor eax, eax
    have hf26 : e.fetch s8 = some i26 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s8 26 _ hs8_load hs8_rip rfl (by rw [forkBytes_size]; decide)
    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i26 s8 := ⟨_, rfl⟩
    have hst9 := step_i26 s8 hs8_live
    rw [← hs9_eq] at hst9
    obtain ⟨hs9_live, hs9_mem0, hs9_rip0, hs9_df, hs9_rax, hs9_regs⟩ := hst9
    have hs9_rip : s9.rip = e.base + 28#64 := by
      rw [hs9_rip0, hs8_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs9_mem : s9.mem = s8.mem := hs9_mem0
    have hs9_load : bytesLoaded (forkBytes a.fork) e.base s9.mem := hs9_mem ▸ hs8_load
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs .rsp (by decide), hs8_rsp]
    have hs9_cs : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs9_regs g hg', hs8_cs g hg]
    -- Step 9: ret
    have hf28 : e.fetch s9 = some i28 := by
      rw [hfetch_eq]
      exact fetchAt_of_loaded _ _ _ s9 28 _ hs9_load hs9_rip rfl (by rw [forkBytes_size]; decide)
    have hret_mem : s9.mem.readSize .q (s9.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs9_rsp, hs9_mem, hs8_mem]
      have hnw : ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        have hst : Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          unfold Contract.stack Contract.stackLow
          rw [hbound]
          change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
          rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
            BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
          exact hj
        exact (hadm.stackApart _ hst).2.2 hw
      unfold Mem.readSize Size.bytes
      have hfn : ∀ (k : Nat) (p : Val), (∀ j, j < k → ¬Within a.out 8 (p + BitVec.ofNat 64 j)) →
          (e.cpu.mem.writeSize .q (addr a.out)
            (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a))).readN p k =
          e.cpu.mem.readN p k := by
        intro k
        induction k with
        | zero => intro p _; rfl
        | succ k ih =>
          intro p hp
          unfold Mem.readN
          have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
          have hread0 := writeSize_q_unchanged e.cpu.mem a.out
            (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a)) hfit_o p h0
          have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
            intro j hj
            have := hp (j + 1) (by omega)
            have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
            rwa [← heq]
          rw [hread0, ih (p + 1) hk]
      exact hfn 8 (e.cpu.regs.get .rsp) hnw
    have hs9_can : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
      rw [hret_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i28 s9 := ⟨_, rfl⟩
    have hstf := step_ret i28 rfl s9 hs9_live hs9_can
    rw [← hf_eq] at hstf
    obtain ⟨hf_mem, hf_rip, hf_rsp, hf_df, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0 (decide (a.fork = .electra))), (s1.rip, i7), (s2.rip, i10),
         (s3.rip, i12), (s4.rip, i15), (s5.rip, i18), (s6.rip, i20),
         (s7.rip, i23), (s8.rip, i26), (s9.rip, i28)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf7
          (hs2_eq ▸ .step hs2_live hf10
            (hs3_eq ▸ .step hs3_live hf12
              (hs4_eq ▸ .step hs4_live hf15
                (hs5_eq ▸ .step hs5_live hf18
                  (hs6_eq ▸ .step hs6_live hf20
                    (hs7_eq ▸ .step hs7_live hf23
                      (hs8_eq ▸ .step hs8_live hf26
                        (hs9_eq ▸ .step hs9_live hf28 (hf_eq ▸ .nil f))))))))))
    have htr_eq : [(e.cpu.rip, i0 (decide (a.fork = .electra))), (s1.rip, i7), (s2.rip, i10),
        (s3.rip, i12), (s4.rip, i15), (s5.rip, i18), (s6.rip, i20),
        (s7.rip, i23), (s8.rip, i26), (s9.rip, i28)] =
        runTrace e a.fork isZero := by
      unfold runTrace
      have hisZ_f : isZero = false := by rw [hisZ, decide_eq_false hz]
      rw [hisZ_f, ite_eq_right (by decide), hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip,
        hs5_rip, hs6_rip, hs7_rip, hs8_rip, hs9_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · have hisZ_f : isZero = false := by rw [hisZ, decide_eq_false hz]
      simp [runTrace, hisZ_f, closes, isReturn, isCall,
        i0, i7, i10, i12, i15, i18, i20, i23, i26, i28]
    · simp only [hz, ↓reduceIte, Status.OK]
      rw [hf_regs .rax (by decide), hs9_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hret_mem]
      · rw [hf_rsp, hs9_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs9_cs g hg]
      · rw [hf_df, hs9_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro _
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) (subnetCount_lt m a)
      · unfold u64At
        have hmem_read : f.mem.read = (e.cpu.mem.writeN (addr a.out)
            (BitVec.ofNat 64 (u64At m a.blobIndex % subnetCount m a)) 8).read := by
          rw [hf_mem, hs9_mem, hs8_mem]; rfl
        rw [hmem_read, readLE_write8 _ _ _ hfit_o, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) (subnetCount_lt m a))]
        rfl
      · rw [hf_mem, hs9_mem, hs8_mem]
    · intro hneg; exact absurd hneg hz

private theorem obs_properties (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (isZero : Bool) (hisZ : isZero = decide (subnetCount m a = 0))
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    dataBytes e false (observe e.cpu ((runTrace e a.fork isZero).map Prod.snd)) =
      ((DataAccess.addresses ⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩).filter
        fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ++
      (if isZero = false then
        ((DataAccess.addresses ⟨false, addr a.blobIndex, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p)))
       else []) ∧
    dataBytes e true (observe e.cpu ((runTrace e a.fork isZero).map Prod.snd)) =
      (if isZero = false then
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p)))
       else []) ∧
    (∀ p ∈ dataBytes e false (observe e.cpu ((runTrace e a.fork isZero).map Prod.snd)), spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true (observe e.cpu ((runTrace e a.fork isZero).map Prod.snd)), spec.writable m a p) ∧
    calls e (observe e.cpu ((runTrace e a.fork isZero).map Prod.snd)) = [] ∧
    stackUse e (observe e.cpu ((runTrace e a.fork isZero).map Prod.snd)) = 8 ∧
    (runTrace e a.fork isZero).length ≤ stepBound m a := by
  obtain ⟨v, hv, _, hfk, him⟩ := hvm
  have hvarBytes := variantBytes_eq_forkBytes hv a.fork hfk
  have hload : bytesLoaded (forkBytes a.fork) e.base e.cpu.mem := by
    have hl := hadm.loaded; rw [him.2.2.2.1, hvarBytes] at hl; exact hl
  have hlive := hadm.live
  have hrip0 : e.cpu.rip = e.base := by simpa [him.2.1] using hadm.pc
  have hrdi : e.cpu.regs.get .rdi = addr a.blobIndex := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.config := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList])
  have hmem0 := hadm.memory
  have hfit_b : Fits a.blobIndex 8 := hent.2.2.1
  have hfit_c : Fits a.config configSize := hent.2.2.2.2.1
  have hfit_o : Fits a.out 8 := hent.2.2.2.2.2.2.1
  have hoff : subnetCountOffset a.fork + 8 ≤ configSize := by
    rcases hent.1 with h | h <;> rw [h] <;> decide
  have hcnt_fit : Fits (a.config + subnetCountOffset a.fork) 8 := by
    unfold Fits at hfit_c ⊢; omega
  have hdisp_addr : e.cpu.regs.get .rsi +
      (if decide (a.fork = .electra) then 0x410#64 else 0x408#64) =
      addr (a.config + subnetCountOffset a.fork) := by
    rw [hrsi]
    rcases hent.1 with h | h
    · simp only [h, decide_eq_true_eq, show (Fork.deneb = Fork.electra) ↔ False by decide,
        ↓reduceIte, subnetCountOffset, blobSidecarSubnetCountOffset]
      exact addr_add_nat a.config 0x408 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountOffset] at hcnt_fit; omega)
    · simp only [h, decide_eq_true_eq, ↓reduceIte, subnetCountOffset, blobSidecarSubnetCountElectraOffset]
      exact addr_add_nat a.config 0x410 (by unfold Fits at hcnt_fit; simp [h, subnetCountOffset, blobSidecarSubnetCountElectraOffset] at hcnt_fit; omega)

  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step (i0 (decide (a.fork = .electra))) e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 (decide (a.fork = .electra)) e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, _, hs1_rip0, _, hs1_rcx0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 7#64 := by rw [hs1_rip0, hrip0]
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
    rw [hs1_rcx0, hdisp_addr]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hcnt_fit
  have hs1_rdi : s1.regs.get .rdi = addr a.blobIndex := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rdx : s1.regs.get .rdx = addr a.out := by rw [hs1_regs .rdx (by decide), hrdx]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)

  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hst2 := step_i7 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, _, hs2_rip0, _, _, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 10#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by rw [hs2_regs, hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.blobIndex := by rw [hs2_regs, hs1_rdi]
  have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_regs, hs1_rdx]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs, hs1_rsp]

  have hcan29 : canonical (s2.rip + 2#64 + 0x11#64) = true := by
    have h29 : s2.rip + 2#64 + 0x11#64 = e.base + BitVec.ofNat 64 29 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h29]
    exact bytesLoaded_canonical_at hload 29 (by rw [forkBytes_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i10 s2 := ⟨_, rfl⟩
  have hst3 := step_i10 s2 hs2_live (fun _ => hcan29)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, _, _, _, hs3_regs⟩ := hst3
  have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by rw [hs3_regs, hs2_rcx]
  have hs3_rdi : s3.regs.get .rdi = addr a.blobIndex := by rw [hs3_regs, hs2_rdi]
  have hs3_rdx : s3.regs.get .rdx = addr a.out := by rw [hs3_regs, hs2_rdx]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]

  have hacc0 : accessOf (i0 (decide (a.fork = .electra))) e.cpu =
      [⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩] := by
    simp only [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset,
      Bool.false_eq_true, ite_false, List.append_nil, Option.getD_some, Size.bytes]
    rw [show e.cpu.regs.get .rsi + 0 = e.cpu.regs.get .rsi from BitVec.add_zero _, hdisp_addr]
  have hacc7 : accessOf i7 s1 = [] := by simp [accessOf, dataAccesses, i7, operandAccess]
  have hacc10 : accessOf i10 s2 = [] := by simp [accessOf, dataAccesses, i10]

  have hin_c : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩,
      spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    right
    rw [addr_add_nat (a.config + subnetCountOffset a.fork) j (by unfold Fits at hcnt_fit; omega)]
    dsimp only [Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hcnt_fit; omega)]
    unfold Fits at hfit_c; omega
  have hin_b : ∀ p ∈ DataAccess.addresses ⟨false, addr a.blobIndex, 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact Or.inl (within_of_add hfit_b hj)
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hfit_o hj
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide

  by_cases hz : subnetCount m a = 0
  · -- Zero branch (`isZero = true`)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i29 s3 := ⟨_, rfl⟩
    have hst4 := step_i29 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨_, _, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hacc29 : accessOf i29 s3 = [] := by simp [accessOf, dataAccesses, i29, operandAccess]
    have hacc34 : accessOf i34 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i34, hs4_rsp]
    have hret_filt := ret_accesses_filtered e s4 i34 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs4_rsp
    have hobs : observe e.cpu ((runTrace e a.fork isZero).map Prod.snd) =
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29), (s4, i34)] := by
      have hisZ_t : isZero = true := by rw [hisZ, decide_eq_true hz]
      simp only [runTrace, hisZ_t, ite_true, List.map_cons, List.map_nil, observe,
        ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq]
    have hsplit_z :
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29), (s4, i34)] =
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29)] ++ [(s4, i34)] := rfl
    have hdb_r : dataBytes e false
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29), (s4, i34)] =
        ((DataAccess.addresses ⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      have htail_r : dataBytes e false [(s4, i34)] = [] := by
        simpa [dataBytes, accessList] using hret_filt.1
      rw [hsplit_z, dataBytes_append, htail_r, List.append_nil]
      simp [dataBytes, accessList, hacc0, hacc7, hacc10, hacc29]
    have hdb_w : dataBytes e true
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29), (s4, i34)] = [] := by
      simp [dataBytes, accessList, hacc0, hacc7, hacc10, hacc29, hacc34]
    have hcls : calls e
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29), (s4, i34)] = [] := by
      simp only [calls, List.filterMap_cons, List.filterMap_nil, callName, i0, i7, i10, i29, i34]
    have hstk : stackUse e
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10), (s3, i29), (s4, i34)] = 8 := by
      apply stackUse_eq_of_const _ _ 8
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact h8
        · rw [hs1_rsp]; exact h8
        · rw [hs2_rsp]; exact h8
        · rw [hs3_rsp]; exact h8
        · rw [hs4_rsp]; exact h8
      · simp
    rw [hobs, hdb_r, hdb_w, hcls, hstk]
    have hisZ_t : isZero = true := by rw [hisZ, decide_eq_true hz]
    refine ⟨by simp [hisZ_t], by simp [hisZ_t], ?_, by simp, rfl, rfl,
      by simp [runTrace, hisZ_t, stepBound]⟩
    intro p hp
    simp only [List.mem_filter] at hp
    exact hin_c p hp.1

  · -- Nonzero branch (`isZero = false`)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i12 s3 := ⟨_, rfl⟩
    have hst4 := step_i12 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, _, _, _, _, hs4_regs⟩ := hst4
    have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs4_regs .rcx (by decide), hs3_rcx]
    have hs4_rdx : s4.regs.get .rdx = addr a.out := by rw [hs4_regs .rdx (by decide), hs3_rdx]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]

    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i15 s4 := ⟨_, rfl⟩
    have hst5 := step_i15 s4 hs4_live
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, _, _, _, hs5_r80, hs5_regs⟩ := hst5
    have hs5_r8 : s5.regs.get .r8 = addr a.out := by rw [hs5_r80, hs4_rdx]
    have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs5_regs .rcx (by decide), hs4_rcx]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide), hs4_rsp]

    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i18 s5 := ⟨_, rfl⟩
    have hst6 := step_i18 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, _, _, _, hs6_rdx, hs6_regs⟩ := hst6
    have hs6_r8 : s6.regs.get .r8 = addr a.out := by rw [hs6_regs .r8 (by decide), hs5_r8]
    have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (subnetCount m a) := by
      rw [hs6_regs .rcx (by decide), hs5_rcx]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]

    have hrcx_nz : s6.regs.get .rcx ≠ 0#64 := by
      rw [hs6_rcx]
      intro h0
      apply hz
      have := congrArg BitVec.toNat h0
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (subnetCount_lt m a)] using this
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i20 s6 := ⟨_, rfl⟩
    have hst7 := step_i20 s6 hs6_live hs6_rdx hrcx_nz
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, _, _, _, _, hs7_regs⟩ := hst7
    have hs7_r8 : s7.regs.get .r8 = addr a.out := by rw [hs7_regs .r8 (by decide) (by decide), hs6_r8]
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs7_regs .rsp (by decide) (by decide), hs6_rsp]

    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i23 s7 := ⟨_, rfl⟩
    have hst8 := step_i23 s7 hs7_live
    rw [← hs8_eq] at hst8
    obtain ⟨hs8_live, _, _, _, hs8_regs⟩ := hst8
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs, hs7_rsp]

    obtain ⟨s9, hs9_eq⟩ : ∃ s9 : Cpu, s9 = X86.step i26 s8 := ⟨_, rfl⟩
    have hst9 := step_i26 s8 hs8_live
    rw [← hs9_eq] at hst9
    obtain ⟨_, _, _, _, _, hs9_regs⟩ := hst9
    have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs9_regs .rsp (by decide), hs8_rsp]

    have hacc12 : accessOf i12 s3 = [⟨false, addr a.blobIndex, 8⟩] := by
      simp [accessOf, dataAccesses, i12, operandAccess, Ea.addr, Ea.offset, hs3_rdi]
    have hacc15 : accessOf i15 s4 = [] := by simp [accessOf, dataAccesses, i15, operandAccess]
    have hacc18 : accessOf i18 s5 = [] := by simp [accessOf, dataAccesses, i18, operandAccess]
    have hacc20 : accessOf i20 s6 = [] := by simp [accessOf, dataAccesses, i20, operandAccess]
    have hacc23 : accessOf i23 s7 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, i23, operandAccess, Ea.addr, Ea.offset, hs7_r8]
    have hacc26 : accessOf i26 s8 = [] := by simp [accessOf, dataAccesses, i26, operandAccess]
    have hacc28 : accessOf i28 s9 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i28, hs9_rsp]
    have hret_filt := ret_accesses_filtered e s9 i28 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs9_rsp
    have hobs : observe e.cpu ((runTrace e a.fork isZero).map Prod.snd) =
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26), (s9, i28)] := by
      have hisZ_f : isZero = false := by rw [hisZ, decide_eq_false hz]
      simp only [runTrace, hisZ_f, Bool.false_eq_true, ite_false, List.map_cons,
        List.map_nil, observe, ← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq,
        ← hs7_eq, ← hs8_eq, ← hs9_eq]
    have hsplit_nz :
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26), (s9, i28)] =
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26)] ++ [(s9, i28)] := rfl
    have hdb_r : dataBytes e false
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26), (s9, i28)] =
        ((DataAccess.addresses ⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) ++
        ((DataAccess.addresses ⟨false, addr a.blobIndex, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      have htail_r : dataBytes e false [(s9, i28)] = [] := by
        simpa [dataBytes, accessList] using hret_filt.1
      rw [hsplit_nz, dataBytes_append, htail_r, List.append_nil]
      simp [dataBytes, accessList, hacc0, hacc7, hacc10, hacc12, hacc15, hacc18, hacc20, hacc23,
        hacc26, List.filter_append]
    have hdb_w : dataBytes e true
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26), (s9, i28)] =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) := by
      rw [hsplit_nz, dataBytes_append]
      simp [dataBytes, accessList, hacc0, hacc7, hacc10, hacc12, hacc15, hacc18, hacc20, hacc23,
        hacc26, hacc28]
    have hcls : calls e
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26), (s9, i28)] = [] := by
      simp only [calls, List.filterMap_cons, List.filterMap_nil, callName,
        i0, i7, i10, i12, i15, i18, i20, i23, i26, i28]
    have hstk : stackUse e
        [(e.cpu, i0 (decide (a.fork = .electra))), (s1, i7), (s2, i10),
         (s3, i12), (s4, i15), (s5, i18), (s6, i20), (s7, i23), (s8, i26), (s9, i28)] = 8 := by
      apply stackUse_eq_of_const _ _ 8
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · rw [hs1_rsp]; exact h8
        · rw [hs2_rsp]; exact h8
        · rw [hs3_rsp]; exact h8
        · rw [hs4_rsp]; exact h8
        · rw [hs5_rsp]; exact h8
        · rw [hs6_rsp]; exact h8
        · rw [hs7_rsp]; exact h8
        · rw [hs8_rsp]; exact h8
        · rw [hs9_rsp]; exact h8
      · simp
    rw [hobs, hdb_r, hdb_w, hcls, hstk]
    have hisZ_f : isZero = false := by rw [hisZ, decide_eq_false hz]
    refine ⟨by simp [hisZ_f], by simp [hisZ_f], ?_, ?_, rfl, rfl,
      by simp [runTrace, hisZ_f, stepBound]⟩
    · intro p hp
      simp only [List.mem_append, List.mem_filter] at hp
      rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩
      · exact hin_c p hp
      · exact hin_b p hp
    · intro p hp
      simp only [List.mem_filter] at hp
      exact hin_o p hp.1

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset a.fork)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  by_cases hzc : subnetCount m a = 0
  · have hisZ : true = decide (subnetCount m a = 0) := (decide_eq_true hzc).symm
    obtain ⟨f, hrun, hcl, hrax, hret, _, hz⟩ :=
      eval_core e m a true hisZ hent hvm hadm hbound
    obtain ⟨_, _, hrp, hwp, hcl1, hstk1, hlen1⟩ :=
      obs_properties e m a true hisZ hent hvm hadm hbound
    have hres : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
      dsimp only [spec]
      rw [result_zero hent.1 hzc, hrax]; simp only [hzc, ↓reduceIte]
    have hunch : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        f.mem.read p = m p := by
      intro p _ _ _; rw [hz hzc]; exact hadm.memory p
    refine ⟨f, runTrace e a.fork true, hrun, hcl, ?_, hret⟩
    exact
      { result := hres
        writes := fun p hp => Or.inl (hwp p hp)
        reads := fun p hp => Or.inl (hrp p hp)
        unchanged := hunch
        rollback := fun _ p hp => absurd hp (by simp [spec])
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ calls e (observe e.cpu ((runTrace e a.fork true).map Prod.snd)) at hc
          rw [hcl1] at hc; cases hc
        stack := by
          change stackUse e (observe e.cpu ((runTrace e a.fork true).map Prod.snd)) ≤
            spec.stackBound .x86_64 m a
          rw [hstk1]; exact Nat.le_refl _
        steps := hlen1
        effects := rfl }
  · have hisZ : false = decide (subnetCount m a = 0) := (decide_eq_false hzc).symm
    obtain ⟨f, hrun, hcl, hrax, hret, hnz, _⟩ :=
      eval_core e m a false hisZ hent hvm hadm hbound
    obtain ⟨_, _, hrp, hwp, hcl1, hstk1, hlen1⟩ :=
      obs_properties e m a false hisZ hent hvm hadm hbound
    have hres : spec.result m a (f.regs.get .rax).toNat f.mem.read := by
      dsimp only [spec]
      rw [result_nonzero hent.1 hzc, hrax]; simp only [hzc, ↓reduceIte]
      exact ⟨trivial, (hnz hzc).1⟩
    have hunch : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p →
        f.mem.read p = m p := by
      intro p hnw _ _
      rw [(hnz hzc).2, writeSize_q_unchanged _ _ _ hent.2.2.2.2.2.2.1 p hnw]
      exact hadm.memory p
    refine ⟨f, runTrace e a.fork false, hrun, hcl, ?_, hret⟩
    exact
      { result := hres
        writes := fun p hp => Or.inl (hwp p hp)
        reads := fun p hp => Or.inl (hrp p hp)
        unchanged := hunch
        rollback := fun _ p hp => absurd hp (by simp [spec])
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by
          change c ∈ calls e (observe e.cpu ((runTrace e a.fork false).map Prod.snd)) at hc
          rw [hcl1] at hc; cases hc
        stack := by
          change stackUse e (observe e.cpu ((runTrace e a.fork false).map Prod.snd)) ≤
            spec.stackBound .x86_64 m a
          rw [hstk1]; exact Nat.le_refl _
        steps := hlen1
        effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨_, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hvm hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem readLE_agree (m₁ m₂ : Lantern.Reference.Memory) (p : Nat) :
    ∀ w, (∀ i, i < w → byteAt m₁ (p + i) = byteAt m₂ (p + i)) →
      readLE m₁ p w = readLE m₂ p w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 : byteAt m₁ p = byteAt m₂ p := by simpa using h 0 (by omega)
    have htail : readLE m₁ (p + 1) w = readLE m₂ (p + 1) w :=
      readLE_agree m₁ m₂ (p + 1) w fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show p + (i + 1) = p + 1 + i by omega] at this
    rw [h0, htail]

private theorem subnetCount_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m₁ a)
    (hagree : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    subnetCount m₁ a = subnetCount m₂ a := by
  have hfc : a.config + configSize ≤ 2 ^ 64 := hent.2.2.2.2.1
  have hoff : subnetCountOffset a.fork + 8 ≤ configSize := by
    rcases hent.1 with h | h <;> rw [h] <;> decide
  have hcnt_fit : a.config + subnetCountOffset a.fork + 8 ≤ 2 ^ 64 := by omega
  have hbyteAt : ∀ i, i < 8 → byteAt m₁ (a.config + subnetCountOffset a.fork + i) =
      byteAt m₂ (a.config + subnetCountOffset a.fork + i) := by
    intro i hi
    unfold byteAt
    congr 1
    apply hagree
    · right
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp [spec]
  exact readLE_agree m₁ m₂ (a.config + subnetCountOffset a.fork) 8 hbyteAt

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂ ⟨⟨_, hadm₁, hbound₁⟩, hvm₁⟩
    ⟨⟨_, hadm₂, hbound₂⟩, hvm₂⟩ hpub hagree ⟨tr₁, hr₁, hc₁, hp₁⟩ ⟨tr₂, hr₂, hc₂, hp₂⟩
  change Contract.Env at e₁ e₂
  have hcnt_eq := subnetCount_eq_of_agree hent₁ hagree
  obtain ⟨f₁', hrun₁, hcl₁, _, _, _, _⟩ := eval_core e₁ m₁ a (decide (subnetCount m₁ a = 0)) rfl hent₁ hvm₁ hadm₁ hbound₁
  obtain ⟨f₂', hrun₂, hcl₂, _, _, _, _⟩ := eval_core e₂ m₂ a (decide (subnetCount m₂ a = 0)) rfl hent₂ hvm₂ hadm₂ hbound₂
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hr₂ hc₂
  have hobs₁ := obs_properties e₁ m₁ a (decide (subnetCount m₁ a = 0)) rfl hent₁ hvm₁ hadm₁ hbound₁
  have hobs₂ := obs_properties e₂ m₂ a (decide (subnetCount m₂ a = 0)) rfl hent₂ hvm₂ hadm₂ hbound₂
  have hisZ : decide (subnetCount m₁ a = 0) = decide (subnetCount m₂ a = 0) := by rw [hcnt_eq]
  have hrsp_eq : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hpub.2.2.2.2.2.1
  have hsb1 : spec.stackBound .x86_64 m₁ a = 8 := rfl
  have hsb2 : spec.stackBound .x86_64 m₂ a = 8 := rfl
  have hstk_eq : ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
    intro p; unfold Contract.stack Contract.stackLow
    rw [hrsp_eq, hbound₁, hbound₂, hsb1, hsb2]
  have hts₁ : e₁.textSize = 35 := by
    obtain ⟨v, hv, _, hfk, him⟩ := hvm₁
    rw [him.1, variantBytes_eq_forkBytes hv a.fork hfk, forkBytes_size]
  have hts₂ : e₂.textSize = 35 := by
    obtain ⟨v, hv, _, hfk, him⟩ := hvm₂
    rw [him.1, variantBytes_eq_forkBytes hv a.fork hfk, forkBytes_size]
  have hcode_eq : ∀ p, Contract.code e₁ p ↔ Contract.code e₂ p := by
    intro p; unfold Contract.code
    rw [hpub.1, hts₁, hts₂]
  have hfilt_eq : ∀ acc : DataAccess,
      ((DataAccess.addresses acc).filter fun p => !(decide (Contract.stack e₁ p)) && !(decide (Contract.code e₁ p))) =
      ((DataAccess.addresses acc).filter fun p => !(decide (Contract.stack e₂ p)) && !(decide (Contract.code e₂ p))) := by
    intro acc
    refine congrArg (fun fn => (DataAccess.addresses acc).filter fn) (funext fun p => ?_)
    have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) :=
      decide_eq_decide.mpr (hstk_eq p)
    have hc : decide (Contract.code e₁ p) = decide (Contract.code e₂ p) :=
      decide_eq_decide.mpr (hcode_eq p)
    rw [hs, hc]
  rw [hp₁, hp₂]
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs₁.1, hobs₂.1, hisZ,
      hfilt_eq ⟨false, addr (a.config + subnetCountOffset a.fork), 8⟩,
      hfilt_eq ⟨false, addr a.blobIndex, 8⟩]
  · rw [hobs₁.2.1, hobs₂.2.1, hisZ, hfilt_eq ⟨true, addr a.out, 8⟩]
  · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]
  · cases h : decide (subnetCount m₁ a = 0)
    · simp [runTrace, h, ← hisZ]
    · simp [runTrace, h, ← hisZ]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, .deneb, 0x20000, 0x30000, 0x40000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.blobIndex)).set .rsi (addr a.config)).set .rdx (addr a.out))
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
      fetch := fetchAt bytes0 (instrAt false) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have him : HasImage e ⟨none, .mainnet, some .deneb, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a,
    ⟨Or.inl rfl, by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
     by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
     by unfold Apart configSize; dsimp [a]; omega⟩,
    ⟨⟨⟨none, .mainnet, some .deneb, 0⟩, by simp [variants], him⟩, ?_, rfl⟩,
    ⟨⟨none, .mainnet, some .deneb, 0⟩, by simp [variants], rfl, rfl, him⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        simp only [argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 35; bv_omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [a, configSize] at h1 h2 <;> omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 35
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar

namespace Lantern.X86_64.lantern_compute_subnet_for_blob_sidecar

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ComputeSubnetForBlobSidecar.Args :=
  Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ComputeSubnetForBlobSidecar.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar.stepBound

theorem equal :
    Lantern.Reference.ComputeSubnetForBlobSidecar.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar.equal

theorem publicTrace :
    Lantern.Reference.ComputeSubnetForBlobSidecar.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ComputeSubnetForBlobSidecar.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_compute_subnet_for_blob_sidecar.nonVacuity

end Lantern.X86_64.lantern_compute_subnet_for_blob_sidecar
