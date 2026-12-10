import LanternReference.GetCurrentStoreEpoch
import LanternModels.X86_64.lantern_get_current_store_epochImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
Formal verification of `lantern_get_current_store_epoch` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across both presets (`mainnet`, `minimal`)
and all 8 forks (`phase0`..`gloas`), covering all 7 guarantee groups of
`ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_get_current_store_epoch

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_current_store_epoch
open Lantern.Reference
open Lantern.Reference.GetCurrentStoreEpoch
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetCurrentStoreEpoch.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 9

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem variantBytes_eq_presetBytes {v : Variant} (hv : v ∈ variants) :
    variantBytes v = presetBytes v.preset := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 35 := by
  cases p <;> decide

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8#64 }), 4⟩
private def i4 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rdi, disp := 0x10#64 }), 4⟩
private def i8 : Instr := ⟨.jcc .b 0x13#64, 2⟩
private def i10 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i12 : Instr := ⟨.muldiv .div .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private def i19 (p : Preset) : Instr :=
  ⟨.shift .shr .q (.reg .rax) (.imm8 (BitVec.ofNat 8 (log2SlotsPerEpoch p))), 4⟩
private def i23 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i26 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i28 : Instr := ⟨.ret, 1⟩
private def i29 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i34 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 10 => some i10
  | 12 => some i12
  | 19 => some (i19 p)
  | 23 => some i23
  | 26 => some i26
  | 28 => some i28
  | 29 => some i29
  | 34 => some i34
  | _  => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := presetBytes v.preset
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt v.preset) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def PresetMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ PresetMatch e a.preset }

private def runTrace (e : Env) (p : Preset) (noUnderflow : Bool) : List (Val × Instr) :=
  if noUnderflow then
    [(e.base, i0), (e.base + 4#64, i4), (e.base + 8#64, i8), (e.base + 10#64, i10),
     (e.base + 12#64, i12), (e.base + 19#64, i19 p), (e.base + 23#64, i23),
     (e.base + 26#64, i26), (e.base + 28#64, i28)]
  else
    [(e.base, i0), (e.base + 4#64, i4), (e.base + 8#64, i8),
     (e.base + 29#64, i29), (e.base + 34#64, i34)]

/-! ## Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi + 8#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi + 8#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_⟩
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i4 (s : Cpu) (hlive : s.ms = none) :
    let d := s.mem.readSize .q (s.regs.get .rdi + 0x10#64)
    let s' := X86.step i4 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < d.toNat) ∧
    s'.regs.get .rax = s.regs.get .rax - d ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i4 s =
      ((s.setFlags (Flags.sub .q (s.getReg .q .rax)
        (s.mem.readSize .q (s.regs.get .rdi + 0x10#64)) s.flags)).setReg .q .rax
        (Value.trunc .q (Flags.subResult .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rdi + 0x10#64))))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i4, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Cpu.setRip_flags, Cpu.setReg_flags, Cpu.setFlags_flags, Flags.sub, Flags.subCF,
      getReg_q, uval_q]
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i8 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 0x13#64) = true) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 0x13#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i8 s = s.setRip (s.rip + 2#64 + 0x13#64) := by
      simp [X86.step, hstop, i8, Op.lockIllegal, Cc.eval, hcf, Cpu.setRipChecked, hcan hcf, Cpu.setRip]
    rw [heq, hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩
  · have heq : X86.step i8 s = s.setRip (s.rip + 2#64) := by
      simp [X86.step, hstop, i8, Op.lockIllegal, Cc.eval, hcf, Cpu.setRip]
    rw [heq, ite_eq_right hcf]
    exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i10 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rdx = 0#64 ∧
    (∀ g, g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))
        s.undefBit.1 s.flags)).setReg .d .rdx
        (Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i10, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rdx ^^^ s.getReg .d .rdx) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rdx g hg.symm]

private theorem step_i12 (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64)
    (hdnz : s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64) ≠ 0#64) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64
      ((s.regs.get .rax).toNat / (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  let d := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 }) = d := by
    simp [Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, d]
  have hdnz_nat : d.toNat ≠ 0 := by
    intro h0
    apply hdnz
    apply BitVec.eq_of_toNat_eq
    simpa [d] using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % d.toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / d.toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat d.toNat
      omega
    simp [hdnz_nat, hge]
  have heq : X86.step i12 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 7#64)) := by
    simp [X86.step, hstop, i12, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx .rax _ (by decide), setReg_q_same]; rfl
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem shiftCount_nonzero (p : Preset) :
    Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) ≠ 0 := by
  cases p <;> decide

private theorem shiftCount_eq (p : Preset) :
    Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p := by
  cases p <;> decide

private theorem step_i19 (p : Preset) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step (i19 p) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax >>> log2SlotsPerEpoch p ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hL : X86.Live s := by simp [X86.Live, hlive]
  have hs := X86.step_shift_reg_nonzero (len := 4) .shr .q .rax
    (BitVec.ofNat 8 (log2SlotsPerEpoch p)) hL (shiftCount_nonzero p)
  change X86.step (i19 p) s = _ at hs
  rw [hs]
  have hsc : Flags.shiftCount .q (BitVec.ofNat 8 (log2SlotsPerEpoch p)) = log2SlotsPerEpoch p :=
    shiftCount_eq p
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only
    rw [regs_set_same]
    simp [Value.writeView, getReg_q, hsc]
  · intro g hg
    dsimp only
    rw [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i23 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i23 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i23 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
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
  have heq : X86.step i29 s = (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i29, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d 4#64 = 4#64 := rfl
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]
    decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_⟩
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem mem_writeSize_preserves_loaded (bs : ByteArray) (hbs : bs.size = 35)
    (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8) (hloaded : bytesLoaded bs base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bs.size)) :
    bytesLoaded bs base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    exact k.isLt

/-! ## Execution & Guarantees -/

private theorem exec_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (noUnderflow : Bool)
    (hbranch : if noUnderflow = true then genesisTimeMs m a ≤ timeMs m a else timeMs m a < genesisTimeMs m a)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : PresetMatch e a.preset) :
    let ep := ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) >>> log2SlotsPerEpoch a.preset
    ∃ f, Run e.fetch e.cpu (runTrace e a.preset noUnderflow) f ∧
      closes 0 (runTrace e a.preset noUnderflow) = true ∧
      (project e f (runTrace e a.preset noUnderflow)).status =
        (if noUnderflow = true then Status.OK else Status.INVALID_OVERFLOW) ∧
      Returned e f ∧
      (noUnderflow = true → HoldsU64 f.mem.read a.out ep ∧
        ∀ p, ¬Within a.out 8 p → f.mem.read p = m p) ∧
      (noUnderflow = false → ∀ p, f.mem.read p = m p) := by
  intro ep
  obtain ⟨_, hstore_fit, _, hout_fit, hapart, hdur_nz⟩ := hent
  obtain ⟨v, _, hvp, htext, hentry, hfetch, hload_eq, _⟩ := hfmatch
  have hbs_size : (presetBytes v.preset).size = 35 := presetBytes_size v.preset
  have htext35 : e.textSize = 35 := by rw [htext, hbs_size]
  have hload : bytesLoaded (presetBytes v.preset) e.base e.cpu.mem := by
    rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 := hadm.memory
  have hdf := hadm.direction
  have hretcan := hadm.returnCanonical
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by
    have hpc := hadm.pc; rw [hentry] at hpc; simpa using hpc
  have hfit_store_nat : a.store + 2224 ≤ 2 ^ 64 := hstore_fit
  have hfit_time : Fits (a.store + STORE_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_TIME_MS_OFFSET; omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_GENESIS_TIME_MS_OFFSET; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET; omega
  have hea_time : addr a.store + 8#64 = addr (a.store + STORE_TIME_MS_OFFSET) :=
    addr_add_nat a.store 8 (by unfold Fits at hfit_time; omega)
  have hea_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) :=
    addr_add_nat a.store 16 (by unfold Fits at hfit_gen; omega)
  have hea_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) :=
    addr_add_nat a.store 416 (by unfold Fits at hfit_dur; omega)
  have htime_val : e.cpu.mem.readSize .q (addr a.store + 8#64) = BitVec.ofNat 64 (timeMs m a) := by
    rw [hea_time]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_time
  have hgen_val : e.cpu.mem.readSize .q (addr a.store + 0x10#64) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hea_gen]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_gen
  have hdur_val : e.cpu.mem.readSize .q (addr a.store + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m a) := by
    rw [hea_dur]; exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_dur
  -- Step 0: i0
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 0 i0 (by rw [← hvp]; exact hload) (by simpa using hrip0) (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1_rip0, hrip0]
  have hs1_load : bytesLoaded (presetBytes v.preset) e.base s1.mem := hs1_mem ▸ hload
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hs1_regs g hg'
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs1_rax0, hrdi, htime_val]
  -- Step 1: i4
  have hf4 : e.fetch s1 = some i4 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 4 i4 (by rw [← hvp]; exact hs1_load) hs1_rip (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  have hst2 := step_i4 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_cf0, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 8#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_load : bytesLoaded (presetBytes v.preset) e.base s2.mem := hs2_mem ▸ hs1_load
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  have hs2_gen : s1.mem.readSize .q (s1.regs.get .rdi + 0x10#64) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs1_mem, hs1_rdi, hgen_val]
  have hs2_cf : s2.flags.cf = decide (timeMs m a < genesisTimeMs m a) := by
    rw [hs2_cf0, hs1_rax, hs2_gen, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (timeMs_lt m a), Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_rax0, hs1_rax, hs2_gen]
  -- Step 2: i8 (jb +0x13)
  have hf8 : e.fetch s2 = some i8 := by
    rw [hfetch, hvp]
    exact fetchAt_of_loaded _ _ _ _ 8 i8 (by rw [← hvp]; exact hs2_load) hs2_rip (by simp [instrAt])
      (by rw [presetBytes_size]; decide)
  have hcan29 : s2.flags.cf = true → canonical (s2.rip + 2#64 + 0x13#64) = true := by
    intro _
    have h29 : s2.rip + 2#64 + 0x13#64 = e.base + BitVec.ofNat 64 29 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h29]
    exact bytesLoaded_canonical_at hs2_load 29 (by rw [hbs_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hst3 := step_i8 s2 hs2_live hcan29
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  cases noUnderflow
  · -- Underflow path: timeMs < genesisTimeMs
    have hlt : timeMs m a < genesisTimeMs m a := by simpa using hbranch
    have hcf_true : s2.flags.cf = true := by rw [hs2_cf]; exact decide_eq_true hlt
    have hs3_rip : s3.rip = e.base + 29#64 := by
      rw [hs3_rip0, hcf_true, ite_eq_left rfl, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_load : bytesLoaded (presetBytes v.preset) e.base s3.mem := hs3_mem ▸ hs2_load
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
    have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs3_regs, hs2_cs g hg]
    have hf29 : e.fetch s3 = some i29 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 29 i29 (by rw [← hvp]; exact hs3_load) hs3_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i29 s3 := ⟨_, rfl⟩
    have hst4 := step_i29 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 34#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_load : bytesLoaded (presetBytes v.preset) e.base s4.mem := hs4_mem ▸ hs3_load
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hf34 : e.fetch s4 = some i34 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 34 i34 (by rw [← hvp]; exact hs4_load) hs4_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    have hs4_can : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_rsp, hs4_mem, hs3_mem, hs2_mem, hs1_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i34 s4 := ⟨_, rfl⟩
    have hstf := step_ret s4 hs4_live hs4_can
    dsimp only [i34] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i29), (s4.rip, i34)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf4
          (hs2_eq ▸ .step hs2_live hf8
            (hs3_eq ▸ .step hs3_live hf29
              (hs4_eq ▸ .step hs4_live hf34 (hf_eq ▸ .nil f)))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i29), (s4.rip, i34)] =
        runTrace e a.preset false := by
      unfold runTrace
      rw [ite_eq_right (by decide), hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i4, i8, i29, i34]
    · simp only [project, Bool.false_eq_true, ↓reduceIte, Status.INVALID_OVERFLOW]
      rw [hf_regs .rax (by decide), hs4_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs4_rsp, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
      · rw [hf_rsp_val, hs4_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs4_cs g hg]
      · rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro habs; cases habs
    · intro _ p
      rw [hf_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem, hmem0]
  · -- Success path: genesisTimeMs ≤ timeMs
    have hle : genesisTimeMs m a ≤ timeMs m a := by simpa using hbranch
    have hcf_false : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hs3_rip : s3.rip = e.base + 10#64 := by
      rw [hs3_rip0, hcf_false, ite_eq_right (by decide), hs2_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hs3_load : bytesLoaded (presetBytes v.preset) e.base s3.mem := hs3_mem ▸ hs2_load
    have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
    have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
    have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs3_regs, hs2_cs g hg]
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs3_regs, hs2_rax]
    -- Step 3: i10 (xor edx, edx)
    have hf10 : e.fetch s3 = some i10 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 10 i10 (by rw [← hvp]; exact hs3_load) hs3_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i10 s3 := ⟨_, rfl⟩
    have hst4 := step_i10 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem, hs4_rip0, hs4_df, hs4_rdx, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 12#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_load : bytesLoaded (presetBytes v.preset) e.base s4.mem := hs4_mem ▸ hs3_load
    have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by rw [hs4_regs .rsi (by decide), hs3_rsi]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_regs .rax (by decide), hs3_rax]
    -- Step 4: i12 (divq [rdi + 0x1a0])
    have hf12 : e.fetch s4 = some i12 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 12 i12 (by rw [← hvp]; exact hs4_load) hs4_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    have hs4_dur : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs4_rdi, hdur_val]
    have hs4_dur_nz : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
      rw [hs4_dur]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a), BitVec.toNat_zero] at this
      omega
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hst5 := step_i12 s4 hs4_live hs4_rdx hs4_dur_nz
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem, hs5_rip0, hs5_df, hs5_rax0, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 19#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_load : bytesLoaded (presetBytes v.preset) e.base s5.mem := hs5_mem ▸ hs4_load
    have hs5_rsi : s5.regs.get .rsi = addr a.out := by rw [hs5_regs .rsi (by decide) (by decide), hs4_rsi]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide) (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg1 : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg1 hg2, hs4_cs g hg]
    have hs4_rax_toNat : (s4.regs.get .rax).toNat = timeMs m a - genesisTimeMs m a := by
      rw [hs4_rax]
      have h1 : (BitVec.ofNat 64 (timeMs m a)).toNat = timeMs m a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (timeMs_lt m a)]
      have h2 : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (genesisTimeMs_lt m a)]
      have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 (timeMs m a) := by
        rw [BitVec.le_def, h1, h2]; exact hle
      rw [BitVec.toNat_sub_of_le hle_bv, h1, h2]
    have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs5_rax0, hs4_rax_toNat, hs4_dur, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a)]
    -- Step 5: i19 (shr rax, log2SlotsPerEpoch)
    have hf19 : e.fetch s5 = some (i19 a.preset) := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 19 (i19 a.preset) (by rw [← hvp]; exact hs5_load) hs5_rip
        (by simp [instrAt]) (by rw [presetBytes_size]; simp [i19])
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step (i19 a.preset) s5 := ⟨_, rfl⟩
    have hst6 := step_i19 a.preset s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem, hs6_rip0, hs6_df, hs6_rax0, hs6_regs⟩ := hst6
    have hs6_rip : s6.rip = e.base + 23#64 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_load : bytesLoaded (presetBytes v.preset) e.base s6.mem := hs6_mem ▸ hs5_load
    have hs6_rsi : s6.regs.get .rsi = addr a.out := by rw [hs6_regs .rsi (by decide), hs5_rsi]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6_regs g hg', hs5_cs g hg]
    have hs6_rax : s6.regs.get .rax = BitVec.ofNat 64 ep := by
      rw [hs6_rax0, hs5_rax]
      apply BitVec.eq_of_toNat_eq
      have hdiv_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
        have ht := timeMs_lt m a
        have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
        omega
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (epochVal_lt m a)]
    -- Step 6: i23 (mov [rsi], rax)
    have hf23 : e.fetch s6 = some i23 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 23 i23 (by rw [← hvp]; exact hs6_load) hs6_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i23 s6 := ⟨_, rfl⟩
    have hst7 := step_i23 s6 hs6_live
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, hs7_mem0, hs7_rip0, hs7_df, hs7_regs⟩ := hst7
    have hs7_rip : s7.rip = e.base + 26#64 := by
      rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 ep) := by
      rw [hs7_mem0, hs6_rsi, hs6_rax, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
    have hs7_load : bytesLoaded (presetBytes v.preset) e.base s7.mem := by
      rw [hs7_mem]
      exact mem_writeSize_preserves_loaded _ hbs_size e.base e.cpu.mem a.out _ hout_fit hload
        (fun q hq hcd => hadm.dataApart q hq (by unfold code; rw [htext35]; rw [hbs_size] at hcd; exact hcd))
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs, hs6_rsp]
    have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs7_regs, hs6_cs g hg]
    -- Step 7: i26 (xor eax, eax)
    have hf26 : e.fetch s7 = some i26 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 26 i26 (by rw [← hvp]; exact hs7_load) hs7_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i26 s7 := ⟨_, rfl⟩
    have hst8 := step_i26 s7 hs7_live
    rw [← hs8_eq] at hst8
    obtain ⟨hs8_live, hs8_mem, hs8_rip0, hs8_df, hs8_rax, hs8_regs⟩ := hst8
    have hs8_rip : s8.rip = e.base + 28#64 := by
      rw [hs8_rip0, hs7_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs8_load : bytesLoaded (presetBytes v.preset) e.base s8.mem := hs8_mem ▸ hs7_load
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs7_rsp]
    have hs8_cs : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs8_regs g hg', hs7_cs g hg]
    -- Step 8: i28 (ret)
    have hf28 : e.fetch s8 = some i28 := by
      rw [hfetch, hvp]
      exact fetchAt_of_loaded _ _ _ _ 28 i28 (by rw [← hvp]; exact hs8_load) hs8_rip (by simp [instrAt])
        (by rw [presetBytes_size]; decide)
    have hret_mem : s8.mem.readSize .q (s8.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs8_rsp, hs8_mem, hs7_mem]
      have hnw : ∀ j, j < 8 → ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro j hj hw
        have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
          unfold stack stackLow
          rw [hbound]
          change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
          rw [BitVec.add_sub_cancel, BitVec.add_comm (e.cpu.regs.get .rsp),
            BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
          exact hj
        exact (hadm.stackApart _ hst).2.2 hw
      unfold Mem.readSize Size.bytes
      have hfn : ∀ (k : Nat) (p : Val), (∀ j, j < k → ¬Within a.out 8 (p + BitVec.ofNat 64 j)) →
          (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 ep)).readN p k =
          e.cpu.mem.readN p k := by
        intro k
        induction k with
        | zero => intro p _; rfl
        | succ k ih =>
          intro p hp
          unfold Mem.readN
          have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
          have hread0 := writeSize_q_unchanged e.cpu.mem a.out (BitVec.ofNat 64 ep) hout_fit p h0
          have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
            intro j hj
            have := hp (j + 1) (by omega)
            have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
            rwa [← heq]
          rw [hread0, ih (p + 1) hk]
      exact hfn 8 (e.cpu.regs.get .rsp) hnw
    have hs8_can : canonical (s8.mem.readSize .q (s8.regs.get .rsp)) = true := by
      rw [hret_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i28 s8 := ⟨_, rfl⟩
    have hstf := step_ret s8 hs8_live hs8_can
    dsimp only [i28] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i10), (s4.rip, i12),
         (s5.rip, i19 a.preset), (s6.rip, i23), (s7.rip, i26), (s8.rip, i28)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf4
          (hs2_eq ▸ .step hs2_live hf8
            (hs3_eq ▸ .step hs3_live hf10
              (hs4_eq ▸ .step hs4_live hf12
                (hs5_eq ▸ .step hs5_live hf19
                  (hs6_eq ▸ .step hs6_live hf23
                    (hs7_eq ▸ .step hs7_live hf26
                      (hs8_eq ▸ .step hs8_live hf28 (hf_eq ▸ .nil f)))))))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i10), (s4.rip, i12),
        (s5.rip, i19 a.preset), (s6.rip, i23), (s7.rip, i26), (s8.rip, i28)] =
        runTrace e a.preset true := by
      unfold runTrace
      rw [ite_eq_left rfl, hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip, hs8_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i4, i8, i10, i12, i19, i23, i26, i28]
    · simp only [project, ↓reduceIte, Status.OK]
      rw [hf_regs .rax (by decide), hs8_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hret_mem]
      · rw [hf_rsp_val, hs8_rsp]; rfl
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs8_cs g hg]
      · rw [hf_df, hs8_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro _
      refine ⟨⟨epochVal_lt m a, ?_⟩, ?_⟩
      · rw [hf_mem, hs8_mem, hs7_mem]
        change readLE (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 ep) 8).read a.out 8 = ep
        rw [readLE_write8 e.cpu.mem a.out (BitVec.ofNat 64 ep) hout_fit,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (epochVal_lt m a)]
      · intro p hnw
        rw [hf_mem, hs8_mem, hs7_mem, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0]
    · intro hneg; cases hneg

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (noUnderflow : Bool)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : PresetMatch e a.preset) :
    let obs := observe e.cpu ((runTrace e a.preset noUnderflow).map Prod.snd)
    dataBytes e false obs =
      (if noUnderflow = true then
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))
       else
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs =
      (if noUnderflow = true then
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)))
       else []) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e a.preset noUnderflow).length ≤ stepBound m a := by
  obtain ⟨_, hstore_fit, _, hout_fit, _, hdur_nz⟩ := hent
  obtain ⟨v, _, _, htext, hentry, _, hload_eq, _⟩ := hfmatch
  have hbs_size : (presetBytes v.preset).size = 35 := presetBytes_size v.preset
  have hload : bytesLoaded (presetBytes v.preset) e.base e.cpu.mem := by
    rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 := hadm.memory
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by
    have hpc := hadm.pc; rw [hentry] at hpc; simpa using hpc
  have hfit_store_nat : a.store + 2224 ≤ 2 ^ 64 := hstore_fit
  have hfit_time : Fits (a.store + STORE_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_TIME_MS_OFFSET; omega
  have hfit_gen : Fits (a.store + STORE_GENESIS_TIME_MS_OFFSET) 8 := by
    unfold Fits STORE_GENESIS_TIME_MS_OFFSET; omega
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET; omega
  have hea_time : addr a.store + 8#64 = addr (a.store + STORE_TIME_MS_OFFSET) :=
    addr_add_nat a.store 8 (by unfold Fits at hfit_time; omega)
  have hea_gen : addr a.store + 0x10#64 = addr (a.store + STORE_GENESIS_TIME_MS_OFFSET) :=
    addr_add_nat a.store 16 (by unfold Fits at hfit_gen; omega)
  have hea_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS_OFFSET) :=
    addr_add_nat a.store 416 (by unfold Fits at hfit_dur; omega)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, _, _, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1_rip0, hrip0]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := hs1_regs .rsp (by decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  have hst2 := step_i4 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, _, _, _, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 8#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hcan29 : s2.flags.cf = true → canonical (s2.rip + 2#64 + 0x13#64) = true := by
    intro _
    have h29 : s2.rip + 2#64 + 0x13#64 = e.base + BitVec.ofNat 64 29 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h29]
    exact bytesLoaded_canonical_at (hs2_mem ▸ hs1_mem ▸ hload) 29 (by rw [hbs_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hst3 := step_i8 s2 hs2_live hcan29
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, _, _, hs3_regs⟩ := hst3
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have hbound_ge : 8 ≤ e.bound := by rw [hbound, hsb]; decide
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound, hsb]; decide
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hacc0 : accessOf i0 e.cpu =
      [⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi, hea_time]
  have hacc4 : accessOf i4 s1 =
      [⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩] := by
    simp [accessOf, dataAccesses, i4, operandAccess, Ea.addr, Ea.offset, hs1_rdi, hea_gen]
  have hacc8 : accessOf i8 s2 = [] := by
    simp [accessOf, dataAccesses, i8]
  have hread_time_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_time; omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_time; omega)]
    unfold STORE_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hread_gen_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_gen; omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_gen; omega)]
    unfold STORE_GENESIS_TIME_MS_OFFSET STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; omega
  have hread_dur_mem : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩,
      spec.readable m a p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [addr_add_nat _ j (by unfold Fits at hfit_dur; omega)]
    dsimp only [spec, GetCurrentStoreEpoch.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_dur; omega)]
    unfold STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET
      STORE_FIXED CONFIG_SIZE; omega
  cases noUnderflow
  · -- Underflow path (5 steps)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i29 s3 := ⟨_, rfl⟩
    have hst4 := step_i29 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, _, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hacc29 : accessOf i29 s3 = [] := by simp [accessOf, dataAccesses, i29, operandAccess]
    have hacc34 : accessOf i34 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i34, hs4_rsp]
    have hret_filt := ret_accesses_filtered e s4 i34 rfl hbound_ge hbound_lt hs4_rsp
    have hmap : (runTrace e a.preset false).map Prod.snd = [i0, i4, i8, i29, i34] := rfl
    have hobs : observe e.cpu [i0, i4, i8, i29, i34] =
        [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i29), (s4, i34)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i29), (s4, i34)] =
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      have hsp := hret_filt.1
      rw [hacc34] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc4, hacc8, hacc29, hacc34]
      simp [hsp, List.filter_append]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i29), (s4, i34)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc4, hacc8, hacc29, hacc34]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq, ?_, ?_, ?_, ?_, by simp [runTrace, stepBound]⟩
    · intro p hp
      rw [hread_eq, List.mem_filter] at hp
      rcases List.mem_append.mp hp.1 with h | h
      · exact hread_time_mem p h
      · exact hread_gen_mem p h
    · intro p hp; rw [hwrite_eq] at hp; simp at hp
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
      · simp
  · -- Success path (9 steps)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i10 s3 := ⟨_, rfl⟩
    have hst4 := step_i10 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem, _, _, hs4_rdx, hs4_regs⟩ := hst4
    have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by rw [hs4_regs .rsi (by decide), hs3_rsi]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_dur : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) = BitVec.ofNat 64 (slotDurationMs m a) := by
      rw [hs4_mem, hs3_mem, hs2_mem, hs1_mem, hs4_rdi, hea_dur]
      exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hmem0 hfit_dur
    have hs4_dur_nz : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
      rw [hs4_dur]
      intro h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slotDurationMs_lt m a), BitVec.toNat_zero] at this
      omega
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hst5 := step_i12 s4 hs4_live hs4_rdx hs4_dur_nz
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, _, _, _, _, hs5_regs⟩ := hst5
    have hs5_rsi : s5.regs.get .rsi = addr a.out := by rw [hs5_regs .rsi (by decide) (by decide), hs4_rsi]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide) (by decide), hs4_rsp]
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step (i19 a.preset) s5 := ⟨_, rfl⟩
    have hst6 := step_i19 a.preset s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, _, _, _, _, hs6_regs⟩ := hst6
    have hs6_rsi : s6.regs.get .rsi = addr a.out := by rw [hs6_regs .rsi (by decide), hs5_rsi]
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs .rsp (by decide), hs5_rsp]
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i23 s6 := ⟨_, rfl⟩
    have hst7 := step_i23 s6 hs6_live
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, _, _, _, hs7_regs⟩ := hst7
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs, hs6_rsp]
    obtain ⟨s8, hs8_eq⟩ : ∃ s8 : Cpu, s8 = X86.step i26 s7 := ⟨_, rfl⟩
    have hst8 := step_i26 s7 hs7_live
    rw [← hs8_eq] at hst8
    obtain ⟨hs8_live, _, _, _, _, hs8_regs⟩ := hst8
    have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs8_regs .rsp (by decide), hs7_rsp]
    have hacc10 : accessOf i10 s3 = [] := by simp [accessOf, dataAccesses, i10, operandAccess]
    have hacc12 : accessOf i12 s4 =
        [⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩] := by
      simp [accessOf, dataAccesses, i12, operandAccess, Ea.addr, Ea.offset, hs4_rdi, hea_dur]
    have hacc19 : accessOf (i19 a.preset) s5 = [] := by
      simp [accessOf, dataAccesses, i19, operandAccess]
    have hacc23 : accessOf i23 s6 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, i23, operandAccess, Ea.addr, Ea.offset, hs6_rsi]
    have hacc26 : accessOf i26 s7 = [] := by simp [accessOf, dataAccesses, i26, operandAccess]
    have hacc28 : accessOf i28 s8 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i28, hs8_rsp]
    have hret_filt := ret_accesses_filtered e s8 i28 rfl hbound_ge hbound_lt hs8_rsp
    have hmap : (runTrace e a.preset true).map Prod.snd =
        [i0, i4, i8, i10, i12, i19 a.preset, i23, i26, i28] := rfl
    have hobs : observe e.cpu [i0, i4, i8, i10, i12, i19 a.preset, i23, i26, i28] =
        [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i10), (s4, i12),
         (s5, i19 a.preset), (s6, i23), (s7, i26), (s8, i28)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq, hs8_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i10), (s4, i12),
        (s5, i19 a.preset), (s6, i23), (s7, i26), (s8, i28)] =
        ((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS_OFFSET), 8⟩) ++
         (DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS_OFFSET), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      have hsp := hret_filt.1
      rw [hacc28] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc4, hacc8, hacc10, hacc12, hacc19, hacc23, hacc26, hacc28]
      simp [hsp, List.filter_append, List.append_assoc]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i10), (s4, i12),
        (s5, i19 a.preset), (s6, i23), (s7, i26), (s8, i28)] =
        (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc4, hacc8, hacc10, hacc12, hacc19, hacc23, hacc26, hacc28]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq, ?_, ?_, ?_, ?_, by simp [runTrace, stepBound]⟩
    · intro p hp
      rw [hread_eq, List.mem_filter] at hp
      rcases List.mem_append.mp hp.1 with h | h
      · rcases List.mem_append.mp h with h1 | h2
        · exact hread_time_mem p h1
        · exact hread_gen_mem p h2
      · exact hread_dur_mem p h
    · intro p hp
      rw [hwrite_eq, List.mem_filter] at hp
      simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp.1
      exact within_of_add hout_fit hj
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · dsimp only; rw [hs5_rsp]; exact h8
        · dsimp only; rw [hs6_rsp]; exact h8
        · dsimp only; rw [hs7_rsp]; exact h8
        · dsimp only; rw [hs8_rsp]; exact h8
      · simp

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hfmatch : PresetMatch e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  have hdur_nz := hent.2.2.2.2.2
  by_cases hle : genesisTimeMs m a ≤ timeMs m a
  · obtain ⟨f, hrun, hcl, hstat, hret, hmem_ok, _⟩ :=
      exec_fn e m a true hle hent hfix hadm hbound hfmatch
    obtain ⟨hhold, hunch⟩ := hmem_ok rfl
    have hobs := obs_properties e m a true hent hfix hadm hbound hfmatch
    refine ⟨f, runTrace e a.preset true, hrun, hcl, ?_, hret⟩
    refine
      { result := by
          dsimp only [spec, GetCurrentStoreEpoch.spec]
          rw [hstat, result_ok hle hdur_nz]
          exact ⟨rfl, hhold⟩
        writes := fun p hp => Or.inl (hobs.2.2.2.1 p hp)
        reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
        unchanged := fun p hnw _ _ => hunch p hnw
        rollback := fun hnz => by simp at hnz; exact absurd hstat hnz
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hobs.2.2.2.2.1] at hc; cases hc
        stack := by
          dsimp only [project, spec, GetCurrentStoreEpoch.spec, stackBytes]; rw [hobs.2.2.2.2.2.1]; decide
        steps := by
          dsimp only [project]; exact hobs.2.2.2.2.2.2
        effects := rfl }
  · have hlt : timeMs m a < genesisTimeMs m a := by omega
    obtain ⟨f, hrun, hcl, hstat, hret, _, hmem_fail⟩ :=
      exec_fn e m a false hlt hent hfix hadm hbound hfmatch
    have hunch := hmem_fail rfl
    have hobs := obs_properties e m a false hent hfix hadm hbound hfmatch
    refine ⟨f, runTrace e a.preset false, hrun, hcl, ?_, hret⟩
    refine
      { result := by
          dsimp only [spec, GetCurrentStoreEpoch.spec]
          rw [hstat, result_underflow hlt]
          rfl
        writes := fun p hp => Or.inl (hobs.2.2.2.1 p hp)
        reads := fun p hp => Or.inl (hobs.2.2.1 p hp)
        unchanged := fun p _ _ _ => hunch p
        rollback := fun _ p hs => False.elim hs
        noFailedEffects := fun _ => rfl
        calls := fun c hc => by dsimp only [project] at hc; rw [hobs.2.2.2.2.1] at hc; cases hc
        stack := by
          dsimp only [project, spec, GetCurrentStoreEpoch.spec, stackBytes]; rw [hobs.2.2.2.2.2.1]; decide
        steps := by
          dsimp only [project]; exact hobs.2.2.2.2.2.2
        effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hfmatch⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound hfmatch
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_store_eq (m₁ m₂ : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off + 8 ≤ STORE_FIXED) (hfit : Fits a.store STORE_FIXED)
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hfit_off : Fits (a.store + off) 8 := by unfold Fits at hfit ⊢; omega
  have hbyte : ∀ j < 8, m₁ (addr (a.store + off + j)) = m₂ (addr (a.store + off + j)) := by
    intro j hj
    apply hpub
    · change Within a.store STORE_FIXED (addr (a.store + off + j))
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit_off; omega)]
      omega
    · exact id
  simp only [u64At, readLE, byteAt]
  have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
  have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
  have h4 := hbyte 4 (by omega); have h5 := hbyte 5 (by omega)
  have h6 := hbyte 6 (by omega); have h7 := hbyte 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0]
  rw [show a.store + off + 1 = a.store + off + 1 from rfl, h1]
  rw [show a.store + off + 1 + 1 = a.store + off + 2 from rfl, h2]
  rw [show a.store + off + 2 + 1 = a.store + off + 3 from rfl, h3]
  rw [show a.store + off + 3 + 1 = a.store + off + 4 from rfl, h4]
  rw [show a.store + off + 4 + 1 = a.store + off + 5 from rfl, h5]
  rw [show a.store + off + 5 + 1 = a.store + off + 6 from rfl, h6]
  rw [show a.store + off + 6 + 1 = a.store + off + 7 from rfl, h7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨⟨hfix₁, hadm₁, hbound₁⟩, hfmatch₁⟩ ⟨⟨hfix₂, hadm₂, hbound₂⟩, hfmatch₂⟩
    hsame hpub ⟨tr₁, hrun₁, hcl₁, htr₁⟩ ⟨tr₂, hrun₂, hcl₂, htr₂⟩
  change Env at e₁ e₂
  obtain ⟨hbase_eq, htext_eq, _, hbound_eq, _, hrsp_eq, _, _⟩ := hsame
  have hfilt_eq : (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    funext p
    have hstk : decide (stack e₁ p) = decide (stack e₂ p) :=
      decide_eq_decide.mpr (by simp [stack, stackLow, hrsp_eq, hbound_eq])
    have hcd : decide (code e₁ p) = decide (code e₂ p) :=
      decide_eq_decide.mpr (by simp [code, hbase_eq, htext_eq])
    rw [hstk, hcd]
  have htime_eq : timeMs m₁ a = timeMs m₂ a :=
    u64At_store_eq m₁ m₂ a STORE_TIME_MS_OFFSET (by decide) hent₁.2.1 hpub
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a :=
    u64At_store_eq m₁ m₂ a STORE_GENESIS_TIME_MS_OFFSET (by decide) hent₁.2.1 hpub
  by_cases hle₁ : genesisTimeMs m₁ a ≤ timeMs m₁ a
  · have hle₂ : genesisTimeMs m₂ a ≤ timeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hle₁
    obtain ⟨f₁', hrun₁', hcl₁', _, _, _, _⟩ := exec_fn e₁ m₁ a true hle₁ hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    obtain ⟨f₂', hrun₂', hcl₂', _, _, _, _⟩ := exec_fn e₂ m₂ a true hle₂ hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a true hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    have hobs₂ := obs_properties e₂ m₂ a true hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]
  · have hlt₁ : timeMs m₁ a < genesisTimeMs m₁ a := by omega
    have hlt₂ : timeMs m₂ a < genesisTimeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hlt₁
    obtain ⟨f₁', hrun₁', hcl₁', _, _, _, _⟩ := exec_fn e₁ m₁ a false hlt₁ hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    obtain ⟨f₂', hrun₂', hcl₂', _, _, _, _⟩ := exec_fn e₂ m₂ a false hlt₂ hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a false hent₁ hfix₁ hadm₁ hbound₁ hfmatch₁
    have hobs₂ := obs_properties e₂ m₂ a false hent₂ hfix₂ hadm₂ hbound₂ hfmatch₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]
      rfl
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, 0x20000, 0x30000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let codeMem : Mem := mkCodeMem base bytes0
  let mem : Mem := codeMem.writeSize .q (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 12000#64
  let regs : Regs :=
    (((({} : Regs).set .rsp rsp).set .rdi (addr a.store)).set .rsi (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun p => (p - base).toNat < bytes0.size ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.readable mem.read a p ∨ spec.writable mem.read a p
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨
        spec.writable mem.read a p
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 (instrAt .mainnet) base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .mainnet, some .phase0, 0⟩ ∈ variants := by simp [variants]
  have him : HasImage e ⟨none, .mainnet, some .phase0, 0⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hcodeLoad : bytesLoaded bytes0 base codeMem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hfit_dur : Fits (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8 := by
    unfold Fits STORE_SLOT_DURATION_MS_OFFSET STORE_CONFIG_OFFSET CONFIG_SLOT_DURATION_MS_OFFSET a
    decide
  have hload : bytesLoaded bytes0 base mem := by
    apply mem_writeSize_preserves_loaded bytes0 (by decide) base codeMem
      (a.store + STORE_SLOT_DURATION_MS_OFFSET) 12000#64 hfit_dur hcodeLoad
    intro q hq hc
    change 0x20000 + 416 ≤ q.toNat ∧ q.toNat < 0x20000 + 416 + 8 at hq
    change (q - 0x1000#64).toNat < 35 at hc
    have hge : (0x1000#64 : Val) ≤ q := by
      simp only [BitVec.le_def]; change 0x1000 ≤ q.toNat; omega
    rw [BitVec.toNat_sub_of_le hge, show (0x1000#64 : Val).toNat = 0x1000 from rfl] at hc
    omega
  have hdur_nz : 0 < slotDurationMs mem.read a := by
    unfold slotDurationMs u64At
    change 0 < readLE (codeMem.writeN (addr (a.store + STORE_SLOT_DURATION_MS_OFFSET)) 12000#64 8).read
      (a.store + STORE_SLOT_DURATION_MS_OFFSET) 8
    rw [readLE_write8 codeMem _ 12000#64 hfit_dur]
    decide
  refine ⟨e, mem.read, a, ⟨by decide,
    by unfold Fits STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; decide,
    by decide, by unfold Fits; decide,
    by unfold Apart STORE_FIXED STORE_CONFIG_OFFSET CONFIG_SIZE; simp only [a]; omega,
    hdur_nz⟩,
    ⟨⟨⟨_, hv, him⟩, ?_, rfl⟩, ⟨_, hv, rfl, him⟩⟩⟩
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
        change (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : rsp + 8 - BitVec.ofNat 64 8 = 0x10008#64 := by decide
        rw [hsp, BitVec.toNat_sub, show (0x10008#64).toNat = 0x10008 from rfl] at hp
        have hp_nat : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          have plt := p.isLt; omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬(p - 0x1000#64).toNat < 35; bv_omega
        · rintro ⟨h1, h2⟩; dsimp only [a, STORE_FIXED, STORE_CONFIG_OFFSET, CONFIG_SIZE] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 35
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.X86_64.lantern_get_current_store_epoch
