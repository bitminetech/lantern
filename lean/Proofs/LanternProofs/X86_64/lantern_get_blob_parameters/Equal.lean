import X86.Theorems
import LanternReference.GetBlobParameters
import LanternModels.X86_64.lantern_get_blob_parametersImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_get_blob_parameters` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0), across `fulu..gloas` forks,
both presets (`mainnet`, `minimal`), and all 3 OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_get_blob_parameters

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_blob_parameters
open Lantern.Reference
open Lantern.Reference.GetBlobParameters
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev Args := Lantern.Reference.GetBlobParameters.Args
abbrev spec := Lantern.Reference.GetBlobParameters.spec
abbrev argsList := Lantern.Reference.GetBlobParameters.argsList

/-- Worst-case instruction count: 2 entry + 32 * 8 loop iterations + 2 final test/je + 6 fallback = 266. -/
def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 266

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 0x190#64 }), 7⟩
private def i10 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i13 : Instr := ⟨.jcc .e 0x29#64, 2⟩
private def i15 : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def i18 : Instr := ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩
private def i21 : Instr := ⟨.shift .shl .q (.reg .r8) (.imm8 4#8), 4⟩
private def i25 : Instr :=
  ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, index := some .r8, scale := .s1, disp := 0x198#64 }), 8⟩
private def i33 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
private def i36 : Instr := ⟨.jcc .b 0xffffffffffffffe4#64, 2⟩
private def i38 : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, index := some .r8, scale := .s1, disp := 0x1a0#64 }), 8⟩
private def i46 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .r9), 3⟩
private def i49 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 8#64 }) (.reg .r8), 4⟩
private def i53 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i55 : Instr := ⟨.ret, 1⟩
private def i56 : Instr := ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 0x50#64 }), 4⟩
private def i60 : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 0xd0#64 }), 7⟩
private def i67 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .r9), 3⟩
private def i70 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 8#64 }) (.reg .r8), 4⟩
private def i74 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i76 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 10 => some i10
  | 13 => some i13
  | 15 => some i15
  | 18 => some i18
  | 21 => some i21
  | 25 => some i25
  | 33 => some i33
  | 36 => some i36
  | 38 => some i38
  | 46 => some i46
  | 49 => some i49
  | 53 => some i53
  | 55 => some i55
  | 56 => some i56
  | 60 => some i60
  | 67 => some i67
  | 70 => some i70
  | 74 => some i74
  | 76 => some i76
  | _  => none

def HasImage (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.valid = True

def fixEnv (e : Contract.Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 77 := by decide

private theorem observe_cons (s : Cpu) (i : Instr) (rest : List Instr) :
    observe s (i :: rest) = (s, i) :: observe (X86.step i s) rest := rfl

private theorem observe_nil (s : Cpu) : observe s [] = [] := rfl

private theorem holdsU64_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    HoldsU64 (mem.writeSize .q (addr a) v).read a v.toNat := by
  refine ⟨v.isLt, ?_⟩
  change readLE (mem.writeN (addr a) v 8).read a 8 = v.toNat
  rw [readLE_write8 mem a v hfit]

private theorem holdsU64_write8_disjoint (mem : Mem) (a0 a1 : Nat) (v0 v1 : Val)
    (hdisj : a0 + 8 ≤ a1) (hf0 : Fits a0 8) (hf1 : Fits a1 8) :
    HoldsU64 ((mem.writeSize .q (addr a0) v0).writeSize .q (addr a1) v1).read a0 v0.toNat := by
  have h0 := holdsU64_write8 mem a0 v0 hf0
  have hout : ∀ i < 8, ((mem.writeSize .q (addr a0) v0).writeSize .q (addr a1) v1).read (addr (a0 + i)) =
      (mem.writeSize .q (addr a0) v0).read (addr (a0 + i)) := by
    intro i hi
    change ((mem.writeSize .q (addr a0) v0).writeN (addr a1) v1 8).read (addr (a0 + i)) = _
    exact writeN_read_outside_within _ _ 8 a1 hf1 (addr (a0 + i)) (by
      unfold Within; simp only [Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]
      omega)
  have hrec : ∀ w off, off + w ≤ 8 →
      readLE ((mem.writeSize .q (addr a0) v0).writeSize .q (addr a1) v1).read (a0 + off) w =
      readLE (mem.writeSize .q (addr a0) v0).read (a0 + off) w := by
    intro w
    induction w with
    | zero => intro _ _; rfl
    | succ w ihw =>
      intro off hoffw
      simp only [readLE, byteAt]
      have h1 := hout off (by omega)
      have h2 := ihw (off + 1) (by omega)
      rw [Nat.add_assoc, h1, h2]
  refine ⟨h0.1, ?_⟩
  change readLE ((mem.writeSize .q (addr a0) v0).writeSize .q (addr a1) v1).read a0 8 = v0.toNat
  simpa using (hrec 8 0 (by omega)).trans h0.2

private theorem mem_writeSize_q_preserves_loaded {base : Val} {mem : Mem}
    {a : Nat} {v : Val} (ha : Fits a 8) (hloaded : bytesLoaded bytes0 base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bytes0.size)) :
    bytesLoaded bytes0 base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by rw [bytes0_size]; decide))]
    exact k.isLt

/-! ### Per-Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = s.mem.readSize .q (s.regs.get .rdi) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .q .rax (s.mem.readSize .q (s.regs.get .rdi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi + 0x190#64) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi + 0x190#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i10 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i10 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.flags.zf = (s.regs.get .rcx == 0#64) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i10 s =
      let res := Value.trunc .q (s.getReg .q .rcx &&& s.getReg .q .rcx)
      (s.undefBit.2.setFlags (Flags.logic .q res s.undefBit.1 s.flags)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i10, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp only [Cpu.setRip_flags, Cpu.setFlags_flags, Flags.logic, Flags.fromResult,
    Value.isZero, getReg_q, trunc_q, BitVec.and_self]
  rfl

private theorem step_i13_taken (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = true)
    (hcan : canonical (s.rip + 2#64 + 0x29#64) = true) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0x29#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.e.eval s.flags = true := by simp [Cc.eval, hzf]
  have h := step_jcc .e 0x29#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i13 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i13_fall (s : Cpu) (hlive : s.ms = none) (hzf : s.flags.zf = false) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.e.eval s.flags = false := by simp [Cc.eval, hzf]
  have h := step_jcc .e 0x29#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i13 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i15 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i15 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rcx = s.regs.get .rcx - 1#64 ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i15 s =
      ((s.setFlags (Flags.dec .q (s.getReg .q .rcx) s.flags)).setReg .q .rcx
        (Flags.subResult .q (s.getReg .q .rcx) 1)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i15, Op.lockIllegal, Operand.isMem, Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Flags.subResult, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i18 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i18 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = s.regs.get .rcx ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i18 s =
      (s.setReg .q .r8 (s.getReg .q .rcx)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i18, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i21 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i21 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .r8 = s.regs.get .r8 <<< 4 ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hcnt : Flags.shiftCount .q 4#8 = 4 := by decide
  have heq : X86.step i21 s =
      let res := Value.trunc .q (s.getReg .q .r8 <<< 4)
      let (cfU, s1) := s.undefBit
      let (ofU, s2) := s1.undefBit
      let (afU, s3) := s2.undefBit
      ((s3.setFlags (Flags.shiftFlags .shl .q (s.getReg .q .r8) res 4
        cfU ofU afU s3.flags)).setReg .q .r8 res).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i21, Op.lockIllegal, Cpu.readOperand,
      Cpu.writeOperand, hcnt]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, getReg_q]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 8#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r8 + 0x198#64) ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1 : Scale.s1.toVal = 1#64 := rfl
  have heq : X86.step i25 s =
      (s.setReg .q .r9
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r8 + 0x198#64))).setRip
        (s.rip + 8#64) := by
    simp [X86.step, hstop, i25, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, hs1, BitVec.mul_one]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i33 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i33 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide ((s.regs.get .rax).toNat < (s.regs.get .r9).toNat) ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i33 s =
      (s.setFlags (Flags.sub .q (s.getReg .q .rax) (s.getReg .q .r9) s.flags)).setRip
        (s.rip + 3#64) := by
    simp [X86.step, hstop, i33, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  simp [Flags.sub, Flags.subCF, uval_q, getReg_q]

private theorem step_i36_taken (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = true)
    (hcan : canonical (s.rip + 2#64 + 0xffffffffffffffe4#64) = true) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 + 0xffffffffffffffe4#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.b.eval s.flags = true := by simp [Cc.eval, hcf]
  have h := step_jcc .b 0xffffffffffffffe4#64 (len := 2) hlive (fun _ => hcan)
  change X86.step i36 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i36_fall (s : Cpu) (hlive : s.ms = none) (hcf : s.flags.cf = false) :
    let s' := X86.step i36 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hev : Cc.b.eval s.flags = false := by simp [Cc.eval, hcf]
  have h := step_jcc .b 0xffffffffffffffe4#64 (len := 2) hlive (fun h => by simp [hev] at h)
  change X86.step i36 s = _ at h
  rw [h, hev]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i38 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i38 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 8#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r8 + 0x1a0#64) ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hs1 : Scale.s1.toVal = 1#64 := rfl
  have heq : X86.step i38 s =
      (s.setReg .q .r8
        (s.mem.readSize .q (s.regs.get .rsi + s.regs.get .r8 + 0x1a0#64))).setRip
        (s.rip + 8#64) := by
    simp [X86.step, hstop, i38, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, hs1, BitVec.mul_one]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i56 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i56 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r9 = s.mem.readSize .q (s.regs.get .rsi + 0x50#64) ∧
    (∀ g, g ≠ .r9 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i56 s =
      (s.setReg .q .r9 (s.mem.readSize .q (s.regs.get .rsi + 0x50#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i56, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i60 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i60 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .r8 = s.mem.readSize .q (s.regs.get .rsi + 0xd0#64) ∧
    (∀ g, g ≠ .r8 → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i60 s =
      (s.setReg .q .r8 (s.mem.readSize .q (s.regs.get .rsi + 0xd0#64))).setRip (s.rip + 7#64) := by
    simp [X86.step, hstop, i60, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_store0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i46 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .r9) ∧
    s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i46 s =
      (s.writeMem .q (s.regs.get .rdx) (s.regs.get .r9)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i46, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_store8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i49 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rdx + 8#64) (s.regs.get .r8) ∧
    s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧ (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i49 s =
      (s.writeMem .q (s.regs.get .rdx + 8#64) (s.regs.get .r8)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i49, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset, getReg_q]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_xor_eax (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i53 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i53 s =
      ((s.undefBit.2.setFlags
        (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
          s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i53, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i55 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i55 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i55, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

/-! ### Traces, Execution & Observation -/

def epilogueTrace (e : Contract.Env) (off : Nat) : List (Val × Instr) :=
  [(e.base + BitVec.ofNat 64 off, i46),
   (e.base + BitVec.ofNat 64 (off + 3), i49),
   (e.base + BitVec.ofNat 64 (off + 7), i53),
   (e.base + BitVec.ofNat 64 (off + 9), i55)]

def loopTrace (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    Nat → List (Val × Instr)
  | 0 =>
    [(e.base + 10#64, i10), (e.base + 13#64, i13), (e.base + 56#64, i56),
     (e.base + 60#64, i60)] ++ epilogueTrace e 67
  | k + 1 =>
    if blobEntryEpoch m a.config k ≤ u64At m a.epoch then
      [(e.base + 10#64, i10), (e.base + 13#64, i13), (e.base + 15#64, i15),
       (e.base + 18#64, i18), (e.base + 21#64, i21), (e.base + 25#64, i25),
       (e.base + 33#64, i33), (e.base + 36#64, i36), (e.base + 38#64, i38)] ++
        epilogueTrace e 46
    else
      [(e.base + 10#64, i10), (e.base + 13#64, i13), (e.base + 15#64, i15),
       (e.base + 18#64, i18), (e.base + 21#64, i21), (e.base + 25#64, i25),
       (e.base + 33#64, i33), (e.base + 36#64, i36)] ++ loopTrace m a e k

def runTrace (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    List (Val × Instr) :=
  [(e.base, i0), (e.base + 3#64, i3)] ++ loopTrace m a e (blobScheduleCount m a.config)

private theorem loopTrace_length (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    ∀ k, (loopTrace m a e k).length ≤ 8 * k + 8
  | 0 => by simp [loopTrace, epilogueTrace]
  | k + 1 => by
    unfold loopTrace
    split
    · simp [epilogueTrace]; omega
    · have ih := loopTrace_length m a e k; simp; omega

private theorem runTrace_length (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env)
    (hcnt : blobScheduleCount m a.config ≤ blobScheduleMax) :
    (runTrace m a e).length ≤ stepBound m a := by
  have hl := loopTrace_length m a e (blobScheduleCount m a.config)
  unfold runTrace stepBound blobScheduleMax at *
  simp; omega

noncomputable def filtAddr (e : Contract.Env) (acc : DataAccess) : List Val :=
  (DataAccess.addresses acc).filter fun p =>
    !(decide (Contract.stack e p)) && !(decide (Contract.code e p))

noncomputable def loopReads (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env) :
    Nat → List Val
  | 0 =>
    filtAddr e ⟨false, addr (a.config + electraForkEpochOffset), 8⟩ ++
    filtAddr e ⟨false, addr (a.config + maxBlobsPerBlockElectraOffset), 8⟩
  | k + 1 =>
    if blobEntryEpoch m a.config k ≤ u64At m a.epoch then
      filtAddr e ⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩ ++
      filtAddr e ⟨false, addr (a.config + blobScheduleOffset + 16 * k + 8), 8⟩
    else
      filtAddr e ⟨false, addr (a.config + blobScheduleOffset + 16 * k), 8⟩ ++
      loopReads m a e k

private theorem loopReads_readable (m : Lantern.Reference.Memory) (a : Args) (e : Contract.Env)
    (hfit_c : Fits a.config configSize) :
    ∀ k, k ≤ blobScheduleMax → ∀ p ∈ loopReads m a e k, spec.readable m a p
  | 0, _, p, hp => by
    unfold loopReads filtAddr electraForkEpochOffset maxBlobsPerBlockElectraOffset at hp
    simp only [List.mem_append, List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp
    unfold Fits configSize at hfit_c
    right
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
    · rw [addr_add_nat (a.config + 80) j (by omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold configSize; omega
    · rw [addr_add_nat (a.config + 208) j (by omega)]
      dsimp only [Within, addr, Lantern.Reference.addr]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold configSize; omega
  | k + 1, hk, p, hp => by
    unfold blobScheduleMax at hk
    unfold loopReads blobScheduleOffset at hp
    unfold Fits configSize at hfit_c
    split at hp
    · simp only [List.mem_append, filtAddr, List.mem_filter, DataAccess.addresses,
        List.mem_map, List.mem_range] at hp
      right
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
      · rw [addr_add_nat _ j (by omega)]
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold configSize; omega
      · rw [addr_add_nat _ j (by omega)]
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold configSize; omega
    · simp only [List.mem_append] at hp
      rcases hp with h | h
      · unfold filtAddr at h
        simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at h
        rcases h.1 with ⟨j, hj, rfl⟩
        right
        rw [addr_add_nat _ j (by omega)]
        dsimp only [Within, addr, Lantern.Reference.addr]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        unfold configSize; omega
      · exact loopReads_readable m a e hfit_c k (by unfold blobScheduleMax; omega) p h

private theorem rstep {fetch : Cpu → Option Instr} {s : Cpu} {pc : Val} {i : Instr}
    {tr : List (Val × Instr)} {f : Cpu}
    (hlive : s.ms = none) (hrip : s.rip = pc) (hfetch : fetch s = some i)
    (hrest : X86_64.Run fetch (X86.step i s) tr f) :
    X86_64.Run fetch s ((pc, i) :: tr) f := by
  rw [← hrip]; exact X86_64.Run.step hlive hfetch hrest

private theorem epilogue_eval (e viewer : Contract.Env) (incl : ∀ p, Contract.stack e p → Contract.stack viewer p)
    (m : Lantern.Reference.Memory) (a : Args)
    (off : Nat) (hoff : off = 46 ∨ off = 67)
    (himg : HasImage e) (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Contract.code e p)
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hrsp_fit : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hbound_ge8 : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hst_apart : ∀ p, Contract.stack e p → ¬Contract.code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (s : Cpu) (v0 v1 : Nat) (hv0 : v0 < 2 ^ 64) (hv1 : v1 < 2 ^ 64)
    (hlive : s.ms = none) (hrip : s.rip = e.base + BitVec.ofNat 64 off)
    (hmem_eq : s.mem = e.cpu.mem) (hdf : s.flags.df = false)
    (hrdx : s.regs.get .rdx = addr a.out)
    (hr9 : s.regs.get .r9 = BitVec.ofNat 64 v0)
    (hr8 : s.regs.get .r8 = BitVec.ofNat 64 v1)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hsaved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hload : bytesLoaded bytes0 e.base s.mem)
    (hmem_m : ∀ p, s.mem.read p = m p) :
    ∃ f, Run e.fetch s (epilogueTrace e off) f ∧
      closes 0 (epilogueTrace e off) = true ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out v0 ∧
      HoldsU64 f.mem.read (a.out + 8) v1 ∧
      (∀ p, ¬Within a.out 16 p → f.mem.read p = m p) ∧
      dataBytes viewer false (observe s ((epilogueTrace e off).map Prod.snd)) = [] ∧
      dataBytes viewer true (observe s ((epilogueTrace e off).map Prod.snd)) =
        filtAddr viewer ⟨true, addr a.out, 8⟩ ++ filtAddr viewer ⟨true, addr (a.out + 8), 8⟩ ∧
      calls e (observe s ((epilogueTrace e off).map Prod.snd)) = [] ∧
      (∀ x ∈ observe s ((epilogueTrace e off).map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Returned e f := by
  have ⟨hts, _, hfetch, _, _⟩ := himg
  have hfit_o0 : Fits a.out 8 := by unfold Fits at *; omega
  have hfit_o8 : Fits (a.out + 8) 8 := by unfold Fits at *; omega
  have hi46_at : instrAt off = some i46 := by rcases hoff with rfl | rfl <;> rfl
  have hi49_at : instrAt (off + 3) = some i49 := by rcases hoff with rfl | rfl <;> rfl
  have hi53_at : instrAt (off + 7) = some i53 := by rcases hoff with rfl | rfl <;> rfl
  have hi55_at : instrAt (off + 9) = some i55 := by rcases hoff with rfl | rfl <;> rfl
  have hlt0 : off + i46.len ≤ bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hlt1 : off + 3 + i49.len ≤ bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hlt2 : off + 7 + i53.len ≤ bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hlt3 : off + 9 + i55.len ≤ bytes0.size := by rw [bytes0_size]; rcases hoff with rfl | rfl <;> decide
  have hf0 : e.fetch s = some i46 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s off i46 hload hrip hi46_at hlt0
  let s1 := X86.step i46 s
  obtain ⟨hl1, hm1, hr1, hdf1, hreg1⟩ := step_store0 s hlive
  have hrip1 : s1.rip = e.base + BitVec.ofNat 64 (off + 3) := by
    rw [hr1, hrip, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rcases hoff with rfl | rfl <;> decide
  have hap0 : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
    intro q hq hc
    apply hdataApart q (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)
    unfold Contract.code; rw [hts]; exact hc
  have hload1 : bytesLoaded bytes0 e.base s1.mem := by
    rw [hm1, hrdx]; exact mem_writeSize_q_preserves_loaded hfit_o0 hload hap0
  have hf1 : e.fetch s1 = some i49 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 (off + 3) i49 hload1 hrip1 hi49_at hlt1
  let s2 := X86.step i49 s1
  obtain ⟨hl2, hm2, hr2, hdf2, hreg2⟩ := step_store8 s1 hl1
  have hrip2 : s2.rip = e.base + BitVec.ofNat 64 (off + 7) := by
    rw [hr2, hrip1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rcases hoff with rfl | rfl <;> decide
  have hap8 : ∀ q, Within (a.out + 8) 8 q → ¬((q - e.base).toNat < bytes0.size) := by
    intro q hq hc
    apply hdataApart q (by unfold spec GetBlobParameters.spec GetBlobParameters.writable Within at *; omega)
    unfold Contract.code; rw [hts]; exact hc
  have hrdx1 : s1.regs.get .rdx = addr a.out := by rw [hreg1 .rdx, hrdx]
  have hadd8 : addr a.out + 8#64 = addr (a.out + 8) :=
    addr_add_nat a.out 8 (by unfold Fits at *; omega)
  have hload2 : bytesLoaded bytes0 e.base s2.mem := by
    rw [hm2, hrdx1, hadd8]; exact mem_writeSize_q_preserves_loaded hfit_o8 hload1 hap8
  have hf2 : e.fetch s2 = some i53 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 (off + 7) i53 hload2 hrip2 hi53_at hlt2
  let s3 := X86.step i53 s2
  obtain ⟨hl3, hm3, hr3, hdf3, hrax3, hreg3⟩ := step_xor_eax s2 hl2
  have hrip3 : s3.rip = e.base + BitVec.ofNat 64 (off + 9) := by
    rw [hr3, hrip2, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rcases hoff with rfl | rfl <;> decide
  have hf3 : e.fetch s3 = some i55 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 (off + 9) i55 (hm3 ▸ hload2) hrip3 hi55_at hlt3
  have hrsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
  have hstack_no_out : ∀ j, j < 8 → ¬Within a.out 16 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    apply (hst_apart _ _).2.2 hw
    unfold Contract.stack Contract.stackLow
    have h1 := hrsp_fit.1; have h2 := hrsp_fit.2
    have hsp_lt : (e.cpu.regs.get .rsp).toNat < 2 ^ 64 := (e.cpu.regs.get .rsp).isLt
    bv_omega
  have hm3_eq : s3.mem = (s.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 v0)).writeSize .q
      (addr (a.out + 8)) (BitVec.ofNat 64 v1) := by
    rw [hm3, hm2, hm1, hrdx1, hrdx, hadd8, hr9, hreg1 .r8, hr8]
  have hr_eq : ∀ k (p : Val), (∀ j < k, ¬Within a.out 16 (p + BitVec.ofNat 64 j)) →
      s3.mem.readN p k = s.mem.readN p k := by
    intro k
    induction k with
    | zero => intro p _; rfl
    | succ k ihk =>
      intro p hp
      unfold Mem.readN
      have hp0 : ¬Within a.out 16 p := by simpa using hp 0 (by omega)
      have hw0 : s3.mem.read p = s.mem.read p := by
        rw [hm3_eq]
        change ((s.mem.writeSize .q (addr a.out) _).writeN (addr (a.out + 8)) _ 8).read p = s.mem.read p
        rw [writeN_read_outside_within _ _ 8 (a.out + 8) hfit_o8 p (by unfold Within at *; omega)]
        change (s.mem.writeN (addr a.out) _ 8).read p = s.mem.read p
        exact writeN_read_outside_within _ _ 8 a.out hfit_o0 p (by unfold Within at *; omega)
      rw [hw0, ihk (p + 1) (fun j hj => by
        have := hp (j + 1) (by omega)
        have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        rwa [← heq])]
  have hm3_read_rsp : s3.mem.readSize .q (s3.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrsp3]
    change s3.mem.readN (e.cpu.regs.get .rsp) 8 = e.cpu.mem.readN (e.cpu.regs.get .rsp) 8
    rw [hr_eq 8 (e.cpu.regs.get .rsp) hstack_no_out, hmem_eq]
  have hcan3 : canonical (s3.mem.readSize .q (s3.regs.get .rsp)) = true := by
    rw [hm3_read_rsp]; exact hretCan
  let s4 := X86.step i55 s3
  obtain ⟨hl4, hm4, hr4, hdf4, hrsp4, hreg4⟩ := step_ret s3 hl3 hcan3
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rstep hlive hrip hf0 (rstep hl1 hrip1 hf1 (rstep hl2 hrip2 hf2 (rstep hl3 hrip3 hf3 (X86_64.Run.nil _))))
  · simp [epilogueTrace, closes, isReturn, isCall, i46, i49, i53, i55]
  · rw [hreg4 .rax (by decide), hrax3]; rfl
  · rw [hm4, hm3_eq]
    have h0 := holdsU64_write8_disjoint s.mem a.out (a.out + 8)
      (BitVec.ofNat 64 v0) (BitVec.ofNat 64 v1) (by omega) hfit_o0 hfit_o8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv0] at h0
    exact h0
  · rw [hm4, hm3_eq]
    have h8 := holdsU64_write8 (s.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 v0))
      (a.out + 8) (BitVec.ofNat 64 v1) hfit_o8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv1] at h8
    exact h8
  · intro p hp
    rw [hm4, hm3_eq]
    change ((s.mem.writeSize .q (addr a.out) _).writeN (addr (a.out + 8)) _ 8).read p = m p
    rw [writeN_read_outside_within _ _ 8 (a.out + 8) hfit_o8 p (by unfold Within at *; omega)]
    change (s.mem.writeN (addr a.out) _ 8).read p = m p
    rw [writeN_read_outside_within _ _ 8 a.out hfit_o0 p (by unfold Within at *; omega)]
    exact hmem_m p
  · simp only [epilogueTrace, List.map_cons, List.map_nil]
    have hobs : observe s [i46, i49, i53, i55] = [(s, i46), (s1, i49), (s2, i53), (s3, i55)] := rfl
    have h46 : accessOf i46 s = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i46, Ea.addr, Ea.offset, hrdx]
    have h49 : accessOf i49 s1 = [⟨true, addr (a.out + 8), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i49, Ea.addr, Ea.offset, hrdx1, hadd8]
    have h53 : accessOf i53 s2 = [] := by
      simp [accessOf, dataAccesses, operandAccess, i53]
    rw [hobs]
    have h55 : accessOf i55 s3 = [⟨false,s3.regs.get .rsp,8⟩] := rfl
    simp only [dataBytes,accessList,List.flatMap_cons,List.flatMap_nil,List.append_nil,h46,h49,h53,h55,
      List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil,DataAccess.addresses,List.filter_eq_nil_iff,
      List.mem_map,List.mem_range,List.cons_append,List.nil_append,show (true == false) = false from rfl,
      Bool.false_eq_true]
    rintro p ⟨j,hj,rfl⟩
    have stk : Contract.stack e (s3.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Contract.stack Contract.stackLow
      rw [hrsp3]
      have h1 := hrsp_fit.1; have h2 := hrsp_fit.2
      have hsp_lt : (e.cpu.regs.get .rsp).toNat < 2 ^ 64 := (e.cpu.regs.get .rsp).isLt
      bv_omega
    simp [incl _ stk]
  · simp only [epilogueTrace, List.map_cons, List.map_nil]
    have hobs : observe s [i46, i49, i53, i55] = [(s, i46), (s1, i49), (s2, i53), (s3, i55)] := rfl
    have h46 : accessOf i46 s = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i46, Ea.addr, Ea.offset, hrdx]
    have h49 : accessOf i49 s1 = [⟨true, addr (a.out + 8), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, i49, Ea.addr, Ea.offset, hrdx1, hadd8]
    have h53 : accessOf i53 s2 = [] := by
      simp [accessOf, dataAccesses, operandAccess, i53]
    have h55 : accessOf i55 s3 = [⟨false, s3.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i55]
    rw [hobs]
    simp [dataBytes, accessList, h46, h49, h53, h55, filtAddr]
  · dsimp only [epilogueTrace]
    simp [observe_cons, observe_nil, calls, callName, i46, i49, i53, i55]
  · intro x hmem_obs
    dsimp only [epilogueTrace] at hmem_obs
    simp only [List.map_cons, List.map_nil, observe_cons, observe_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem_obs
    rcases hmem_obs with rfl | rfl | rfl | rfl
    · exact hrsp
    · rw [hreg1 .rsp, hrsp]
    · rw [hreg2 .rsp, hreg1 .rsp, hrsp]
    · exact hrsp3
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr4, hm3_read_rsp]
    · rw [hrsp4, hrsp3]; rfl
    · intro g hg
      have hg_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hreg4 g hg_rsp, hreg3 g hg_rax, hreg2 g, hreg1 g]
      exact hsaved g hg
    · rw [hdf4, hdf3, hdf2, hdf1, hdf]

private theorem loop_eval (e viewer : Contract.Env) (incl : ∀ p, Contract.stack e p → Contract.stack viewer p)
    (m : Lantern.Reference.Memory) (a : Args)
    (himg : HasImage e)
    (hfit_c : Fits a.config configSize) (hfit_o : Fits a.out 16)
    (hdataApart : ∀ p, spec.writable m a p → ¬Contract.code e p)
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hrsp_fit : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hbound_ge8 : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hst_apart : ∀ p, Contract.stack e p → ¬Contract.code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p) :
    ∀ k, k ≤ blobScheduleMax → ∀ s : Cpu,
      s.ms = none →
      s.rip = e.base + 10#64 →
      s.mem = e.cpu.mem →
      s.flags.df = false →
      s.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) →
      s.regs.get .rsi = addr a.config →
      s.regs.get .rdx = addr a.out →
      s.regs.get .rcx = BitVec.ofNat 64 k →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      (∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g) →
      bytesLoaded bytes0 e.base s.mem →
      (∀ p, s.mem.read p = m p) →
      ∃ f, Run e.fetch s (loopTrace m a e k) f ∧
        closes 0 (loopTrace m a e k) = true ∧
        (f.regs.get .rax).toNat = Status.OK ∧
        HoldsU64 f.mem.read a.out (scanSchedule m a.config (u64At m a.epoch) k).1 ∧
        HoldsU64 f.mem.read (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) k).2 ∧
        (∀ p, ¬Within a.out 16 p → f.mem.read p = m p) ∧
        dataBytes viewer false (observe s ((loopTrace m a e k).map Prod.snd)) = loopReads m a viewer k ∧
        dataBytes viewer true (observe s ((loopTrace m a e k).map Prod.snd)) =
          filtAddr viewer ⟨true, addr a.out, 8⟩ ++ filtAddr viewer ⟨true, addr (a.out + 8), 8⟩ ∧
        calls e (observe s ((loopTrace m a e k).map Prod.snd)) = [] ∧
        (∀ x ∈ observe s ((loopTrace m a e k).map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        Returned e f
  | 0, _, s, hlive, hrip, hmem_eq, hdf, hrax, hrsi, hrdx, hrcx, hrsp, hsaved, hload, hm => by
    have ⟨_hts, _, hfetch, _, _⟩ := himg
    have hf10 : e.fetch s = some i10 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 10 i10 hload hrip rfl (by rw [bytes0_size]; decide)
    let s1 := X86.step i10 s
    obtain ⟨hl1, hm1, hr1, hdf1, hzf1, hreg1⟩ := step_i10 s hlive
    have hrip1 : s1.rip = e.base + 13#64 := by rw [hr1, hrip, BitVec.add_assoc]; rfl
    have hzf_true : s1.flags.zf = true := by rw [hzf1, hrcx]; decide
    have hf13 : e.fetch s1 = some i13 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 13 i13 (hm1 ▸ hload) hrip1 rfl (by rw [bytes0_size]; decide)
    have hcan56 : canonical (s1.rip + 2#64 + 0x29#64) = true := by
      rw [hrip1, BitVec.add_assoc, BitVec.add_assoc]
      exact bytesLoaded_canonical_at hload 56 (by rw [bytes0_size]; decide)
    let s2 := X86.step i13 s1
    obtain ⟨hl2, hm2, hr2, hdf2, hreg2⟩ := step_i13_taken s1 hl1 hzf_true hcan56
    have hrip2 : s2.rip = e.base + 56#64 := by rw [hr2, hrip1, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hf56 : e.fetch s2 = some i56 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 56 i56 (hm2 ▸ hm1 ▸ hload) hrip2 rfl (by rw [bytes0_size]; decide)
    let s3 := X86.step i56 s2
    obtain ⟨hl3, hm3, hr3, hdf3, hr9_3, hreg3⟩ := step_i56 s2 hl2
    have hrip3 : s3.rip = e.base + 60#64 := by rw [hr3, hrip2, BitVec.add_assoc]; rfl
    have hf60 : e.fetch s3 = some i60 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 60 i60 (hm3 ▸ hm2 ▸ hm1 ▸ hload) hrip3 rfl (by rw [bytes0_size]; decide)
    let s4 := X86.step i60 s3
    obtain ⟨hl4, hm4, hr4, hdf4, hr8_4, hreg4⟩ := step_i60 s3 hl3
    have hrip4 : s4.rip = e.base + 67#64 := by rw [hr4, hrip3, BitVec.add_assoc]; rfl
    have hfit_c80 : Fits (a.config + electraForkEpochOffset) 8 := by
      unfold Fits configSize electraForkEpochOffset at *; omega
    have hfit_c208 : Fits (a.config + maxBlobsPerBlockElectraOffset) 8 := by
      unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega
    have haddr80 : addr a.config + 0x50#64 = addr (a.config + electraForkEpochOffset) :=
      addr_add_nat a.config electraForkEpochOffset (by unfold Fits configSize electraForkEpochOffset at *; omega)
    have haddr208 : addr a.config + 0xd0#64 = addr (a.config + maxBlobsPerBlockElectraOffset) :=
      addr_add_nat a.config maxBlobsPerBlockElectraOffset (by unfold Fits configSize maxBlobsPerBlockElectraOffset at *; omega)
    have hrsi2 : s2.regs.get .rsi = addr a.config := by rw [hreg2 .rsi, hreg1 .rsi, hrsi]
    have hrsi3 : s3.regs.get .rsi = addr a.config := by rw [hreg3 .rsi (by decide), hrsi2]
    have hr9_4 : s4.regs.get .r9 = BitVec.ofNat 64 (u64At m (a.config + electraForkEpochOffset)) := by
      rw [hreg4 .r9 (by decide), hr9_3, hrsi2, haddr80, hm2, hm1]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hm hfit_c80
    have hr8_4' : s4.regs.get .r8 = BitVec.ofNat 64 (u64At m (a.config + maxBlobsPerBlockElectraOffset)) := by
      rw [hr8_4, hrsi3, haddr208, hm3, hm2, hm1]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hm hfit_c208
    have hm4_eq : s4.mem = e.cpu.mem := by rw [hm4, hm3, hm2, hm1, hmem_eq]
    have hload4 : bytesLoaded bytes0 e.base s4.mem := by rw [hm4, hm3, hm2, hm1]; exact hload
    have hm4_m : ∀ p, s4.mem.read p = m p := by intro p; rw [hm4, hm3, hm2, hm1]; exact hm p
    have hrdx4 : s4.regs.get .rdx = addr a.out := by
      rw [hreg4 .rdx (by decide), hreg3 .rdx (by decide), hreg2 .rdx, hreg1 .rdx, hrdx]
    have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
    have hsaved4 : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hg8 : g ≠ .r8 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg9 : g ≠ .r9 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hreg4 g hg8, hreg3 g hg9, hreg2 g, hreg1 g]
      exact hsaved g hg
    obtain ⟨f, hrun_ep, hcl_ep, hrax_f, ho0_f, ho8_f, hunc_f, hdr_ep, hdw_ep, hca_ep, hst_ep, hret_f⟩ :=
      epilogue_eval e viewer incl m a 67 (Or.inr rfl) himg hfit_o hdataApart hretCan hrsp_fit hbound_ge8 hbound_lt hst_apart
        s4 _ _ (GetBlobParameters.u64At_lt m _) (GetBlobParameters.u64At_lt m _) hl4 hrip4 hm4_eq (by rw [hdf4, hdf3, hdf2, hdf1, hdf])
        hrdx4 hr9_4 hr8_4' hrsp4 hsaved4 hload4 hm4_m
    refine ⟨f, ?_, ?_, hrax_f, ho0_f, ho8_f, hunc_f, ?_, ?_, ?_, ?_, hret_f⟩
    · exact rstep hlive hrip hf10 (rstep hl1 hrip1 hf13 (rstep hl2 hrip2 hf56 (rstep hl3 hrip3 hf60 hrun_ep)))
    · simp only [loopTrace, epilogueTrace, closes, isReturn, isCall, i10, i13, i56, i60,
        i46, i49, i53, i55, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.isEmpty_nil]
    · simp only [loopTrace, List.map_append, List.map_cons, List.map_nil]
      have hfold4 : List.foldl (fun st i => X86.step i st) s [i10, i13, i56, i60] = s4 := rfl
      have hobs4 : observe s [i10, i13, i56, i60] = [(s, i10), (s1, i13), (s2, i56), (s3, i60)] := rfl
      rw [observe_append, hfold4, hobs4, dataBytes_append, hdr_ep, List.append_nil]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i10, i13, i56, i60,
        Ea.addr, Ea.offset, hrsi2, hrsi3, haddr80, haddr208, loopReads, filtAddr, Size.bytes]
    · simp only [loopTrace, List.map_append, List.map_cons, List.map_nil]
      have hfold4 : List.foldl (fun st i => X86.step i st) s [i10, i13, i56, i60] = s4 := rfl
      have hobs4 : observe s [i10, i13, i56, i60] = [(s, i10), (s1, i13), (s2, i56), (s3, i60)] := rfl
      rw [observe_append, hfold4, hobs4, dataBytes_append, hdw_ep]
      simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i10, i13, i56, i60]
    · simp only [loopTrace, List.map_append, List.map_cons, List.map_nil]
      have hfold4 : List.foldl (fun st i => X86.step i st) s [i10, i13, i56, i60] = s4 := rfl
      have hobs4 : observe s [i10, i13, i56, i60] = [(s, i10), (s1, i13), (s2, i56), (s3, i60)] := rfl
      rw [observe_append, hfold4, hobs4, calls_append, hca_ep]
      simp [calls, callName, i10, i13, i56, i60]
    · intro x hx
      simp only [loopTrace, List.map_append, List.map_cons, List.map_nil] at hx
      rw [observe_append] at hx
      rcases List.mem_append.mp hx with hpre | hpost
      · simp only [observe_cons, observe_nil, List.mem_cons, List.not_mem_nil, or_false] at hpre
        rcases hpre with rfl | rfl | rfl | rfl
        · exact hrsp
        · rw [hreg1 .rsp, hrsp]
        · rw [hreg2 .rsp, hreg1 .rsp, hrsp]
        · rw [hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
      · exact hst_ep x hpost
  | k + 1, hk, s, hlive, hrip, hmem_eq, hdf, hrax, hrsi, hrdx, hrcx, hrsp, hsaved, hload, hm => by
    have ⟨_hts, _, hfetch, _, _⟩ := himg
    have hf10 : e.fetch s = some i10 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s 10 i10 hload hrip rfl (by rw [bytes0_size]; decide)
    let s1 := X86.step i10 s
    obtain ⟨hl1, hm1, hr1, hdf1, hzf1, hreg1⟩ := step_i10 s hlive
    have hrip1 : s1.rip = e.base + 13#64 := by rw [hr1, hrip, BitVec.add_assoc]; rfl
    have hzf_false : s1.flags.zf = false := by
      rw [hzf1, hrcx]
      have hlt : k + 1 < 2 ^ 64 := by unfold blobScheduleMax at hk; omega
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    have hf13 : e.fetch s1 = some i13 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 13 i13 (hm1 ▸ hload) hrip1 rfl (by rw [bytes0_size]; decide)
    let s2 := X86.step i13 s1
    obtain ⟨hl2, hm2, hr2, hdf2, hreg2⟩ := step_i13_fall s1 hl1 hzf_false
    have hrip2 : s2.rip = e.base + 15#64 := by rw [hr2, hrip1, BitVec.add_assoc]; rfl
    have hf15 : e.fetch s2 = some i15 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 15 i15 (hm2 ▸ hm1 ▸ hload) hrip2 rfl (by rw [bytes0_size]; decide)
    let s3 := X86.step i15 s2
    obtain ⟨hl3, hm3, hr3, hdf3, hrcx3, hreg3⟩ := step_i15 s2 hl2
    have hrip3 : s3.rip = e.base + 18#64 := by rw [hr3, hrip2, BitVec.add_assoc]; rfl
    have hrcx3_val : s3.regs.get .rcx = BitVec.ofNat 64 k := by
      rw [hrcx3, hreg2 .rcx, hreg1 .rcx, hrcx, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (BitVec.ofNat 64 k) 1#64
    have hf18 : e.fetch s3 = some i18 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 18 i18 (hm3 ▸ hm2 ▸ hm1 ▸ hload) hrip3 rfl (by rw [bytes0_size]; decide)
    let s4 := X86.step i18 s3
    obtain ⟨hl4, hm4, hr4, hdf4, hr8_4, hreg4⟩ := step_i18 s3 hl3
    have hrip4 : s4.rip = e.base + 21#64 := by rw [hr4, hrip3, BitVec.add_assoc]; rfl
    have hf21 : e.fetch s4 = some i21 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 21 i21 (hm4 ▸ hm3 ▸ hm2 ▸ hm1 ▸ hload) hrip4 rfl (by rw [bytes0_size]; decide)
    let s5 := X86.step i21 s4
    obtain ⟨hl5, hm5, hr5, hdf5, hr8_5, hreg5⟩ := step_i21 s4 hl4
    have hrip5 : s5.rip = e.base + 25#64 := by rw [hr5, hrip4, BitVec.add_assoc]; rfl
    have hr8_5_val : s5.regs.get .r8 = BitVec.ofNat 64 (16 * k) := by
      rw [hr8_5, hr8_4, hrcx3_val]
      apply BitVec.eq_of_toNat_eq
      unfold blobScheduleMax at hk
      simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64), Nat.shiftLeft_eq]
      omega
    have hf25 : e.fetch s5 = some i25 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 25 i25 (hm5 ▸ hm4 ▸ hm3 ▸ hm2 ▸ hm1 ▸ hload) hrip5 rfl (by rw [bytes0_size]; decide)
    let s6 := X86.step i25 s5
    obtain ⟨hl6, hm6, hr6, hdf6, hr9_6, hreg6⟩ := step_i25 s5 hl5
    have hrip6 : s6.rip = e.base + 33#64 := by rw [hr6, hrip5, BitVec.add_assoc]; rfl
    have hrsi5 : s5.regs.get .rsi = addr a.config := by
      rw [hreg5 .rsi (by decide), hreg4 .rsi (by decide), hreg3 .rsi (by decide), hreg2 .rsi, hreg1 .rsi, hrsi]
    have haddr_ep : addr a.config + BitVec.ofNat 64 (16 * k) + 0x198#64 =
        addr (a.config + blobScheduleOffset + 16 * k) := by
      unfold blobScheduleOffset blobScheduleMax Fits configSize at *
      apply BitVec.eq_of_toNat_eq
      simp [addr, Lantern.Reference.addr, BitVec.toNat_add,
        Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * k < 2 ^ 64)]
      omega
    have hfit_ep : Fits (a.config + blobScheduleOffset + 16 * k) 8 := by
      unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega
    have hr9_6_val : s6.regs.get .r9 = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
      rw [hr9_6, hrsi5, hr8_5_val, haddr_ep, hm5, hm4, hm3, hm2, hm1]
      exact readSize_q_eq_ofNat_u64At s.mem m _ hm hfit_ep
    have hf33 : e.fetch s6 = some i33 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 33 i33 (hm6 ▸ hm5 ▸ hm4 ▸ hm3 ▸ hm2 ▸ hm1 ▸ hload) hrip6 rfl (by rw [bytes0_size]; decide)
    let s7 := X86.step i33 s6
    obtain ⟨hl7, hm7, hr7, hdf7, hcf7, hreg7⟩ := step_i33 s6 hl6
    have hrip7 : s7.rip = e.base + 36#64 := by rw [hr7, hrip6, BitVec.add_assoc]; rfl
    have hrax6 : s6.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
      rw [hreg6 .rax (by decide), hreg5 .rax (by decide), hreg4 .rax (by decide),
        hreg3 .rax (by decide), hreg2 .rax, hreg1 .rax, hrax]
    have hcf7_val : s7.flags.cf = decide (u64At m a.epoch < blobEntryEpoch m a.config k) := by
      have hlt_ep : blobEntryEpoch m a.config k < 2 ^ 64 := GetBlobParameters.u64At_lt m _
      rw [hcf7, hrax6, hr9_6_val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (GetBlobParameters.u64At_lt m _), Nat.mod_eq_of_lt hlt_ep]
    have hf36 : e.fetch s7 = some i36 := by
      rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 36 i36 (hm7 ▸ hm6 ▸ hm5 ▸ hm4 ▸ hm3 ▸ hm2 ▸ hm1 ▸ hload) hrip7 rfl (by rw [bytes0_size]; decide)
    have hmem7 : s7.mem = s.mem := by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    have hdf7_val : s7.flags.df = false := by rw [hdf7, hdf6, hdf5, hdf4, hdf3, hdf2, hdf1, hdf]
    have hrsi7 : s7.regs.get .rsi = addr a.config := by rw [hreg7 .rsi, hreg6 .rsi (by decide), hrsi5]
    have hrdx7 : s7.regs.get .rdx = addr a.out := by
      rw [hreg7 .rdx, hreg6 .rdx (by decide), hreg5 .rdx (by decide), hreg4 .rdx (by decide),
        hreg3 .rdx (by decide), hreg2 .rdx, hreg1 .rdx, hrdx]
    have hrcx7 : s7.regs.get .rcx = BitVec.ofNat 64 k := by
      rw [hreg7 .rcx, hreg6 .rcx (by decide), hreg5 .rcx (by decide), hreg4 .rcx (by decide), hrcx3_val]
    have hrsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hreg7 .rsp, hreg6 .rsp (by decide), hreg5 .rsp (by decide), hreg4 .rsp (by decide),
        hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
    have hsaved7 : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .r8 ∧ g ≠ .r9 := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hreg7 g, hreg6 g hne.2.2.2, hreg5 g hne.2.2.1, hreg4 g hne.2.2.1,
        hreg3 g hne.2.1, hreg2 g, hreg1 g]
      exact hsaved g hg
    by_cases hcond : blobEntryEpoch m a.config k ≤ u64At m a.epoch
    · have hcf_false : s7.flags.cf = false := by rw [hcf7_val]; simp [Nat.not_lt.mpr hcond]
      let s8 := X86.step i36 s7
      obtain ⟨hl8, hm8, hr8, hdf8, hreg8⟩ := step_i36_fall s7 hl7 hcf_false
      have hrip8 : s8.rip = e.base + 38#64 := by rw [hr8, hrip7, BitVec.add_assoc]; rfl
      have hf38 : e.fetch s8 = some i38 := by
        rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s8 38 i38 (hm8 ▸ hmem7 ▸ hload) hrip8 rfl (by rw [bytes0_size]; decide)
      let s9 := X86.step i38 s8
      obtain ⟨hl9, hm9, hr9, hdf9, hr8_9, hreg9⟩ := step_i38 s8 hl8
      have hrip9 : s9.rip = e.base + 46#64 := by rw [hr9, hrip8, BitVec.add_assoc]; rfl
      have hrsi8 : s8.regs.get .rsi = addr a.config := by rw [hreg8 .rsi, hrsi7]
      have hr8_8 : s8.regs.get .r8 = BitVec.ofNat 64 (16 * k) := by
        rw [hreg8 .r8, hreg7 .r8, hreg6 .r8 (by decide), hr8_5_val]
      have haddr_lim : addr a.config + BitVec.ofNat 64 (16 * k) + 0x1a0#64 =
          addr (a.config + blobScheduleOffset + 16 * k + 8) := by
        unfold blobScheduleOffset blobScheduleMax Fits configSize at *
        apply BitVec.eq_of_toNat_eq
        simp [addr, Lantern.Reference.addr, BitVec.toNat_add,
          Nat.mod_eq_of_lt (by omega : a.config < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 16 * k < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : a.config + 408 + 16 * k + 8 < 2 ^ 64)]
        omega
      have hfit_lim : Fits (a.config + blobScheduleOffset + 16 * k + 8) 8 := by
        unfold Fits configSize blobScheduleOffset blobScheduleMax at *; omega
      have hr8_9_val : s9.regs.get .r8 = BitVec.ofNat 64 (blobEntryLimit m a.config k) := by
        rw [hr8_9, hrsi8, hr8_8, haddr_lim, hm8, hmem7]
        exact readSize_q_eq_ofNat_u64At s.mem m _ hm hfit_lim
      have hr9_9_val : s9.regs.get .r9 = BitVec.ofNat 64 (blobEntryEpoch m a.config k) := by
        rw [hreg9 .r9 (by decide), hreg8 .r9, hreg7 .r9, hr9_6_val]
      have hm9_eq : s9.mem = e.cpu.mem := by rw [hm9, hm8, hmem7, hmem_eq]
      have hload9 : bytesLoaded bytes0 e.base s9.mem := by rw [hm9, hm8, hmem7]; exact hload
      have hm9_m : ∀ p, s9.mem.read p = m p := by intro p; rw [hm9, hm8, hmem7]; exact hm p
      have hrdx9 : s9.regs.get .rdx = addr a.out := by rw [hreg9 .rdx (by decide), hreg8 .rdx, hrdx7]
      have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg9 .rsp (by decide), hreg8 .rsp, hrsp7]
      have hsaved9 : ∀ g ∈ sysvCalleeSaved, s9.regs.get g = e.cpu.regs.get g := by
        intro g hg
        have hg8 : g ≠ .r8 := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hreg9 g hg8, hreg8 g]
        exact hsaved7 g hg
      obtain ⟨f, hrun_ep, hcl_ep, hrax_f, ho0_f, ho8_f, hunc_f, hdr_ep, hdw_ep, hca_ep, hst_ep, hret_f⟩ :=
        epilogue_eval e viewer incl m a 46 (Or.inl rfl) himg hfit_o hdataApart hretCan hrsp_fit hbound_ge8 hbound_lt hst_apart
          s9 _ _ (GetBlobParameters.u64At_lt m _) (GetBlobParameters.u64At_lt m _) hl9 hrip9 hm9_eq (by rw [hdf9, hdf8, hdf7_val])
          hrdx9 hr9_9_val hr8_9_val hrsp9 hsaved9 hload9 hm9_m
      have hscan : scanSchedule m a.config (u64At m a.epoch) (k + 1) =
          (blobEntryEpoch m a.config k, blobEntryLimit m a.config k) := by
        unfold scanSchedule; simp [hcond]
      rw [hscan]
      refine ⟨f, ?_, ?_, hrax_f, ho0_f, ho8_f, hunc_f, ?_, ?_, ?_, ?_, hret_f⟩
      · simp only [loopTrace, hcond, ↓reduceIte]
        exact rstep hlive hrip hf10 (rstep hl1 hrip1 hf13 (rstep hl2 hrip2 hf15 (rstep hl3 hrip3 hf18 (rstep hl4 hrip4 hf21
          (rstep hl5 hrip5 hf25 (rstep hl6 hrip6 hf33 (rstep hl7 hrip7 hf36 (rstep hl8 hrip8 hf38 hrun_ep))))))))
      · simp only [loopTrace, hcond, ↓reduceIte, epilogueTrace, closes, isReturn, isCall,
          i10, i13, i15, i18, i21, i25, i33, i36, i38, i46, i49, i53, i55,
          Bool.false_eq_true, List.cons_append, List.nil_append, List.isEmpty_nil]
      · simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfold9 : List.foldl (fun st i => X86.step i st) s [i10, i13, i15, i18, i21, i25, i33, i36, i38] = s9 := rfl
        have hobs9 : observe s [i10, i13, i15, i18, i21, i25, i33, i36, i38] =
            [(s, i10), (s1, i13), (s2, i15), (s3, i18), (s4, i21), (s5, i25), (s6, i33), (s7, i36), (s8, i38)] := rfl
        rw [observe_append, hfold9, hobs9, dataBytes_append, hdr_ep, List.append_nil]
        simp [loopReads, hcond, dataBytes, accessList, accessOf,
          dataAccesses, operandAccess, i10, i13, i15, i18, i21, i25, i33, i36, i38, Ea.addr, Ea.offset,
          hrsi5, hr8_5_val, hrsi8, hr8_8, haddr_ep, haddr_lim, filtAddr, Size.bytes, Scale.toVal]
      · simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfold9 : List.foldl (fun st i => X86.step i st) s [i10, i13, i15, i18, i21, i25, i33, i36, i38] = s9 := rfl
        have hobs9 : observe s [i10, i13, i15, i18, i21, i25, i33, i36, i38] =
            [(s, i10), (s1, i13), (s2, i15), (s3, i18), (s4, i21), (s5, i25), (s6, i33), (s7, i36), (s8, i38)] := rfl
        rw [observe_append, hfold9, hobs9, dataBytes_append, hdw_ep]
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i10, i13, i15, i18, i21, i25, i33, i36, i38]
      · simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfold9 : List.foldl (fun st i => X86.step i st) s [i10, i13, i15, i18, i21, i25, i33, i36, i38] = s9 := rfl
        have hobs9 : observe s [i10, i13, i15, i18, i21, i25, i33, i36, i38] =
            [(s, i10), (s1, i13), (s2, i15), (s3, i18), (s4, i21), (s5, i25), (s6, i33), (s7, i36), (s8, i38)] := rfl
        rw [observe_append, hfold9, hobs9, calls_append, hca_ep]
        simp [calls, callName, i10, i13, i15, i18, i21, i25, i33, i36, i38]
      · intro x hx
        simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil] at hx
        rw [observe_append] at hx
        rcases List.mem_append.mp hx with hpre | hpost
        · simp only [observe_cons, observe_nil, List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hreg1 .rsp, hrsp]
          · rw [hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg5 .rsp (by decide), hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg6 .rsp (by decide), hreg5 .rsp (by decide), hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · exact hrsp7
          · rw [hreg8 .rsp, hrsp7]
        · exact hst_ep x hpost
    · have hcf_true : s7.flags.cf = true := by rw [hcf7_val]; simp [Nat.lt_of_not_ge hcond]
      have hcan10 : canonical (s7.rip + 2#64 + 0xffffffffffffffe4#64) = true := by
        rw [hrip7, BitVec.add_assoc, BitVec.add_assoc]
        exact bytesLoaded_canonical_at hload 10 (by rw [bytes0_size]; decide)
      let s8 := X86.step i36 s7
      obtain ⟨hl8, hm8, hr8, hdf8, hreg8⟩ := step_i36_taken s7 hl7 hcf_true hcan10
      have hrip8 : s8.rip = e.base + 10#64 := by
        rw [hr8, hrip7, BitVec.add_assoc, BitVec.add_assoc]
        congr 1
      have hm8_eq : s8.mem = e.cpu.mem := by rw [hm8, hmem7, hmem_eq]
      have hdf8_val : s8.flags.df = false := by rw [hdf8, hdf7_val]
      have hrax8 : s8.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by rw [hreg8 .rax, hreg7 .rax, hrax6]
      have hrsi8 : s8.regs.get .rsi = addr a.config := by rw [hreg8 .rsi, hrsi7]
      have hrdx8 : s8.regs.get .rdx = addr a.out := by rw [hreg8 .rdx, hrdx7]
      have hrcx8 : s8.regs.get .rcx = BitVec.ofNat 64 k := by rw [hreg8 .rcx, hrcx7]
      have hrsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg8 .rsp, hrsp7]
      have hsaved8 : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hreg8 g]; exact hsaved7 g hg
      have hload8 : bytesLoaded bytes0 e.base s8.mem := by rw [hm8, hmem7]; exact hload
      have hm8_m : ∀ p, s8.mem.read p = m p := by intro p; rw [hm8, hmem7]; exact hm p
      obtain ⟨f, hrun_rec, hcl_rec, hrax_f, ho0_f, ho8_f, hunc_f, hdr_rec, hdw_rec, hca_rec, hst_rec, hret_f⟩ :=
        loop_eval e viewer incl m a himg hfit_c hfit_o hdataApart hretCan hrsp_fit hbound_ge8 hbound_lt hst_apart
          k (by omega) s8 hl8 hrip8 hm8_eq hdf8_val hrax8 hrsi8 hrdx8 hrcx8 hrsp8 hsaved8 hload8 hm8_m
      have hscan : scanSchedule m a.config (u64At m a.epoch) (k + 1) =
          scanSchedule m a.config (u64At m a.epoch) k := by
        simp only [scanSchedule, hcond, ↓reduceIte]
      rw [hscan]
      refine ⟨f, ?_, ?_, hrax_f, ho0_f, ho8_f, hunc_f, ?_, ?_, ?_, ?_, hret_f⟩
      · simp only [loopTrace, hcond, ↓reduceIte]
        exact rstep hlive hrip hf10 (rstep hl1 hrip1 hf13 (rstep hl2 hrip2 hf15 (rstep hl3 hrip3 hf18 (rstep hl4 hrip4 hf21
          (rstep hl5 hrip5 hf25 (rstep hl6 hrip6 hf33 (rstep hl7 hrip7 hf36 hrun_rec)))))))
      · simp only [loopTrace, hcond, ↓reduceIte, List.cons_append, List.nil_append]
        simpa [closes, isReturn, isCall, i10, i13, i15, i18, i21, i25, i33, i36] using hcl_rec
      · simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfold8 : List.foldl (fun st i => X86.step i st) s [i10, i13, i15, i18, i21, i25, i33, i36] = s8 := rfl
        have hobs8 : observe s [i10, i13, i15, i18, i21, i25, i33, i36] =
            [(s, i10), (s1, i13), (s2, i15), (s3, i18), (s4, i21), (s5, i25), (s6, i33), (s7, i36)] := rfl
        rw [observe_append, hfold8, hobs8, dataBytes_append, hdr_rec]
        simp [loopReads, hcond, dataBytes, accessList, accessOf,
          dataAccesses, operandAccess, i10, i13, i15, i18, i21, i25, i33, i36, Ea.addr, Ea.offset,
          hrsi5, hr8_5_val, haddr_ep, filtAddr, Size.bytes, Scale.toVal]
      · simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfold8 : List.foldl (fun st i => X86.step i st) s [i10, i13, i15, i18, i21, i25, i33, i36] = s8 := rfl
        have hobs8 : observe s [i10, i13, i15, i18, i21, i25, i33, i36] =
            [(s, i10), (s1, i13), (s2, i15), (s3, i18), (s4, i21), (s5, i25), (s6, i33), (s7, i36)] := rfl
        rw [observe_append, hfold8, hobs8, dataBytes_append, hdw_rec]
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i10, i13, i15, i18, i21, i25, i33, i36]
      · simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have hfold8 : List.foldl (fun st i => X86.step i st) s [i10, i13, i15, i18, i21, i25, i33, i36] = s8 := rfl
        have hobs8 : observe s [i10, i13, i15, i18, i21, i25, i33, i36] =
            [(s, i10), (s1, i13), (s2, i15), (s3, i18), (s4, i21), (s5, i25), (s6, i33), (s7, i36)] := rfl
        rw [observe_append, hfold8, hobs8, calls_append, hca_rec]
        simp [calls, callName, i10, i13, i15, i18, i21, i25, i33, i36]
      · intro x hx
        simp only [loopTrace, hcond, ↓reduceIte, List.map_append, List.map_cons, List.map_nil] at hx
        rw [observe_append] at hx
        rcases List.mem_append.mp hx with hpre | hpost
        · simp only [observe_cons, observe_nil, List.mem_cons, List.not_mem_nil, or_false] at hpre
          rcases hpre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hrsp
          · rw [hreg1 .rsp, hrsp]
          · rw [hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg5 .rsp (by decide), hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · rw [hreg6 .rsp (by decide), hreg5 .rsp (by decide), hreg4 .rsp (by decide), hreg3 .rsp (by decide), hreg2 .rsp, hreg1 .rsp, hrsp]
          · exact hrsp7
        · exact hst_rec x hpost

theorem evalIn (e viewer : Contract.Env) (incl : ∀ p, Contract.stack e p → Contract.stack viewer p)
    (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f, Run e.fetch e.cpu (runTrace m a e) f ∧ closes 0 (runTrace m a e) = true ∧
        (f.regs.get .rax).toNat = Status.OK ∧
        HoldsU64 f.mem.read a.out (scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config)).1 ∧
        HoldsU64 f.mem.read (a.out + 8) (scanSchedule m a.config (u64At m a.epoch) (blobScheduleCount m a.config)).2 ∧
        (∀ p, ¬Within a.out 16 p → f.mem.read p = m p) ∧
      (∀ x ∈ observe e.cpu ((runTrace m a e).map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Returned e f ∧
      dataBytes viewer false (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr viewer ⟨false, addr a.epoch, 8⟩ ++
        filtAddr viewer ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩ ++
        loopReads m a viewer (blobScheduleCount m a.config) ∧
      dataBytes viewer true (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr viewer ⟨true, addr a.out, 8⟩ ++ filtAddr viewer ⟨true, addr (a.out + 8), 8⟩ ∧
      calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) = [] := by
  obtain ⟨_, hfit_e, _, hfit_c, _, hfit_o, _, _, hcnt, hasc⟩ := hent
  have ⟨_hts, hoff, hfetch, hload_prop, _hvalid⟩ := himg
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_prop]; exact hadm.loaded
  have hrip0 : e.cpu.rip = e.base + 0#64 := by rw [hadm.pc, hoff]
  have hrip0' : e.cpu.rip = e.base := by rw [hrip0]; simp
  have hlt0 : 0 < (argsList a).length := by simp [argsList, GetBlobParameters.argsList]
  have hlt1 : 1 < (argsList a).length := by simp [argsList, GetBlobParameters.argsList]
  have hlt2 : 2 < (argsList a).length := by simp [argsList, GetBlobParameters.argsList]
  have hrdi : e.cpu.regs.get .rdi = addr a.epoch := by simpa [argsList, GetBlobParameters.argsList, sysvArgRegs] using hadm.argValues 0 hlt0
  have hrsi : e.cpu.regs.get .rsi = addr a.config := by simpa [argsList, GetBlobParameters.argsList, sysvArgRegs] using hadm.argValues 1 hlt1
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by simpa [argsList, GetBlobParameters.argsList, sysvArgRegs] using hadm.argValues 2 hlt2
  have hbound_ge8 : 8 ≤ e.bound := by rw [hbound]; dsimp [spec, GetBlobParameters.spec, stackBytes]; omega
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound]; dsimp [spec, GetBlobParameters.spec, stackBytes]; omega
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload hrip0 rfl (by rw [bytes0_size]; decide)
  let s1 := X86.step i0 e.cpu
  obtain ⟨hl1, hm1, hr1, hdf1, hrax1, hreg1⟩ := step_i0 e.cpu hadm.live
  have hrip1 : s1.rip = e.base + 3#64 := by rw [hr1, hrip0']
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (hm1 ▸ hload) hrip1 rfl (by rw [bytes0_size]; decide)
  let s2 := X86.step i3 s1
  obtain ⟨hl2, hm2, hr2, hdf2, hrcx2, hreg2⟩ := step_i3 s1 hl1
  have hrip2 : s2.rip = e.base + 10#64 := by rw [hr2, hrip1, BitVec.add_assoc]; rfl
  have hrax2 : s2.regs.get .rax = BitVec.ofNat 64 (u64At m a.epoch) := by
    rw [hreg2 .rax (by decide), hrax1, hrdi]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.epoch hadm.memory hfit_e
  have hfit_cnt : Fits (a.config + blobScheduleCountOffset) 8 := by
    unfold Fits configSize blobScheduleCountOffset at *; omega
  have haddr_cnt : addr a.config + 0x190#64 = addr (a.config + blobScheduleCountOffset) :=
    addr_add_nat a.config blobScheduleCountOffset (by unfold Fits configSize blobScheduleCountOffset at *; omega)
  have hrsi1 : s1.regs.get .rsi = addr a.config := by rw [hreg1 .rsi (by decide), hrsi]
  have hrsi2 : s2.regs.get .rsi = addr a.config := by rw [hreg2 .rsi (by decide), hrsi1]
  have hrcx2_val : s2.regs.get .rcx = BitVec.ofNat 64 (blobScheduleCount m a.config) := by
    rw [hrcx2, hrsi1, haddr_cnt, hm1]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m _ hadm.memory hfit_cnt
  have hrdx2 : s2.regs.get .rdx = addr a.out := by rw [hreg2 .rdx (by decide), hreg1 .rdx (by decide), hrdx]
  have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
  have hsaved2 : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne : g ≠ .rax ∧ g ≠ .rcx := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hreg2 g hne.2, hreg1 g hne.1]
  obtain ⟨f, hrun_lp, hcl_lp, hrax_f, ho0_f, ho8_f, hunc_f, hdr_lp, hdw_lp, hca_lp, hst_lp, hret_f⟩ :=
    loop_eval e viewer incl m a himg hfit_c hfit_o hadm.dataApart hadm.returnCanonical hadm.stackFits hbound_ge8 hbound_lt hadm.stackApart
      (blobScheduleCount m a.config) hcnt s2 hl2 hrip2 (by rw [hm2, hm1]) (by rw [hdf2, hdf1, hadm.direction])
      hrax2 hrsi2 hrdx2 hrcx2_val hrsp2 hsaved2 (by rw [hm2, hm1]; exact hload) (by intro p; rw [hm2, hm1]; exact hadm.memory p)
  have hfold2 : List.foldl (fun st i => X86.step i st) e.cpu [i0, i3] = s2 := rfl
  have hobs2 : observe e.cpu [i0, i3] = [(e.cpu, i0), (s1, i3)] := rfl
  have hdr_tot : dataBytes viewer false (observe e.cpu ((runTrace m a e).map Prod.snd)) =
      filtAddr viewer ⟨false, addr a.epoch, 8⟩ ++
      filtAddr viewer ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩ ++
      loopReads m a viewer (blobScheduleCount m a.config) := by
    simp only [runTrace, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append, hfold2, hobs2, dataBytes_append, hdr_lp]
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i3,
      Ea.addr, Ea.offset, hrdi, hrsi1, haddr_cnt, filtAddr, List.append_assoc]
  have hdw_tot : dataBytes viewer true (observe e.cpu ((runTrace m a e).map Prod.snd)) =
      filtAddr viewer ⟨true, addr a.out, 8⟩ ++ filtAddr viewer ⟨true, addr (a.out + 8), 8⟩ := by
    simp only [runTrace, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append, hfold2, hobs2, dataBytes_append, hdw_lp]
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess, i0, i3]
  have hca_tot : calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) = [] := by
    simp only [runTrace, List.map_append, List.map_cons, List.map_nil]
    rw [observe_append, calls_append]
    have hfold : List.foldl (fun st i => X86.step i st) e.cpu [i0, i3] = s2 := rfl
    rw [hfold, hca_lp]
    simp [observe, calls, callName, i0, i3]
  refine ⟨f, ?_, ?_, hrax_f,ho0_f,ho8_f,hunc_f,?_, hret_f, hdr_tot, hdw_tot, hca_tot⟩
  · dsimp only [runTrace, List.cons_append, List.nil_append]
    exact rstep hadm.live hrip0' hf0 (rstep hl1 hrip1 hf3 hrun_lp)
  · simp only [runTrace, List.cons_append, List.nil_append]
    simpa [closes, isReturn, isCall, i0, i3] using hcl_lp

  · intro x hx
    simp only [runTrace,List.map_append,List.map_cons,List.map_nil] at hx
    rw [observe_append,hfold2,hobs2] at hx
    rcases List.mem_append.mp hx with pre|post
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at pre
      rcases pre with rfl|rfl
      · rfl
      · exact hreg1 .rsp (by decide)
    · exact hst_lp _ post

theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (himg : HasImage e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f, Run e.fetch e.cpu (runTrace m a e) f ∧ closes 0 (runTrace m a e) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f (runTrace m a e)) ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr e ⟨false, addr a.epoch, 8⟩ ++
        filtAddr e ⟨false, addr (a.config + blobScheduleCountOffset), 8⟩ ++
        loopReads m a e (blobScheduleCount m a.config) ∧
      dataBytes e true (observe e.cpu ((runTrace m a e).map Prod.snd)) =
        filtAddr e ⟨true, addr a.out, 8⟩ ++ filtAddr e ⟨true, addr (a.out + 8), 8⟩ ∧
      calls e (observe e.cpu ((runTrace m a e).map Prod.snd)) = [] := by
  have ⟨_,hfit_e,_,hfit_c,_,hfit_o,_,_,hcnt,hasc⟩ := hent
  obtain ⟨f,run,cl,hrax_f,ho0_f,ho8_f,hunc_f,stk,ret,hdr_tot,hdw_tot,hca_tot⟩ :=
    evalIn e e (fun _ h => h) m a hent himg hadm hbound
  refine ⟨f,run,cl,?_,ret,hdr_tot,hdw_tot,hca_tot⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [project]
      change GetBlobParameters.result m a (f.regs.get .rax).toNat f.mem.read
      rw [result_iff_scan hasc]
      exact ⟨hrax_f, ho0_f, ho8_f⟩
    · intro p hp
      dsimp only [project] at hp
      rw [hdw_tot] at hp
      left
      simp only [List.mem_append, filtAddr, List.mem_filter, DataAccess.addresses,
        List.mem_map, List.mem_range] at hp
      rcases hp with ⟨⟨j, hj, rfl⟩, _⟩ | ⟨⟨j, hj, rfl⟩, _⟩
      · rw [addr_add_nat a.out j (by unfold Fits at *; omega)]
        change Within a.out 16 (BitVec.ofNat 64 (a.out + j))
        dsimp only [Within]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]
        omega
      · rw [addr_add_nat (a.out + 8) j (by unfold Fits at *; omega)]
        change Within a.out 16 (BitVec.ofNat 64 (a.out + 8 + j))
        dsimp only [Within]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]
        omega
    · intro p hp
      dsimp only [project] at hp
      rw [hdr_tot] at hp
      rcases List.mem_append.mp hp with hp_pre | hp_lp
      · rcases List.mem_append.mp hp_pre with hp_ep | hp_cnt
        · left; left
          unfold filtAddr at hp_ep
          simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp_ep
          rcases hp_ep.1 with ⟨j, hj, rfl⟩
          rw [addr_add_nat a.epoch j (by unfold Fits at *; omega)]
          dsimp only [Within, addr, Lantern.Reference.addr]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at *; omega)]
          omega
        · left; right
          unfold filtAddr at hp_cnt
          simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range] at hp_cnt
          rcases hp_cnt.1 with ⟨j, hj, rfl⟩
          rw [addr_add_nat (a.config + blobScheduleCountOffset) j (by unfold Fits configSize blobScheduleCountOffset at *; omega)]
          dsimp only [Within, addr, Lantern.Reference.addr]
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits configSize blobScheduleCountOffset at *; omega)]
          unfold configSize blobScheduleCountOffset; omega
      · left; exact loopReads_readable m a e hfit_c (blobScheduleCount m a.config) hcnt p hp_lp
    · intro p hnw _ _
      exact hunc_f p hnw
    · intro hne
      dsimp only [project] at hne
      exact absurd hrax_f hne
    · intro _; rfl
    · intro c hc
      dsimp only [project] at hc
      rw [hca_tot] at hc
      cases hc
    · dsimp only [project]
      change stackUse e (observe e.cpu ((runTrace m a e).map Prod.snd)) ≤ 8
      refine stackUse_le_of_all e _ 8 fun x hmem_obs => ?_
      rw [stk _ hmem_obs]
      bv_omega
    · exact runTrace_length m a e hcnt
    · rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f (runTrace m a e), runTrace m a e, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem same_stack_eq {e₁ e₂ : Contract.Env} (hpub : SamePublic e₁ e₂) :
    ∀ p, Contract.stack e₁ p ↔ Contract.stack e₂ p := by
  intro p
  unfold Contract.stack Contract.stackLow
  rw [hpub.2.2.2.2.2.1, hpub.2.2.2.1]

private theorem same_code_eq {e₁ e₂ : Contract.Env} (hpub : SamePublic e₁ e₂) :
    ∀ p, Contract.code e₁ p ↔ Contract.code e₂ p := by
  intro p
  unfold Contract.code
  rw [hpub.1, hpub.2.1]

private theorem same_filtAddr {e₁ e₂ : Contract.Env} (hpub : SamePublic e₁ e₂) (acc : DataAccess) :
    filtAddr e₁ acc = filtAddr e₂ acc := by
  unfold filtAddr
  congr 1; funext p
  simp [same_stack_eq hpub p, same_code_eq hpub p]

private theorem readLE_eq_of_eq {m₁ m₂ : Lantern.Reference.Memory} (a : Nat) :
    ∀ w, (∀ j < w, m₁ (addr (a + j)) = m₂ (addr (a + j))) → readLE m₁ a w = readLE m₂ a w
  | 0, _ => rfl
  | w + 1, h => by
    simp only [readLE, byteAt]
    have h0 : m₁ (addr a) = m₂ (addr a) := by simpa using h 0 (by omega)
    have hrec : readLE m₁ (a + 1) w = readLE m₂ (a + 1) w := by
      apply readLE_eq_of_eq (a + 1) w
      intro j hj
      have := h (j + 1) (by omega)
      rwa [Nat.add_right_comm a 1 j, Nat.add_assoc a j 1]
    rw [h0, hrec]

private theorem u64At_eq_of_within {m₁ m₂ : Lantern.Reference.Memory} {base n a : Nat}
    (hfit : Fits base n) (ha : base ≤ a ∧ a + 8 ≤ base + n)
    (heq : ∀ p, Within base n p → m₁ p = m₂ p) :
    u64At m₁ a = u64At m₂ a := by
  apply readLE_eq_of_eq a 8
  intro j hj
  apply heq (addr (a + j))
  unfold Within
  unfold Fits at hfit
  change base ≤ (BitVec.ofNat 64 (a + j)).toNat ∧ (BitVec.ofNat 64 (a + j)).toNat < base + n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

def controlExecution (e : Contract.Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ pcs = tr.map Prod.fst

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      spec.entry m a → spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, spec.readable m a p → ¬spec.secret m a p → m p = n p) →
      controlExecution e f xs → controlExecution d g ys → xs = ys := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec ⟨tr₁, hrun₁, hcl₁, hproj₁⟩ ⟨tr₂, hrun₂, hcl₂, hproj₂⟩
  subst r₁ r₂
  obtain ⟨f₁', hrun₁', hcl₁', _, _, hdr₁, hdw₁, hca₁⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', hrun₂', hcl₂', _, _, hdr₂, hdw₂, hca₂⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
  have hm_eq : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun hc => hc)
  have hfit_e := hent1.2.1
  have hfit_c := hent1.2.2.2.1
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_within hfit_e ⟨Nat.le_refl _, Nat.le_refl _⟩ fun p hp => hm_eq p (Or.inl hp)
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleCountOffset; omega, by unfold blobScheduleCountOffset configSize; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hbase : e₁.base = e₂.base := hpub.1
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryEpoch m₁ a.config i = blobEntryEpoch m₂ a.config i := fun i hi => by
    have hcnt1 := hent1.2.2.2.2.2.2.2.2.1
    exact u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleOffset; omega,
       by unfold blobScheduleOffset blobScheduleMax configSize at *; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hloop_eq : ∀ k, k ≤ blobScheduleCount m₁ a.config →
      loopTrace m₁ a e₁ k = loopTrace m₂ a e₂ k ∧
      loopReads m₁ a e₁ k = loopReads m₂ a e₂ k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · simp [loopTrace, epilogueTrace, hbase]
      · simp [loopReads, same_filtAddr hpub]
    | succ k ihk =>
      intro hk
      have ih := ihk (by omega)
      have he_k := hentry_eq k hk
      simp only [loopTrace, loopReads, hep_eq, he_k, hbase, same_filtAddr hpub]
      split
      · simp [epilogueTrace, hbase]
      · rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
  have hlt := hloop_eq (blobScheduleCount m₁ a.config) (Nat.le_refl _)
  have htr_eq : runTrace m₁ a e₁ = runTrace m₂ a e₂ := by
    unfold runTrace
    rw [hcnt_eq] at hlt ⊢
    rw [hbase, hlt.1]
  rw [htr_eq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hnonsec ⟨tr₁, hrun₁, hcl₁, hproj₁⟩ ⟨tr₂, hrun₂, hcl₂, hproj₂⟩
  obtain ⟨f₁', hrun₁', hcl₁', _, _, hdr₁, hdw₁, hca₁⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', hrun₂', hcl₂', _, _, hdr₂, hdw₂, hca₂⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
  rw [hproj₁, hproj₂]
  have hm_eq : ∀ p, spec.readable m₁ a p → m₁ p = m₂ p := fun p hp => hnonsec p hp (fun hc => hc)
  have hfit_e := hent1.2.1
  have hfit_c := hent1.2.2.2.1
  have hep_eq : u64At m₁ a.epoch = u64At m₂ a.epoch :=
    u64At_eq_of_within hfit_e ⟨Nat.le_refl _, Nat.le_refl _⟩ fun p hp => hm_eq p (Or.inl hp)
  have hcnt_eq : blobScheduleCount m₁ a.config = blobScheduleCount m₂ a.config :=
    u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleCountOffset; omega, by unfold blobScheduleCountOffset configSize; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hbase : e₁.base = e₂.base := hpub.1
  have hentry_eq : ∀ i, i < blobScheduleCount m₁ a.config →
      blobEntryEpoch m₁ a.config i = blobEntryEpoch m₂ a.config i := fun i hi => by
    have hcnt1 := hent1.2.2.2.2.2.2.2.2.1
    exact u64At_eq_of_within hfit_c
      ⟨by unfold blobScheduleOffset; omega,
       by unfold blobScheduleOffset blobScheduleMax configSize at *; omega⟩
      fun p hp => hm_eq p (Or.inr hp)
  have hloop_eq : ∀ k, k ≤ blobScheduleCount m₁ a.config →
      loopTrace m₁ a e₁ k = loopTrace m₂ a e₂ k ∧
      loopReads m₁ a e₁ k = loopReads m₂ a e₂ k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · simp [loopTrace, epilogueTrace, hbase]
      · simp [loopReads, same_filtAddr hpub]
    | succ k ihk =>
      intro hk
      have ih := ihk (by omega)
      have he_k := hentry_eq k hk
      simp only [loopTrace, loopReads, hep_eq, he_k, hbase, same_filtAddr hpub]
      split
      · simp [epilogueTrace, hbase]
      · rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩
  have hlt := hloop_eq (blobScheduleCount m₁ a.config) (Nat.le_refl _)
  have htr_eq : runTrace m₁ a e₁ = runTrace m₂ a e₂ := by
    unfold runTrace
    rw [hcnt_eq] at hlt ⊢
    rw [hbase, hlt.1]
  have hlr_eq : loopReads m₁ a e₁ (blobScheduleCount m₁ a.config) =
      loopReads m₂ a e₂ (blobScheduleCount m₂ a.config) := by
    rw [← hcnt_eq]; exact hlt.2
  dsimp only [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hdr₁, hdr₂, same_filtAddr hpub, same_filtAddr hpub, hlr_eq]
  · rw [hdw₁, hdw₂, same_filtAddr hpub, same_filtAddr hpub]
  · rw [hca₁, hca₂]
  · rw [htr_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x30000, 0x40000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.epoch)).set .rsi (addr a.config)).set .rdx (addr a.out))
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
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hcnt0 : blobScheduleCount mem.read a.config = 0 := by decide
  refine ⟨e, mem.read, a, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits; decide, by decide, by unfold Fits configSize; decide,
      by decide, by unfold Fits; decide, by unfold Apart; dsimp [a]; omega,
      by unfold Apart configSize; dsimp [a]; omega, ?_, ?_⟩
    · rw [hcnt0]; decide
    · intro i j hij hj; rw [hcnt0] at hj; omega
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          simp only [argsList, GetBlobParameters.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 => simp [argsList, GetBlobParameters.argsList] at hi; omega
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
          · change ¬(p - 0x1000#64).toNat < 77; bv_omega
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> dsimp [a, configSize] at h1 h2 <;> omega
          · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
        dataApart := fun p ⟨h1, h2⟩ => by
          change ¬(p - 0x1000#64).toNat < 77
          dsimp [a] at h1 h2; bv_omega
        codePerm := fun p hp => ⟨Or.inl hp, hp⟩
        stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
        readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
        writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_get_blob_parameters

namespace Lantern.X86_64.lantern_get_blob_parameters

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetBlobParameters.Args :=
  Lantern.Proofs.X86_64.lantern_get_blob_parameters.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetBlobParameters.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_blob_parameters.stepBound

theorem equal :
    Lantern.Reference.GetBlobParameters.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_blob_parameters.equal

theorem publicTrace :
    Lantern.Reference.GetBlobParameters.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_blob_parameters.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetBlobParameters.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_blob_parameters.nonVacuity

theorem controlTrace :
    ∀ (e d : machine.Env) (m n : Lantern.Reference.Memory) (a : Lantern.Reference.GetBlobParameters.Args)
      (f g : machine.Final) (xs ys : List Lantern.Reference.Address),
      Lantern.Reference.GetBlobParameters.spec.entry m a → Lantern.Reference.GetBlobParameters.spec.entry n a →
      machine.admissible e m a → machine.admissible d n a → machine.samePublic e d →
      (∀ p, Lantern.Reference.GetBlobParameters.spec.readable m a p → ¬Lantern.Reference.GetBlobParameters.spec.secret m a p → m p = n p) →
      Lantern.Proofs.X86_64.lantern_get_blob_parameters.controlExecution e f xs → Lantern.Proofs.X86_64.lantern_get_blob_parameters.controlExecution d g ys → xs = ys :=
  Lantern.Proofs.X86_64.lantern_get_blob_parameters.controlTrace

end Lantern.X86_64.lantern_get_blob_parameters
