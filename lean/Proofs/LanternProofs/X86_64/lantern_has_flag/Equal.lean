import LanternReference.HasFlag
import LanternModels.X86_64.lantern_has_flagImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_has_flag` on x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0)
across forks `altair`..`gloas` and presets `mainnet`/`minimal`, covering all 7 guarantee groups
of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_has_flag

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_has_flag
open Lantern.Reference
open Lantern.Reference.HasFlag
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.HasFlag.spec

abbrev argsList := Lantern.Reference.HasFlag.argsList

private def i0  : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi }), 3⟩
private def i6  : Instr := ⟨.shift .shr .d (.reg .rax false) .cl, 2⟩
private def i8  : Instr := ⟨.bin .and .d (.reg .rax false) (.imm 1#64), 3⟩
private def i11 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩
private def i14 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i16 : Instr := ⟨.ret, 1⟩

def instrAt (off : Nat) : Option Instr :=
  match off with
  | 0  => some i0
  | 3  => some i3
  | 6  => some i6
  | 8  => some i8
  | 11 => some i11
  | 14 => some i14
  | 16 => some i16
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

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

private theorem bytes0_size : bytes0.size = 17 := by decide

/-! ## Per-Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i0 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (s.mem.readSize .b (s.regs.get .rdi)).setWidth 64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i0 s =
      (s.setReg .d .rax (Value.zext .b (s.mem.readSize .b (s.regs.get .rdi)))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i0, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  have hzext : Value.trunc .d (Value.zext .b (s.mem.readSize .b (s.regs.get .rdi))) =
      (s.mem.readSize .b (s.regs.get .rdi)).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have h1byte : s.mem.readSize .b (s.regs.get .rdi) = (s.mem.read (s.regs.get .rdi)).setWidth 64 := by
      simp [Mem.readSize, Mem.readN, Size.bytes]
    rw [h1byte]
    have hlt : (s.mem.read (s.regs.get .rdi)).toNat < 256 := (s.mem.read _).isLt
    have hsw : ((s.mem.read (s.regs.get .rdi)).setWidth 64).toNat = (s.mem.read (s.regs.get .rdi)).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    simp only [Value.zext, Value.trunc, Size.mask, BitVec.toNat_and, hsw]
    change (((s.mem.read (s.regs.get .rdi)).toNat &&& 255) &&& 4294967295) =
      ((s.mem.read (s.regs.get .rdi)).setWidth 64).toNat
    rw [hsw, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hlt, show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, hzext, Regs.get_set_same]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i3 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rcx = s.mem.readSize .q (s.regs.get .rsi) ∧
    (∀ g, g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i3 s =
      (s.setReg .q .rcx (s.mem.readSize .q (s.regs.get .rsi))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i6 (s : Cpu) (hlive : s.ms = none)
    (hk : (s.regs.get .rcx).toNat < 8) :
    let s' := X86.step i6 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = Value.trunc .d (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have h1 : (((s.regs.get .rcx &&& 255#64).setWidth 8)).toNat = (s.regs.get .rcx).toNat := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#64 : Val).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hcnt : Flags.shiftCount .d ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = (s.regs.get .rcx).toNat := by
    simp only [Flags.shiftCount, Value.trunc, Size.mask]
    change (((s.regs.get .rcx &&& 255#64).setWidth 8)).toNat % 32 = (s.regs.get .rcx).toNat
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  by_cases hz : (s.regs.get .rcx).toNat = 0
  · have heq : X86.step i6 s =
        (s.setReg .d .rax
          (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat)).setRip (s.rip + 2#64) := by
      simp only [X86.step, hstop, i6, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Bool.false_eq_true, ite_false]
      rw [hcnt]
      simp [hz]
    rw [heq]
    refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
    · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Regs.get_set_same]
    · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]
  · have heq : X86.step i6 s =
        ((s.undefBit.2.undefBit.2.undefBit.2.setFlags
          (Flags.shiftFlags .shr .d (Value.trunc .d (s.regs.get .rax))
            (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat)
            (s.regs.get .rcx).toNat s.undefBit.1 s.undefBit.2.undefBit.1
            s.undefBit.2.undefBit.2.undefBit.1 s.flags)).setReg .d .rax
          (Value.trunc .d (s.regs.get .rax) >>> (s.regs.get .rcx).toNat)).setRip
          (s.rip + 2#64) := by
      simp only [X86.step, hstop, i6, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Bool.false_eq_true, ite_false]
      rw [hcnt]
      simp [hz, Cpu.undefBit, Cpu.setFlags]
    rw [heq]
    refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
    · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Regs.get_set_same]
    · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = Value.trunc .d (Value.trunc .d (s.regs.get .rax) &&& 1#64) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax &&& Value.trunc .d 1#64))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax &&& Value.trunc .d 1#64))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i8, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  have h1 : Value.trunc .d 1#64 = 1#64 := by decide
  rw [h1]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Cpu.getReg, Regs.get_set_same]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i11 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i11 s =
      (s.writeMem .q (s.regs.get .rdx) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i11, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i14 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i14 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i14 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i14, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i16 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i16 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i16, Op.lockIllegal, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

/-! ## Value Equality Between Machine Result and `Lantern.Reference.HasFlag.hasFlagBool` -/

private theorem trunc_d_trunc_d (x : Val) : Value.trunc .d (Value.trunc .d x) = Value.trunc .d x := by
  apply BitVec.eq_of_toNat_eq
  rw [Value.trunc, Value.trunc, BitVec.toNat_and, BitVec.toNat_and, Nat.and_assoc, Nat.and_self]

private theorem out_val_eq (b : BitVec 8) (k : Nat) (_hk : k < 8) :
    Value.trunc .d (Value.trunc .d (Value.trunc .d (b.setWidth 64) >>> k) &&& 1#64) =
      BitVec.ofNat 64 (if decide (((b.toNat >>> k) &&& 1) = 1) then 1 else 0) := by
  have hb : b.toNat < 256 := b.isLt
  have hmask32 : (Size.mask .d).toNat = 2 ^ 32 - 1 := by decide
  have h1 : (b.setWidth 64).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have h2 : Value.trunc .d (b.setWidth 64) = b.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [Value.trunc, BitVec.toNat_and, hmask32, Nat.and_two_pow_sub_one_eq_mod, h1,
      Nat.mod_eq_of_lt (by omega)]
  rw [h2]
  have h3 : (b.setWidth 64 >>> k).toNat = b.toNat >>> k := by
    rw [BitVec.toNat_ushiftRight, h1]
  have h4 : (b.toNat >>> k) < 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
  have h5 : Value.trunc .d (b.setWidth 64 >>> k) = b.setWidth 64 >>> k := by
    apply BitVec.eq_of_toNat_eq
    rw [Value.trunc, BitVec.toNat_and, hmask32, Nat.and_two_pow_sub_one_eq_mod, h3,
      Nat.mod_eq_of_lt (by omega)]
  rw [h5]
  apply BitVec.eq_of_toNat_eq
  rw [Value.trunc, BitVec.toNat_and, BitVec.toNat_and, hmask32, Nat.and_two_pow_sub_one_eq_mod,
    h3, show (1#64 : Val).toNat = 1 from rfl]
  have hmod1 : ((b.toNat >>> k) &&& 1) < 2 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : ((b.toNat >>> k) &&& 1) < 2 ^ 32)]
  by_cases hbit : ((b.toNat >>> k) &&& 1) = 1
  · simp [hbit]
  · have hz : ((b.toNat >>> k) &&& 1) = 0 := by omega
    simp [hz]

/-! ## Execution & Trace Proofs -/

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        ([addr a.flags] ++ (List.range 8).map fun j => addr a.flagIndex + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).writes =
        ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
          (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps = 7 := by
  rcases hfix with ⟨htext, hfetch, hload, heoff, _⟩
  rcases hent with ⟨hfitF, _, hfitI, hidxLt, _, hfitO, hapF, hapI⟩
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, heoff]
  have hrdi : e.cpu.regs.get .rdi = addr a.flags := by
    simpa [argsList, HasFlag.argsList, sysvArgRegs] using
      hadm.argValues 0 (by simp [argsList, HasFlag.argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.flagIndex := by
    simpa [argsList, HasFlag.argsList, sysvArgRegs] using
      hadm.argValues 1 (by simp [argsList, HasFlag.argsList])
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, HasFlag.argsList, sysvArgRegs] using
      hadm.argValues 2 (by simp [argsList, HasFlag.argsList])
  have hlive0 : e.cpu.ms = none := hadm.live
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hrip0 rfl (by rw [bytes0_size]; decide)
  -- Step 0: movzbl (%rdi), %eax
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, X86.step i0 e.cpu = s1 := ⟨_, rfl⟩
  have hs1 := step_i0 e.cpu hlive0
  dsimp only at hs1; rw [hs1_eq] at hs1
  have hrip1 : s1.rip = e.base + BitVec.ofNat 64 3 := by
    rw [hs1.2.2.1, hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf1 : e.fetch s1 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (hs1.2.1 ▸ hload0) hrip1 rfl (by rw [bytes0_size]; decide)
  -- Step 1: mov (%rsi), %rcx
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, X86.step i3 s1 = s2 := ⟨_, rfl⟩
  have hs2 := step_i3 s1 hs1.1
  dsimp only at hs2; rw [hs2_eq] at hs2
  have hrip2 : s2.rip = e.base + BitVec.ofNat 64 6 := by
    rw [hs2.2.2.1, hrip1, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf2 : e.fetch s2 = some i6 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 6 i6
      (hs2.2.1 ▸ hs1.2.1 ▸ hload0) hrip2 rfl (by rw [bytes0_size]; decide)
  have hrcx2 : s2.regs.get .rcx = BitVec.ofNat 64 (u64At m a.flagIndex) := by
    rw [hs2.2.2.2.2.1, hs1.2.1, hs1.2.2.2.2.2 _ (by decide), hrsi]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.flagIndex hadm.memory hfitI
  have hrcx2_nat : (s2.regs.get .rcx).toNat = u64At m a.flagIndex := by
    rw [hrcx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a.flagIndex)]
  have hrax2 : s2.regs.get .rax = (m (addr a.flags)).setWidth 64 := by
    rw [hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.1, hrdi]
    simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.zero_shiftLeft, BitVec.zero_or,
      hadm.memory (addr a.flags)]
  -- Step 2: shr %cl, %eax
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, X86.step i6 s2 = s3 := ⟨_, rfl⟩
  have hs3 := step_i6 s2 hs2.1 (hrcx2_nat ▸ hidxLt)
  dsimp only at hs3; rw [hs3_eq] at hs3
  have hrip3 : s3.rip = e.base + BitVec.ofNat 64 8 := by
    rw [hs3.2.2.1, hrip2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf3 : e.fetch s3 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 8 i8
      (hs3.2.1 ▸ hs2.2.1 ▸ hs1.2.1 ▸ hload0) hrip3 rfl (by rw [bytes0_size]; decide)
  -- Step 3: and $1, %eax
  obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, X86.step i8 s3 = s4 := ⟨_, rfl⟩
  have hs4 := step_i8 s3 hs3.1
  dsimp only at hs4; rw [hs4_eq] at hs4
  have hrip4 : s4.rip = e.base + BitVec.ofNat 64 11 := by
    rw [hs4.2.2.1, hrip3, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf4 : e.fetch s4 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s4 11 i11
      (hs4.2.1 ▸ hs3.2.1 ▸ hs2.2.1 ▸ hs1.2.1 ▸ hload0) hrip4 rfl (by rw [bytes0_size]; decide)
  have hbool_nat :
      (if hasFlagBool m a then 1 else 0) =
        if decide (((m (addr a.flags)).toNat >>> u64At m a.flagIndex &&& 1) = 1) then 1 else 0 := by
    rw [hasFlagBool_eq m a hidxLt]; rfl
  have hrax4 : s4.regs.get .rax = BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0) := by
    rw [hs4.2.2.2.2.1, hs3.2.2.2.2.1, trunc_d_trunc_d, hrax2, hrcx2_nat, hbool_nat]
    exact out_val_eq (m (addr a.flags)) (u64At m a.flagIndex) hidxLt
  have hrdx4 : s4.regs.get .rdx = addr a.out := by
    rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide),
      hs1.2.2.2.2.2 _ (by decide), hrdx]
  -- Step 4: mov %rax, (%rdx)
  obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, X86.step i11 s4 = s5 := ⟨_, rfl⟩
  have hs5 := step_i11 s4 hs4.1
  dsimp only at hs5; rw [hs5_eq] at hs5
  have hmem5 : s5.mem = e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0)) := by
    rw [hs5.2.1, hrdx4, hrax4, hs4.2.1, hs3.2.1, hs2.2.1, hs1.2.1]
  have hload5 : bytesLoaded bytes0 e.base s5.mem := by
    rw [hmem5]
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    rw [writeSize_q_unchanged e.cpu.mem a.out _ hfitO _ (by
      intro hw
      apply hadm.dataApart _ hw
      unfold code
      rw [htext, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by rw [bytes0_size]; decide))]
      exact k.isLt)]
    exact (hload0.2 k).2
  have hrip5 : s5.rip = e.base + BitVec.ofNat 64 14 := by
    rw [hs5.2.2.1, hrip4, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf5 : e.fetch s5 = some i14 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s5 14 i14 hload5 hrip5 rfl (by rw [bytes0_size]; decide)
  -- Step 5: xor %eax, %eax
  obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, X86.step i14 s5 = s6 := ⟨_, rfl⟩
  have hs6 := step_i14 s5 hs5.1
  dsimp only at hs6; rw [hs6_eq] at hs6
  have hrip6 : s6.rip = e.base + BitVec.ofNat 64 16 := by
    rw [hs6.2.2.1, hrip5, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hf6 : e.fetch s6 = some i16 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s6 16 i16 (hs6.2.1 ▸ hload5) hrip6 rfl (by rw [bytes0_size]; decide)
  -- Step 6: ret
  have hrsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs6.2.2.2.2.2 _ (by decide), hs5.2.2.2.2 _, hs4.2.2.2.2.2 _ (by decide),
      hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
  have hret_addr6 : s6.mem.readSize .q (s6.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrsp6, hs6.2.1, hmem5]
    show (e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0))).readSize
        .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
    have hstk : ∀ p, (∃ j < 8, p = e.cpu.regs.get .rsp + BitVec.ofNat 64 j) → stack e p := by
      rintro p ⟨j, hj, rfl⟩
      unfold stack stackLow
      rw [hbound]
      change ((e.cpu.regs.get .rsp + BitVec.ofNat 64 j) -
        (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      have h8 : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
        rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
      rw [h8, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact hj
    have hread_rsp : ∀ j < 8, (e.cpu.mem.writeN (addr a.out)
        (BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0)) 8).read
        (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      apply writeN_read_outside_within e.cpu.mem _ 8 a.out hfitO _
      intro hw
      exact (hadm.stackApart _ (hstk _ ⟨j, hj, rfl⟩)).2.2 hw
    have hreadN_eq : ∀ (k : Nat) (_hk : k ≤ 8) (baseP : Val),
        (∀ j < k, (e.cpu.mem.writeN (addr a.out)
          (BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0)) 8).read (baseP + BitVec.ofNat 64 j) =
          e.cpu.mem.read (baseP + BitVec.ofNat 64 j)) →
        (e.cpu.mem.writeN (addr a.out)
          (BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0)) 8).readN baseP k =
          e.cpu.mem.readN baseP k := by
      intro k hk
      induction k with
      | zero => intro _ _; rfl
      | succ k' ih =>
        intro baseP hpt
        unfold Mem.readN
        have h0 := hpt 0 (Nat.zero_lt_succ k')
        simp only [BitVec.add_zero] at h0
        rw [h0, ih (by omega) (baseP + 1) fun j hj => by
          rw [BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
            ← BitVec.ofNat_add, show 1 + j = j + 1 by omega]
          exact hpt (j + 1) (Nat.succ_lt_succ hj)]
    simp only [Mem.readSize, Mem.writeSize, Size.bytes]
    exact hreadN_eq 8 (Nat.le_refl 8) (e.cpu.regs.get .rsp) hread_rsp
  obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, X86.step i16 s6 = s7 := ⟨_, rfl⟩
  have hs7 := step_ret s6 hs6.1 (hret_addr6 ▸ hadm.returnCanonical)
  dsimp only at hs7; rw [hs7_eq] at hs7
  -- Build Run and closes
  let trace : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i6), (s3.rip, i8), (s4.rip, i11), (s5.rip, i14), (s6.rip, i16)]
  have hrun : Run e.fetch e.cpu trace s7 := by
    refine .step hlive0 hf0 ?_
    rw [hs1_eq]
    refine .step hs1.1 hf1 ?_
    rw [hs2_eq]
    refine .step hs2.1 hf2 ?_
    rw [hs3_eq]
    refine .step hs3.1 hf3 ?_
    rw [hs4_eq]
    refine .step hs4.1 hf4 ?_
    rw [hs5_eq]
    refine .step hs5.1 hf5 ?_
    rw [hs6_eq]
    refine .step hs6.1 hf6 ?_
    rw [hs7_eq]
    exact .nil s7
  have hcl : closes 0 trace = true := rfl
  have hobs : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i8), (s4, i11), (s5, i14), (s6, i16)] := by
    dsimp [trace, List.map]
    rw [observe, hs1_eq, observe, hs2_eq, observe, hs3_eq, observe, hs4_eq,
      observe, hs5_eq, observe, hs6_eq, observe, observe]
  have hs1_rsi : s1.regs.get .rsi = addr a.flagIndex := by
    rw [hs1.2.2.2.2.2 _ (by decide), hrsi]
  have hreads_eq : (project e s7 trace).reads =
      ([addr a.flags] ++ (List.range 8).map fun j => addr a.flagIndex + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    dsimp only [project]; rw [hobs]
    have hobs_split : [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i8), (s4, i11), (s5, i14), (s6, i16)] =
        [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i8), (s4, i11), (s5, i14)] ++ [(s6, i16)] := rfl
    rw [hobs_split, dataBytes_append]
    have hret_nil : dataBytes e false [(s6, i16)] = [] := by
      simpa [dataBytes, accessList] using
        (ret_accesses_filtered e s6 i16 rfl (by rw [hbound]; simp [spec, HasFlag.spec])
          (by rw [hbound]; simp [spec, HasFlag.spec]) hrsp6).1
    rw [hret_nil, List.append_nil]
    simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
      Size.bytes, Ea.addr, Ea.offset, i0, i3, i6, i8, i11, i14,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.getD_some,
      hrdi, hs1_rsi]
    congr 1
    simp [DataAccess.addresses]
  have hwrites_eq : (project e s7 trace).writes =
      ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
        (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
    dsimp only [project]; rw [hobs]
    simp only [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
      Size.bytes, Ea.addr, Ea.offset, i0, i3, i6, i8, i11, i14, i16,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.getD_some,
      hrdx4]
    congr 1
    simp [DataAccess.addresses]
  have hcalls_nil : (project e s7 trace).calls = [] := by
    dsimp only [project]; rw [hobs]
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hsteps_eq : (project e s7 trace).steps = 7 := rfl
  refine ⟨s7, trace, hrun, hcl, ?_, ?_, hreads_eq, hwrites_eq, hcalls_nil, hsteps_eq⟩
  · -- Guarantees
    have hafter : s7.mem.read =
        (e.cpu.mem.writeN (addr a.out) (BitVec.ofNat 64 (if hasFlagBool m a then 1 else 0)) 8).read := by
      rw [hs7.2.1, hs6.2.1, hmem5]; rfl
    have hres : spec.result m a (s7.regs.get .rax).toNat s7.mem.read := by
      have hrax7 : (s7.regs.get .rax).toNat = 0 := by
        rw [hs7.2.2.2.2.2 _ (by decide), hs6.2.2.2.2.1]; rfl
      refine ⟨hrax7, by split <;> decide, ?_⟩
      rw [hafter]
      unfold u64At
      rw [readLE_write8 e.cpu.mem a.out _ hfitO, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by split <;> decide)]
    have hframe : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p → ¬stack e p → s7.mem.read p = m p := by
      intro p hnw _ _
      rw [hafter, writeN_read_outside_within e.cpu.mem _ 8 a.out hfitO p hnw, hadm.memory p]
    have hreads : ∀ p ∈ (project e s7 trace).reads,
        spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [hreads_eq] at hp
      simp only [List.mem_filter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hp
      rcases hp.1 with rfl | ⟨j, hj, rfl⟩
      · left; left; exact within_of_add hfitF (by decide : 0 < 1) |> fun hw => by simpa using hw
      · left; right; exact within_of_add hfitI hj
    have hwrites : ∀ p ∈ (project e s7 trace).writes,
        spec.writable m a p ∨ spec.resourceFootprint m a p := by
      intro p hp
      rw [hwrites_eq] at hp
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
      rcases hp.1 with ⟨j, hj, rfl⟩
      exact Or.inl (within_of_add hfitO hj)
    have hcalls : ∀ c ∈ (project e s7 trace).calls, c ∈ spec.callees := by
      intro c hc
      rw [hcalls_nil] at hc; cases hc
    have hstack : (project e s7 trace).stack ≤ spec.stackBound .x86_64 m a := by
      dsimp only [project]; rw [hobs, ← hbound]
      apply stackUse_le_of_all
      intro x hx
      have hrsp_eq : ∀ y ∈ [(e.cpu, i0), (s1, i3), (s2, i6), (s3, i8), (s4, i11), (s5, i14), (s6, i16)],
          y.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact hs1.2.2.2.2.2 _ (by decide)
        · rw [hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
        · rw [hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
        · rw [hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide), hs2.2.2.2.2.2 _ (by decide),
            hs1.2.2.2.2.2 _ (by decide)]
        · rw [hs5.2.2.2.2 _, hs4.2.2.2.2.2 _ (by decide), hs3.2.2.2.2.2 _ (by decide),
            hs2.2.2.2.2.2 _ (by decide), hs1.2.2.2.2.2 _ (by decide)]
        · exact hrsp6
      rw [hrsp_eq x hx, BitVec.add_comm, BitVec.add_sub_cancel, hbound]
      simp [spec, HasFlag.spec]
    exact
      { result := hres
        writes := hwrites
        reads := hreads
        unchanged := hframe
        rollback := fun _ _ hs => False.elim hs
        noFailedEffects := fun hne => by
          exfalso; apply hne
          change (s7.regs.get .rax).toNat = 0
          rw [hs7.2.2.2.2.2 _ (by decide), hs6.2.2.2.2.1]; rfl
        calls := hcalls
        stack := hstack
        steps := by dsimp [project, stepBound]; exact Nat.le_refl 7
        effects := rfl }
  · -- Returned
    refine ⟨hs7.2.2.1.trans hret_addr6, hs7.2.2.2.2.1.trans (congrArg (· + 8) hrsp6), ?_, ?_⟩
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hne : g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rsp := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs7.2.2.2.2.2 _ hne.2.2, hs6.2.2.2.2.2 _ hne.1, hs5.2.2.2.2 _,
        hs4.2.2.2.2.2 _ hne.1, hs3.2.2.2.2.2 _ hne.1, hs2.2.2.2.2.2 _ hne.2.1,
        hs1.2.2.2.2.2 _ hne.1]
    · rw [hs7.2.2.2.1, hs6.2.2.2.1, hs5.2.2.2.1, hs4.2.2.2.1, hs3.2.2.2.1, hs2.2.2.2.1,
        hs1.2.2.2.1, hadm.direction]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _, _, _, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub _ ⟨tr₁, hr₁, hc₁, hproj₁⟩ ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨f₁', tr₁', hrun₁, hcl₁, _, _, hreads₁, hwrites₁, hcalls₁, hsteps₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f₂', tr₂', hrun₂, hcl₂, _, _, hreads₂, hwrites₂, hcalls₂, hsteps₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hrun₁ hcl₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hrun₂ hcl₂
  let e1 : Env := e₁
  let e2 : Env := e₂
  have hstk_eq : ∀ p, stack e1 p ↔ stack e2 p := by
    intro p
    dsimp only [e1, e2, stack, stackLow]
    rw [hpub.2.2.2.1, hpub.2.2.2.2.2.1]
  have hcode_eq : ∀ p, code e1 p ↔ code e2 p := by
    intro p
    dsimp only [e1, e2, code]
    rw [hpub.1, hpub.2.1]
  have hfilt : (fun p => !(decide (stack e1 p)) && !(decide (code e1 p))) =
      (fun p => !(decide (stack e2 p)) && !(decide (code e2 p))) := by
    funext p
    congr 1
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hstk_eq p))
    · exact congrArg (fun b => !b) (decide_eq_decide.mpr (hcode_eq p))
  rw [hproj₁, hproj₂]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hreads₁, hreads₂, hfilt]
  · rw [hwrites₁, hwrites₂, hfilt]
  · rw [hcalls₁, hcalls₂]
  · rfl
  · rw [hsteps₁, hsteps₂]

private theorem readLE_zero_of (m : Lantern.Reference.Memory) (a : Nat) :
    ∀ n, (∀ j < n, m (addr (a + j)) = 0#8) → readLE m a n = 0
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : (byteAt m a).toNat = 0 := by
      have hm0 := h 0 (Nat.zero_lt_succ n)
      simp only [Nat.add_zero] at hm0
      simp [byteAt, hm0]
    have hrest : readLE m (a + 1) n = 0 :=
      readLE_zero_of m (a + 1) n fun j hj => by
        rw [Nat.add_assoc]; exact h (1 + j) (by omega)
    simp [readLE, h0, hrest]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((((({} : Regs).set .rsp rsp).set .rdi (addr a.flags)).set .rsi (addr a.flagIndex)).set .rdx (addr a.out))
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun _ => True
      writable := fun p => (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8 ∨ spec.writable mem.read a p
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
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hflag0 : u64At mem.read a.flagIndex = 0 := by
    apply readLE_zero_of mem.read a.flagIndex 8
    intro j hj
    change (mkCodeMem base bytes0).read (addr (0x20100 + j)) = 0#8
    have hout : ¬(addr (0x20100 + j) - base).toNat < bytes0.size := by
      rw [bytes0_size]; change ¬(addr (0x20100 + j) - 0x1000#64).toNat < 17; bv_omega
    simp only [Mem.read, mkCodeMem]
    rw [List.find?_eq_none.mpr]
    · rfl
    · rintro ⟨k, v⟩ hk heq
      simp only [List.mem_map, List.mem_finRange] at hk
      rcases hk with ⟨i, _, hi⟩
      have hkeq : k = base + BitVec.ofNat 64 i.val := (Prod.mk.inj hi).1.symm
      have hbeq : k == addr (0x20100 + j) := heq
      rw [beq_iff_eq] at hbeq
      apply hout
      rw [← hbeq, hkeq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by rw [bytes0_size]; decide))]
      exact i.isLt
  refine ⟨e, mem.read, a, ⟨by unfold Fits; decide, by decide, by unfold Fits; decide,
    by rw [hflag0]; decide, by decide, by unfold Fits; decide,
    by unfold Apart; dsimp [a]; omega, by unfold Apart; dsimp [a]; omega⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by
        unfold argsList HasFlag.argsList at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList, HasFlag.argsList] at hi; omega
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
        · change ¬(p - 0x1000#64).toNat < 17; bv_omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> (dsimp [a] at h1 h2; omega)
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 17
        dsimp [a] at h1 h2; bv_omega
      codePerm := fun p hp => ⟨trivial, hp⟩
      stackPerm := fun p hp => ⟨trivial, Or.inl hp⟩
      readPerm := fun _ _ => trivial
      writePerm := fun p hp => ⟨trivial, Or.inr hp⟩ }

end Lantern.X86_64.lantern_has_flag
