import LanternReference.GetCurrentSlot
import LanternModels.X86_64.lantern_get_current_slotImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
Formal verification of `lantern_get_current_slot` on x86-64
(`x86-64-v1`, System V AMD64 psABI 1.0) across all 8 forks (`phase0`..`gloas`),
both presets (`mainnet`, `minimal`), and all 3 supported OSes (`linux`, `windows`, `macos`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.X86_64.lantern_get_current_slot

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_current_slot
open Lantern.Reference
open Lantern.Reference.GetCurrentSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetCurrentSlot.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 8

private theorem bytes0_size : bytes0.size = 31 := by decide

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 8#64 }), 4⟩
private def i4  : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rdi, disp := 16#64 }), 4⟩
private def i8  : Instr := ⟨.jcc .b 15#64, 2⟩
private def i10 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i12 : Instr := ⟨.muldiv .div .q (.mem { base := some .rdi, disp := 0x1a0#64 }), 7⟩
private def i19 : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i22 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i24 : Instr := ⟨.ret, 1⟩
private def i25 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i30 : Instr := ⟨.ret, 1⟩

def instrAt (off : Nat) : Option Instr :=
  match off with
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 10 => some i10
  | 12 => some i12
  | 19 => some i19
  | 22 => some i22
  | 24 => some i24
  | 25 => some i25
  | 30 => some i30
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

private def runTrace (e : Env) (okPath : Bool) : List (Val × Instr) :=
  if okPath then
    [(e.base, i0), (e.base + 4#64, i4), (e.base + 8#64, i8), (e.base + 10#64, i10),
     (e.base + 12#64, i12), (e.base + 19#64, i19), (e.base + 22#64, i22), (e.base + 24#64, i24)]
  else
    [(e.base, i0), (e.base + 4#64, i4), (e.base + 8#64, i8),
     (e.base + 25#64, i25), (e.base + 30#64, i30)]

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
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem step_i4 (s : Cpu) (hlive : s.ms = none) :
    let a := s.regs.get .rax
    let b := s.mem.readSize .q (s.regs.get .rdi + 16#64)
    let s' := X86.step i4 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (a.toNat < b.toNat) ∧
    s'.regs.get .rax = a - b ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  dsimp only
  have hres : Flags.subResult .q (s.getReg .q .rax) (s.mem.readSize .q (s.regs.get .rdi + 16#64)) =
      s.regs.get .rax - s.mem.readSize .q (s.regs.get .rdi + 16#64) := by
    simp [Flags.subResult, getReg_q]
  have hcf : (Flags.sub .q (s.getReg .q .rax) (s.mem.readSize .q (s.regs.get .rdi + 16#64)) s.flags).cf =
      decide ((s.regs.get .rax).toNat < (s.mem.readSize .q (s.regs.get .rdi + 16#64)).toNat) := by
    simp [Flags.sub, Flags.subCF, uval_q, getReg_q]
  have heq : X86.step i4 s =
      let a := s.getReg .q .rax
      let b := s.mem.readSize .q (s.regs.get .rdi + 16#64)
      ((s.setReg .q .rax (Flags.subResult .q a b)).setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, i4, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact hcf
  · simp [Cpu.setRip_regs, Cpu.setFlags, setReg_q_same, hres]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setFlags, setReg_q_ne _ _ _ _ hg]

private theorem step_i8 (s : Cpu) (hlive : s.ms = none)
    (hcan : s.flags.cf = true → canonical (s.rip + 2#64 + 15#64) = true) :
    let s' := X86.step i8 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = (if s.flags.cf then s.rip + 2#64 + 15#64 else s.rip + 2#64) ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  by_cases hcf : s.flags.cf = true
  · have heq : X86.step i8 s = s.setRip (s.rip + 2#64 + 15#64) := by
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
    let d := s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 7#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / d.toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 }) =
      s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64) := by
    simp [Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset]
  have hcnz : (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat ≠ 0 := by
    intro h0
    apply hdnz
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 7#64) (.mem { base := some .rdi, disp := 0x1a0#64 })) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.mem.readSize .q (s.regs.get .rdi + 0x1a0#64)).toNat
      omega
    simp [hcnz, hge]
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
  · simp [Cpu.setRip_regs, Cpu.setMdPair, Cpu.setReg, regs_set_ne _ .rdx .rax (by decide)]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_i19 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    s'.ms = none ∧ s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧ s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i22 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i22 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i22 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i22, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i25 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i25 s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i25, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]; decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step ⟨.ret, 1⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcan, Cpu.setRip]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]

private theorem mem_writeSize_preserves_loaded (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8) (hloaded : bytesLoaded bytes0 base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bytes0.size)) :
    bytesLoaded bytes0 base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_unchanged mem a v ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    have hk : k.val < 2 ^ 64 := Nat.lt_trans k.isLt (by rw [bytes0_size]; decide)
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    exact k.isLt

/-! ## Execution & Observation Proofs -/

private theorem exec_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args) (okPath : Bool)
    (hpath : if okPath then genesisTimeMs m a ≤ timeMs m a else timeMs m a < genesisTimeMs m a)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f, Run e.fetch e.cpu (runTrace e okPath) f ∧ closes 0 (runTrace e okPath) = true ∧
      (project e f (runTrace e okPath)).status =
        (if okPath then Status.OK else Status.INVALID_OVERFLOW) ∧
      Returned e f ∧
      (okPath = true →
        HoldsU64 (project e f (runTrace e okPath)).after a.out
          ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) ∧
        (∀ p, ¬spec.writable m a p → (project e f (runTrace e okPath)).after p = m p)) ∧
      (okPath = false → ∀ p, (project e f (runTrace e okPath)).after p = m p) := by
  obtain ⟨_, hst_fit, _, hout_fit, _, hdur_nz⟩ := hent
  obtain ⟨htext, hfetch, hload_eq, hentry, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hdf : e.cpu.flags.df = false := hadm.direction
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have hretcan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true := hadm.returnCanonical
  have htime_fit : Fits (a.store + STORE_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_TIME_MS; omega
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hadd_time : addr a.store + 8#64 = addr (a.store + STORE_TIME_MS) := by
    simpa [STORE_TIME_MS] using addr_add_nat a.store 8 (by unfold Fits STORE_TIME_MS at htime_fit; omega)
  have hadd_gen : addr a.store + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    simpa [STORE_GENESIS_TIME_MS] using addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
  have htime_read : e.cpu.mem.readSize .q (addr (a.store + STORE_TIME_MS)) = BitVec.ofNat 64 (timeMs m a) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [timeMs]
    rw [readSize_q_u64At e.cpu.mem m _ hmem0 htime_fit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hgen_read : e.cpu.mem.readSize .q (addr (a.store + STORE_GENESIS_TIME_MS)) = BitVec.ofNat 64 (genesisTimeMs m a) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [genesisTimeMs]
    rw [readSize_q_u64At e.cpu.mem m _ hmem0 hgen_fit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hdur_read : e.cpu.mem.readSize .q (addr (a.store + STORE_SLOT_DURATION_MS)) = BitVec.ofNat 64 (slotDurationMs m a) := by
    apply BitVec.eq_of_toNat_eq; dsimp only [slotDurationMs]
    rw [readSize_q_u64At e.cpu.mem m _ hmem0 hdur_fit, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have htime_nat : (BitVec.ofNat 64 (timeMs m a)).toNat = timeMs m a := by
    dsimp only [timeMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hgen_nat : (BitVec.ofNat 64 (genesisTimeMs m a)).toNat = genesisTimeMs m a := by
    dsimp only [genesisTimeMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  have hdur_nat : (BitVec.ofNat 64 (slotDurationMs m a)).toNat = slotDurationMs m a := by
    dsimp only [slotDurationMs]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt m _)]
  -- Step 0: mov rax, [rdi + 8]
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 0 i0 hload (by simpa using hrip0) (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_eq⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hst1 := step_i0 e.cpu hlive
  rw [← hs1_eq] at hst1
  obtain ⟨hs1_live, hs1_mem, hs1_rip0, hs1_df, hs1_rax0, hs1_regs⟩ := hst1
  have hs1_rip : s1.rip = e.base + 4#64 := by rw [hs1_rip0, hrip0]
  have hs1_load : bytesLoaded bytes0 e.base s1.mem := hs1_mem ▸ hload
  have hs1_rax : s1.regs.get .rax = BitVec.ofNat 64 (timeMs m a) := by
    rw [hs1_rax0, hrdi, hadd_time, htime_read]
  have hs1_rdi : s1.regs.get .rdi = addr a.store := by rw [hs1_regs .rdi (by decide), hrdi]
  have hs1_rsi : s1.regs.get .rsi = addr a.out := by rw [hs1_regs .rsi (by decide), hrsi]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_regs .rsp (by decide)]
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hs1_regs g hg'
  -- Step 4: sub rax, [rdi + 16]
  have hf4 : e.fetch s1 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 4 i4 hs1_load hs1_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_eq⟩ : ∃ s2 : Cpu, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  have hst2 := step_i4 s1 hs1_live
  rw [← hs2_eq] at hst2
  obtain ⟨hs2_live, hs2_mem, hs2_rip0, hs2_df, hs2_cf0, hs2_rax0, hs2_regs⟩ := hst2
  have hs2_rip : s2.rip = e.base + 8#64 := by
    rw [hs2_rip0, hs1_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
  have hs2_load : bytesLoaded bytes0 e.base s2.mem := hs2_mem ▸ hs1_load
  have hs2_cf : s2.flags.cf = decide (timeMs m a < genesisTimeMs m a) := by
    rw [hs2_cf0, hs1_rax, hs1_mem, hs1_rdi, hadd_gen, hgen_read, htime_nat, hgen_nat]
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
    rw [hs2_rax0, hs1_rax, hs1_mem, hs1_rdi, hadd_gen, hgen_read]
  have hs2_rdi : s2.regs.get .rdi = addr a.store := by rw [hs2_regs .rdi (by decide), hs1_rdi]
  have hs2_rsi : s2.regs.get .rsi = addr a.out := by rw [hs2_regs .rsi (by decide), hs1_rsi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_regs .rsp (by decide), hs1_rsp]
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    have hg' : g ≠ .rax := by
      simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2_regs g hg', hs1_cs g hg]
  -- Step 8: jb +15
  have hf8 : e.fetch s2 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ _ _ 8 i8 hs2_load hs2_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
  have hcan25 : canonical (s2.rip + 2#64 + 15#64) = true := by
    have h25 : s2.rip + 2#64 + 15#64 = e.base + BitVec.ofNat 64 25 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h25]
    exact bytesLoaded_canonical_at hload 25 (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hst3 := step_i8 s2 hs2_live (fun _ => hcan25)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, hs3_rip0, hs3_df, hs3_regs⟩ := hst3
  have hs3_load : bytesLoaded bytes0 e.base s3.mem := hs3_mem ▸ hs2_load
  have hs3_rax : s3.regs.get .rax = s2.regs.get .rax := by rw [hs3_regs]
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs3_regs, hs2_cs g hg]
  cases okPath
  · -- Underflow path (`time_ms < genesis_time_ms`)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpath
    have hcf_true : s2.flags.cf = true := by rw [hs2_cf]; exact decide_eq_true hpath
    have hs3_rip : s3.rip = e.base + 25#64 := by
      rw [hs3_rip0, hcf_true, ite_eq_left rfl, hs2_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    have hf25 : e.fetch s3 = some i25 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 25 i25 hs3_load hs3_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i25 s3 := ⟨_, rfl⟩
    have hst4 := step_i25 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rax, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 30#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem]
    have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem ▸ hload
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    have hf30 : e.fetch s4 = some i30 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 30 i30 hs4_load hs4_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    have hs4_can : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_mem, hs4_rsp]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i30 s4 := ⟨_, rfl⟩
    have hstf := step_ret s4 hs4_live hs4_can
    dsimp only [i30] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i25), (s4.rip, i30)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf4
          (hs2_eq ▸ .step hs2_live hf8
            (hs3_eq ▸ .step hs3_live hf25
              (hs4_eq ▸ .step hs4_live hf30 (hf_eq ▸ .nil f)))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i25), (s4.rip, i30)] =
        runTrace e false := by
      unfold runTrace
      rw [ite_eq_right (by decide), hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip]
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i4, i8, i25, i30]
    · simp only [project, Bool.false_eq_true, ↓reduceIte, Status.INVALID_OVERFLOW]
      rw [hf_regs .rax (by decide), hs4_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hs4_mem, hs4_rsp]
      · rw [hf_rsp_val, hs4_rsp]
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs4_cs g hg]
      · rw [hf_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro hneg; simp at hneg
    · intro _ p; dsimp only [project]; rw [hf_mem, hs4_mem, hmem0]
  · -- OK path (`genesis_time_ms <= time_ms`)
    simp only [↓reduceIte] at hpath
    have hcf_false : s2.flags.cf = false := by rw [hs2_cf]; exact decide_eq_false (by omega)
    have hs3_rip : s3.rip = e.base + 10#64 := by
      rw [hs3_rip0, hcf_false, ite_eq_right (by decide), hs2_rip, BitVec.add_assoc]
      exact congrArg (e.base + ·) (by decide)
    -- Step 10: xor edx, edx
    have hf10 : e.fetch s3 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 10 i10 hs3_load hs3_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i10 s3 := ⟨_, rfl⟩
    have hst4 := step_i10 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, hs4_rip0, hs4_df, hs4_rdx, hs4_regs⟩ := hst4
    have hs4_rip : s4.rip = e.base + 12#64 := by
      rw [hs4_rip0, hs3_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem]
    have hs4_load : bytesLoaded bytes0 e.base s4.mem := hs4_mem ▸ hload
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a) := by
      rw [hs4_regs .rax (by decide), hs3_rax, hs2_rax]
    have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by rw [hs4_regs .rsi (by decide), hs3_rsi]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_cs : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4_regs g hg', hs3_cs g hg]
    -- Step 12: divq 0x1a0(rdi)
    have hs4_dur_nz : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
      rw [hs4_mem, hs4_rdi, hadd_dur, hdur_read]
      intro h0
      apply hdur_nz
      have h0' := congrArg BitVec.toNat h0
      simpa [hdur_nat] using h0'
    have hf12 : e.fetch s4 = some i12 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 12 i12 hs4_load hs4_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hst5 := step_i12 s4 hs4_live hs4_rdx hs4_dur_nz
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, hs5_mem0, hs5_rip0, hs5_df, hs5_rax0, hs5_regs⟩ := hst5
    have hs5_rip : s5.rip = e.base + 19#64 := by
      rw [hs5_rip0, hs4_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_mem0, hs4_mem]
    have hs5_load : bytesLoaded bytes0 e.base s5.mem := hs5_mem ▸ hload
    have hs5_diff_nat : (BitVec.ofNat 64 (timeMs m a) - BitVec.ofNat 64 (genesisTimeMs m a)).toNat =
        timeMs m a - genesisTimeMs m a := by
      have hle_bv : BitVec.ofNat 64 (genesisTimeMs m a) ≤ BitVec.ofNat 64 (timeMs m a) := by
        change (BitVec.ofNat 64 (genesisTimeMs m a)).toNat ≤ (BitVec.ofNat 64 (timeMs m a)).toNat
        rw [hgen_nat, htime_nat]; exact hpath
      rw [BitVec.toNat_sub_of_le hle_bv, htime_nat, hgen_nat]
    have hs5_rax : s5.regs.get .rax = BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a) := by
      rw [hs5_rax0, hs4_rax, hs4_mem, hs4_rdi, hadd_dur, hdur_read, hs5_diff_nat, hdur_nat]
    have hs5_rsi : s5.regs.get .rsi = addr a.out := by rw [hs5_regs .rsi (by decide) (by decide), hs4_rsi]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide) (by decide), hs4_rsp]
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg1 : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hg2 : g ≠ .rdx := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_regs g hg1 hg2, hs4_cs g hg]
    -- Step 19: mov [rsi], rax
    have hf19 : e.fetch s5 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 19 i19 hs5_load hs5_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i19 s5 := ⟨_, rfl⟩
    have hst6 := step_i19 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, hs6_mem0, hs6_rip0, hs6_df, hs6_regs⟩ := hst6
    have hs6_rip : s6.rip = e.base + 22#64 := by
      rw [hs6_rip0, hs5_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs6_mem : s6.mem =
        e.cpu.mem.writeSize .q (addr a.out) (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) := by
      rw [hs6_mem0, hs5_mem, hs5_rsi, hs5_rax]
    have hapart_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
      intro q hq hc
      exact hadm.dataApart q hq (by change (q - e.base).toNat < e.textSize; rw [htext]; exact hc)
    have hs6_load : bytesLoaded bytes0 e.base s6.mem := by
      rw [hs6_mem]
      exact mem_writeSize_preserves_loaded e.base e.cpu.mem a.out _ hout_fit hload hapart_code
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
    have hs6_cs : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs6_regs, hs5_cs g hg]
    -- Step 22: xor eax, eax
    have hf22 : e.fetch s6 = some i22 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 22 i22 hs6_load hs6_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i22 s6 := ⟨_, rfl⟩
    have hst7 := step_i22 s6 hs6_live
    rw [← hs7_eq] at hst7
    obtain ⟨hs7_live, hs7_mem0, hs7_rip0, hs7_df, hs7_rax, hs7_regs⟩ := hst7
    have hs7_rip : s7.rip = e.base + 24#64 := by
      rw [hs7_rip0, hs6_rip, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    have hs7_mem : s7.mem = s6.mem := hs7_mem0
    have hs7_load : bytesLoaded bytes0 e.base s7.mem := hs7_mem ▸ hs6_load
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs .rsp (by decide), hs6_rsp]
    have hs7_cs : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
      have hg' : g ≠ .rax := by
        simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs7_regs g hg', hs6_cs g hg]
    -- Step 24: ret
    have hf24 : e.fetch s7 = some i24 := by
      rw [hfetch]
      exact fetchAt_of_loaded _ _ _ _ 24 i24 hs7_load hs7_rip (by simp [instrAt]) (by rw [bytes0_size]; decide)
    have hret_mem : s7.mem.readSize .q (s7.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs7_rsp, hs7_mem, hs6_mem]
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
          (e.cpu.mem.writeSize .q (addr a.out)
            (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a))).readN p k =
          e.cpu.mem.readN p k := by
        intro k
        induction k with
        | zero => intro p _; rfl
        | succ k ih =>
          intro p hp
          unfold Mem.readN
          have h0 : ¬Within a.out 8 p := by simpa using hp 0 (by omega)
          have hread0 := writeSize_q_unchanged e.cpu.mem a.out (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) hout_fit p h0
          have hk : ∀ j, j < k → ¬Within a.out 8 ((p + 1) + BitVec.ofNat 64 j) := by
            intro j hj
            have := hp (j + 1) (by omega)
            have heq : p + BitVec.ofNat 64 (j + 1) = (p + 1) + BitVec.ofNat 64 j := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
            rwa [← heq]
          rw [hread0, ih (p + 1) hk]
      exact hfn 8 (e.cpu.regs.get .rsp) hnw
    have hs7_can : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
      rw [hret_mem]; exact hretcan
    obtain ⟨f, hf_eq⟩ : ∃ f : Cpu, f = X86.step i24 s7 := ⟨_, rfl⟩
    have hstf := step_ret s7 hs7_live hs7_can
    dsimp only [i24] at hf_eq
    rw [← hf_eq] at hstf
    obtain ⟨_, hf_mem, hf_rip, hf_df, hf_rsp_val, hf_regs⟩ := hstf
    have hrun_tr : Run e.fetch e.cpu
        [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i10),
         (s4.rip, i12), (s5.rip, i19), (s6.rip, i22), (s7.rip, i24)] f :=
      .step hlive hf0
        (hs1_eq ▸ .step hs1_live hf4
          (hs2_eq ▸ .step hs2_live hf8
            (hs3_eq ▸ .step hs3_live hf10
              (hs4_eq ▸ .step hs4_live hf12
                (hs5_eq ▸ .step hs5_live hf19
                  (hs6_eq ▸ .step hs6_live hf22
                    (hs7_eq ▸ .step hs7_live hf24 (hf_eq ▸ .nil f))))))))
    have htr_eq : [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i10),
        (s4.rip, i12), (s5.rip, i19), (s6.rip, i22), (s7.rip, i24)] = runTrace e true := by
      unfold runTrace
      rw [ite_eq_left rfl, hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip, hs5_rip, hs6_rip, hs7_rip]
    have hslot_lt : (timeMs m a - genesisTimeMs m a) / slotDurationMs m a < 2 ^ 64 := by
      have ht_lt : timeMs m a < 2 ^ 64 := GetCurrentSlot.u64At_lt m _
      have := Nat.div_le_self (timeMs m a - genesisTimeMs m a) (slotDurationMs m a)
      omega
    refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← htr_eq]; exact hrun_tr
    · simp [runTrace, closes, isReturn, isCall, i0, i4, i8, i10, i12, i19, i22, i24]
    · simp only [project, ↓reduceIte, Status.OK]
      rw [hf_regs .rax (by decide), hs7_rax]; rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf_rip, hret_mem]
      · rw [hf_rsp_val, hs7_rsp]
      · intro g hg
        have hg' : g ≠ .rsp := by
          simp [sysvCalleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hf_regs g hg', hs7_cs g hg]
      · rw [hf_df, hs7_df, hs6_df, hs5_df, hs4_df, hs3_df, hs2_df, hs1_df, hdf]
    · intro _
      refine ⟨⟨hslot_lt, ?_⟩, ?_⟩
      · dsimp only [project]
        rw [hf_mem, hs7_mem, hs6_mem]
        change readLE (e.cpu.mem.writeN (addr a.out)
          (BitVec.ofNat 64 ((timeMs m a - genesisTimeMs m a) / slotDurationMs m a)) 8).read a.out 8 =
          (timeMs m a - genesisTimeMs m a) / slotDurationMs m a
        rw [readLE_write8 e.cpu.mem a.out _ hout_fit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslot_lt]
      · intro p hnw
        dsimp only [project]
        rw [hf_mem, hs7_mem, hs6_mem, writeSize_q_unchanged e.cpu.mem a.out _ hout_fit p hnw, hmem0]
    · intro hneg; simp at hneg

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args) (okPath : Bool)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let obs := observe e.cpu ((runTrace e okPath).map Prod.snd)
    dataBytes e false obs =
      (((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS), 8⟩) ++
        (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩) ++
        (if okPath = true then
          DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩
         else [])).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs =
      (if okPath = true then
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)))
       else []) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m a p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m a p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e okPath).length ≤ stepBound m a := by
  obtain ⟨_, hst_fit, _, hout_fit, _, hdur_nz⟩ := hent
  obtain ⟨_, _, hload_eq, hentry, _⟩ := hfix
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_eq]; exact hadm.loaded
  have hlive := hadm.live
  have hrdi : e.cpu.regs.get .rdi = addr a.store := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr a.out := hadm.argValues 1 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [hentry] using hadm.pc
  have htime_fit : Fits (a.store + STORE_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_TIME_MS; omega
  have hgen_fit : Fits (a.store + STORE_GENESIS_TIME_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold Fits STORE_GENESIS_TIME_MS; omega
  have hdur_fit : Fits (a.store + STORE_SLOT_DURATION_MS) 8 := by
    unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit
    unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS; omega
  have hadd_time : addr a.store + 8#64 = addr (a.store + STORE_TIME_MS) := by
    simpa [STORE_TIME_MS] using addr_add_nat a.store 8 (by unfold Fits STORE_TIME_MS at htime_fit; omega)
  have hadd_gen : addr a.store + 16#64 = addr (a.store + STORE_GENESIS_TIME_MS) := by
    simpa [STORE_GENESIS_TIME_MS] using addr_add_nat a.store 16 (by unfold Fits STORE_GENESIS_TIME_MS at hgen_fit; omega)
  have hadd_dur : addr a.store + 0x1a0#64 = addr (a.store + STORE_SLOT_DURATION_MS) := by
    simpa [STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] using
      addr_add_nat a.store 416 (by unfold Fits STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS at hdur_fit; omega)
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
  have hcan25 : canonical (s2.rip + 2#64 + 15#64) = true := by
    have h25 : s2.rip + 2#64 + 15#64 = e.base + BitVec.ofNat 64 25 := by
      rw [hs2_rip, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (e.base + ·) (by decide)
    rw [h25]
    exact bytesLoaded_canonical_at hload 25 (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_eq⟩ : ∃ s3 : Cpu, s3 = X86.step i8 s2 := ⟨_, rfl⟩
  have hst3 := step_i8 s2 hs2_live (fun _ => hcan25)
  rw [← hs3_eq] at hst3
  obtain ⟨hs3_live, hs3_mem, _, _, hs3_regs⟩ := hst3
  have hs3_rdi : s3.regs.get .rdi = addr a.store := by rw [hs3_regs, hs2_rdi]
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by rw [hs3_regs, hs2_rsi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_regs, hs2_rsp]
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr (a.store + STORE_TIME_MS), 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi, hadd_time]
  have hacc4 : accessOf i4 s1 = [⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩] := by
    simp [accessOf, dataAccesses, i4, operandAccess, Ea.addr, Ea.offset, hs1_rdi, hadd_gen]
  have hacc8 : accessOf i8 s2 = [] := by simp [accessOf, dataAccesses, i8]
  have hin_time : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS), 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [addr_add_nat _ j (by unfold Fits at htime_fit; omega)]
    dsimp only [spec, GetCurrentSlot.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at htime_fit; omega)]
    unfold STORE_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
  have hin_gen : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [addr_add_nat _ j (by unfold Fits at hgen_fit; omega)]
    dsimp only [spec, GetCurrentSlot.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hgen_fit; omega)]
    unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
  have hin_dur : ∀ p ∈ DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩, spec.readable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [addr_add_nat _ j (by unfold Fits at hdur_fit; omega)]
    dsimp only [spec, GetCurrentSlot.spec, readable, Within, addr, Lantern.Reference.addr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdur_fit; omega)]
    unfold STORE_SLOT_DURATION_MS STORE_CONFIG CONFIG_SLOT_DURATION_MS STORE_FIXED CONFIG_SIZE; omega
  have hin_o : ∀ p ∈ DataAccess.addresses ⟨true, addr a.out, 8⟩, spec.writable m a p := by
    intro p hp; simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩; exact within_of_add hout_fit hj
  have hsb : spec.stackBound .x86_64 m a = 8 := rfl
  have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
  cases okPath
  · obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i25 s3 := ⟨_, rfl⟩
    have hst4 := step_i25 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨_, _, _, _, _, hs4_regs⟩ := hst4
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hacc25 : accessOf i25 s3 = [] := by simp [accessOf, dataAccesses, i25, operandAccess]
    have hacc30 : accessOf i30 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i30, hs4_rsp]
    have hret_filt := ret_accesses_filtered e s4 i30 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs4_rsp
    have hmap : (runTrace e false).map Prod.snd = [i0, i4, i8, i25, i30] := rfl
    have hobs : observe e.cpu [i0, i4, i8, i25, i30] =
        [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i25), (s4, i30)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i25), (s4, i30)] =
        (((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩) ++ []).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      have hsp := hret_filt.1
      rw [hacc30] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc4, hacc8, hacc25, hacc30]
      simp [hsp, List.filter_append]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i25), (s4, i30)] = [] := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hacc0, hacc4, hacc8, hacc25, hacc30]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hread_eq, List.mem_filter, List.append_nil, List.mem_append] at hp
      rcases hp.1 with hp1 | hp2
      · exact hin_time p hp1
      · exact hin_gen p hp2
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
    · simp [runTrace, stepBound]
  · obtain ⟨s4, hs4_eq⟩ : ∃ s4 : Cpu, s4 = X86.step i10 s3 := ⟨_, rfl⟩
    have hst4 := step_i10 s3 hs3_live
    rw [← hs4_eq] at hst4
    obtain ⟨hs4_live, hs4_mem0, _, _, hs4_rdx, hs4_regs⟩ := hst4
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_mem0, hs3_mem, hs2_mem, hs1_mem]
    have hs4_rdi : s4.regs.get .rdi = addr a.store := by rw [hs4_regs .rdi (by decide), hs3_rdi]
    have hs4_rsi : s4.regs.get .rsi = addr a.out := by rw [hs4_regs .rsi (by decide), hs3_rsi]
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_regs .rsp (by decide), hs3_rsp]
    have hs4_dur_nz : s4.mem.readSize .q (s4.regs.get .rdi + 0x1a0#64) ≠ 0#64 := by
      rw [hs4_mem, hs4_rdi, hadd_dur]
      intro h0
      apply hdur_nz
      have h0' := congrArg BitVec.toNat h0
      have hr : (e.cpu.mem.readSize .q (addr (a.store + STORE_SLOT_DURATION_MS))).toNat = slotDurationMs m a :=
        readSize_q_u64At e.cpu.mem m _ hadm.memory hdur_fit
      simpa [hr] using h0'
    obtain ⟨s5, hs5_eq⟩ : ∃ s5 : Cpu, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hst5 := step_i12 s4 hs4_live hs4_rdx hs4_dur_nz
    rw [← hs5_eq] at hst5
    obtain ⟨hs5_live, _, _, _, _, hs5_regs⟩ := hst5
    have hs5_rsi : s5.regs.get .rsi = addr a.out := by rw [hs5_regs .rsi (by decide) (by decide), hs4_rsi]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5_regs .rsp (by decide) (by decide), hs4_rsp]
    obtain ⟨s6, hs6_eq⟩ : ∃ s6 : Cpu, s6 = X86.step i19 s5 := ⟨_, rfl⟩
    have hst6 := step_i19 s5 hs5_live
    rw [← hs6_eq] at hst6
    obtain ⟨hs6_live, _, _, _, hs6_regs⟩ := hst6
    have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6_regs, hs5_rsp]
    obtain ⟨s7, hs7_eq⟩ : ∃ s7 : Cpu, s7 = X86.step i22 s6 := ⟨_, rfl⟩
    have hst7 := step_i22 s6 hs6_live
    rw [← hs7_eq] at hst7
    obtain ⟨_, _, _, _, _, hs7_regs⟩ := hst7
    have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7_regs .rsp (by decide), hs6_rsp]
    have hacc10 : accessOf i10 s3 = [] := by simp [accessOf, dataAccesses, i10, operandAccess]
    have hacc12 : accessOf i12 s4 = [⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩] := by
      simp [accessOf, dataAccesses, i12, operandAccess, Ea.addr, Ea.offset, hs4_rdi, hadd_dur]
    have hacc19 : accessOf i19 s5 = [⟨true, addr a.out, 8⟩] := by
      simp [accessOf, dataAccesses, i19, operandAccess, Ea.addr, Ea.offset, hs5_rsi]
    have hacc22 : accessOf i22 s6 = [] := by simp [accessOf, dataAccesses, i22, operandAccess]
    have hacc24 : accessOf i24 s7 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, i24, hs7_rsp]
    have hret_filt := ret_accesses_filtered e s7 i24 rfl (by rw [hbound, hsb]; decide)
      (by rw [hbound, hsb]; decide) hs7_rsp
    have hmap : (runTrace e true).map Prod.snd = [i0, i4, i8, i10, i12, i19, i22, i24] := rfl
    have hobs : observe e.cpu [i0, i4, i8, i10, i12, i19, i22, i24] =
        [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i10), (s4, i12), (s5, i19), (s6, i22), (s7, i24)] := by
      simp only [observe, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq]
    rw [hmap, hobs]
    have hread_eq : dataBytes e false [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i10), (s4, i12), (s5, i19), (s6, i22), (s7, i24)] =
        (((DataAccess.addresses ⟨false, addr (a.store + STORE_TIME_MS), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.store + STORE_GENESIS_TIME_MS), 8⟩) ++
          (DataAccess.addresses ⟨false, addr (a.store + STORE_SLOT_DURATION_MS), 8⟩)).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      have hsp := hret_filt.1
      rw [hacc24] at hsp
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsp
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc4, hacc8, hacc10, hacc12, hacc19, hacc22, hacc24]
      simp [hsp, List.filter_append, List.append_assoc]
    have hwrite_eq : dataBytes e true [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i10), (s4, i12), (s5, i19), (s6, i22), (s7, i24)] =
        ((DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p))) := by
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc4, hacc8, hacc10, hacc12, hacc19, hacc22, hacc24]
      simp
    refine ⟨hread_eq, by simpa using hwrite_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hread_eq, List.mem_filter, List.mem_append, List.mem_append] at hp
      rcases hp.1 with (hp1 | hp2) | hp3
      · exact hin_time p hp1
      · exact hin_gen p hp2
      · exact hin_dur p hp3
    · intro p hp; rw [hwrite_eq, List.mem_filter] at hp; exact hin_o p hp.1
    · apply calls_eq_nil_of_no_call; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · apply stackUse_eq_of_const e _ 8
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h8
        · dsimp only; rw [hs1_rsp]; exact h8
        · dsimp only; rw [hs2_rsp]; exact h8
        · dsimp only; rw [hs3_rsp]; exact h8
        · dsimp only; rw [hs4_rsp]; exact h8
        · dsimp only; rw [hs5_rsp]; exact h8
        · dsimp only; rw [hs6_rsp]; exact h8
        · dsimp only; rw [hs7_rsp]; exact h8
      · simp
    · simp [runTrace, stepBound]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f := by
  by_cases hlt : timeMs m a < genesisTimeMs m a
  · obtain ⟨f, hrun, hcl, hst, hret, _, hov⟩ :=
      exec_fn e m a false hlt hent hfix hadm hbound
    have hobs := obs_properties e m a false hent hfix hadm hbound
    refine ⟨f, runTrace e false, hrun, hcl, ?_, hret⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [spec, GetCurrentSlot.spec]
      rw [hst, result_underflow hlt]; rfl
    · intro p hp; exact Or.inl (hobs.2.2.2.1 p hp)
    · intro p hp; exact Or.inl (hobs.2.2.1 p hp)
    · intro p _ _ _; exact hov rfl p
    · intro _ p hst_mem; cases hst_mem
    · intro _; rfl
    · intro c hc; rw [show (project e f (runTrace e false)).calls = calls e (observe e.cpu ((runTrace e false).map Prod.snd)) from rfl, hobs.2.2.2.2.1] at hc; cases hc
    · change stackUse e (observe e.cpu ((runTrace e false).map Prod.snd)) ≤ spec.stackBound .x86_64 m a
      rw [hobs.2.2.2.2.2.1]; exact Nat.le_refl _
    · exact hobs.2.2.2.2.2.2
    · rfl
  · have hle : genesisTimeMs m a ≤ timeMs m a := by omega
    obtain ⟨f, hrun, hcl, hst, hret, hok, _⟩ :=
      exec_fn e m a true hle hent hfix hadm hbound
    obtain ⟨hholds, hunch⟩ := hok rfl
    have hobs := obs_properties e m a true hent hfix hadm hbound
    refine ⟨f, runTrace e true, hrun, hcl, ?_, hret⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [spec, GetCurrentSlot.spec]
      rw [hst, result_ok hle hent.2.2.2.2.2]
      exact ⟨rfl, hholds⟩
    · intro p hp; exact Or.inl (hobs.2.2.2.1 p hp)
    · intro p hp; exact Or.inl (hobs.2.2.1 p hp)
    · intro p hnw _ _; exact hunch p hnw
    · intro hne; exfalso; apply hne; rw [hst]; rfl
    · intro _; rfl
    · intro c hc; rw [show (project e f (runTrace e true)).calls = calls e (observe e.cpu ((runTrace e true).map Prod.snd)) from rfl, hobs.2.2.2.2.1] at hc; cases hc
    · change stackUse e (observe e.cpu ((runTrace e true).map Prod.snd)) ≤ spec.stackBound .x86_64 m a
      rw [hobs.2.2.2.2.2.1]; exact Nat.le_refl _
    · exact hobs.2.2.2.2.2.2
    · rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem u64At_eq_of_public {m₁ m₂ : Lantern.Reference.Memory} {a : Args} {off : Nat}
    (hwin : ∀ j < 8, spec.readable m₁ a (addr (a.store + off + j)))
    (hpub : ∀ p, spec.readable m₁ a p → ¬spec.secret m₁ a p → m₁ p = m₂ p) :
    u64At m₁ (a.store + off) = u64At m₂ (a.store + off) := by
  have hb : ∀ j < 8, m₁ (addr (a.store + off + j)) = m₂ (addr (a.store + off + j)) :=
    fun j hj => hpub _ (hwin j hj) id
  simp only [u64At, readLE, byteAt]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0,
    show a.store + off + 1 = a.store + off + 1 from rfl, h1,
    show a.store + off + 1 + 1 = a.store + off + 2 from rfl, h2,
    show a.store + off + 2 + 1 = a.store + off + 3 from rfl, h3,
    show a.store + off + 3 + 1 = a.store + off + 4 from rfl, h4,
    show a.store + off + 4 + 1 = a.store + off + 5 from rfl, h5,
    show a.store + off + 5 + 1 = a.store + off + 6 from rfl, h6,
    show a.store + off + 6 + 1 = a.store + off + 7 from rfl, h7]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent₁ hent₂
    ⟨hfix₁, hadm₁, hbound₁⟩ ⟨hfix₂, hadm₂, hbound₂⟩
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
  have hst_fit := hent₁.2.1
  have htime_eq : timeMs m₁ a = timeMs m₂ a := by
    apply u64At_eq_of_public (off := STORE_TIME_MS)
    · intro j hj
      dsimp only [spec, GetCurrentSlot.spec, readable, Within, Lantern.Reference.addr]
      have hlt : a.store + STORE_TIME_MS + j < 2 ^ 64 := by
        unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold STORE_TIME_MS; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold STORE_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
    · exact hpub
  have hgen_eq : genesisTimeMs m₁ a = genesisTimeMs m₂ a := by
    apply u64At_eq_of_public (off := STORE_GENESIS_TIME_MS)
    · intro j hj
      dsimp only [spec, GetCurrentSlot.spec, readable, Within, Lantern.Reference.addr]
      have hlt : a.store + STORE_GENESIS_TIME_MS + j < 2 ^ 64 := by
        unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE at hst_fit; unfold STORE_GENESIS_TIME_MS; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      unfold STORE_GENESIS_TIME_MS STORE_FIXED STORE_CONFIG CONFIG_SIZE; omega
    · exact hpub
  by_cases hlt : timeMs m₁ a < genesisTimeMs m₁ a
  · have hlt₂ : timeMs m₂ a < genesisTimeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hlt
    obtain ⟨f₁', hrun₁', hcl₁', _⟩ := exec_fn e₁ m₁ a false hlt hent₁ hfix₁ hadm₁ hbound₁
    obtain ⟨f₂', hrun₂', hcl₂', _⟩ := exec_fn e₂ m₂ a false hlt₂ hent₂ hfix₂ hadm₂ hbound₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a false hent₁ hfix₁ hadm₁ hbound₁
    have hobs₂ := obs_properties e₂ m₂ a false hent₂ hfix₂ hadm₂ hbound₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]; rfl
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]
  · have hle₁ : genesisTimeMs m₁ a ≤ timeMs m₁ a := by omega
    have hle₂ : genesisTimeMs m₂ a ≤ timeMs m₂ a := by rw [← htime_eq, ← hgen_eq]; exact hle₁
    obtain ⟨f₁', hrun₁', hcl₁', _⟩ := exec_fn e₁ m₁ a true hle₁ hent₁ hfix₁ hadm₁ hbound₁
    obtain ⟨f₂', hrun₂', hcl₂', _⟩ := exec_fn e₂ m₂ a true hle₂ hent₂ hfix₂ hadm₂ hbound₂
    obtain ⟨htr₁_eq, hf₁_eq⟩ := closes_unique hrun₁ hcl₁ hrun₁' hcl₁'
    obtain ⟨htr₂_eq, hf₂_eq⟩ := closes_unique hrun₂ hcl₂ hrun₂' hcl₂'
    subst htr₁_eq; subst hf₁_eq; subst htr₂_eq; subst hf₂_eq
    rw [htr₁, htr₂]
    have hobs₁ := obs_properties e₁ m₁ a true hent₁ hfix₁ hadm₁ hbound₁
    have hobs₂ := obs_properties e₂ m₂ a true hent₂ hfix₂ hadm₂ hbound₂
    dsimp only [project]
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · rw [hobs₁.1, hobs₂.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.1, hobs₂.2.1]; simp only [hfilt_eq]
    · rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x30000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let codeMem := mkCodeMem base bytes0
  let mem : Mem := codeMem.write (addr (a.store + STORE_SLOT_DURATION_MS)) 1#8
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
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hnot_code : ∀ j : Fin bytes0.size,
      base + BitVec.ofNat 64 j.val ≠ addr (a.store + STORE_SLOT_DURATION_MS) := by
    intro j heq
    have h1 := congrArg BitVec.toNat heq
    have hj : j.val < 31 := by rw [← bytes0_size]; exact j.isLt
    have hb0 : (0x1000#64 : Val).toNat = 0x1000 := rfl
    have hj_lt : j.val < 2 ^ 64 := by omega
    have hs_lt : 0x1000 + j.val < 2 ^ 64 := by omega
    have hd_lt : a.store + STORE_SLOT_DURATION_MS < 2 ^ 64 := by
      simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS]; omega
    have hlhs : (base + BitVec.ofNat 64 j.val).toNat = 0x1000 + j.val := by
      change (0x1000#64 + BitVec.ofNat 64 j.val).toNat = 0x1000 + j.val
      rw [BitVec.toNat_add, hb0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hs_lt]
    have hrhs : (addr (a.store + STORE_SLOT_DURATION_MS)).toNat = a.store + STORE_SLOT_DURATION_MS := by
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_lt]
    rw [hlhs, hrhs] at h1
    simp only [a, STORE_SLOT_DURATION_MS, STORE_CONFIG, CONFIG_SLOT_DURATION_MS] at h1
    omega
  have hcm := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hload : bytesLoaded bytes0 base mem := by
    refine ⟨hcm.1, fun k => ⟨(hcm.2 k).1, ?_⟩⟩
    rw [Mem.read_write_ne _ _ _ _ (hnot_code k)]
    exact (hcm.2 k).2
  have hdur_nz : slotDurationMs mem.read a ≠ 0 := by
    have hb0 : mem.read (addr (a.store + STORE_SLOT_DURATION_MS)) = 1#8 :=
      Mem.read_write_same codeMem (addr (a.store + STORE_SLOT_DURATION_MS)) 1#8
    have hbyte0 : (byteAt mem.read (a.store + STORE_SLOT_DURATION_MS)).toNat = 1 := by
      simp [byteAt, hb0]; decide
    have hu : slotDurationMs mem.read a =
        (byteAt mem.read (a.store + STORE_SLOT_DURATION_MS)).toNat +
          256 * readLE mem.read (a.store + STORE_SLOT_DURATION_MS + 1) 7 := rfl
    rw [hu, hbyte0]
    omega
  refine ⟨e, mem.read, a, ⟨by decide, by unfold Fits STORE_FIXED STORE_CONFIG CONFIG_SIZE; decide,
    by decide, by unfold Fits; decide,
    by unfold Apart STORE_FIXED STORE_CONFIG CONFIG_SIZE; simp only [a]; omega,
    hdur_nz⟩,
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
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
        · change ¬(p - 0x1000#64).toNat < 31
          have hb0 : (0x1000#64 : Val).toNat = 0x1000 := rfl
          rw [BitVec.toNat_sub, hb0]
          have plt := p.isLt
          omega
        · rintro ⟨h1, h2⟩; dsimp only [a, STORE_FIXED, STORE_CONFIG, CONFIG_SIZE] at h1 h2; omega
        · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
      dataApart := fun p ⟨h1, h2⟩ => by
        change ¬(p - 0x1000#64).toNat < 31
        dsimp [a] at h1 h2
        have hb0 : (0x1000#64 : Val).toNat = 0x1000 := rfl
        rw [BitVec.toNat_sub, hb0]
        have plt := p.isLt
        omega
      codePerm := fun p hp => ⟨Or.inl hp, hp⟩
      stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
      readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
      writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.X86_64.lantern_get_current_slot
