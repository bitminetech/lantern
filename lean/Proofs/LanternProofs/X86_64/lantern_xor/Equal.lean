import LanternReference.Xor
import LanternModels.X86_64.lantern_xorImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence, public-trace
non-interference, and non-vacuity proofs for `lantern_xor` (`phase0`..`gloas` ×
`mainnet`/`minimal`, 38 bytes).
-/
namespace Lantern.Proofs.X86_64.lantern_xor

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_xor
open Lantern.Reference
open Lantern.Reference.Xor
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.Xor.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

private abbrev i0  : Instr := ⟨.vload .dqu .x0 { base := some .rdi }, 4⟩
private abbrev i4  : Instr := ⟨.vload .dqu .x1 { base := some .rsi }, 4⟩
private abbrev i8  : Instr := ⟨.vbin .xor .x0 .x1, 4⟩
private abbrev i12 : Instr := ⟨.vstore .dqu { base := some .rdx } .x0, 4⟩
private abbrev i16 : Instr := ⟨.vload .dqu .x0 { base := some .rdi, disp := 16#64 }, 5⟩
private abbrev i21 : Instr := ⟨.vload .dqu .x1 { base := some .rsi, disp := 16#64 }, 5⟩
private abbrev i26 : Instr := ⟨.vbin .xor .x0 .x1, 4⟩
private abbrev i30 : Instr := ⟨.vstore .dqu { base := some .rdx, disp := 16#64 } .x0, 5⟩
private abbrev i35 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i37 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 8  => some i8
  | 12 => some i12
  | 16 => some i16
  | 21 => some i21
  | 26 => some i26
  | 30 => some i30
  | 35 => some i35
  | 37 => some i37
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

private theorem bytes0_size : bytes0.size = 38 := by decide

/-! ## 128-bit Memory & Bitwise Byte Helpers -/

private theorem readN_byte (mem : Mem) :
    ∀ (n a j : Nat), j < n → n ≤ 8 → a + n ≤ 2 ^ 64 →
      ((mem.readN (addr a) n) >>> (8 * j)).setWidth 8 = mem.read (addr (a + j))
  | 0, _, _, hj, _, _ => by omega
  | 1, a, 0, _, _, _ => by
    unfold Mem.readN
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [hk]
  | 1, _, j + 1, hj, _, _ => by omega
  | n + 2, a, 0, _, _, hfit => by
    have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    unfold Mem.readN
    rw [hadd]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k < 8 := hk
    simp [hk8]
  | n + 2, a, j + 1, hj, hn, hfit => by
    have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    have hidx : a + (j + 1) = a + 1 + j := by omega
    unfold Mem.readN
    rw [hadd, hidx, ← readN_byte mem (n + 1) (a + 1) j (by omega) (by omega) (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k < 8 := hk
    have hjlt : 8 * (j + 1) + k < 64 := by omega
    have hlo : (mem.read (addr a)).getLsbD (8 * (j + 1) + k) = false :=
      BitVec.getLsbD_of_ge (mem.read (addr a)) _ (by omega)
    have hsh : (8 * (j + 1) + k) - 8 = 8 * j + k := by omega
    have hlt64j : 8 * j + k < 64 := by omega
    simp [BitVec.getLsbD_ushiftRight, hk8, hjlt, hlt64j, hlo, hsh, show ¬(8 * (j + 1) + k < 8) by omega]

private theorem readMem128_byte (s : Cpu) (a j : Nat) (hj : j < 16) (hfit : Fits a 16) :
    ((s.readMem128 (addr a)) >>> (8 * j)).setWidth 8 = s.mem.read (addr (a + j)) := by
  unfold Cpu.readMem128 Cpu.readMem Mem.readSize Size.bytes
  have hadd8 : addr a + 8 = addr (a + 8) := addr_add_nat a 8 (by unfold Fits at hfit; omega)
  rw [hadd8]
  by_cases hj8 : j < 8
  · have hlo := readN_byte s.mem 8 a j hj8 (by omega) (by unfold Fits at hfit; omega)
    rw [← hlo]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k < 8 := hk
    have hlt64 : 8 * j + k < 64 := by omega
    have hlt128 : 8 * j + k < 128 := by omega
    simp [BitVec.getLsbD_ushiftRight, hk8, hlt64, hlt128]
  · have hj' : j - 8 < 8 := by omega
    have hhi := readN_byte s.mem 8 (a + 8) (j - 8) hj' (by omega) (by unfold Fits at hfit; omega)
    have hidx : a + 8 + (j - 8) = a + j := by omega
    rw [hidx] at hhi
    rw [← hhi]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k < 8 := hk
    have hge64 : 64 ≤ 8 * j + k := by omega
    have hlt128 : 8 * j + k < 128 := by omega
    have hsub : 8 * j + k - 64 = 8 * (j - 8) + k := by omega
    have hsub64 : 8 * (j - 8) + k < 64 := by omega
    have hlo0 : (s.mem.readN (addr a) 8).getLsbD (8 * j + k) = false :=
      BitVec.getLsbD_of_ge _ _ hge64
    simp [BitVec.getLsbD_ushiftRight, hk8, hlt128, hsub, hsub64, hlo0, show ¬(8 * j + k < 64) by omega]

private theorem xor128_byte (x y : BitVec 128) (j : Nat) :
    ((x ^^^ y) >>> (8 * j)).setWidth 8 =
      ((x >>> (8 * j)).setWidth 8) ^^^ ((y >>> (8 * j)).setWidth 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.getLsbD_ushiftRight, hk]

private theorem writeMem128_read_inside (s : Cpu) (a : Nat) (v : BitVec 128) (hfit : Fits a 16)
    (j : Nat) (hj : j < 16) :
    (s.writeMem128 (addr a) v).mem.read (addr (a + j)) = (v >>> (8 * j)).setWidth 8 := by
  unfold Cpu.writeMem128 Cpu.writeMem Mem.writeSize Size.bytes
  have hadd8 : addr a + 8 = addr (a + 8) := addr_add_nat a 8 (by unfold Fits at hfit; omega)
  rw [hadd8]
  by_cases hj8 : j < 8
  · have hnw : ¬Within (a + 8) 8 (addr (a + j)) := by
      intro ⟨h1, _⟩
      simp only [addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)] at h1
      omega
    rw [writeN_read_outside_within _ _ 8 (a + 8) (by unfold Fits at hfit; omega) _ hnw]
    rw [writeN_read_inside _ _ 8 a (by unfold Fits at hfit; omega) j hj8]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k < 8 := hk
    have hlt64 : 8 * j + k < 64 := by omega
    simp [BitVec.getLsbD_ushiftRight, hk8, hlt64]
  · have hj' : j - 8 < 8 := by omega
    have hidx : a + j = (a + 8) + (j - 8) := by omega
    rw [hidx, writeN_read_inside _ _ 8 (a + 8) (by unfold Fits at hfit; omega) (j - 8) hj']
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk8 : k < 8 := hk
    have hlt64 : 8 * (j - 8) + k < 64 := by omega
    have hadd : 64 + (8 * (j - 8) + k) = 8 * j + k := by omega
    simp [BitVec.getLsbD_ushiftRight, hk8, hlt64, hadd]

private theorem writeMem128_read_outside (s : Cpu) (a : Nat) (v : BitVec 128) (hfit : Fits a 16)
    (p : Val) (hnw : ¬Within a 16 p) :
    (s.writeMem128 (addr a) v).mem.read p = s.mem.read p := by
  unfold Cpu.writeMem128 Cpu.writeMem Mem.writeSize Size.bytes
  have hadd8 : addr a + 8 = addr (a + 8) := addr_add_nat a 8 (by unfold Fits at hfit; omega)
  have hnw1 : ¬Within a 8 p := fun ⟨h1, h2⟩ => hnw ⟨h1, by omega⟩
  have hnw2 : ¬Within (a + 8) 8 p := fun ⟨h1, h2⟩ => hnw ⟨by omega, by omega⟩
  rw [hadd8, writeN_read_outside_within _ _ 8 (a + 8) (by unfold Fits at hfit; omega) p hnw2]
  exact writeN_read_outside_within _ _ 8 a (by unfold Fits at hfit; omega) p hnw1

/-! ## Step Lemmas -/

private theorem step_vload_dqu (k : XmmReg) (ea : Ea) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hlock : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.vload .dqu k ea, len⟩ s
    let a := ea.addr s (s.rip + BitVec.ofNat 64 len)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.flags = s.flags ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.getXmm k = s.readMem128 a ∧
    (∀ r, r ≠ k → s'.getXmm r = s.getXmm r) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.vload .dqu k ea, len⟩ s =
      (s.setXmm k (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, VMovKind.aligned, hlock]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.getXmm, Cpu.setRip, Cpu.setXmm]
  · intro r hr
    simp only [Cpu.getXmm, Cpu.setRip, Cpu.setXmm]
    exact Xmms.get_set_ne s.xmm k r _ hr.symm

private theorem step_pxor (k src : XmmReg) (len : Nat) (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step ⟨.vbin .xor k src, len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.flags = s.flags ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.getXmm k = s.getXmm k ^^^ s.getXmm src := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.vbin .xor k src, len⟩ s =
      (s.setXmm k (s.getXmm k ^^^ s.getXmm src)).setRip (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, vbinFlags, VBinKind.isMinMax, vbinApply,
      show (VBinKind.xor == VBinKind.minps) = false from rfl,
      show (VBinKind.xor == VBinKind.maxps) = false from rfl]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_⟩
  simp [Cpu.getXmm, Cpu.setRip, Cpu.setXmm]

private theorem step_vstore_dqu (ea : Ea) (k : XmmReg) (len : Nat) (s : Cpu)
    (hlive : s.ms = none) (hlock : ea.lock = false := by rfl) :
    let s' := X86.step ⟨.vstore .dqu ea k, len⟩ s
    let a := ea.addr s (s.rip + BitVec.ofNat 64 len)
    s'.ms = none ∧ s'.regs = s.regs ∧ s'.flags = s.flags ∧
    s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.mem = (s.writeMem128 a (s.getXmm k)).mem := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.vstore .dqu ea k, len⟩ s =
      (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm k)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, VMovKind.aligned, hlock]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

private theorem step_i35 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i35 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i35 s =
      let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
      ((s.undefBit.2.setFlags (Flags.logic .d res s.undefBit.1 s.flags)).setReg .d .rax res).setRip
        (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setReg, Regs.get, Regs.set, Value.trunc, BitVec.xor_self, Value.writeView]
  · intro g hg; simp [Cpu.setReg]; exact Regs.get_set_ne s.regs .rax g _ hg.symm

private theorem step_i37 (s : Cpu) (hlive : s.ms = none)
    (hcanon : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i37 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.flags.df = s.flags.df ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i37 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8#64) with rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readMem, hcanon]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, setReg_q_same s .rsp _, ?_⟩
  intro g hg
  exact setReg_q_ne s .rsp g _ hg

/-! ## Main Simulation Theorem -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ trace f, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      ((project e f trace).reads = [] ∧
       (project e f trace).writes = [] ∧
       (project e f trace).calls = [] ∧
       (project e f trace).effects = [] ∧
       (project e f trace).steps = 10) := by
  rcases hfix with ⟨htext_sz, hfetch, hload, hentry, _⟩
  rw [bytes0_size] at htext_sz
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have hpc_add : ∀ k n : Nat,
      (e.base + BitVec.ofNat 64 k) + BitVec.ofNat 64 n = e.base + BitVec.ofNat 64 (k + n) := by
    intro k n; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.bytes_1 := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList])
  have hrsi0 : e.cpu.regs.get .rsi = addr a.bytes_2 := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList])
  have hrdx0 : e.cpu.regs.get .rdx = addr a.out := by
    simpa [argsList, sysvArgRegs] using hadm.argValues 2 (by simp [argsList])
  rcases hent with ⟨_hb1a, hb1fit, _hb2a, hb2fit, _houta, houtfit, houtap1, houtap2⟩
  have hb1fit0 : Fits a.bytes_1 16 := by unfold Fits at hb1fit ⊢; omega
  have hb1fit16 : Fits (a.bytes_1 + 16) 16 := by unfold Fits at hb1fit ⊢; omega
  have hb2fit0 : Fits a.bytes_2 16 := by unfold Fits at hb2fit ⊢; omega
  have hb2fit16 : Fits (a.bytes_2 + 16) 16 := by unfold Fits at hb2fit ⊢; omega
  have houtfit0 : Fits a.out 16 := by unfold Fits at houtfit ⊢; omega
  have houtfit16 : Fits (a.out + 16) 16 := by unfold Fits at houtfit ⊢; omega
  -- Step 0: i0 (movdqu (%rdi), %xmm0)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hpc0 rfl (by decide)
  obtain ⟨hlive1, hmem1, hreg1, hfl1, hrip1, hxmm0_1, _⟩ := step_vload_dqu .x0 { base := some .rdi } 4 e.cpu hadm.live
  let s1 := X86.step i0 e.cpu
  have hrip1' : s1.rip = e.base + BitVec.ofNat 64 4 := by rw [hrip1, hpc0, hpc_add]
  have hea1 : ({ base := some .rdi } : Ea).addr e.cpu (e.cpu.rip + BitVec.ofNat 64 4) = addr a.bytes_1 := by
    simp [Ea.addr, Ea.offset, hrdi0]
  have hv1 : s1.getXmm .x0 = e.cpu.readMem128 (addr a.bytes_1) := by rw [hxmm0_1, hea1]
  -- Step 1: i4 (movdqu (%rsi), %xmm1)
  have hf1 : e.fetch s1 = some i4 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s1 4 i4 (hmem1 ▸ hload0) hrip1' rfl (by decide)
  obtain ⟨hlive2, hmem2, hreg2, hfl2, hrip2, hxmm1_2, hxmm_ne2⟩ := step_vload_dqu .x1 { base := some .rsi } 4 s1 hlive1
  let s2 := X86.step i4 s1
  have hrip2' : s2.rip = e.base + BitVec.ofNat 64 8 := by rw [hrip2, hrip1', hpc_add]
  have hea2 : ({ base := some .rsi } : Ea).addr s1 (s1.rip + BitVec.ofNat 64 4) = addr a.bytes_2 := by
    have hrsi1 : s1.regs.get .rsi = addr a.bytes_2 := by
      change (X86.step _ e.cpu).regs.get .rsi = _; rw [hreg1, hrsi0]
    simp [Ea.addr, Ea.offset, hrsi1]
  have hv2_0 : s2.getXmm .x0 = e.cpu.readMem128 (addr a.bytes_1) := by
    rw [hxmm_ne2 .x0 (by decide), hv1]
  have hv2_1 : s2.getXmm .x1 = s1.readMem128 (addr a.bytes_2) := by rw [hxmm1_2, hea2]
  -- Step 2: i8 (pxor %xmm1, %xmm0)
  have hf2 : e.fetch s2 = some i8 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s2 8 i8 (hmem2 ▸ hmem1 ▸ hload0) hrip2' rfl (by decide)
  obtain ⟨hlive3, hmem3, hreg3, hfl3, hrip3, hxmm0_3⟩ := step_pxor .x0 .x1 4 s2 hlive2
  let s3 := X86.step i8 s2
  have hrip3' : s3.rip = e.base + BitVec.ofNat 64 12 := by rw [hrip3, hrip2', hpc_add]
  have hmem3_eq : s3.mem = e.cpu.mem := hmem3.trans (hmem2.trans hmem1)
  have hm1_eq : s1.mem = e.cpu.mem := hmem1
  have hrmem1 : s1.readMem128 (addr a.bytes_2) = e.cpu.readMem128 (addr a.bytes_2) := by
    simp [Cpu.readMem128, Cpu.readMem, hm1_eq]
  have hv3 : s3.getXmm .x0 = e.cpu.readMem128 (addr a.bytes_1) ^^^ e.cpu.readMem128 (addr a.bytes_2) := by
    rw [hxmm0_3, hv2_0, hv2_1, hrmem1]
  -- Step 3: i12 (movdqu %xmm0, (%rdx))
  have hf3 : e.fetch s3 = some i12 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s3 12 i12 (hmem3_eq ▸ hload0) hrip3' rfl (by decide)
  obtain ⟨hlive4, hreg4, hfl4, hrip4, hmem4⟩ := step_vstore_dqu { base := some .rdx } .x0 4 s3 hlive3
  let s4 := X86.step i12 s3
  have hrip4' : s4.rip = e.base + BitVec.ofNat 64 16 := by rw [hrip4, hrip3', hpc_add]
  have hea4 : ({ base := some .rdx } : Ea).addr s3 (s3.rip + BitVec.ofNat 64 4) = addr a.out := by
    have hrdx3 : s3.regs.get .rdx = addr a.out := by
      change (X86.step _ s2).regs.get .rdx = _
      rw [hreg3]; change (X86.step _ s1).regs.get .rdx = _
      rw [hreg2]; change (X86.step _ e.cpu).regs.get .rdx = _
      rw [hreg1, hrdx0]
    simp [Ea.addr, Ea.offset, hrdx3]
  have hmem4_in : ∀ j, j < 16 →
      s4.mem.read (addr (a.out + j)) = m (addr (a.bytes_1 + j)) ^^^ m (addr (a.bytes_2 + j)) := by
    intro j hj
    change s4.mem.read (addr (a.out + j)) = _
    rw [hmem4, hea4, writeMem128_read_inside s3 a.out (s3.getXmm .x0) houtfit0 j hj,
      hv3, xor128_byte, readMem128_byte _ _ _ hj hb1fit0, readMem128_byte _ _ _ hj hb2fit0,
      hadm.memory, hadm.memory]
  have hmem4_out : ∀ p, ¬Within a.out 16 p → s4.mem.read p = e.cpu.mem.read p := by
    intro p hp
    change s4.mem.read p = e.cpu.mem.read p
    rw [hmem4, hea4, writeMem128_read_outside s3 a.out (s3.getXmm .x0) houtfit0 p hp, hmem3_eq]
  have hload4 : bytesLoaded bytes0 e.base s4.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hnotw : ¬Within a.out 16 (e.base + BitVec.ofNat 64 k.val) := by
      intro hwin
      have hwin32 : Within a.out 32 (e.base + BitVec.ofNat 64 k.val) := ⟨hwin.1, Nat.lt_trans hwin.2 (by omega)⟩
      have hcode : code e (e.base + BitVec.ofNat 64 k.val) := by
        have hk38 : k.val < 38 := by simpa [bytes0_size] using k.isLt
        have hk64 : k.val < 2 ^ 64 := by omega
        unfold code; rw [htext_sz, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk64]
        exact k.isLt
      exact hadm.dataApart _ hwin32 hcode
    rw [hmem4_out _ hnotw]
    exact (hload0.2 k).2
  -- Step 4: i16 (movdqu 16(%rdi), %xmm0)
  have hf4 : e.fetch s4 = some i16 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s4 16 i16 hload4 hrip4' rfl (by decide)
  obtain ⟨hlive5, hmem5, hreg5, hfl5, hrip5, hxmm0_5, _⟩ :=
    step_vload_dqu .x0 { base := some .rdi, disp := 16#64 } 5 s4 hlive4
  let s5 := X86.step i16 s4
  have hrip5' : s5.rip = e.base + BitVec.ofNat 64 21 := by rw [hrip5, hrip4', hpc_add]
  have hrdi4 : s4.regs.get .rdi = addr a.bytes_1 := by
    change (X86.step _ s3).regs.get .rdi = _; rw [hreg4]
    change (X86.step _ s2).regs.get .rdi = _; rw [hreg3]
    change (X86.step _ s1).regs.get .rdi = _; rw [hreg2]
    change (X86.step _ e.cpu).regs.get .rdi = _; rw [hreg1, hrdi0]
  have hea5 : ({ base := some .rdi, disp := 16#64 } : Ea).addr s4 (s4.rip + BitVec.ofNat 64 5) =
      addr (a.bytes_1 + 16) := by
    simp [Ea.addr, Ea.offset, hrdi4]
    exact addr_add_nat a.bytes_1 16 (by unfold Fits at hb1fit; omega)
  have hv5 : s5.getXmm .x0 = s4.readMem128 (addr (a.bytes_1 + 16)) := by rw [hxmm0_5, hea5]
  -- Step 5: i21 (movdqu 16(%rsi), %xmm1)
  have hf5 : e.fetch s5 = some i21 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s5 21 i21 (hmem5 ▸ hload4) hrip5' rfl (by decide)
  obtain ⟨hlive6, hmem6, hreg6, hfl6, hrip6, hxmm1_6, hxmm_ne6⟩ :=
    step_vload_dqu .x1 { base := some .rsi, disp := 16#64 } 5 s5 hlive5
  let s6 := X86.step i21 s5
  have hrip6' : s6.rip = e.base + BitVec.ofNat 64 26 := by rw [hrip6, hrip5', hpc_add]
  have hrsi5 : s5.regs.get .rsi = addr a.bytes_2 := by
    change (X86.step _ s4).regs.get .rsi = _; rw [hreg5]
    change (X86.step _ s3).regs.get .rsi = _; rw [hreg4]
    change (X86.step _ s2).regs.get .rsi = _; rw [hreg3]
    change (X86.step _ s1).regs.get .rsi = _; rw [hreg2]
    change (X86.step _ e.cpu).regs.get .rsi = _; rw [hreg1, hrsi0]
  have hea6 : ({ base := some .rsi, disp := 16#64 } : Ea).addr s5 (s5.rip + BitVec.ofNat 64 5) =
      addr (a.bytes_2 + 16) := by
    simp [Ea.addr, Ea.offset, hrsi5]
    exact addr_add_nat a.bytes_2 16 (by unfold Fits at hb2fit; omega)
  have hv6_0 : s6.getXmm .x0 = s4.readMem128 (addr (a.bytes_1 + 16)) := by
    rw [hxmm_ne6 .x0 (by decide), hv5]
  have hv6_1 : s6.getXmm .x1 = s5.readMem128 (addr (a.bytes_2 + 16)) := by rw [hxmm1_6, hea6]
  -- Step 6: i26 (pxor %xmm1, %xmm0)
  have hf6 : e.fetch s6 = some i26 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s6 26 i26 (hmem6 ▸ hmem5 ▸ hload4) hrip6' rfl (by decide)
  obtain ⟨hlive7, hmem7, hreg7, hfl7, hrip7, hxmm0_7⟩ := step_pxor .x0 .x1 4 s6 hlive6
  let s7 := X86.step i26 s6
  have hrip7' : s7.rip = e.base + BitVec.ofNat 64 30 := by rw [hrip7, hrip6', hpc_add]
  have hmem7_eq : s7.mem = s4.mem := hmem7.trans (hmem6.trans hmem5)
  have hm5_eq : s5.mem = s4.mem := hmem5
  have hrmem5 : s5.readMem128 (addr (a.bytes_2 + 16)) = s4.readMem128 (addr (a.bytes_2 + 16)) := by
    simp [Cpu.readMem128, Cpu.readMem, hm5_eq]
  have hv7 : s7.getXmm .x0 = s4.readMem128 (addr (a.bytes_1 + 16)) ^^^ s4.readMem128 (addr (a.bytes_2 + 16)) := by
    rw [hxmm0_7, hv6_0, hv6_1, hrmem5]
  -- Step 7: i30 (movdqu %xmm0, 16(%rdx))
  have hf7 : e.fetch s7 = some i30 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s7 30 i30 (hmem7_eq ▸ hload4) hrip7' rfl (by decide)
  obtain ⟨hlive8, hreg8, hfl8, hrip8, hmem8⟩ :=
    step_vstore_dqu { base := some .rdx, disp := 16#64 } .x0 5 s7 hlive7
  let s8 := X86.step i30 s7
  have hrip8' : s8.rip = e.base + BitVec.ofNat 64 35 := by rw [hrip8, hrip7', hpc_add]
  have hrdx7 : s7.regs.get .rdx = addr a.out := by
    change (X86.step _ s6).regs.get .rdx = _; rw [hreg7]
    change (X86.step _ s5).regs.get .rdx = _; rw [hreg6]
    change (X86.step _ s4).regs.get .rdx = _; rw [hreg5]
    change (X86.step _ s3).regs.get .rdx = _; rw [hreg4]
    change (X86.step _ s2).regs.get .rdx = _; rw [hreg3]
    change (X86.step _ s1).regs.get .rdx = _; rw [hreg2]
    change (X86.step _ e.cpu).regs.get .rdx = _; rw [hreg1, hrdx0]
  have hea8 : ({ base := some .rdx, disp := 16#64 } : Ea).addr s7 (s7.rip + BitVec.ofNat 64 5) =
      addr (a.out + 16) := by
    simp [Ea.addr, Ea.offset, hrdx7]
    exact addr_add_nat a.out 16 (by unfold Fits at houtfit; omega)
  have hmem8_out : ∀ p, ¬Within (a.out + 16) 16 p → s8.mem.read p = s4.mem.read p := by
    intro p hp
    change s8.mem.read p = s4.mem.read p
    rw [hmem8, hea8, writeMem128_read_outside s7 (a.out + 16) (s7.getXmm .x0) houtfit16 p hp, hmem7_eq]
  have hmem8_out32 : ∀ p, ¬Within a.out 32 p → s8.mem.read p = e.cpu.mem.read p := by
    intro p hp
    have hp0 : ¬Within a.out 16 p := fun ⟨h1, h2⟩ => hp ⟨h1, by omega⟩
    have hp16 : ¬Within (a.out + 16) 16 p := fun ⟨h1, h2⟩ => hp ⟨by omega, by omega⟩
    rw [hmem8_out p hp16, hmem4_out p hp0]
  have hmem8_b1 : ∀ j, j < 16 → s4.mem.read (addr (a.bytes_1 + 16 + j)) = m (addr (a.bytes_1 + 16 + j)) := by
    intro j hj
    have hnw : ¬Within a.out 16 (addr (a.bytes_1 + 16 + j)) := by
      intro ⟨h1, h2⟩
      have ha : (addr (a.bytes_1 + 16 + j)).toNat = a.bytes_1 + 16 + j := by
        have hlt : a.bytes_1 + 16 + j < 2 ^ 64 := by unfold Fits at hb1fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [ha] at h1 h2
      rcases houtap1 with h | h <;> omega
    rw [hmem4_out _ hnw, hadm.memory]
  have hmem8_b2 : ∀ j, j < 16 → s4.mem.read (addr (a.bytes_2 + 16 + j)) = m (addr (a.bytes_2 + 16 + j)) := by
    intro j hj
    have hnw : ¬Within a.out 16 (addr (a.bytes_2 + 16 + j)) := by
      intro ⟨h1, h2⟩
      have ha : (addr (a.bytes_2 + 16 + j)).toNat = a.bytes_2 + 16 + j := by
        have hlt : a.bytes_2 + 16 + j < 2 ^ 64 := by unfold Fits at hb2fit; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rw [ha] at h1 h2
      rcases houtap2 with h | h <;> omega
    rw [hmem4_out _ hnw, hadm.memory]
  have hmem8_in16 : ∀ j, j < 16 →
      s8.mem.read (addr (a.out + 16 + j)) = m (addr (a.bytes_1 + 16 + j)) ^^^ m (addr (a.bytes_2 + 16 + j)) := by
    intro j hj
    change s8.mem.read (addr (a.out + 16 + j)) = _
    rw [hmem8, hea8, writeMem128_read_inside s7 (a.out + 16) (s7.getXmm .x0) houtfit16 j hj,
      hv7, xor128_byte, readMem128_byte _ _ _ hj hb1fit16, readMem128_byte _ _ _ hj hb2fit16,
      hmem8_b1 j hj, hmem8_b2 j hj]
  have hload8 : bytesLoaded bytes0 e.base s8.mem := by
    refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
    have hnotw : ¬Within a.out 32 (e.base + BitVec.ofNat 64 k.val) := by
      intro hwin
      have hcode : code e (e.base + BitVec.ofNat 64 k.val) := by
        have hk38 : k.val < 38 := by simpa [bytes0_size] using k.isLt
        have hk64 : k.val < 2 ^ 64 := by omega
        unfold code; rw [htext_sz, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hk64]
        exact k.isLt
      exact hadm.dataApart _ hwin hcode
    rw [hmem8_out32 _ hnotw]
    exact (hload0.2 k).2
  -- Step 8: i35 (xor %eax, %eax)
  have hf8 : e.fetch s8 = some i35 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s8 35 i35 hload8 hrip8' rfl (by decide)
  obtain ⟨hlive9, hmem9, hrip9, hdf9, hrax9, hreg9⟩ := step_i35 s8 hlive8
  let s9 := X86.step i35 s8
  have hrip9' : s9.rip = e.base + BitVec.ofNat 64 37 := by rw [hrip9, hrip8', hpc_add]
  have hload9 : bytesLoaded bytes0 e.base s9.mem := hmem9 ▸ hload8
  -- Step 9: i37 (ret)
  have hf9 : e.fetch s9 = some i37 := by
    rw [hfetch]; exact fetchAt_of_loaded bytes0 instrAt e.base s9 37 i37 hload9 hrip9' rfl (by decide)
  have hregs8_eq : s8.regs = e.cpu.regs := by
    change (X86.step _ s7).regs = _; rw [hreg8]
    change (X86.step _ s6).regs = _; rw [hreg7]
    change (X86.step _ s5).regs = _; rw [hreg6]
    change (X86.step _ s4).regs = _; rw [hreg5]
    change (X86.step _ s3).regs = _; rw [hreg4]
    change (X86.step _ s2).regs = _; rw [hreg3]
    change (X86.step _ s1).regs = _; rw [hreg2]
    exact hreg1
  have hrsp9 : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
    change (X86.step i35 s8).regs.get .rsp = _
    rw [hreg9 .rsp (by decide), hregs8_eq]
  have hret_same : s9.mem.readSize .q (s9.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hrsp9]
    have hstk : ∀ i, i < 8 → s9.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) := by
      intro i hi
      have hstki : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) := by
        unfold Contract.stack Contract.stackLow
        rw [hbound]
        change (e.cpu.regs.get .rsp + BitVec.ofNat 64 i - (e.cpu.regs.get .rsp + 8#64 - 8#64)).toNat < 8
        have hsub : e.cpu.regs.get .rsp + 8#64 - 8#64 = e.cpu.regs.get .rsp := by bv_omega
        rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hi
      have hnotw : ¬Within a.out 32 (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) :=
        (hadm.stackApart _ hstki).2.2
      rw [hmem9, hmem8_out32 _ hnotw]
    simp only [Mem.readSize, Size.bytes]
    have hreadN : ∀ (n : Nat), n ≤ 8 →
        s9.mem.readN (e.cpu.regs.get .rsp) n = e.cpu.mem.readN (e.cpu.regs.get .rsp) n := by
      have hgen : ∀ (n k : Nat), k + n ≤ 8 →
          s9.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) n =
            e.cpu.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) n := by
        intro n
        induction n with
        | zero => intro k _; simp [Mem.readN]
        | succ n ih =>
          intro k hk
          unfold Mem.readN
          have hk1 : e.cpu.regs.get .rsp + BitVec.ofNat 64 k + 1 =
              e.cpu.regs.get .rsp + BitVec.ofNat 64 (k + 1) := by
            change e.cpu.regs.get .rsp + BitVec.ofNat 64 k + BitVec.ofNat 64 1 = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [hk1, ih (k + 1) (by omega), hstk k (by omega)]
      intro n hn; simpa using hgen n 0 (by omega)
    exact hreadN 8 (by omega)
  have hcanon9 : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
    rw [hret_same]; exact hadm.returnCanonical
  obtain ⟨hlive10, hmem10, hdf10, hrip10, hrsp10, hreg10⟩ := step_i37 s9 hlive9 hcanon9
  let f := X86.step i37 s9
  let trace : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i4), (s2.rip, i8), (s3.rip, i12), (s4.rip, i16),
     (s5.rip, i21), (s6.rip, i26), (s7.rip, i30), (s8.rip, i35), (s9.rip, i37)]
  have hrun : Run e.fetch e.cpu trace f :=
    .step hadm.live hf0 <| .step hlive1 hf1 <| .step hlive2 hf2 <| .step hlive3 hf3 <|
    .step hlive4 hf4 <| .step hlive5 hf5 <| .step hlive6 hf6 <| .step hlive7 hf7 <|
    .step hlive8 hf8 <| .step hlive9 hf9 (.nil f)
  have hcl : closes 0 trace = true := rfl
  have hobs_eq : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i4), (s2, i8), (s3, i12), (s4, i16),
       (s5, i21), (s6, i26), (s7, i30), (s8, i35), (s9, i37)] := rfl
  have hacc_nil : accessList (observe e.cpu [i0, i4, i8, i12, i16, i21, i26, i30, i35]) = [] := rfl
  have hno_acc : ∀ x ∈ accessList (observe e.cpu [i0, i4, i8, i12, i16, i21, i26, i30, i35]),
      x.addresses = [] := by
    intro x hx; rw [hacc_nil] at hx; cases hx
  have hobs_split : observe e.cpu (trace.map Prod.snd) =
      observe e.cpu [i0, i4, i8, i12, i16, i21, i26, i30, i35] ++ [(s9, i37)] := rfl
  have hreads_nil : (project e f trace).reads = [] := by
    change dataBytes e false (observe e.cpu (trace.map Prod.snd)) = []
    rw [hobs_split, dataBytes_append, dataBytes_eq_nil_of_no_access e false _ hno_acc, List.nil_append]
    have hbge : 8 ≤ e.bound := by rw [hbound]; exact Nat.le_refl _
    have hblt : e.bound < 2 ^ 64 := by rw [hbound]; change 8 < 2 ^ 64; decide
    exact (ret_accesses_filtered e s9 i37 rfl hbge hblt hrsp9).1
  have hwrites_nil : (project e f trace).writes = [] := by
    change dataBytes e true (observe e.cpu (trace.map Prod.snd)) = []
    rw [hobs_split, dataBytes_append, dataBytes_eq_nil_of_no_access e true _ hno_acc, List.nil_append]
    have hbge : 8 ≤ e.bound := by rw [hbound]; exact Nat.le_refl _
    have hblt : e.bound < 2 ^ 64 := by rw [hbound]; change 8 < 2 ^ 64; decide
    exact (ret_accesses_filtered e s9 i37 rfl hbge hblt hrsp9).2
  have hcalls_nil : (project e f trace).calls = [] := by
    change calls e (observe e.cpu (trace.map Prod.snd)) = []
    rw [hobs_eq]
    apply calls_eq_nil_of_no_call
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · rcases List.mem_cons.mp hx with rfl | hx
            · rfl
            · rcases List.mem_cons.mp hx with rfl | hx
              · rfl
              · rcases List.mem_cons.mp hx with rfl | hx
                · rfl
                · rcases List.mem_cons.mp hx with rfl | hx
                  · rfl
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · rfl
                    · rw [List.mem_singleton.mp hx]; rfl
  have hstack_eq : (project e f trace).stack = 8 := by
    change stackUse e (observe e.cpu (trace.map Prod.snd)) = 8
    rw [hobs_eq]
    apply stackUse_eq_of_const e _ 8
    · intro x hx
      have hsub8 : ∀ rsp : Val, (rsp + 8#64 - rsp).toNat = 8 := fun rsp => by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      have hregs1_eq : s1.regs = e.cpu.regs := hreg1
      have hregs2_eq : s2.regs = e.cpu.regs := hreg2.trans hregs1_eq
      have hregs3_eq : s3.regs = e.cpu.regs := hreg3.trans hregs2_eq
      have hregs4_eq : s4.regs = e.cpu.regs := hreg4.trans hregs3_eq
      have hregs5_eq : s5.regs = e.cpu.regs := hreg5.trans hregs4_eq
      have hregs6_eq : s6.regs = e.cpu.regs := hreg6.trans hregs5_eq
      have hregs7_eq : s7.regs = e.cpu.regs := hreg7.trans hregs6_eq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hsub8 _
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [hregs1_eq]; exact hsub8 _
        · rcases List.mem_cons.mp hx with rfl | hx
          · rw [hregs2_eq]; exact hsub8 _
          · rcases List.mem_cons.mp hx with rfl | hx
            · rw [hregs3_eq]; exact hsub8 _
            · rcases List.mem_cons.mp hx with rfl | hx
              · rw [hregs4_eq]; exact hsub8 _
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [hregs5_eq]; exact hsub8 _
                · rcases List.mem_cons.mp hx with rfl | hx
                  · rw [hregs6_eq]; exact hsub8 _
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · rw [hregs7_eq]; exact hsub8 _
                    · rcases List.mem_cons.mp hx with rfl | hx
                      · rw [hregs8_eq]; exact hsub8 _
                      · rw [List.mem_singleton.mp hx, hrsp9]; exact hsub8 _
    · simp
  have hstatus : (project e f trace).status = Status.OK := by
    change (f.regs.get .rax).toNat = 0
    rw [hreg10 .rax (by decide), hrax9]; rfl
  have hres : spec.result m a (project e f trace).status (project e f trace).after := by
    refine ⟨hstatus, ?_⟩
    rw [holdsBytes_xorBytesArray_iff]
    intro i
    change f.mem.read (addr (a.out + i.val)) = _
    rw [hmem10, hmem9]
    by_cases hi16 : i.val < 16
    · have hnw16 : ¬Within (a.out + 16) 16 (addr (a.out + i.val)) := by
        intro ⟨h1, _⟩
        simp only [addr, BitVec.toNat_ofNat] at h1
        rw [Nat.mod_eq_of_lt (by unfold Fits at houtfit; omega)] at h1
        omega
      rw [hmem8_out _ hnw16, hmem4_in i.val hi16]
    · have hi' : i.val - 16 < 16 := by omega
      have hidx1 : a.out + i.val = a.out + 16 + (i.val - 16) := by omega
      have hidx2 : a.bytes_1 + i.val = a.bytes_1 + 16 + (i.val - 16) := by omega
      have hidx3 : a.bytes_2 + i.val = a.bytes_2 + 16 + (i.val - 16) := by omega
      rw [hidx1, hidx2, hidx3]
      exact hmem8_in16 (i.val - 16) hi'
  have hunchanged : ∀ p, ¬spec.writable m a p → ¬spec.resourceFootprint m a p →
      ¬stack e p → (project e f trace).after p = m p := by
    intro p hnw _ _
    change f.mem.read p = m p
    rw [hmem10, hmem9, hmem8_out32 p hnw, hadm.memory]
  have hguar : spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) :=
    { result := hres
      writes := fun p hp => by rw [hwrites_nil] at hp; cases hp
      reads := fun p hp => by rw [hreads_nil] at hp; cases hp
      unchanged := hunchanged
      rollback := fun hne => absurd hstatus hne
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcalls_nil] at hc; cases hc
      stack := by rw [hstack_eq]; exact Nat.le_refl _
      steps := by change trace.length ≤ 10; exact Nat.le_refl _
      effects := rfl }
  have hret : Returned e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hrip10.trans hret_same
    · change (X86.step i37 s9).regs.get .rsp = e.cpu.regs.get .rsp + 8
      rw [hrsp10, hrsp9]; rfl
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.mem_nil_iff, or_false] at hg
      have hgne : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hgne2 : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change (X86.step i37 s9).regs.get g = e.cpu.regs.get g
      rw [hreg10 g hgne]
      change (X86.step i35 s8).regs.get g = e.cpu.regs.get g
      rw [hreg9 g hgne2, hregs8_eq]
    · have hfl8_eq : s8.flags = e.cpu.flags := by
        have h1 : s1.flags = e.cpu.flags := hfl1
        have h2 : s2.flags = e.cpu.flags := hfl2.trans h1
        have h3 : s3.flags = e.cpu.flags := hfl3.trans h2
        have h4 : s4.flags = e.cpu.flags := hfl4.trans h3
        have h5 : s5.flags = e.cpu.flags := hfl5.trans h4
        have h6 : s6.flags = e.cpu.flags := hfl6.trans h5
        have h7 : s7.flags = e.cpu.flags := hfl7.trans h6
        exact hfl8.trans h7
      rw [← hadm.direction, hdf10]
      change (X86.step i35 s8).flags.df = _
      rw [hdf9, hfl8_eq]
  exact ⟨trace, f, hrun, hcl, hguar, hret, hreads_nil, hwrites_nil, hcalls_nil, rfl, rfl⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨trace, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ _hpub _hnonsec hex1 hex2
  obtain ⟨tr1, f1', hrun1, hcl1, _, _, hrd1, hwr1, hcll1, heff1, hst1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2, f2', hrun2, hcl2, _, _, hrd2, hwr2, hcll2, heff2, hst2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rw [hp1, hp2]
  exact ⟨hrd1.trans hrd2.symm, hwr1.trans hwr2.symm, hcll1.trans hcll2.symm,
    heff1.trans heff2.symm, hst1.trans hst2.symm⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    (((Regs.set default .rdi (addr a.bytes_1)).set .rsi (addr a.bytes_2)).set .rdx (addr a.out)).set .rsp rsp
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
  have hload : bytesLoaded bytes0 base mem :=
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hent : spec.entry mem.read a := by
    refine ⟨by decide, by unfold Fits a; decide, by decide, by unfold Fits a; decide,
      by decide, by unfold Fits a; decide, by unfold Apart a; decide, by unfold Apart a; decide⟩
  refine ⟨e, mem.read, a, hent, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | n + 3 => simp [argsList] at hi; omega
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, Contract.stackLow, e, cpu, rsp, regs] at hp
        have hp_range : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          change (p - (0x10008#64 + 8 - 8#64)).toNat < 8 at hp
          have hsub : (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 := by decide
          rw [hsub] at hp
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬((p - base).toNat < bytes0.size)
          rw [bytes0_size]; dsimp only [base]; bv_omega
        · rintro (h | h) <;> { unfold Within at h; dsimp only [a] at h; omega }
        · intro h; have h' : Within a.out 32 p := h; unfold Within at h'; dsimp only [a] at h'; omega
      dataApart := fun p hp => by
        have hp' : Within a.out 32 p := hp
        unfold Within at hp'
        dsimp only [a] at hp'
        change ¬((p - base).toNat < bytes0.size)
        rw [bytes0_size]; dsimp only [base]; bv_omega
      codePerm := fun _ _ => ⟨rfl, rfl⟩
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ _ => rfl
      writePerm := fun _ _ => ⟨rfl, rfl⟩ }

end Lantern.Proofs.X86_64.lantern_xor

namespace Lantern.X86_64.lantern_xor

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Xor.Args :=
  Lantern.Proofs.X86_64.lantern_xor.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Xor.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_xor.stepBound

theorem equal : Lantern.Reference.Xor.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_xor.equal

theorem publicTrace : Lantern.Reference.Xor.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_xor.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Xor.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_xor.nonVacuity

end Lantern.X86_64.lantern_xor
