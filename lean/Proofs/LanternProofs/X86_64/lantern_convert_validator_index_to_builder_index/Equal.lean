import LanternReference.ConvertValidatorIndexToBuilderIndex
import LanternModels.X86_64.lantern_convert_validator_index_to_builder_indexImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Effects

/-!
Formal verification of `lantern_convert_validator_index_to_builder_index` on x86-64 (`x86-64-v1`),
covering all 7 guarantee groups of `ARCHITECTURE.md` section 8.
-/
namespace Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_convert_validator_index_to_builder_index
open Lantern.Reference
open Lantern.Reference.ConvertValidatorIndexToBuilderIndex
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

abbrev Args := Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 5

private def i0  : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i3  : Instr := ⟨.bit .btr .q (.reg .rax) (.imm 0x28#64), 5⟩
private def i8  : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
private def i11 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i13 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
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

private theorem bytes0_size : bytes0.size = 14 := by decide

private theorem addr_add_nat (a k : Nat) (hk : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, Lantern.Reference.addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  dsimp only [Within, addr, Lantern.Reference.addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

private theorem readN_toNat_eq_readLE (mem : Mem) (m : Lantern.Reference.Memory) (a n : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : a + n ≤ 2 ^ 64) (hn : n ≤ 8) :
    (mem.readN (addr a) n).toNat = readLE m a n := by
  induction n generalizing a with
  | zero => simp [Mem.readN, readLE]
  | succ n ih =>
    have ih' : (mem.readN (addr a + 1) n).toNat = readLE m (a + 1) n := by
      cases n with
      | zero => simp [Mem.readN, readLE]
      | succ k =>
        have h1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
        have hadd : addr a + 1 = addr (a + 1) := by
          simpa using addr_add_nat a 1 (by omega)
        rw [hadd]
        exact ih (a + 1) h1 (by omega)
    have htail_lt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : (256 : Nat) ^ 7 = 2 ^ 56 := by decide
    have hhi_lt : (mem.readN (addr a + 1) n).toNat < 2 ^ 56 := by omega
    have hlo_lt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
    have hbyte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      simp [byteAt, hm (addr a), addr]
    unfold Mem.readN readLE
    let hi := mem.readN (addr a + 1) n
    let lo := (mem.read (addr a)).setWidth 64
    have hlo_val : lo.toNat = (mem.read (addr a)).toNat := by
      dsimp [lo]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlo_lt (by decide : 256 < 2 ^ 64))]
    have hshl : (hi <<< 8).toNat = hi.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi_lt (by decide)) (by decide)
    have hdisj : (hi <<< 8) &&& lo = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk8 : k < 8
      · simp [BitVec.getLsbD_shiftLeft, hk8]
      · have hlo_false : lo.getLsbD k = false := by
          dsimp [lo]
          rw [BitVec.getLsbD_setWidth]
          simp [hk, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ k)]
        simp [hlo_false]
    have hadd_eq : (hi <<< 8) + lo = (hi <<< 8) ||| lo :=
      BitVec.add_eq_or_of_and_eq_zero (x := hi <<< 8) (y := lo) hdisj
    have hsum_lt : hi.toNat * 256 + lo.toNat < 2 ^ 64 := by omega
    have hor_val : ((hi <<< 8) ||| lo).toNat = hi.toNat * 256 + lo.toNat := by
      rw [← hadd_eq, BitVec.toNat_add, hshl, Nat.mod_eq_of_lt hsum_lt]
    have hieq : hi.toNat = readLE m (a + 1) n := ih'
    change ((hi <<< 8) ||| lo).toNat = (byteAt m a).toNat + 256 * readLE m (a + 1) n
    rw [hor_val, hieq, hlo_val, hbyte]
    omega

private theorem readSize_q_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At m a := by
  simpa [Mem.readSize, u64At] using
    readN_toNat_eq_readLE mem m a 8 hm (by unfold Fits at hfit; exact hfit) (by decide)

private theorem readSize_q_eq_ofNat_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At mem m a hm hfit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt m a)]

private theorem writeN_read_outside (mem : Mem) (a v p : Val) (n : Nat)
    (hp : ∀ i, i < n → p ≠ a + BitVec.ofNat 64 i) :
    (mem.writeN a v n).read p = mem.read p := by
  induction n generalizing mem a v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    have hp0 : p ≠ a := by simpa using hp 0 (by omega)
    have hrest : ∀ i, i < n → p ≠ (a + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have hne := hp (i + 1) (by omega)
      have heq : a + BitVec.ofNat 64 (i + 1) = (a + 1) + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [ih _ (a + 1) (v >>> 8) hrest]
    exact Mem.read_write_ne mem a p _ hp0

private theorem writeSize_q_read_outside (mem : Mem) (a : Nat) (v : Val) (p : Val)
    (hfit : Fits a 8) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 8).read p = mem.read p
  apply writeN_read_outside
  intro j hj heq
  apply hnw
  rw [heq]
  exact within_of_add hfit hj

private theorem mem_writeSize_preserves_loaded (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : Fits a 8)
    (hloaded : bytesLoaded bytes0 base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bytes0.size)) :
    bytesLoaded bytes0 base (mem.writeSize .q (addr a) v) := by
  refine ⟨hloaded.1, fun k => ⟨(hloaded.2 k).1, ?_⟩⟩
  rw [writeSize_q_read_outside mem a v _ ha]
  · exact (hloaded.2 k).2
  · intro hw
    apply hapart _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide : 14 < 2 ^ 64))]
    exact k.isLt

private theorem readLE_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    readLE (mem.writeN (addr a) v 8).read a 8 = v.toNat := by
  have hmem := writeN_in mem 8 (addr a) v
  have hb : ∀ j, j < 8 → ((mem.writeN (addr a) v 8).read (addr (a + j))).toNat =
      ((v >>> (8 * j)).truncate 8).toNat := by
    intro j hj
    have heq := hmem j hj (by decide)
    rw [addr_add_nat a j (by unfold Fits at hfit; omega)] at heq
    rw [heq]
  have hb' : ∀ j, j < 8 → (byteAt (mem.writeN (addr a) v 8).read (a + j)).toNat =
      (v.toNat / 2 ^ (8 * j)) % 256 := by
    intro j hj
    have h0 := hb j hj
    unfold byteAt
    change ((mem.writeN (addr a) v 8).read (addr (a + j))).toNat = _
    rw [h0]
    simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hvlt : v.toNat < 2 ^ 64 := v.isLt
  have h0 : (byteAt (mem.writeN (addr a) v 8).read a).toNat = (v.toNat / 2 ^ (8 * 0)) % 256 := by
    simpa using hb' 0 (by omega)
  have h1 := hb' 1 (by omega)
  have h2 := hb' 2 (by omega)
  have h3 := hb' 3 (by omega)
  have h4 := hb' 4 (by omega)
  have h5 := hb' 5 (by omega)
  have h6 := hb' 6 (by omega)
  have h7 := hb' 7 (by omega)
  simp only [readLE]
  rw [show a + 1 + 1 = a + 2 from rfl, show a + 2 + 1 = a + 3 from rfl,
    show a + 3 + 1 = a + 4 from rfl, show a + 4 + 1 = a + 5 from rfl,
    show a + 5 + 1 = a + 6 from rfl, show a + 6 + 1 = a + 7 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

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
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = s.regs.get .rax &&& ~~~(1#64 <<< 40) ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q (s.getReg .q .rax &&& ~~~(1#64 <<< 40)) =
      s.regs.get .rax &&& ~~~(1#64 <<< 40) := by
    rw [trunc_q, getReg_q]
  have heq : X86.step i3 s =
      ((s.undefBit.2.undefBit.2.undefBit.2.undefBit.2.setFlags { s.flags with
        cf := (s.getReg .q .rax).getLsbD 40
        pf := s.undefBit.1
        af := s.undefBit.2.undefBit.1
        sf := s.undefBit.2.undefBit.2.undefBit.1
        of := s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 }).setReg .q .rax
        (Value.trunc .q (s.getReg .q .rax &&& ~~~(1#64 <<< 40)))).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i3, Op.lockIllegal, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit]
  rw [heq, htr]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, setReg_q_same, Cpu.setFlags, Cpu.undefBit]
  · intro g hg; simp [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg, Cpu.setFlags, Cpu.undefBit]

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i8 s
    s'.ms = none ∧
    s'.mem = s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) ∧
    s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    (∀ g, s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i8 s =
      (s.writeMem .q (s.regs.get .rsi) (s.getReg .q .rax)).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i8, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset]
  rw [heq, getReg_q]
  exact ⟨hlive, rfl, rfl, rfl, fun _ => rfl⟩

private theorem step_i11 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i11 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 0#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i11 s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))
        s.undefBit.1 s.flags)).setReg .d .rax
        (Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, i11, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_ret (s : Cpu) (hlive : s.ms = none)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let s' := X86.step i13 s
    s'.ms = none ∧ s'.mem = s.mem ∧
    s'.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsp = s.regs.get .rsp + 8 ∧
    (∀ g, g ≠ .rsp → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i13 s =
      { (s.setReg .q .rsp (s.regs.get .rsp + 8)) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
    simp [X86.step, hstop, i13, Cpu.readMem, hcan]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · exact setReg_q_same s .rsp _
  · intro g hg; exact setReg_q_ne s .rsp g _ hg

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧
      tr.length ≤ stepBound m a ∧
      tr = [(e.base, i0), (e.base + 3#64, i3), (e.base + 8#64, i8),
        (e.base + 11#64, i11), (e.base + 13#64, i13)] ∧
      Returned e f ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      HoldsU64 f.mem.read a.out (ref m a) ∧
      (∀ p, ¬Within a.out 8 p → f.mem.read p = m p) := by
  rcases hfix with ⟨htext, heoff, hfetch, hload, _⟩
  have hloaded0 : bytesLoaded bytes0 e.base e.cpu.mem := hload ▸ hadm.loaded
  have hrip0 : e.cpu.rip = e.base := by
    simpa [heoff] using hadm.pc
  have harg0 : e.cpu.regs.get .rdi = addr a.validatorIndex := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 1 (by simp [argsList])
  rcases hent with ⟨_halign_v, _halign_o, hfit_v, hfit_o, _hapart⟩
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hloaded0 (by simpa using hrip0) rfl (by decide)
  let s1 := X86.step i0 e.cpu
  obtain ⟨hl1, hm1, hr1, hdf1, hrax1, hreg1⟩ := step_i0 e.cpu hadm.live
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3
      (hm1 ▸ hloaded0) (by rw [hr1, hrip0]) rfl (by decide)
  let s2 := X86.step i3 s1
  obtain ⟨hl2, hm2, hr2, hdf2, hrax2, hreg2⟩ := step_i3 s1 hl1
  have hf8 : e.fetch s2 = some i8 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 8 i8
      (hm2 ▸ hm1 ▸ hloaded0) (by rw [hr2, hr1, hrip0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) rfl (by decide)
  let s3 := X86.step i8 s2
  obtain ⟨hl3, hm3, hr3, hdf3, hreg3⟩ := step_i8 s2 hl2
  have hrsi2 : s2.regs.get .rsi = addr a.out := by
    rw [hreg2 .rsi (by decide), hreg1 .rsi (by decide), harg1]
  have hapart_out_code : ∀ q, Within a.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
    intro q hq hc
    apply hadm.dataApart q hq
    unfold Contract.code
    rw [htext]
    have hbase_le : e.base.toNat + bytes0.size ≤ 2 ^ 64 := hloaded0.1
    have hq_sub : q.toNat = e.base.toNat + (q - e.base).toNat ∨ q.toNat < e.base.toNat := by
      by_cases hlt : q.toNat < e.base.toNat
      · exact Or.inr hlt
      · left
        have hsub : (q - e.base).toNat = q.toNat - e.base.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
    rcases hq_sub with hq_eq | hq_lt
    · omega
    · have hsub : (q - e.base).toNat = 2 ^ 64 + q.toNat - e.base.toNat := by
        rw [BitVec.toNat_sub]; omega
      omega
  have hloaded3 : bytesLoaded bytes0 e.base s3.mem := by
    rw [hm3, hrsi2, hm2, hm1]
    exact mem_writeSize_preserves_loaded e.base e.cpu.mem a.out (s2.regs.get .rax)
      hfit_o hloaded0 hapart_out_code
  have hf11 : e.fetch s3 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s3 11 i11 hloaded3
      (by rw [hr3, hr2, hr1, hrip0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) rfl (by decide)
  let s4 := X86.step i11 s3
  obtain ⟨hl4, hm4, hr4, hdf4, hrax4, hreg4⟩ := step_i11 s3 hl3
  have hf13 : e.fetch s4 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s4 13 i13 (hm4 ▸ hloaded3)
      (by rw [hr4, hr3, hr2, hr1, hrip0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]) rfl (by decide)
  let s5 := X86.step i13 s4
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hreg4 .rsp (by decide), hreg3 .rsp, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
  have hm4_rsp : s4.mem.readSize .q (s4.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hm4, hm3, hrsi2, hm2, hm1, hrsp4]
    have hread : ∀ p, Within (e.cpu.regs.get .rsp).toNat 8 p → ¬Within a.out 8 p := by
      intro p hp hw
      have hstk : Contract.stack e p := by
        unfold Contract.stack stackLow
        rw [hbound]
        have hfits := hadm.stackFits
        have hlow : (e.cpu.regs.get .rsp + 8 - 8#64).toNat = (e.cpu.regs.get .rsp).toNat := by
          rw [show (8 : Val) = 8#64 from rfl, BitVec.add_sub_cancel]
        change ((p - (e.cpu.regs.get .rsp + 8 - 8#64)).toNat < 8)
        have hsub : (p - (e.cpu.regs.get .rsp + 8 - 8#64)).toNat = p.toNat - (e.cpu.regs.get .rsp).toNat := by
          rw [BitVec.toNat_sub, hlow]; have := hp.1; omega
        rw [hsub]; have := hp.1; have := hp.2; omega
      exact (hadm.stackApart p hstk).2.2 hw
    change (e.cpu.mem.writeN (addr a.out) (s2.regs.get .rax) 8).readN (e.cpu.regs.get .rsp) 8 =
      e.cpu.mem.readN (e.cpu.regs.get .rsp) 8
    have hpt : ∀ j < 8, (e.cpu.mem.writeN (addr a.out) (s2.regs.get .rax) 8).read
        (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) =
        e.cpu.mem.read (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      intro j hj
      apply writeN_read_outside
      intro k hk heq
      have hfit_stk := hadm.stackFits
      have hp_in : Within (e.cpu.regs.get .rsp).toNat 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        dsimp only [Within]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat + j < 2 ^ 64)]
        omega
      apply hread _ hp_in
      rw [heq]
      exact within_of_add hfit_o hk
    have hreadN_eq : ∀ n ≤ 8, ∀ off, off + n ≤ 8 →
        (e.cpu.mem.writeN (addr a.out) (s2.regs.get .rax) 8).readN
          (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) n =
        e.cpu.mem.readN (e.cpu.regs.get .rsp + BitVec.ofNat 64 off) n := by
      intro n hn
      induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
        intro off hoff
        unfold Mem.readN
        have hadd1 : e.cpu.regs.get .rsp + BitVec.ofNat 64 off + 1 =
            e.cpu.regs.get .rsp + BitVec.ofNat 64 (off + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        rw [hadd1, ihn (by omega) (off + 1) (by omega), hpt off (by omega)]
    simpa using hreadN_eq 8 (by omega) 0 (by omega)
  have hcan4 : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
    rw [hm4_rsp]; exact hadm.returnCanonical
  obtain ⟨_hl5, hm5, hr5, hdf5, hrsp5, hreg5⟩ := step_ret s4 hl4 hcan4
  have hrax2_val : s2.regs.get .rax = BitVec.ofNat 64 (ref m a) := by
    rw [hrax2, hrax1, harg0, readSize_q_eq_ofNat_u64At e.cpu.mem m a.validatorIndex hadm.memory hfit_v]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a), ref_eq_clear40]
  have hholds : HoldsU64 s5.mem.read a.out (ref m a) := by
    refine ⟨ref_lt m a, ?_⟩
    rw [hm5, hm4, hm3, hrsi2, hrax2_val]
    unfold u64At Mem.writeSize
    change readLE (s2.mem.writeN (addr a.out) (BitVec.ofNat 64 (ref m a)) 8).read a.out 8 = ref m a
    rw [readLE_write8 _ a.out _ hfit_o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ref_lt m a)]
  have houtside : ∀ p, ¬Within a.out 8 p → s5.mem.read p = m p := by
    intro p hnw
    rw [hm5, hm4, hm3, hrsi2, hm2, hm1]
    rw [writeSize_q_read_outside e.cpu.mem a.out _ p hfit_o hnw]
    exact hadm.memory p
  have hret : Returned e s5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hr5, hm4_rsp]
    · rw [hrsp5, hrsp4]
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hne_rax : g ≠ .rax := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rsp : g ≠ .rsp := by
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hreg5 g hne_rsp, hreg4 g hne_rax, hreg3 g, hreg2 g hne_rax, hreg1 g hne_rax]
    · rw [hdf5, hdf4, hdf3, hdf2, hdf1]; exact hadm.direction
  have hrun : Run e.fetch e.cpu
      [(e.base, i0), (e.base + 3#64, i3), (e.base + 8#64, i8),
       (e.base + 11#64, i11), (e.base + 13#64, i13)] s5 := by
    have h0 := Run.step hadm.live hf0 (Run.step hl1 hf3 (Run.step hl2 hf8
      (Run.step hl3 hf11 (Run.step hl4 hf13 (Run.nil s5)))))
    have hs1_rip : s1.rip = e.base + 3#64 := by rw [hr1, hrip0]
    have hs2_rip : s2.rip = e.base + 8#64 := by rw [hr2, hs1_rip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hs3_rip : s3.rip = e.base + 11#64 := by rw [hr3, hs2_rip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hs4_rip : s4.rip = e.base + 13#64 := by rw [hr4, hs3_rip]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hrip0, hs1_rip, hs2_rip, hs3_rip, hs4_rip] at h0
    exact h0
  refine ⟨s5, _, hrun, by simp [closes, isReturn, isCall, i0, i3, i8, i11, i13],
    by simp [stepBound], rfl, hret, ?_, hholds, houtside⟩
  rw [hreg5 .rax (by decide), hrax4]
  rfl

private theorem obs_properties (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    let tr := [(e.base, i0), (e.base + 3#64, i3), (e.base + 8#64, i8),
      (e.base + 11#64, i11), (e.base + 13#64, i13)]
    let obs := observe e.cpu (tr.map Prod.snd)
    dataBytes e false obs =
      (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) ∧
    dataBytes e true obs =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 := by
  have harg0 : e.cpu.regs.get .rdi = addr a.validatorIndex := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.out := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 1 (by simp [argsList])
  obtain ⟨hl1, _hm1, _hr1, _hdf1, _hrax1, hreg1⟩ := step_i0 e.cpu hadm.live
  let s1 := X86.step i0 e.cpu
  obtain ⟨hl2, _hm2, _hr2, _hdf2, _hrax2, hreg2⟩ := step_i3 s1 hl1
  let s2 := X86.step i3 s1
  obtain ⟨hl3, _hm3, _hr3, _hdf3, hreg3⟩ := step_i8 s2 hl2
  let s3 := X86.step i8 s2
  obtain ⟨hl4, _hm4, _hr4, _hdf4, _hrax4, hreg4⟩ := step_i11 s3 hl3
  let s4 := X86.step i11 s3
  have hrsi2 : s2.regs.get .rsi = addr a.out := by
    rw [hreg2 .rsi (by decide), hreg1 .rsi (by decide), harg1]
  have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hreg4 .rsp (by decide), hreg3 .rsp, hreg2 .rsp (by decide), hreg1 .rsp (by decide)]
  have hret_filt := ret_accesses_filtered e s4 i13 rfl (by rw [hbound]; change 8 ≤ 8; decide)
    (by rw [hbound]; change 8 < 2 ^ 64; decide) hrsp4
  have hreads : dataBytes e false
      (observe e.cpu [i0, i3, i8, i11, i13]) =
      (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) := by
    have hacc0 : dataAccesses i0 e.cpu = some [⟨false, addr a.validatorIndex, 8⟩] := by
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, i0, harg0]
    have hacc3 : dataAccesses i3 s1 = some [] := by simp [dataAccesses, operandAccess, i3]
    have hacc8 : dataAccesses i8 s2 = some [⟨true, addr a.out, 8⟩] := by
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, i8, hrsi2]
    have hacc11 : dataAccesses i11 s3 = some [] := by simp [dataAccesses, operandAccess, i11]
    simp only [observe, dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    change (((([dataAccesses i0 e.cpu, dataAccesses i3 s1, dataAccesses i8 s2,
      dataAccesses i11 s3, dataAccesses i13 s4].map (·.getD [])).flatten).filter
      (·.write == false)).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) = _
    have hacc13 : dataAccesses i13 s4 = some [⟨false, s4.regs.get .rsp, 8⟩] := by
      simp [dataAccesses, i13]
    rw [hacc0, hacc3, hacc8, hacc11, hacc13]
    simp only [Option.getD_some, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.nil_append]
    change (((([⟨false, addr a.validatorIndex, 8⟩, ⟨true, addr a.out, 8⟩,
      ⟨false, s4.regs.get .rsp, 8⟩]).filter (·.write == false)).flatMap
      DataAccess.addresses).filter _ ) = _
    have hret_r : (DataAccess.addresses ⟨false, s4.regs.get .rsp, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) = [] := by
      simpa [accessOf, hacc13] using hret_filt
    change (DataAccess.addresses ⟨false, addr a.validatorIndex, 8⟩ ++
        DataAccess.addresses ⟨false, s4.regs.get .rsp, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) = _
    rw [List.filter_append, hret_r, List.append_nil]
  have hwrites : dataBytes e true
      (observe e.cpu [i0, i3, i8, i11, i13]) =
      (DataAccess.addresses ⟨true, addr a.out, 8⟩).filter
        (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) := by
    have hacc0 : dataAccesses i0 e.cpu = some [⟨false, addr a.validatorIndex, 8⟩] := by
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, i0, harg0]
    have hacc3 : dataAccesses i3 s1 = some [] := by simp [dataAccesses, operandAccess, i3]
    have hacc8 : dataAccesses i8 s2 = some [⟨true, addr a.out, 8⟩] := by
      simp [dataAccesses, operandAccess, Ea.addr, Ea.offset, i8, hrsi2]
    have hacc11 : dataAccesses i11 s3 = some [] := by simp [dataAccesses, operandAccess, i11]
    have hacc13 : dataAccesses i13 s4 = some [⟨false, s4.regs.get .rsp, 8⟩] := by
      simp [dataAccesses, i13]
    simp only [observe, dataBytes, accessList, accessOf, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    change (((([dataAccesses i0 e.cpu, dataAccesses i3 s1, dataAccesses i8 s2,
      dataAccesses i11 s3, dataAccesses i13 s4].map (·.getD [])).flatten).filter
      (·.write == true)).flatMap DataAccess.addresses).filter
      (fun p => !decide (Contract.stack e p) && !decide (Contract.code e p)) = _
    rw [hacc0, hacc3, hacc8, hacc11, hacc13]
    simp [List.flatten]
  have hcalls : calls e (observe e.cpu [i0, i3, i8, i11, i13]) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    simp only [observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hstk : stackUse e (observe e.cpu [i0, i3, i8, i11, i13]) = 8 := by
    apply stackUse_eq_of_const _ _ 8
    · intro x hx
      simp only [observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8
        rw [hreg1 .rsp (by decide), BitVec.add_comm, BitVec.add_sub_cancel]; decide
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat = 8
        rw [hreg2 .rsp (by decide), hreg1 .rsp (by decide), BitVec.add_comm, BitVec.add_sub_cancel]; decide
      · change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat = 8
        rw [hreg3 .rsp, hreg2 .rsp (by decide), hreg1 .rsp (by decide), BitVec.add_comm, BitVec.add_sub_cancel]; decide
      · change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat = 8
        rw [hrsp4, BitVec.add_comm, BitVec.add_sub_cancel]; decide
    · simp [observe]
  exact ⟨hreads, hwrites, hcalls, hstk⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hb⟩
  obtain ⟨f, tr, hrun, hcl, hlen, htr, hret, hrax, hholds, hout⟩ := eval_fn e m a hent hfix hadm hb
  have hobs := obs_properties e m a hfix hadm hb
  refine ⟨⟨f, project e f tr, ⟨tr, hrun, hcl, rfl⟩⟩, ?_⟩
  intro f' run' ⟨tr', hrun', hcl', hproj'⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hrun' hcl'
  subst hproj'
  refine ⟨?_, hret⟩
  refine
    { result := by simp only [project, hrax]; exact ⟨rfl, hholds⟩
      writes := fun p hp => by
        change p ∈ dataBytes e true (observe e.cpu (tr.map Prod.snd)) at hp
        rw [htr] at hp
        change p ∈ dataBytes e true (observe e.cpu _) at hp
        rw [hobs.2.1] at hp
        simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hent.2.2.2.1 hj)
      reads := fun p hp => by
        change p ∈ dataBytes e false (observe e.cpu (tr.map Prod.snd)) at hp
        rw [htr] at hp
        change p ∈ dataBytes e false (observe e.cpu _) at hp
        rw [hobs.1] at hp
        simp only [List.mem_filter, DataAccess.addresses, List.mem_map, List.mem_range,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hent.2.2.1 hj)
      unchanged := fun p hnw _ _ => hout p hnw
      rollback := fun hnz => by simp [project, hrax, Status.OK] at hnz
      noFailedEffects := fun hnz => by simp [project, hrax, Status.OK] at hnz
      calls := fun c hc => by
        change c ∈ calls e (observe e.cpu (tr.map Prod.snd)) at hc
        rw [htr] at hc
        change c ∈ calls e (observe e.cpu _) at hc
        rw [hobs.2.2.1] at hc
        nomatch hc
      stack := by
        change stackUse e (observe e.cpu (tr.map Prod.snd)) ≤ spec.stackBound .x86_64 m a
        rw [htr]
        change stackUse e (observe e.cpu _) ≤ spec.stackBound .x86_64 m a
        rw [hobs.2.2.2]; exact Nat.le_refl _
      steps := by simpa [project] using hlen
      effects := rfl }

private theorem filter_pred_eq (e₁ e₂ : Env) (hbase : e₁.base = e₂.base)
    (htext : e₁.textSize = e₂.textSize)
    (hrsp : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp)
    (hbound : e₁.bound = e₂.bound) :
    (fun p => !decide (Contract.stack e₁ p) && !decide (Contract.code e₁ p)) =
    (fun p => !decide (Contract.stack e₂ p) && !decide (Contract.code e₂ p)) := by
  funext p
  have hs : decide (Contract.stack e₁ p) = decide (Contract.stack e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.stack stackLow; rw [hrsp, hbound]
  have hc : decide (Contract.code e₁ p) = decide (Contract.code e₂ p) := by
    simp only [decide_eq_decide]; unfold Contract.code; rw [hbase, htext]
  rw [hs, hc]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩
    hpub hagree hex1 hex2
  obtain ⟨f1', tr1, hrun1, hcl1, _, htr1, _, _, _, _⟩ := eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨f2', tr2, hrun2, hcl2, _, htr2, _, _, _, _⟩ := eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  have hobs1 := obs_properties e₁ m₁ a hfix1 hadm1 hb1
  have hobs2 := obs_properties e₂ m₂ a hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  obtain ⟨hbase, htext, _heoff, hbound_eq, _hrip_eq, hrsp_eq, _hdf_eq, _harg_eq⟩ := hpub
  have hpred_eq := filter_pred_eq e₁ e₂ hbase htext hrsp_eq hbound_eq
  rw [htr1, htr2]
  dsimp [project]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hobs1.1, hobs2.1, hpred_eq]
  · rw [hobs1.2.1, hobs2.2.1, hpred_eq]
  · rw [hobs1.2.2.1, hobs2.2.2.1]
  · rfl

private theorem bytes0_mem_read_all :
    ∀ k : Fin bytes0.size,
      let base : Val := 0x1000#64
      let mem : Mem :=
        { bytes := (List.finRange bytes0.size).map fun i =>
            (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
      canonical (base + BitVec.ofNat 64 k.val) = true ∧
      mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes0[k.val].toNat := by
  decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨0x20000, 0x20100⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem :=
    { bytes := (List.finRange bytes0.size).map fun i =>
        (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes0[i.val].toNat) }
  let regs : Regs :=
    { rdi := addr a.validatorIndex
      rsi := addr a.out
      rsp := rsp }
  let cpu : Cpu :=
    { regs := regs
      rip := base
      flags := { df := false }
      mem := mem
      ms := none }
  let auth : Authority :=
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
  refine ⟨e, mem.read, a, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  · refine ⟨by decide, by decide, by unfold Fits; decide, by unfold Fits; decide,
      by unfold Apart; dsimp [a]; omega⟩
  · refine
      { valid := trivial
        loaded := ⟨by decide, bytes0_mem_read_all⟩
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
          · change ¬(p - 0x1000#64).toNat < 14; bv_omega
          · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
          · rintro ⟨h1, h2⟩; dsimp [a] at h1 h2; omega
        dataApart := fun p ⟨h1, h2⟩ => by
          change ¬(p - 0x1000#64).toNat < 14
          dsimp [a] at h1 h2; bv_omega
        codePerm := fun p hp => ⟨Or.inl hp, hp⟩
        stackPerm := fun p hp => ⟨Or.inr (Or.inl hp), Or.inl hp⟩
        readPerm := fun p hp => Or.inr (Or.inr (Or.inl hp))
        writePerm := fun p hp => ⟨Or.inr (Or.inr (Or.inr hp)), Or.inr hp⟩ }

end Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index

namespace Lantern.X86_64.lantern_convert_validator_index_to_builder_index

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args :=
  Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ConvertValidatorIndexToBuilderIndex.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index.stepBound

theorem equal : Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index.equal

theorem publicTrace : Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ConvertValidatorIndexToBuilderIndex.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_convert_validator_index_to_builder_index.nonVacuity

end Lantern.X86_64.lantern_convert_validator_index_to_builder_index
