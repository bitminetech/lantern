import X86.Theorems
import LanternReference.GetSetBitCount
import LanternModels.X86_64.lantern_get_set_bit_countImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence, public-trace
non-interference, and non-vacuity proofs for `lantern_get_set_bit_count`
(`phase0`..`gloas` × `mainnet`/`minimal`, 31 bytes).
-/
namespace Lantern.Proofs.X86_64.lantern_get_set_bit_count

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_set_bit_count
open Lantern.Reference
open Lantern.Reference.GetSetBitCount
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetSetBitCount.spec
abbrev argsList := Lantern.Reference.GetSetBitCount.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  6 * u64At m a.length + 8

private abbrev i0  : Instr := ⟨.mov .q (.reg .rsi false) (.mem { base := some .rsi }), 3⟩
private abbrev i3  : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i5  : Instr := ⟨.bin .xor .d (.reg .rcx false) (.reg .rcx false), 2⟩
private abbrev i7  : Instr := ⟨.bin .cmp .q (.reg .rcx false) (.reg .rsi false), 3⟩
private abbrev i10 : Instr := ⟨.jcc .ae 13#64, 2⟩
private abbrev i12 : Instr := ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩
private abbrev i16 : Instr := ⟨.bin .adc .q (.reg .rax false) (.imm 0#64), 4⟩
private abbrev i20 : Instr := ⟨.un .inc .q (.reg .rcx false), 3⟩
private abbrev i23 : Instr := ⟨.jmp (.rel 0xffffffffffffffee#64), 2⟩
private abbrev i25 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩
private abbrev i28 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i30 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0  => some i0
  | 3  => some i3
  | 5  => some i5
  | 7  => some i7
  | 10 => some i10
  | 12 => some i12
  | 16 => some i16
  | 20 => some i20
  | 23 => some i23
  | 25 => some i25
  | 28 => some i28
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
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with
    admissible := fun e m a =>
      base.admissible e m a ∧ ∀ p, spec.readable m a p → canonical p = true }

private theorem bytes0_size : bytes0.size = 31 := by decide

/-! ### BitVec & Address Arithmetic Helpers -/

private theorem run_cons {fetch : Cpu → Option Instr} {s s1 f : Cpu} {i : Instr} {pc : Val}
    {tr : List (Val × Instr)} (hlive : s.ms = none) (hfetch : fetch s = some i)
    (hpc : s.rip = pc) (hstep : s1 = X86.step i s) (hrest : Run fetch s1 tr f) :
    Run fetch s ((pc, i) :: tr) f := by
  subst hpc; subst hstep; exact .step hlive hfetch hrest

private theorem observe_cons (s s1 : Cpu) (i : Instr) (rest : List Instr)
    (hstep : s1 = X86.step i s) :
    observe s (i :: rest) = (s, i) :: observe s1 rest := by
  subst hstep; rfl

private theorem writeView_q (old new : Val) : Value.writeView .q old new = new := by
  rfl

private theorem ofNat_sshiftRight_3 {k : Nat} (hk : k < 2 ^ 63) :
    (BitVec.ofNat 64 k).sshiftRight 3 = BitVec.ofNat 64 (k / 8) := by
  have hlt264 : k < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 k).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt264]
    exact decide_eq_false (by change ¬(9223372036854775808 ≤ k); omega)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hdiv : k / 2 ^ (3 + i) = (k / 8) / 2 ^ i := by
    rw [Nat.pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ 3)]
  by_cases hlt : i < 61
  · have h3i : 3 + i < 64 := by omega
    have hnotle : ¬(64 ≤ i) := by omega
    simp only [hnotle, decide_false, Bool.not_false, Bool.true_and, h3i, ↓reduceIte,
      BitVec.getLsbD_ofNat, hi, decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · have hnotlt : ¬(3 + i < 64) := by omega
    have hnotle : ¬(64 ≤ i) := by omega
    have hpow : 2 ^ 60 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hzero : (k / 8) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
    simp only [hnotle, decide_false, Bool.not_false, Bool.true_and, hnotlt, ↓reduceIte, hmsb,
      BitVec.getLsbD_ofNat, hi, decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow, hzero]
    rfl

private theorem sext_q (v : Val) : Value.sext .q v = v := by
  have hmask : ~~~Size.q.mask = 0#64 := by decide
  unfold Value.sext
  rw [trunc_q, hmask, BitVec.or_zero]
  cases Value.msb .q v <;> rfl

private theorem add_ofNat_eq {a k : Nat} (_h : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem writeView_d_zero (v : Val) : Value.writeView .d v 0#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (Value.trunc .d 0#64).toNat = 0
  decide

private theorem adc_add_bit (x : Nat) (b : Bool) (hx : x + 1 < 2 ^ 64) :
    Value.writeView .q (BitVec.ofNat 64 x)
      (Flags.adcResult .q (BitVec.ofNat 64 x) (Value.trunc .q 0#64) b) =
      BitVec.ofNat 64 (x + b.toNat) := by
  rw [writeView_q, trunc_q]
  unfold Flags.adcResult
  rw [trunc_q]
  have hx64 : (BitVec.ofNat 64 x).toNat = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, Flags.carryVal]
  · change BitVec.ofNat 64 x + 0#64 + 0#64 = BitVec.ofNat 64 x
    rw [BitVec.add_zero, BitVec.add_zero]
  · change BitVec.ofNat 64 x + 0#64 + 1#64 = BitVec.ofNat 64 (x + 1)
    rw [BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, hx64]

private theorem inc_val (k : Nat) (hk : k + 1 < 2 ^ 64) :
    Value.writeView .q (BitVec.ofNat 64 k) (Flags.addResult .q (BitVec.ofNat 64 k) 1) =
      BitVec.ofNat 64 (k + 1) := by
  rw [writeView_q]
  unfold Flags.addResult
  rw [trunc_q]
  have hk64 : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, hk64]

private theorem sub_cf_lt {k n : Nat} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) (f : Flags) :
    (Flags.sub .q (BitVec.ofNat 64 k) (BitVec.ofNat 64 n) f).cf = decide (k < n) := by
  unfold Flags.sub Flags.subCF
  simp only [uval_q, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]

private theorem readN_eq_of_pointwise (m1 m2 : Mem) (p : Val) :
    ∀ n, (∀ i < n, m1.read (p + BitVec.ofNat 64 i) = m2.read (p + BitVec.ofNat 64 i)) →
      m1.readN p n = m2.readN p n
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : m1.read p = m2.read p := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : m1.readN (p + 1) n = m2.readN (p + 1) n :=
      readN_eq_of_pointwise m1 m2 (p + 1) n fun i hi => by
        have hadd : (p + 1) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.add_comm]
        rw [hadd]
        exact h (i + 1) (by omega)
    unfold Mem.readN
    rw [h0, hrest]

private theorem canonical_of_lt_2p47 (v : Val) (hv : v.toNat < 2 ^ 47) :
    canonical v = true := by
  unfold canonical
  have hlt : v.toNat < 140737488355328 := hv
  have hsh : (v >>> 47) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  simp [hsh]

/-! ### Per-Instruction Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    X86.step i0 s =
      { s with
        regs := s.regs.set .rsi (s.mem.readSize .q (s.regs.get .rsi))
        rip := s.rip + 3#64 } := by
  rw [step_mov_reg_mem .q .rsi { base := some .rsi } hlive rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    X86.step i3 s =
      { s with
        regs := s.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 2#64 } := by
  rw [step_xor_reg_reg .d .rax .rax hlive]
  have hx : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc]
  rw [hx]
  simp only [writeView_d_zero]

private theorem step_i5 (s : Cpu) (hlive : s.ms = none) :
    X86.step i5 s =
      { s with
        regs := s.regs.set .rcx 0#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 2#64 } := by
  rw [step_xor_reg_reg .d .rcx .rcx hlive]
  have hx : Value.trunc .d (s.getReg .d .rcx ^^^ s.getReg .d .rcx) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc]
  rw [hx]
  simp only [writeView_d_zero]

private theorem step_i25 (s : Cpu) (hlive : s.ms = none) :
    X86.step i25 s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax)
        rip := s.rip + 3#64 } := by
  rw [step_mov_mem_reg .q { base := some .rdx } .rax hlive rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

private theorem step_i28 (s : Cpu) (hlive : s.ms = none) :
    X86.step i28 s =
      { s with
        regs := s.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 2#64 } :=
  step_i3 s hlive

/-! ### Loop Invariant & Execution -/

private structure LoopState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (k : Nat) (s : Cpu) : Prop where
  live : s.ms = none
  rip : s.rip = e.base + 7#64
  mem : s.mem = e.cpu.mem
  df : s.flags.df = false
  rdi : s.regs.get .rdi = addr a.bits
  rsi : s.regs.get .rsi = BitVec.ofNat 64 (u64At m a.length)
  rdx : s.regs.get .rdx = addr a.out
  rax : s.regs.get .rax = BitVec.ofNat 64 (setBitCount m a.bits k)
  rcx : s.regs.get .rcx = BitVec.ofNat 64 k
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g

private def loopTrace (base : Val) : Nat → List (Val × Instr)
  | 0 =>
    [(base + 7#64, i7), (base + 10#64, i10), (base + 25#64, i25),
     (base + 28#64, i28), (base + 30#64, i30)]
  | rem + 1 =>
    [(base + 7#64, i7), (base + 10#64, i10), (base + 12#64, i12),
     (base + 16#64, i16), (base + 20#64, i20), (base + 23#64, i23)] ++
      loopTrace base rem

private theorem loopTrace_length (base : Val) :
    ∀ rem, (loopTrace base rem).length = 6 * rem + 5
  | 0 => rfl
  | rem + 1 => by
    simp only [loopTrace, List.length_append, List.length_cons, List.length_nil]
    rw [loopTrace_length base rem]
    omega

private theorem loopTrace_no_call (base : Val) :
    ∀ rem, ∀ p ∈ loopTrace base rem, isCall p.2 = false
  | 0, p, hp => by
    simp only [loopTrace, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
  | rem + 1, p, hp => by
    simp only [loopTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | hrec
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact loopTrace_no_call base rem p hrec

private theorem loopTrace_closes (base : Val) :
    ∀ rem, closes 0 (loopTrace base rem) = true
  | 0 => by simp [loopTrace, closes, isReturn, isCall]
  | rem + 1 => by
    simp only [loopTrace, List.cons_append, List.nil_append, closes, isReturn, isCall,
      Bool.false_eq_true, ↓reduceIte]
    exact loopTrace_closes base rem

private def loopAccesses (a : Args) : Nat → Nat → List DataAccess
  | _, 0 => []
  | k, rem + 1 => [⟨false, addr (a.bits + k / 8), 1⟩] ++ loopAccesses a (k + 1) rem

private theorem loopAccesses_within (a : Args) (n : Nat) (hfit : Fits a.bits (byteLen n)) :
    ∀ rem k, k + rem = n → ∀ acc ∈ loopAccesses a k rem,
      acc.write = false ∧ ∀ p ∈ acc.addresses, Within a.bits (byteLen n) p
  | 0, _, _, acc, hacc => by simp [loopAccesses] at hacc
  | rem + 1, k, hsum, acc, hacc => by
    simp only [loopAccesses, List.cons_append, List.nil_append, List.mem_cons] at hacc
    rcases hacc with rfl | hrec
    · refine ⟨rfl, fun p hp => ?_⟩
      simp only [DataAccess.addresses, List.range_one, List.map_cons, List.map_nil,
        BitVec.add_zero, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      have hklt : k < n := by omega
      have hdiv : k / 8 < byteLen n := bit_lt_byteLen hklt
      have hbits_lt : a.bits + k / 8 < 2 ^ 64 := by unfold Fits at hfit; omega
      have hto : (addr (a.bits + k / 8)).toNat = a.bits + k / 8 := by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_lt]
      exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
    · exact loopAccesses_within a n hfit rem (k + 1) (by omega) acc hrec

private theorem run_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hload : bytesLoaded bytes0 e.base e.cpu.mem)
    (hfetch : e.fetch = fetchAt bytes0 instrAt e.base)
    (htsize : e.textSize = bytes0.size)
    (hretCan : canonical (e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)) = true)
    (hmemEq : ∀ p, e.cpu.mem.read p = m p)
    (hbound : e.bound = 8)
    (hstkApart : ∀ p, stack e p → ¬Within a.out 8 p)
    (hdataApart : ∀ p, Within a.out 8 p → ¬Contract.code e p)
    (hent : spec.entry m a)
    (hcan : ∀ p, spec.readable m a p → canonical p = true) :
    ∀ rem k s, k + rem = u64At m a.length → LoopState e m a k s →
      ∃ f, Run e.fetch s (loopTrace e.base rem) f ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
        f.regs.get .rax = 0#64 ∧
        f.flags.df = false ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.mem = e.cpu.mem.writeSize .q (addr a.out)
          (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) ∧
        accessList (observe s ((loopTrace e.base rem).map Prod.snd)) =
          loopAccesses a k rem ++
            [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] ∧
        (∀ x ∈ observe s ((loopTrace e.base rem).map Prod.snd),
          (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) := by
  intro rem
  induction rem with
  | zero =>
    intro k s hsum hs
    have hkn : k = u64At m a.length := by omega
    subst hkn
    have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
    have hn64 : u64At m a.length < 2 ^ 64 := by omega
    have hfitOut : Fits a.out 8 := hent.2.2.2.2.2.1
    have hs_load : bytesLoaded bytes0 e.base s.mem := by rw [hs.mem]; exact hload
    -- i7: cmp %rsi, %rcx
    have hf7 : e.fetch s = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 7 i7 hs_load hs.rip rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : Cpu, s1 = X86.step i7 s := ⟨_, rfl⟩
    have hs1_eq : s1 =
        { s with
          flags := Flags.sub .q (s.getReg .q .rcx) (s.getReg .q .rsi) s.flags
          rip := s.rip + 3#64 } :=
      hs1_def.trans (step_cmp_reg_reg .q .rcx .rsi hs.live)
    have hs1_cf : s1.flags.cf = false := by
      rw [hs1_eq]
      dsimp only
      rw [getReg_q, getReg_q, hs.rcx, hs.rsi, sub_cf_lt hn64 hn64]
      simp
    have hs1_df : s1.flags.df = false := by rw [hs1_eq]; exact hs.df
    have hs1_rip : s1.rip = e.base + 10#64 := by
      rw [hs1_eq]; dsimp only; rw [hs.rip, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]; exact hs.mem
    have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hs.live
    -- i10: jae +13 (taken)
    have hf10 : e.fetch s1 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 10 i10 (by rw [hs1_mem]; exact hload)
        hs1_rip rfl (by rw [bytes0_size]; decide)
    have hcan25 : canonical (s1.rip + 2#64 + 13#64) = true := by
      rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]
      exact bytesLoaded_canonical_at hload 25 (by rw [bytes0_size]; decide)
    have hcond10 : Cc.ae.eval s1.flags = true := by simp [Cc.eval, hs1_cf]
    obtain ⟨s2, hs2_def⟩ : ∃ s2 : Cpu, s2 = X86.step i10 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = { s1 with rip := (s1.rip + 2#64) + 13#64 } := by
      rw [hs2_def, step_jcc .ae 13#64 hs1_live (fun _ => hcan25)]
      simp [hcond10]
    have hs2_rip : s2.rip = e.base + 25#64 := by
      rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq]; exact hs1_mem
    have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
    have hs2_rdx : s2.regs.get .rdx = addr a.out := by rw [hs2_eq, hs1_eq]; exact hs.rdx
    have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length)) := by
      rw [hs2_eq, hs1_eq]; exact hs.rax
    have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_eq, hs1_eq]; exact hs.rsp
    -- i25: mov %rax, (%rdx)
    have hf25 : e.fetch s2 = some i25 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s2 25 i25 (by rw [hs2_mem]; exact hload)
        hs2_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s3, hs3_def⟩ : ∃ s3 : Cpu, s3 = X86.step i25 s2 := ⟨_, rfl⟩
    have hs3_eq : s3 =
        { s2 with
          mem := s2.mem.writeSize .q (s2.regs.get .rdx) (s2.regs.get .rax)
          rip := s2.rip + 3#64 } :=
      hs3_def.trans (step_i25 s2 hs2_live)
    have hs3_rip : s3.rip = e.base + 28#64 := by
      rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem.writeSize .q (addr a.out)
        (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) := by
      rw [hs3_eq]; dsimp only; rw [hs2_mem, hs2_rdx, hs2_rax]
    have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_eq]; exact hs2_rsp
    have hs3_load : bytesLoaded bytes0 e.base s3.mem := by
      rw [hs3_mem]
      obtain ⟨hbd, hby⟩ := hload
      refine ⟨hbd, fun j => ⟨(hby j).1, ?_⟩⟩
      have hout_not_code : ¬Within a.out 8 (e.base + BitVec.ofNat 64 j.val) := by
        intro hw
        apply hdataApart _ hw
        unfold Contract.code
        have hj64 : j.val < 2 ^ 64 := Nat.lt_trans j.isLt (by rw [bytes0_size]; decide)
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64,
          htsize]
        exact j.isLt
      rw [writeSize_q_unchanged e.cpu.mem a.out _ hfitOut _ hout_not_code]
      exact (hby j).2
    -- i28: xor %eax, %eax
    have hf28 : e.fetch s3 = some i28 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 28 i28 hs3_load
        hs3_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_def⟩ : ∃ s4 : Cpu, s4 = X86.step i28 s3 := ⟨_, rfl⟩
    have hs4_eq : s4 =
        { s3 with
          regs := s3.regs.set .rax 0#64
          flags := Flags.logic .d 0#64 (s3.oracle.bits s3.oracle.cursor) s3.flags
          oracle := { s3.oracle with cursor := s3.oracle.cursor + 1 }
          rip := s3.rip + 2#64 } :=
      hs4_def.trans (step_i28 s3 hs3_live)
    have hs4_rip : s4.rip = e.base + 30#64 := by
      rw [hs4_eq]; dsimp only; rw [hs3_rip, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]
    have hs4_live : s4.ms = none := by rw [hs4_eq]; exact hs3_live
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs3_rsp]
    have hs4_rax : s4.regs.get .rax = 0#64 := by
      rw [hs4_eq]; dsimp only; rw [regs_set_same]
    have hs4_df : s4.flags.df = false := by
      rw [hs4_eq, hs3_eq, hs2_eq]; exact hs1_df
    have hs4_read_rsp : s4.mem.readSize .q (s4.regs.get .rsp) =
        e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs4_rsp, hs4_mem, hs3_mem]
      unfold Mem.readSize Size.bytes
      apply readN_eq_of_pointwise
      intro j hj
      apply writeSize_q_unchanged e.cpu.mem a.out _ hfitOut _
      apply hstkApart
      unfold stack stackLow
      rw [hbound]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
        exact BitVec.add_sub_cancel _ _
      have hj8 : j < 8 := hj
      have hj64 : j < 2 ^ 64 := Nat.lt_trans hj8 (by decide)
      rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hj64]
      exact hj
    have hs4_retCan : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hs4_read_rsp]; exact hretCan
    -- i30: ret
    have hf30 : e.fetch s4 = some i30 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 30 i30 (by rw [hs4_mem]; exact hs3_load)
        hs4_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_def⟩ : ∃ s5 : Cpu, s5 = X86.step i30 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 =
        { s4 with
          regs := s4.regs.set .rsp (s4.regs.get .rsp + 8#64)
          rip := s4.readMem .q (s4.regs.get .rsp) } :=
      hs5_def.trans (step_ret_taken hs4_live hs4_retCan)
    have hrun : Run e.fetch s (loopTrace e.base 0) s5 :=
      run_cons hs.live hf7 hs.rip hs1_def
        (run_cons hs1_live hf10 hs1_rip hs2_def
          (run_cons hs2_live hf25 hs2_rip hs3_def
            (run_cons hs3_live hf28 hs3_rip hs4_def
              (run_cons hs4_live hf30 hs4_rip hs5_def (.nil s5)))))
    refine ⟨s5, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs5_eq]; dsimp only; exact hs4_read_rsp
    · rw [hs5_eq]; dsimp only; rw [regs_set_same, hs4_rsp]; rfl
    · rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rsp .rax (by decide), hs4_rax]
    · rw [hs5_eq]; exact hs4_df
    · intro g hg
      have hne_rsp : g ≠ .rsp := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hne_rax : g ≠ .rax := by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5_eq]; dsimp only
      rw [regs_set_ne _ .rsp g hne_rsp.symm]
      rw [hs4_eq]; dsimp only
      rw [regs_set_ne _ .rax g hne_rax.symm]
      rw [hs3_eq, hs2_eq, hs1_eq]
      exact hs.saved g hg
    · rw [hs5_eq, hs4_mem, hs3_mem]
    · have ha7 : accessOf i7 s = [] := rfl
      have ha10 : accessOf i10 s1 = [] := rfl
      have ha25 : accessOf i25 s2 = [⟨true, addr a.out, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hs2_rdx]
      have ha28 : accessOf i28 s3 = [] := rfl
      have ha30 : accessOf i30 s4 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, hs4_rsp]
      unfold loopTrace
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
      rw [observe_cons s s1 i7 _ hs1_def, observe_cons s1 s2 i10 _ hs2_def,
        observe_cons s2 s3 i25 _ hs3_def, observe_cons s3 s4 i28 _ hs4_def,
        observe_cons s4 s5 i30 _ hs5_def, observe]
      unfold accessList
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_nil, ha7, ha10, ha25, ha28, ha30]
      rfl
    · intro x hx
      unfold loopTrace at hx
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hx
      rw [observe_cons s s1 i7 _ hs1_def, observe_cons s1 s2 i10 _ hs2_def,
        observe_cons s2 s3 i25 _ hs3_def, observe_cons s3 s4 i28 _ hs4_def,
        observe_cons s4 s5 i30 _ hs5_def, observe] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · change (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat = 8
        rw [hs.rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8
        have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_eq]; exact hs.rsp
        rw [hrsp1, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat = 8
        rw [hs2_rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat = 8
        rw [hs3_rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat = 8
        rw [hs4_rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
  | succ rem ih =>
    intro k s hsum hs
    have hn63 : u64At m a.length < 2 ^ 63 := hent.2.2.1
    have hn64 : u64At m a.length < 2 ^ 64 := by omega
    have hklt : k < u64At m a.length := by omega
    have hk63 : k < 2 ^ 63 := by omega
    have hk64 : k < 2 ^ 64 := by omega
    have hfitBits : Fits a.bits (byteLen (u64At m a.length)) := hent.2.2.2.1
    have hdiv : k / 8 < byteLen (u64At m a.length) := bit_lt_byteLen hklt
    have hbits_fit : a.bits + k / 8 < 2 ^ 64 := by unfold Fits at hfitBits; omega
    have hs_load : bytesLoaded bytes0 e.base s.mem := by rw [hs.mem]; exact hload
    -- i7: cmp %rsi, %rcx
    have hf7 : e.fetch s = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 7 i7 hs_load hs.rip rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s1, hs1_def⟩ : ∃ s1 : Cpu, s1 = X86.step i7 s := ⟨_, rfl⟩
    have hs1_eq : s1 =
        { s with
          flags := Flags.sub .q (s.getReg .q .rcx) (s.getReg .q .rsi) s.flags
          rip := s.rip + 3#64 } :=
      hs1_def.trans (step_cmp_reg_reg .q .rcx .rsi hs.live)
    have hs1_cf : s1.flags.cf = true := by
      rw [hs1_eq]; dsimp only
      rw [getReg_q, getReg_q, hs.rcx, hs.rsi, sub_cf_lt hk64 hn64]
      exact decide_eq_true hklt
    have hs1_df : s1.flags.df = false := by rw [hs1_eq]; exact hs.df
    have hs1_rip : s1.rip = e.base + 10#64 := by
      rw [hs1_eq]; dsimp only; rw [hs.rip, BitVec.add_assoc]; rfl
    have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]; exact hs.mem
    have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hs.live
    -- i10: jae +13 (not taken)
    have hf10 : e.fetch s1 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 10 i10 (by rw [hs1_mem]; exact hload)
        hs1_rip rfl (by rw [bytes0_size]; decide)
    have hcond10 : Cc.ae.eval s1.flags = false := by simp [Cc.eval, hs1_cf]
    obtain ⟨s2, hs2_def⟩ : ∃ s2 : Cpu, s2 = X86.step i10 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = { s1 with rip := s1.rip + 2#64 } := by
      rw [hs2_def, step_jcc .ae 13#64 hs1_live (fun h => absurd h (by simp [hcond10]))]
      simp [hcond10]
    have hs2_rip : s2.rip = e.base + 12#64 := by
      rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
    have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq]; exact hs1_mem
    have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
    have hs2_rdi : s2.regs.get .rdi = addr a.bits := by rw [hs2_eq, hs1_eq]; exact hs.rdi
    have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 k := by rw [hs2_eq, hs1_eq]; exact hs.rcx
    -- i12: bt %rcx, (%rdi)
    have hf12 : e.fetch s2 = some i12 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s2 12 i12 (by rw [hs2_mem]; exact hload)
        hs2_rip rfl (by rw [bytes0_size]; decide)
    have hbt_addr : bitStringByte s2 .q { base := some .rdi } .rcx false (s2.rip + BitVec.ofNat 64 4) =
        addr (a.bits + k / 8) := by
      unfold bitStringByte Ea.addr Ea.offset
      simpa [getReg_q, hs2_rdi, hs2_rcx, sext_q, ofNat_sshiftRight_3 hk63, BitVec.add_zero]
        using add_ofNat_eq hbits_fit
    have hbt_within : Within a.bits (byteLen (u64At m a.length)) (addr (a.bits + k / 8)) := by
      have hto : (addr (a.bits + k / 8)).toNat = a.bits + k / 8 := by
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbits_fit]
      exact ⟨by rw [hto]; omega, by rw [hto]; omega⟩
    have hcan_bt : canonical (bitStringByte s2 .q { base := some .rdi } .rcx false
        (s2.rip + BitVec.ofNat 64 4)) = true := by
      rw [hbt_addr]
      exact hcan _ (Or.inl hbt_within)
    obtain ⟨s3, hs3_def⟩ : ∃ s3 : Cpu, s3 = X86.step i12 s2 := ⟨_, rfl⟩
    have hs3_eq : s3 =
        { s2 with
          flags := { s2.flags with
            cf := (s2.mem.readSize .b (bitStringByte s2 .q { base := some .rdi } .rcx false
              (s2.rip + 4#64))).getLsbD ((s2.getReg .q .rcx false).toNat % 8)
            pf := s2.oracle.bits s2.oracle.cursor
            af := s2.oracle.bits (s2.oracle.cursor + 1)
            sf := s2.oracle.bits (s2.oracle.cursor + 2)
            of := s2.oracle.bits (s2.oracle.cursor + 3) }
          oracle := { s2.oracle with cursor := s2.oracle.cursor + 4 }
          rip := s2.rip + 4#64 } :=
      hs3_def.trans (step_bt_mem_reg .q { base := some .rdi } .rcx false hs2_live rfl hcan_bt)
    have hs3_cf : s3.flags.cf = (m (addr (a.bits + k / 8))).getLsbD (k % 8) := by
      rw [hs3_eq]; dsimp only
      have hbt_addr' : bitStringByte s2 .q { base := some .rdi } .rcx false (s2.rip + 4#64) =
          addr (a.bits + k / 8) := hbt_addr
      rw [hbt_addr', getReg_q, hs2_rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      have hread_b : s2.mem.readSize .b (addr (a.bits + k / 8)) =
          (e.cpu.mem.read (addr (a.bits + k / 8))).setWidth 64 := by
        rw [hs2_mem]
        simp [Mem.readSize, Size.bytes, Mem.readN]
      rw [hread_b, hmemEq, BitVec.getLsbD_setWidth]
      have hlt8 : k % 8 < 8 := Nat.mod_lt k (by decide)
      have hlt64 : k % 8 < 64 := by omega
      simp [hlt64]
    have hs3_df : s3.flags.df = false := by rw [hs3_eq, hs2_eq]; exact hs1_df
    have hs3_rip : s3.rip = e.base + 16#64 := by
      rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq]; exact hs2_mem
    have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (setBitCount m a.bits k) := by
      rw [hs3_eq, hs2_eq, hs1_eq]; exact hs.rax
    -- i16: adc $0, %rax
    have hf16 : e.fetch s3 = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s3 16 i16 (by rw [hs3_mem]; exact hload)
        hs3_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_def⟩ : ∃ s4 : Cpu, s4 = X86.step i16 s3 := ⟨_, rfl⟩
    have hs4_eq : s4 =
        { s3 with
          regs := s3.regs.set .rax (Value.writeView .q (s3.regs.get .rax)
            (Flags.adcResult .q (s3.getReg .q .rax false)
              (s3.readOperand .q (s3.rip + 4#64) (.imm 0#64)) s3.flags.cf))
          flags := Flags.adc .q (s3.getReg .q .rax false)
            (s3.readOperand .q (s3.rip + 4#64) (.imm 0#64)) s3.flags.cf s3.flags
          rip := s3.rip + 4#64 } :=
      hs4_def.trans (step_adc_reg_op .q .rax false (.imm 0#64) hs3_live rfl)
    have hcnt_lt : setBitCount m a.bits k + 1 < 2 ^ 64 := by
      have hle := setBitCount_le m a.bits k
      omega
    have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (setBitCount m a.bits (k + 1)) := by
      rw [hs4_eq]; dsimp only
      rw [regs_set_same, getReg_q, hs3_rax, hs3_cf]
      change Value.writeView .q (BitVec.ofNat 64 (setBitCount m a.bits k))
        (Flags.adcResult .q (BitVec.ofNat 64 (setBitCount m a.bits k)) (Value.trunc .q 0#64)
          ((m (addr (a.bits + k / 8))).getLsbD (k % 8))) = _
      rw [adc_add_bit _ _ hcnt_lt, setBitCount_succ]
    have hs4_df : s4.flags.df = false := by rw [hs4_eq]; exact hs3_df
    have hs4_rip : s4.rip = e.base + 20#64 := by
      rw [hs4_eq]; dsimp only; rw [hs3_rip, BitVec.add_assoc]; rfl
    have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq]; exact hs3_mem
    have hs4_live : s4.ms = none := by rw [hs4_eq]; exact hs3_live
    have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 k := by
      rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .rax .rcx (by decide), hs3_eq]; exact hs2_rcx
    -- i20: inc %rcx
    have hf20 : e.fetch s4 = some i20 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s4 20 i20 (by rw [hs4_mem]; exact hload)
        hs4_rip rfl (by rw [bytes0_size]; decide)
    obtain ⟨s5, hs5_def⟩ : ∃ s5 : Cpu, s5 = X86.step i20 s4 := ⟨_, rfl⟩
    have hs5_eq : s5 =
        { s4 with
          regs := s4.regs.set .rcx (Value.writeView .q (s4.regs.get .rcx)
            (Flags.addResult .q (s4.getReg .q .rcx) 1))
          flags := Flags.inc .q (s4.getReg .q .rcx) s4.flags
          rip := s4.rip + 3#64 } :=
      hs5_def.trans (step_inc_reg .q .rcx hs4_live)
    have hs5_rcx : s5.regs.get .rcx = BitVec.ofNat 64 (k + 1) := by
      rw [hs5_eq]; dsimp only
      rw [regs_set_same, getReg_q, hs4_rcx, inc_val k (by omega)]
    have hs5_df : s5.flags.df = false := by rw [hs5_eq]; exact hs4_df
    have hs5_rip : s5.rip = e.base + 23#64 := by
      rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
    have hs5_mem : s5.mem = e.cpu.mem := by rw [hs5_eq]; exact hs4_mem
    have hs5_live : s5.ms = none := by rw [hs5_eq]; exact hs4_live
    -- i23: jmp -18
    have hf23 : e.fetch s5 = some i23 := by
      rw [hfetch]
      exact fetchAt_of_loaded bytes0 instrAt e.base s5 23 i23 (by rw [hs5_mem]; exact hload)
        hs5_rip rfl (by rw [bytes0_size]; decide)
    have hcan7 : canonical (s5.rip + 2#64 + 0xffffffffffffffee#64) = true := by
      have h7 : s5.rip + 2#64 + 0xffffffffffffffee#64 = e.base + 7#64 := by
        rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [h7]
      exact bytesLoaded_canonical_at hload 7 (by rw [bytes0_size]; decide)
    obtain ⟨s6, hs6_def⟩ : ∃ s6 : Cpu, s6 = X86.step i23 s5 := ⟨_, rfl⟩
    have hs6_eq : s6 = { s5 with rip := (s5.rip + 2#64) + 0xffffffffffffffee#64 } :=
      hs6_def.trans (step_jmp_rel 0xffffffffffffffee#64 hs5_live hcan7)
    have hs6_loop : LoopState e m a (k + 1) s6 :=
      { live := by rw [hs6_eq]; exact hs5_live
        rip := by rw [hs6_eq]; dsimp only; rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
        mem := by rw [hs6_eq]; exact hs5_mem
        df := by rw [hs6_eq]; exact hs5_df
        rdi := by
          rw [hs6_eq, hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdi (by decide), hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax .rdi (by decide), hs3_eq]; exact hs2_rdi
        rsi := by
          rw [hs6_eq, hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsi (by decide), hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax .rsi (by decide), hs3_eq, hs2_eq, hs1_eq]; exact hs.rsi
        rdx := by
          rw [hs6_eq, hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdx (by decide), hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax .rdx (by decide), hs3_eq, hs2_eq, hs1_eq]; exact hs.rdx
        rax := by
          rw [hs6_eq, hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx .rax (by decide)]; exact hs4_rax
        rcx := by rw [hs6_eq]; exact hs5_rcx
        rsp := by
          rw [hs6_eq, hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide), hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax .rsp (by decide), hs3_eq, hs2_eq, hs1_eq]; exact hs.rsp
        saved := fun g hg => by
          have hne_rcx : g ≠ .rcx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rax : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs6_eq, hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx g hne_rcx.symm, hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax g hne_rax.symm, hs3_eq, hs2_eq, hs1_eq]; exact hs.saved g hg }
    obtain ⟨f, hrun_tail, hrip_f, hrsp_f, hrax_f, hdf_f, hsaved_f, hmem_f, hacc_tail, hstk_tail⟩ :=
      ih (k + 1) s6 (by omega) hs6_loop
    have hrun : Run e.fetch s (loopTrace e.base (rem + 1)) f := by
      unfold loopTrace
      exact run_cons hs.live hf7 hs.rip hs1_def
        (run_cons hs1_live hf10 hs1_rip hs2_def
          (run_cons hs2_live hf12 hs2_rip hs3_def
            (run_cons hs3_live hf16 hs3_rip hs4_def
              (run_cons hs4_live hf20 hs4_rip hs5_def
                (run_cons hs5_live hf23 hs5_rip hs6_def hrun_tail)))))
    refine ⟨f, hrun, hrip_f, hrsp_f, hrax_f, hdf_f, hsaved_f, hmem_f, ?_, ?_⟩
    · have ha7 : accessOf i7 s = [] := rfl
      have ha10 : accessOf i10 s1 = [] := rfl
      have ha12 : accessOf i12 s2 = [⟨false, addr (a.bits + k / 8), 1⟩] := by
        simp only [accessOf, dataAccesses]
        rw [hbt_addr]
        rfl
      have ha16 : accessOf i16 s3 = [] := rfl
      have ha20 : accessOf i20 s4 = [] := rfl
      have ha23 : accessOf i23 s5 = [] := rfl
      unfold loopTrace
      rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        List.map_cons, List.map_cons, List.map_nil]
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.nil_append]
      rw [observe_cons s s1 i7 _ hs1_def, observe_cons s1 s2 i10 _ hs2_def,
        observe_cons s2 s3 i12 _ hs3_def, observe_cons s3 s4 i16 _ hs4_def,
        observe_cons s4 s5 i20 _ hs5_def, observe_cons s5 s6 i23 _ hs6_def]
      unfold accessList
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons, List.flatMap_cons, ha7, ha10, ha12, ha16, ha20, ha23]
      change [] ++ ([] ++ ([⟨false, addr (a.bits + k / 8), 1⟩] ++ ([] ++ ([] ++ ([] ++
        accessList (observe s6 ((loopTrace e.base rem).map Prod.snd))))))) = _
      rw [hacc_tail]
      rfl
    · intro x hx
      unfold loopTrace at hx
      rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        List.map_cons, List.map_cons, List.map_nil] at hx
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.nil_append] at hx
      rw [observe_cons s s1 i7 _ hs1_def, observe_cons s1 s2 i10 _ hs2_def,
        observe_cons s2 s3 i12 _ hs3_def, observe_cons s3 s4 i16 _ hs4_def,
        observe_cons s4 s5 i20 _ hs5_def, observe_cons s5 s6 i23 _ hs6_def] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | htail
      · change (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat = 8
        rw [hs.rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8
        have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_eq]; exact hs.rsp
        rw [hrsp1, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat = 8
        rw [hs2_eq, hs1_eq]; dsimp only; rw [hs.rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat = 8
        rw [hs3_eq, hs2_eq, hs1_eq]; dsimp only; rw [hs.rsp, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat = 8
        have hrsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax .rsp (by decide), hs3_eq, hs2_eq, hs1_eq]; exact hs.rsp
        rw [hrsp4, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · change (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat = 8
        have hrsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
          rw [hs5_eq]; dsimp only
          rw [regs_set_ne _ .rcx .rsp (by decide), hs4_eq]; dsimp only
          rw [regs_set_ne _ .rax .rsp (by decide), hs3_eq, hs2_eq, hs1_eq]; exact hs.rsp
        rw [hrsp5, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
      · exact hstk_tail x htail

/-! ### Full Function Execution & Contract Theorems -/

private def fullTrace (base : Val) (n : Nat) : List (Val × Instr) :=
  [(base, i0), (base + 3#64, i3), (base + 5#64, i5)] ++ loopTrace base n

private theorem fullTrace_length (base : Val) (n : Nat) :
    (fullTrace base n).length = 6 * n + 8 := by
  simp only [fullTrace, List.length_append, List.length_cons, List.length_nil]
  rw [loopTrace_length]
  omega

private theorem fullTrace_closes (base : Val) (n : Nat) :
    closes 0 (fullTrace base n) = true := by
  simp only [fullTrace, List.cons_append, List.nil_append, closes, isReturn, isCall,
    Bool.false_eq_true, ↓reduceIte]
  exact loopTrace_closes base n

private theorem fullTrace_no_call (base : Val) (n : Nat) :
    ∀ p ∈ fullTrace base n, isCall p.2 = false := by
  intro p hp
  simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl) | hloop
  · rfl
  · rfl
  · rfl
  · exact loopTrace_no_call base n p hloop

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hcan : ∀ p, spec.readable m a p → canonical p = true) :
    ∃ f, Run e.fetch e.cpu (fullTrace e.base (u64At m a.length)) f ∧
      closes 0 (fullTrace e.base (u64At m a.length)) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a
        (project e f (fullTrace e.base (u64At m a.length))) ∧
      Returned e f ∧
      (project e f (fullTrace e.base (u64At m a.length))).reads =
        (((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
            [(⟨true, addr a.out, 8⟩ : DataAccess), ⟨false, e.cpu.regs.get .rsp, 8⟩]).filter
          (·.write == false)).flatMap DataAccess.addresses).filter
          fun p => !(decide (stack e p)) && !(decide (Contract.code e p))) ∧
      (project e f (fullTrace e.base (u64At m a.length))).writes =
        (((([(⟨false, addr a.length, 8⟩ : DataAccess)] ++ loopAccesses a 0 (u64At m a.length) ++
            [(⟨true, addr a.out, 8⟩ : DataAccess), ⟨false, e.cpu.regs.get .rsp, 8⟩]).filter
          (·.write == true)).flatMap DataAccess.addresses).filter
          fun p => !(decide (stack e p)) && !(decide (Contract.code e p))) ∧
      (project e f (fullTrace e.base (u64At m a.length))).calls = [] := by
  rcases hfix with ⟨htsize, hfetch, hload_fn, hoff, _⟩
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by rw [← hload_fn]; exact hadm.loaded
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hoff]
  have hpc_base : e.cpu.rip = e.base := by simpa using hpc0
  have hfitLen : Fits a.length 8 := hent.2.1
  have hfitOut : Fits a.out 8 := hent.2.2.2.2.2.1
  have hfitBits : Fits a.bits (byteLen (u64At m a.length)) := hent.2.2.2.1
  have hlen3 : (argsList a).length = 3 := rfl
  have hrdi : e.cpu.regs.get .rdi = addr a.bits := by
    have h0 := hadm.argValues 0 (by rw [hlen3]; decide)
    simpa [argsList, GetSetBitCount.argsList, sysvArgRegs] using h0
  have hrsi : e.cpu.regs.get .rsi = addr a.length := by
    have h1 := hadm.argValues 1 (by rw [hlen3]; decide)
    simpa [argsList, GetSetBitCount.argsList, sysvArgRegs] using h1
  have hrdx : e.cpu.regs.get .rdx = addr a.out := by
    have h2 := hadm.argValues 2 (by rw [hlen3]; decide)
    simpa [argsList, GetSetBitCount.argsList, sysvArgRegs] using h2
  -- i0: mov (%rsi), %rsi
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload hpc0 rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 =
      { e.cpu with
        regs := e.cpu.regs.set .rsi (e.cpu.mem.readSize .q (e.cpu.regs.get .rsi))
        rip := e.cpu.rip + 3#64 } :=
    hs1_def.trans (step_i0 e.cpu hadm.live)
  have hs1_rsi : s1.regs.get .rsi = BitVec.ofNat 64 (u64At m a.length) := by
    rw [hs1_eq]; dsimp only
    rw [regs_set_same, hrsi, readSize_q_eq_ofNat_u64At e.cpu.mem m a.length hadm.memory hfitLen]
  have hs1_rip : s1.rip = e.base + 3#64 := by
    rw [hs1_eq]; dsimp only; rw [hpc_base]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hadm.live
  -- i3: xor %eax, %eax
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (by rw [hs1_mem]; exact hload)
      hs1_rip rfl (by rw [bytes0_size]; decide)
  obtain ⟨s2, hs2_def⟩ : ∃ s2 : Cpu, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 =
      { s1 with
        regs := s1.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s1.oracle.bits s1.oracle.cursor) s1.flags
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
        rip := s1.rip + 2#64 } :=
    hs2_def.trans (step_i3 s1 hs1_live)
  have hs2_rip : s2.rip = e.base + 5#64 := by
    rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  -- i5: xor %ecx, %ecx
  have hf5 : e.fetch s2 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 5 i5 (by rw [hs2_mem]; exact hload)
      hs2_rip rfl (by rw [bytes0_size]; decide)
  obtain ⟨s3, hs3_def⟩ : ∃ s3 : Cpu, s3 = X86.step i5 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 =
      { s2 with
        regs := s2.regs.set .rcx 0#64
        flags := Flags.logic .d 0#64 (s2.oracle.bits s2.oracle.cursor) s2.flags
        oracle := { s2.oracle with cursor := s2.oracle.cursor + 1 }
        rip := s2.rip + 2#64 } :=
    hs3_def.trans (step_i5 s2 hs2_live)
  have hs3_loop : LoopState e m a 0 s3 :=
    { live := by rw [hs3_eq]; exact hs2_live
      rip := by rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
      mem := by rw [hs3_eq]; exact hs2_mem
      df := by rw [hs3_eq, hs2_eq, hs1_eq]; exact hadm.direction
      rdi := by
        rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdi (by decide), hs2_eq]; dsimp only
        rw [regs_set_ne _ .rax .rdi (by decide), hs1_eq]; dsimp only
        rw [regs_set_ne _ .rsi .rdi (by decide), hrdi]
      rsi := by
        rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsi (by decide), hs2_eq]; dsimp only
        rw [regs_set_ne _ .rax .rsi (by decide), hs1_rsi]
      rdx := by
        rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdx (by decide), hs2_eq]; dsimp only
        rw [regs_set_ne _ .rax .rdx (by decide), hs1_eq]; dsimp only
        rw [regs_set_ne _ .rsi .rdx (by decide), hrdx]
      rax := by
        rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rax (by decide), hs2_eq]; dsimp only
        rw [regs_set_same, setBitCount_zero]
      rcx := by rw [hs3_eq]; dsimp only; rw [regs_set_same]
      rsp := by
        rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide), hs2_eq]; dsimp only
        rw [regs_set_ne _ .rax .rsp (by decide), hs1_eq]; dsimp only
        rw [regs_set_ne _ .rsi .rsp (by decide)]
      saved := fun g hg => by
        have hne_rcx : g ≠ .rcx := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rsi : g ≠ .rsi := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx g hne_rcx.symm, hs2_eq]; dsimp only
        rw [regs_set_ne _ .rax g hne_rax.symm, hs1_eq]; dsimp only
        rw [regs_set_ne _ .rsi g hne_rsi.symm] }
  have hstkApart : ∀ p, stack e p → ¬Within a.out 8 p :=
    fun p hp hw => (hadm.stackApart p hp).2.2 hw
  have hdataApart : ∀ p, Within a.out 8 p → ¬Contract.code e p :=
    fun p hw => hadm.dataApart p hw
  have hbound8 : e.bound = 8 := hbound
  obtain ⟨f, hrun_loop, hrip_f, hrsp_f, hrax_f, hdf_f, hsaved_f, hmem_f, hacc_loop, hstk_loop⟩ :=
    run_loop e m a hload hfetch htsize hadm.returnCanonical hadm.memory hbound8 hstkApart hdataApart
      hent hcan (u64At m a.length) 0 s3 (Nat.zero_add _) hs3_loop
  have hrun : Run e.fetch e.cpu (fullTrace e.base (u64At m a.length)) f := by
    unfold fullTrace
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    exact run_cons hadm.live hf0 hpc_base hs1_def
      (run_cons hs1_live hf3 hs1_rip hs2_def
        (run_cons hs2_live hf5 hs2_rip hs3_def hrun_loop))
  have hcl : closes 0 (fullTrace e.base (u64At m a.length)) = true :=
    fullTrace_closes e.base (u64At m a.length)
  have hobs_list : observe e.cpu ((fullTrace e.base (u64At m a.length)).map Prod.snd) =
      (e.cpu, i0) :: (s1, i3) :: (s2, i5) ::
        observe s3 ((loopTrace e.base (u64At m a.length)).map Prod.snd) := by
    unfold fullTrace
    rw [List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      observe_cons e.cpu s1 i0 _ hs1_def, observe_cons s1 s2 i3 _ hs2_def,
      observe_cons s2 s3 i5 _ hs3_def]
  have hobs_acc : accessList (observe e.cpu ((fullTrace e.base (u64At m a.length)).map Prod.snd)) =
      [⟨false, addr a.length, 8⟩] ++ loopAccesses a 0 (u64At m a.length) ++
        [⟨true, addr a.out, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    have ha0 : accessOf i0 e.cpu = [⟨false, addr a.length, 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrsi]
    have ha3 : accessOf i3 s1 = [] := rfl
    have ha5 : accessOf i5 s2 = [] := rfl
    rw [hobs_list]
    unfold accessList
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, ha0, ha3, ha5]
    change [⟨false, addr a.length, 8⟩] ++ ([] ++ ([] ++
      accessList (observe s3 ((loopTrace e.base (u64At m a.length)).map Prod.snd)))) = _
    rw [hacc_loop]
    simp
  have hnocall : ∀ x ∈ observe e.cpu ((fullTrace e.base (u64At m a.length)).map Prod.snd),
      isCall x.2 = false := by
    intro x hx
    rw [hobs_list] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hloop
    · rfl
    · rfl
    · rfl
    · have hmem := observe_mem_snd hloop
      rw [List.mem_map] at hmem
      rcases hmem with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      exact loopTrace_no_call e.base (u64At m a.length) q hq
  have hcalls_nil : (project e f (fullTrace e.base (u64At m a.length))).calls = [] := by
    dsimp only [project]
    exact calls_eq_nil_of_no_call e
      (observe e.cpu ((fullTrace e.base (u64At m a.length)).map Prod.snd)) hnocall
  have hcnt_lt64 : setBitCount m a.bits (u64At m a.length) < 2 ^ 64 := by
    have hle := setBitCount_le m a.bits (u64At m a.length)
    have hn63 := hent.2.2.1
    omega
  refine ⟨f, hrun, hcl, ?_, ⟨hrip_f, hrsp_f, hsaved_f, hdf_f⟩, ?_, ?_, hcalls_nil⟩
  · refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := ?_
        noFailedEffects := ?_
        calls := ?_
        stack := ?_
        steps := ?_
        effects := ?_ }
    · -- 1. Reference behaviour
      refine ⟨by dsimp only [project]; rw [hrax_f]; rfl, hcnt_lt64, ?_⟩
      change readLE f.mem.read a.out 8 = setBitCount m a.bits (u64At m a.length)
      rw [hmem_f]
      change readLE (e.cpu.mem.writeN (addr a.out)
        (BitVec.ofNat 64 (setBitCount m a.bits (u64At m a.length))) 8).read a.out 8 = _
      rw [readLE_write8 e.cpu.mem a.out _ hfitOut, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcnt_lt64]
    · -- 2. Writes
      intro p hp
      simp only [project, Contract.dataBytes, hobs_acc, List.mem_filter, Bool.and_eq_true,
        List.mem_flatMap] at hp
      rcases hp with ⟨⟨acc, hacc, hpa⟩, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        beq_iff_eq] at hacc
      rcases hacc with ⟨(rfl | hloop) | (rfl | rfl), hwr⟩
      · exact absurd hwr Bool.false_ne_true
      · exact absurd ((loopAccesses_within a (u64At m a.length) hfitBits (u64At m a.length) 0
          (Nat.zero_add _) acc hloop).1.symm.trans hwr) Bool.false_ne_true
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        exact Or.inl (within_of_add hfitOut hj)
      · exact absurd hwr Bool.false_ne_true
    · -- 3. Reads
      intro p hp
      simp only [project, Contract.dataBytes, hobs_acc, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, List.mem_flatMap] at hp
      rcases hp with ⟨⟨acc, hacc, hpa⟩, hns, _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        beq_iff_eq] at hacc
      rcases hacc with ⟨(rfl | hloop) | (rfl | rfl), hwr⟩
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inr (within_of_add hfitLen hj))
      · exact Or.inl (Or.inl ((loopAccesses_within a (u64At m a.length) hfitBits
          (u64At m a.length) 0 (Nat.zero_add _) acc hloop).2 p hpa))
      · exact absurd hwr.symm Bool.false_ne_true
      · exfalso
        apply hns
        simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpa
        rcases hpa with ⟨j, hj, rfl⟩
        unfold stack stackLow
        rw [hbound8]
        have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp :=
          BitVec.add_sub_cancel _ _
        rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
        exact hj
    · -- 4. Unchanged
      intro p hnw _ _
      change f.mem.read p = m p
      rw [hmem_f, writeSize_q_unchanged e.cpu.mem a.out _ hfitOut p hnw, hadm.memory p]
    · -- 5. Rollback
      intro _ p hp; exact False.elim hp
    · -- 6. No failed effects
      intro _; rfl
    · -- 7. Calls
      intro c hc
      rw [hcalls_nil] at hc
      exact absurd hc (List.not_mem_nil)
    · -- 8. Stack
      have hconst : ∀ x ∈ observe e.cpu ((fullTrace e.base (u64At m a.length)).map Prod.snd),
          (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8 := by
        intro x hx
        rw [hobs_list] at hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | htail
        · rw [BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
        · have hrsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rsi .rsp (by decide)]
          change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8
          rw [hrsp1, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
        · have hrsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
            rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs1_eq]; dsimp only
            rw [regs_set_ne _ .rsi .rsp (by decide)]
          change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat = 8
          rw [hrsp2, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
        · exact hstk_loop x htail
      have hne : observe e.cpu ((fullTrace e.base (u64At m a.length)).map Prod.snd) ≠ [] := by
        rw [hobs_list]; simp
      dsimp only [project]
      rw [stackUse_eq_of_const e _ 8 hconst hne]
      exact le_refl _
    · -- 9. Steps
      dsimp only [project]
      rw [fullTrace_length]
      exact le_refl _
    · -- 10. Effects
      dsimp only [project]
      rfl
  · dsimp only [project, Contract.dataBytes]; rw [hobs_acc]
  · dsimp only [project, Contract.dataBytes]; rw [hobs_acc]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hcan⟩
  obtain ⟨f, hrun, hcl, hguar, hret, _, _, _⟩ := eval_fn e m a hent hfix hadm hbound hcan
  refine ⟨⟨f, project e f (fullTrace e.base (u64At m a.length)),
    fullTrace e.base (u64At m a.length), hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hcan1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hcan2⟩
    hpub hnonsec hex1 hex2
  obtain ⟨f1', hrun1, hcl1, _, _, hrd1, hwr1, hcalls1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hcan1
  obtain ⟨f2', hrun2, hcl2, _, _, hrd2, hwr2, hcalls2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hcan2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rw [hp1, hp2]
  have hn_eq : u64At m₁ a.length = u64At m₂ a.length := by
    have hbyte : ∀ j < 8, m₁ (addr (a.length + j)) = m₂ (addr (a.length + j)) := by
      intro j hj
      have hw := within_of_add hent1.2.1 hj
      rw [add_ofNat_eq (by have := hent1.2.1; unfold Fits at this; omega)] at hw
      exact hnonsec (addr (a.length + j)) (Or.inr hw) (fun h => h)
    unfold u64At
    have hrec : ∀ w off, off + w ≤ 8 →
        readLE m₁ (a.length + off) w = readLE m₂ (a.length + off) w := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro off hoff
        unfold readLE
        have hb : byteAt m₁ (a.length + off) = byteAt m₂ (a.length + off) := by
          unfold byteAt; rw [hbyte off (by omega)]
        rw [hb, Nat.add_assoc, ih (off + 1) (by omega)]
    exact hrec 8 0 (by omega)
  change Env at e₁ e₂
  rcases hpub with ⟨hbase, htsize, _, hbound, _, hrsp, _⟩
  have hstk_eq : ∀ p, stack e₁ p ↔ stack e₂ p := by
    intro p
    unfold stack stackLow
    rw [hrsp, hbound]
  have hcode_eq : ∀ p, Contract.code e₁ p ↔ Contract.code e₂ p := by
    intro p
    unfold Contract.code
    rw [hbase, htsize]
  have hfilt : (fun p => !(decide (stack e₁ p)) && !(decide (Contract.code e₁ p))) =
      (fun p => !(decide (stack e₂ p)) && !(decide (Contract.code e₂ p))) := by
    funext p
    by_cases hs1 : stack e₁ p <;> by_cases hc1 : Contract.code e₁ p
    · simp [hs1, hc1, (hstk_eq p).mp hs1, (hcode_eq p).mp hc1]
    · have hc2 : ¬Contract.code e₂ p := fun h => hc1 ((hcode_eq p).mpr h)
      simp [hs1, hc1, (hstk_eq p).mp hs1, hc2]
    · have hs2 : ¬stack e₂ p := fun h => hs1 ((hstk_eq p).mpr h)
      simp [hs1, hc1, hs2, (hcode_eq p).mp hc1]
    · have hs2 : ¬stack e₂ p := fun h => hs1 ((hstk_eq p).mpr h)
      have hc2 : ¬Contract.code e₂ p := fun h => hc1 ((hcode_eq p).mpr h)
      simp [hs1, hc1, hs2, hc2]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · rw [hrd1, hrd2, hn_eq, hrsp, hfilt]
  · rw [hwr1, hwr2, hn_eq, hrsp, hfilt]
  · rw [hcalls1, hcalls2]
  · change (fullTrace e₁.base (u64At m₁ a.length)).length =
        (fullTrace e₂.base (u64At m₂ a.length)).length
    rw [fullTrace_length, fullTrace_length, hn_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 0x20100, 0x20200⟩
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    (((Regs.set default .rdi (addr a.bits)).set .rsi (addr a.length)).set .rdx (addr a.out)).set .rsp rsp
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
  have hlen0 : u64At mem.read a.length = 0 := by
    have hread : ∀ j < 8, mem.read (addr (a.length + j)) = 0#8 := by
      intro j hj
      have hout : ¬(addr (a.length + j) - base).toNat < bytes0.size := by
        rw [bytes0_size]; change ¬(addr (a.length + j) - 0x1000#64).toNat < 31; dsimp [a]; bv_omega
      simp only [mem, Mem.read, mkCodeMem]
      rw [List.find?_eq_none.mpr]
      · rfl
      · rintro ⟨k, v⟩ hk heq
        simp only [List.mem_map, List.mem_finRange] at hk
        rcases hk with ⟨i, _, hi⟩
        have hkeq : k = base + BitVec.ofNat 64 i.val := (Prod.mk.inj hi).1.symm
        have hbeq : k == addr (a.length + j) := heq
        rw [beq_iff_eq] at hbeq
        apply hout
        rw [← hbeq, hkeq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans i.isLt (by rw [bytes0_size]; decide))]
        exact i.isLt
    have hrec : ∀ w off, off + w ≤ 8 → readLE mem.read (a.length + off) w = 0 := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro off hoff
        unfold readLE
        have hb0 : (byteAt mem.read (a.length + off)).toNat = 0 := by
          simp [byteAt, hread off (by omega)]
        rw [hb0, Nat.add_assoc, ih (off + 1) (by omega)]
    exact hrec 8 0 (by omega)
  have hent : spec.entry mem.read a := by
    refine ⟨by decide, by unfold Fits a; decide, by rw [hlen0]; decide,
      by rw [hlen0]; unfold byteLen Fits a; decide,
      by decide, by unfold Fits a; decide,
      by rw [hlen0]; unfold byteLen Apart a; decide,
      by unfold Apart a; decide⟩
  refine ⟨e, mem.read, a, hent, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩, ?_⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := fun x hx => by
          unfold argsList GetSetBitCount.argsList at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          match i with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | n + 3 =>
            exfalso
            have : (argsList a).length = 3 := rfl
            omega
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
          · rintro (h | h)
            · rw [hlen0] at h; unfold byteLen Within at h; omega
            · unfold Within at h; dsimp only [a] at h; omega
          · intro h; have h' : Within a.out 8 p := h; unfold Within at h'; dsimp only [a] at h'; omega
        dataApart := fun p hp => by
          have hp' : Within a.out 8 p := hp
          unfold Within at hp'
          dsimp only [a] at hp'
          change ¬((p - base).toNat < bytes0.size)
          rw [bytes0_size]; dsimp only [base]; bv_omega
        codePerm := fun _ _ => ⟨rfl, rfl⟩
        stackPerm := fun _ _ => ⟨rfl, rfl⟩
        readPerm := fun _ _ => rfl
        writePerm := fun _ _ => ⟨rfl, rfl⟩ }
  · intro p hp
    rcases hp with h | h
    · rw [hlen0] at h; unfold byteLen Within at h; omega
    · unfold Within at h; dsimp only [a] at h
      apply canonical_of_lt_2p47
      omega

end Lantern.Proofs.X86_64.lantern_get_set_bit_count

namespace Lantern.X86_64.lantern_get_set_bit_count

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetSetBitCount.Args :=
  Lantern.Proofs.X86_64.lantern_get_set_bit_count.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetSetBitCount.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_set_bit_count.stepBound

theorem equal : Lantern.Reference.GetSetBitCount.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_set_bit_count.equal

theorem publicTrace : Lantern.Reference.GetSetBitCount.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_set_bit_count.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetSetBitCount.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_set_bit_count.nonVacuity

end Lantern.X86_64.lantern_get_set_bit_count
