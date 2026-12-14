import LanternReference.IsEligibleForActivation
import LanternModels.X86_64.lantern_is_eligible_for_activationImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_eligible_for_activation` across both `mainnet` and `minimal` presets
and all 8 forks (`phase0`..`gloas`).
-/
namespace Lantern.X86_64.lantern_is_eligible_for_activation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_eligible_for_activation
open Lantern.Reference
open Lantern.Reference.IsEligibleForActivation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers

def stepBound : Memory → Args → Nat := fun _ _ => 9

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 29 := by
  cases p <;> decide

/-- Exact instruction decoding of `presetBytes p` at offset `off`. -/
def instrAt (p : Preset) (off : Nat) : Option Instr :=
  match off with
  | 0  => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (finalizedEpochOffset p) }), 7⟩
  | 7  => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 9  => some ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 96#64 }) (.reg .rcx), 4⟩
  | 13 => some ⟨.jcc .a 8#64, 2⟩
  | 15 => some ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 104#64 }) (.imm (-1#64)), 5⟩
  | 20 => some ⟨.setcc .e (.reg .rax), 3⟩
  | 23 => some ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
  | 26 => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 28 => some ⟨.ret, 1⟩
  | _  => none

def HasImage (e : Env) (p : Preset) : Prop :=
  let bs := presetBytes p
  e.textSize = bs.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchAt bs (instrAt p) e.base ∧
  (e.valid → bytesLoaded bs e.base e.cpu.mem) ∧
  (∀ mem, e.loaded mem → bytesLoaded bs e.base mem)

def fixEnv (e : Env) : Prop := ∃ p : Preset, HasImage e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with
    admissible := fun e m a => base.admissible e m a ∧ HasImage e a.preset }

private theorem addr_add_one (a : Nat) : addr a + 1 = addr (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem readLE_lt (m : Memory) (a : Nat) : ∀ n, readLE m a n < 256 ^ n
  | 0 => by simp [readLE]
  | n + 1 => by
    have ih := readLE_lt m (a + 1) n
    have hb : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    simp only [readLE, Nat.pow_succ]
    omega

private theorem readN_toNat_eq (mem : Mem) (m : Memory) (hm : ∀ p, mem.read p = m p) :
    ∀ (n : Nat) (_h : n ≤ 8) (a : Nat),
      (mem.readN (addr a) n).toNat = readLE m a n
  | 0, _, _ => by simp [Mem.readN, readLE]
  | n + 1, hn, a => by
    have ih := readN_toNat_eq mem m hm n (by omega) (a + 1)
    have hlt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 2 ^ 56 := by
      have : n ≤ 7 := by omega
      calc 256 ^ n = 2 ^ (8 * n) := by rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
        _ ≤ 2 ^ (8 * 7) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 56 := by decide
    have hByte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      rw [hm (addr a)]; rfl
    have hAddr : addr a + 1 = addr (a + 1) := addr_add_one a
    have hShift : ((mem.readN (addr (a + 1)) n) <<< 8).toNat = 256 * readLE m (a + 1) n := by
      simp only [BitVec.toNat_shiftLeft, ih, Nat.shiftLeft_eq]
      rw [show (2 ^ 8 : Nat) = 256 by decide, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have hOr : (((mem.readN (addr (a + 1)) n) <<< 8) ||| (mem.read (addr a)).setWidth 64).toNat =
        ((mem.readN (addr (a + 1)) n) <<< 8).toNat + (mem.read (addr a)).toNat := by
      have hByteLt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
      have hSw : ((mem.read (addr a)).setWidth 64).toNat = (mem.read (addr a)).toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      have hAnd0 : ((mem.readN (addr (a + 1)) n) <<< 8) &&& ((mem.read (addr a)).setWidth 64) = 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        rw [BitVec.getLsbD_and, show (0 : Val).getLsbD k = false by simp]
        by_cases h8 : k < 8
        · have hL : ((mem.readN (addr (a + 1)) n) <<< 8).getLsbD k = false := by
            rw [BitVec.getLsbD_shiftLeft]
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact Or.inl (Or.inr (by simp [h8]))
          rw [hL, Bool.false_and]
        · have hR : ((mem.read (addr a)).setWidth 64).getLsbD k = false := by
            rw [BitVec.getLsbD_setWidth]
            have : (mem.read (addr a)).getLsbD k = false := BitVec.getLsbD_of_ge _ _ (by omega)
            simp [hk, this]
          rw [hR, Bool.and_false]
      have hAdd : ((mem.readN (addr (a + 1)) n) <<< 8) + ((mem.read (addr a)).setWidth 64) =
          ((mem.readN (addr (a + 1)) n) <<< 8) ||| ((mem.read (addr a)).setWidth 64) :=
        BitVec.add_eq_or_of_and_eq_zero _ _ hAnd0
      rw [← hAdd, BitVec.toNat_add, hSw, hShift, Nat.mod_eq_of_lt (by omega)]
    simp only [Mem.readN, readLE]
    rw [hAddr, hOr, hShift, hByte]
    omega

private theorem readSize_q_toNat (mem : Mem) (m : Memory) (hm : ∀ p, mem.read p = m p) (a : Nat) :
    (mem.readSize .q (addr a)).toNat = u64At m a :=
  readN_toNat_eq mem m hm 8 (by decide) a

private theorem writeN_read_outside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (p : Lantern.Reference.Address),
      ¬Within a n p → (mem.writeN (addr a) v n).read p = mem.read p
  | 0, _, _, _, _ => rfl
  | n + 1, a, h, p, hp => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
    have hp1 : ¬Within (a + 1) n p := by
      intro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩
    have hNe : p ≠ addr a := by
      intro heq
      apply hp
      rw [heq, addr]
      change a ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < a + (n + 1)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_refl _, by omega⟩
    rw [Mem.writeN, hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) p hp1,
      Mem.read_write_ne _ _ _ _ hNe]

private theorem writeN_read_inside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (i : Nat) (_hi : i < n),
      (mem.writeN (addr a) v n).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8)
  | 0, _, _, i, hi => by omega
  | n + 1, a, h, 0, _ => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
    have hp : ¬Within (a + 1) n (addr (a + 0)) := by
      intro ⟨h1, _⟩
      simp only [Nat.add_zero, addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    rw [Mem.writeN, hAdd, writeN_read_outside _ (v >>> 8) n (a + 1) (by omega) _ hp]
    simp
  | n + 1, a, h, i + 1, hi => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a
    have hIdx : a + (i + 1) = (a + 1) + i := by omega
    rw [Mem.writeN, hAdd, hIdx, writeN_read_inside _ (v >>> 8) n (a + 1) (by omega) i (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

private theorem readLE_writeN (mem : Mem) (v : Val) (a : Nat) (ha : a + 8 ≤ 2 ^ 64) :
    readLE (fun p => (mem.writeN (addr a) v 8).read p) a 8 = v.toNat := by
  have b (i : Nat) (hi : i < 8) :
      (byteAt (fun p => (mem.writeN (addr a) v 8).read p) (a + i)).toNat =
        (v.toNat / 256 ^ i) % 256 := by
    have hr := writeN_read_inside mem v 8 a ha i hi
    show ((mem.writeN (addr a) v 8).read (addr (a + i))).toNat = _
    rw [hr, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ (8 * i) : Nat) = 256 ^ i by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]]
  have b0 := b 0 (by omega); have b1 := b 1 (by omega)
  have b2 := b 2 (by omega); have b3 := b 3 (by omega)
  have b4 := b 4 (by omega); have b5 := b 5 (by omega)
  have b6 := b 6 (by omega); have b7 := b 7 (by omega)
  simp only [Nat.add_zero] at b0
  simp only [readLE, Nat.add_assoc, b0, b1, b2, b3, b4, b5, b6, b7]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  omega

private theorem readSize_eq_of_agree (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) =
      m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih' := ih (by omega) (off + 1) (fun j hj => by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsub (j + 1) (by omega))
      have hadd1 : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]
        apply congrArg (a + ·)
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [Mem.readN, hadd1, ih', h0]
  simpa [Mem.readSize, Size.bytes] using hN 8 (by decide) 0 (by simpa using h)

private theorem step_cmp_mem_reg (sz : Size) (ea : Ea) (r : GPR) (len : Nat) (s : Cpu)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .cmp sz (.mem ea) (.reg r), len⟩ s =
      { s with
        flags := Flags.sub sz (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len))) (s.getReg sz r) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, Op.lockIllegal, Operand.isMem, hl, wellFormed2,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip]

private theorem step_setcc_reg (c : Cc) (r : GPR) (len : Nat) (s : Cpu) (h : Live s) :
    X86.step ⟨.setcc c (.reg r), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView .b (s.regs.get r) (if c.eval s.flags then 1 else 0)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, Op.lockIllegal, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]

private theorem subCF_q_eq (x y : Val) : Flags.subCF .q x y = decide (x.toNat < y.toNat) := by
  rw [Flags.subCF, uval_q, uval_q]

private theorem value_isZero_q (v : Val) : Value.isZero .q v = decide (v = 0#64) := by
  unfold Value.isZero
  rw [trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]

private theorem cc_a_sub_q (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, subCF_q_eq]
  change (!decide (x.toNat < y.toNat) && !(Value.isZero .q (x - y))) = decide (y.toNat < x.toNat)
  have hzero : Value.isZero .q (x - y) = decide (x = y) := by
    rw [value_isZero_q]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h; bv_omega
    · intro h; rw [h, BitVec.sub_self]
  rw [hzero]
  by_cases hlt : y.toNat < x.toNat
  · have h1 : ¬(x.toNat < y.toNat) := by omega
    have h2 : x ≠ y := by intro heq; rw [heq] at hlt; omega
    simp [hlt, h1, h2]
  · simp only [hlt, decide_false]
    by_cases hlt2 : x.toNat < y.toNat
    · simp [hlt2]
    · have hx : x.toNat = y.toNat := by omega
      have hxy : x = y := BitVec.eq_of_toNat_eq hx
      simp [hxy]

private theorem cc_e_sub_q (x y : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q]
  change Value.isZero .q (x - y) = decide (x = y)
  rw [value_isZero_q]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h; bv_omega
  · intro h; rw [h, BitVec.sub_self]

private def addrList8 (base : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map fun j => addr base + BitVec.ofNat 64 j

private theorem addrList8_within {base len : Nat} (hfit : base + len ≤ 2 ^ 64)
    {off : Nat} (hoff : off + 8 ≤ len) :
    ∀ p ∈ addrList8 (base + off), Within base len p := by
  intro p hp
  simp only [addrList8, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  unfold Within
  have hnat : (addr (base + off) + BitVec.ofNat 64 j).toNat = base + off + j := by
    simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hnat]
  omega

private theorem tail_exec (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (a : Args)
    (hOutFits : Fits a.out 8) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hBnd : e.bound = spec.stackBound .x86_64 m a)
    (sPre : Cpu) (outVal : Val)
    (hLivePre : Live sPre)
    (hRipPre : sPre.rip = e.base + BitVec.ofNat 64 23)
    (hMemPre : sPre.mem = e.cpu.mem)
    (hRaxPre : sPre.regs.get .rax = outVal)
    (hRdxPre : sPre.regs.get .rdx = addr a.out)
    (hRspPre : sPre.regs.get .rsp = e.cpu.regs.get .rsp)
    (hCSPre : ∀ g ∈ sysvCalleeSaved, sPre.regs.get g = e.cpu.regs.get g)
    (hDfPre : sPre.flags.df = false) :
    ∃ tail final,
      Run e.fetch sPre tail final ∧
      closes 0 tail = true ∧
      tail.length = 3 ∧
      (∀ x ∈ observe sPre (tail.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe sPre (tail.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) ∧
      dataBytes e false (observe sPre (tail.map Prod.snd)) = [] ∧
      dataBytes e true (observe sPre (tail.map Prod.snd)) = addrList8 a.out ∧
      (final.regs.get .rax).toNat = Status.OK ∧
      (∀ p, final.mem.read p = (e.cpu.mem.writeN (addr a.out) outVal 8).read p) ∧
      Returned e final := by
  obtain ⟨hTextSize, _, hFetchEq, hValidLoad, _⟩ := hImg
  have hBytesSize : (presetBytes a.preset).size = 29 := presetBytes_size a.preset
  have hLoad : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := hValidLoad hAdm.valid
  have hBndEq : e.bound = 8 := by rw [hBnd]; rfl
  let iA : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
  let iB : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  let iC : Instr := ⟨.ret, 1⟩
  have hfA : e.fetch sPre = some iA := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sPre 23 iA
    · rw [hMemPre]; exact hLoad
    · exact hRipPre
    · rfl
    · change 23 + 3 ≤ _; rw [hBytesSize]; omega
  obtain ⟨sB, hsB_raw⟩ : ∃ sB, sB = X86.step iA sPre := ⟨_, rfl⟩
  have hsB : sB = { sPre with
      mem := e.cpu.mem.writeN (addr a.out) outVal 8,
      rip := e.base + BitVec.ofNat 64 26 } := by
    rw [hsB_raw]
    rw [step_mov_mem_reg .q _ .rax hLivePre rfl]
    have hEa : Ea.addr { base := some .rdx } sPre (sPre.rip + BitVec.ofNat 64 3) = addr a.out := by
      simp [Ea.addr, Ea.offset, hRdxPre]
    have hRipB : sPre.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 26 := by
      rw [hRipPre, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hRipB, hMemPre, getReg_q, hRaxPre]
    rfl
  have hLiveB : Live sB := by change sB.ms = none; rw [hsB]; exact hLivePre
  have hLoadB : bytesLoaded (presetBytes a.preset) e.base sB.mem := by
    refine ⟨hLoad.1, fun ⟨k, hk⟩ => ⟨(hLoad.2 ⟨k, hk⟩).1, ?_⟩⟩
    rw [hsB]
    have hk29 : k < 29 := by rw [← hBytesSize]; exact hk
    have hNotOut : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
      intro hw
      exact hAdm.dataApart (e.base + BitVec.ofNat 64 k) hw (by
        show (e.base + BitVec.ofNat 64 k - e.base).toNat < e.textSize
        have := hLoad.1
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), hTextSize]
        exact hk)
    rw [writeN_read_outside _ _ 8 a.out hOutFits _ hNotOut]
    exact (hLoad.2 ⟨k, hk⟩).2
  have hfB : e.fetch sB = some iB := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sB 26 iB
    · exact hLoadB
    · rw [hsB]
    · rfl
    · change 26 + 2 ≤ _; rw [hBytesSize]; omega
  obtain ⟨sC, hsC_raw⟩ : ∃ sC, sC = X86.step iB sB := ⟨_, rfl⟩
  have hsC : sC = { sB with
      regs := sB.regs.set .rax 0#64,
      flags := Flags.logic .d 0#64 (sB.oracle.bits sB.oracle.cursor) sB.flags,
      oracle := { sB.oracle with cursor := sB.oracle.cursor + 1 },
      rip := e.base + BitVec.ofNat 64 28 } := by
    rw [hsC_raw]
    rw [step_xor_reg_reg .d .rax .rax hLiveB]
    have hRipC : sB.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 28 := by
      rw [hsB, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRipC]
  have hLiveC : Live sC := by change sC.ms = none; rw [hsC]; exact hLiveB
  have hfC : e.fetch sC = some iC := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base sC 28 iC
    · rw [hsC]; exact hLoadB
    · rw [hsC]
    · rfl
    · change 28 + 1 ≤ _; rw [hBytesSize]; omega
  obtain ⟨sFin, hsFin_raw⟩ : ∃ sFin, sFin = X86.step iC sC := ⟨_, rfl⟩
  have hRspC : sC.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hsC, Regs.get_set_ne _ _ _ _ (by decide), hsB, hRspPre]
  have hMemC : sC.mem = e.cpu.mem.writeN (addr a.out) outVal 8 := by rw [hsC, hsB]
  have hRetSlot : (e.cpu.mem.writeN (addr a.out) outVal 8).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply readSize_eq_of_agree
    intro j hj
    have hStk : Lantern.Proofs.X86_64.Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      rw [hBndEq]
      have hsub : e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hNotW : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
      (hAdm.stackApart _ hStk).2.2
    exact writeN_read_outside _ _ 8 a.out hOutFits _ hNotW
  have hsFin : sFin = { sC.setReg .q .rsp (sC.regs.get .rsp + 8) with
      rip := sC.mem.readSize .q (sC.regs.get .rsp) } := by
    rw [hsFin_raw]
    exact step_ret_taken hLiveC (by
      change canonical (sC.mem.readSize .q (sC.regs.get .rsp)) = true
      rw [hMemC, hRspC, hRetSlot]
      exact hAdm.returnCanonical)
  have hRun : Run e.fetch sPre [(sPre.rip, iA), (sB.rip, iB), (sC.rip, iC)] sFin := by
    refine .step hLivePre hfA ?_
    rw [← hsB_raw]
    refine .step hLiveB hfB ?_
    rw [← hsC_raw]
    refine .step hLiveC hfC ?_
    rw [← hsFin_raw]
    exact .nil sFin
  have hClose : closes 0 [(sPre.rip, iA), (sB.rip, iB), (sC.rip, iC)] = true := by
    simp [closes, isReturn, isCall, iA, iB, iC]
  have hRetAcc := ret_accesses_filtered e sC iC rfl (by rw [hBndEq]; omega) (by rw [hBndEq]; decide) hRspC
  have hObs : observe sPre ([(sPre.rip, iA), (sB.rip, iB), (sC.rip, iC)].map Prod.snd) =
      [(sPre, iA), (sB, iB), (sC, iC)] := by
    simp only [List.map, observe, ← hsB_raw, ← hsC_raw]
  have hAccA : accessOf iA sPre = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, iA, operandAccess, Ea.addr, Ea.offset, hRdxPre]
  have hAccB : accessOf iB sB = [] := by
    simp [accessOf, dataAccesses, iB, operandAccess]
  have hReads : dataBytes e false [(sPre, iA), (sB, iB), (sC, iC)] = [] := by
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAccA, hAccB]
    exact hRetAcc.1
  have hWrites : dataBytes e true [(sPre, iA), (sB, iB), (sC, iC)] = addrList8 a.out := by
    unfold dataBytes accessList
    have hAccC : accessOf iC sC = [⟨false, sC.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses, iC]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAccA, hAccB, hAccC]
    change (addrList8 a.out).filter _ = addrList8 a.out
    rw [List.filter_eq_self.mpr]
    intro p hp
    have hW : writable m a p := addrList8_within hOutFits (Nat.le_refl 8) p hp
    have hNotCode : ¬code e p := hAdm.dataApart _ hW
    have hNotStack : ¬Lantern.Proofs.X86_64.Contract.stack e p := fun hs =>
      (hAdm.stackApart _ hs).2.2 hW
    simp [hNotCode, hNotStack]
  have hSub8 : ∀ r, r = e.cpu.regs.get .rsp → (e.cpu.regs.get .rsp + 8 - r).toNat = 8 := by
    intro r hr; subst hr
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; rfl
  refine ⟨_, sFin, hRun, hClose, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [hObs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  · intro x hx
    simp only [hObs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hSub8 _ hRspPre
    · exact hSub8 _ (by rw [hsB, hRspPre])
    · exact hSub8 _ hRspC
  · rw [hObs]; exact hReads
  · rw [hObs]; exact hWrites
  · have hRaxFin : sFin.regs.get .rax = 0#64 := by
      rw [hsFin]
      simp only [Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax)]
      rw [hsC]
      rfl
    rw [hRaxFin]; rfl
  · intro p
    rw [hsFin, Cpu.setReg, hsC, hsB]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsFin]; change sC.mem.readSize .q (sC.regs.get .rsp) = _
      rw [hMemC, hRspC, hRetSlot]
    · rw [hsFin]; simp [Cpu.setReg, hRspC]
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hneRax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hneRsp : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsFin, Cpu.setReg, Regs.get_set_ne _ _ _ _ hneRsp.symm, hsC,
        Regs.get_set_ne _ _ _ _ hneRax.symm, hsB]
      exact hCSPre g (by simp [sysvCalleeSaved, hg])
    · rw [hsFin, Cpu.setReg, hsC, hsB]; exact hDfPre


private theorem branch2_exec (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (a : Args)
    (hStFits : Fits a.state (beaconStateMinBytes a.preset))
    (hValFits : Fits a.validator 128)
    (hOutFits : Fits a.out 8)
    (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hBnd : e.bound = spec.stackBound .x86_64 m a)
    (s1 s2 s3 : Cpu)
    (i0 i1 i2 i3 : Instr)
    (hs1_raw : s1 = X86.step i0 e.cpu)
    (hs2_raw : s2 = X86.step i1 s1)
    (hs3_raw : s3 = X86.step i2 s2)
    (hf0 : e.fetch e.cpu = some i0) (hLive0 : Live e.cpu)
    (hf1 : e.fetch s1 = some i1) (hLive1 : Live s1)
    (hf2 : e.fetch s2 = some i2) (hLive2 : Live s2)
    (hf3 : e.fetch s3 = some i3) (hLive3 : Live s3)
    (hs1 : s1 = { e.cpu with
        regs := e.cpu.regs.set .rcx (e.cpu.mem.readSize .q (addr (a.state + finalizedEpochOffset a.preset))),
        rip := e.base + BitVec.ofNat 64 7 })
    (hs2 : s2 = { s1 with
        regs := s1.regs.set .rax 0#64,
        flags := Flags.logic .d 0#64 (s1.oracle.bits s1.oracle.cursor) s1.flags,
        oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 },
        rip := e.base + BitVec.ofNat 64 9 })
    (hs3 : s3 = { s2 with
        flags := Flags.sub .q (e.cpu.mem.readSize .q (addr (a.validator + 96)))
          (e.cpu.mem.readSize .q (addr (a.state + finalizedEpochOffset a.preset))) s2.flags,
        rip := e.base + BitVec.ofNat 64 13 })
    (hi0 : i0 = ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (finalizedEpochOffset a.preset) }), 7⟩)
    (hi1 : i1 = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
    (hi2 : i2 = ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 96#64 }) (.reg .rcx), 4⟩)
    (hi3 : i3 = ⟨.jcc .a 8#64, 2⟩)
    (hAcc0 : accessOf i0 e.cpu = [⟨false, addr (a.state + finalizedEpochOffset a.preset), 8⟩])
    (hAcc1 : accessOf i1 s1 = [])
    (hAcc2 : accessOf i2 s2 = [⟨false, addr (a.validator + 96), 8⟩])
    (hAcc3 : accessOf i3 s3 = [])
    (hRsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp)
    (hRsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp)
    (hRsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp)
    (hRax3 : s3.regs.get .rax = 0#64)
    (hRdx3 : s3.regs.get .rdx = addr a.out)
    (hRsi3 : s3.regs.get .rsi = addr a.validator)
    (hCS3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g)
    (hDf3 : s3.flags.df = false)
    (hGt : ¬u64At m (a.state + finalizedEpochOffset a.preset) < u64At m (a.validator + 96)) :
    ∃ trace final,
      Run e.fetch e.cpu trace final ∧
      closes 0 trace = true ∧
      let run := project e final trace
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a run ∧
      Lantern.Proofs.X86_64.Contract.Returned e final ∧
      (u64At m (a.state + finalizedEpochOffset a.preset) < u64At m (a.validator + 96) →
        run.reads = (addrList8 (a.state + finalizedEpochOffset a.preset) ++ addrList8 (a.validator + 96)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 7) ∧
      (u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset) →
        run.reads = (addrList8 (a.state + finalizedEpochOffset a.preset) ++
          addrList8 (a.validator + 96) ++ addrList8 (a.validator + 104)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 9) := by
  have ⟨hTextSize, hEntryOff, hFetchEq, hValidLoad, _⟩ := hImg
  have hBytesSize : (presetBytes a.preset).size = 29 := presetBytes_size a.preset
  have hLoad : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := hValidLoad hAdm.valid
  have hMem : ∀ p, e.cpu.mem.read p = m p := hAdm.memory
  have hAddrVal104 : addr a.validator + 104#64 = addr (a.validator + 104) := by
    simp [addr, BitVec.ofNat_add]
  have hFinNat : (e.cpu.mem.readSize .q (addr (a.state + finalizedEpochOffset a.preset))).toNat =
      u64At m (a.state + finalizedEpochOffset a.preset) :=
    readSize_q_toNat e.cpu.mem m hMem _
  have hEligNat : (e.cpu.mem.readSize .q (addr (a.validator + 96))).toNat =
      u64At m (a.validator + 96) :=
    readSize_q_toNat e.cpu.mem m hMem _
  have hSub8 : ∀ r, r = e.cpu.regs.get .rsp → (e.cpu.regs.get .rsp + 8 - r).toNat = 8 := by
    intro r hr; subst hr
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; rfl
  have hStateBound : finalizedEpochOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hStFits' : a.state + beaconStateMinBytes a.preset ≤ 2 ^ 64 := hStFits
  have mkGuar : ∀ (final : Cpu) (outVal : Val) (obs : List (Cpu × Instr)) (stepsN : Nat)
      (hStatus : (final.regs.get .rax).toNat = Status.OK)
      (hMemFin : ∀ p, final.mem.read p = (e.cpu.mem.writeN (addr a.out) outVal 8).read p)
      (hOutVal : outVal = (if eligibleBool m a then 1#64 else 0#64))
      (hReadsSub : ∀ p ∈ dataBytes e false obs, readable m a p)
      (hWritesEq : dataBytes e true obs = addrList8 a.out)
      (hCallsNil : calls e obs = [])
      (hStack8 : stackUse e obs = 8)
      (hStepsLe : stepsN ≤ 9),
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a
        { status := (final.regs.get .rax).toNat
          after := final.mem.read
          reads := dataBytes e false obs
          writes := dataBytes e true obs
          calls := calls e obs
          effects := []
          stack := stackUse e obs
          steps := stepsN } := by
    intro final outVal obs stepsN hStatus hMemFin hOutVal hReadsSub hWritesEq hCallsNil hStack8 hStepsLe
    have hAfterOut : HoldsU64 final.mem.read a.out (if eligibleBool m a then 1 else 0) := by
      refine ⟨by split <;> decide, ?_⟩
      unfold u64At
      have hCongr : readLE final.mem.read a.out 8 =
          readLE (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) a.out 8 := by
        have hbyte : ∀ p, byteAt final.mem.read p =
            byteAt (fun q => (e.cpu.mem.writeN (addr a.out) outVal 8).read q) p := fun p => by
          simp [byteAt, hMemFin]
        clear hStatus hReadsSub hWritesEq hCallsNil hStack8 hStepsLe hOutVal
        suffices ∀ w q, readLE final.mem.read q w =
            readLE (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) q w from this 8 a.out
        intro w
        induction w with
        | zero => intro _; rfl
        | succ w ih => intro q; simp only [readLE, hbyte q, ih (q + 1)]
      rw [hCongr, readLE_writeN e.cpu.mem outVal a.out hOutFits, hOutVal]
      split <;> decide
    refine
      { result := ⟨hStatus, hAfterOut⟩
        writes := fun p hp => by
          rw [hWritesEq] at hp
          exact Or.inl (addrList8_within hOutFits (Nat.le_refl 8) p hp)
        reads := fun p hp => Or.inl (hReadsSub p hp)
        unchanged := fun p hw _ _ => by
          change final.mem.read p = m p
          rw [hMemFin p, writeN_read_outside _ _ 8 a.out hOutFits p hw, hMem p]
        rollback := fun hne => absurd hStatus hne
        noFailedEffects := fun hne => absurd hStatus hne
        calls := fun c hc => by rw [hCallsNil] at hc; cases hc
        stack := by change stackUse e obs ≤ 8; rw [hStack8]; omega
        steps := hStepsLe
        effects := rfl }
  have hLe : u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset) := by omega
  have hCc : Cc.eval .a s3.flags = false := by
    rw [hs3, cc_a_sub_q, hFinNat, hEligNat]; exact decide_eq_false hGt
  obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hs4 : s4 = { s3 with rip := e.base + BitVec.ofNat 64 15 } := by
    rw [hs4_raw]
    have hCan : canonical (e.base + BitVec.ofNat 64 23) = true :=
      bytesLoaded_canonical_at hLoad 23 (by rw [hBytesSize]; decide)
    have hJmp : s3.rip + BitVec.ofNat 64 2 + 8#64 = e.base + BitVec.ofNat 64 23 := by
      rw [hs3, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have hFall : s3.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 15 := by
      rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hi3, step_jcc .a 8#64 hLive3 (fun _ => by rw [hJmp]; exact hCan), hCc]
    simp [hFall]
  have hLive4 : Live s4 := by change s4.ms = none; rw [hs4, hs3, hs2, hs1]; exact hAdm.live

  -- Instruction 4: cmp $-1, 104(%rsi)
  let i4 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 104#64 }) (.imm (-1#64)), 5⟩
  have hf4 : e.fetch s4 = some i4 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 15 i4
    · rw [hs4, hs3, hs2, hs1]; exact hLoad
    · rw [hs4]
    · rfl
    · change 15 + 5 ≤ _; rw [hBytesSize]; omega
  let actVal := e.cpu.mem.readSize .q (addr (a.validator + 104))
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hs5 : s5 = { s4 with
      flags := Flags.sub .q actVal (-1#64) s4.flags,
      rip := e.base + BitVec.ofNat 64 20 } := by
    rw [hs5_raw]
    rw [step_cmp_mem_imm .q _ (-1#64) hLive4 rfl, trunc_q]
    have hMem4 : s4.mem = e.cpu.mem := by rw [hs4, hs3, hs2, hs1]
    have hRsi4 : s4.regs.get .rsi = addr a.validator := by rw [hs4, hRsi3]
    have hEa4 : Ea.addr { base := some .rsi, disp := 104#64 } s4 (s4.rip + BitVec.ofNat 64 5) =
        addr (a.validator + 104) := by
      simp [Ea.addr, Ea.offset, hRsi4, hAddrVal104]
    have hRip5 : s4.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 20 := by
      rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hMem4, hEa4, hRip5]
  have hLive5 : Live s5 := by change s5.ms = none; rw [hs5, hs4, hs3, hs2, hs1]; exact hAdm.live

  -- Instruction 5: sete %al
  let i5 : Instr := ⟨.setcc .e (.reg .rax), 3⟩
  have hf5 : e.fetch s5 = some i5 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 20 i5
    · rw [hs5, hs4, hs3, hs2, hs1]; exact hLoad
    · rw [hs5]
    · rfl
    · change 20 + 3 ≤ _; rw [hBytesSize]; omega
  let outVal : Val := if eligibleBool m a then 1#64 else 0#64
  have hActNat : actVal.toNat = u64At m (a.validator + 104) :=
    readSize_q_toNat e.cpu.mem m hMem _
  have hSetEq : Cc.eval .e s5.flags = eligibleBool m a := by
    rw [hs5, cc_e_sub_q, eligibleBool_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hLe, true_and]
    have hFarVal : (-1#64 : Val).toNat = 2 ^ 64 - 1 := by decide
    constructor
    · intro heq
      have ht := congrArg BitVec.toNat heq
      rwa [hActNat, hFarVal] at ht
    · intro heq
      apply BitVec.eq_of_toNat_eq
      rw [hActNat, hFarVal, heq]
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hWriteView : Value.writeView .b 0#64 (if eligibleBool m a then 1 else 0) = outVal := by
    dsimp only [outVal]
    cases eligibleBool m a <;> decide
  have hs6 : s6 = { s5 with
      regs := s5.regs.set .rax outVal,
      rip := e.base + BitVec.ofNat 64 23 } := by
    rw [hs6_raw]
    rw [step_setcc_reg .e .rax 3 s5 hLive5]
    have hRax5 : s5.regs.get .rax = 0#64 := by rw [hs5, hs4, hRax3]
    have hRip6 : s5.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 23 := by
      rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hRax5, hSetEq, hRip6, hWriteView]
  have hLive6 : Live s6 := by change s6.ms = none; rw [hs6, hs5, hs4, hs3, hs2, hs1]; exact hAdm.live
  have hMem6 : s6.mem = e.cpu.mem := by rw [hs6, hs5, hs4, hs3, hs2, hs1]
  have hRax6 : s6.regs.get .rax = outVal := by rw [hs6]; simp [Regs.get, Regs.set]
  have hRdx6 : s6.regs.get .rdx = addr a.out := by
    rw [hs6, Regs.get_set_ne _ _ _ _ (by decide), hs5, hs4, hRdx3]
  have hRsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs6, Regs.get_set_ne _ _ _ _ (by decide), hs5, hs4, hRsp3]
  have hCS6 : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hneRax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs6, Regs.get_set_ne _ _ _ _ hneRax.symm, hs5, hs4]
    exact hCS3 g (by simp [sysvCalleeSaved, hg])
  have hDf6 : s6.flags.df = false := by rw [hs6, hs5, hs4]; exact hDf3
  obtain ⟨tail, final, hTailRun, hTailClose, hTailLen, hTailNoCall, hTailStk,
    hTailReads, hTailWrites, hTailStatus, hTailMem, hTailRet⟩ :=
    tail_exec e m a hOutFits hImg hAdm hBnd s6 outVal hLive6 (by rw [hs6]) hMem6 hRax6 hRdx6 hRsp6 hCS6 hDf6
  let pfx : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3.rip, i3), (s4.rip, i4), (s5.rip, i5)]
  have hPfxRun : Run e.fetch e.cpu pfx s6 := by
    refine .step hLive0 hf0 ?_
    rw [← hs1_raw]
    refine .step hLive1 hf1 ?_
    rw [← hs2_raw]
    refine .step hLive2 hf2 ?_
    rw [← hs3_raw]
    refine .step hLive3 hf3 ?_
    rw [← hs4_raw]
    refine .step hLive4 hf4 ?_
    rw [← hs5_raw]
    refine .step hLive5 hf5 ?_
    rw [← hs6_raw]
    exact .nil s6
  have hFullRun : Run e.fetch e.cpu (pfx ++ tail) final := hPfxRun.append hTailRun
  have hFullClose : closes 0 (pfx ++ tail) = true := by
    simpa [pfx, closes, isReturn, isCall, hi0, hi1, hi2, hi3] using hTailClose
  have hObsPfx : observe e.cpu (pfx.map Prod.snd) =
      [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3), (s4, i4), (s5, i5)] := by
    simp only [pfx, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
  have hObsAll : observe e.cpu ((pfx ++ tail).map Prod.snd) =
      [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3), (s4, i4), (s5, i5)] ++ observe s6 (tail.map Prod.snd) := by
    rw [List.map_append, observe_append, hObsPfx, run_foldl_eq hPfxRun]
  have hAcc4 : accessOf i4 s4 = [⟨false, addr (a.validator + 104), 8⟩] := by
    have hRsi4 : s4.regs.get .rsi = addr a.validator := by rw [hs4, hRsi3]
    simp [accessOf, dataAccesses, i4, operandAccess, Ea.addr, Ea.offset, hRsi4, hAddrVal104]
  have hAcc5 : accessOf i5 s5 = [] := by simp [accessOf, dataAccesses, i5, operandAccess]
  have hReadsAll : dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)) =
      (addrList8 (a.state + finalizedEpochOffset a.preset) ++
        addrList8 (a.validator + 96) ++ addrList8 (a.validator + 104)).filter
        (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) := by
    rw [hObsAll, dataBytes_append, hTailReads, List.append_nil]
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5]
    rfl
  have hWritesAll : dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd)) = addrList8 a.out := by
    rw [hObsAll, dataBytes_append, hTailWrites]
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5]
    rfl
  have hCallsAll : calls e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = [] := by
    rw [hObsAll, calls_append, calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isCall, hi0, hi1, hi2, hi3, i4, i5]),
      calls_eq_nil_of_no_call e _ hTailNoCall]; rfl
  have hStackAll : stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = 8 := by
    apply stackUse_eq_of_const
    · intro x hx
      rw [hObsAll, List.mem_append] at hx
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hSub8 _ rfl
        · exact hSub8 _ hRsp1
        · exact hSub8 _ hRsp2
        · exact hSub8 _ hRsp3
        · exact hSub8 _ (by rw [hs4, hRsp3])
        · exact hSub8 _ (by rw [hs5, hs4, hRsp3])
      · exact hTailStk x hx
    · rw [hObsAll]; simp
  have hStepsAll : (pfx ++ tail).length = 9 := by simp [pfx, hTailLen]
  have hReadsSub : ∀ p ∈ dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)), readable m a p := by
    intro p hp
    rw [hReadsAll, List.mem_filter, List.mem_append, List.mem_append] at hp
    rcases hp.1 with (h1 | h2) | h3
    · left; exact addrList8_within hStFits' hStateBound p h1
    · right; exact addrList8_within hValFits (by decide) p h2
    · right; exact addrList8_within hValFits (by decide) p h3
  refine ⟨pfx ++ tail, final, hFullRun, hFullClose, ?_, hTailRet, fun hlt => absurd hlt (by omega), ?_⟩
  · change spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a
      { status := (final.regs.get .rax).toNat
        after := final.mem.read
        reads := dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd))
        writes := dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd))
        calls := calls e (observe e.cpu ((pfx ++ tail).map Prod.snd))
        effects := []
        stack := stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd))
        steps := (pfx ++ tail).length }
    rw [hStepsAll]
    exact mkGuar final outVal (observe e.cpu ((pfx ++ tail).map Prod.snd)) 9
      hTailStatus hTailMem rfl
      hReadsSub hWritesAll hCallsAll hStackAll (by omega)
  · intro _
    have hProjStack : (project e final (pfx ++ tail)).stack = 8 := by
      unfold project; dsimp only; exact hStackAll
    exact ⟨hReadsAll, hWritesAll, hCallsAll, hProjStack, hStepsAll⟩

private theorem exec_raw (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (a : Args)
    (hEnt : entry m a) (hImg : HasImage e a.preset)
    (hAdm : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hBnd : e.bound = spec.stackBound .x86_64 m a) :
    ∃ trace final,
      Run e.fetch e.cpu trace final ∧
      closes 0 trace = true ∧
      let run := project e final trace
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a run ∧
      Lantern.Proofs.X86_64.Contract.Returned e final ∧
      (u64At m (a.state + finalizedEpochOffset a.preset) < u64At m (a.validator + 96) →
        run.reads = (addrList8 (a.state + finalizedEpochOffset a.preset) ++ addrList8 (a.validator + 96)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 7) ∧
      (u64At m (a.validator + 96) ≤ u64At m (a.state + finalizedEpochOffset a.preset) →
        run.reads = (addrList8 (a.state + finalizedEpochOffset a.preset) ++
          addrList8 (a.validator + 96) ++ addrList8 (a.validator + 104)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 9) := by
  obtain ⟨_, hStFits, _, hValFits, _, hOutFits, _, _⟩ := hEnt
  have ⟨hTextSize, hEntryOff, hFetchEq, hValidLoad, _⟩ := hImg
  have hBytesSize : (presetBytes a.preset).size = 29 := presetBytes_size a.preset
  have hLoad : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := hValidLoad hAdm.valid
  have hLive0 : Live e.cpu := hAdm.live
  have hPc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hAdm.pc, hEntryOff]
  have hRdi : e.cpu.regs.get .rdi = addr a.state := hAdm.argValues 0 (by show 0 < 3; omega)
  have hRsi : e.cpu.regs.get .rsi = addr a.validator := hAdm.argValues 1 (by show 1 < 3; omega)
  have hRdx : e.cpu.regs.get .rdx = addr a.out := hAdm.argValues 2 (by show 2 < 3; omega)
  have hBndEq : e.bound = 8 := by rw [hBnd]; rfl
  have hMem : ∀ p, e.cpu.mem.read p = m p := hAdm.memory
  have hAddrState : addr a.state + BitVec.ofNat 64 (finalizedEpochOffset a.preset) =
      addr (a.state + finalizedEpochOffset a.preset) := by
    simp [addr, BitVec.ofNat_add]
  have hAddrVal96 : addr a.validator + 96#64 = addr (a.validator + 96) := by
    simp [addr, BitVec.ofNat_add]
  have hAddrVal104 : addr a.validator + 104#64 = addr (a.validator + 104) := by
    simp [addr, BitVec.ofNat_add]

  -- Instruction 0: mov (BeaconState_finalized_checkpoint + Checkpoint_epoch)(%rdi), %rcx
  let i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (finalizedEpochOffset a.preset) }), 7⟩
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hFetchEq]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hLoad hPc0 rfl (by change 0 + 7 ≤ _; rw [hBytesSize]; omega)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rcx (e.cpu.mem.readSize .q (addr (a.state + finalizedEpochOffset a.preset))),
      rip := e.base + BitVec.ofNat 64 7 } := by
    rw [hs1_raw]
    rw [step_mov_reg_mem .q .rcx _ hLive0 rfl]
    have hEa : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (finalizedEpochOffset a.preset) }
        e.cpu (e.cpu.rip + BitVec.ofNat 64 7) = addr (a.state + finalizedEpochOffset a.preset) := by
      simp [Ea.addr, Ea.offset, hRdi, hAddrState]
    have hRip1 : e.cpu.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 7 := by
      rw [hPc0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hAdm.live

  -- Instruction 1: xor %eax, %eax
  let i1 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  have hf1 : e.fetch s1 = some i1 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 7 i1
    · rw [hs1]; exact hLoad
    · rw [hs1]
    · rfl
    · change 7 + 2 ≤ _; rw [hBytesSize]; omega
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rax 0#64,
      flags := Flags.logic .d 0#64 (s1.oracle.bits s1.oracle.cursor) s1.flags,
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 },
      rip := e.base + BitVec.ofNat 64 9 } := by
    rw [hs2_raw]
    rw [step_xor_reg_reg .d .rax .rax hLive1]
    have hRip2 : s1.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 9 := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip2]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2, hs1]; exact hAdm.live

  -- Instruction 2: cmp %rcx, 96(%rsi)
  let i2 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 96#64 }) (.reg .rcx), 4⟩
  have hf2 : e.fetch s2 = some i2 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 9 i2
    · rw [hs2, hs1]; exact hLoad
    · rw [hs2]
    · rfl
    · change 9 + 4 ≤ _; rw [hBytesSize]; omega
  let finVal := e.cpu.mem.readSize .q (addr (a.state + finalizedEpochOffset a.preset))
  let eligVal := e.cpu.mem.readSize .q (addr (a.validator + 96))
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3 : s3 = { s2 with
      flags := Flags.sub .q eligVal finVal s2.flags,
      rip := e.base + BitVec.ofNat 64 13 } := by
    rw [hs3_raw]
    rw [step_cmp_mem_reg .q _ .rcx 4 s2 hLive2 rfl]
    have hRsi2 : s2.regs.get .rsi = addr a.validator := by
      rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide), hRsi]
    have hRcx2 : s2.getReg .q .rcx = finVal := by
      rw [getReg_q, hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1]
      rfl
    have hMem2 : s2.mem = e.cpu.mem := by rw [hs2, hs1]
    have hEa2 : Ea.addr { base := some .rsi, disp := 96#64 } s2 (s2.rip + BitVec.ofNat 64 4) =
        addr (a.validator + 96) := by
      simp [Ea.addr, Ea.offset, hRsi2, hAddrVal96]
    have hRip3 : s2.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 13 := by
      rw [hs2, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hMem2, hEa2, hRcx2, hRip3]
  have hLive3 : Live s3 := by change s3.ms = none; rw [hs3, hs2, hs1]; exact hAdm.live

  -- Instruction 3: ja +8
  let i3 : Instr := ⟨.jcc .a 8#64, 2⟩
  have hf3 : e.fetch s3 = some i3 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 13 i3
    · rw [hs3, hs2, hs1]; exact hLoad
    · rw [hs3]
    · rfl
    · change 13 + 2 ≤ _; rw [hBytesSize]; omega
  have hFinNat : finVal.toNat = u64At m (a.state + finalizedEpochOffset a.preset) :=
    readSize_q_toNat e.cpu.mem m hMem _
  have hEligNat : eligVal.toNat = u64At m (a.validator + 96) :=
    readSize_q_toNat e.cpu.mem m hMem _

  -- Prefix observations common to both branches
  have hAcc0 : accessOf i0 e.cpu = [⟨false, addr (a.state + finalizedEpochOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hRdi, hAddrState]
  have hAcc1 : accessOf i1 s1 = [] := by simp [accessOf, dataAccesses, i1, operandAccess]
  have hAcc2 : accessOf i2 s2 = [⟨false, addr (a.validator + 96), 8⟩] := by
    have hRsi2 : s2.regs.get .rsi = addr a.validator := by
      rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide), hRsi]
    simp [accessOf, dataAccesses, i2, operandAccess, Ea.addr, Ea.offset, hRsi2, hAddrVal96]
  have hAcc3 : accessOf i3 s3 = [] := by simp [accessOf, dataAccesses, i3]
  have hReadsPfx : dataBytes e false [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3)] =
      (addrList8 (a.state + finalizedEpochOffset a.preset) ++ addrList8 (a.validator + 96)).filter
        (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) := by
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAcc0, hAcc1, hAcc2, hAcc3]
    rfl
  have hWritesPfx : dataBytes e true [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3)] = [] := by
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAcc0, hAcc1, hAcc2, hAcc3]
    rfl
  have hCallsPfx : calls e [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3)] = [] :=
    calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> rfl)

  have hRsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]
  have hRsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2, Regs.get_set_ne _ _ _ _ (by decide), hRsp1]
  have hRsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3, hRsp2]
  have hRax3 : s3.regs.get .rax = 0#64 := by
    rw [hs3, hs2]; rfl
  have hRdx3 : s3.regs.get .rdx = addr a.out := by
    rw [hs3, hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide), hRdx]
  have hRsi3 : s3.regs.get .rsi = addr a.validator := by
    rw [hs3, hs2, Regs.get_set_ne _ _ _ _ (by decide), hs1, Regs.get_set_ne _ _ _ _ (by decide), hRsi]
  have hCS3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
    intro g hg
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hneRax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hneRcx : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs3, hs2, Regs.get_set_ne _ _ _ _ hneRax.symm, hs1, Regs.get_set_ne _ _ _ _ hneRcx.symm]
  have hDf3 : s3.flags.df = false := by rw [hs3, hs2, hs1]; exact hAdm.direction
  have hSub8 : ∀ r, r = e.cpu.regs.get .rsp → (e.cpu.regs.get .rsp + 8 - r).toNat = 8 := by
    intro r hr; subst hr
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; rfl

  -- Shared Guarantees builder
  have mkGuar : ∀ (final : Cpu) (outVal : Val) (obs : List (Cpu × Instr)) (stepsN : Nat)
      (hStatus : (final.regs.get .rax).toNat = Status.OK)
      (hMemFin : ∀ p, final.mem.read p = (e.cpu.mem.writeN (addr a.out) outVal 8).read p)
      (hOutVal : outVal = (if eligibleBool m a then 1#64 else 0#64))
      (hReadsSub : ∀ p ∈ dataBytes e false obs, readable m a p)
      (hWritesEq : dataBytes e true obs = addrList8 a.out)
      (hCallsNil : calls e obs = [])
      (hStack8 : stackUse e obs = 8)
      (hStepsLe : stepsN ≤ 9),
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a
        { status := (final.regs.get .rax).toNat
          after := final.mem.read
          reads := dataBytes e false obs
          writes := dataBytes e true obs
          calls := calls e obs
          effects := []
          stack := stackUse e obs
          steps := stepsN } := by
    intro final outVal obs stepsN hStatus hMemFin hOutVal hReadsSub hWritesEq hCallsNil hStack8 hStepsLe
    have hAfterOut : HoldsU64 final.mem.read a.out (if eligibleBool m a then 1 else 0) := by
      refine ⟨by split <;> decide, ?_⟩
      unfold u64At
      have hCongr : readLE final.mem.read a.out 8 =
          readLE (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) a.out 8 := by
        have hbyte : ∀ p, byteAt final.mem.read p =
            byteAt (fun q => (e.cpu.mem.writeN (addr a.out) outVal 8).read q) p := fun p => by
          simp [byteAt, hMemFin]
        clear hStatus hReadsSub hWritesEq hCallsNil hStack8 hStepsLe hOutVal
        suffices ∀ w q, readLE final.mem.read q w =
            readLE (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) q w from this 8 a.out
        intro w
        induction w with
        | zero => intro _; rfl
        | succ w ih => intro q; simp only [readLE, hbyte q, ih (q + 1)]
      rw [hCongr, readLE_writeN e.cpu.mem outVal a.out hOutFits, hOutVal]
      split <;> decide
    refine
      { result := ⟨hStatus, hAfterOut⟩
        writes := fun p hp => by
          rw [hWritesEq] at hp
          exact Or.inl (addrList8_within hOutFits (Nat.le_refl 8) p hp)
        reads := fun p hp => Or.inl (hReadsSub p hp)
        unchanged := fun p hw _ _ => by
          change final.mem.read p = m p
          rw [hMemFin p, writeN_read_outside _ _ 8 a.out hOutFits p hw, hMem p]
        rollback := fun hne => absurd hStatus hne
        noFailedEffects := fun hne => absurd hStatus hne
        calls := fun c hc => by rw [hCallsNil] at hc; cases hc
        stack := by change stackUse e obs ≤ 8; rw [hStack8]; omega
        steps := hStepsLe
        effects := rfl }

  have hStateBound : finalizedEpochOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hStFits' : a.state + beaconStateMinBytes a.preset ≤ 2 ^ 64 := hStFits

  by_cases hGt : u64At m (a.state + finalizedEpochOffset a.preset) < u64At m (a.validator + 96)
  · -- Branch taken: jcc .a jumps to offset 23
    have hEligFalse : eligibleBool m a = false := by
      rw [eligibleBool_eq]; exact decide_eq_false (by omega)
    have hCc : Cc.eval .a s3.flags = true := by
      rw [hs3, cc_a_sub_q, hFinNat, hEligNat]; exact decide_eq_true hGt
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i3 s3 := ⟨_, rfl⟩
    have hs4 : s4 = { s3 with rip := e.base + BitVec.ofNat 64 23 } := by
      rw [hs4_raw]
      have hCan : canonical (e.base + BitVec.ofNat 64 23) = true :=
        bytesLoaded_canonical_at hLoad 23 (by rw [hBytesSize]; decide)
      have hJmp : s3.rip + BitVec.ofNat 64 2 + 8#64 = e.base + BitVec.ofNat 64 23 := by
        rw [hs3, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rw [step_jcc .a 8#64 hLive3 (fun _ => by rw [hJmp]; exact hCan), hCc]
      simp [hJmp]
    have hLive4 : Live s4 := by change s4.ms = none; rw [hs4, hs3, hs2, hs1]; exact hAdm.live
    have hMem4 : s4.mem = e.cpu.mem := by rw [hs4, hs3, hs2, hs1]
    have hRsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4, hRsp3]
    have hRax4 : s4.regs.get .rax = 0#64 := by rw [hs4, hRax3]
    have hRdx4 : s4.regs.get .rdx = addr a.out := by rw [hs4, hRdx3]
    have hCS4 : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs4]; exact hCS3 g hg
    have hDf4 : s4.flags.df = false := by rw [hs4]; exact hDf3
    obtain ⟨tail, final, hTailRun, hTailClose, hTailLen, hTailNoCall, hTailStk,
      hTailReads, hTailWrites, hTailStatus, hTailMem, hTailRet⟩ :=
      tail_exec e m a hOutFits hImg hAdm hBnd s4 0#64 hLive4 (by rw [hs4]) hMem4 hRax4 hRdx4 hRsp4 hCS4 hDf4
    let pfx : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3.rip, i3)]
    have hPfxRun : Run e.fetch e.cpu pfx s4 := by
      refine .step hLive0 hf0 ?_
      rw [← hs1_raw]
      refine .step hLive1 hf1 ?_
      rw [← hs2_raw]
      refine .step hLive2 hf2 ?_
      rw [← hs3_raw]
      refine .step hLive3 hf3 ?_
      rw [← hs4_raw]
      exact .nil s4
    have hFullRun : Run e.fetch e.cpu (pfx ++ tail) final := hPfxRun.append hTailRun
    have hFullClose : closes 0 (pfx ++ tail) = true := by
      simpa [pfx, closes, isReturn, isCall] using hTailClose
    have hObsPfx : observe e.cpu (pfx.map Prod.snd) = [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3)] := by
      simp only [pfx, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw]
    have hObsAll : observe e.cpu ((pfx ++ tail).map Prod.snd) =
        [(e.cpu, i0), (s1, i1), (s2, i2), (s3, i3)] ++ observe s4 (tail.map Prod.snd) := by
      rw [List.map_append, observe_append, hObsPfx, run_foldl_eq hPfxRun]
    have hReadsAll : dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)) =
        (addrList8 (a.state + finalizedEpochOffset a.preset) ++ addrList8 (a.validator + 96)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) := by
      rw [hObsAll, dataBytes_append, hReadsPfx, hTailReads, List.append_nil]
    have hWritesAll : dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd)) = addrList8 a.out := by
      rw [hObsAll, dataBytes_append, hWritesPfx, hTailWrites, List.nil_append]
    have hCallsAll : calls e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = [] := by
      rw [hObsAll, calls_append, hCallsPfx, calls_eq_nil_of_no_call e _ hTailNoCall]; rfl
    have hStackAll : stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = 8 := by
      apply stackUse_eq_of_const
      · intro x hx
        rw [hObsAll, List.mem_append] at hx
        rcases hx with hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hSub8 _ rfl
          · exact hSub8 _ hRsp1
          · exact hSub8 _ hRsp2
          · exact hSub8 _ hRsp3
        · exact hTailStk x hx
      · rw [hObsAll]; simp
    have hStepsAll : (pfx ++ tail).length = 7 := by simp [pfx, hTailLen]
    have hReadsSub : ∀ p ∈ dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)), readable m a p := by
      intro p hp
      rw [hReadsAll, List.mem_filter, List.mem_append] at hp
      rcases hp.1 with h1 | h2
      · left; exact addrList8_within hStFits' hStateBound p h1
      · right; exact addrList8_within hValFits (by decide) p h2
    refine ⟨pfx ++ tail, final, hFullRun, hFullClose, ?_, hTailRet, ?_, fun hle => absurd hGt (by omega)⟩
    · change spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a
        { status := (final.regs.get .rax).toNat
          after := final.mem.read
          reads := dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd))
          writes := dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd))
          calls := calls e (observe e.cpu ((pfx ++ tail).map Prod.snd))
          effects := []
          stack := stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd))
          steps := (pfx ++ tail).length }
      rw [hStepsAll]
      exact mkGuar final 0#64 (observe e.cpu ((pfx ++ tail).map Prod.snd)) 7
        hTailStatus hTailMem (by rw [hEligFalse]; rfl)
        hReadsSub hWritesAll hCallsAll hStackAll (by omega)
    · intro _
      dsimp only [project]
      exact ⟨hReadsAll, hWritesAll, hCallsAll, hStackAll, hStepsAll⟩

  · exact branch2_exec e m a hStFits hValFits hOutFits hImg hAdm hBnd
      s1 s2 s3 i0 i1 i2 i3 hs1_raw hs2_raw hs3_raw hf0 hLive0 hf1 hLive1 hf2 hLive2 hf3 hLive3
      hs1 hs2 hs3 rfl rfl rfl rfl hAcc0 hAcc1 hAcc2 hAcc3 hRsp1 hRsp2 hRsp3 hRax3 hRdx3 hRsi3 hCS3 hDf3 hGt
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hEnt ⟨⟨_, hAdm, hBnd⟩, hImg⟩
  obtain ⟨trace, final, hRun, hClose, hGuar, hRet, _⟩ := exec_raw e m a hEnt hImg hAdm hBnd
  refine ⟨⟨final, _, trace, hRun, hClose, rfl⟩, ?_⟩
  rintro f' run' ⟨t', htRun, htClose, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htRun htClose hRun hClose
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨⟨_, hAdm₁, hBnd₁⟩, hImg₁⟩
    ⟨⟨_, hAdm₂, hBnd₂⟩, hImg₂⟩ hPub hAgree ⟨t₁, hr₁, hc₁, heq₁⟩ ⟨t₂, hr₂, hc₂, heq₂⟩
  subst heq₁; subst heq₂
  obtain ⟨tr₁, fn₁, hRun₁, hCl₁, _, _, hBr1a, hBr1b⟩ := exec_raw e₁ m₁ a hEnt₁ hImg₁ hAdm₁ hBnd₁
  obtain ⟨tr₂, fn₂, hRun₂, hCl₂, _, _, hBr2a, hBr2b⟩ := exec_raw e₂ m₂ a hEnt₂ hImg₂ hAdm₂ hBnd₂
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hRun₁ hCl₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hRun₂ hCl₂
  have hStateBound : finalizedEpochOffset a.preset + 8 ≤ beaconStateMinBytes a.preset := by
    cases a.preset <;> decide
  have hSameState : u64At m₁ (a.state + finalizedEpochOffset a.preset) =
      u64At m₂ (a.state + finalizedEpochOffset a.preset) := by
    obtain ⟨_, hStFits, _⟩ := hEnt₁
    have hStFits' : a.state + beaconStateMinBytes a.preset ≤ 2 ^ 64 := hStFits
    have hbytes : ∀ w off, off + w ≤ beaconStateMinBytes a.preset →
        readLE m₁ (a.state + off) w = readLE m₂ (a.state + off) w := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro off hoff
        have hp : readable m₁ a (addr (a.state + off)) := by
          left; unfold Within
          have hnat : (addr (a.state + off)).toNat = a.state + off := by
            simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.state + off < 2 ^ 64)]
          rw [hnat]; omega
        have hb := hAgree _ hp (by simp [spec])
        simp only [readLE, byteAt, hb]
        rw [Nat.add_assoc, ih (off + 1) (by omega)]
    exact hbytes 8 (finalizedEpochOffset a.preset) hStateBound
  have hSameVal96 : u64At m₁ (a.validator + 96) = u64At m₂ (a.validator + 96) := by
    obtain ⟨_, _, _, hValFits, _⟩ := hEnt₁
    have hValFits' : a.validator + 128 ≤ 2 ^ 64 := hValFits
    have hbytes : ∀ w off, off + w ≤ 128 →
        readLE m₁ (a.validator + off) w = readLE m₂ (a.validator + off) w := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro off hoff
        have hp : readable m₁ a (addr (a.validator + off)) := by
          right; unfold Within
          have hnat : (addr (a.validator + off)).toNat = a.validator + off := by
            simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + off < 2 ^ 64)]
          rw [hnat]; omega
        have hb := hAgree _ hp (by simp [spec])
        simp only [readLE, byteAt, hb]
        rw [Nat.add_assoc, ih (off + 1) (by omega)]
    exact hbytes 8 96 (by decide)
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  obtain ⟨hBase, hText, _, hBound, _, hRsp, _⟩ := hPub
  have hFilterEq : ∀ (L : List Lantern.Reference.Address),
      L.filter (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e₁ p) && !decide (code e₁ p)) =
      L.filter (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e₂ p) && !decide (code e₂ p)) := by
    intro L
    apply List.filter_congr
    intro p _
    have hs : decide (Lantern.Proofs.X86_64.Contract.stack e₁ p) =
        decide (Lantern.Proofs.X86_64.Contract.stack e₂ p) := by
      have hiff : Lantern.Proofs.X86_64.Contract.stack e₁ p ↔ Lantern.Proofs.X86_64.Contract.stack e₂ p := by
        simp [Lantern.Proofs.X86_64.Contract.stack, stackLow, hRsp, hBound]
      cases h1 : decide (Lantern.Proofs.X86_64.Contract.stack e₁ p) <;>
        cases h2 : decide (Lantern.Proofs.X86_64.Contract.stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      have hiff : code e₁ p ↔ code e₂ p := by simp [code, hBase, hText]
      cases h1 : decide (code e₁ p) <;> cases h2 : decide (code e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hs, hc]
  by_cases hGt₁ : u64At m₁ (a.state + finalizedEpochOffset a.preset) < u64At m₁ (a.validator + 96)
  · have hGt₂ : u64At m₂ (a.state + finalizedEpochOffset a.preset) < u64At m₂ (a.validator + 96) := by
      omega
    obtain ⟨hrd₁, hwr₁, hcl₁, _, hsp₁⟩ := hBr1a hGt₁
    obtain ⟨hrd₂, hwr₂, hcl₂, _, hsp₂⟩ := hBr2a hGt₂
    rw [hrd₁, hrd₂, hwr₁, hwr₂, hcl₁, hcl₂, hsp₁, hsp₂]
    exact ⟨hFilterEq _, rfl, rfl, rfl, rfl⟩
  · have hLe₁ : u64At m₁ (a.validator + 96) ≤ u64At m₁ (a.state + finalizedEpochOffset a.preset) := by omega
    have hLe₂ : u64At m₂ (a.validator + 96) ≤ u64At m₂ (a.state + finalizedEpochOffset a.preset) := by omega
    obtain ⟨hrd₁, hwr₁, hcl₁, _, hsp₁⟩ := hBr1b hLe₁
    obtain ⟨hrd₂, hwr₂, hcl₂, _, hsp₂⟩ := hBr2b hLe₂
    rw [hrd₁, hrd₂, hwr₁, hwr₂, hcl₁, hcl₂, hsp₁, hsp₂]
    exact ⟨hFilterEq _, rfl, rfl, rfl, rfl⟩

section Witness

private def wBase : Val := 0x100000#64
private def wArgs : Args := ⟨.minimal, 0x200000, 0x204000, 0x208000⟩
private def wRsp : Val := 0x300008#64
private def wMem : Mem :=
  { bytes := (List.range bytes1.size).map fun i => (wBase + BitVec.ofNat 64 i, bytes1[i]!.toBitVec) }
private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.state, rsi := addr wArgs.validator, rdx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Lantern.Proofs.X86_64.Contract.Env where
  base := wBase
  textSize := bytes1.size
  fetch := fetchAt bytes1 (instrAt .minimal) wBase
  loaded := fun mem => bytesLoaded bytes1 wBase mem
  valid := bytesLoaded bytes1 wBase wMem
  calleeName := fun _ => ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - wBase).toNat < bytes1.size }
  bound := 8
  entryOffset := 0

private theorem wCanAt (k : Nat) (hk : k < 29) :
    canonical (wBase + BitVec.ofNat 64 k) = true := by
  unfold canonical
  have hsh : ((wBase + BitVec.ofNat 64 k) >>> 47) = 0#64 := by
    have hnat : (wBase + BitVec.ofNat 64 k).toNat = 0x100000 + k := by
      have : wBase.toNat = 0x100000 := by decide
      rw [BitVec.toNat_add, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hnat]
    change (0x100000 + k) >>> 47 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [hsh]; decide

private theorem wByteAt (k : Nat) (hk : k < 29) :
    wMem.read (wBase + BitVec.ofNat 64 k) = BitVec.ofNat 8 bytes1[k]!.toNat := by
  match k with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide
  | 10 => decide | 11 => decide | 12 => decide | 13 => decide | 14 => decide
  | 15 => decide | 16 => decide | 17 => decide | 18 => decide | 19 => decide
  | 20 => decide | 21 => decide | 22 => decide | 23 => decide | 24 => decide
  | 25 => decide | 26 => decide | 27 => decide | 28 => decide
  | n + 29 => omega

private theorem wLoaded : bytesLoaded bytes1 wBase wMem := by
  refine ⟨by decide, fun ⟨k, hk⟩ => ⟨wCanAt k hk, ?_⟩⟩
  have h1 := wByteAt k hk
  rwa [getElem!_pos bytes1 k hk] at h1

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ⟨⟨⟨.minimal, rfl, rfl, rfl, fun h => h, fun _ h => h⟩, ?_, rfl⟩,
    ⟨rfl, rfl, rfl, fun h => h, fun _ h => h⟩⟩⟩
  · show entry wM wArgs
    unfold entry Fits Apart beaconStateMinBytes wArgs
    decide
  · refine
      { valid := wLoaded
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by decide
        argValues := fun i hi => by
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr : wMem.readSize .q wRsp = 0#64 := by decide
          change canonical (wMem.readSize .q wRsp) = true
          rw [hr]; decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hp
      have h1 : (p - 0x300008#64).toNat < 8 := by
        simpa [Lantern.Proofs.X86_64.Contract.stack, stackLow, wEnv, wCpu, Regs.get, wRsp] using hp
      have hP1 : p = 0x300008#64 + (p - 0x300008#64) := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hp' : 0x300008 ≤ p.toNat ∧ p.toNat < 0x300010 := by
        rw [hP1, BitVec.toNat_add, show (0x300008#64 : Val).toNat = 0x300008 by decide,
          Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        have hc1 : (p - wBase).toNat < bytes1.size := hc
        have : bytes1.size = 29 := by decide
        have hP2 : p = wBase + (p - wBase) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
        have hc' : 0x100000 ≤ p.toNat ∧ p.toNat < 0x10001d := by
          rw [hP2, BitVec.toNat_add, show wBase.toNat = 0x100000 by decide,
            Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      · intro hr
        rcases hr with h1 | h2
        · change Within 0x200000 0x1be8 p at h1
          simp only [Within] at h1
          omega
        · change Within 0x204000 128 p at h2
          simp only [Within] at h2
          omega
      · intro hw
        change Within 0x208000 8 p at hw
        simp only [Within] at hw
        omega
    · intro p hw hc
      change Within 0x208000 8 p at hw
      simp only [Within] at hw
      have hc1 : (p - wBase).toNat < bytes1.size := hc
      have : bytes1.size = 29 := by decide
      have hP2 : p = wBase + (p - wBase) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hc' : 0x100000 ≤ p.toNat ∧ p.toNat < 0x10001d := by
        rw [hP2, BitVec.toNat_add, show wBase.toNat = 0x100000 by decide,
          Nat.mod_eq_of_lt (by omega)]
        omega
      omega

end Witness

end Lantern.X86_64.lantern_is_eligible_for_activation
