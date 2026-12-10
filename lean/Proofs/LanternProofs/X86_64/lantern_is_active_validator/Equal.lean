import LanternReference.IsActiveValidator
import LanternModels.X86_64.lantern_is_active_validatorImage
import LanternProofs.X86_64.Contract
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_is_active_validator`.
-/
namespace Lantern.X86_64.lantern_is_active_validator

open X86
open Lantern.Reference
open Lantern.Reference.IsActiveValidator
open Lantern.Contract
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract

abbrev bytes : ByteArray := Lantern.Models.X86_64.lantern_is_active_validator.bytes0

def stepBound : Memory → Args → Nat := fun _ _ => 9

/-- Exact instruction decoding of `bytes0` at offset `off`. -/
def decodeAt (b : ByteArray) (off : Nat) : Option Instr :=
  match off with
  | 0 =>
    if b[0]? == some 0x48 && b[1]? == some 0x8b && b[2]? == some 0x0e then
      some ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi }), 3⟩
    else none
  | 3 =>
    if b[3]? == some 0x31 && b[4]? == some 0xc0 then
      some ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
    else none
  | 5 =>
    if b[5]? == some 0x48 && b[6]? == some 0x3b && b[7]? == some 0x4f && b[8]? == some 0x68 then
      some ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 104#64 }), 4⟩
    else none
  | 9 =>
    if b[9]? == some 0x72 && b[10]? == some 0x07 then
      some ⟨.jcc .b 7#64, 2⟩
    else none
  | 11 =>
    if b[11]? == some 0x48 && b[12]? == some 0x3b && b[13]? == some 0x4f && b[14]? == some 0x70 then
      some ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 112#64 }), 4⟩
    else none
  | 15 =>
    if b[15]? == some 0x0f && b[16]? == some 0x92 && b[17]? == some 0xc0 then
      some ⟨.setcc .b (.reg .rax false), 3⟩
    else none
  | 18 =>
    if b[18]? == some 0x48 && b[19]? == some 0x89 && b[20]? == some 0x02 then
      some ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩
    else none
  | 21 =>
    if b[21]? == some 0x31 && b[22]? == some 0xc0 then
      some ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
    else none
  | 23 =>
    if b[23]? == some 0xc3 then
      some ⟨.ret, 1⟩
    else none
  | _ => none

def fetchFn (base : Val) (s : Cpu) : Option Instr := do
  let off := (s.rip - base).toNat
  let i ← decodeAt bytes off
  guard (off + i.len ≤ bytes.size)
  guard ((List.range i.len).all fun k =>
    s.mem.read (s.rip + BitVec.ofNat 64 k) == bytes[off + k]!.toBitVec)
  return i

def fixEnv (e : Lantern.Proofs.X86_64.Contract.Env) : Prop :=
  e.textSize = bytes.size ∧
  e.entryOffset = 0 ∧
  e.fetch = fetchFn e.base ∧
  (e.loaded = fun mem => ∀ i < bytes.size, mem.read (e.base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) ∧
  (e.valid → e.base.toNat + bytes.size ≤ 2 ^ 64 ∧
    ∀ i < bytes.size, canonical (e.base + BitVec.ofNat 64 i) = true)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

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
        rw [BitVec.getLsbD_and]
        rw [show (0 : Val).getLsbD k = false by simp]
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

private theorem fetch_at (e : Lantern.Proofs.X86_64.Contract.Env) (s : Cpu) (off : Nat) (i : Instr)
    (_hBase : e.base.toNat + bytes.size ≤ 2 ^ 64)
    (hFetch : e.fetch = fetchFn e.base)
    (hLoad : ∀ k < bytes.size, s.mem.read (e.base + BitVec.ofNat 64 k) = bytes[k]!.toBitVec)
    (hPc : s.rip = e.base + BitVec.ofNat 64 off)
    (hDec : decodeAt bytes off = some i)
    (hFits : off + i.len ≤ bytes.size) :
    e.fetch s = some i := by
  have hBytesSize : bytes.size = 24 := by decide
  have hOffLt : off < 2 ^ 64 := by rw [hBytesSize] at hFits; omega
  have hOff : (s.rip - e.base).toNat = off := by
    rw [hPc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hOffLt]
  have hBytes : ((List.range i.len).all fun k =>
      s.mem.read (s.rip + BitVec.ofNat 64 k) == bytes[off + k]!.toBitVec) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add, hLoad (off + k) (by omega)]
    exact beq_self_eq_true _
  rw [hFetch]
  dsimp only [fetchFn, Bind.bind, Option.bind, guard, Option.guard, Pure.pure]
  rw [hOff, hDec]
  dsimp only
  simp only [hFits, hBytes, ite_true]

private theorem step_cmp_reg_mem (sz : Size) (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .cmp sz (.reg r) (.mem ea), len⟩ s =
      { s with
        flags := Flags.sub sz (s.getReg sz r) (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, Op.lockIllegal, Operand.isMem, hl, wellFormed2,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip]

private theorem step_setcc_reg (c : Cc) (r : GPR) (len : Nat) (s : Cpu) (h : Live s) :
    X86.step ⟨.setcc c (.reg r false), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView .b (s.regs.get r) (if c.eval s.flags then 1 else 0)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, Op.lockIllegal, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]

private theorem run_unique_of_closes {fetch : Cpu → Option Instr} :
    ∀ {s f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)},
      Run fetch s t₁ f₁ → closes 0 t₁ = true →
      (∀ x ∈ t₁, isCall x.2 = false) →
      Run fetch s t₂ f₂ → closes 0 t₂ = true →
      t₁ = t₂ ∧ f₁ = f₂
  | _, _, _, [], _, _, hc1, _, _, _ => by simp [closes] at hc1
  | _, _, _, _, [], _, _, _, _, hc2 => by simp [closes] at hc2
  | s, f₁, f₂, (p₁, i₁) :: r₁, (p₂, i₂) :: r₂, h1, hc1, hnc1, h2, hc2 => by
    cases h1 with
    | step _ fet1 rest1 =>
      cases h2 with
      | step _ fet2 rest2 =>
        rw [fet1] at fet2
        cases fet2
        have hnc : isCall i₁ = false := hnc1 (s.rip, i₁) (by simp)
        by_cases hr : isReturn i₁
        · simp only [closes, hr, ite_true, List.isEmpty_iff] at hc1 hc2
          subst hc1; subst hc2
          cases rest1; cases rest2
          exact ⟨rfl, rfl⟩
        · simp only [closes, hr, hnc, Bool.false_eq_true, ite_false] at hc1 hc2
          obtain ⟨ht, hf⟩ := run_unique_of_closes rest1 hc1
            (fun x hx => hnc1 x (List.mem_cons_of_mem _ hx)) rest2 hc2
          exact ⟨by rw [ht], hf⟩

private def i0 : Instr := ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi }), 3⟩
private def i3 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i5 : Instr := ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 104#64 }), 4⟩
private def i9 : Instr := ⟨.jcc .b 7#64, 2⟩
private def i11 : Instr := ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 112#64 }), 4⟩
private def i15 : Instr := ⟨.setcc .b (.reg .rax false), 3⟩
private def i18 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩
private def i21 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private def i23 : Instr := ⟨.ret, 1⟩

private theorem d0 : decodeAt bytes 0 = some i0 := by decide
private theorem d3 : decodeAt bytes 3 = some i3 := by decide
private theorem d5 : decodeAt bytes 5 = some i5 := by decide
private theorem d9 : decodeAt bytes 9 = some i9 := by decide
private theorem d11 : decodeAt bytes 11 = some i11 := by decide
private theorem d15 : decodeAt bytes 15 = some i15 := by decide
private theorem d18 : decodeAt bytes 18 = some i18 := by decide
private theorem d21 : decodeAt bytes 21 = some i21 := by decide
private theorem d23 : decodeAt bytes 23 = some i23 := by decide

private theorem step0_eq (base : Val) (s : Cpu) (ep : Nat)
    (hLive : Live s) (hPc : s.rip = base + 0#64) (hRsi : s.regs.get .rsi = addr ep) :
    X86.step i0 s =
      { s with regs := s.regs.set .rcx (s.mem.readSize .q (addr ep)), rip := base + 3#64 } := by
  rw [show i0 = ⟨.mov .q (.reg .rcx false) (.mem { base := some .rsi }), 3⟩ from rfl]
  rw [step_mov_reg_mem .q .rcx { base := some .rsi } hLive rfl]
  simp [Ea.addr, Ea.offset, hRsi, hPc, Value.writeView]

private theorem step_xor_eax_eq (base : Val) (off : Nat) (s : Cpu) (hLive : Live s)
    (hPc : s.rip = base + BitVec.ofNat 64 off) :
    X86.step i3 s =
      { s with
        regs := s.regs.set .rax 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := base + BitVec.ofNat 64 (off + 2) } := by
  rw [show i3 = ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩ from rfl]
  rw [step_xor_reg_reg .d .rax .rax hLive]
  simp only [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and]
  have hZ : Value.writeView .d (s.regs.get .rax) 0#64 = 0#64 := by
    simp [Value.writeView, Value.trunc]
  have hR : s.rip + BitVec.ofNat 64 2 = base + BitVec.ofNat 64 (off + 2) := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
  change { s with
      regs := s.regs.set .rax (Value.writeView .d (s.regs.get .rax) 0#64),
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
      rip := s.rip + BitVec.ofNat 64 2 } = _
  rw [hZ, hR]
  rfl

private theorem step_cmp_eq (base : Val) (off : Nat) (disp : Val) (s : Cpu) (hLive : Live s)
    (hPc : s.rip = base + BitVec.ofNat 64 off) (rcxVal rdiVal : Val)
    (hRcx : s.regs.get .rcx = rcxVal) (hRdi : s.regs.get .rdi = rdiVal) :
    X86.step ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := disp }), 4⟩ s =
      { s with
        flags := Flags.sub .q rcxVal (s.mem.readSize .q (rdiVal + disp)) s.flags,
        rip := base + BitVec.ofNat 64 (off + 4) } := by
  rw [step_cmp_reg_mem .q .rcx { base := some .rdi, disp := disp } 4 s hLive rfl]
  have hR : s.rip + BitVec.ofNat 64 4 = base + BitVec.ofNat 64 (off + 4) := by
    rw [hPc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hEa : ({ base := some .rdi, disp := disp } : Ea).addr s (s.rip + BitVec.ofNat 64 4) = rdiVal + disp := by
    simp [Ea.addr, Ea.offset, hRdi]
  have hGet : s.getReg .q .rcx = rcxVal := by
    rw [Cpu.getReg, Value.trunc, show Size.mask .q = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, hRcx]
    simp
  rw [hGet, hEa, hR]

private theorem step_mov_out_eq (base : Val) (s : Cpu) (hLive : Live s)
    (hPc : s.rip = base + 18#64) (outAddr raxVal : Val)
    (hRdx : s.regs.get .rdx = outAddr) (hRax : s.regs.get .rax = raxVal) :
    X86.step i18 s =
      { s with mem := s.mem.writeSize .q outAddr raxVal, rip := base + 21#64 } := by
  rw [show i18 = ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax false), 3⟩ from rfl]
  rw [step_mov_mem_reg .q { base := some .rdx } .rax hLive rfl]
  have hR : s.rip + BitVec.ofNat 64 3 = base + 21#64 := by
    rw [hPc, BitVec.add_assoc]; rfl
  have hEa : ({ base := some .rdx } : Ea).addr s (s.rip + BitVec.ofNat 64 3) = outAddr := by
    simp [Ea.addr, Ea.offset, hRdx]
  have hGet : s.getReg .q .rax = raxVal := by
    rw [Cpu.getReg, Value.trunc, show Size.mask .q = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes, hRax]
    simp
  rw [hEa, hGet, hR]

private theorem step_ret_eq (s : Cpu) (hLive : Live s)
    (retVal : Val) (hRead : s.readMem .q (s.regs.get .rsp) = retVal)
    (hCan : canonical retVal = true) :
    X86.step i23 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8) with rip := retVal } := by
  rw [show i23 = ⟨.ret, 1⟩ from rfl]
  rw [step_ret_taken hLive (by rw [hRead]; exact hCan), hRead]

private theorem subCF_q_eq (x y : Val) : Flags.subCF .q x y = decide (x.toNat < y.toNat) := by
  rw [Flags.subCF, Value.uval, Value.uval, Value.trunc, Value.trunc,
    show Size.mask .q = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, BitVec.and_allOnes]

private theorem addr_within_sub {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  show base ≤ (addr (base + off + j)).toNat ∧ (addr (base + off + j)).toNat < base + len
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem observe_nil (s : Cpu) : observe s [] = [] := rfl

private theorem observe_cons (s : Cpu) (i : Instr) (rest : List Instr) :
    observe s (i :: rest) = (s, i) :: observe (X86.step i s) rest := rfl

private theorem exec_summary (e : Lantern.Proofs.X86_64.Contract.Env) (m : Memory) (a : Args)
    (hEnt : spec.entry m a) (hFix : fixEnv e)
    (hAdm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hBound : e.bound = 8) :
    ∃ (trace : List (Val × Instr)) (f : Cpu),
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      (∀ x ∈ trace, isCall x.2 = false) ∧
      trace.length ≤ 9 ∧
      (f.regs.get .rax).toNat = 0 ∧
      Returned e f ∧
      (∀ p, ¬spec.writable m a p → f.mem.read p = m p) ∧
      HoldsU64 f.mem.read a.out (if activeBool m a then 1 else 0) ∧
      (∀ x ∈ observe e.cpu (trace.map Prod.snd),
        (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) ∧
      (∀ x ∈ observe e.cpu (trace.map Prod.snd),
        ∀ acc ∈ accessOf x.2 x.1, ∀ p ∈ acc.addresses,
          stack e p ∨ (if acc.write then spec.writable m a p else spec.readable m a p)) ∧
      ((u64At m a.epoch < u64At m (a.validator + 104) →
        (project e f trace).reads =
          ([addr a.epoch, addr (a.validator + 104), e.cpu.regs.get .rsp].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
        (project e f trace).writes =
          ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
        (project e f trace).calls = [] ∧
        (project e f trace).steps = 7) ∧
       (u64At m (a.validator + 104) ≤ u64At m a.epoch →
        (project e f trace).reads =
          ([addr a.epoch, addr (a.validator + 104), addr (a.validator + 112), e.cpu.regs.get .rsp].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
        (project e f trace).writes =
          ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
        (project e f trace).calls = [] ∧
        (project e f trace).steps = 9)) := by
  obtain ⟨_hVAl, hVFits, _hEAl, hEFits, _hOAl, hOFits, _hApartOV, _hApartOE⟩ := hEnt
  obtain ⟨hText, hOff, hFetch, hLoadedDef, hValid⟩ := hFix
  have ⟨hBase, hCan⟩ := hValid hAdm.valid
  have hMemLoad : ∀ k < bytes.size,
      e.cpu.mem.read (e.base + BitVec.ofNat 64 k) = bytes[k]!.toBitVec := by
    have hl := hAdm.loaded
    rw [hLoadedDef] at hl
    exact hl
  have hPc0 : e.cpu.rip = e.base + 0#64 := by
    rw [hAdm.pc, hOff]
  have hRdi : e.cpu.regs.get .rdi = addr a.validator := hAdm.argValues 0 (by simp [argsList])
  have hRsi : e.cpu.regs.get .rsi = addr a.epoch := hAdm.argValues 1 (by simp [argsList])
  have hRdx : e.cpu.regs.get .rdx = addr a.out := hAdm.argValues 2 (by simp [argsList])
  let epVal := e.cpu.mem.readSize .q (addr a.epoch)
  let actVal := e.cpu.mem.readSize .q (addr (a.validator + 104))
  let exVal := e.cpu.mem.readSize .q (addr (a.validator + 112))
  -- Step 0: mov (%rsi), %rcx
  have f0 : e.fetch e.cpu = some i0 := fetch_at e e.cpu 0 i0 hBase hFetch hMemLoad hPc0 d0 (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have s1_eq : s1 = { e.cpu with regs := e.cpu.regs.set .rcx epVal, rip := e.base + 3#64 } :=
    hs1.trans (step0_eq e.base e.cpu a.epoch hAdm.live hPc0 hRsi)
  -- Step 1: xor %eax, %eax
  have f1 : e.fetch s1 = some i3 :=
    fetch_at e s1 3 i3 hBase hFetch (by simpa [s1_eq] using hMemLoad) (by simp [s1_eq]) d3 (by decide)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = X86.step i3 s1 := ⟨_, rfl⟩
  have s2_eq : s2 = { s1 with
      regs := s1.regs.set .rax 0,
      flags := Flags.logic .d 0 (s1.oracle.bits s1.oracle.cursor) s1.flags,
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 },
      rip := e.base + 5#64 } :=
    hs2.trans (step_xor_eax_eq e.base 3 s1 (by simp [Live, s1_eq, hAdm.live]) (by simp [s1_eq]))
  -- Step 2: cmp 104(%rdi), %rcx
  have f2 : e.fetch s2 = some i5 :=
    fetch_at e s2 5 i5 hBase hFetch (by simpa [s2_eq, s1_eq] using hMemLoad) (by simp [s2_eq]) d5 (by decide)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = X86.step i5 s2 := ⟨_, rfl⟩
  have s2_rcx : s2.regs.get .rcx = epVal := by
    simp [s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rcx)]
  have s2_rdi : s2.regs.get .rdi = addr a.validator := by
    simp [s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdi), hRdi]
  have s2_mem : s2.mem = e.cpu.mem := by simp [s2_eq, s1_eq]
  have h104 : addr a.validator + 104#64 = addr (a.validator + 104) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have s3_eq : s3 = { s2 with flags := Flags.sub .q epVal actVal s2.flags, rip := e.base + 9#64 } := by
    have h := step_cmp_eq e.base 5 104#64 s2 (by simp [Live, s2_eq, s1_eq, hAdm.live])
      (by simp [s2_eq]) epVal (addr a.validator) s2_rcx s2_rdi
    rw [hs3, show i5 = ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 104#64 }), 4⟩ from rfl, h, s2_mem, h104]
  -- Step 3: jb +7
  have f3 : e.fetch s3 = some i9 :=
    fetch_at e s3 9 i9 hBase hFetch (by simpa [s3_eq, s2_eq, s1_eq] using hMemLoad) (by simp [s3_eq]) d9 (by decide)
  have hCan18 : canonical (s3.rip + 2#64 + 7#64) = true := by
    have : s3.rip + 2#64 + 7#64 = e.base + BitVec.ofNat 64 18 := by
      simp [s3_eq, BitVec.add_assoc]
    rw [this]; exact hCan 18 (by decide)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
  have hcf3 : s3.flags.cf = decide (epVal.toNat < actVal.toNat) := by
    rw [s3_eq]; simp [Flags.sub, subCF_q_eq]
  have hep_nat : epVal.toNat = u64At m a.epoch := readSize_q_toNat e.cpu.mem m hAdm.memory a.epoch
  have hact_nat : actVal.toNat = u64At m (a.validator + 104) :=
    readSize_q_toNat e.cpu.mem m hAdm.memory (a.validator + 104)
  have hex_nat : exVal.toNat = u64At m (a.validator + 112) :=
    readSize_q_toNat e.cpu.mem m hAdm.memory (a.validator + 112)
  have hBool : activeBool m a = decide (u64At m (a.validator + 104) ≤ u64At m a.epoch ∧
      u64At m a.epoch < u64At m (a.validator + 112)) := activeBool_eq m a
  have hEpochRead : ∀ j < 8, spec.readable m a (addr a.epoch + BitVec.ofNat 64 j) := fun j hj =>
    Or.inr (by simpa using addr_within_sub hEFits (off := 0) (by omega) hj)
  have hActRead : ∀ j < 8, spec.readable m a (addr (a.validator + 104) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 104) (by omega) hj)
  have hExRead : ∀ j < 8, spec.readable m a (addr (a.validator + 112) + BitVec.ofNat 64 j) := fun j hj =>
    Or.inl (addr_within_sub hVFits (off := 112) (by omega) hj)
  have hOutWrite : ∀ j < 8, spec.writable m a (addr a.out + BitVec.ofNat 64 j) := fun j hj => by
    show Within a.out 8 (addr a.out + BitVec.ofNat 64 j)
    simpa using addr_within_sub hOFits (off := 0) (by omega) hj
  have hRetRead : ∀ j < 8, stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow
    rw [hBound]
    have h1 : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
        BitVec.ofNat 64 j := by
      rw [show BitVec.ofNat 64 8 = (8 : Val) from rfl, BitVec.add_sub_cancel,
        BitVec.add_comm, BitVec.add_sub_cancel]
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj
  have hAccAddr : ∀ (w : Bool) (base : Lantern.Reference.Address),
      (∀ j < 8, stack e (base + BitVec.ofNat 64 j) ∨
        (if w then spec.writable m a (base + BitVec.ofNat 64 j) else spec.readable m a (base + BitVec.ofNat 64 j))) →
      ∀ p ∈ ({ write := w, address := base, bytes := 8 } : DataAccess).addresses,
      stack e p ∨ (if w then spec.writable m a p else spec.readable m a p) := by
    intro w base hIn p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact hIn j hj
  by_cases hLtAct : u64At m a.epoch < u64At m (a.validator + 104)
  · -- Branch 1: epoch < activation_epoch (jb taken -> offset 18, 7 steps)
    have hc4 : Cc.eval .b s3.flags = true := by
      simp [Cc.eval, hcf3, hep_nat, hact_nat, hLtAct]
    have s4_eq : s4 = { s3 with rip := e.base + 18#64 } := by
      have hl3 : Live s3 := by simp [Live, s3_eq, s2_eq, s1_eq, hAdm.live]
      rw [hs4, show i9 = ⟨.jcc .b 7#64, 2⟩ from rfl, step_jcc .b 7#64 hl3 (fun _ => hCan18)]
      simp only [hc4, ite_true]
      have hrip : s3.rip + BitVec.ofNat 64 2 + 7#64 = e.base + 18#64 := by
        simp [s3_eq, BitVec.add_assoc]
      rw [hrip]
    have f4 : e.fetch s4 = some i18 :=
      fetch_at e s4 18 i18 hBase hFetch (by simpa [s4_eq, s3_eq, s2_eq, s1_eq] using hMemLoad) (by simp [s4_eq]) d18 (by decide)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i18 s4 := ⟨_, rfl⟩
    have s4_rdx : s4.regs.get .rdx = addr a.out := by
      simp [s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdx), hRdx]
    have s4_rax : s4.regs.get .rax = 0 := by
      simp [s4_eq, s3_eq, s2_eq, Regs.get_set_same]
    have s4_mem : s4.mem = e.cpu.mem := by simp [s4_eq, s3_eq, s2_eq, s1_eq]
    have s5_eq : s5 = { s4 with mem := e.cpu.mem.writeSize .q (addr a.out) 0, rip := e.base + 21#64 } := by
      have h := step_mov_out_eq e.base s4 (by simp [Live, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live])
        (by simp [s4_eq]) (addr a.out) 0 s4_rdx s4_rax
      rw [hs5, h, s4_mem]
    have hOutWriteOk : ∀ k < bytes.size,
        (e.cpu.mem.writeSize .q (addr a.out) 0).read (e.base + BitVec.ofNat 64 k) = bytes[k]!.toBitVec := by
      intro k hk
      have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
        intro hw
        exact hAdm.dataApart (e.base + BitVec.ofNat 64 k) hw (by
          show ((e.base + BitVec.ofNat 64 k) - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), hText]
          exact hk)
      rw [Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ hOFits _ hNotW]
      exact hMemLoad k hk
    have f5 : e.fetch s5 = some i21 :=
      fetch_at e s5 21 i21 hBase hFetch (by simpa [s5_eq] using hOutWriteOk) (by simp [s5_eq]) d21 (by decide)
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i21 s5 := ⟨_, rfl⟩
    have s6_eq : s6 = { s5 with
        regs := s5.regs.set .rax 0,
        flags := Flags.logic .d 0 (s5.oracle.bits s5.oracle.cursor) s5.flags,
        oracle := { s5.oracle with cursor := s5.oracle.cursor + 1 },
        rip := e.base + 23#64 } :=
      hs6.trans (step_xor_eax_eq e.base 21 s5 (by simp [Live, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) (by simp [s5_eq]))
    have f6 : e.fetch s6 = some i23 :=
      fetch_at e s6 23 i23 hBase hFetch (by simpa [s6_eq, s5_eq] using hOutWriteOk) (by simp [s6_eq]) d23 (by decide)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i23 s6 := ⟨_, rfl⟩
    have s6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
      simp [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    have s6_mem_rsp : s6.readMem .q (s6.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [Cpu.readMem, s6_rsp, s6_eq, s5_eq]
      dsimp only
      rw [Mem.writeSize, Size.bytes]
      apply Mem.readN_congr
      intro j hj
      have hNotW : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hw
        exact (hAdm.stackApart _ (hRetRead j hj)).2.2 hw
      exact writeN_read_outside _ _ _ _ hOFits _ hNotW
    have s7_eq : s7 = { s6.setReg .q .rsp (s6.regs.get .rsp + 8) with
        rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) } :=
      hs7.trans (step_ret_eq s6 (by simp [Live, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live])
        _ s6_mem_rsp hAdm.returnCanonical)
    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i5), (s3.rip, i9), (s4.rip, i18), (s5.rip, i21), (s6.rip, i23)]
    have hObsEq : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i0), (s1, i3), (s2, i5), (s3, i9), (s4, i18), (s5, i21), (s6, i23)] := by
      change observe e.cpu [i0, i3, i5, i9, i18, i21, i23] = _
      rw [observe_cons, ← hs1, observe_cons, ← hs2, observe_cons, ← hs3, observe_cons, ← hs4,
        observe_cons, ← hs5, observe_cons, ← hs6, observe_cons, observe_nil]
    have hRun : Run e.fetch e.cpu trace s7 :=
      .step hAdm.live f0 (hs1 ▸ .step (by simp [s1_eq, hAdm.live]) f1
        (hs2 ▸ .step (by simp [s2_eq, s1_eq, hAdm.live]) f2
          (hs3 ▸ .step (by simp [s3_eq, s2_eq, s1_eq, hAdm.live]) f3
            (hs4 ▸ .step (by simp [s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f4
              (hs5 ▸ .step (by simp [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f5
                (hs6 ▸ .step (by simp [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f6 (hs7 ▸ .nil s7)))))))
    have hCloses : closes 0 trace = true := by
      simp [trace, closes, isReturn, isCall, i0, i3, i5, i9, i18, i21, i23]
    have hNoCall : ∀ x ∈ trace, isCall x.2 = false := by
      intro x hx
      simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ⟨trace, s7, hRun, hCloses, hNoCall, by simp [trace], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s7_eq, Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax),
        s6_eq, Regs.get_set_same]
    · refine ⟨by simp [s7_eq], ?_, ?_, ?_⟩
      · simp [s7_eq, Cpu.setReg, Regs.get_set_same, Value.writeView, s6_rsp]
      · intro g hg
        have hne1 : GPR.rsp ≠ g := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne2 : GPR.rax ≠ g := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne3 : GPR.rcx ≠ g := by intro h; subst h; simp [sysvCalleeSaved] at hg
        simp [s7_eq, Cpu.setReg, Regs.get_set_ne _ _ _ _ hne1,
          s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
          Regs.get_set_ne _ _ _ _ hne2, Regs.get_set_ne _ _ _ _ hne3]
      · simp [s7_eq, Cpu.setReg, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
          Flags.logic, Flags.sub, Flags.fromResult, hAdm.direction]
    · intro p hp
      have hm7 : s7.mem = e.cpu.mem.writeSize .q (addr a.out) 0 := by
        rw [s7_eq]; dsimp only [Cpu.setReg]; rw [s6_eq]; dsimp only; rw [s5_eq]
      rw [hm7, Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ hOFits _ hp]
      exact hAdm.memory p
    · have hbFalse : activeBool m a = false := by
        rw [hBool]; simp [show ¬(u64At m (a.validator + 104) ≤ u64At m a.epoch) by omega]
      rw [hbFalse]
      have hm7 : s7.mem = e.cpu.mem.writeSize .q (addr a.out) 0 := by
        rw [s7_eq]; dsimp only [Cpu.setReg]; rw [s6_eq]; dsimp only; rw [s5_eq]
      refine ⟨by decide, ?_⟩
      show readLE (fun p => s7.mem.read p) a.out 8 = 0
      rw [hm7, Mem.writeSize, Size.bytes, readLE_writeN _ _ _ hOFits]
      rfl
    · rw [hObsEq]
      intro x hx
      have hRspDiff : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hRspDiff
      · simp only [s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · rw [s6_rsp]; exact hRspDiff
    · rw [hObsEq]
      intro x hx acc hacc p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRsi,
          Size.bytes, i0, Option.getD_some, List.mem_singleton, List.append_nil] at hacc
        have hAddr : acc = ⟨false, addr a.epoch, 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
        subst hAddr
        exact hAccAddr false (addr a.epoch) (fun j hj => Or.inr (hEpochRead j hj)) p hp
      · simp [accessOf, dataAccesses, operandAccess, i3] at hacc
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, s2_rdi,
          Size.bytes, i5, Option.getD_some, List.nil_append, List.append_nil,
          List.mem_singleton] at hacc
        have hAddr : acc = ⟨false, addr (a.validator + 104), 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, h104]
        subst hAddr
        exact hAccAddr false (addr (a.validator + 104)) (fun j hj => Or.inr (hActRead j hj)) p hp
      · simp [accessOf, dataAccesses, i9] at hacc
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, s4_rdx,
          Size.bytes, i18, Option.getD_some, List.nil_append, List.mem_singleton] at hacc
        have hAddr : acc = ⟨true, addr a.out, 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
        subst hAddr
        exact hAccAddr true (addr a.out) (fun j hj => Or.inr (hOutWrite j hj)) p hp
      · simp [accessOf, dataAccesses, operandAccess, i21] at hacc
      · simp only [accessOf, dataAccesses, s6_rsp, i23, Option.getD_some, List.mem_singleton] at hacc
        subst hacc; exact hAccAddr false (e.cpu.regs.get .rsp) (fun j hj => Or.inl (hRetRead j hj)) p hp
    · refine ⟨fun _ => ?_, fun hGe => absurd hGe (by omega)⟩
      have hObsReads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
          ([addr a.epoch, addr (a.validator + 104), e.cpu.regs.get .rsp].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hObsEq]
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
          Ea.addr, Ea.offset, Cpu.segBase, hRsi, s2_rdi, h104, s4_rdx, s6_rsp,
          i0, i3, i5, i9, i18, i21, i23, DataAccess.addresses, Size.bytes]
      have hObsWrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
          ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hObsEq]
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
          Ea.addr, Ea.offset, Cpu.segBase, hRsi, s2_rdi, s4_rdx, s6_rsp,
          i0, i3, i5, i9, i18, i21, i23, DataAccess.addresses, Size.bytes]
      have hObsCalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
        rw [hObsEq]
        simp [calls, callName, i0, i3, i5, i9, i18, i21, i23]
      refine ⟨hObsReads, hObsWrites, hObsCalls, rfl⟩
  · -- Branch 2: activation_epoch ≤ epoch (jb not taken -> offset 11, 9 steps)
    have hc4 : Cc.eval .b s3.flags = false := by
      simp [Cc.eval, hcf3, hep_nat, hact_nat, hLtAct]
    have s4_eq : s4 = { s3 with rip := e.base + 11#64 } := by
      have hl3 : Live s3 := by simp [Live, s3_eq, s2_eq, s1_eq, hAdm.live]
      rw [hs4, show i9 = ⟨.jcc .b 7#64, 2⟩ from rfl, step_jcc .b 7#64 hl3 (fun h => by rw [hc4] at h; cases h)]
      simp only [hc4, Bool.false_eq_true, ite_false]
      have hrip : s3.rip + BitVec.ofNat 64 2 = e.base + 11#64 := by
        simp [s3_eq, BitVec.add_assoc]
      rw [hrip]
    -- Step 4: cmp 112(%rdi), %rcx
    have f4 : e.fetch s4 = some i11 :=
      fetch_at e s4 11 i11 hBase hFetch (by simpa [s4_eq, s3_eq, s2_eq, s1_eq] using hMemLoad) (by simp [s4_eq]) d11 (by decide)
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = X86.step i11 s4 := ⟨_, rfl⟩
    have s4_rcx : s4.regs.get .rcx = epVal := by simp [s4_eq, s3_eq, s2_rcx]
    have s4_rdi : s4.regs.get .rdi = addr a.validator := by simp [s4_eq, s3_eq, s2_rdi]
    have s4_mem : s4.mem = e.cpu.mem := by simp [s4_eq, s3_eq, s2_eq, s1_eq]
    have h112 : addr a.validator + 112#64 = addr (a.validator + 112) := by
      apply BitVec.eq_of_toNat_eq
      simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
    have s5_eq : s5 = { s4 with flags := Flags.sub .q epVal exVal s4.flags, rip := e.base + 15#64 } := by
      have h := step_cmp_eq e.base 11 112#64 s4 (by simp [Live, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live])
        (by simp [s4_eq]) epVal (addr a.validator) s4_rcx s4_rdi
      rw [hs5, show i11 = ⟨.bin .cmp .q (.reg .rcx false) (.mem { base := some .rdi, disp := 112#64 }), 4⟩ from rfl, h, s4_mem, h112]
    -- Step 5: setb %al
    have f5 : e.fetch s5 = some i15 :=
      fetch_at e s5 15 i15 hBase hFetch (by simpa [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq] using hMemLoad) (by simp [s5_eq]) d15 (by decide)
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = X86.step i15 s5 := ⟨_, rfl⟩
    let resBit : Val := if epVal.toNat < exVal.toNat then 1 else 0
    have s5_rax : s5.regs.get .rax = 0 := by simp [s5_eq, s4_eq, s3_eq, s2_eq, Regs.get_set_same]
    have hcf5 : Cc.eval .b s5.flags = decide (epVal.toNat < exVal.toNat) := by
      rw [s5_eq]; simp [Cc.eval, Flags.sub, subCF_q_eq]
    have s6_eq : s6 = { s5 with regs := s5.regs.set .rax resBit, rip := e.base + 18#64 } := by
      have hl5 : Live s5 := by simp [Live, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]
      rw [hs6, show i15 = ⟨.setcc .b (.reg .rax false), 3⟩ from rfl]
      rw [step_setcc_reg .b .rax 3 s5 hl5, s5_rax, hcf5]
      have hvw : Value.writeView .b 0 (if decide (epVal.toNat < exVal.toNat) = true then (1 : Val) else 0) = resBit := by
        by_cases h : epVal.toNat < exVal.toNat <;> simp [h, resBit, Value.writeView, Value.trunc, Size.mask]
      have hrip : s5.rip + BitVec.ofNat 64 3 = e.base + 18#64 := by
        simp [s5_eq, BitVec.add_assoc]
      rw [hvw, hrip]
    -- Step 6: mov %rax, (%rdx)
    have f6 : e.fetch s6 = some i18 :=
      fetch_at e s6 18 i18 hBase hFetch (by simpa [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq] using hMemLoad) (by simp [s6_eq]) d18 (by decide)
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = X86.step i18 s6 := ⟨_, rfl⟩
    have s6_rdx : s6.regs.get .rdx = addr a.out := by
      simp [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rdx), hRdx]
    have s6_rax : s6.regs.get .rax = resBit := by simp [s6_eq, Regs.get_set_same]
    have s6_mem : s6.mem = e.cpu.mem := by simp [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq]
    have s7_eq : s7 = { s6 with mem := e.cpu.mem.writeSize .q (addr a.out) resBit, rip := e.base + 21#64 } := by
      have h := step_mov_out_eq e.base s6 (by simp [Live, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live])
        (by simp [s6_eq]) (addr a.out) resBit s6_rdx s6_rax
      rw [hs7, h, s6_mem]
    have hOutWriteOk : ∀ k < bytes.size,
        (e.cpu.mem.writeSize .q (addr a.out) resBit).read (e.base + BitVec.ofNat 64 k) = bytes[k]!.toBitVec := by
      intro k hk
      have hNotW : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
        intro hw
        exact hAdm.dataApart (e.base + BitVec.ofNat 64 k) hw (by
          show ((e.base + BitVec.ofNat 64 k) - e.base).toNat < e.textSize
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), hText]
          exact hk)
      rw [Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ hOFits _ hNotW]
      exact hMemLoad k hk
    -- Step 7: xor %eax, %eax
    have f7 : e.fetch s7 = some i21 :=
      fetch_at e s7 21 i21 hBase hFetch (by simpa [s7_eq] using hOutWriteOk) (by simp [s7_eq]) d21 (by decide)
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = X86.step i21 s7 := ⟨_, rfl⟩
    have s8_eq : s8 = { s7 with
        regs := s7.regs.set .rax 0,
        flags := Flags.logic .d 0 (s7.oracle.bits s7.oracle.cursor) s7.flags,
        oracle := { s7.oracle with cursor := s7.oracle.cursor + 1 },
        rip := e.base + 23#64 } :=
      hs8.trans (step_xor_eax_eq e.base 21 s7 (by simp [Live, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) (by simp [s7_eq]))
    -- Step 8: ret
    have f8 : e.fetch s8 = some i23 :=
      fetch_at e s8 23 i23 hBase hFetch (by simpa [s8_eq, s7_eq] using hOutWriteOk) (by simp [s8_eq]) d23 (by decide)
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = X86.step i23 s8 := ⟨_, rfl⟩
    have s8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
      simp [s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
    have s8_mem_rsp : s8.readMem .q (s8.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [Cpu.readMem, s8_rsp, s8_eq]
      dsimp only
      rw [s7_eq]
      dsimp only
      rw [Mem.writeSize, Size.bytes]
      apply Mem.readN_congr
      intro j hj
      have hNotW : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hw
        exact (hAdm.stackApart _ (hRetRead j hj)).2.2 hw
      exact writeN_read_outside _ _ _ _ hOFits _ hNotW
    have s9_eq : s9 = { s8.setReg .q .rsp (s8.regs.get .rsp + 8) with
        rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) } :=
      hs9.trans (step_ret_eq s8 (by simp [Live, s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live])
        _ s8_mem_rsp hAdm.returnCanonical)
    let trace : List (Val × Instr) :=
      [(e.cpu.rip, i0), (s1.rip, i3), (s2.rip, i5), (s3.rip, i9),
       (s4.rip, i11), (s5.rip, i15), (s6.rip, i18), (s7.rip, i21), (s8.rip, i23)]
    have hObsEq : observe e.cpu (trace.map Prod.snd) =
        [(e.cpu, i0), (s1, i3), (s2, i5), (s3, i9), (s4, i11), (s5, i15), (s6, i18), (s7, i21), (s8, i23)] := by
      change observe e.cpu [i0, i3, i5, i9, i11, i15, i18, i21, i23] = _
      rw [observe_cons, ← hs1, observe_cons, ← hs2, observe_cons, ← hs3, observe_cons, ← hs4,
        observe_cons, ← hs5, observe_cons, ← hs6, observe_cons, ← hs7, observe_cons, ← hs8,
        observe_cons, observe_nil]
    have hRun : Run e.fetch e.cpu trace s9 :=
      .step hAdm.live f0 (hs1 ▸ .step (by simp [s1_eq, hAdm.live]) f1
        (hs2 ▸ .step (by simp [s2_eq, s1_eq, hAdm.live]) f2
          (hs3 ▸ .step (by simp [s3_eq, s2_eq, s1_eq, hAdm.live]) f3
            (hs4 ▸ .step (by simp [s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f4
              (hs5 ▸ .step (by simp [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f5
                (hs6 ▸ .step (by simp [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f6
                  (hs7 ▸ .step (by simp [s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f7
                    (hs8 ▸ .step (by simp [s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, hAdm.live]) f8 (hs9 ▸ .nil s9)))))))))
    have hCloses : closes 0 trace = true := by
      simp [trace, closes, isReturn, isCall, i0, i3, i5, i9, i11, i15, i18, i21, i23]
    have hNoCall : ∀ x ∈ trace, isCall x.2 = false := by
      intro x hx
      simp only [trace, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ⟨trace, s9, hRun, hCloses, hNoCall, by simp [trace], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s9_eq, Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax),
        s8_eq, Regs.get_set_same]
    · refine ⟨by simp [s9_eq], ?_, ?_, ?_⟩
      · simp [s9_eq, Cpu.setReg, Regs.get_set_same, Value.writeView, s8_rsp]
      · intro g hg
        have hne1 : GPR.rsp ≠ g := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne2 : GPR.rax ≠ g := by intro h; subst h; simp [sysvCalleeSaved] at hg
        have hne3 : GPR.rcx ≠ g := by intro h; subst h; simp [sysvCalleeSaved] at hg
        simp [s9_eq, Cpu.setReg, Regs.get_set_ne _ _ _ _ hne1,
          s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
          Regs.get_set_ne _ _ _ _ hne2, Regs.get_set_ne _ _ _ _ hne3]
      · simp [s9_eq, Cpu.setReg, s8_eq, s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq,
          Flags.logic, Flags.sub, Flags.fromResult, hAdm.direction]
    · intro p hp
      have hm9 : s9.mem = e.cpu.mem.writeSize .q (addr a.out) resBit := by
        rw [s9_eq]; dsimp only [Cpu.setReg]; rw [s8_eq]; dsimp only; rw [s7_eq]
      rw [hm9, Mem.writeSize, Size.bytes, writeN_read_outside _ _ _ _ hOFits _ hp]
      exact hAdm.memory p
    · have hGe : u64At m (a.validator + 104) ≤ u64At m a.epoch := by omega
      have hBoolVal : activeBool m a = decide (u64At m a.epoch < u64At m (a.validator + 112)) := by
        rw [hBool]; simp [hGe]
      have hm9 : s9.mem = e.cpu.mem.writeSize .q (addr a.out) resBit := by
        rw [s9_eq]; dsimp only [Cpu.setReg]; rw [s8_eq]; dsimp only; rw [s7_eq]
      have hResVal : resBit.toNat = (if activeBool m a then 1 else 0) := by
        rw [hBoolVal]
        by_cases h : u64At m a.epoch < u64At m (a.validator + 112)
        · have h' : epVal.toNat < exVal.toNat := by omega
          simp [resBit, h, h']
        · have h' : ¬(epVal.toNat < exVal.toNat) := by omega
          simp [resBit, h, h']
      refine ⟨by by_cases activeBool m a <;> simp_all, ?_⟩
      show readLE (fun p => s9.mem.read p) a.out 8 = (if activeBool m a then 1 else 0)
      rw [hm9, Mem.writeSize, Size.bytes, readLE_writeN _ _ _ hOFits, hResVal]
    · rw [hObsEq]
      intro x hx
      have hRspDiff : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hRspDiff
      · simp only [s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · simp only [s7_eq, s6_eq, s5_eq, s4_eq, s3_eq, s2_eq, s1_eq, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
          Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]; exact hRspDiff
      · rw [s8_rsp]; exact hRspDiff
    · rw [hObsEq]
      intro x hx acc hacc p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRsi,
          Size.bytes, i0, Option.getD_some, List.mem_singleton, List.append_nil] at hacc
        have hAddr : acc = ⟨false, addr a.epoch, 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
        subst hAddr
        exact hAccAddr false (addr a.epoch) (fun j hj => Or.inr (hEpochRead j hj)) p hp
      · simp [accessOf, dataAccesses, operandAccess, i3] at hacc
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, s2_rdi,
          Size.bytes, i5, Option.getD_some, List.nil_append, List.append_nil,
          List.mem_singleton] at hacc
        have hAddr : acc = ⟨false, addr (a.validator + 104), 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, h104]
        subst hAddr
        exact hAccAddr false (addr (a.validator + 104)) (fun j hj => Or.inr (hActRead j hj)) p hp
      · simp [accessOf, dataAccesses, i9] at hacc
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, s4_rdi,
          Size.bytes, i11, Option.getD_some, List.nil_append, List.append_nil,
          List.mem_singleton] at hacc
        have hAddr : acc = ⟨false, addr (a.validator + 112), 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, h112]
        subst hAddr
        exact hAccAddr false (addr (a.validator + 112)) (fun j hj => Or.inr (hExRead j hj)) p hp
      · simp [accessOf, dataAccesses, operandAccess, i15] at hacc
      · simp only [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, s6_rdx,
          Size.bytes, i18, Option.getD_some, List.nil_append, List.mem_singleton] at hacc
        have hAddr : acc = ⟨true, addr a.out, 8⟩ := by simp only [hacc, Bool.false_eq_true, ite_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
        subst hAddr
        exact hAccAddr true (addr a.out) (fun j hj => Or.inr (hOutWrite j hj)) p hp
      · simp [accessOf, dataAccesses, operandAccess, i21] at hacc
      · simp only [accessOf, dataAccesses, s8_rsp, i23, Option.getD_some, List.mem_singleton] at hacc
        subst hacc; exact hAccAddr false (e.cpu.regs.get .rsp) (fun j hj => Or.inl (hRetRead j hj)) p hp
    · refine ⟨fun hLt => absurd hLt hLtAct, fun _ => ?_⟩
      have hObsReads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) =
          ([addr a.epoch, addr (a.validator + 104), addr (a.validator + 112), e.cpu.regs.get .rsp].flatMap
            fun base => (List.range 8).map fun j => base + BitVec.ofNat 64 j).filter
              (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hObsEq]
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
          Ea.addr, Ea.offset, Cpu.segBase, hRsi, s2_rdi, s4_rdi, h104, h112, s6_rdx, s8_rsp,
          i0, i3, i5, i9, i11, i15, i18, i21, i23, DataAccess.addresses, Size.bytes]
      have hObsWrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
          ((List.range 8).map fun j => addr a.out + BitVec.ofNat 64 j).filter
            (fun p => !(decide (stack e p)) && !(decide (code e p))) := by
        rw [hObsEq]
        simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
          Ea.addr, Ea.offset, Cpu.segBase, hRsi, s2_rdi, s4_rdi, s6_rdx, s8_rsp,
          i0, i3, i5, i9, i11, i15, i18, i21, i23, DataAccess.addresses, Size.bytes]
      have hObsCalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
        rw [hObsEq]
        simp [calls, callName, i0, i3, i5, i9, i11, i15, i18, i21, i23]
      refine ⟨hObsReads, hObsWrites, hObsCalls, rfl⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm, hBound⟩
  change Env at e
  obtain ⟨trace, f, hRun, hCloses, hNoCall, hLen, hRax, hRet, hUnch, hOut,
    hStk, hAcc, hSum⟩ := exec_summary e m a hEnt hFix hAdm hBound
  refine ⟨⟨f, project e f trace, trace, hRun, hCloses, rfl⟩, ?_⟩
  rintro f' run' ⟨trace', hRun', hCloses', hProj'⟩
  obtain ⟨rfl, rfl⟩ := run_unique_of_closes hRun hCloses hNoCall hRun' hCloses'
  subst hProj'
  refine ⟨⟨⟨hRax, hOut⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, hRet⟩
  · intro p hp
    simp only [project, dataBytes, accessList, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hAcc' : acc ∈ (observe e.cpu (trace.map Prod.snd)).flatMap fun x => accessOf x.2 x.1 := by
      simpa using hAccMem.1
    simp only [List.mem_flatMap] at hAcc'
    rcases hAcc' with ⟨x, hx, hax⟩
    have hWrite : acc.write = true := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    have hRes := hAcc x hx acc hax p hpAcc
    rcases hRes with hS | hW
    · exact absurd hS (of_decide_eq_false hNotStk)
    · rw [hWrite] at hW; exact Or.inl hW
  · intro p hp
    simp only [project, dataBytes, accessList, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨acc, hAccMem, hpAcc⟩, hNotStk, _⟩
    have hAcc' : acc ∈ (observe e.cpu (trace.map Prod.snd)).flatMap fun x => accessOf x.2 x.1 := by
      simpa using hAccMem.1
    simp only [List.mem_flatMap] at hAcc'
    rcases hAcc' with ⟨x, hx, hax⟩
    have hWrite : acc.write = false := by
      have := hAccMem.2
      cases hw : acc.write <;> simp_all
    have hRes := hAcc x hx acc hax p hpAcc
    rcases hRes with hS | hR
    · exact absurd hS (of_decide_eq_false hNotStk)
    · rw [hWrite] at hR; exact Or.inl hR
  · intro p hnw _ _
    exact hUnch p hnw
  · intro hnz
    exact absurd hRax hnz
  · intro _; rfl
  · intro c hc
    cases Nat.lt_or_ge (u64At m a.epoch) (u64At m (a.validator + 104)) with
    | inl hLt =>
      have hC := (hSum.1 hLt).2.2.1
      change c ∈ (project e f trace).calls at hc
      rw [hC] at hc; cases hc
    | inr hGe =>
      have hC := (hSum.2 hGe).2.2.1
      change c ∈ (project e f trace).calls at hc
      rw [hC] at hc; cases hc
  · show stackUse e (observe e.cpu (trace.map Prod.snd)) ≤ 8
    unfold stackUse
    have hFold : ∀ (l : List (Cpu × Instr)) (acc : Nat),
        acc ≤ 8 → (∀ x ∈ l, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) →
        l.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc ≤ 8 := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons hd tl ih =>
        intro acc ha hl
        apply ih
        · have hhd := hl hd (by simp)
          dsimp only; rw [hhd]; omega
        · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)
    exact hFold _ 0 (by decide) hStk
  · show trace.length ≤ 9
    exact hLen

private theorem u64At_agree {m₁ m₂ : Memory} {x : Nat}
    (h : ∀ i < 8, m₁ (addr (x + i)) = m₂ (addr (x + i))) : u64At m₁ x = u64At m₂ x := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega)
  have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [u64At, readLE, byteAt, Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]

theorem publicTrace : spec.PublicTrace machine := by
  rintro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hFix₁, hAdm₁, hB₁⟩ ⟨hFix₂, hAdm₂, hB₂⟩
    hSame hAgree ⟨t₁, hRun₁, hCl₁, hPr₁⟩ ⟨t₂, hRun₂, hCl₂, hPr₂⟩
  change Env at e₁ e₂
  obtain ⟨tr₁, fn₁, hr₁, hc₁, hnc₁, _, _, _, _, _, _, _, hSum₁⟩ :=
    exec_summary e₁ m₁ a hEnt₁ hFix₁ hAdm₁ hB₁
  obtain ⟨tr₂, fn₂, hr₂, hc₂, hnc₂, _, _, _, _, _, _, _, hSum₂⟩ :=
    exec_summary e₂ m₂ a hEnt₂ hFix₂ hAdm₂ hB₂
  obtain ⟨rfl, rfl⟩ := run_unique_of_closes hr₁ hc₁ hnc₁ hRun₁ hCl₁
  obtain ⟨rfl, rfl⟩ := run_unique_of_closes hr₂ hc₂ hnc₂ hRun₂ hCl₂
  subst hPr₁; subst hPr₂
  obtain ⟨hBase, hText, _, hBound, _, hRsp, _, _hArgs⟩ := hSame
  have hEF : Fits a.epoch 8 := hEnt₁.2.2.2.1
  have hVF : Fits a.validator 128 := hEnt₁.2.1
  have hEpEq : u64At m₁ a.epoch = u64At m₂ a.epoch := by
    apply u64At_agree
    intro i hi
    apply hAgree
    · right; show Within a.epoch 8 (addr (a.epoch + i))
      simp only [Within, addr, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by unfold Fits at hEF; omega)]
      omega
    · intro h; exact h
  have hActEq : u64At m₁ (a.validator + 104) = u64At m₂ (a.validator + 104) := by
    apply u64At_agree
    intro i hi
    apply hAgree
    · left; show Within a.validator 128 (addr ((a.validator + 104) + i))
      simp only [Within, addr, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by unfold Fits at hVF; omega)]
      omega
    · intro h; exact h
  have hFilterEq : (l : List Lantern.Reference.Address) →
      l.filter (fun p => !(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      l.filter (fun p => !(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro l
    apply List.filter_congr
    intro p _
    have hs : decide (stack e₁ p) = decide (stack e₂ p) := by
      have hiff : stack e₁ p ↔ stack e₂ p := by simp [stack, stackLow, hRsp, hBound]
      cases h1 : decide (stack e₁ p) <;> cases h2 : decide (stack e₂ p)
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
  by_cases hLt : u64At m₁ a.epoch < u64At m₁ (a.validator + 104)
  · have hLt₂ : u64At m₂ a.epoch < u64At m₂ (a.validator + 104) := by omega
    obtain ⟨hrd₁, hwr₁, hcl₁, hst₁⟩ := hSum₁.1 hLt
    obtain ⟨hrd₂, hwr₂, hcl₂, hst₂⟩ := hSum₂.1 hLt₂
    rw [hrd₁, hrd₂, hwr₁, hwr₂, hcl₁, hcl₂, hst₁, hst₂, hRsp]
    exact ⟨hFilterEq _, hFilterEq _, rfl, rfl, rfl⟩
  · have hGe₁ : u64At m₁ (a.validator + 104) ≤ u64At m₁ a.epoch := by omega
    have hGe₂ : u64At m₂ (a.validator + 104) ≤ u64At m₂ a.epoch := by omega
    obtain ⟨hrd₁, hwr₁, hcl₁, hst₁⟩ := hSum₁.2 hGe₁
    obtain ⟨hrd₂, hwr₂, hcl₂, hst₂⟩ := hSum₂.2 hGe₂
    rw [hrd₁, hrd₂, hwr₁, hwr₂, hcl₁, hcl₂, hst₁, hst₂, hRsp]
    exact ⟨hFilterEq _, hFilterEq _, rfl, rfl, rfl⟩

section Witness

private def wBase : Val := 0x100000#64
private def wArgs : Args := ⟨0x200000, 0x200100, 0x200200⟩
private def wRsp : Val := 0x300008#64
private def wMem : Mem :=
  { bytes := (List.range bytes.size).map fun i => (wBase + BitVec.ofNat 64 i, bytes[i]!.toBitVec) }
private def wM : Memory := wMem.read

private def wCpu : Cpu :=
  { regs := { rdi := addr wArgs.validator, rsi := addr wArgs.epoch, rdx := addr wArgs.out, rsp := wRsp }
    rip := wBase
    mem := wMem }

private def wEnv : Lantern.Proofs.X86_64.Contract.Env where
  base := wBase
  textSize := bytes.size
  fetch := fetchFn wBase
  loaded := fun mem => ∀ i < bytes.size, mem.read (wBase + BitVec.ofNat 64 i) = bytes[i]!.toBitVec
  valid := wBase.toNat + bytes.size ≤ 2 ^ 64 ∧
    ∀ i < bytes.size, canonical (wBase + BitVec.ofNat 64 i) = true
  calleeName := fun _ => ""
  cpu := wCpu
  authority :=
    { readable := fun _ => True
      writable := fun p => Within wArgs.out 8 p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - wBase).toNat < bytes.size }
  bound := 8
  entryOffset := 0

private theorem wLoaded :
    ∀ i < bytes.size, wMem.read (wBase + BitVec.ofNat 64 i) = bytes[i]!.toBitVec := by
  intro i hi
  have hDec : ∀ j : Fin bytes.size, wMem.read (wBase + BitVec.ofNat 64 j.val) = bytes[j.val]!.toBitVec := by
    decide
  exact hDec ⟨i, hi⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wM, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wM wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨rfl, rfl, rfl, rfl, fun h => h⟩
  · refine
      { valid := ⟨by decide, by
          intro i hi
          have hDec : ∀ j : Fin bytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
          exact hDec ⟨i, hi⟩⟩
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by decide
        argValues := by
          intro i hi
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }
    · intro p hp
      have h1 : (p - 0x300008#64).toNat < 8 := by
        simpa [stack, stackLow, wEnv, wCpu, Regs.get, wRsp] using hp
      have hP1 : p = 0x300008#64 + (p - 0x300008#64) := by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hp' : 0x300008 ≤ p.toNat ∧ p.toNat < 0x300010 := by
        rw [hP1, BitVec.toNat_add, show (0x300008#64 : Val).toNat = 0x300008 by decide,
          Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        have hc1 : (p - wBase).toNat < bytes.size := hc
        have : bytes.size = 24 := by decide
        have hP2 : p = wBase + (p - wBase) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
        have hc' : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100018 := by
          rw [hP2, BitVec.toNat_add, show wBase.toNat = 0x100000 by decide,
            Nat.mod_eq_of_lt (by omega)]
          omega
        omega
      · intro hr
        rcases hr with h1 | h2
        · change Within 0x200000 128 p at h1
          simp only [Within] at h1
          omega
        · change Within 0x200100 8 p at h2
          simp only [Within] at h2
          omega
      · intro hw
        change Within 0x200200 8 p at hw
        simp only [Within] at hw
        omega
    · intro p hw hc
      change Within 0x200200 8 p at hw
      simp only [Within] at hw
      have hc1 : (p - wBase).toNat < bytes.size := hc
      have : bytes.size = 24 := by decide
      have hP2 : p = wBase + (p - wBase) := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
      have hc' : 0x100000 ≤ p.toNat ∧ p.toNat < 0x100018 := by
        rw [hP2, BitVec.toNat_add, show wBase.toNat = 0x100000 by decide,
          Nat.mod_eq_of_lt (by omega)]
        omega
      omega

end Witness

end Lantern.X86_64.lantern_is_active_validator
