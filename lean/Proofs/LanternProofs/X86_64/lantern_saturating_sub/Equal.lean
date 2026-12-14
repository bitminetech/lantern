import LanternReference.SaturatingSub
import LanternModels.X86_64.lantern_saturating_subImage
import LanternProofs.X86_64.Contract
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_saturating_sub` (`ARCHITECTURE.md` section 8).
-/
namespace Lantern.X86_64.lantern_saturating_sub

open X86
open Lantern.Reference
open Lantern.Reference.SaturatingSub
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_saturating_sub
open Lantern.Proofs.X86_64.Contract

def stepBound (_ : Memory) (_ : Args) : Nat := 7

def decodeBytes (b0 b1 b2 : BitVec 8) : Option Instr :=
  match b0.toNat, b1.toNat, b2.toNat with
  | 0x48, 0x8b, 0x07 => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
  | 0x48, 0x2b, 0x06 => some ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
  | 0x73, 0x02, _    => some ⟨.jcc .ae 2, 2⟩
  | 0x31, 0xc0, _    => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48, 0x89, 0x02 => some ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
  | 0xc3, _,    _    => some ⟨.ret, 1⟩
  | _,    _,    _    => none

def fetchMem (base : Val) (s : Cpu) : Option Instr :=
  if (s.rip - base).toNat < bytes0.size then
    decodeBytes (s.mem.read s.rip) (s.mem.read (s.rip + 1)) (s.mem.read (s.rip + 2))
  else none

def bytesLoaded (base : Val) (mem : Mem) : Prop :=
  ∀ i : Fin bytes0.size, mem.read (base + BitVec.ofNat 64 i.val) = bytes0[i].toBitVec

def fixEnv (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.base.toNat + bytes0.size ≤ 2 ^ 64 ∧
  canonical (e.base + 10) = true ∧
  e.loaded = bytesLoaded e.base ∧
  e.fetch = fetchMem e.base

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem readN_toNat_eq_readLE (mem : Mem) (m : Memory) (a n : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : a + n ≤ 2 ^ 64) (hn : n ≤ 8) :
    (mem.readN (BitVec.ofNat 64 a) n).toNat = readLE m a n := by
  induction n generalizing a with
  | zero => simp [Mem.readN, readLE]
  | succ n ih =>
    have ih' : (mem.readN (BitVec.ofNat 64 a + 1) n).toNat = readLE m (a + 1) n := by
      cases n with
      | zero => simp [Mem.readN, readLE]
      | succ k =>
        have h1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
        have hadd : BitVec.ofNat 64 a + 1 = BitVec.ofNat 64 (a + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show a + 1 < 2 ^ 64 by omega)]
        rw [hadd]
        exact ih (a + 1) h1 (by omega)
    have htail_lt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : (256 : Nat) ^ 7 = 2 ^ 56 := by decide
    have hhi_lt : (mem.readN (BitVec.ofNat 64 a + 1) n).toNat < 2 ^ 56 := by omega
    have hlo_lt : (mem.read (BitVec.ofNat 64 a)).toNat < 256 := (mem.read (BitVec.ofNat 64 a)).isLt
    have hbyte : (mem.read (BitVec.ofNat 64 a)).toNat = (byteAt m a).toNat := by
      simp [byteAt, hm (BitVec.ofNat 64 a), addr]
    unfold Mem.readN readLE
    let hi := mem.readN (BitVec.ofNat 64 a + 1) n
    let lo := (mem.read (BitVec.ofNat 64 a)).setWidth 64
    have hlo_val : lo.toNat = (mem.read (BitVec.ofNat 64 a)).toNat := by
      dsimp [lo]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlo_lt (by decide : 256 < 2 ^ 64))]
    have hshl : (hi <<< 8).toNat = hi.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi_lt (by decide)) (by decide)
    have hdisj : (hi <<< 8) &&& lo = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk : k < 8
      · have : (hi <<< 8).getLsbD k = false := by
          simp [BitVec.getLsbD_shiftLeft, hk]
        simp [this]
      · have hlo_bit : lo.getLsbD k = false := by
          change lo.toNat.testBit k = false
          rw [hlo_val]
          have hpow : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) hpow))
        simp [hlo_bit]
    have hor : (hi <<< 8 ||| lo).toNat = hi.toNat * 256 + lo.toNat := by
      have hadd_or := BitVec.add_eq_or_of_and_eq_zero (x := hi <<< 8) (y := lo) hdisj
      rw [← hadd_or, BitVec.toNat_add, hshl, hlo_val, Nat.mod_eq_of_lt]
      have : hi.toNat < 2 ^ 56 := hhi_lt
      omega
    show (hi <<< 8 ||| lo).toNat = (byteAt m a).toNat + 256 * readLE m (a + 1) n
    rw [hor, hlo_val, ih', hbyte]
    omega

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
        simp [BitVec.toNat_add]
        omega
      rwa [← heq]
    rw [ih (mem.write a (v.setWidth 8)) (a + 1) (v >>> 8) hrest, Mem.read_write_ne _ _ _ _ hp0]

private theorem addr_add_ne (a : Val) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (hne : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro h
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    have := congrArg (· - a) h
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
  have h2 := congrArg BitVec.toNat h1
  simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact hne h2

private theorem write8_read_offset (mem : Mem) (a v : Val) (i : Nat) (hi : i < 8) :
    (mem.writeN a v 8).read (a + BitVec.ofNat 64 i) =
      BitVec.ofNat 8 (v.toNat / 256 ^ i) := by
  have helper : ∀ n (m' : Mem) (b w : Val) (j : Nat), j < n → n ≤ 8 →
      (m'.writeN b w n).read (b + BitVec.ofNat 64 j) = BitVec.ofNat 8 (w.toNat / 256 ^ j) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ hj; omega
    | succ n ih =>
      intro m' b w j hj hn
      unfold Mem.writeN
      cases j with
      | zero =>
        simp only [BitVec.add_zero, Nat.pow_zero, Nat.div_one]
        rw [writeN_read_outside _ _ _ _ n (fun k hk => by
          have hne := addr_add_ne b (show 0 < 2 ^ 64 by omega) (show k + 1 < 2 ^ 64 by omega) (by omega)
          have hk1 : b + 1 + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (k + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          rw [hk1]
          simpa using hne)]
        rw [Mem.read_write_same]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      | succ j =>
        have hk1 : b + BitVec.ofNat 64 (j + 1) = (b + 1) + BitVec.ofNat 64 j := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
        rw [hk1, ih _ (b + 1) (w >>> 8) j (by omega) (by omega)]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          Nat.pow_succ']
  exact helper 8 mem a v i hi (by omega)

private theorem readLE_write8 (mem : Mem) (a : Nat) (v : Val) (ha : a + 8 ≤ 2 ^ 64) :
    readLE (mem.writeN (BitVec.ofNat 64 a) v 8).read a 8 = v.toNat := by
  have hb : ∀ i, i < 8 →
      (byteAt (mem.writeN (BitVec.ofNat 64 a) v 8).read (a + i)).toNat = (v.toNat / 256 ^ i) % 256 := by
    intro i hi
    unfold byteAt addr
    have heq : BitVec.ofNat 64 (a + i) = BitVec.ofNat 64 a + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show a + i < 2 ^ 64 by omega)]
    rw [heq, write8_read_offset _ _ _ i hi]
    simp [UInt8.toNat, BitVec.toNat_ofNat]
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega)
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h7 := hb 7 (by omega)
  have hv := v.isLt
  simp only [Nat.add_zero] at h0
  simp only [readLE, h0, h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem offset_add_val (base : Val) (i : Nat) (hi : i < bytes0.size) :
    ((base + BitVec.ofNat 64 i) - base).toNat = i := by
  have : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : bytes0.size = 16 := rfl; omega)]

private theorem add_ofNat_add (base : Val) (i j : Nat) :
    base + BitVec.ofNat 64 i + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

private theorem fetch_at_offset (base : Val) (s : Cpu) (i : Nat)
    (hloaded : bytesLoaded base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 i)
    (hi : i + 2 < bytes0.size) :
    fetchMem base s =
      decodeBytes (bytes0[i]).toBitVec (bytes0[i + 1]).toBitVec (bytes0[i + 2]).toBitVec := by
  unfold fetchMem
  rw [hrip, offset_add_val base i (by omega)]
  have hlt : i < bytes0.size := by omega
  simp only [hlt, ite_true]
  have hr0 := hloaded ⟨i, hlt⟩
  have hr1 := hloaded ⟨i + 1, by omega⟩
  have hr2 := hloaded ⟨i + 2, by omega⟩
  have ha1 : base + BitVec.ofNat 64 i + 1 = base + BitVec.ofNat 64 (i + 1) := by
    simpa using add_ofNat_add base i 1
  have ha2 : base + BitVec.ofNat 64 i + 2 = base + BitVec.ofNat 64 (i + 2) := by
    simpa using add_ofNat_add base i 2
  rw [ha1, ha2]
  change decodeBytes (s.mem.read (base + BitVec.ofNat 64 i))
    (s.mem.read (base + BitVec.ofNat 64 (i + 1)))
    (s.mem.read (base + BitVec.ofNat 64 (i + 2))) = _
  rw [hr0, hr1, hr2]
  rfl

private theorem fetch_at_ret (base : Val) (s : Cpu)
    (hloaded : bytesLoaded base s.mem)
    (hrip : s.rip = base + 15) :
    fetchMem base s = some ⟨.ret, 1⟩ := by
  unfold fetchMem
  rw [hrip, show (15 : Val) = BitVec.ofNat 64 15 from rfl, offset_add_val base 15 (by decide)]
  simp only [show 15 < bytes0.size by decide, ite_true]
  have hr0 := hloaded ⟨15, by decide⟩
  have hb15 : bytes0[15].toBitVec = 0xc3#8 := rfl
  change decodeBytes (s.mem.read (base + BitVec.ofNat 64 15)) _ _ = _
  rw [hr0]
  change decodeBytes bytes0[15].toBitVec _ _ = _
  rw [hb15]
  rfl

private theorem within_of_eq_add {a : Nat} (ha : a + 8 ≤ 2 ^ 64) {j : Nat} (hj : j < 8) :
    Within a 8 (BitVec.ofNat 64 a + BitVec.ofNat 64 j) := by
  unfold Within
  have hto : (BitVec.ofNat 64 a + BitVec.ofNat 64 j).toNat = a + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mem_write_preserves_loaded (base : Val) (mem : Mem) (a : Nat) (v : Val)
    (ha : a + 8 ≤ 2 ^ 64)
    (hloaded : bytesLoaded base mem)
    (hapart : ∀ q, Within a 8 q → ¬((q - base).toNat < bytes0.size)) :
    bytesLoaded base (mem.writeN (BitVec.ofNat 64 a) v 8) := by
  intro i
  rw [writeN_read_outside mem (BitVec.ofNat 64 a) v (base + BitVec.ofNat 64 i.val) 8 (fun j hj heq => by
    have hw : Within a 8 (base + BitVec.ofNat 64 i.val) := by
      rw [heq]; exact within_of_eq_add ha hj
    have hlt : ((base + BitVec.ofNat 64 i.val) - base).toNat < bytes0.size := by
      rw [offset_add_val base i.val i.isLt]; exact i.isLt
    exact hapart _ hw hlt)]
  exact hloaded i

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
private def i1 : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private def i2 : Instr := ⟨.jcc .ae 2, 2⟩
private def i3 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i4 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i6 : Instr := ⟨.ret, 1⟩

private theorem fetch_0 (base : Val) (s : Cpu) (hl : bytesLoaded base s.mem) (hr : s.rip = base) :
    fetchMem base s = some i0 := by
  have := fetch_at_offset base s 0 hl (by simpa using hr) (by decide)
  rw [this]; decide

private theorem fetch_3 (base : Val) (s : Cpu) (hl : bytesLoaded base s.mem)
    (hr : s.rip = base + 3) :
    fetchMem base s = some i1 := by
  have := fetch_at_offset base s 3 hl hr (by decide)
  rw [this]; decide

private theorem fetch_6 (base : Val) (s : Cpu) (hl : bytesLoaded base s.mem)
    (hr : s.rip = base + 6) :
    fetchMem base s = some i2 := by
  have := fetch_at_offset base s 6 hl hr (by decide)
  rw [this]; decide

private theorem fetch_8 (base : Val) (s : Cpu) (hl : bytesLoaded base s.mem)
    (hr : s.rip = base + 8) :
    fetchMem base s = some i3 := by
  have := fetch_at_offset base s 8 hl hr (by decide)
  rw [this]; decide

private theorem fetch_10 (base : Val) (s : Cpu) (hl : bytesLoaded base s.mem)
    (hr : s.rip = base + 10) :
    fetchMem base s = some i4 := by
  have := fetch_at_offset base s 10 hl hr (by decide)
  rw [this]; decide

private theorem fetch_13 (base : Val) (s : Cpu) (hl : bytesLoaded base s.mem)
    (hr : s.rip = base + 13) :
    fetchMem base s = some i5 := by
  have := fetch_at_offset base s 13 hl hr (by decide)
  rw [this]; decide

private theorem step_sub_reg_mem (sz : Size) (r : GPR) (ea : Ea) (len : Nat) (s : Cpu)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .sub sz (.reg r) (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView sz (s.regs.get r)
          (Flags.subResult sz (s.getReg sz r) (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len))))),
        flags := Flags.sub sz (s.getReg sz r) (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len))) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, hl, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.readMem, wellFormed2, Operand.isMem]

private theorem getReg_q (s : Cpu) (r : GPR) : s.getReg .q r = s.regs.get r := by
  change s.regs.get r &&& BitVec.allOnes 64 = s.regs.get r
  exact @BitVec.and_allOnes 64 (s.regs.get r)

private theorem step_i0 (s : Cpu) (hlive : Live s) :
    X86.step i0 s =
      { s with
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rdi)),
        rip := s.rip + 3 } := by
  have h := step_mov_reg_mem (s := s) (len := 3) .q .rax { base := some .rdi } hlive rfl
  simpa [i0, Value.writeView_q, Ea.addr, Ea.offset, Cpu.segBase] using h

private theorem step_i1 (s : Cpu) (hlive : Live s) :
    X86.step i1 s =
      { s with
        regs := s.regs.set .rax (Flags.subResult .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi))),
        flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsi)) s.flags,
        rip := s.rip + 3 } := by
  have h := step_sub_reg_mem .q .rax { base := some .rsi } 3 s hlive rfl
  simpa [i1, Value.writeView_q, getReg_q, Ea.addr, Ea.offset, Cpu.segBase] using h

private theorem step_i2 (s : Cpu) (hlive : Live s)
    (hc : (!s.flags.cf) = true → canonical (s.rip + 4) = true) :
    X86.step i2 s =
      { s with rip := if !s.flags.cf then s.rip + 4 else s.rip + 2 } := by
  have hnr : s.rip + BitVec.ofNat 64 2 + 2#64 = s.rip + 4 := by ac_rfl
  have hc' : Cc.ae.eval s.flags = true → canonical (s.rip + BitVec.ofNat 64 2 + 2#64) = true := by
    intro hce; rw [hnr]; exact hc (by simpa [Cc.eval] using hce)
  have h := step_jcc (s := s) (len := 2) .ae 2#64 hlive hc'
  simpa [i2, Cc.eval, hnr] using h

private theorem step_xor (s : Cpu) (hlive : Live s) :
    X86.step i3 s =
      { s with
        regs := s.regs.set .rax 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := s.rip + 2 } := by
  have h := step_xor_reg_reg (s := s) (len := 2) .d .rax .rax hlive
  have htrunc : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  have hwv : Value.writeView .d (s.regs.get .rax) 0 = 0 := by
    simp [Value.writeView, Value.trunc, BitVec.zero_and]
  rw [htrunc, hwv] at h
  exact h

private theorem step_i5 (s : Cpu) (hlive : Live s) :
    X86.step i5 s =
      { s with
        regs := s.regs.set .rax 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 },
        rip := s.rip + 2 } :=
  step_xor s hlive

private theorem step_i4 (s : Cpu) (hlive : Live s) :
    X86.step i4 s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rdx) (s.regs.get .rax),
        rip := s.rip + 3 } := by
  have h := step_mov_mem_reg (s := s) (len := 3) .q { base := some .rdx } .rax hlive rfl
  simpa [i4, getReg_q, Ea.addr, Ea.offset, Cpu.segBase] using h

private theorem step_i6 (s : Cpu) (hlive : Live s)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step i6 s =
      { s.setReg .q .rsp (s.regs.get .rsp + 8) with
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  have h := step_ret_taken (s := s) (len := 1) hlive hcan
  simpa [i6, Cpu.readMem] using h

private theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

private theorem regs_set_same (regs : Regs) (g : GPR) (v : Val) :
    (regs.set g v).get g = v := by
  cases g <;> simp [Regs.get, Regs.set]

private theorem regs_set_callee (regs : Regs) (r : GPR)
    (hn : r = .rax ∨ r = .rsp) (v : Val) :
    ∀ g ∈ sysvCalleeSaved, g ≠ .rsp → (regs.set r v).get g = regs.get g := by
  intro g hg hnrsp
  have hne : r ≠ g := by
    rcases hn with rfl | rfl <;> simp [sysvCalleeSaved] at hg <;> rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact regs_set_ne regs r g hne v

private def runTrace (e : Env) (m : Memory) (x : Args) : List (Val × Instr) :=
  let va := u64At m x.a
  let vb := u64At m x.b
  let base := e.base
  if vb ≤ va then
    [(base, i0), (base + 3, i1), (base + 6, i2), (base + 10, i4), (base + 13, i5), (base + 15, i6)]
  else
    [(base, i0), (base + 3, i1), (base + 6, i2), (base + 8, i3), (base + 10, i4), (base + 13, i5), (base + 15, i6)]

private theorem closes_step_non_call_ret {d : Nat} {v : Val} {i : Instr} {rest : List (Val × Instr)}
    (nr : isReturn i = false) (nc : isCall i = false) :
    closes d ((v, i) :: rest) = closes d rest := by
  simp [closes, nr, nc]

private theorem closes_ret_zero {v : Val} {rest : List (Val × Instr)} :
    closes 0 ((v, i6) :: rest) = rest.isEmpty := by
  simp [closes, isReturn, i6]

private theorem run_and_unique (e : Env) (m : Memory) (x : Args)
    (ent : spec.entry m x) (adm : machine.admissible e m x) :
    ∃ f, Run e.fetch e.cpu (runTrace e m x) f ∧
      closes 0 (runTrace e m x) = true ∧
      (∀ f' trace', Run e.fetch e.cpu trace' f' → closes 0 trace' = true →
        trace' = runTrace e m x ∧ f' = f) ∧
      f.ms = none ∧
      (f.regs.get .rax).toNat = Status.OK ∧
      f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
      (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
      f.flags.df = false ∧
      f.mem = e.cpu.mem.writeSize .q (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) := by
  rcases ent with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨⟨htext, heoff, _, hcan10, hloaded_eq, hfetch_eq⟩, hadm, hbound⟩
  have hl0 : bytesLoaded e.base e.cpu.mem := by rw [← hloaded_eq]; exact hadm.loaded
  have hrdi : e.cpu.regs.get .rdi = addr x.a := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr x.b := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr x.out := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [heoff] using hadm.pc
  have hlive0 : e.cpu.ms = none := hadm.live
  have hdf0 : e.cpu.flags.df = false := hadm.direction
  have hfetch0 : e.fetch e.cpu = some i0 := by
    rw [hfetch_eq]; exact fetch_0 e.base e.cpu hl0 hrip0
  -- Step 0: mov (%rdi), %rax
  let s1 := X86.step i0 e.cpu
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (e.cpu.mem.readSize .q (addr x.a)),
      rip := e.base + 3 } := by
    dsimp [s1]; rw [step_i0 _ hlive0, hrdi, hrip0]; rfl
  have hva : (e.cpu.mem.readSize .q (addr x.a)).toNat = u64At m x.a := by
    simpa [Mem.readSize, addr, u64At] using readN_toNat_eq_readLE e.cpu.mem m x.a 8 hadm.memory ha_fit (by decide)
  have hvb : (e.cpu.mem.readSize .q (addr x.b)).toNat = u64At m x.b := by
    simpa [Mem.readSize, addr, u64At] using readN_toNat_eq_readLE e.cpu.mem m x.b 8 hadm.memory hb_fit (by decide)
  have hs1_live : s1.ms = none := by rw [hs1]; dsimp; exact hlive0
  have hs1_rip : s1.rip = e.base + 3 := by rw [hs1]
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1]
  have hs1_rsi : s1.regs.get .rsi = addr x.b := by
    rw [hs1]; dsimp; exact (regs_set_ne _ .rax .rsi (by decide) _).trans hrsi
  have hs1_rdx : s1.regs.get .rdx = addr x.out := by
    rw [hs1]; dsimp; exact (regs_set_ne _ .rax .rdx (by decide) _).trans hrdx
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1]; dsimp; exact regs_set_ne _ .rax .rsp (by decide) _
  have hs1_cs : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hnrsp : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1]; dsimp; exact regs_set_callee e.cpu.regs .rax (Or.inl rfl) _ g hg hnrsp
  have hs1_df : s1.flags.df = false := by rw [hs1]; dsimp; exact hdf0
  have hs1_rax : s1.regs.get .rax = e.cpu.mem.readSize .q (addr x.a) := by
    rw [hs1]; dsimp; exact regs_set_same _ .rax _
  have hfetch1 : e.fetch s1 = some i1 := by
    rw [hfetch_eq]; exact fetch_3 e.base s1 (by rw [hs1_mem]; exact hl0) hs1_rip
  -- Step 1: sub (%rsi), %rax
  let s2 := X86.step i1 s1
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rax (Flags.subResult .q (s1.regs.get .rax) (s1.mem.readSize .q (addr x.b))),
      flags := Flags.sub .q (s1.regs.get .rax) (s1.mem.readSize .q (addr x.b)) s1.flags,
      rip := e.base + 6 } := by
    dsimp [s2]
    have h33 : e.base + 3 + 3 = e.base + 6 := by ac_rfl
    rw [step_i1 _ hs1_live, hs1_rsi, hs1_rip, h33]; rfl
  have hs2_live : s2.ms = none := by rw [hs2]; dsimp; exact hs1_live
  have hs2_rip : s2.rip = e.base + 6 := by rw [hs2]
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2]; dsimp; exact hs1_mem
  have hs2_rdx : s2.regs.get .rdx = addr x.out := by
    rw [hs2]; dsimp; exact (regs_set_ne _ .rax .rdx (by decide) _).trans hs1_rdx
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2]; dsimp; exact (regs_set_ne _ .rax .rsp (by decide) _).trans hs1_rsp
  have hs2_cs : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hnrsp : g ≠ .rsp := by
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs2]; dsimp; exact (regs_set_callee s1.regs .rax (Or.inl rfl) _ g hg hnrsp).trans (hs1_cs g hg)
  have hs2_df : s2.flags.df = false := by rw [hs2]; dsimp; simp [Flags.sub, Flags.fromResult, hs1_df]
  have htrunc_q : ∀ v : Val, Value.trunc .q v = v := fun v => by
    unfold Value.trunc
    rw [show Size.mask .q = BitVec.allOnes 64 from rfl]
    exact @BitVec.and_allOnes 64 v
  have hcf2 : s2.flags.cf = decide (u64At m x.a < u64At m x.b) := by
    rw [hs2]; dsimp; simp [Flags.sub, Flags.subCF, Value.uval, htrunc_q, hs1_rax, hs1_mem, hva, hvb]
  have hs2_rax : s2.regs.get .rax = e.cpu.mem.readSize .q (addr x.a) - e.cpu.mem.readSize .q (addr x.b) := by
    rw [hs2]; dsimp [Flags.subResult]; rw [htrunc_q, regs_set_same, hs1_rax, hs1_mem]
  have hfetch2 : e.fetch s2 = some i2 := by
    rw [hfetch_eq]; exact fetch_6 e.base s2 (by rw [hs2_mem]; exact hl0) hs2_rip
  -- Tail from base + 10
  have tail10 : ∀ (st : Cpu),
      st.ms = none →
      st.rip = e.base + 10 →
      st.mem = e.cpu.mem →
      st.regs.get .rdx = addr x.out →
      st.regs.get .rsp = e.cpu.regs.get .rsp →
      st.flags.df = false →
      (∀ g ∈ sysvCalleeSaved, st.regs.get g = e.cpu.regs.get g) →
      st.regs.get .rax = BitVec.ofNat 64 (u64At m x.a - u64At m x.b) →
      ∃ f, Run e.fetch st [(e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] f ∧
        closes 0 [(e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] = true ∧
        (∀ f' trace', Run e.fetch st trace' f' → closes 0 trace' = true →
          trace' = [(e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] ∧ f' = f) ∧
        f.ms = none ∧
        (f.regs.get .rax).toNat = Status.OK ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.flags.df = false ∧
        f.mem = e.cpu.mem.writeSize .q (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) := by
    intro st hst_live hst_rip hst_mem hst_rdx hst_rsp hst_df hst_cs hst_rax
    have hfetch4 : e.fetch st = some i4 := by
      rw [hfetch_eq]; exact fetch_10 e.base st (by rw [hst_mem]; exact hl0) hst_rip
    let s4 := X86.step i4 st
    have hs4 : s4 = { st with
        mem := st.mem.writeSize .q (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)),
        rip := e.base + 13 } := by
      dsimp [s4]
      have h103 : e.base + 10 + 3 = e.base + 13 := by ac_rfl
      rw [step_i4 _ hst_live, hst_rdx, hst_rax, hst_rip, h103]; rfl
    have hs4_live : s4.ms = none := by rw [hs4]; dsimp; exact hst_live
    have hs4_rip : s4.rip = e.base + 13 := by rw [hs4]
    have hs4_mem : s4.mem = e.cpu.mem.writeSize .q (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) := by
      rw [hs4]; dsimp; rw [hst_mem]
    have hapart_code : ∀ q, Within x.out 8 q → ¬((q - e.base).toNat < bytes0.size) := by
      intro q hq hqcode
      exact hadm.dataApart q hq (by unfold code; rw [htext]; exact hqcode)
    have hl4 : bytesLoaded e.base s4.mem := by
      rw [hs4_mem]
      simpa [Mem.writeSize, addr] using mem_write_preserves_loaded e.base e.cpu.mem x.out _ ho_fit hl0 hapart_code
    have hfetch5 : e.fetch s4 = some i5 := by
      rw [hfetch_eq]; exact fetch_13 e.base s4 hl4 hs4_rip
    let s5 := X86.step i5 s4
    have hs5 : s5 = { s4 with
        regs := s4.regs.set .rax 0,
        flags := Flags.logic .d 0 (s4.oracle.bits s4.oracle.cursor) s4.flags,
        oracle := { s4.oracle with cursor := s4.oracle.cursor + 1 },
        rip := e.base + 15 } := by
      dsimp [s5]
      have h132 : e.base + 13 + 2 = e.base + 15 := by ac_rfl
      rw [step_i5 _ hs4_live, hs4_rip, h132]; rfl
    have hs5_live : s5.ms = none := by rw [hs5]; dsimp; exact hs4_live
    have hs5_rip : s5.rip = e.base + 15 := by rw [hs5]
    have hs5_mem : s5.mem = s4.mem := by rw [hs5]
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs5]; dsimp; exact (regs_set_ne _ .rax .rsp (by decide) _).trans (by rw [hs4]; exact hst_rsp)
    have hs5_cs : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : GPR.rax ≠ g := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs5]; dsimp; exact (regs_set_ne _ .rax g hne _).trans (by rw [hs4]; exact hst_cs g hg)
    have hs5_df : s5.flags.df = false := by
      rw [hs5]; dsimp; simp [Flags.logic, Flags.fromResult]; rw [hs4]; exact hst_df
    have hs5_ret_mem : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs5_rsp, hs5_mem, hs4_mem]
      apply Mem.readN_congr
      intro i hi
      have hi8 : i < 8 := hi
      apply writeN_read_outside
      intro j hj heq
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) := by
        unfold stack stackLow
        rw [hbound, show spec.stackBound .x86_64 m x = 8 from rfl]
        have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
          rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
        rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hi8
      have hnotw : ¬Within x.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 i) :=
        (hadm.stackApart _ hstk).2.2
      rw [heq] at hnotw
      exact hnotw (within_of_eq_add ho_fit hj)
    have hcan_ret : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
      rw [hs5_ret_mem]; exact hadm.returnCanonical
    have hfetch6 : e.fetch s5 = some i6 := by
      rw [hfetch_eq]; exact fetch_at_ret e.base s5 (by rw [hs5_mem]; exact hl4) hs5_rip
    let s6 := X86.step i6 s5
    have hs6 : s6 = { s5.setReg .q .rsp (s5.regs.get .rsp + 8) with rip := s5.mem.readSize .q (s5.regs.get .rsp) } :=
      step_i6 s5 hs5_live hcan_ret
    have hrun : Run e.fetch st [(e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] s6 := by
      rw [← hst_rip]; apply Run.step hst_live hfetch4
      change Run e.fetch s4 [(e.base + 13, i5), (e.base + 15, i6)] s6
      rw [← hs4_rip]; apply Run.step hs4_live hfetch5
      change Run e.fetch s5 [(e.base + 15, i6)] s6
      rw [← hs5_rip]; exact Run.step hs5_live hfetch6 (Run.nil s6)
    have hcl10 : closes 0 [(e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] = true := by
      simp [closes, isReturn, isCall, i4, i5, i6]
    have huniq : ∀ f' trace', Run e.fetch st trace' f' → closes 0 trace' = true →
        trace' = [(e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] ∧ f' = s6 := by
      intro f' trace' r0 hc0
      cases r0 with
      | nil => simp [closes] at hc0
      | step _ hf4 r1 =>
        rw [hfetch4] at hf4; cases hf4
        rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
        cases r1 with
        | nil => simp [closes] at hc0
        | step _ hf5 r2 =>
          rw [hfetch5] at hf5; cases hf5
          rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
          cases r2 with
          | nil => simp [closes] at hc0
          | step _ hf6 r3 =>
            rw [hfetch6] at hf6; cases hf6
            rw [closes_ret_zero] at hc0
            cases r3 with
            | nil =>
              have hr4 : s4.rip = e.base + 13 := hs4_rip
              have hr5 : s5.rip = e.base + 15 := hs5_rip
              exact ⟨by change [(st.rip, i4), (s4.rip, i5), (s5.rip, i6)] = _; rw [hst_rip, hr4, hr5], rfl⟩
            | step => simp at hc0
    refine ⟨s6, hrun, hcl10, huniq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs6]; dsimp [Cpu.setReg]; exact hs5_live
    · rw [hs6]; dsimp [Cpu.setReg]
      rw [regs_set_ne _ .rsp .rax (by decide) _]
      rw [hs5]; dsimp; rw [regs_set_same]; rfl
    · rw [hs6]; exact hs5_ret_mem
    · rw [hs6]; dsimp [Cpu.setReg]; rw [regs_set_same, hs5_rsp]
    · intro g hg
      have hnrsp : .rsp ≠ g := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs6]; dsimp [Cpu.setReg]; exact (regs_set_ne _ .rsp g hnrsp _).trans (hs5_cs g hg)
    · rw [hs6]; dsimp [Cpu.setReg]; exact hs5_df
    · rw [hs6]; dsimp [Cpu.setReg]; exact hs5_mem.trans hs4_mem
  -- Now split on u64At m x.b ≤ u64At m x.a
  by_cases hle : u64At m x.b ≤ u64At m x.a
  · -- Branch taken: jae jumps directly to base + 10
    have hnot : decide (u64At m x.a < u64At m x.b) = false := by simp [Nat.not_lt.mpr hle]
    have hcond : (!s2.flags.cf) = true := by rw [hcf2, hnot]; rfl
    let s3 := X86.step i2 s2
    have hs3 : s3 = { s2 with rip := e.base + 10 } := by
      dsimp [s3]
      have h64 : e.base + 6 + 4 = e.base + 10 := by ac_rfl
      rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, h64]; exact hcan10), hcond, hs2_rip, h64]
      rfl
    have hdiff : s2.regs.get .rax = BitVec.ofNat 64 (u64At m x.a - u64At m x.b) := by
      rw [hs2_rax]
      apply BitVec.eq_of_toNat_eq
      have hle_bv : e.cpu.mem.readSize .q (addr x.b) ≤ e.cpu.mem.readSize .q (addr x.a) := by
        rw [BitVec.le_def, hva, hvb]; exact hle
      rw [BitVec.toNat_sub_of_le hle_bv, hva, hvb, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := u64At_lt m x.a; omega)]
    obtain ⟨f, hrun10, hc10, huniq10, flive, frax, frip, frsp, fcs, fdf, fmem⟩ :=
      tail10 s3 (by rw [hs3]; exact hs2_live) (by rw [hs3]) (by rw [hs3]; exact hs2_mem)
        (by rw [hs3]; exact hs2_rdx) (by rw [hs3]; exact hs2_rsp) (by rw [hs3]; exact hs2_df)
        (by intro g hg; rw [hs3]; exact hs2_cs g hg) (by rw [hs3]; exact hdiff)
    have htr : runTrace e m x = [(e.base, i0), (e.base + 3, i1), (e.base + 6, i2),
        (e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] := by
      unfold runTrace; simp only [hle, ↓reduceIte]
    have hrun : Run e.fetch e.cpu (runTrace e m x) f := by
      have hr : Run e.fetch e.cpu
          [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2),
           (e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] f :=
        Run.step hlive0 hfetch0 (Run.step hs1_live hfetch1 (Run.step hs2_live hfetch2 hrun10))
      rw [hrip0, hs1_rip, hs2_rip, ← htr] at hr
      exact hr
    have hcl_tr : closes 0 (runTrace e m x) = true := by
      rw [htr]; simp [closes, isReturn, isCall, i0, i1, i2, i4, i5, i6]
    refine ⟨f, hrun, hcl_tr, ?_, flive, frax, frip, frsp, fcs, fdf, fmem⟩
    intro f' trace' r0 hc0
    rw [htr]
    cases r0 with
    | nil => simp [closes] at hc0
    | step _ hf0 r1 =>
      rw [hfetch0] at hf0; cases hf0
      rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
      cases r1 with
      | nil => simp [closes] at hc0
      | step _ hf1 r2 =>
        rw [hfetch1] at hf1; cases hf1
        rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
        cases r2 with
        | nil => simp [closes] at hc0
        | step _ hf2 r3 =>
          rw [hfetch2] at hf2; cases hf2
          rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
          obtain ⟨ht, hf⟩ := huniq10 f' _ r3 hc0
          exact ⟨by change (e.cpu.rip, i0) :: (s1.rip, i1) :: (s2.rip, i2) :: _ = _; rw [hrip0, hs1_rip, hs2_rip, ht], hf⟩
  · -- Branch not taken: falls through to xor %eax, %eax at base + 8
    have hlt : u64At m x.a < u64At m x.b := by omega
    have hcond : (!s2.flags.cf) = false := by simp [hcf2, hlt]
    let s3a := X86.step i2 s2
    have hs3a : s3a = { s2 with rip := e.base + 8 } := by
      dsimp [s3a]
      have h62 : e.base + 6 + 2 = e.base + 8 := by ac_rfl
      rw [step_i2 _ hs2_live (fun hc => by simp [hcond] at hc), hcond, hs2_rip, h62]
      rfl
    have hs3a_live : s3a.ms = none := by rw [hs3a]; exact hs2_live
    have hs3a_rip : s3a.rip = e.base + 8 := by rw [hs3a]
    have hs3a_mem : s3a.mem = e.cpu.mem := by rw [hs3a]; exact hs2_mem
    have hfetch3 : e.fetch s3a = some i3 := by
      rw [hfetch_eq]; exact fetch_8 e.base s3a (by rw [hs3a_mem]; exact hl0) hs3a_rip
    let s3 := X86.step i3 s3a
    have hs3 : s3 = { s3a with
        regs := s3a.regs.set .rax 0,
        flags := Flags.logic .d 0 (s3a.oracle.bits s3a.oracle.cursor) s3a.flags,
        oracle := { s3a.oracle with cursor := s3a.oracle.cursor + 1 },
        rip := e.base + 10 } := by
      dsimp [s3]
      have h82 : e.base + 8 + 2 = e.base + 10 := by ac_rfl
      rw [step_xor _ hs3a_live, hs3a_rip, h82]; rfl
    have hs3_zero : u64At m x.a - u64At m x.b = 0 := by omega
    have hs3_live : s3.ms = none := by rw [hs3]; dsimp; exact hs3a_live
    have hs3_rip : s3.rip = e.base + 10 := by rw [hs3]
    have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3]; dsimp; exact hs3a_mem
    have hs3_rdx : s3.regs.get .rdx = addr x.out := by
      rw [hs3]; dsimp; exact (regs_set_ne _ .rax .rdx (by decide) _).trans (by rw [hs3a]; exact hs2_rdx)
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs3]; dsimp; exact (regs_set_ne _ .rax .rsp (by decide) _).trans (by rw [hs3a]; exact hs2_rsp)
    have hs3_cs : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := by
      intro g hg
      have hne : GPR.rax ≠ g := by
        simp [sysvCalleeSaved] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs3]; dsimp; exact (regs_set_ne _ .rax g hne _).trans (by rw [hs3a]; exact hs2_cs g hg)
    have hs3_df : s3.flags.df = false := by
      rw [hs3]; dsimp; simp [Flags.logic, Flags.fromResult]; rw [hs3a]; exact hs2_df
    have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (u64At m x.a - u64At m x.b) := by
      rw [hs3_zero, hs3]; dsimp; exact regs_set_same _ .rax _
    obtain ⟨f, hrun10, hc10, huniq10, flive, frax, frip, frsp, fcs, fdf, fmem⟩ :=
      tail10 s3 hs3_live hs3_rip hs3_mem hs3_rdx hs3_rsp hs3_df hs3_cs hs3_rax
    have htr : runTrace e m x = [(e.base, i0), (e.base + 3, i1), (e.base + 6, i2), (e.base + 8, i3),
        (e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] := by
      unfold runTrace; simp only [hle, ↓reduceIte]
    have hrun : Run e.fetch e.cpu (runTrace e m x) f := by
      have hr : Run e.fetch e.cpu
          [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2), (s3a.rip, i3),
           (e.base + 10, i4), (e.base + 13, i5), (e.base + 15, i6)] f :=
        Run.step hlive0 hfetch0
          (Run.step hs1_live hfetch1 (Run.step hs2_live hfetch2 (Run.step hs3a_live hfetch3 hrun10)))
      rw [hrip0, hs1_rip, hs2_rip, hs3a_rip, ← htr] at hr
      exact hr
    have hcl_tr : closes 0 (runTrace e m x) = true := by
      rw [htr]; simp [closes, isReturn, isCall, i0, i1, i2, i3, i4, i5, i6]
    refine ⟨f, hrun, hcl_tr, ?_, flive, frax, frip, frsp, fcs, fdf, fmem⟩
    intro f' trace' r0 hc0
    rw [htr]
    cases r0 with
    | nil => simp [closes] at hc0
    | step _ hf0 r1 =>
      rw [hfetch0] at hf0; cases hf0
      rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
      cases r1 with
      | nil => simp [closes] at hc0
      | step _ hf1 r2 =>
        rw [hfetch1] at hf1; cases hf1
        rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
        cases r2 with
        | nil => simp [closes] at hc0
        | step _ hf2 r3 =>
          rw [hfetch2] at hf2; cases hf2
          rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
          cases r3 with
          | nil => simp [closes] at hc0
          | step _ hf3 r4 =>
            rw [hfetch3] at hf3; cases hf3
            rw [closes_step_non_call_ret (by decide) (by decide)] at hc0
            obtain ⟨ht, hf⟩ := huniq10 f' _ r4 hc0
            have h1 : (X86.step i0 e.cpu).rip = e.base + 3 := hs1_rip
            have h2 : (X86.step i1 (X86.step i0 e.cpu)).rip = e.base + 6 := hs2_rip
            have h3 : (X86.step i2 (X86.step i1 (X86.step i0 e.cpu))).rip = e.base + 8 := hs3a_rip
            exact ⟨by rw [hrip0, h1, h2, h3, ht], hf⟩

private theorem obs_properties (e : Env) (m : Memory) (x : Args)
    (ent : spec.entry m x) (adm : machine.admissible e m x) :
    let obs := observe e.cpu ((runTrace e m x).map Prod.snd)
    dataBytes e false obs =
      ((DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩ ++
        DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    dataBytes e true obs =
      ((DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
        fun p => !(decide (stack e p)) && !(decide (code e p))) ∧
    (∀ p ∈ dataBytes e false obs, spec.readable m x p ∨ spec.writable m x p) ∧
    (∀ p ∈ dataBytes e true obs, spec.writable m x p) ∧
    calls e obs = [] ∧
    stackUse e obs = 8 ∧
    (runTrace e m x).length ≤ stepBound m x := by
  rcases ent with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨⟨htext, heoff, hbfit, hcan10, hloaded_eq, hfetch_eq⟩, hadm, hbound⟩
  have hrdi : e.cpu.regs.get .rdi = addr x.a := hadm.argValues 0 (by simp [argsList])
  have hrsi : e.cpu.regs.get .rsi = addr x.b := hadm.argValues 1 (by simp [argsList])
  have hrdx : e.cpu.regs.get .rdx = addr x.out := hadm.argValues 2 (by simp [argsList])
  have hrip0 : e.cpu.rip = e.base := by simpa [heoff] using hadm.pc
  have hlive0 : e.cpu.ms = none := hadm.live
  let s1 := X86.step i0 e.cpu
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax (e.cpu.mem.readSize .q (addr x.a)),
      rip := e.base + 3 } := by
    dsimp [s1]; rw [step_i0 _ hlive0, hrdi, hrip0]; rfl
  have hs1_live : s1.ms = none := by rw [hs1]; dsimp; exact hlive0
  have hs1_rip : s1.rip = e.base + 3 := by rw [hs1]
  have hs1_rsi : s1.regs.get .rsi = addr x.b := by
    rw [hs1]; dsimp; exact (regs_set_ne _ .rax .rsi (by decide) _).trans hrsi
  have hs1_rdx : s1.regs.get .rdx = addr x.out := by
    rw [hs1]; dsimp; exact (regs_set_ne _ .rax .rdx (by decide) _).trans hrdx
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1]; dsimp; exact regs_set_ne _ .rax .rsp (by decide) _
  let s2 := X86.step i1 s1
  have hs2 : s2 = { s1 with
      regs := s1.regs.set .rax (Flags.subResult .q (s1.regs.get .rax) (s1.mem.readSize .q (addr x.b))),
      flags := Flags.sub .q (s1.regs.get .rax) (s1.mem.readSize .q (addr x.b)) s1.flags,
      rip := e.base + 6 } := by
    dsimp [s2]
    have h33 : e.base + 3 + 3 = e.base + 6 := by ac_rfl
    rw [step_i1 _ hs1_live, hs1_rsi, hs1_rip, h33]; rfl
  have hs2_live : s2.ms = none := by rw [hs2]; dsimp; exact hs1_live
  have hs2_rip : s2.rip = e.base + 6 := by rw [hs2]
  have hs2_rdx : s2.regs.get .rdx = addr x.out := by
    rw [hs2]; dsimp; exact (regs_set_ne _ .rax .rdx (by decide) _).trans hs1_rdx
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2]; dsimp; exact (regs_set_ne _ .rax .rsp (by decide) _).trans hs1_rsp
  have hacc0 : accessOf i0 e.cpu = [⟨false, addr x.a, 8⟩] := by
    simp [accessOf, dataAccesses, i0, operandAccess, Ea.addr, Ea.offset, hrdi]
  have hacc1 : accessOf i1 s1 = [⟨false, addr x.b, 8⟩] := by
    simp [accessOf, dataAccesses, i1, operandAccess, Ea.addr, Ea.offset, hs1_rsi]
  have hacc2 : accessOf i2 s2 = [] := by simp [accessOf, dataAccesses, i2]
  have hacc_xor : ∀ st, accessOf i3 st = [] := fun st => by
    simp [accessOf, dataAccesses, i3, operandAccess]
  have hacc4 : ∀ st, st.regs.get .rdx = addr x.out → accessOf i4 st = [⟨true, addr x.out, 8⟩] := by
    intro st hrd; simp [accessOf, dataAccesses, i4, operandAccess, Ea.addr, Ea.offset, hrd]
  have hacc5 : ∀ st, accessOf i5 st = [] := fun st => by
    simp [accessOf, dataAccesses, i5, operandAccess]
  have hacc6 : ∀ st, st.regs.get .rsp = e.cpu.regs.get .rsp →
      accessOf i6 st = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    intro st hrsp; simp [accessOf, dataAccesses, i6, hrsp]
  have hstk_sp : ∀ j, j < 8 → stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack stackLow
    rw [hbound, show spec.stackBound .x86_64 m x = 8 from rfl]
    have hsub : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by
      rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, BitVec.add_sub_cancel]
    rw [hsub, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj
  have h_in_a : ∀ p ∈ DataAccess.addresses ⟨false, addr x.a, 8⟩, spec.readable m x p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_eq_add ha_fit hj)
  have h_in_b : ∀ p ∈ DataAccess.addresses ⟨false, addr x.b, 8⟩, spec.readable m x p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact Or.inr (within_of_eq_add hb_fit hj)
  have h_in_out : ∀ p ∈ DataAccess.addresses ⟨true, addr x.out, 8⟩, spec.writable m x p := by
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    exact within_of_eq_add ho_fit hj
  by_cases hle : u64At m x.b ≤ u64At m x.a
  · let s3 := X86.step i2 s2
    have hs3_live : s3.ms = none := by
      dsimp [s3]
      by_cases hc : (!s2.flags.cf) = true
      · rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, show e.base + 6 + 4 = e.base + 10 from by ac_rfl]; exact hcan10)]
        exact hs2_live
      · rw [step_i2 _ hs2_live (fun h => absurd h hc)]
        exact hs2_live
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp [s3]
      by_cases hc : (!s2.flags.cf) = true
      · rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, show e.base + 6 + 4 = e.base + 10 from by ac_rfl]; exact hcan10)]
        exact hs2_rsp
      · rw [step_i2 _ hs2_live (fun h => absurd h hc)]
        exact hs2_rsp
    have hs3_rdx : s3.regs.get .rdx = addr x.out := by
      dsimp [s3]
      by_cases hc : (!s2.flags.cf) = true
      · rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, show e.base + 6 + 4 = e.base + 10 from by ac_rfl]; exact hcan10)]
        exact hs2_rdx
      · rw [step_i2 _ hs2_live (fun h => absurd h hc)]
        exact hs2_rdx
    let s4 := X86.step i4 s3
    have hs4 : s4 = { s3 with mem := s3.mem.writeSize .q (s3.regs.get .rdx) (s3.regs.get .rax), rip := s3.rip + 3 } :=
      step_i4 s3 hs3_live
    have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4]; exact hs3_rsp
    let s5 := X86.step i5 s4
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp [s5]; rw [step_i5 _ hs4_live]; exact (regs_set_ne _ .rax .rsp (by decide) _).trans hs4_rsp
    have htrace : (runTrace e m x).map Prod.snd = [i0, i1, i2, i4, i5, i6] := by
      unfold runTrace; simp only [hle, ↓reduceIte]; rfl
    rw [htrace]
    have hr_eq : dataBytes e false (observe e.cpu [i0, i1, i2, i4, i5, i6]) =
        (DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩ ++
          DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      unfold dataBytes accessList observe
      change (((accessOf i0 e.cpu ++ (accessOf i1 s1 ++ (accessOf i2 s2 ++
        (accessOf i4 s3 ++ (accessOf i5 s4 ++ (accessOf i6 s5 ++ [])))))).filter
        (fun d : DataAccess => d.write == false)).flatMap DataAccess.addresses).filter _ = _
      rw [hacc0, hacc1, hacc2, hacc4 s3 hs3_rdx, hacc5 s4, hacc6 s5 hs5_rsp]
      simp [List.append_assoc]
    have hw_eq : dataBytes e true (observe e.cpu [i0, i1, i2, i4, i5, i6]) =
        (DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      unfold dataBytes accessList observe
      change (((accessOf i0 e.cpu ++ (accessOf i1 s1 ++ (accessOf i2 s2 ++
        (accessOf i4 s3 ++ (accessOf i5 s4 ++ (accessOf i6 s5 ++ [])))))).filter
        (fun d : DataAccess => d.write == true)).flatMap DataAccess.addresses).filter _ = _
      rw [hacc0, hacc1, hacc2, hacc4 s3 hs3_rdx, hacc5 s4, hacc6 s5 hs5_rsp]
      simp
    refine ⟨hr_eq, hw_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hr_eq] at hp
      simp only [List.mem_filter, List.mem_append, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨(hpa | hpb) | hpsp, hnostk, _⟩
      · exact Or.inl (h_in_a p hpa)
      · exact Or.inl (h_in_b p hpb)
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpsp
        rcases hpsp with ⟨j, hj, rfl⟩
        exact absurd (hstk_sp j hj) hnostk
    · intro p hp
      rw [hw_eq] at hp
      simp only [List.mem_filter] at hp
      exact h_in_out p hp.1
    · simp [calls, observe, callName, i0, i1, i2, i4, i5, i6]
    · unfold stackUse observe
      change (((((0
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat = 8
      rw [hs1_rsp, hs2_rsp, hs3_rsp, hs4_rsp, hs5_rsp]
      have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      rw [h8]; decide
    · unfold runTrace; simp only [hle, ↓reduceIte]; simp [stepBound]
  · -- Branch not taken: 7 instructions
    let s3a := X86.step i2 s2
    have hs3a_live : s3a.ms = none := by
      dsimp [s3a]
      by_cases hc : (!s2.flags.cf) = true
      · rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, show e.base + 6 + 4 = e.base + 10 from by ac_rfl]; exact hcan10)]
        exact hs2_live
      · rw [step_i2 _ hs2_live (fun h => absurd h hc)]
        exact hs2_live
    have hs3a_rsp : s3a.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp [s3a]
      by_cases hc : (!s2.flags.cf) = true
      · rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, show e.base + 6 + 4 = e.base + 10 from by ac_rfl]; exact hcan10)]
        exact hs2_rsp
      · rw [step_i2 _ hs2_live (fun h => absurd h hc)]
        exact hs2_rsp
    have hs3a_rdx : s3a.regs.get .rdx = addr x.out := by
      dsimp [s3a]
      by_cases hc : (!s2.flags.cf) = true
      · rw [step_i2 _ hs2_live (fun _ => by rw [hs2_rip, show e.base + 6 + 4 = e.base + 10 from by ac_rfl]; exact hcan10)]
        exact hs2_rdx
      · rw [step_i2 _ hs2_live (fun h => absurd h hc)]
        exact hs2_rdx
    let s3 := X86.step i3 s3a
    have hs3_live : s3.ms = none := by dsimp [s3]; rw [step_xor _ hs3a_live]; exact hs3a_live
    have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp [s3]; rw [step_xor _ hs3a_live]; exact (regs_set_ne _ .rax .rsp (by decide) _).trans hs3a_rsp
    have hs3_rdx : s3.regs.get .rdx = addr x.out := by
      dsimp [s3]; rw [step_xor _ hs3a_live]; exact (regs_set_ne _ .rax .rdx (by decide) _).trans hs3a_rdx
    let s4 := X86.step i4 s3
    have hs4 : s4 = { s3 with mem := s3.mem.writeSize .q (s3.regs.get .rdx) (s3.regs.get .rax), rip := s3.rip + 3 } :=
      step_i4 s3 hs3_live
    have hs4_live : s4.ms = none := by rw [hs4]; exact hs3_live
    have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4]; exact hs3_rsp
    let s5 := X86.step i5 s4
    have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
      dsimp [s5]; rw [step_i5 _ hs4_live]; exact (regs_set_ne _ .rax .rsp (by decide) _).trans hs4_rsp
    have htrace : (runTrace e m x).map Prod.snd = [i0, i1, i2, i3, i4, i5, i6] := by
      unfold runTrace; simp only [hle, ↓reduceIte]; rfl
    rw [htrace]
    have hr_eq : dataBytes e false (observe e.cpu [i0, i1, i2, i3, i4, i5, i6]) =
        (DataAccess.addresses ⟨false, addr x.a, 8⟩ ++ DataAccess.addresses ⟨false, addr x.b, 8⟩ ++
          DataAccess.addresses ⟨false, e.cpu.regs.get .rsp, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      unfold dataBytes accessList observe
      change (((accessOf i0 e.cpu ++ (accessOf i1 s1 ++ (accessOf i2 s2 ++ (accessOf i3 s3a ++
        (accessOf i4 s3 ++ (accessOf i5 s4 ++ (accessOf i6 s5 ++ []))))))).filter
        (fun d : DataAccess => d.write == false)).flatMap DataAccess.addresses).filter _ = _
      rw [hacc0, hacc1, hacc2, hacc_xor s3a, hacc4 s3 hs3_rdx, hacc5 s4, hacc6 s5 hs5_rsp]
      simp [List.append_assoc]
    have hw_eq : dataBytes e true (observe e.cpu [i0, i1, i2, i3, i4, i5, i6]) =
        (DataAccess.addresses ⟨true, addr x.out, 8⟩).filter
          fun p => !(decide (stack e p)) && !(decide (code e p)) := by
      unfold dataBytes accessList observe
      change (((accessOf i0 e.cpu ++ (accessOf i1 s1 ++ (accessOf i2 s2 ++ (accessOf i3 s3a ++
        (accessOf i4 s3 ++ (accessOf i5 s4 ++ (accessOf i6 s5 ++ []))))))).filter
        (fun d : DataAccess => d.write == true)).flatMap DataAccess.addresses).filter _ = _
      rw [hacc0, hacc1, hacc2, hacc_xor s3a, hacc4 s3 hs3_rdx, hacc5 s4, hacc6 s5 hs5_rsp]
      simp
    refine ⟨hr_eq, hw_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [hr_eq] at hp
      simp only [List.mem_filter, List.mem_append, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp
      rcases hp with ⟨(hpa | hpb) | hpsp, hnostk, _⟩
      · exact Or.inl (h_in_a p hpa)
      · exact Or.inl (h_in_b p hpb)
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hpsp
        rcases hpsp with ⟨j, hj, rfl⟩
        exact absurd (hstk_sp j hj) hnostk
    · intro p hp
      rw [hw_eq] at hp
      simp only [List.mem_filter] at hp
      exact h_in_out p hp.1
    · simp [calls, observe, callName, i0, i1, i2, i3, i4, i5, i6]
    · unfold stackUse observe
      change ((((((0
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s3a.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat)
        |> fun acc => max acc (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat = 8
      rw [hs1_rsp, hs2_rsp, hs3a_rsp, hs3_rsp, hs4_rsp, hs5_rsp]
      have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide
      rw [h8]; decide
    · unfold runTrace; simp only [hle, ↓reduceIte]; simp [stepBound]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m x ent adm
  obtain ⟨f, hrun, hcloses, huniq, _, hrax, hrip, hrsp, hcs, hdf, hmem⟩ :=
    run_and_unique e m x ent adm
  have hobs := obs_properties e m x ent adm
  rcases ent with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  rcases adm with ⟨_, hadm, _⟩
  refine ⟨⟨f, project e f (runTrace e m x), ⟨runTrace e m x, hrun, hcloses, rfl⟩⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨h_tr, h_f⟩ := huniq f' tr' hr' hc'
  subst h_tr; subst h_f; subst hproj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrip, hrsp, hcs, hdf⟩
  · refine ⟨hrax, ?_⟩
    rw [saturatingSub_u64At]
    dsimp [project]
    rw [hmem]
    have hmem_eq : e.cpu.mem.writeSize .q (addr x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) =
        e.cpu.mem.writeN (BitVec.ofNat 64 x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) 8 := rfl
    rw [hmem_eq]
    have hwr := readLE_write8 e.cpu.mem x.out (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) ho_fit
    change readLE (e.cpu.mem.writeN (BitVec.ofNat 64 x.out) (BitVec.ofNat 64 (u64At m x.a - u64At m x.b)) 8).read x.out 8 = _
    rw [hwr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := u64At_lt m x.a; omega)]
  · intro p hp
    dsimp [project] at hp
    exact Or.inl (hobs.2.2.2.1 p hp)
  · intro p hp
    dsimp [project] at hp
    rcases hobs.2.2.1 p hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · intro p hnw _ _
    dsimp [project]
    rw [hmem, ← hadm.memory p]
    apply writeN_read_outside
    intro j hj heq
    apply hnw
    rw [heq]; exact within_of_eq_add ho_fit hj
  · intro hne; exact absurd hrax hne
  · intro hne; exact absurd hrax hne
  · intro c hc; simp [project, hobs.2.2.2.2.1] at hc
  · dsimp [project]
    rw [hobs.2.2.2.2.2.1, show spec.stackBound .x86_64 m x = 8 from rfl]; exact Nat.le_refl 8
  · dsimp [project]
    exact hobs.2.2.2.2.2.2
  · rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ x f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ hpub hagree ex₁ ex₂
  let e₁' : Env := e₁
  let e₂' : Env := e₂
  obtain ⟨f₁', _, _, huniq₁, _⟩ := run_and_unique e₁' m₁ x ent₁ adm₁
  obtain ⟨f₂', _, _, huniq₂, _⟩ := run_and_unique e₂' m₂ x ent₂ adm₂
  rcases ex₁ with ⟨tr₁, hr₁, hc₁, rfl⟩
  rcases ex₂ with ⟨tr₂, hr₂, hc₂, rfl⟩
  obtain ⟨rfl, _⟩ := huniq₁ f₁ tr₁ hr₁ hc₁
  obtain ⟨rfl, _⟩ := huniq₂ f₂ tr₂ hr₂ hc₂
  have hobs₁ := obs_properties e₁' m₁ x ent₁ adm₁
  have hobs₂ := obs_properties e₂' m₂ x ent₂ adm₂
  rcases ent₁ with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  unfold Fits at ha_fit hb_fit
  rcases hpub with ⟨hbase, htext, _, hbound, _, hrsp_eq, _, _⟩
  have hstk_eq : ∀ p, decide (stack e₁' p) = decide (stack e₂' p) := by
    intro p
    exact decide_eq_decide.mpr (by simp [stack, stackLow, hrsp_eq, hbound, e₁', e₂'])
  have hcode_eq : ∀ p, decide (code e₁' p) = decide (code e₂' p) := by
    intro p
    exact decide_eq_decide.mpr (by simp [code, hbase, htext, e₁', e₂'])
  have heq_a : u64At m₁ x.a = u64At m₂ x.a := by
    apply u64At_of_sameBytes
    intro i hi
    have hw : Within x.a 8 (addr (x.a + i)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hagree (addr (x.a + i)) (Or.inl hw) (by simp [spec])
  have heq_b : u64At m₁ x.b = u64At m₂ x.b := by
    apply u64At_of_sameBytes
    intro i hi
    have hw : Within x.b 8 (addr (x.b + i)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact hagree (addr (x.b + i)) (Or.inr hw) (by simp [spec])
  have hpred_eq : (fun p => !(decide (stack e₁' p)) && !(decide (code e₁' p))) =
      (fun p => !(decide (stack e₂' p)) && !(decide (code e₂' p))) := by
    funext p; rw [hstk_eq p, hcode_eq p]
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · dsimp [project]
    rw [hobs₁.1, hobs₂.1, hrsp_eq, hpred_eq]
  · dsimp [project]
    rw [hobs₁.2.1, hobs₂.2.1, hpred_eq]
  · dsimp [project]
    rw [hobs₁.2.2.2.2.1, hobs₂.2.2.2.2.1]
  · dsimp [project]
    simp only [runTrace, heq_a, heq_b]
    by_cases hc : u64At m₂ x.b ≤ u64At m₂ x.a <;> simp [hc]

private def nvX : Args := ⟨0x2000, 0x2010, 0x2020⟩
private def nvBase : Val := 0x1000
private def nvSp : Val := 0x3008
private def nvMem : Mem :=
  { bytes := (List.range bytes0.size).map fun i => (nvBase + BitVec.ofNat 64 i, bytes0[i]!.toBitVec) }
private def nvRegs : Regs :=
  (((({} : Regs).set .rsp nvSp).set .rdi (addr nvX.a)).set .rsi (addr nvX.b)).set .rdx (addr nvX.out)
private def nvCpu : Cpu := { regs := nvRegs, rip := nvBase, flags := {}, mem := nvMem, ms := none }
private def nvEnv : Env := {
  base := nvBase
  textSize := bytes0.size
  fetch := fetchMem nvBase
  loaded := bytesLoaded nvBase
  valid := True
  calleeName := fun _ => ""
  cpu := nvCpu
  authority := ⟨fun _ => True, fun _ => True, fun _ => True⟩
  bound := 8
  entryOffset := 0
}

theorem nonVacuity : ∃ e m x, spec.entry m x ∧ machine.admissible e m x := by
  refine ⟨nvEnv, nvMem.read, nvX, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by unfold Fits nvX; decide, by unfold Fits nvX; decide, by unfold Fits nvX; decide⟩
  · refine ⟨⟨rfl, rfl, by decide, by decide, rfl, rfl⟩, ?_, rfl⟩
    refine ⟨trivial, ?_, rfl, rfl, fun _ => rfl, by decide, by decide, ?_,
      rfl, by decide, by decide, by decide, ?_, ?_, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ => ⟨trivial, trivial⟩, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
    · intro i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
      | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl
      | n + 16 => have : bytes0.size = 16 := rfl; omega
    · intro i hi
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => simp [argsList] at hi; omega
    · intro p hp
      have hp' : (p - 0x3008#64).toNat < 8 := by
        change (p - (nvSp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hp
        have hsp : nvSp + 8 - BitVec.ofNat 64 8 = 0x3008#64 := by decide
        rwa [hsp] at hp
      have hp_nat : 0x3008 ≤ p.toNat ∧ p.toNat < 0x3010 := by
        rw [BitVec.toNat_sub, show (0x3008#64).toNat = 0x3008 from rfl] at hp'
        have plt := p.isLt
        omega
      refine ⟨?_, ?_, ?_⟩
      · unfold code; intro hc
        have hc' : (p - 0x1000#64).toNat < 16 := hc
        rw [BitVec.toNat_sub, show (0x1000#64).toNat = 0x1000 from rfl] at hc'
        have plt := p.isLt
        omega
      · intro hr
        rcases hr with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> dsimp [nvX] at lo hi <;> omega
      · intro ⟨lo, hi⟩
        dsimp [nvX] at lo hi; omega
    · intro p ⟨lo, hi⟩
      unfold code
      rw [show nvEnv.base = 0x1000#64 from rfl, show nvEnv.textSize = 16 from rfl]
      rw [BitVec.toNat_sub, show (0x1000#64).toNat = 0x1000 from rfl]
      dsimp [nvX] at lo hi
      have plt := p.isLt
      omega

end Lantern.X86_64.lantern_saturating_sub
