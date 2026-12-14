import LanternReference.GetCommitteeIndices
import LanternModels.X86_64.lantern_get_committee_indicesImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_get_committee_indices` (`fork` object, 56 bytes, presets
`mainnet` and `minimal`, forks `electra`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.Proofs.X86_64.lantern_get_committee_indices

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_get_committee_indices
open Lantern.Reference
open Lantern.Reference.GetCommitteeIndices
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.GetCommitteeIndices.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.GetCommitteeIndices.argsList a

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 56 := by
  cases p <;> decide

private def i0  : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 8#64 }) (.imm 24#64), 8⟩
private def i1  : Instr := ⟨.lea .q .rdx { base := some .rsi, disp := 24#64 }, 4⟩
private def i2  : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
private def i3 (p : Preset) : Instr :=
  ⟨.bin .cmp .q (.reg .rcx) (.imm (BitVec.ofNat 64 (maxCommitteesPerSlot p))), 4⟩
private def i4  : Instr := ⟨.jcc .ae 0x12#64, 2⟩
private def i5  : Instr := ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩
private def i6  : Instr := ⟨.jcc .ae 0x07#64, 2⟩
private def i7  : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩
private def i8  : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 8#64), 4⟩
private def i9  : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
private def i10 : Instr := ⟨.jmp (.rel 0xffffffffffffffe8#64), 2⟩
private def i11 : Instr := ⟨.lea .q .rax { base := some .rsi, disp := 24#64 }, 4⟩
private def i12 : Instr := ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩
private def i13 : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩
private def i14 : Instr := ⟨.mov .q (.mem { base := some .rsi, disp := 16#64 }) (.reg .rdx), 4⟩
private def i15 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i16 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  if off = 0 then some i0
  else if off = 8 then some i1
  else if off = 12 then some i2
  else if off = 14 then some (i3 p)
  else if off = 18 then some i4
  else if off = 20 then some i5
  else if off = 24 then some i6
  else if off = 26 then some i7
  else if off = 29 then some i8
  else if off = 33 then some i9
  else if off = 36 then some i10
  else if off = 38 then some i11
  else if off = 42 then some i12
  else if off = 45 then some i13
  else if off = 49 then some i14
  else if off = 53 then some i15
  else if off = 55 then some i16
  else none

def HasImage (e : Env) (p : Preset) : Prop :=
  e.textSize = (presetBytes p).size ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList (fun _ => True)
  { base with
    admissible := fun e m a =>
      HasImage e a.preset ∧
      (∀ j < committeeBitsBytes a.preset, canonical (addr (a.committeeBits + j)) = true) ∧
      Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m ∧
      e.bound = spec.stackBound .x86_64 m a }

/-- Worst-case step count: 3 prologue + 8 * N loop + 2 exit + 6 epilogue. -/
def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  11 + 8 * maxCommitteesPerSlot a.preset

/-! ### Step Lemmas -/

private theorem ea_base_disp (s : Cpu) (r : GPR) (d nr : Val) :
    Ea.addr { base := some r, disp := d } s nr = s.regs.get r + d := by
  simp [Ea.addr, Ea.offset]

private theorem ea_offset_base_disp (s : Cpu) (r : GPR) (d nr : Val) :
    Ea.offset { base := some r, disp := d } s nr = s.regs.get r + d := by
  simp [Ea.offset]

private theorem ea_base (s : Cpu) (r : GPR) (nr : Val) :
    Ea.addr { base := some r } s nr = s.regs.get r := by
  simp [Ea.addr, Ea.offset]

private theorem and_mask_q (x : Val) : x &&& Size.q.mask = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem step_mov_mem_imm_q {s : Cpu} {len : Nat} (ea : Ea) (v : Val)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.mov .q (.mem ea) (.imm v), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len)) v
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    Cpu.writeMem, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable, Value.trunc, and_mask_q]

private theorem step_add_reg_imm_q {s : Cpu} {len : Nat} (r : GPR) (v : Val) (h : Live s) :
    X86.step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set r (s.regs.get r + v)
        flags := Flags.add .q (s.regs.get r) v s.flags
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    Cpu.getReg, Value.trunc, Value.writeView, Flags.addResult, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    and_mask_q]

private theorem readSize_b_getLsbD (mem : Mem) (p : Val) (k : Nat) (hk : k < 8) :
    (mem.readSize .b p).getLsbD k = (mem.read p).getLsbD k := by
  have hk64 : k < 64 := by omega
  simp [Mem.readSize, Size.bytes, Mem.readN, hk, hk64]

private theorem step_ret_q {s : Cpu} (h : Live s)
    (hcan : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step ⟨.ret, 1⟩ s =
      { s with
        regs := s.regs.set .rsp (s.regs.get .rsp + 8)
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hcan)]
  simp [Cpu.setReg, Cpu.readMem, Value.writeView]

/-! ### Bit / Arithmetic / Memory Helpers -/

private theorem readLE_writeSize_q_same (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    readLE (fun p => (mem.writeSize .q (addr a) v).read p) a 8 = v.toNat := by
  have h := readLE_writeN mem a 8 v hfit (by omega)
  simpa [Mem.writeSize, Value.uval, uval_q, addr, Nat.mod_eq_of_lt v.isLt] using h

private theorem readLE_eq_of_agree (m1 m2 : Lantern.Reference.Memory) (a : Nat) :
    ∀ w, (∀ k < w, m1 (addr (a + k)) = m2 (addr (a + k))) →
      readLE m1 a w = readLE m2 a w
  | 0, _ => rfl
  | w + 1, h => by
    unfold readLE
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hb : byteAt m1 a = byteAt m2 a := by simp only [byteAt, h0]
    have hrest := readLE_eq_of_agree m1 m2 (a + 1) w (fun k hk => by
      have h1 := h (k + 1) (by omega)
      rwa [show a + (k + 1) = (a + 1) + k by omega] at h1)
    rw [hb, hrest]

private theorem readN_eq_of_agree (m1 m2 : Mem) (a : Val) :
    ∀ n off,
      (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) = m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n
  | 0, _, _ => by simp [Mem.readN]
  | n + 1, off, h => by
    have ih := readN_eq_of_agree m1 m2 a n (off + 1) (fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show off + (j + 1) = (off + 1) + j by omega] at h1)
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hadd : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
      bv_omega
    unfold Mem.readN
    rw [h0, hadd, ih]

private theorem readSize_q_eq_of_agree (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have h1 := readN_eq_of_agree m1 m2 a 8 0 (fun j hj => by simpa using h j hj)
  simpa [Mem.readSize] using h1

private theorem sshiftRight3_small (idx : Nat) (hidx : idx < 64) :
    (Value.sext .q (BitVec.ofNat 64 idx)).sshiftRight 3 = BitVec.ofNat 64 (idx / 8) := by
  have hmsb : (BitVec.ofNat 64 idx).msb = false := by
    simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    omega
  have hvmsb : Value.msb .q (BitVec.ofNat 64 idx) = false := by
    simp [Value.msb, Size.signBit, BitVec.getElem_eq_testBit_toNat,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.testBit_lt_two_pow (by omega : idx < 2 ^ 63)]
  have hsext : Value.sext .q (BitVec.ofNat 64 idx) = BitVec.ofNat 64 idx := by
    simp [Value.sext, hvmsb]
  rw [hsext]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  simp [hmsb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx / 8 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]

private theorem xor_d_self_eq_zero (r : GPR) (s : Cpu) :
    Value.writeView .d (s.regs.get r) (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r)) = 0#64 := by
  simp [Value.writeView, Value.trunc]

private theorem sub_q_offset (base len : Nat) (_hlen : 8 * len < 2 ^ 64) :
    BitVec.ofNat 64 (base + 8 * len) - BitVec.ofNat 64 base = BitVec.ofNat 64 (8 * len) := by
  bv_omega

private theorem maxCommittees_le_64 (p : Preset) : maxCommitteesPerSlot p ≤ 64 := by
  rw [maxCommitteesPerSlot_eq]; cases p <;> decide

private theorem idx_div_8_lt (p : Preset) (idx : Nat) (h : idx < maxCommitteesPerSlot p) :
    idx / 8 < committeeBitsBytes p := by
  cases hpr : p <;> simp [maxCommitteesPerSlot_eq, committeeBitsBytes_eq, hpr] at h ⊢ <;> omega

private theorem cmp_q_cf_iff (idx n : Nat) (hidx : idx < 2 ^ 64) (hn : n < 2 ^ 64) (f : Flags) :
    (Flags.sub .q (BitVec.ofNat 64 idx) (BitVec.ofNat 64 n) f).cf = decide (idx < n) := by
  simp only [Flags.sub, Flags.subCF, uval_q, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hidx, Nat.mod_eq_of_lt hn]

private theorem undefBit_ms (s : Cpu) : s.undefBit.2.ms = s.ms := rfl

private theorem undefBit_regs (s : Cpu) : s.undefBit.2.regs = s.regs := rfl

private theorem undefBit_mem (s : Cpu) : s.undefBit.2.mem = s.mem := rfl

private theorem bytesLoaded_writeSize_q {bytes : ByteArray} {base : Val} {mem : Mem}
    {a : Nat} {v : Val}
    (hload : bytesLoaded bytes base mem)
    (hdisj : ∀ p, Within a 8 p → ¬(p - base).toNat < bytes.size)
    (hfit : Fits a 8) :
    bytesLoaded bytes base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ?_⟩
  refine ⟨(hload.2 k).1, ?_⟩
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    have hcd := hdisj _ hw
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)] at hcd
    exact hcd k.isLt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact (hload.2 k).2

private theorem bytesLoaded_of_mem_eq {bytes : ByteArray} {base : Val} {m1 m2 : Mem}
    (hload : bytesLoaded bytes base m1)
    (hagree : ∀ p, (p - base).toNat < bytes.size → m2.read p = m1.read p) :
    bytesLoaded bytes base m2 := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hk : ((base + BitVec.ofNat 64 k.val) - base).toNat < bytes.size := by
    have hfit := hload.1
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    exact k.isLt
  rw [hagree _ hk]
  exact (hload.2 k).2

private theorem stack_slot_of_add {e : Env} (hbound : e.bound = 8)
    (_hfirs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    {k : Nat} (hk : k < 8) :
    stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
  unfold stack stackLow
  rw [hbound]
  have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 k - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
      BitVec.ofNat 64 k := by
    have h8 : (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = e.cpu.regs.get .rsp := by
      change (e.cpu.regs.get .rsp + 8#64 - 8#64) = e.cpu.regs.get .rsp
      exact BitVec.add_sub_cancel _ _
    rw [h8, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

private theorem readSize_q_writeSize_q_rsp (mem : Mem) (e : Env) (m : Lantern.Reference.Memory)
    (a : Args) (b : Nat) (v : Val)
    (hfit : Fits b 8)
    (hbound : e.bound = 8)
    (hfirs : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstackApart : ∀ p, stack e p → ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hsub : ∀ p, Within b 8 p → spec.writable m a p) :
    (mem.writeSize .q (addr b) v).readSize .q (e.cpu.regs.get .rsp) = mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply readSize_q_eq_of_agree
  intro j hj
  have hnw : ¬Within b 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro hw
    exact (hstackApart _ (stack_slot_of_add hbound hfirs hj)).2.2 (hsub _ hw)
  exact writeSize_q_unchanged mem b v hfit _ hnw

private theorem observe_append_instrs (s : Cpu) (l1 l2 : List Instr) :
    observe s (l1 ++ l2) = observe s l1 ++ observe (l1.foldl (fun st i => X86.step i st) s) l2 := by
  induction l1 generalizing s with
  | nil => simp [observe]
  | cons i l1 ih => simp only [List.cons_append, observe, List.foldl_cons]; rw [ih]

/-! ### Trace & Access Invariants -/

private def loopInstrs (p : Preset) (m : Lantern.Reference.Memory) (cb : Nat) :
    Nat → Nat → List Instr
  | _, 0 => [i3 p, i4]
  | idx, rem + 1 =>
    let rest := loopInstrs p m cb (idx + 1) rem
    if bitAt m cb idx then [i3 p, i4, i5, i6, i7, i8, i9, i10] ++ rest
    else [i3 p, i4, i5, i6, i9, i10] ++ rest

private def fullInstrs (p : Preset) (m : Lantern.Reference.Memory) (cb : Nat) : List Instr :=
  [i0, i1, i2] ++ loopInstrs p m cb 0 (maxCommitteesPerSlot p) ++ [i11, i12, i13, i14, i15, i16]

private def loopAccesses (a : Args) (m : Lantern.Reference.Memory) :
    Nat → Nat → Nat → List DataAccess
  | _, 0, _ => []
  | idx, rem + 1, cursor =>
    let rd : DataAccess := ⟨false, addr (a.committeeBits + idx / 8), 1⟩
    if bitAt m a.committeeBits idx then
      rd :: ⟨true, addr (a.out + 24 + 8 * cursor), 8⟩ :: loopAccesses a m (idx + 1) rem (cursor + 1)
    else
      rd :: loopAccesses a m (idx + 1) rem cursor

private def fullAccesses (a : Args) (m : Lantern.Reference.Memory) (rsp0 : Val) : List DataAccess :=
  [⟨true, addr (a.out + 8), 8⟩] ++
  loopAccesses a m 0 (maxCommitteesPerSlot a.preset) 0 ++
  [⟨true, addr (a.out + 16), 8⟩, ⟨false, rsp0, 8⟩]

private theorem loopInstrs_length_le (p : Preset) (m : Lantern.Reference.Memory) (cb idx rem : Nat) :
    (loopInstrs p m cb idx rem).length ≤ 2 + 8 * rem := by
  induction rem generalizing idx with
  | zero => simp [loopInstrs]
  | succ rem ih =>
    simp only [loopInstrs]
    have h := ih (idx + 1)
    by_cases hb : bitAt m cb idx <;> simp [hb] <;> omega

private theorem fullInstrs_length_le (p : Preset) (m : Lantern.Reference.Memory) (cb : Nat) :
    (fullInstrs p m cb).length ≤ 11 + 8 * maxCommitteesPerSlot p := by
  simp only [fullInstrs, List.length_append]
  have h := loopInstrs_length_le p m cb 0 (maxCommitteesPerSlot p)
  simp only [List.length_cons, List.length_nil] at *
  omega

private theorem loopInstrs_no_call_ret (p : Preset) (m : Lantern.Reference.Memory) (cb idx rem : Nat) :
    ∀ x ∈ loopInstrs p m cb idx rem, isReturn x = false ∧ isCall x = false := by
  induction rem generalizing idx with
  | zero =>
    intro x hx
    simp only [loopInstrs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [isReturn, isCall, i3, i4]
  | succ rem ih =>
    intro x hx
    simp only [loopInstrs] at hx
    split at hx <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    · rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hrest
      · simp [isReturn, isCall, i3]
      · simp [isReturn, isCall, i4]
      · simp [isReturn, isCall, i5]
      · simp [isReturn, isCall, i6]
      · simp [isReturn, isCall, i7]
      · simp [isReturn, isCall, i8]
      · simp [isReturn, isCall, i9]
      · simp [isReturn, isCall, i10]
      · exact ih (idx + 1) x hrest
    · rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl) | hrest
      · simp [isReturn, isCall, i3]
      · simp [isReturn, isCall, i4]
      · simp [isReturn, isCall, i5]
      · simp [isReturn, isCall, i6]
      · simp [isReturn, isCall, i9]
      · simp [isReturn, isCall, i10]
      · exact ih (idx + 1) x hrest

private theorem loopAccesses_writes_subset (a : Args) (m : Lantern.Reference.Memory) :
    ∀ idx rem cursor acc,
      idx + rem ≤ maxCommitteesPerSlot a.preset →
      cursor ≤ idx →
      Fits a.out (outMinBytes a.preset) →
      acc ∈ loopAccesses a m idx rem cursor → acc.write = true →
      ∀ p ∈ DataAccess.addresses acc, spec.writable m a p := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro cursor acc _ _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro cursor acc hsum hcur hout_fit ha hw p hp
    simp only [loopAccesses] at ha
    by_cases hb : bitAt m a.committeeBits idx
    · simp only [hb, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | rfl | hrest
      · simp at hw
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]
        unfold Within addr
        unfold Fits at hout_fit
        have hlt1 : a.out + 24 + 8 * cursor < 2 ^ 64 := by
          cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hsum hout_fit ⊢ <;> omega
        have hlt2 : a.out + 24 + 8 * cursor + j < 2 ^ 64 := by
          cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hsum hout_fit ⊢ <;> omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt hlt2]
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hsum hout_fit ⊢ <;> omega
      · exact ih (idx + 1) (cursor + 1) acc (by omega) (by omega) hout_fit hrest hw p hp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp at hw
      · exact ih (idx + 1) cursor acc (by omega) (by omega) hout_fit hrest hw p hp

private theorem loopAccesses_reads_subset (a : Args) (m : Lantern.Reference.Memory) :
    ∀ idx rem cursor acc,
      idx + rem ≤ maxCommitteesPerSlot a.preset →
      Fits a.committeeBits (committeeBitsBytes a.preset) →
      acc ∈ loopAccesses a m idx rem cursor → acc.write = false →
      ∀ p ∈ DataAccess.addresses acc, spec.readable m a p := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro cursor acc _ _ ha; simp [loopAccesses] at ha
  | succ rem ih =>
    intro cursor acc hsum hcb_fit ha hw p hp
    simp only [loopAccesses] at ha
    have hdiv : idx / 8 < committeeBitsBytes a.preset := idx_div_8_lt a.preset idx (by omega)
    by_cases hb : bitAt m a.committeeBits idx
    · simp only [hb, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]
        unfold Within addr
        have hlt : a.committeeBits + idx / 8 < 2 ^ 64 := by unfold Fits at hcb_fit; omega
        rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · simp at hw
      · exact ih (idx + 1) (cursor + 1) acc (by omega) hcb_fit hrest hw p hp
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | hrest
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by omega
        subst hj0
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]
        unfold Within addr
        have hlt : a.committeeBits + idx / 8 < 2 ^ 64 := by unfold Fits at hcb_fit; omega
        rw [BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      · exact ih (idx + 1) cursor acc (by omega) hcb_fit hrest hw p hp

private theorem loopAccesses_eq_of_bits_eq (a : Args) (m1 m2 : Lantern.Reference.Memory) :
    ∀ idx rem cursor,
      idx + rem ≤ maxCommitteesPerSlot a.preset →
      (∀ i < maxCommitteesPerSlot a.preset, bitAt m1 a.committeeBits i = bitAt m2 a.committeeBits i) →
      loopAccesses a m1 idx rem cursor = loopAccesses a m2 idx rem cursor := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro cursor hsum hbits
    have hidx : bitAt m1 a.committeeBits idx = bitAt m2 a.committeeBits idx := hbits idx (by omega)
    simp only [loopAccesses, hidx]
    split
    · rw [ih (idx + 1) (cursor + 1) (by omega) hbits]
    · rw [ih (idx + 1) cursor (by omega) hbits]

private theorem eval_loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (htext : e.textSize = (presetBytes a.preset).size)
    (hfetch : e.fetch = fetchAt (presetBytes a.preset) (instrAt a.preset) e.base)
    (hcan_cb : ∀ j < committeeBitsBytes a.preset, canonical (addr (a.committeeBits + j)) = true)
    (hentry : spec.entry m a)
    (hdataApart : ∀ p, spec.writable m a p → ¬code e p)
    (hstackApart : ∀ p, stack e p → ¬code e p ∧ ¬spec.readable m a p ∧ ¬spec.writable m a p)
    (hbound : e.bound = 8)
    (hfirs_rsp : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64) :
    ∀ (rem idx cursor : Nat) (s : Cpu),
      idx + rem = maxCommitteesPerSlot a.preset →
      cursor ≤ idx →
      s.ms = none →
      s.flags.df = false →
      s.rip = e.base + 14#64 →
      s.regs.get .rdi = addr a.committeeBits →
      s.regs.get .rsi = addr a.out →
      s.regs.get .rcx = BitVec.ofNat 64 idx →
      s.regs.get .rdx = addr (a.out + 24 + 8 * cursor) →
      s.regs.get .rsp = e.cpu.regs.get .rsp →
      bytesLoaded (presetBytes a.preset) e.base s.mem →
      (∀ j < committeeBitsBytes a.preset, s.mem.read (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j))) →
      s.mem.readSize .q (s.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) →
      ∃ f tr,
        Run e.fetch s tr f ∧
        tr.map Prod.snd = loopInstrs a.preset m a.committeeBits idx rem ∧
        f.ms = none ∧
        f.flags.df = false ∧
        f.rip = e.base + 38#64 ∧
        f.regs.get .rsi = addr a.out ∧
        f.regs.get .rdx = addr (a.out + 24 + 8 * (cursor + (collectIndices m a.committeeBits idx rem).length)) ∧
        f.regs.get .rsp = s.regs.get .rsp ∧
        (∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
          f.regs.get r = s.regs.get r) ∧
        f.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) ∧
        (∀ i : Fin (collectIndices m a.committeeBits idx rem).length,
          u64At (fun p => f.mem.read p) (a.out + 24 + 8 * (cursor + i.val)) =
            (collectIndices m a.committeeBits idx rem)[i]) ∧
        (∀ p, ¬Within (a.out + 24 + 8 * cursor) (8 * (collectIndices m a.committeeBits idx rem).length) p →
          f.mem.read p = s.mem.read p) ∧
        accessList (observe s (tr.map Prod.snd)) = loopAccesses a m idx rem cursor ∧
        (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  intro rem
  induction rem with
  | zero =>
    intro idx cursor s hsum hcur hms hdf hrip hrdi hrsi hrcx hrdx hrsp hload hcb hret
    have hidx_eq : idx = maxCommitteesPerSlot a.preset := by omega
    have hmax_le := maxCommittees_le_64 a.preset
    have hidx_lt : idx < 2 ^ 64 := by omega
    have hmax_lt : maxCommitteesPerSlot a.preset < 2 ^ 64 := by omega
    have hsz : (presetBytes a.preset).size = 56 := presetBytes_size a.preset
    have hf3 : e.fetch s = some (i3 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 14 (i3 a.preset)
        hload hrip (by simp [instrAt]) (by cases a.preset <;> decide)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (i3 a.preset) s := ⟨_, rfl⟩
    have hs1_eq : s1 = { s with
        flags := Flags.sub .q (s.getReg .q .rcx) (Value.trunc .q (BitVec.ofNat 64 (maxCommitteesPerSlot a.preset))) s.flags
        rip := s.rip + 4#64 } := by
      rw [hs1_raw]
      exact step_cmp_reg_imm .q .rcx _ hms
    have hs1_rip : s1.rip = e.base + 18#64 := by
      rw [hs1_eq]; dsimp only; rw [hrip, BitVec.add_assoc]; rfl
    have hs1_cf : s1.flags.cf = false := by
      rw [hs1_eq]; dsimp only
      rw [getReg_q, hrcx, trunc_q, cmp_q_cf_iff idx (maxCommitteesPerSlot a.preset) hidx_lt hmax_lt]
      simp [hidx_eq]
    have hs1_ms : s1.ms = none := by rw [hs1_eq]; exact hms
    have hs1_mem : s1.mem = s.mem := by rw [hs1_eq]
    have hs1_regs : s1.regs = s.regs := by rw [hs1_eq]
    have hs1_df : s1.flags.df = false := by rw [hs1_eq]; exact hdf
    have hf4 : e.fetch s1 = some i4 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 18 i4
        (by rw [hs1_mem]; exact hload) hs1_rip (by simp [instrAt]) (by rw [hsz]; decide)
    have hcan38 : canonical (s1.rip + BitVec.ofNat 64 2 + 0x12#64) = true := by
      have h38 : s1.rip + BitVec.ofNat 64 2 + 0x12#64 = e.base + BitVec.ofNat 64 38 := by
        rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [h38]; exact bytesLoaded_canonical_at hload 38 (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = { s1 with rip := s1.rip + 2#64 + 0x12#64 } := by
      rw [hs2_raw]
      change X86.step ⟨.jcc .ae 0x12#64, 2⟩ s1 = _
      rw [step_jcc .ae 0x12#64 hs1_ms (fun _ => hcan38)]
      simp [Cc.eval, hs1_cf]
    have hs2_rip : s2.rip = e.base + 38#64 := by
      rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
    refine ⟨s2, [(s.rip, i3 a.preset), (s1.rip, i4)], ?_, ?_, ?_, ?_, hs2_rip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact .step hms hf3 (hs1_raw ▸ .step hs1_ms hf4 (hs2_raw ▸ .nil s2))
    · simp [loopInstrs]
    · rw [hs2_eq]; exact hs1_ms
    · rw [hs2_eq]; exact hs1_df
    · rw [hs2_eq, hs1_regs]; exact hrsi
    · rw [hs2_eq, hs1_regs, hrdx]; simp [collectIndices]
    · rw [hs2_eq, hs1_regs]
    · intro r _; rw [hs2_eq, hs1_regs]
    · rw [hs2_eq, hs1_mem]
    · intro i; simp [collectIndices] at i; exact i.elim0
    · intro p _; rw [hs2_eq, hs1_mem]
    · simp only [List.map_cons, List.map_nil]
      rw [show observe s [i3 a.preset, i4] = [(s, i3 a.preset), (s1, i4)] from by simp [observe, hs1_raw]]
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses, i3, i4,
        Option.getD_some, List.append_nil, loopAccesses]
      rfl
    · intro x hx
      simp only [List.map_cons, List.map_nil] at hx
      rw [show observe s [i3 a.preset, i4] = [(s, i3 a.preset), (s1, i4)] from by simp [observe, hs1_raw]] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact hs1_regs ▸ rfl
  | succ rem ih =>
    intro idx cursor s hsum hcur hms hdf hrip hrdi hrsi hrcx hrdx hrsp hload hcb hret
    have hmax_le := maxCommittees_le_64 a.preset
    have hidx_lt_max : idx < maxCommitteesPerSlot a.preset := by omega
    have hcur_lt_max : cursor < maxCommitteesPerSlot a.preset := by omega
    have hidx_lt64 : idx < 64 := by omega
    have hidx_lt : idx < 2 ^ 64 := by omega
    have hmax_lt : maxCommitteesPerSlot a.preset < 2 ^ 64 := by omega
    have hsz : (presetBytes a.preset).size = 56 := presetBytes_size a.preset
    have hent_unfolded : a.out % 8 = 0 ∧ Fits a.committeeBits (committeeBitsBytes a.preset) ∧
        Fits a.out (outMinBytes a.preset) ∧
        Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset) := hentry
    obtain ⟨hout_al, hcb_fit, hout_fit, hapart⟩ := hent_unfolded
    -- Step 1: off 14, cmp $N, %rcx
    have hf3 : e.fetch s = some (i3 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s 14 (i3 a.preset)
        hload hrip (by simp [instrAt]) (by cases a.preset <;> decide)
    obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (i3 a.preset) s := ⟨_, rfl⟩
    have hs1_eq : s1 = { s with
        flags := Flags.sub .q (s.getReg .q .rcx) (Value.trunc .q (BitVec.ofNat 64 (maxCommitteesPerSlot a.preset))) s.flags
        rip := s.rip + 4#64 } := by
      rw [hs1_raw]; exact step_cmp_reg_imm .q .rcx _ hms
    have hs1_rip : s1.rip = e.base + 18#64 := by
      rw [hs1_eq]; dsimp only; rw [hrip, BitVec.add_assoc]; rfl
    have hs1_cf : s1.flags.cf = true := by
      rw [hs1_eq]; dsimp only
      rw [getReg_q, hrcx, trunc_q, cmp_q_cf_iff idx (maxCommitteesPerSlot a.preset) hidx_lt hmax_lt]
      simp [hidx_lt_max]
    have hs1_ms : s1.ms = none := by rw [hs1_eq]; exact hms
    have hs1_mem : s1.mem = s.mem := by rw [hs1_eq]
    have hs1_regs : s1.regs = s.regs := by rw [hs1_eq]
    have hs1_df : s1.flags.df = false := by rw [hs1_eq]; exact hdf
    -- Step 2: off 18, jae 0x12 (NOT taken -> 20)
    have hf4 : e.fetch s1 = some i4 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 18 i4
        (by rw [hs1_mem]; exact hload) hs1_rip (by simp [instrAt]) (by rw [hsz]; decide)
    obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
    have hs2_eq : s2 = { s1 with rip := s1.rip + 2#64 } := by
      rw [hs2_raw]; change X86.step ⟨.jcc .ae 0x12#64, 2⟩ s1 = _
      rw [step_jcc .ae 0x12#64 hs1_ms (fun h => by simp [Cc.eval, hs1_cf] at h)]
      simp [Cc.eval, hs1_cf]
    have hs2_rip : s2.rip = e.base + 20#64 := by
      rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
    have hs2_ms : s2.ms = none := by rw [hs2_eq]; exact hs1_ms
    have hs2_mem : s2.mem = s.mem := by rw [hs2_eq, hs1_mem]
    have hs2_regs : s2.regs = s.regs := by rw [hs2_eq, hs1_regs]
    have hs2_df : s2.flags.df = false := by rw [hs2_eq]; exact hs1_df
    -- Step 3: off 20, bt %rcx, (%rdi)
    have hf5 : e.fetch s2 = some i5 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 20 i5
        (by rw [hs2_mem]; exact hload) hs2_rip (by simp [instrAt]) (by rw [hsz]; decide)
    have hdiv_lt : idx / 8 < committeeBitsBytes a.preset := idx_div_8_lt a.preset idx hidx_lt_max
    have hba2 : bitStringByte s2 .q { base := some .rdi } .rcx false (s2.rip + 4#64) =
        addr (a.committeeBits + idx / 8) := by
      unfold bitStringByte Ea.addr Ea.offset
      simp only [getReg_q, hs2_regs, hrdi, hrcx, sshiftRight3_small idx hidx_lt64]
      simp [addr, ← BitVec.ofNat_add]
    have hcan_ba2 : canonical (bitStringByte s2 .q { base := some .rdi } .rcx false (s2.rip + 4#64)) = true := by
      rw [hba2]; exact hcan_cb (idx / 8) hdiv_lt
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i5 s2 := ⟨_, rfl⟩
    have hs3_step := step_bt_mem_reg .q { base := some .rdi } .rcx false hs2_ms rfl hcan_ba2
    have hs3_cf : s3.flags.cf = bitAt m a.committeeBits idx := by
      rw [hs3_raw]
      change (X86.step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩ s2).flags.cf = _
      rw [hs3_step]; dsimp only
      rw [hba2, readSize_b_getLsbD s2.mem _ _ (Nat.mod_lt _ (by omega))]
      rw [hs2_mem, hcb (idx / 8) hdiv_lt, getReg_q, hs2_regs, hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt]
      rfl
    have hs3_rip : s3.rip = e.base + 24#64 := by
      rw [hs3_raw]
      change (X86.step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩ s2).rip = _
      rw [hs3_step]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
    have hs3_ms : s3.ms = none := by
      rw [hs3_raw]
      change (X86.step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩ s2).ms = none
      rw [hs3_step]; exact hs2_ms
    have hs3_mem : s3.mem = s.mem := by
      rw [hs3_raw]
      change (X86.step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩ s2).mem = s.mem
      rw [hs3_step]; exact hs2_mem
    have hs3_regs : s3.regs = s.regs := by
      rw [hs3_raw]
      change (X86.step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩ s2).regs = s.regs
      rw [hs3_step]; exact hs2_regs
    have hs3_df : s3.flags.df = false := by
      rw [hs3_raw]
      change (X86.step ⟨.bit .bt .q (.mem { base := some .rdi }) (.reg .rcx false), 4⟩ s2).flags.df = false
      rw [hs3_step]; exact hs2_df
    -- Step 4: off 24, jnc 0x07 (target 33)
    have hf6 : e.fetch s3 = some i6 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 24 i6
        (by rw [hs3_mem]; exact hload) hs3_rip (by simp [instrAt]) (by rw [hsz]; decide)
    have hcan33 : canonical (s3.rip + BitVec.ofNat 64 2 + 0x07#64) = true := by
      have h33 : s3.rip + BitVec.ofNat 64 2 + 0x07#64 = e.base + BitVec.ofNat 64 33 := by
        rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [h33]; exact bytesLoaded_canonical_at hload 33 (by rw [hsz]; decide)
    have hcan14 : ∀ st : Cpu, st.rip = e.base + 36#64 →
        canonical (st.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe8#64) = true := by
      intro st hst
      have h14 : st.rip + BitVec.ofNat 64 2 + 0xffffffffffffffe8#64 = e.base + BitVec.ofNat 64 14 := by
        rw [hst, BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [h14]; exact bytesLoaded_canonical_at hload 14 (by rw [hsz]; decide)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i6 s3 := ⟨_, rfl⟩
    by_cases hbit : bitAt m a.committeeBits idx = true
    · -- Bit IS set: jnc NOT taken -> off 26 (i7), off 29 (i8), off 33 (i9), off 36 (i10)
      have hs3_cf_t : s3.flags.cf = true := by rw [hs3_cf, hbit]
      have hs4_eq : s4 = { s3 with rip := s3.rip + 2#64 } := by
        rw [hs4_raw]; change X86.step ⟨.jcc .ae 0x07#64, 2⟩ s3 = _
        rw [step_jcc .ae 0x07#64 hs3_ms (fun h => by simp [Cc.eval, hs3_cf_t] at h)]
        simp [Cc.eval, hs3_cf_t]
      have hs4_rip : s4.rip = e.base + 26#64 := by
        rw [hs4_eq]; dsimp only; rw [hs3_rip, BitVec.add_assoc]; rfl
      have hs4_ms : s4.ms = none := by rw [hs4_eq]; exact hs3_ms
      have hs4_mem : s4.mem = s.mem := by rw [hs4_eq, hs3_mem]
      have hs4_regs : s4.regs = s.regs := by rw [hs4_eq, hs3_regs]
      have hs4_df : s4.flags.df = false := by rw [hs4_eq]; exact hs3_df
      -- Step 5: off 26, movq %rcx, (%rdx)
      have hf7 : e.fetch s4 = some i7 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 26 i7
          (by rw [hs4_mem]; exact hload) hs4_rip (by simp [instrAt]) (by rw [hsz]; decide)
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i7 s4 := ⟨_, rfl⟩
      have hs5_eq : s5 = { s4 with
          mem := s4.mem.writeSize .q (addr (a.out + 24 + 8 * cursor)) (BitVec.ofNat 64 idx)
          rip := s4.rip + 3#64 } := by
        rw [hs5_raw]; change X86.step ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩ s4 = _
        rw [step_mov_mem_reg .q { base := some .rdx } .rcx hs4_ms rfl]
        rw [ea_base s4 .rdx (s4.rip + 3#64), getReg_q, hs4_regs, hrdx, hrcx]
      have hs5_rip : s5.rip = e.base + 29#64 := by
        rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
      have hs5_ms : s5.ms = none := by rw [hs5_eq]; exact hs4_ms
      have hs5_regs : s5.regs = s.regs := by rw [hs5_eq, hs4_regs]
      have hs5_df : s5.flags.df = false := by rw [hs5_eq]; exact hs4_df
      have hfit_slot : Fits (a.out + 24 + 8 * cursor) 8 := by
        unfold Fits at hout_fit ⊢
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hout_fit hcur_lt_max ⊢ <;> omega
      have hslot_within : ∀ p, Within (a.out + 24 + 8 * cursor) 8 p → spec.writable m a p := by
        intro p hp
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]
        unfold Within at hp ⊢
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hout_fit hcur_lt_max ⊢ <;> omega
      have hload5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by
        rw [hs5_eq]; dsimp only; rw [hs4_mem]
        exact bytesLoaded_writeSize_q hload (fun p hp => by
          have hcd := hdataApart p (hslot_within p hp); unfold code at hcd; rw [htext] at hcd; exact hcd) hfit_slot
      have hcb5 : ∀ j < committeeBitsBytes a.preset,
          s5.mem.read (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j)) := by
        intro j hj
        rw [hs5_eq]; dsimp only; rw [hs4_mem]
        have hnw : ¬Within (a.out + 24 + 8 * cursor) 8 (addr (a.committeeBits + j)) := by
          intro hw
          have hwr := hslot_within _ hw
          dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable] at hwr
          unfold Within at hwr
          unfold Fits at hcb_fit hout_fit
          have haddr : (addr (a.committeeBits + j)).toNat = a.committeeBits + j := by
            unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [haddr] at hwr
          rcases hapart with hlt | hlt <;> omega
        rw [writeSize_q_unchanged s.mem (a.out + 24 + 8 * cursor) (BitVec.ofNat 64 idx) hfit_slot _ hnw]
        exact hcb j hj
      have hret5 : s5.mem.readSize .q (s5.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        have hret_s : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
          rwa [hrsp] at hret
        rw [hs5_eq]; dsimp only; rw [hs4_regs, hs4_mem, hrsp]
        exact (readSize_q_writeSize_q_rsp s.mem e m a (a.out + 24 + 8 * cursor) (BitVec.ofNat 64 idx)
          hfit_slot hbound hfirs_rsp hstackApart hslot_within).trans hret_s
      -- Step 6: off 29, add $8, %rdx
      have hf8 : e.fetch s5 = some i8 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 29 i8
          hload5 hs5_rip (by simp [instrAt]) (by rw [hsz]; decide)
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i8 s5 := ⟨_, rfl⟩
      have hs6_eq : s6 = { s5 with
          regs := s5.regs.set .rdx (s5.regs.get .rdx + 8#64)
          flags := Flags.add .q (s5.regs.get .rdx) 8#64 s5.flags
          rip := s5.rip + 4#64 } := by
        rw [hs6_raw]; change X86.step ⟨.bin .add .q (.reg .rdx) (.imm 8#64), 4⟩ s5 = _
        exact step_add_reg_imm_q .rdx 8#64 hs5_ms
      have hs6_rip : s6.rip = e.base + 33#64 := by
        rw [hs6_eq]; dsimp only; rw [hs5_rip, BitVec.add_assoc]; rfl
      have hs6_ms : s6.ms = none := by rw [hs6_eq]; exact hs5_ms
      have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq]
      have hs6_df : s6.flags.df = false := by rw [hs6_eq]; exact hs5_df
      -- Step 7: off 33, inc %rcx
      have hf9 : e.fetch s6 = some i9 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 33 i9
          (by rw [hs6_mem]; exact hload5) hs6_rip (by simp [instrAt]) (by rw [hsz]; decide)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i9 s6 := ⟨_, rfl⟩
      have hs7_eq : s7 = { s6 with
          regs := s6.regs.set .rcx (Value.writeView .q (s6.regs.get .rcx)
            (Flags.addResult .q (s6.getReg .q .rcx) 1))
          flags := Flags.inc .q (s6.getReg .q .rcx) s6.flags
          rip := s6.rip + 3#64 } := by
        rw [hs7_raw]; change X86.step ⟨.un .inc .q (.reg .rcx), 3⟩ s6 = _
        exact step_inc_reg .q .rcx hs6_ms
      have hs7_rip : s7.rip = e.base + 36#64 := by
        rw [hs7_eq]; dsimp only; rw [hs6_rip, BitVec.add_assoc]; rfl
      have hs7_ms : s7.ms = none := by rw [hs7_eq]; exact hs6_ms
      have hs7_mem : s7.mem = s5.mem := by rw [hs7_eq, hs6_mem]
      have hs7_df : s7.flags.df = false := by rw [hs7_eq]; exact hs6_df
      -- Step 8: off 36, jmp 14
      have hf10 : e.fetch s7 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 36 i10
          (by rw [hs7_mem]; exact hload5) hs7_rip (by simp [instrAt]) (by rw [hsz]; decide)
      obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i10 s7 := ⟨_, rfl⟩
      have hs8_eq : s8 = { s7 with rip := s7.rip + 2#64 + 0xffffffffffffffe8#64 } := by
        rw [hs8_raw]; change X86.step ⟨.jmp (.rel 0xffffffffffffffe8#64), 2⟩ s7 = _
        exact step_jmp_rel 0xffffffffffffffe8#64 hs7_ms (hcan14 s7 hs7_rip)
      have hs8_rip : s8.rip = e.base + 14#64 := by
        rw [hs8_eq]; dsimp only; rw [hs7_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hs8_ms : s8.ms = none := by rw [hs8_eq]; exact hs7_ms
      have hs8_mem : s8.mem = s5.mem := by rw [hs8_eq, hs7_mem]
      have hs8_df : s8.flags.df = false := by rw [hs8_eq]; exact hs7_df
      have hs8_rdi : s8.regs.get .rdi = addr a.committeeBits := by
        rw [hs8_eq, hs7_eq, hs6_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rdi (by decide), regs_set_ne _ .rdx .rdi (by decide), hs5_regs, hrdi]
      have hs8_rsi : s8.regs.get .rsi = addr a.out := by
        rw [hs8_eq, hs7_eq, hs6_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rsi (by decide), regs_set_ne _ .rdx .rsi (by decide), hs5_regs, hrsi]
      have hs8_rcx : s8.regs.get .rcx = BitVec.ofNat 64 (idx + 1) := by
        rw [hs8_eq, hs7_eq]; dsimp only
        rw [regs_set_same, getReg_q, hs6_eq]; dsimp only
        rw [regs_set_ne _ .rdx .rcx (by decide), hs5_regs, hrcx]
        simp [Flags.addResult, Value.trunc, Value.writeView, and_mask_q, ← BitVec.ofNat_add]
      have hs8_rdx : s8.regs.get .rdx = addr (a.out + 24 + 8 * (cursor + 1)) := by
        rw [hs8_eq, hs7_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rdx (by decide), hs6_eq]; dsimp only
        rw [regs_set_same, hs5_regs, hrdx]
        unfold addr
        rw [← BitVec.ofNat_add]
        congr 1
      have hs5_rsp : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5_regs]
      have hs8_rsp : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs8_eq, hs7_eq, hs6_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rsp (by decide), regs_set_ne _ .rdx .rsp (by decide), hs5_rsp, hrsp]
      have hs8_saved : ∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
          s8.regs.get r = s.regs.get r := by
        intro r hr
        rw [hs8_eq, hs7_eq, hs6_eq]; dsimp only
        have hnc : GPR.rcx ≠ r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hnd : GPR.rdx ≠ r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [regs_set_ne _ .rcx r hnc, regs_set_ne _ .rdx r hnd, hs5_regs]
      obtain ⟨f, tr_tail, hrun_tail, hmap_tail, hf_ms, hf_df, hf_rip, hf_rsi, hf_rdx, hf_rsp,
        hf_saved, hf_ret, hf_entries, hf_out, hacc_tail, hrsp_tail⟩ :=
        ih (idx + 1) (cursor + 1) s8 (by omega) (by omega) hs8_ms hs8_df hs8_rip
          hs8_rdi hs8_rsi hs8_rcx hs8_rdx hs8_rsp
          (by rw [hs8_mem]; exact hload5)
          (by intro j hj; rw [hs8_mem]; exact hcb5 j hj)
          (by rw [hs8_mem, show s8.regs.get .rsp = s5.regs.get .rsp from hs8_rsp.trans (hrsp.symm.trans hs5_rsp.symm)]; exact hret5)
      let pre : List (Val × Instr) :=
        [(s.rip, i3 a.preset), (s1.rip, i4), (s2.rip, i5), (s3.rip, i6),
         (s4.rip, i7), (s5.rip, i8), (s6.rip, i9), (s7.rip, i10)]
      have hrun_pre : Run e.fetch s pre s8 :=
        .step hms hf3 (hs1_raw ▸ .step hs1_ms hf4 (hs2_raw ▸ .step hs2_ms hf5 (hs3_raw ▸ .step hs3_ms hf6
          (hs4_raw ▸ .step hs4_ms hf7 (hs5_raw ▸ .step hs5_ms hf8 (hs6_raw ▸ .step hs6_ms hf9
            (hs7_raw ▸ .step hs7_ms hf10 (hs8_raw ▸ .nil s8))))))))
      have hcol : collectIndices m a.committeeBits idx (rem + 1) =
          idx :: collectIndices m a.committeeBits (idx + 1) rem := by
        simp [collectIndices, hbit]
      have hobs_pre : observe s (pre.map Prod.snd) =
          [(s, i3 a.preset), (s1, i4), (s2, i5), (s3, i6), (s4, i7), (s5, i8), (s6, i9), (s7, i10)] := by
        simp [pre, observe, hs1_raw, hs2_raw, hs3_raw, hs4_raw, hs5_raw, hs6_raw, hs7_raw]
      refine ⟨f, pre ++ tr_tail, hrun_pre.append hrun_tail, ?_, hf_ms, hf_df, hf_rip, hf_rsi, ?_,
        by rw [hf_rsp, hs8_rsp, hrsp], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pre, List.map_cons, hmap_tail, loopInstrs, hbit,
          ↓reduceIte, List.cons_append, List.nil_append]
      · rw [hf_rdx, hcol, List.length_cons]
        congr 1; omega
      · intro r hr; exact (hf_saved r hr).trans (hs8_saved r hr)
      · calc f.mem.readSize .q (s.regs.get .rsp)
          _ = f.mem.readSize .q (s8.regs.get .rsp) := by rw [hrsp, hs8_rsp]
          _ = s8.mem.readSize .q (s8.regs.get .rsp) := hf_ret
          _ = s5.mem.readSize .q (s5.regs.get .rsp) := by
            rw [hs8_mem, show s8.regs.get .rsp = s5.regs.get .rsp from hs8_rsp.trans (hrsp.symm.trans hs5_rsp.symm)]
          _ = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := hret5
          _ = s.mem.readSize .q (s.regs.get .rsp) := hret.symm
      · intro i
        have helem : ∀ {L1 L2 : List Nat} (h : L1 = L2) (k : Fin L1.length),
            L1[k] = L2[k.val]'(h ▸ k.isLt) := by intro L1 L2 h k; subst h; rfl
        rw [helem hcol i]
        rcases i with ⟨ival, hiLt⟩
        cases ival with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          have hag : ∀ k < 8, f.mem.read (addr (a.out + 24 + 8 * cursor + k)) =
              s5.mem.read (addr (a.out + 24 + 8 * cursor + k)) := by
            intro k hk
            have hnw_p : ¬Within (a.out + 24 + 8 * (cursor + 1))
                (8 * (collectIndices m a.committeeBits (idx + 1) rem).length)
                (addr (a.out + 24 + 8 * cursor + k)) := by
              intro hw
              unfold Within addr at hw
              have hlt1 : a.out + 24 + 8 * cursor + k < 2 ^ 64 := by unfold Fits at hfit_slot; omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at hw
              omega
            rw [hf_out _ hnw_p, hs8_mem]
          have hle_eq : u64At (fun p => f.mem.read p) (a.out + 24 + 8 * cursor) =
              u64At (fun p => s5.mem.read p) (a.out + 24 + 8 * cursor) :=
            readLE_eq_of_agree _ _ _ 8 hag
          rw [hle_eq, hs5_eq]; dsimp only; rw [hs4_mem]; unfold u64At
          rw [readLE_writeSize_q_same s.mem (a.out + 24 + 8 * cursor) (BitVec.ofNat 64 idx) hfit_slot,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt]
        | succ j =>
          have hj' : j < (collectIndices m a.committeeBits (idx + 1) rem).length := by
            simpa [hcol, List.length_cons] using hiLt
          have h := hf_entries ⟨j, hj'⟩
          simpa [Nat.add_assoc, show cursor + (j + 1) = (cursor + 1) + j by omega] using h
      · intro p hp
        rw [hcol, List.length_cons] at hp
        have hnw_tail : ¬Within (a.out + 24 + 8 * (cursor + 1))
            (8 * (collectIndices m a.committeeBits (idx + 1) rem).length) p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        have hnw_slot : ¬Within (a.out + 24 + 8 * cursor) 8 p := by
          intro hw; apply hp; unfold Within at hw ⊢; omega
        rw [hf_out p hnw_tail, hs8_mem, hs5_eq]; dsimp only
        rw [hs4_mem, writeSize_q_unchanged s.mem (a.out + 24 + 8 * cursor) (BitVec.ofNat 64 idx) hfit_slot p hnw_slot]
      · have hfold : (pre.map Prod.snd).foldl (fun st i => X86.step i st) s = s8 :=
          run_foldl_eq hrun_pre
        simp only [List.map_append, observe_append_instrs, hfold, accessList, List.flatMap_append]
        rw [hobs_pre, show List.flatMap (fun x => accessOf x.2 x.1) (observe s8 (tr_tail.map Prod.snd)) =
          loopAccesses a m (idx + 1) rem (cursor + 1) from hacc_tail]
        simp only [List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
          i3, i4, i5, i6, i7, i8, i9, i10,
          Option.getD_some, List.nil_append, List.append_nil, loopAccesses, hbit,
          Bool.false_eq_true, ↓reduceIte, Size.bytes]
        rw [hba2, hs4_regs, hrdx]
        simp [List.cons_append, List.nil_append]
      · intro x hx
        have hfold : (pre.map Prod.snd).foldl (fun st i => X86.step i st) s = s8 :=
          run_foldl_eq hrun_pre
        simp only [List.map_append, observe_append_instrs, hfold, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · rw [hs1_regs]
          · rw [hs2_regs]
          · rw [hs3_regs]
          · rw [hs4_regs]
          · rw [hs5_regs]
          · rw [hs6_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsp (by decide), hs5_regs]
          · rw [hs7_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide), hs6_eq]; dsimp only
            rw [regs_set_ne _ .rdx .rsp (by decide), hs5_regs]
        · exact (hrsp_tail x hx).trans (hs8_rsp.trans hrsp.symm)
    · -- Bit is NOT set: jnc taken -> off 33 (i9), off 36 (i10)
      have hbit_f : bitAt m a.committeeBits idx = false := Bool.eq_false_iff.mpr hbit
      have hs3_cf_f : s3.flags.cf = false := by rw [hs3_cf, hbit_f]
      have hs4_eq : s4 = { s3 with rip := s3.rip + 2#64 + 0x07#64 } := by
        rw [hs4_raw]; change X86.step ⟨.jcc .ae 0x07#64, 2⟩ s3 = _
        rw [step_jcc .ae 0x07#64 hs3_ms (fun _ => hcan33)]
        simp [Cc.eval, hs3_cf_f]
      have hs4_rip : s4.rip = e.base + 33#64 := by
        rw [hs4_eq]; dsimp only; rw [hs3_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hs4_ms : s4.ms = none := by rw [hs4_eq]; exact hs3_ms
      have hs4_mem : s4.mem = s.mem := by rw [hs4_eq, hs3_mem]
      have hs4_regs : s4.regs = s.regs := by rw [hs4_eq, hs3_regs]
      have hs4_df : s4.flags.df = false := by rw [hs4_eq]; exact hs3_df
      -- Step 5: off 33, inc %rcx
      have hf9 : e.fetch s4 = some i9 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 33 i9
          (by rw [hs4_mem]; exact hload) hs4_rip (by simp [instrAt]) (by rw [hsz]; decide)
      obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i9 s4 := ⟨_, rfl⟩
      have hs5_eq : s5 = { s4 with
          regs := s4.regs.set .rcx (Value.writeView .q (s4.regs.get .rcx)
            (Flags.addResult .q (s4.getReg .q .rcx) 1))
          flags := Flags.inc .q (s4.getReg .q .rcx) s4.flags
          rip := s4.rip + 3#64 } := by
        rw [hs5_raw]; change X86.step ⟨.un .inc .q (.reg .rcx), 3⟩ s4 = _
        exact step_inc_reg .q .rcx hs4_ms
      have hs5_rip : s5.rip = e.base + 36#64 := by
        rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
      have hs5_ms : s5.ms = none := by rw [hs5_eq]; exact hs4_ms
      have hs5_mem : s5.mem = s.mem := by rw [hs5_eq, hs4_mem]
      have hs5_df : s5.flags.df = false := by rw [hs5_eq]; exact hs4_df
      -- Step 6: off 36, jmp 14
      have hf10 : e.fetch s5 = some i10 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 36 i10
          (by rw [hs5_mem]; exact hload) hs5_rip (by simp [instrAt]) (by rw [hsz]; decide)
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i10 s5 := ⟨_, rfl⟩
      have hs6_eq : s6 = { s5 with rip := s5.rip + 2#64 + 0xffffffffffffffe8#64 } := by
        rw [hs6_raw]; change X86.step ⟨.jmp (.rel 0xffffffffffffffe8#64), 2⟩ s5 = _
        exact step_jmp_rel 0xffffffffffffffe8#64 hs5_ms (hcan14 s5 hs5_rip)
      have hs6_rip : s6.rip = e.base + 14#64 := by
        rw [hs6_eq]; dsimp only; rw [hs5_rip, BitVec.add_assoc, BitVec.add_assoc]; rfl
      have hs6_ms : s6.ms = none := by rw [hs6_eq]; exact hs5_ms
      have hs6_mem : s6.mem = s.mem := by rw [hs6_eq, hs5_mem]
      have hs6_df : s6.flags.df = false := by rw [hs6_eq]; exact hs5_df
      have hs6_rdi : s6.regs.get .rdi = addr a.committeeBits := by
        rw [hs6_eq, hs5_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rdi (by decide), hs4_regs, hrdi]
      have hs6_rsi : s6.regs.get .rsi = addr a.out := by
        rw [hs6_eq, hs5_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rsi (by decide), hs4_regs, hrsi]
      have hs6_rcx : s6.regs.get .rcx = BitVec.ofNat 64 (idx + 1) := by
        rw [hs6_eq, hs5_eq]; dsimp only
        rw [regs_set_same, getReg_q, hs4_regs, hrcx]
        simp [Flags.addResult, Value.trunc, Value.writeView, and_mask_q, ← BitVec.ofNat_add]
      have hs6_rdx : s6.regs.get .rdx = addr (a.out + 24 + 8 * cursor) := by
        rw [hs6_eq, hs5_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rdx (by decide), hs4_regs, hrdx]
      have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs6_eq, hs5_eq]; dsimp only
        rw [regs_set_ne _ .rcx .rsp (by decide), hs4_regs, hrsp]
      have hs6_saved : ∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
          s6.regs.get r = s.regs.get r := by
        intro r hr
        rw [hs6_eq, hs5_eq]; dsimp only
        have hnc : GPR.rcx ≠ r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [regs_set_ne _ .rcx r hnc, hs4_regs]
      obtain ⟨f, tr_tail, hrun_tail, hmap_tail, hf_ms, hf_df, hf_rip, hf_rsi, hf_rdx, hf_rsp,
        hf_saved, hf_ret, hf_entries, hf_out, hacc_tail, hrsp_tail⟩ :=
        ih (idx + 1) cursor s6 (by omega) (by omega) hs6_ms hs6_df hs6_rip
          hs6_rdi hs6_rsi hs6_rcx hs6_rdx hs6_rsp
          (by rw [hs6_mem]; exact hload)
          (by intro j hj; rw [hs6_mem]; exact hcb j hj)
          (by rw [hs6_mem, show s6.regs.get .rsp = s.regs.get .rsp from hs6_rsp.trans hrsp.symm]; exact hret)
      let pre : List (Val × Instr) :=
        [(s.rip, i3 a.preset), (s1.rip, i4), (s2.rip, i5), (s3.rip, i6),
         (s4.rip, i9), (s5.rip, i10)]
      have hrun_pre : Run e.fetch s pre s6 :=
        .step hms hf3 (hs1_raw ▸ .step hs1_ms hf4 (hs2_raw ▸ .step hs2_ms hf5 (hs3_raw ▸ .step hs3_ms hf6
          (hs4_raw ▸ .step hs4_ms hf9 (hs5_raw ▸ .step hs5_ms hf10 (hs6_raw ▸ .nil s6))))))
      have hcol : collectIndices m a.committeeBits idx (rem + 1) =
          collectIndices m a.committeeBits (idx + 1) rem := by
        simp [collectIndices, hbit_f]
      have hobs_pre : observe s (pre.map Prod.snd) =
          [(s, i3 a.preset), (s1, i4), (s2, i5), (s3, i6), (s4, i9), (s5, i10)] := by
        simp [pre, observe, hs1_raw, hs2_raw, hs3_raw, hs4_raw, hs5_raw]
      refine ⟨f, pre ++ tr_tail, hrun_pre.append hrun_tail, ?_, hf_ms, hf_df, hf_rip, hf_rsi, ?_,
        by rw [hf_rsp, hs6_rsp, hrsp], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pre, List.map_cons, hmap_tail, loopInstrs, hbit_f,
          Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      · rw [hf_rdx, hcol]
      · intro r hr; exact (hf_saved r hr).trans (hs6_saved r hr)
      · rw [show s.regs.get .rsp = s6.regs.get .rsp from hrsp.trans hs6_rsp.symm, hf_ret, hs6_mem,
          show s6.regs.get .rsp = s.regs.get .rsp from hs6_rsp.trans hrsp.symm]
      · intro i
        have helem : ∀ {L1 L2 : List Nat} (h : L1 = L2) (k : Fin L1.length),
            L1[k] = L2[k.val]'(h ▸ k.isLt) := by intro L1 L2 h k; subst h; rfl
        rw [helem hcol i]
        exact hf_entries ⟨i.val, hcol ▸ i.isLt⟩
      · intro p hp
        rw [hcol] at hp
        rw [hf_out p hp, hs6_mem]
      · have hfold : (pre.map Prod.snd).foldl (fun st i => X86.step i st) s = s6 :=
          run_foldl_eq hrun_pre
        simp only [List.map_append, observe_append_instrs, hfold, accessList, List.flatMap_append]
        rw [hobs_pre, show List.flatMap (fun x => accessOf x.2 x.1) (observe s6 (tr_tail.map Prod.snd)) =
          loopAccesses a m (idx + 1) rem cursor from hacc_tail]
        simp only [List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
          i3, i4, i5, i6, i9, i10,
          Option.getD_some, List.nil_append, List.append_nil, loopAccesses, hbit_f, Bool.false_eq_true,
          ↓reduceIte]
        rw [hba2]
        rfl
      · intro x hx
        have hfold : (pre.map Prod.snd).foldl (fun st i => X86.step i st) s = s6 :=
          run_foldl_eq hrun_pre
        simp only [List.map_append, observe_append_instrs, hfold, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · rfl
          · rw [hs1_regs]
          · rw [hs2_regs]
          · rw [hs3_regs]
          · rw [hs4_regs]
          · rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide), hs4_regs]
        · exact (hrsp_tail x hx).trans (hs6_rsp.trans hrsp.symm)

private theorem eval_fn_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ (s1 s2 s3 s4 : Cpu) (tr_loop : List (Val × Instr)),
      Run e.fetch e.cpu [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2)] s3 ∧
      Run e.fetch s3 tr_loop s4 ∧
      tr_loop.map Prod.snd = loopInstrs a.preset m a.committeeBits 0 (maxCommitteesPerSlot a.preset) ∧
      accessList (observe s3 (tr_loop.map Prod.snd)) =
        loopAccesses a m 0 (maxCommitteesPerSlot a.preset) 0 ∧
      s1 = { e.cpu with mem := e.cpu.mem.writeSize .q (addr (a.out + 8)) 24#64, rip := e.cpu.rip + 8#64 } ∧
      s2 = X86.step i1 s1 ∧
      s3 = X86.step i2 s2 ∧
      s2.regs.get .rsp = e.cpu.regs.get .rsp ∧
      s3.mem = s1.mem ∧
      s4.ms = none ∧
      s4.flags.df = false ∧
      s4.rip = e.base + 38#64 ∧
      s4.regs.get .rsi = addr a.out ∧
      s4.regs.get .rdx = addr (a.out + 24 + 8 * (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length) ∧
      s4.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
        s4.regs.get r = e.cpu.regs.get r) ∧
      s4.mem.readSize .q (s4.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
      (∀ i : Fin (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length,
        u64At (fun p => s4.mem.read p) (a.out + 24 + 8 * i.val) =
          (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset))[i.val]) ∧
      (∀ p, ¬Within (a.out + 24 + 8 * 0)
          (8 * (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length) p →
        s4.mem.read p = s1.mem.read p) ∧
      (∀ x ∈ observe s3 (tr_loop.map Prod.snd), x.1.regs.get .rsp = s3.regs.get .rsp) ∧
      s3.regs.get .rsp = e.cpu.regs.get .rsp := by
  obtain ⟨himg, hcan_cb, hadm_base, hbound⟩ := hadm
  obtain ⟨htext, hfetch, hload, hentoff, hval⟩ := himg
  have hbound8 : e.bound = 8 := by rw [hbound]; cases a.preset <;> rfl
  have hsz : (presetBytes a.preset).size = 56 := presetBytes_size a.preset
  have hent_unfolded : a.out % 8 = 0 ∧ Fits a.committeeBits (committeeBitsBytes a.preset) ∧
      Fits a.out (outMinBytes a.preset) ∧
      Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset) := hent
  obtain ⟨hout_al, hcb_fit, hout_fit, hapart⟩ := hent_unfolded
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hload]; exact hadm_base.loaded
  have hrip0 : e.cpu.rip = e.base + 0#64 := by
    rw [hadm_base.pc, hentoff]
  have hrdi0 : e.cpu.regs.get .rdi = addr a.committeeBits := by
    have h := hadm_base.argValues 0 (by simp [argsList, GetCommitteeIndices.argsList])
    simpa [argsList, GetCommitteeIndices.argsList, sysvArgRegs, addr] using h
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm_base.argValues 1 (by simp [argsList, GetCommitteeIndices.argsList])
    simpa [argsList, GetCommitteeIndices.argsList, sysvArgRegs, addr] using h
  have hcb0 : ∀ j < committeeBitsBytes a.preset,
      e.cpu.mem.read (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j)) :=
    fun j _ => hadm_base.memory _
  have hadd8 : addr a.out + 8#64 = addr (a.out + 8) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 8 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hadd16 : addr a.out + 16#64 = addr (a.out + 16) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 16 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hadd24 : addr a.out + 24#64 = addr (a.out + 24) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 24 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  -- Step 0: off 0, movq $24, 8(%rsi)
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base e.cpu 0 i0
      hload0 hrip0 (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 = { e.cpu with
      mem := e.cpu.mem.writeSize .q (addr (a.out + 8)) 24#64
      rip := e.cpu.rip + 8#64 } := by
    rw [hs1_raw]; change X86.step ⟨.mov .q (.mem { base := some .rsi, disp := 8#64 }) (.imm 24#64), 8⟩ e.cpu = _
    rw [step_mov_mem_imm_q { base := some .rsi, disp := 8#64 } 24#64 hadm_base.live rfl,
      ea_base_disp, hrsi0, hadd8]
  have hs1_rip : s1.rip = e.base + 8#64 := by rw [hs1_eq]; dsimp only; rw [hrip0, BitVec.add_assoc]; rfl
  have hs1_ms : s1.ms = none := by rw [hs1_eq]; exact hadm_base.live
  have hs1_df : s1.flags.df = false := by rw [hs1_eq]; exact hadm_base.direction
  have hs1_regs : s1.regs = e.cpu.regs := by rw [hs1_eq]
  have hfit_off8 : Fits (a.out + 8) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
    rw [hs1_eq]; dsimp only
    exact bytesLoaded_writeSize_q hload0 (fun p hp => by
      have hcd := hadm_base.dataApart p (hwithin_off8 p hp); unfold code at hcd; rw [htext] at hcd; exact hcd) hfit_off8
  have hcb1 : ∀ j < committeeBitsBytes a.preset,
      s1.mem.read (addr (a.committeeBits + j)) = m (addr (a.committeeBits + j)) := by
    intro j hj
    rw [hs1_eq]; dsimp only
    have hnw : ¬Within (a.out + 8) 8 (addr (a.committeeBits + j)) := by
      intro hw
      have hwr := hwithin_off8 _ hw
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable] at hwr
      unfold Within at hwr
      unfold Fits at hcb_fit hout_fit
      have haddr : (addr (a.committeeBits + j)).toNat = a.committeeBits + j := by
        unfold addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [haddr] at hwr
      rcases hapart with hlt | hlt <;> omega
    rw [writeSize_q_unchanged e.cpu.mem (a.out + 8) 24#64 hfit_off8 _ hnw]
    exact hcb0 j hj
  have hret1 : s1.mem.readSize .q (s1.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs1_eq]; dsimp only
    exact readSize_q_writeSize_q_rsp e.cpu.mem e m a (a.out + 8) 24#64
      hfit_off8 hbound8 hadm_base.stackFits hadm_base.stackApart hwithin_off8
  -- Step 1: off 8, leaq 24(%rsi), %rdx
  have hf1 : e.fetch s1 = some i1 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 8 i1
      hload1 hs1_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = { s1 with
      regs := s1.regs.set .rdx (addr (a.out + 24))
      rip := s1.rip + 4#64 } := by
    rw [hs2_raw]; change X86.step ⟨.lea .q .rdx { base := some .rsi, disp := 24#64 }, 4⟩ s1 = _
    rw [step_lea .q .rdx { base := some .rsi, disp := 24#64 } hs1_ms rfl,
      ea_offset_base_disp, hs1_regs, hrsi0, hadd24]
    simp [Value.writeView]
  have hs2_rip : s2.rip = e.base + 12#64 := by rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_ms : s2.ms = none := by rw [hs2_eq]; exact hs1_ms
  have hs2_df : s2.flags.df = false := by rw [hs2_eq]; exact hs1_df
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]
  -- Step 2: off 12, xor %ecx, %ecx
  have hf2 : e.fetch s2 = some i2 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 12 i2
      (by rw [hs2_mem]; exact hload1) hs2_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = { s2 with
      regs := s2.regs.set .rcx 0#64
      flags := Flags.logic .d (Value.trunc .d (s2.getReg .d .rcx ^^^ s2.getReg .d .rcx))
        (s2.oracle.bits s2.oracle.cursor) s2.flags
      oracle := { s2.oracle with cursor := s2.oracle.cursor + 1 }
      rip := s2.rip + 2#64 } := by
    rw [hs3_raw]; change X86.step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s2 = _
    rw [step_xor_reg_reg .d .rcx .rcx hs2_ms, xor_d_self_eq_zero]
  have hs3_rip : s3.rip = e.base + 14#64 := by rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
  have hs3_ms : s3.ms = none := by rw [hs3_eq]; exact hs2_ms
  have hs3_df : s3.flags.df = false := by rw [hs3_eq]; exact hs2_df
  have hs3_mem : s3.mem = s1.mem := by rw [hs3_eq, hs2_mem]
  have hs3_rdi : s3.regs.get .rdi = addr a.committeeBits := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdi (by decide), hs2_eq]; dsimp only
    rw [regs_set_ne _ .rdx .rdi (by decide), hs1_regs, hrdi0]
  have hs3_rsi : s3.regs.get .rsi = addr a.out := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsi (by decide), hs2_eq]; dsimp only
    rw [regs_set_ne _ .rdx .rsi (by decide), hs1_regs, hrsi0]
  have hs3_rcx : s3.regs.get .rcx = 0#64 := by rw [hs3_eq]; dsimp only; rw [regs_set_same]
  have hs3_rdx : s3.regs.get .rdx = addr (a.out + 24 + 8 * 0) := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdx (by decide), hs2_eq]; dsimp only
    rw [regs_set_same]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide), hs2_eq]; dsimp only
    rw [regs_set_ne _ .rdx .rsp (by decide), hs1_regs]
  have hs3_saved : ∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
      s3.regs.get r = e.cpu.regs.get r := by
    intro r hr
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .rcx r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .rdx r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    rw [hs1_regs]
  -- Loop
  obtain ⟨s4, tr_loop, hrun_loop, hmap_loop, hs4_ms, hs4_df, hs4_rip, hs4_rsi, hs4_rdx, hs4_rsp,
    hs4_saved, hs4_ret, hs4_entries, hs4_out, hacc_loop, hrsp_loop⟩ :=
    eval_loop e m a htext hfetch hcan_cb hent hadm_base.dataApart hadm_base.stackApart hbound8 hadm_base.stackFits
      (maxCommitteesPerSlot a.preset) 0 0 s3 (Nat.zero_add _) (Nat.zero_le _)
      hs3_ms hs3_df hs3_rip hs3_rdi hs3_rsi hs3_rcx hs3_rdx hs3_rsp
      (by rw [hs3_mem]; exact hload1)
      (by intro j hj; rw [hs3_mem]; exact hcb1 j hj)
      (by
        have hret1' : s1.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
          rwa [hs1_regs] at hret1
        rw [hs3_mem, hs3_rsp]
        exact hret1')
  let cols := collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset :=
    collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_lt64 : cols.length ≤ 64 := Nat.le_trans hcols_le (maxCommittees_le_64 a.preset)
  have hload4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by
    refine bytesLoaded_of_mem_eq hload1 ?_
    intro p hp
    have hnw : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) p := by
      intro hw
      have hwr : spec.writable m a p := by
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hw ⊢
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hcols_le ⊢ <;> omega
      exact hadm_base.dataApart p hwr (by unfold code; rw [htext]; exact hp)
    rw [hs4_out p hnw, hs3_mem]
  have hs4_rsp' : s4.regs.get .rsp = e.cpu.regs.get .rsp := hs4_rsp.trans hs3_rsp
  have hs4_ret' : s4.mem.readSize .q (s4.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs4_rsp, hs4_ret, hs3_mem, show s3.regs.get .rsp = s1.regs.get .rsp from hs3_rsp.trans (congrArg (fun r => r.get .rsp) hs1_regs.symm)]
    exact hret1
  have hrun_pre : Run e.fetch e.cpu [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2)] s3 := by
    refine .step hadm_base.live hf0 ?_
    rw [← hs1_raw]
    refine .step hs1_ms hf1 ?_
    rw [← hs2_raw]
    refine .step hs2_ms hf2 ?_
    rw [← hs3_raw]
    exact .nil s3
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsp (by decide), hs1_regs]
  have hs4_saved' : ∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
      s4.regs.get r = e.cpu.regs.get r := fun r hr => (hs4_saved r hr).trans (hs3_saved r hr)
  have hs4_ret'' : s4.mem.readSize .q (s4.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := hs4_ret'
  have hs4_entries' : ∀ i : Fin (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length,
      u64At (fun p => s4.mem.read p) (a.out + 24 + 8 * i.val) =
        (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset))[i.val] :=
    fun i => by simpa [Nat.zero_add] using hs4_entries i
  have hs4_out' : ∀ p, ¬Within (a.out + 24 + 8 * 0)
      (8 * (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length) p →
      s4.mem.read p = s1.mem.read p := fun p hp => by rw [hs4_out p hp, hs3_mem]
  have hs4_rdx' : s4.regs.get .rdx = addr (a.out + 24 + 8 * cols.length) := by
    simpa [Nat.zero_add, cols] using hs4_rdx
  exact ⟨s1, s2, s3, s4, tr_loop, hrun_pre, hrun_loop, hmap_loop, hacc_loop,
    hs1_eq, hs2_raw, hs3_raw, hs2_rsp, hs3_mem, hs4_ms, hs4_df, hs4_rip, hs4_rsi, hs4_rdx',
    hs4_rsp', hs4_saved', hs4_ret'', hs4_entries', hs4_out', hrsp_loop, hs3_rsp⟩

private theorem eval_fn_trace (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ (s1 s4 s7 s8 s10 : Cpu) (tr_full : List (Val × Instr)),
      Run e.fetch e.cpu tr_full s10 ∧
      closes 0 tr_full = true ∧
      tr_full.map Prod.snd = fullInstrs a.preset m a.committeeBits ∧
      accessList (observe e.cpu (tr_full.map Prod.snd)) = fullAccesses a m (e.cpu.regs.get .rsp) ∧
      (∀ p, ¬spec.writable m a p → s10.mem.read p = m p) ∧
      s1.mem = e.cpu.mem.writeSize .q (addr (a.out + 8)) 24#64 ∧
      s7.mem = s4.mem ∧
      s8.mem = s7.mem.writeSize .q (addr (a.out + 16))
        (BitVec.ofNat 64 (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length) ∧
      s10.mem = s8.mem ∧
      (∀ i : Fin (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length,
        u64At (fun p => s4.mem.read p) (a.out + 24 + 8 * i.val) =
          (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset))[i.val]) ∧
      (∀ p, ¬Within (a.out + 24 + 8 * 0)
          (8 * (collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)).length) p →
        s4.mem.read p = s1.mem.read p) ∧
      (s10.regs.get .rax).toNat = 0 ∧
      calls e (observe e.cpu (tr_full.map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu (tr_full.map Prod.snd)) = 8 ∧
      Returned e s10 := by
  obtain ⟨s1, s2, s3, s4, tr_loop, hrun_pre, hrun_loop, hmap_loop, hacc_loop,
    hs1_eq, hs2_raw, hs3_raw, hs2_rsp, hs3_mem, hs4_ms, hs4_df, hs4_rip, hs4_rsi, hs4_rdx_raw,
    hs4_rsp', hs4_saved_e, hs4_ret', hs4_entries, hs4_out', hrsp_loop, hs3_rsp⟩ :=
    eval_fn_pre e m a hent hadm
  obtain ⟨himg, hcan_cb, hadm_base, hbound⟩ := hadm
  obtain ⟨htext, hfetch, hload, hentoff, hval⟩ := himg
  have hbound8 : e.bound = 8 := by rw [hbound]; cases a.preset <;> rfl
  have hsz : (presetBytes a.preset).size = 56 := presetBytes_size a.preset
  have hent_unfolded : a.out % 8 = 0 ∧ Fits a.committeeBits (committeeBitsBytes a.preset) ∧
      Fits a.out (outMinBytes a.preset) ∧
      Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset) := hent
  obtain ⟨hout_al, hcb_fit, hout_fit, hapart⟩ := hent_unfolded
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hload]; exact hadm_base.loaded
  have hrsi0 : e.cpu.regs.get .rsi = addr a.out := by
    have h := hadm_base.argValues 1 (by simp [argsList, GetCommitteeIndices.argsList])
    simpa [argsList, GetCommitteeIndices.argsList, sysvArgRegs, addr] using h
  have hadd8 : addr a.out + 8#64 = addr (a.out + 8) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 8 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hadd16 : addr a.out + 16#64 = addr (a.out + 16) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 16 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hadd24 : addr a.out + 24#64 = addr (a.out + 24) := by
    unfold Fits at hout_fit
    exact addr_add_nat a.out 24 (by cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega)
  have hs1_regs : s1.regs = e.cpu.regs := by rw [hs1_eq]
  have hs1_mem : s1.mem = e.cpu.mem.writeSize .q (addr (a.out + 8)) 24#64 := by rw [hs1_eq]
  have hfit_off8 : Fits (a.out + 8) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
    rw [hs1_eq]; dsimp only
    exact bytesLoaded_writeSize_q hload0 (fun p hp => by
      have hcd := hadm_base.dataApart p (hwithin_off8 p hp); unfold code at hcd; rw [htext] at hcd; exact hcd) hfit_off8
  let cols := collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset :=
    collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_lt64 : cols.length ≤ 64 := Nat.le_trans hcols_le (maxCommittees_le_64 a.preset)
  have hload4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by
    refine bytesLoaded_of_mem_eq hload1 ?_
    intro p hp
    have hnw : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) p := by
      intro hw
      have hwr : spec.writable m a p := by
        dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hw ⊢
        cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hcols_le ⊢ <;> omega
      exact hadm_base.dataApart p hwr (by unfold code; rw [htext]; exact hp)
    exact hs4_out' p hnw
  -- Epilogue step 1: off 38, leaq 24(%rsi), %rax
  have hf11 : e.fetch s4 = some i11 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 38 i11
      hload4 hs4_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i11 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = { s4 with
      regs := s4.regs.set .rax (addr (a.out + 24))
      rip := s4.rip + 4#64 } := by
    rw [hs5_raw]; change X86.step ⟨.lea .q .rax { base := some .rsi, disp := 24#64 }, 4⟩ s4 = _
    rw [step_lea .q .rax { base := some .rsi, disp := 24#64 } hs4_ms rfl,
      ea_offset_base_disp, hs4_rsi, hadd24]
    simp [Value.writeView]
  have hs5_rip : s5.rip = e.base + 42#64 := by rw [hs5_eq]; dsimp only; rw [hs4_rip, BitVec.add_assoc]; rfl
  have hs5_ms : s5.ms = none := by rw [hs5_eq]; exact hs4_ms
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]
  -- Epilogue step 2: off 42, subq %rax, %rdx
  have hf12 : e.fetch s5 = some i12 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 42 i12
      (by rw [hs5_mem]; exact hload4) hs5_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i12 s5 := ⟨_, rfl⟩
  have hlen8_lt : 8 * cols.length < 2 ^ 64 := by omega
  have hs6_eq : s6 = { s5 with
      regs := s5.regs.set .rdx (Value.writeView .q (s5.regs.get .rdx)
        (Flags.subResult .q (s5.getReg .q .rdx) (s5.getReg .q .rax)))
      flags := Flags.sub .q (s5.getReg .q .rdx) (s5.getReg .q .rax) s5.flags
      rip := s5.rip + 3#64 } := by
    rw [hs6_raw]; change X86.step ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩ s5 = _
    exact step_sub_reg_reg .q .rdx .rax hs5_ms
  have hs6_rip : s6.rip = e.base + 45#64 := by rw [hs6_eq]; dsimp only; rw [hs5_rip, BitVec.add_assoc]; rfl
  have hs6_ms : s6.ms = none := by rw [hs6_eq]; exact hs5_ms
  have hs6_mem : s6.mem = s4.mem := by rw [hs6_eq, hs5_mem]
  have hs6_rdx : s6.regs.get .rdx = BitVec.ofNat 64 (8 * cols.length) := by
    rw [hs6_eq]; dsimp only; rw [regs_set_same, getReg_q, getReg_q, hs5_eq]; dsimp only
    rw [regs_set_ne _ .rax .rdx (by decide), regs_set_same, hs4_rdx_raw]
    simp only [Flags.subResult, Value.writeView, trunc_q, addr]
    exact sub_q_offset (a.out + 24) cols.length hlen8_lt
  -- Epilogue step 3: off 45, shrq $3, %rdx
  have hf13 : e.fetch s6 = some i13 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 45 i13
      (by rw [hs6_mem]; exact hload4) hs6_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i13 s6 := ⟨_, rfl⟩
  have hs7_step := step_shift_reg_nonzero (s := s6) (len := 4) .shr .q .rdx 3#8 hs6_ms (by decide)
  have hs7_rdx : s7.regs.get .rdx = BitVec.ofNat 64 cols.length := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).regs.get .rdx = _
    rw [hs7_step]; dsimp only
    rw [regs_set_same, getReg_q, hs6_rdx, trunc_q, Value.writeView]
    have hfc : Flags.shiftCount .q 3#8 = 3 := by decide
    rw [hfc]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * cols.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cols.length < 2 ^ 64),
      Nat.shiftRight_eq_div_pow]
  have hs7_rip : s7.rip = e.base + 49#64 := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).rip = _
    rw [hs7_step]; dsimp only; rw [hs6_rip, BitVec.add_assoc]; rfl
  have hs7_ms : s7.ms = none := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).ms = none
    rw [hs7_step]; exact hs6_ms
  have hs7_mem : s7.mem = s4.mem := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).mem = s4.mem
    rw [hs7_step]; exact hs6_mem
  have hs7_rsi : s7.regs.get .rsi = addr a.out := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).regs.get .rsi = addr a.out
    rw [hs7_step]; dsimp only; rw [regs_set_ne _ .rdx .rsi (by decide), hs6_eq]; dsimp only
    rw [regs_set_ne _ .rdx .rsi (by decide), hs5_eq]; dsimp only
    rw [regs_set_ne _ .rax .rsi (by decide), hs4_rsi]
  have hs7_rsp : s7.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).regs.get .rsp = e.cpu.regs.get .rsp
    rw [hs7_step]; dsimp only; rw [regs_set_ne _ .rdx .rsp (by decide), hs6_eq]; dsimp only
    rw [regs_set_ne _ .rdx .rsp (by decide), hs5_eq]; dsimp only
    rw [regs_set_ne _ .rax .rsp (by decide), hs4_rsp']
  have hs7_saved : ∀ r, r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 →
      s7.regs.get r = e.cpu.regs.get r := by
    intro r hr
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).regs.get r = _
    rw [hs7_step]; dsimp only
    have hnr : GPR.rdx ≠ r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hna : GPR.rax ≠ r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [regs_set_ne _ .rdx r hnr, hs6_eq]; dsimp only
    rw [regs_set_ne _ .rdx r hnr, hs5_eq]; dsimp only
    rw [regs_set_ne _ .rax r hna]
    exact hs4_saved_e r hr
  -- Epilogue step 4: off 49, movq %rdx, 16(%rsi)
  have hf14 : e.fetch s7 = some i14 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 49 i14
      (by rw [hs7_mem]; exact hload4) hs7_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i14 s7 := ⟨_, rfl⟩
  have hs8_eq : s8 = { s7 with
      mem := s7.mem.writeSize .q (addr (a.out + 16)) (BitVec.ofNat 64 cols.length)
      rip := s7.rip + 4#64 } := by
    rw [hs8_raw]; change X86.step ⟨.mov .q (.mem { base := some .rsi, disp := 16#64 }) (.reg .rdx), 4⟩ s7 = _
    rw [step_mov_mem_reg .q { base := some .rsi, disp := 16#64 } .rdx hs7_ms rfl,
      ea_base_disp, hs7_rsi, hadd16, getReg_q, hs7_rdx]
  have hs8_rip : s8.rip = e.base + 53#64 := by rw [hs8_eq]; dsimp only; rw [hs7_rip, BitVec.add_assoc]; rfl
  have hs8_ms : s8.ms = none := by rw [hs8_eq]; exact hs7_ms
  have hs8_regs : s8.regs = s7.regs := by rw [hs8_eq]
  have hfit_off16 : Fits (a.out + 16) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  have hload8 : bytesLoaded (presetBytes a.preset) e.base s8.mem := by
    rw [hs8_eq]; dsimp only
    exact bytesLoaded_writeSize_q (by rw [hs7_mem]; exact hload4) (fun p hp => by
      have hcd := hadm_base.dataApart p (hwithin_off16 p hp); unfold code at hcd; rw [htext] at hcd; exact hcd) hfit_off16
  have hret8 : s8.mem.readSize .q (s8.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have hs4_ret_e : s4.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rwa [hs4_rsp'] at hs4_ret'
    rw [hs8_eq]; dsimp only; rw [hs7_rsp, hs7_mem]
    exact (readSize_q_writeSize_q_rsp s4.mem e m a (a.out + 16) (BitVec.ofNat 64 cols.length)
      hfit_off16 hbound8 hadm_base.stackFits hadm_base.stackApart hwithin_off16).trans hs4_ret_e
  -- Epilogue step 5: off 53, xor %eax, %eax
  have hf15 : e.fetch s8 = some i15 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 53 i15
      hload8 hs8_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i15 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = { s8 with
      regs := s8.regs.set .rax 0#64
      flags := Flags.logic .d (Value.trunc .d (s8.getReg .d .rax ^^^ s8.getReg .d .rax))
        (s8.oracle.bits s8.oracle.cursor) s8.flags
      oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }
      rip := s8.rip + 2#64 } := by
    rw [hs9_raw]; change X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s8 = _
    rw [step_xor_reg_reg .d .rax .rax hs8_ms, xor_d_self_eq_zero]
  have hs9_rip : s9.rip = e.base + 55#64 := by rw [hs9_eq]; dsimp only; rw [hs8_rip, BitVec.add_assoc]; rfl
  have hs9_ms : s9.ms = none := by rw [hs9_eq]; exact hs8_ms
  have hs9_mem : s9.mem = s8.mem := by rw [hs9_eq]
  have hs9_rsp : s9.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs9_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs8_regs, hs7_rsp]
  have hs9_ret_can : canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true := by
    rw [hs9_mem, hs9_rsp, ← hs7_rsp, ← hs8_regs, hret8]
    exact hadm_base.returnCanonical
  -- Epilogue step 6: off 55, ret
  have hf16 : e.fetch s9 = some i16 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 55 i16
      (by rw [hs9_mem]; exact hload8) hs9_rip (by simp [instrAt]) (by rw [hsz]; decide)
  obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i16 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = { s9 with
      regs := s9.regs.set .rsp (s9.regs.get .rsp + 8)
      rip := s9.mem.readSize .q (s9.regs.get .rsp) } := by
    rw [hs10_raw]; change X86.step ⟨.ret, 1⟩ s9 = _
    exact step_ret_q hs9_ms hs9_ret_can
  -- Assemble trace
  let pre : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2)]
  let post : List (Val × Instr) := [(s4.rip, i11), (s5.rip, i12), (s6.rip, i13), (s7.rip, i14), (s8.rip, i15), (s9.rip, i16)]
  let tr_full := pre ++ tr_loop ++ post
  have hrun_pre' : Run e.fetch e.cpu pre s3 := hrun_pre
  have hrun_post : Run e.fetch s4 post s10 :=
    .step hs4_ms hf11 (hs5_raw ▸ .step hs5_ms hf12 (hs6_raw ▸ .step hs6_ms hf13 (hs7_raw ▸ .step hs7_ms hf14
      (hs8_raw ▸ .step hs8_ms hf15 (hs9_raw ▸ .step hs9_ms hf16 (hs10_raw ▸ .nil s10))))))
  have hrun_full : Run e.fetch e.cpu tr_full s10 := (hrun_pre'.append hrun_loop).append hrun_post
  have hmap_full : tr_full.map Prod.snd = fullInstrs a.preset m a.committeeBits := by
    simp only [tr_full, pre, post, List.map_append, List.map_cons, List.map_nil, hmap_loop,
      fullInstrs, List.append_assoc]
  have hclos_pre : ∀ x ∈ pre ++ tr_loop, isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [List.mem_append, pre] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [isCall, isReturn, i0, i1, i2]
    · have hmem : x.2 ∈ tr_loop.map Prod.snd := List.mem_map_of_mem hx
      rw [hmap_loop] at hmem
      have h := loopInstrs_no_call_ret a.preset m a.committeeBits 0 (maxCommitteesPerSlot a.preset) x.2 hmem
      exact ⟨h.2, h.1⟩
  have hclos_mid : ∀ x ∈ pre ++ tr_loop ++ [(s4.rip, i11), (s5.rip, i12), (s6.rip, i13), (s7.rip, i14), (s8.rip, i15)],
      isCall x.2 = false ∧ isReturn x.2 = false := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · exact hclos_pre x (List.mem_append.mpr (.inl hx))
    · exact hclos_pre x (List.mem_append.mpr (.inr hx))
    · rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        simp [isCall, isReturn, i11, i12, i13, i14, i15]
  have hclos_full : closes 0 tr_full = true := by
    have htr : tr_full =
        (pre ++ tr_loop ++ [(s4.rip, i11), (s5.rip, i12), (s6.rip, i13), (s7.rip, i14), (s8.rip, i15)]) ++
          [(s9.rip, i16)] := by
      simp [tr_full, post, List.append_assoc]
    rw [htr]
    exact closes_append_ret hclos_mid rfl
  have hfold_pre : (pre.map Prod.snd).foldl (fun st i => X86.step i st) e.cpu = s3 := run_foldl_eq hrun_pre
  have hfold_loop : (tr_loop.map Prod.snd).foldl (fun st i => X86.step i st) s3 = s4 := run_foldl_eq hrun_loop
  have hobs_full : observe e.cpu (tr_full.map Prod.snd) =
      observe e.cpu (pre.map Prod.snd) ++
      observe s3 (tr_loop.map Prod.snd) ++
      observe s4 (post.map Prod.snd) := by
    simp only [tr_full, List.map_append, observe_append_instrs, hfold_pre, hfold_loop, List.append_assoc]
  have hobs_pre : observe e.cpu (pre.map Prod.snd) = [(e.cpu, i0), (s1, i1), (s2, i2)] := by
    have hs1_raw' : s1 = X86.step i0 e.cpu := by
      rw [hs1_eq]; change _ = X86.step ⟨.mov .q (.mem { base := some .rsi, disp := 8#64 }) (.imm 24#64), 8⟩ e.cpu
      rw [step_mov_mem_imm_q { base := some .rsi, disp := 8#64 } 24#64 hadm_base.live rfl,
        ea_base_disp, hrsi0, hadd8]
    simp [pre, observe, hs1_raw', hs2_raw]
  have hobs_post : observe s4 (post.map Prod.snd) =
      [(s4, i11), (s5, i12), (s6, i13), (s7, i14), (s8, i15), (s9, i16)] := by
    simp [post, observe, hs5_raw, hs6_raw, hs7_raw, hs8_raw, hs9_raw]
  have hacc_full : accessList (observe e.cpu (tr_full.map Prod.snd)) =
      fullAccesses a m (e.cpu.regs.get .rsp) := by
    rw [hobs_full]
    simp only [accessList, List.flatMap_append]
    rw [hobs_pre, hobs_post]
    have hacc_loop' : List.flatMap (fun x => accessOf x.2 x.1) (observe s3 (tr_loop.map Prod.snd)) =
        loopAccesses a m 0 (maxCommitteesPerSlot a.preset) 0 := hacc_loop
    rw [hacc_loop']
    simp only [List.flatMap_cons, List.flatMap_nil, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
      i0, i1, i2, i11, i12, i13, i14, i15, i16, Option.getD_some, List.nil_append, List.append_nil, fullAccesses,
      Bool.false_eq_true, ↓reduceIte, Size.bytes, hrsi0, hs7_rsi, hs9_rsp]
    rw [show addr a.out + 0 + 8#64 = addr (a.out + 8) from by simp [hadd8],
      show addr a.out + 0 + 16#64 = addr (a.out + 16) from by simp [hadd16]]
    simp [List.cons_append, List.nil_append]
  have hmem_s10 : s10.mem = s8.mem := by rw [hs10_eq, hs9_mem]
  have hunchanged_fn : ∀ p, ¬spec.writable m a p → s10.mem.read p = m p := by
    intro p hnw
    have hnw16 : ¬Within (a.out + 16) 8 p := fun h => hnw (hwithin_off16 p h)
    have hnw8 : ¬Within (a.out + 8) 8 p := fun h => hnw (hwithin_off8 p h)
    have hnw_loop : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) p := by
      intro h; apply hnw
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at h ⊢
      cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hcols_le ⊢ <;> omega
    rw [hmem_s10, hs8_eq]; dsimp only
    rw [writeSize_q_unchanged s7.mem (a.out + 16) (BitVec.ofNat 64 cols.length) hfit_off16 p hnw16]
    rw [hs7_mem, hs4_out' p hnw_loop, hs1_eq]; dsimp only
    rw [writeSize_q_unchanged e.cpu.mem (a.out + 8) 24#64 hfit_off8 p hnw8]
    exact hadm_base.memory p
  have hrax10 : (s10.regs.get .rax).toNat = 0 := by
    rw [hs10_eq]; dsimp only
    rw [regs_set_ne _ .rsp .rax (by decide), hs9_eq]; dsimp only
    rw [regs_set_same]; rfl
  have hcalls_nil : calls e (observe e.cpu (tr_full.map Prod.snd)) = [] := by
    apply calls_eq_nil_of_no_call
    intro x hx
    rw [hobs_full] at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · rw [hobs_pre] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [isCall, i0, i1, i2]
    · have hmem := observe_mem_snd hx
      rw [hmap_loop] at hmem
      exact (loopInstrs_no_call_ret a.preset m a.committeeBits 0 (maxCommitteesPerSlot a.preset) _ hmem).2
    · rw [hobs_post] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isCall, i11, i12, i13, i14, i15, i16]
  have hstk_eq : stackUse e (observe e.cpu (tr_full.map Prod.snd)) = 8 := by
    apply stackUse_eq_of_const
    · intro x hx
      have hrsp_x : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hobs_full] at hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · rw [hobs_pre] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · rfl
          · rw [hs1_regs]
          · exact hs2_rsp
        · exact (hrsp_loop x hx).trans hs3_rsp
        · rw [hobs_post] at hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hs4_rsp'
          · rw [hs5_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs4_rsp']
          · rw [hs6_eq]; dsimp only; rw [regs_set_ne _ .rdx .rsp (by decide), hs5_eq]; dsimp only
            rw [regs_set_ne _ .rax .rsp (by decide), hs4_rsp']
          · exact hs7_rsp
          · rw [hs8_regs, hs7_rsp]
          · exact hs9_rsp
      rw [hrsp_x, BitVec.add_comm _ 8, BitVec.add_sub_cancel]; rfl
    · rw [hobs_full, hobs_pre]
      simp
  have hs5_df : s5.flags.df = false := by rw [hs5_eq]; exact hs4_df
  have hs6_df : s6.flags.df = false := by rw [hs6_eq]; dsimp only; simp [Flags.sub]; exact hs5_df
  have hs7_df : s7.flags.df = false := by
    rw [hs7_raw]
    change (X86.step ⟨.shift .shr .q (.reg .rdx) (.imm8 3#8), 4⟩ s6).flags.df = false
    rw [hs7_step]; dsimp only
    rw [show Flags.shiftCount .q 3#8 = 3 by decide]
    unfold Flags.shiftFlags
    simp [Flags.fromResult]; exact hs6_df
  have hs8_df : s8.flags.df = false := by rw [hs8_eq]; exact hs7_df
  have hs9_df : s9.flags.df = false := by rw [hs9_eq]; dsimp only; simp [Flags.logic]; exact hs8_df
  have hret_s10 : Returned e s10 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hret8' : s8.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
        rwa [hs8_regs, hs7_rsp] at hret8
      rw [hs10_eq]; dsimp only; rw [hs9_mem, hs9_rsp]; exact hret8'
    · rw [hs10_eq]; dsimp only; rw [regs_set_same, hs9_rsp]
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      rw [hs10_eq]; dsimp only
      have hnrsp : GPR.rsp ≠ g := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hnrax : GPR.rax ≠ g := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [regs_set_ne _ .rsp g hnrsp, hs9_eq]; dsimp only
      rw [regs_set_ne _ .rax g hnrax, hs8_regs]
      exact hs7_saved g hg
    · rw [hs10_eq]; exact hs9_df
  exact ⟨s1, s4, s7, s8, s10, tr_full, hrun_full, hclos_full, hmap_full, hacc_full,
    hunchanged_fn, by rw [hs1_eq], hs7_mem, by rw [hs8_eq], hmem_s10,
    hs4_entries,
    hs4_out',
    hrax10, hcalls_nil, hstk_eq, hret_s10⟩

private theorem eval_fn_exec (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ s10 tr_full,
      Run e.fetch e.cpu tr_full s10 ∧
      closes 0 tr_full = true ∧
      tr_full.map Prod.snd = fullInstrs a.preset m a.committeeBits ∧
      accessList (observe e.cpu (tr_full.map Prod.snd)) = fullAccesses a m (e.cpu.regs.get .rsp) ∧
      (∀ p, ¬spec.writable m a p → s10.mem.read p = m p) ∧
      (s10.regs.get .rax).toNat = 0 ∧
      HoldsU64 (fun p => s10.mem.read p) a.out (u64At m a.out) ∧
      listOffset (fun p => s10.mem.read p) a.out = 24 ∧
      listCount (fun p => s10.mem.read p) a.out = (ref a.preset m a.committeeBits).length ∧
      (∀ i : Fin (ref a.preset m a.committeeBits).length,
        HoldsU64 (fun p => s10.mem.read p) (a.out + 24 + 8 * i.val)
          (ref a.preset m a.committeeBits)[i].toNat) ∧
      calls e (observe e.cpu (tr_full.map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu (tr_full.map Prod.snd)) = 8 ∧
      Returned e s10 := by
  obtain ⟨s1, s4, s7, s8, s10, tr_full, hrun_full, hclos_full, hmap_full, hacc_full,
    hunchanged_fn, hs1_mem, hs7_mem, hs8_mem, hmem_s10, hs4_entries, hs4_out,
    hrax10, hcalls_nil, hstk_eq, hret_s10⟩ := eval_fn_trace e m a hent hadm
  obtain ⟨himg, hcan_cb, hadm_base, hbound⟩ := hadm
  have hent_unfolded : a.out % 8 = 0 ∧ Fits a.committeeBits (committeeBitsBytes a.preset) ∧
      Fits a.out (outMinBytes a.preset) ∧
      Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset) := hent
  obtain ⟨hout_al, hcb_fit, hout_fit, hapart⟩ := hent_unfolded
  let cols := collectIndices m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_le : cols.length ≤ maxCommitteesPerSlot a.preset :=
    collectIndices_length_le m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
  have hcols_lt64 : cols.length ≤ 64 := Nat.le_trans hcols_le (maxCommittees_le_64 a.preset)
  have hfit_off8 : Fits (a.out + 8) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hfit_off16 : Fits (a.out + 16) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hlen_eq : (ref a.preset m a.committeeBits).length = cols.length := by
    have := congrArg List.length (ref_toNat_eq_collectIndices a.preset m a.committeeBits)
    simpa [List.length_map] using this
  have hsz_same : HoldsU64 (fun p => s10.mem.read p) a.out (u64At m a.out) := by
    refine ⟨u64At_lt m a.out, ?_⟩
    unfold u64At
    apply readLE_eq_of_agree
    intro k hk
    have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + k)) := by
      intro hw; unfold Within addr at hw
      have ha : a.out + k < 2 ^ 64 := by unfold Fits at hout_fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
    have hnw8 : ¬Within (a.out + 8) 8 (addr (a.out + k)) := by
      intro hw; unfold Within addr at hw
      have ha : a.out + k < 2 ^ 64 := by unfold Fits at hout_fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
    have hnw_loop : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) (addr (a.out + k)) := by
      intro hw; unfold Within addr at hw
      have ha : a.out + k < 2 ^ 64 := by unfold Fits at hout_fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
    rw [hmem_s10, hs8_mem]
    rw [writeSize_q_unchanged s7.mem (a.out + 16) (BitVec.ofNat 64 cols.length) hfit_off16 _ hnw16]
    rw [hs7_mem, hs4_out _ hnw_loop, hs1_mem]
    rw [writeSize_q_unchanged e.cpu.mem (a.out + 8) 24#64 hfit_off8 _ hnw8]
    exact hadm_base.memory _
  have hoff_eq : listOffset (fun p => s10.mem.read p) a.out = 24 := by
    unfold listOffset u64At
    have hag : readLE (fun p => s10.mem.read p) (a.out + 8) 8 =
        readLE (fun p => s1.mem.read p) (a.out + 8) 8 := by
      apply readLE_eq_of_agree
      intro k hk
      have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + 8 + k)) := by
        intro hw; unfold Within addr at hw
        have ha : a.out + 8 + k < 2 ^ 64 := by unfold Fits at hfit_off8; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
      have hnw_loop : ¬Within (a.out + 24 + 8 * 0) (8 * cols.length) (addr (a.out + 8 + k)) := by
        intro hw; unfold Within addr at hw
        have ha : a.out + 8 + k < 2 ^ 64 := by unfold Fits at hfit_off8; omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
      rw [hmem_s10, hs8_mem]
      rw [writeSize_q_unchanged s7.mem (a.out + 16) (BitVec.ofNat 64 cols.length) hfit_off16 _ hnw16]
      rw [hs7_mem, hs4_out _ hnw_loop]
    rw [hag, hs1_mem]
    rw [readLE_writeSize_q_same e.cpu.mem (a.out + 8) 24#64 hfit_off8]
    rfl
  have hcnt_eq : listCount (fun p => s10.mem.read p) a.out =
      (ref a.preset m a.committeeBits).length := by
    rw [hlen_eq]
    unfold listCount u64At
    rw [hmem_s10, hs8_mem]
    rw [readLE_writeSize_q_same s7.mem (a.out + 16) (BitVec.ofNat 64 cols.length) hfit_off16,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmap_cols : (ref a.preset m a.committeeBits).map UInt64.toNat = cols :=
    ref_toNat_eq_collectIndices a.preset m a.committeeBits
  have hget_eq : ∀ {l1 l2 : List Nat}, l1 = l2 →
      ∀ (k : Nat) (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k] = l2[k] := by
    rintro l1 _ rfl k hk1 hk2; rfl
  have hentries_eq : ∀ i : Fin (ref a.preset m a.committeeBits).length,
      HoldsU64 (fun p => s10.mem.read p) (a.out + 24 + 8 * i.val)
        (ref a.preset m a.committeeBits)[i].toNat := by
    intro i
    have hilt : i.val < cols.length := hlen_eq ▸ i.isLt
    have hget : (ref a.preset m a.committeeBits)[i].toNat = cols[i.val] := by
      have h1 := hget_eq hmap_cols i.val (by simp [i.isLt]) hilt
      simpa using h1
    rw [hget]
    refine ⟨?_, ?_⟩
    · have hbd := collectIndices_mem_bounds m a.committeeBits 0 (maxCommitteesPerSlot a.preset)
        cols[i.val] (List.getElem_mem hilt)
      have hmax64 := maxCommittees_le_64 a.preset
      omega
    · unfold u64At
      have hag : readLE (fun p => s10.mem.read p) (a.out + 24 + 8 * i.val) 8 =
          readLE (fun p => s4.mem.read p) (a.out + 24 + 8 * i.val) 8 := by
        apply readLE_eq_of_agree
        intro k hk
        have hnw16 : ¬Within (a.out + 16) 8 (addr (a.out + 24 + 8 * i.val + k)) := by
          intro hw; unfold Within addr at hw
          have ha : a.out + 24 + 8 * i.val + k < 2 ^ 64 := by
            unfold Fits at hout_fit
            let iv : Nat := i.val
            have hiv : iv < maxCommitteesPerSlot a.preset := by omega
            change a.out + 24 + 8 * iv + k < 2 ^ 64
            cases hpr : a.preset <;> simp only [outMinBytes_eq, maxCommitteesPerSlot_eq, hpr] at hout_fit hiv <;> omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at hw; omega
        rw [hmem_s10, hs8_mem]
        rw [writeSize_q_unchanged s7.mem (a.out + 16) (BitVec.ofNat 64 cols.length) hfit_off16 _ hnw16,
          hs7_mem]
      rw [hag]
      exact hs4_entries ⟨i.val, hilt⟩
  exact ⟨s10, tr_full, hrun_full, hclos_full, hmap_full, hacc_full,
    hunchanged_fn, hrax10, hsz_same, hoff_eq, hcnt_eq, hentries_eq,
    hcalls_nil, hstk_eq, hret_s10⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    ∃ f tr,
      Run e.fetch e.cpu tr f ∧
      closes 0 tr = true ∧
      tr.map Prod.snd = fullInstrs a.preset m a.committeeBits ∧
      accessList (observe e.cpu (tr.map Prod.snd)) = fullAccesses a m (e.cpu.regs.get .rsp) ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f tr) ∧
      Returned e f := by
  obtain ⟨s10, tr_full, hrun_full, hclos_full, hmap_full, hacc_full,
    hunchanged_fn, hrax10, hsz_same, hoff_eq, hcnt_eq, hentries_eq,
    hcalls_nil, hstk_eq, hret_s10⟩ :=
    eval_fn_exec e m a hent hadm
  obtain ⟨himg, hcan_cb, hadm_base, hbound⟩ := hadm
  have hbound8 : e.bound = 8 := by rw [hbound]; cases a.preset <;> rfl
  have hent_unfolded : a.out % 8 = 0 ∧ Fits a.committeeBits (committeeBitsBytes a.preset) ∧
      Fits a.out (outMinBytes a.preset) ∧
      Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset) := hent
  obtain ⟨hout_al, hcb_fit, hout_fit, hapart⟩ := hent_unfolded
  have hfit_off8 : Fits (a.out + 8) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off8 : ∀ p, Within (a.out + 8) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  have hfit_off16 : Fits (a.out + 16) 8 := by
    unfold Fits at hout_fit ⊢; cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at hout_fit <;> omega
  have hwithin_off16 : ∀ p, Within (a.out + 16) 8 p → spec.writable m a p := by
    intro p hp; dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]; unfold Within at hp ⊢
    cases hpr : a.preset <;> simp [outMinBytes_eq, hpr] at * <;> omega
  refine ⟨s10, tr_full, hrun_full, hclos_full, hmap_full, hacc_full, ?_, hret_s10⟩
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
    · exact ⟨hrax10, hsz_same, hoff_eq, hcnt_eq, hentries_eq⟩
    · -- writes
      intro p hp
      dsimp only [project] at hp
      unfold dataBytes at hp
      rw [hacc_full] at hp
      simp only [fullAccesses, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨acc, ⟨hacc, hwl⟩, hp_addr⟩, _⟩
      rcases hacc with (rfl | hloop) | (rfl | rfl)
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨j, hj, rfl⟩
        left
        apply hwithin_off8
        unfold Within addr
        have hlt : a.out + 8 + j < 2 ^ 64 := by unfold Fits at hfit_off8; omega
        have hlt0 : a.out + 8 < 2 ^ 64 := by unfold Fits at hfit_off8; omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt hlt]
        omega
      · left
        exact loopAccesses_writes_subset a m 0 (maxCommitteesPerSlot a.preset) 0 acc
          (Nat.le_of_eq (Nat.zero_add _)) (Nat.zero_le _) hout_fit hloop (by simpa using hwl) p hp_addr
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨j, hj, rfl⟩
        left
        apply hwithin_off16
        unfold Within addr
        have hlt : a.out + 16 + j < 2 ^ 64 := by unfold Fits at hfit_off16; omega
        have hlt0 : a.out + 16 < 2 ^ 64 := by unfold Fits at hfit_off16; omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
          Nat.mod_eq_of_lt hlt]
        omega
      · simp at hwl
    · -- reads
      intro p hp
      dsimp only [project] at hp
      unfold dataBytes at hp
      rw [hacc_full] at hp
      simp only [fullAccesses, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨⟨acc, ⟨hacc, hrl⟩, hp_addr⟩, hnot⟩
      rcases hacc with (rfl | hloop) | (rfl | rfl)
      · simp at hrl
      · left
        exact loopAccesses_reads_subset a m 0 (maxCommitteesPerSlot a.preset) 0 acc
          (Nat.le_of_eq (Nat.zero_add _)) hcb_fit hloop (by simpa using hrl) p hp_addr
      · simp at hrl
      · simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp_addr
        rcases hp_addr with ⟨j, hj, rfl⟩
        have hst : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
          stack_slot_of_add hbound8 hadm_base.stackFits hj
        simp [hst] at hnot
    · -- unchanged
      intro p hnw _ _
      exact hunchanged_fn p hnw
    · -- rollback
      intro hne
      exact absurd hrax10 hne
    · -- noFailedEffects
      intro _; rfl
    · -- calls
      intro c hc
      dsimp only [project] at hc
      rw [hcalls_nil] at hc
      cases hc
    · -- stack
      dsimp only [project]
      rw [hstk_eq, ← hbound, hbound8]
      exact Nat.le_refl _
    · -- steps
      dsimp only [project]
      have hlen : tr_full.length = (tr_full.map Prod.snd).length := (List.length_map _).symm
      rw [hlen, hmap_full]
      exact fullInstrs_length_le a.preset m a.committeeBits
    · -- effects
      rfl

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent hadm
  obtain ⟨f, tr, hrun, hclos, _, _, hguar, hret⟩ := eval_fn e m a hent hadm
  refine ⟨⟨f, project e f tr, tr, hrun, hclos, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hrun', hclos', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hclos' hrun hclos
  rw [hproj]
  exact ⟨hguar, hret⟩

private theorem loopInstrs_eq_of_bits_eq (p : Preset) (m1 m2 : Lantern.Reference.Memory) (cb : Nat) :
    ∀ idx rem, idx + rem ≤ maxCommitteesPerSlot p →
      (∀ i < maxCommitteesPerSlot p, bitAt m1 cb i = bitAt m2 cb i) →
      loopInstrs p m1 cb idx rem = loopInstrs p m2 cb idx rem := by
  intro idx rem
  induction rem generalizing idx with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro hsum hbits
    have hidx := hbits idx (by omega)
    simp only [loopInstrs, hidx]
    rw [ih (idx + 1) (by omega) hbits]

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 hadm1 hadm2 hpub hnonsec hex1 hex2
  change Env at e₁ e₂
  obtain ⟨f1', tr1', hrun1', hclos1', hmap1', hacc1', _, _⟩ := eval_fn e₁ m₁ a hent1 hadm1
  obtain ⟨f2', tr2', hrun2', hclos2', hmap2', hacc2', _, _⟩ := eval_fn e₂ m₂ a hent2 hadm2
  rcases hex1 with ⟨tr1, hrun1, hclos1, rfl⟩
  rcases hex2 with ⟨tr2, hrun2, hclos2, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hclos1 hrun1' hclos1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hclos2 hrun2' hclos2'
  have hent1_u : a.out % 8 = 0 ∧ Fits a.committeeBits (committeeBitsBytes a.preset) ∧
      Fits a.out (outMinBytes a.preset) ∧
      Apart a.committeeBits (committeeBitsBytes a.preset) a.out (outMinBytes a.preset) := hent1
  have hcb_fit := hent1_u.2.1
  have hbits_eq : ∀ i < maxCommitteesPerSlot a.preset,
      bitAt m₁ a.committeeBits i = bitAt m₂ a.committeeBits i := by
    intro i hi
    have hdiv := idx_div_8_lt a.preset i hi
    have hwithin : spec.readable m₁ a (addr (a.committeeBits + i / 8)) := by
      dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]
      unfold Within addr
      have hlt : a.committeeBits + i / 8 < 2 ^ 64 := by unfold Fits at hcb_fit; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    have hm_eq := hnonsec (addr (a.committeeBits + i / 8)) hwithin (fun h => h)
    simp only [bitAt, hm_eq]
  have hloop_eq := loopInstrs_eq_of_bits_eq a.preset m₁ m₂ a.committeeBits 0 (maxCommitteesPerSlot a.preset)
    (by omega) hbits_eq
  have hfull_eq : fullInstrs a.preset m₁ a.committeeBits = fullInstrs a.preset m₂ a.committeeBits := by
    simp only [fullInstrs, hloop_eq]
  rcases hpub with ⟨hb, ht, _, hbd, _, hrsp, _⟩
  have hacc_eq : fullAccesses a m₁ (e₁.cpu.regs.get .rsp) = fullAccesses a m₂ (e₂.cpu.regs.get .rsp) := by
    have hl_eq := loopAccesses_eq_of_bits_eq a m₁ m₂ 0 (maxCommitteesPerSlot a.preset) 0
      (by omega) hbits_eq
    simp only [fullAccesses, hl_eq, hrsp]
  have hpred_eq : ∀ p,
      (!(decide (stack e₁ p)) && !(decide (code e₁ p))) =
      (!(decide (stack e₂ p)) && !(decide (code e₂ p))) := by
    intro p
    have hst : stack e₁ p ↔ stack e₂ p := by
      simp only [stack, stackLow, hrsp, hbd]
    have hcd : code e₁ p ↔ code e₂ p := by
      simp only [code, hb, ht]
    have hs_dec : decide (stack e₁ p) = decide (stack e₂ p) := by
      by_cases h : stack e₁ p
      · simp [h, hst.mp h]
      · simp [h, mt hst.mpr h]
    have hc_dec : decide (code e₁ p) = decide (code e₂ p) := by
      by_cases h : code e₁ p
      · simp [h, hcd.mp h]
      · simp [h, mt hcd.mpr h]
    rw [hs_dec, hc_dec]
  have hreads : dataBytes e₁ false (observe e₁.cpu (tr1.map Prod.snd)) =
      dataBytes e₂ false (observe e₂.cpu (tr2.map Prod.snd)) := by
    unfold dataBytes
    rw [hacc1', hacc2', hacc_eq]
    exact List.filter_congr fun p _ => hpred_eq p
  have hwrites : dataBytes e₁ true (observe e₁.cpu (tr1.map Prod.snd)) =
      dataBytes e₂ true (observe e₂.cpu (tr2.map Prod.snd)) := by
    unfold dataBytes
    rw [hacc1', hacc2', hacc_eq]
    exact List.filter_congr fun p _ => hpred_eq p
  have hfull_nc : ∀ (m0 : Lantern.Reference.Memory) x, x ∈ fullInstrs a.preset m0 a.committeeBits → isCall x = false := by
    intro m0 x hx
    simp only [fullInstrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | hlm) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · rfl
    · rfl
    · rfl
    · exact (loopInstrs_no_call_ret a.preset m0 a.committeeBits 0 (maxCommitteesPerSlot a.preset) x hlm).2
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have hcalls : calls e₁ (observe e₁.cpu (tr1.map Prod.snd)) =
      calls e₂ (observe e₂.cpu (tr2.map Prod.snd)) := by
    have hc1 : calls e₁ (observe e₁.cpu (tr1.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      have hm := observe_mem_snd hx
      rw [hmap1'] at hm
      exact hfull_nc m₁ x.2 hm
    have hc2 : calls e₂ (observe e₂.cpu (tr2.map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      have hm := observe_mem_snd hx
      rw [hmap2'] at hm
      exact hfull_nc m₂ x.2 hm
    rw [hc1, hc2]
  have hsteps : tr1.length = tr2.length := by
    have h1 : tr1.length = (tr1.map Prod.snd).length := (List.length_map _).symm
    have h2 : tr2.length = (tr2.map Prod.snd).length := (List.length_map _).symm
    rw [h1, h2, hmap1', hmap2', hfull_eq]
  exact ⟨hreads, hwrites, hcalls, rfl, hsteps⟩

private def nvBase : Val := 0x10000#64
private def nvRsp : Val := 0x40008#64
private def nvArgs : Args := { preset := .minimal, committeeBits := 0x20000, out := 0x30000 }
private def nvMem0 : Mem := mkCodeMem nvBase (presetBytes .minimal)

private theorem nv_hload : bytesLoaded (presetBytes .minimal) nvBase nvMem0 :=
  mkCodeMem_bytesLoaded nvBase (presetBytes .minimal)
    (by rw [presetBytes_size]; decide) (by rw [presetBytes_size]; decide)

private theorem nv_hret : canonical (nvMem0.readSize .q nvRsp) = true := by
  have hz : ({} : Mem).readSize .q nvRsp = 0#64 := rfl
  have hzero : ∀ j < 8, nvMem0.read (nvRsp + BitVec.ofNat 64 j) = ({} : Mem).read (nvRsp + BitVec.ofNat 64 j) := by
    intro j hj
    dsimp only [nvMem0, mkCodeMem, Mem.read]
    have hfind : List.find? (fun p => p.fst == nvRsp + BitVec.ofNat 64 j)
        (List.map (fun i => (nvBase + BitVec.ofNat 64 i.val, BitVec.ofNat 8 (presetBytes .minimal)[i.val].toNat))
          (List.finRange (presetBytes .minimal).size)) = none := by
      rw [List.find?_eq_none]
      intro ⟨a, b⟩ hab
      simp only [List.mem_map, List.mem_finRange] at hab
      rcases hab with ⟨k, _, hk⟩
      have ha : a = nvBase + BitVec.ofNat 64 k.val := congrArg Prod.fst hk.symm
      rw [ha]
      simp only [beq_iff_eq]
      intro heq
      have hklt : k.val < 56 := by simpa [presetBytes_size] using k.isLt
      have h1 : (nvBase + BitVec.ofNat 64 k.val).toNat = (nvRsp + BitVec.ofNat 64 j).toNat :=
        congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, nvBase, nvRsp] at h1
      omega
    have hfind' : List.find? (fun p => p.fst == nvRsp + BitVec.ofNat 64 j)
        (List.map (fun i => (nvBase + BitVec.ofNat 64 i.val, (presetBytes .minimal)[i.val].toBitVec))
          (List.finRange (presetBytes .minimal).size)) = none := by
      simpa [UInt8.toBitVec] using hfind
    simp [hfind']
  have hread0 : nvMem0.readSize .q nvRsp = ({} : Mem).readSize .q nvRsp := by
    have h8 := readN_eq_of_agree nvMem0 {} nvRsp 8 0 (fun j hj => by simpa using hzero j hj)
    simpa [Mem.readSize, Size.bytes] using h8
  rw [hread0, hz]; decide

private def nvRegs0 : Regs := { rsp := nvRsp, rdi := addr nvArgs.committeeBits, rsi := addr nvArgs.out }
private def nvCpu0 : Cpu := { regs := nvRegs0, rip := nvBase, mem := nvMem0 }
private def nvE : Env :=
  { base := nvBase
    textSize := 56
    fetch := fetchAt (presetBytes .minimal) (instrAt .minimal) nvBase
    loaded := bytesLoaded (presetBytes .minimal) nvBase
    valid := True
    calleeName := fun _ => ""
    cpu := nvCpu0
    authority := { readable := fun _ => True, writable := fun _ => True, executable := fun _ => True }
    bound := 8
    entryOffset := 0 }

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨nvE, fun p => nvMem0.read p, nvArgs, ?_, ?_⟩
  · refine ⟨by decide, by unfold Fits nvArgs committeeBitsBytes maxCommitteesPerSlot toEthLibPreset; decide,
      by unfold Fits nvArgs outMinBytes maxCommitteesPerSlot toEthLibPreset; decide,
      Or.inl (by unfold nvArgs committeeBitsBytes maxCommitteesPerSlot toEthLibPreset; decide)⟩
  · have harg0 : nvE.cpu.regs.get .rdi = addr nvArgs.committeeBits := rfl
    have harg1 : nvE.cpu.regs.get .rsi = addr nvArgs.out := rfl
    have hrsp : nvE.cpu.regs.get .rsp = nvRsp := rfl
    have hbase : nvE.base = nvBase := rfl
    have htsz : nvE.textSize = 56 := rfl
    have hbd : nvE.bound = 8 := rfl
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun j hj => ?_, ?_, rfl⟩
    · rw [committeeBitsBytes_eq nvArgs.preset] at hj
      have hj0 : j = 0 := by dsimp [nvArgs] at hj; omega
      subst hj0; decide
    · refine
        { valid := trivial
          loaded := nv_hload
          live := rfl
          pc := rfl
          memory := fun _ => rfl
          argCount := by simp [argsList, GetCommitteeIndices.argsList]
          argFit := by simp [argsList, GetCommitteeIndices.argsList, nvArgs]
          argValues := fun i hi => by
            simp only [argsList, GetCommitteeIndices.argsList, List.length_cons, List.length_nil] at hi
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simpa [sysvArgRegs, argsList, GetCommitteeIndices.argsList] using harg0
            · simpa [sysvArgRegs, argsList, GetCommitteeIndices.argsList] using harg1
          direction := rfl
          aligned := by rw [hrsp]; decide
          stackFits := by rw [hbd, hrsp]; decide
          returnCanonical := nv_hret
          stackApart := fun p hp => by
            have hp' : (p - 0x40008#64).toNat < 8 := by
              simpa [stack, stackLow, hbd, hrsp, nvRsp] using hp
            refine ⟨?_, ?_, ?_⟩
            · unfold code; rw [hbase, htsz]; simp [nvBase]; bv_omega
            · dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, readable]
              rw [committeeBitsBytes_eq nvArgs.preset]
              unfold Within nvArgs; dsimp only
              bv_omega
            · dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable]
              rw [outMinBytes_eq nvArgs.preset]
              unfold Within nvArgs; dsimp only
              bv_omega
          dataApart := fun p hp hc => by
            dsimp only [spec, Lantern.Reference.GetCommitteeIndices.spec, writable] at hp
            rw [outMinBytes_eq nvArgs.preset] at hp
            unfold Within nvArgs at hp; dsimp only at hp
            unfold code at hc; rw [hbase, htsz] at hc; simp [nvBase] at hc; bv_omega
          codePerm := fun _ _ => ⟨trivial, trivial⟩
          stackPerm := fun _ _ => ⟨trivial, trivial⟩
          readPerm := fun _ _ => trivial
          writePerm := fun _ _ => ⟨trivial, trivial⟩ }

end Lantern.Proofs.X86_64.lantern_get_committee_indices

namespace Lantern.X86_64.lantern_get_committee_indices

abbrev machine : Lantern.Contract.Machine Lantern.Reference.GetCommitteeIndices.Args :=
  Lantern.Proofs.X86_64.lantern_get_committee_indices.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.GetCommitteeIndices.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_get_committee_indices.stepBound

theorem equal : Lantern.Reference.GetCommitteeIndices.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_get_committee_indices.equal

theorem publicTrace : Lantern.Reference.GetCommitteeIndices.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_get_committee_indices.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.GetCommitteeIndices.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_get_committee_indices.nonVacuity

end Lantern.X86_64.lantern_get_committee_indices
