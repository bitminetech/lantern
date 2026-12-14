import LanternProofs.X86_64.lantern_base64url.Decode
import LanternProofs.X86_64.Contract
import X86.Theorems

/-!
Exact decoded instruction listings and `X86.step` lemmas for `lantern_base64url` on x86-64.
-/
namespace Lantern.Proofs.X86_64.lantern_base64url

open X86
open Lantern.Models.X86_64

def validBase (base : Val) : Prop :=
  base.toNat + textSize ≤ 2 ^ 64 ∧
  ∀ off ≤ textSize, canonical (base + BitVec.ofNat 64 off) = true

def loaded (base : Val) (mem : Mem) : Prop :=
  (∀ j < codeSize, mem.read (base + BitVec.ofNat 64 j) = imageByte j) ∧
  (∀ k (hk : k < 64), mem.read (base + BitVec.ofNat 64 (rodataOff + k)) =
    (Lantern.Reference.Base64Url.alphabet[k]'(by rw [Lantern.Reference.Base64Url.alphabet_size]; exact hk)).toBitVec)

def fixEnv (e : Lantern.Proofs.X86_64.Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.textSize = textSize ∧
  e.fetch = fetch e.base ∧
  e.loaded = loaded e.base ∧
  e.valid = validBase e.base

theorem fetch_at {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (hvalid : validBase base)
    (hload : loaded base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hoff : off < codeSize)
    (hdec : decodeAt codeBytes off = some i)
    (hfit : off + i.len ≤ codeSize) :
    fetch base s = some i := by
  have hct : codeSize ≤ textSize := by decide
  have hsub : (s.rip - base).toNat = off := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hvalid.1; omega)]
  have hbytes : ((List.range i.len).all fun k =>
      s.mem.read (s.rip + BitVec.ofNat 64 k) == imageByte (off + k)) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add, hload.1 (off + k) (by omega)]
    simp
  unfold fetch
  rw [hsub]
  simp only [hoff, hdec, hfit, hbytes, guard, ite_true, pure, bind, Option.bind]

/-! ## Decoded instruction table at every offset of `codeBytes` -/

def i00 : Instr := ⟨.lea .q .r9 { ripRel := true, disp := 185 }, 7⟩
def i07 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm 3), 4⟩
def i0b : Instr := ⟨.jcc .b 0x5e, 2⟩
def i0d : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
def i10 : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 16), 3⟩
def i13 : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩
def i17 : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩
def i1a : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩
def i1c : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 2 }), 4⟩
def i20 : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩
def i22 : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 3), 4⟩
def i26 : Instr := ⟨.bin .sub .q (.reg .rsi) (.imm 3), 4⟩
def i2a : Instr := ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
def i2c : Instr := ⟨.shift .shr .d (.reg .rcx) (.imm8 18), 3⟩
def i2f : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩
def i34 : Instr := ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩
def i37 : Instr := ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
def i39 : Instr := ⟨.shift .shr .d (.reg .rcx) (.imm8 12), 3⟩
def i3c : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 63), 3⟩
def i3f : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩
def i44 : Instr := ⟨.mov .b (.mem { base := some .rdx, disp := 1 }) (.reg .r8), 4⟩
def i48 : Instr := ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
def i4a : Instr := ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩
def i4d : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 63), 3⟩
def i50 : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩
def i55 : Instr := ⟨.mov .b (.mem { base := some .rdx, disp := 2 }) (.reg .r8), 4⟩
def i59 : Instr := ⟨.bin .and .d (.reg .rax) (.imm 63), 3⟩
def i5c : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩
def i61 : Instr := ⟨.mov .b (.mem { base := some .rdx, disp := 3 }) (.reg .r8), 4⟩
def i65 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 4), 4⟩
def i69 : Instr := ⟨.jmp (.rel 0xffffffffffffff9c#64), 2⟩

def i6b : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
def i6e : Instr := ⟨.jcc .e 0x4e, 2⟩
def i70 : Instr := ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
def i73 : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 16), 3⟩
def i76 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩
def i7a : Instr := ⟨.jcc .b 0x09, 2⟩
def i7c : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩
def i80 : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩
def i83 : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩
def i85 : Instr := ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
def i87 : Instr := ⟨.shift .shr .d (.reg .rcx) (.imm8 18), 3⟩
def i8a : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩
def i8f : Instr := ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩
def i92 : Instr := ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
def i94 : Instr := ⟨.shift .shr .d (.reg .rcx) (.imm8 12), 3⟩
def i97 : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 63), 3⟩
def i9a : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rcx, scale := .s1 }), 5⟩
def i9f : Instr := ⟨.mov .b (.mem { base := some .rdx, disp := 1 }) (.reg .r8), 4⟩
def ia3 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 2), 4⟩
def ia7 : Instr := ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩
def iab : Instr := ⟨.jcc .b 0x11, 2⟩
def iad : Instr := ⟨.shift .shr .d (.reg .rax) (.imm8 6), 3⟩
def ib0 : Instr := ⟨.bin .and .d (.reg .rax) (.imm 63), 3⟩
def ib3 : Instr := ⟨.movx .zero .d .b .r8 (.mem { base := some .r9, index := some .rax, scale := .s1 }), 5⟩
def ib8 : Instr := ⟨.mov .b (.mem { base := some .rdx }) (.reg .r8), 3⟩
def ibb : Instr := ⟨.un .inc .q (.reg .rdx), 3⟩
def ibe : Instr := ⟨.ret, 1⟩

theorem d00 : decodeAt codeBytes 0x00 = some i00 := by decide +kernel
theorem d07 : decodeAt codeBytes 0x07 = some i07 := by decide +kernel
theorem d0b : decodeAt codeBytes 0x0b = some i0b := by decide +kernel
theorem d0d : decodeAt codeBytes 0x0d = some i0d := by decide +kernel
theorem d10 : decodeAt codeBytes 0x10 = some i10 := by decide +kernel
theorem d13 : decodeAt codeBytes 0x13 = some i13 := by decide +kernel
theorem d17 : decodeAt codeBytes 0x17 = some i17 := by decide +kernel
theorem d1a : decodeAt codeBytes 0x1a = some i1a := by decide +kernel
theorem d1c : decodeAt codeBytes 0x1c = some i1c := by decide +kernel
theorem d20 : decodeAt codeBytes 0x20 = some i20 := by decide +kernel
theorem d22 : decodeAt codeBytes 0x22 = some i22 := by decide +kernel
theorem d26 : decodeAt codeBytes 0x26 = some i26 := by decide +kernel
theorem d2a : decodeAt codeBytes 0x2a = some i2a := by decide +kernel
theorem d2c : decodeAt codeBytes 0x2c = some i2c := by decide +kernel
theorem d2f : decodeAt codeBytes 0x2f = some i2f := by decide +kernel
theorem d34 : decodeAt codeBytes 0x34 = some i34 := by decide +kernel
theorem d37 : decodeAt codeBytes 0x37 = some i37 := by decide +kernel
theorem d39 : decodeAt codeBytes 0x39 = some i39 := by decide +kernel
theorem d3c : decodeAt codeBytes 0x3c = some i3c := by decide +kernel
theorem d3f : decodeAt codeBytes 0x3f = some i3f := by decide +kernel
theorem d44 : decodeAt codeBytes 0x44 = some i44 := by decide +kernel
theorem d48 : decodeAt codeBytes 0x48 = some i48 := by decide +kernel
theorem d4a : decodeAt codeBytes 0x4a = some i4a := by decide +kernel
theorem d4d : decodeAt codeBytes 0x4d = some i4d := by decide +kernel
theorem d50 : decodeAt codeBytes 0x50 = some i50 := by decide +kernel
theorem d55 : decodeAt codeBytes 0x55 = some i55 := by decide +kernel
theorem d59 : decodeAt codeBytes 0x59 = some i59 := by decide +kernel
theorem d5c : decodeAt codeBytes 0x5c = some i5c := by decide +kernel
theorem d61 : decodeAt codeBytes 0x61 = some i61 := by decide +kernel
theorem d65 : decodeAt codeBytes 0x65 = some i65 := by decide +kernel
theorem d69 : decodeAt codeBytes 0x69 = some i69 := by decide +kernel
theorem d6b : decodeAt codeBytes 0x6b = some i6b := by decide +kernel
theorem d6e : decodeAt codeBytes 0x6e = some i6e := by decide +kernel
theorem d70 : decodeAt codeBytes 0x70 = some i70 := by decide +kernel
theorem d73 : decodeAt codeBytes 0x73 = some i73 := by decide +kernel
theorem d76 : decodeAt codeBytes 0x76 = some i76 := by decide +kernel
theorem d7a : decodeAt codeBytes 0x7a = some i7a := by decide +kernel
theorem d7c : decodeAt codeBytes 0x7c = some i7c := by decide +kernel
theorem d80 : decodeAt codeBytes 0x80 = some i80 := by decide +kernel
theorem d83 : decodeAt codeBytes 0x83 = some i83 := by decide +kernel
theorem d85 : decodeAt codeBytes 0x85 = some i85 := by decide +kernel
theorem d87 : decodeAt codeBytes 0x87 = some i87 := by decide +kernel
theorem d8a : decodeAt codeBytes 0x8a = some i8a := by decide +kernel
theorem d8f : decodeAt codeBytes 0x8f = some i8f := by decide +kernel
theorem d92 : decodeAt codeBytes 0x92 = some i92 := by decide +kernel
theorem d94 : decodeAt codeBytes 0x94 = some i94 := by decide +kernel
theorem d97 : decodeAt codeBytes 0x97 = some i97 := by decide +kernel
theorem d9a : decodeAt codeBytes 0x9a = some i9a := by decide +kernel
theorem d9f : decodeAt codeBytes 0x9f = some i9f := by decide +kernel
theorem da3 : decodeAt codeBytes 0xa3 = some ia3 := by decide +kernel
theorem da7 : decodeAt codeBytes 0xa7 = some ia7 := by decide +kernel
theorem dab : decodeAt codeBytes 0xab = some iab := by decide +kernel
theorem dad : decodeAt codeBytes 0xad = some iad := by decide +kernel
theorem db0 : decodeAt codeBytes 0xb0 = some ib0 := by decide +kernel
theorem db3 : decodeAt codeBytes 0xb3 = some ib3 := by decide +kernel
theorem db8 : decodeAt codeBytes 0xb8 = some ib8 := by decide +kernel
theorem dbb : decodeAt codeBytes 0xbb = some ibb := by decide +kernel
theorem dbe : decodeAt codeBytes 0xbe = some ibe := by decide +kernel

/-! ## Step characterization lemmas -/

theorem readSize_b_eq (m : Mem) (a : Val) :
    m.readSize .b a = (m.read a).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

private theorem zext_b_mask : ∀ (b : BitVec 8),
    (b.setWidth 64 &&& 255#64 &&& 4294967295#64) = b.setWidth 64 := by
  decide

theorem writeView_d_zext_b (old : Val) (b : BitVec 8) :
    Value.writeView .d old (Value.zext .b (b.setWidth 64)) = b.setWidth 64 := by
  simp only [Value.writeView, Value.zext, Value.trunc, Size.mask]
  exact zext_b_mask b

theorem step_movzx_d_b (s : Cpu) (live : s.ms = none) (r : GPR) (ea : Ea) (len : Nat)
    (hl : ea.lock = false) :
    X86.step ⟨.movx .zero .d .b r (.mem ea), len⟩ s =
      { s with
        regs := s.regs.set r ((s.mem.read (ea.addr s (s.rip + BitVec.ofNat 64 len))).setWidth 64),
        rip := s.rip + BitVec.ofNat 64 len } := by
  have h1 : s.mem.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 len)) =
      (s.mem.read (ea.addr s (s.rip + BitVec.ofNat 64 len))).setWidth 64 :=
    readSize_b_eq _ _
  have h2 : Value.writeView .d (s.regs.get r)
      (Value.zext .b ((s.mem.read (ea.addr s (s.rip + BitVec.ofNat 64 len))).setWidth 64)) =
      (s.mem.read (ea.addr s (s.rip + BitVec.ofNat 64 len))).setWidth 64 :=
    writeView_d_zext_b _ _
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    hl, Op.lockIllegal, h1, h2]

theorem step_add_reg_imm (sz : Size) (r : GPR) (v : Val) (h : Live s) :
    X86.step ⟨.bin .add sz (.reg r) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView sz (s.regs.get r)
          (Flags.addResult sz (s.getReg sz r) (Value.trunc sz v))),
        flags := Flags.add sz (s.getReg sz r) (Value.trunc sz v) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.getReg, wellFormed2, Operand.isMem, Op.lockIllegal]

theorem step_ret (len : Nat) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step ⟨.ret, len⟩ s =
      { s with
        regs := s.regs.set .rsp (s.regs.get .rsp + 8),
        rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  simp [X86.step, Cpu.stopped, h, Cpu.readMem, Cpu.setReg, hc, Value.writeView, Op.lockIllegal]

end Lantern.Proofs.X86_64.lantern_base64url
