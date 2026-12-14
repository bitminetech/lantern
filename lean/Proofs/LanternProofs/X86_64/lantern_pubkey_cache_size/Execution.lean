import LanternReference.PubkeyCacheSize
import LanternModels.X86_64.lantern_pubkey_cache_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_pubkey_cache_size
open Lantern.Reference Lantern.Reference.PubkeyCacheSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def imageBytes (i : Nat) : ByteArray := if i = 0 then bytes0 else bytes1

theorem variantBytes (v : Variant) (hv : v ∈ variants) :
    imageBytes v.imageIdx = presetBytes v.preset := by
  have h : ∀ i : Fin variants.length,
      imageBytes variants[i.val].imageIdx = presetBytes variants[i.val].preset := by decide
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  rw [← he]
  exact h ⟨i, hi⟩

abbrev subSp : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
abbrev loadCount : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
def loadLimit (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.imm (addr (maxValidators p))), 10⟩
abbrev compare : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
abbrev branch : Instr := ⟨.jcc .a 23, 2⟩
abbrev multiply : Instr := ⟨.imulr .q .rax (.reg .rax) (some 152), 7⟩
def addFixed (p : Preset) : Instr := ⟨.bin .add .q (.reg .rax) (.imm (addr (fixedBytes p))), 6⟩
abbrev storeSize : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev failure : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev addSp : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

def immBytes (value count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofNat (value / 256 ^ i)

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, subSp, [0x48, 0x83, 0xec, 0x18]),
   (4, loadCount, [0x48, 0x8b, 0x07]),
   (7, loadLimit p, [0x48, 0xb9] ++ immBytes (maxValidators p) 8),
   (17, compare, [0x48, 0x39, 0xc8]),
   (20, branch, [0x77, 0x17]),
   (22, multiply, [0x48, 0x69, 0xc0, 0x98, 0, 0, 0]),
   (29, addFixed p, [0x48, 0x05] ++ immBytes (fixedBytes p) 4),
   (35, storeSize, [0x48, 0x89, 0x06]),
   (38, success, [0x31, 0xc0]),
   (40, addSp, [0x48, 0x83, 0xc4, 0x18]),
   (44, returnInst, [0xc3]),
   (45, failure, [0xb8, 0x04, 0, 0, 0]),
   (50, addSp, [0x48, 0x83, 0xc4, 0x18]),
   (54, returnInst, [0xc3])]

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  ((program p).find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding (p : Preset) :
    ((program p).flatMap fun row => row.2.2) = (presetBytes p).data.toList := by
  cases p <;> decide

theorem imageSize (p : Preset) : (presetBytes p).size = 55 := by cases p <;> decide

def Match (e : Env) (p : Preset) (f : Fork) : Prop :=
  (∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageBytes v.imageIdx = presetBytes p) ∧
  e.entryOffset = 0 ∧ e.textSize = (presetBytes p).size ∧ e.bound = 32 ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 11

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : Cpu}
    (hload : bytesLoaded (presetBytes p) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 55) : e.fetch s = some i := by
  rw [hm.2.2.2.2.2]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

private theorem imulLow (n : Nat) (hn : n < 2 ^ 63) :
    (Value.imulPair .q (addr n) 152).1 = addr (n * 152) := by
  have hn' : (addr n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmsb : Value.msb .q (addr n) = false := by
    unfold Value.msb Size.signBit
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64), BitVec.getElem_eq_testBit_toNat, hn']
    exact Nat.testBit_lt_two_pow hn
  simp only [Value.imulPair, Value.sval, uval_q, hmsb, hn', Size.bits,
    show Value.msb .q (152 : Val) = false by decide, show (152 : Val).toNat = 152 by decide,
    Bool.false_eq_true, ↓reduceIte]
  have hm : (n : Int) * ((152 : Nat) : Int) = ((n * 152 : Nat) : Int) := by simp [Int.natCast_mul]
  rw [hm, show (2 : Int) ^ (2 * 64) = ((2 ^ 128 : Nat) : Int) from by decide,
    ← Int.natCast_emod, Int.toNat_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

theorem max_lt_sign (p : Preset) : maxValidators p < 2 ^ 63 := by cases p <;> decide
theorem max_lt_word (p : Preset) : maxValidators p < 2 ^ 64 := by cases p <;> decide

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }

theorem stepSub (s : Cpu) (h : Live s) :
    step subSp s = next
      { put s .rsp (s.regs.get .rsp - 24) with flags := Flags.sub .q (s.regs.get .rsp) 24 s.flags } 4 := by
  rw [step_sub_reg_imm .q .rsp 24 h]
  simp [getReg_q, Value.writeView, Flags.subResult]

theorem stepLoad (s : Cpu) (h : Live s) :
    step loadCount s = next (put s .rax (s.mem.readSize .q (s.regs.get .rdi))) 3 := by
  rw [step_mov_reg_mem .q .rax _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem stepLimit (s : Cpu) (p : Preset) (h : Live s) :
    step (loadLimit p) s = next (put s .rcx (addr (maxValidators p))) 10 := by
  rw [loadLimit, step_mov_reg_imm .q .rcx _ h]
  simp [Value.writeView]

theorem stepCompare (s : Cpu) (h : Live s) :
    step compare s = next { s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags } 3 := by
  rw [step_cmp_reg_reg .q .rax .rcx h, getReg_q, getReg_q]
  rfl

theorem above (x y : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  unfold Cc.eval Flags.sub Flags.subCF Flags.fromResult Flags.subResult Value.isZero
  simp only [uval_q, trunc_q]
  by_cases he : x = y
  · subst y; simp
  · have hn : x - y ≠ 0 := by
      intro hz
      have hz' := congrArg (· + y) hz
      apply he
      rw [BitVec.sub_add_cancel] at hz'
      simpa only [show (0 : Val) = 0#64 by rfl, BitVec.zero_add] using hz'
    have hne : x.toNat ≠ y.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
    by_cases hlt : x.toNat < y.toNat
    · have hnlt : ¬ y.toNat < x.toNat := by omega
      simp [hlt, hnlt]
    · have hgt : y.toNat < x.toNat := by omega
      simp [hlt, hgt]
      exact hn

theorem stepBranch (s : Cpu) (h : Live s) (hc : canonical (s.rip + 25) = true) :
    step branch s = next s (if Cc.a.eval s.flags then 25 else 2) := by
  rw [step_jcc .a 23 h (fun _ => by simpa [BitVec.add_assoc] using hc)]
  split <;> simp [next, BitVec.add_assoc]

theorem stepMultiply (s : Cpu) (n : Nat) (h : Live s) (hr : s.regs.get .rax = addr n)
    (hn : n < 2 ^ 63) :
    step multiply s =
      next { put s .rax (addr (n * 152)) with
        flags := Flags.mulFlags (Value.imulOverflow .q (addr n) 152)
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 7 := by
  rw [step_imulr .q .rax (.reg .rax) (some 152) h rfl rfl]
  simp [Cpu.readOperand, getReg_q, hr, Value.writeView]
  rw (config := { transparency := .reducible }) [show (Value.imulPair .q (addr n) 152#64).1 = addr (n * 152) from imulLow n hn]

theorem stepAdd (s : Cpu) (r : GPR) (v : Val) (len : Nat) (h : Live s) :
    step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s =
      next { put s r (s.regs.get r + v) with flags := Flags.add .q (s.regs.get r) v s.flags }
        (addr len) := by
  have hs : s.stopped = false := by simpa [Cpu.stopped] using h
  simp [step, hs, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, Value.writeView, Flags.addResult]

theorem stepStore (s : Cpu) (h : Live s) :
    step storeSize s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rax) } 3 := by
  rw [step_mov_mem_reg .q _ .rax h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem stepZero (s : Cpu) (h : Live s) :
    step success s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  have hs : s.stopped = false := by simpa [Cpu.stopped] using h
  simp [step, hs, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView,
    Value.trunc]

theorem stepFour (s : Cpu) (h : Live s) :
    step failure s = next (put s .rax 4) 5 := by
  rw [step_mov_reg_imm .d .rax _ h]
  rfl

theorem stepReturn (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInst s = { put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

end Lantern.Proofs.X86_64.lantern_pubkey_cache_size
