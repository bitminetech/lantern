import LanternReference.CommitteeCacheSize
import LanternModels.X86_64.lantern_committee_cache_sizeImage
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

namespace Lantern.Proofs.X86_64.lantern_committee_cache_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_committee_cache_size
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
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
abbrev loadCount : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩
def loadLimit (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rdx) (.imm (addr (maxValidators p))), 10⟩
abbrev compare : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
abbrev branch : Instr := ⟨.jcc .a 16, 2⟩
abbrev scale : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5), 4⟩
def addFixed (p : Preset) : Instr := ⟨.bin .add .q (.reg .rcx) (.imm (addr (baseBytes p))), 7⟩
abbrev storeSize : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rcx), 3⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev failure : Instr := ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
abbrev addSp : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
abbrev returnInst : Instr := ⟨.ret, 1⟩

def immBytes (value count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofNat (value / 256 ^ i)

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0, subSp, [0x48, 0x83, 0xec, 0x18]),
   (4, loadCount, [0x48, 0x8b, 0x0f]),
   (7, loadLimit p, [0x48, 0xba] ++ immBytes (maxValidators p) 8),
   (17, failure, [0xb8, 0x04, 0, 0, 0]),
   (22, compare, [0x48, 0x39, 0xd1]),
   (25, branch, [0x77, 0x10]),
   (27, scale, [0x48, 0xc1, 0xe1, 0x05]),
   (31, addFixed p, [0x48, 0x81, 0xc1] ++ immBytes (baseBytes p) 4),
   (38, storeSize, [0x48, 0x89, 0x0e]),
   (41, success, [0x31, 0xc0]),
   (43, addSp, [0x48, 0x83, 0xc4, 0x18]),
   (47, returnInst, [0xc3])]

def instrAt (p : Preset) (off : Nat) : Option Instr :=
  ((program p).find? fun row => row.1 == off).map fun row => row.2.1

theorem programEncoding (p : Preset) :
    ((program p).flatMap fun row => row.2.2) = (presetBytes p).data.toList := by
  cases p <;> decide

theorem imageSize (p : Preset) : (presetBytes p).size = 48 := by cases p <;> decide

def Match (e : Env) (p : Preset) (f : Fork) : Prop :=
  (∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageBytes v.imageIdx = presetBytes p) ∧
  e.entryOffset = 0 ∧ e.textSize = (presetBytes p).size ∧ e.bound = 32 ∧
  e.loaded = bytesLoaded (presetBytes p) e.base ∧
  e.fetch = fetchAt (presetBytes p) (instrAt p) e.base

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Match e a.preset a.fork ∧ Admissible (argsList a) (readable m a) (writable m a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned := Returned
  samePublic := SamePublic

def stepBound (_ : Memory) (_ : Args) : Nat := 12

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : Cpu}
    (hload : bytesLoaded (presetBytes p) e.base s.mem) {off : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr off) (hin : instrAt p off = some i)
    (hsize : off + i.len ≤ 48) : e.fetch s = some i := by
  rw [hm.2.2.2.2.2]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

theorem max_lt_word (p : Preset) : maxValidators p < 2 ^ 64 := by cases p <;> decide

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := { s with regs := s.regs.set r v }
abbrev next (s : Cpu) (k : Val) : Cpu := { s with rip := s.rip + k }

theorem stepSub (s : Cpu) (h : Live s) :
    step subSp s = next
      { put s .rsp (s.regs.get .rsp - 24) with flags := Flags.sub .q (s.regs.get .rsp) 24 s.flags } 4 := by
  rw [step_sub_reg_imm .q .rsp 24 h]
  simp [getReg_q, Value.writeView, Flags.subResult]

theorem stepLoad (s : Cpu) (h : Live s) :
    step loadCount s = next (put s .rcx (s.mem.readSize .q (s.regs.get .rdi))) 3 := by
  rw [step_mov_reg_mem .q .rcx _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem stepLimit (s : Cpu) (p : Preset) (h : Live s) :
    step (loadLimit p) s = next (put s .rdx (addr (maxValidators p))) 10 := by
  rw [loadLimit, step_mov_reg_imm .q .rdx _ h]
  simp [Value.writeView]

theorem stepCompare (s : Cpu) (h : Live s) :
    step compare s = next { s with flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get .rdx) s.flags } 3 := by
  rw [step_cmp_reg_reg .q .rcx .rdx h, getReg_q, getReg_q]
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

theorem stepBranch (s : Cpu) (h : Live s) (hc : canonical (s.rip + 18) = true) :
    step branch s = next s (if Cc.a.eval s.flags then 18 else 2) := by
  rw [step_jcc .a 16 h (fun _ => by simpa [BitVec.add_assoc] using hc)]
  split <;> simp [next, BitVec.add_assoc]

def shifted (s : Cpu) : Cpu :=
  let n := s.regs.get .rcx
  let v := n <<< (5 : Nat)
  next { put s .rcx v with
    flags := Flags.shiftFlags .shl .q n v 5
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4

theorem stepScale (s : Cpu) (h : Live s) : step scale s = shifted s := by
  rw [step_shift_reg_nonzero .shl .q .rcx 5 h (by decide)]
  have hc : Flags.shiftCount .q (5#8) = 5 := by decide
  simp [shifted, getReg_q, Value.writeView, hc]

theorem stepAdd (s : Cpu) (r : GPR) (v : Val) (len : Nat) (h : Live s) :
    step ⟨.bin .add .q (.reg r) (.imm v), len⟩ s =
      next { put s r (s.regs.get r + v) with flags := Flags.add .q (s.regs.get r) v s.flags }
        (addr len) := by
  have hs : s.stopped = false := by simpa [Cpu.stopped] using h
  simp [step, hs, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, Value.writeView, Flags.addResult]

theorem stepStore (s : Cpu) (h : Live s) :
    step storeSize s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .rcx) } 3 := by
  rw [step_mov_mem_reg .q _ .rcx h rfl]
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

end Lantern.Proofs.X86_64.lantern_committee_cache_size
