import LanternReference.PubkeyCacheInit
import LanternModels.X86_64.lantern_pubkey_cache_initImage
import LanternProofs.X86_64.lantern_pubkey_cache_size.Execution

/-! Exact instruction table for the scalar and LX cache constructor. -/
namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Models.X86_64.lantern_pubkey_cache_init
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open _root_.Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

def imageBytes (i : Nat) : ByteArray := if i = 0 then bytes0 else bytes1

theorem imageSize (p : Preset) : (presetBytes p).size = 133 := by cases p <;> decide

theorem variantBytes (v : Variant) (hv : v ∈ variants) :
    imageBytes v.imageIdx = presetBytes v.preset := by
  have h : ∀ i : Fin variants.length,
      imageBytes variants[i.val].imageIdx = presetBytes variants[i.val].preset := by decide
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
  rw [← he]
  exact h ⟨i, hi⟩

abbrev atReg (r : GPR) (offset : Val := 0) : Ea := { base := some r, disp := offset }

abbrev countLoad : Instr := ⟨.mov .q (.reg .rcx) (.mem (atReg .rdi)), 3⟩
def limitLoad (p : Preset) : Instr := ⟨.mov .q (.reg .rdx) (.imm (addr (maxValidators p))), 10⟩
abbrev cmpLimit : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
abbrev jumpOverflow : Instr := ⟨.jcc .a 103, 2⟩
abbrev multiply : Instr := ⟨.imulr .q .rax (.reg .rcx) (some 152), 7⟩
def addFixed (p : Preset) : Instr := ⟨.bin .add .q (.reg .rax) (.imm (addr (fixedBytes p))), 6⟩
abbrev extentLoad : Instr := ⟨.mov .q (.reg .rdx) (.mem (atReg .rsi)), 3⟩
abbrev cmpExtent : Instr := ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
abbrev jumpShort : Instr := ⟨.jcc .b 88, 2⟩
def storeImm (r : GPR) (offset value len : Nat) : Instr :=
  ⟨.mov .q (.mem (atReg r (addr offset))) (.imm (addr value)), len⟩
abbrev storeCount : Instr := ⟨.mov .q (.mem (atReg .rsi 24)) (.reg .rcx), 4⟩
def cursorInit (p : Preset) : Instr :=
  ⟨.lea .q .rdx (atReg .rsi (addr (fixedBytes p - entryBytes))), 7⟩
abbrev testCount : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
abbrev jumpZero : Instr := ⟨.jcc .e 20, 2⟩
abbrev nextEntry : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 152), 7⟩
abbrev clearEntry : Instr := storeImm .rdx 0 0 7
abbrev nextCount : Instr := ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
abbrev jumpLoop : Instr := ⟨.jcc .ne (-20), 2⟩
abbrev success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
abbrev fail (status : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm status), 5⟩
abbrev ret : Instr := ⟨.ret, 1⟩

abbrev immBytes := lantern_pubkey_cache_size.immBytes

def program (p : Preset) : List (Nat × Instr × List UInt8) :=
  [(0x00, countLoad, [0x48, 0x8b, 0x0f]),
   (0x03, limitLoad p, [0x48, 0xba] ++ immBytes (maxValidators p) 8),
   (0x0d, cmpLimit, [0x48, 0x39, 0xd1]),
   (0x10, jumpOverflow, [0x77, 0x67]),
   (0x12, multiply, [0x48, 0x69, 0xc1, 0x98, 0, 0, 0]),
   (0x19, addFixed p, [0x48, 0x05] ++ immBytes (fixedBytes p) 4),
   (0x1f, extentLoad, [0x48, 0x8b, 0x16]),
   (0x22, cmpExtent, [0x48, 0x39, 0xc2]),
   (0x25, jumpShort, [0x72, 0x58]),
   (0x27, storeImm .rsi 8 validatorStride 8, [0x48, 0xc7, 0x46, 8] ++ immBytes validatorStride 4),
   (0x2f, storeImm .rsi 16 (fixedBytes p) 8, [0x48, 0xc7, 0x46, 16] ++ immBytes (fixedBytes p) 4),
   (0x37, storeCount, [0x48, 0x89, 0x4e, 24]),
   (0x3b, storeImm .rsi sigUsed 0 8, [0x48, 0xc7, 0x46, 32, 0, 0, 0, 0]),
   (0x43, storeImm .rsi sigRoom sigRoomBytes 8, [0x48, 0xc7, 0x46, 40] ++ immBytes sigRoomBytes 4),
   (0x4b, storeImm .rsi syncValid 0 11, [0x48, 0xc7, 0x86] ++ immBytes syncValid 4 ++ [0, 0, 0, 0]),
   (0x56, cursorInit p, [0x48, 0x8d, 0x96] ++ immBytes (fixedBytes p - entryBytes) 4),
   (0x5d, testCount, [0x48, 0x85, 0xc9]),
   (0x60, jumpZero, [0x74, 0x14]),
   (0x62, nextEntry, [0x48, 0x81, 0xc2, 0x98, 0, 0, 0]),
   (0x69, clearEntry, [0x48, 0xc7, 0x02, 0, 0, 0, 0]),
   (0x70, nextCount, [0x48, 0x83, 0xe9, 1]),
   (0x74, jumpLoop, [0x75, 0xec]),
   (0x76, success, [0x31, 0xc0]),
   (0x78, ret, [0xc3]),
   (0x79, fail 4, [0xb8, 4, 0, 0, 0]),
   (0x7e, ret, [0xc3]),
   (0x7f, fail 1, [0xb8, 1, 0, 0, 0]),
   (0x84, ret, [0xc3])]

def instrAt (p : Preset) (offset : Nat) : Option Instr :=
  ((program p).find? fun row => row.1 == offset).map fun row => row.2.1

theorem programEncoding (p : Preset) :
    ((program p).flatMap fun row => row.2.2) = (presetBytes p).data.toList := by
  unfold program
  rw [validatorStride_eq]
  cases p <;> decide

structure Match (e : Env) (p : Preset) (f : Fork) : Prop where
  variant : ∃ v ∈ variants, v.preset = p ∧ v.fork = some f ∧ imageBytes v.imageIdx = presetBytes p
  entryOffset : e.entryOffset = 0
  textSize : e.textSize = 133
  bound : e.bound = 8
  loaded : e.loaded = bytesLoaded (presetBytes p) e.base
  fetch : e.fetch = fetchAt (presetBytes p) (instrAt p) e.base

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

def stepBound (m : Memory) (a : Args) : Nat := 20 + 4 * u64At m a.validators

theorem fetch {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : Cpu}
    (hload : bytesLoaded (presetBytes p) e.base s.mem) {offset : Nat} {i : Instr}
    (hpc : s.rip = e.base + addr offset) (hin : instrAt p offset = some i)
    (hsize : offset + i.len ≤ 133) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ hload hpc hin (by rwa [imageSize])

abbrev put := lantern_pubkey_cache_size.put
abbrev next := lantern_pubkey_cache_size.next

theorem stepRead (s : Cpu) (h : Live s) (d r : GPR) (len : Nat) :
    step ⟨.mov .q (.reg d) (.mem (atReg r)), len⟩ s =
      next (put s d (s.mem.readSize .q (s.regs.get r))) (addr len) := by
  rw [step_mov_reg_mem .q d _ h rfl]
  simp [atReg, Ea.addr, Ea.offset, Value.writeView]

theorem stepImm (s : Cpu) (h : Live s) (r : GPR) (w : Val) (len : Nat) :
    step ⟨.mov .q (.reg r) (.imm w), len⟩ s = next (put s r w) (addr len) := by
  rw [step_mov_reg_imm .q r w h]
  simp [Value.writeView]

theorem stepCmp (s : Cpu) (h : Live s) (r t : GPR) :
    step ⟨.bin .cmp .q (.reg r) (.reg t), 3⟩ s =
      next {s with flags := Flags.sub .q (s.regs.get r) (s.regs.get t) s.flags} 3 := by
  rw [step_cmp_reg_reg .q r t h, getReg_q, getReg_q]
  rfl

theorem below (x y : Val) (flags : Flags) :
    Cc.b.eval (Flags.sub .q x y flags) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, uval_q]

theorem stepJump (s : Cpu) (h : Live s) (c : Cc) (d : Val)
    (hc : canonical (s.rip + 2 + d) = true) :
    step ⟨.jcc c d, 2⟩ s = next s (if c.eval s.flags then 2 + d else 2) := by
  rw [step_jcc c d h (fun _ => hc)]
  split <;> simp [next, BitVec.add_assoc]

theorem stepValue (s : Cpu) (h : Live s) (r : GPR) (offset value len : Nat) :
    step (storeImm r offset value len) s =
      next {s with mem := s.mem.writeSize .q (s.regs.get r + addr offset) (addr value)}
        (addr len) := by
  have hs := stopped_of_live h
  simp [storeImm, step, hs, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, atReg, Ea.addr, Ea.offset, trunc_q]

theorem stepRegWrite (s : Cpu) (h : Live s) :
    step storeCount s =
      next {s with mem := s.mem.writeSize .q (s.regs.get .rsi + 24) (s.regs.get .rcx)} 4 := by
  rw [step_mov_mem_reg .q _ .rcx h rfl]
  simp [atReg, Ea.addr, Ea.offset, getReg_q]

theorem stepCursor (s : Cpu) (h : Live s) (p : Preset) :
    step (cursorInit p) s =
      next (put s .rdx (s.regs.get .rsi + addr (fixedBytes p - entryBytes))) 7 := by
  rw [cursorInit, step_lea .q .rdx _ h rfl]
  simp [atReg, Ea.offset, Value.writeView]

theorem stepDec (s : Cpu) (h : Live s) :
    step nextCount s = next
      {put s .rcx (s.regs.get .rcx - 1) with flags := Flags.sub .q (s.regs.get .rcx) 1 s.flags} 4 := by
  rw [step_sub_reg_imm .q .rcx 1 h]
  simp [getReg_q, Value.writeView, Flags.subResult]

theorem stepTest (s : Cpu) (h : Live s) :
    step testCount s = next
      { s with
        flags := Flags.logic .q (s.regs.get .rcx) (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor + 1} } 3 := by
  rw [step_test_reg_reg .q .rcx .rcx h]
  simp [getReg_q, trunc_q, BitVec.and_self]

theorem stepFail (s : Cpu) (h : Live s) (status : Val) :
    step (fail status) s = next (put s .rax (Value.trunc .d status)) 5 := by
  rw [step_mov_reg_imm .d .rax status h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem stepNextEntry (s : Cpu) (h : Live s) :
    step nextEntry s = next
      {put s .rdx (s.regs.get .rdx + 152) with flags := Flags.add .q (s.regs.get .rdx) 152 s.flags} 7 := by
  exact lantern_pubkey_cache_size.stepAdd _ _ _ _ h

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

theorem stepMultiply (s : Cpu) (n : Nat) (h : Live s) (hr : s.regs.get .rcx = addr n)
    (hn : n < 2 ^ 63) :
    step multiply s =
      next { put s .rax (addr (n * 152)) with
        flags := Flags.mulFlags (Value.imulOverflow .q (addr n) 152)
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 7 := by
  rw [step_imulr .q .rax (.reg .rcx) (some 152) h rfl rfl]
  simp [Cpu.readOperand, getReg_q, hr, Value.writeView]
  rw (config := { transparency := .reducible }) [show (Value.imulPair .q (addr n) 152#64).1 = addr (n * 152) from imulLow n hn]


end Lantern.Proofs.X86_64.lantern_pubkey_cache_init
