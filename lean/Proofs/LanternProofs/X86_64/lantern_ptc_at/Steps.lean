import LanternProofs.PtcAtStores
import LanternProofs.X86_64.lantern_ptc_at.Loop

namespace Lantern.Proofs.X86_64.lantern_ptc_at

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem movStep (s : Cpu) (d r : GPR) (h : Live s) :
    step (copyReg d r) s = next (put s d (get s r)) 3 := by
  rw [step_mov_reg_reg _ _ _ h, getReg_q, show Value.writeView .q (get s d) (get s r) = get s r from rfl]

theorem fitWord {b n off : Nat} (f : Fits b n) (h : off+8 ≤ n) : Fits (b+off) 8 := by
  unfold Fits at f ⊢
  omega

theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (fr : Frame e.cpu s) (view : get s .rdi = addr a.view) (off : Nat)
    (fit : Fits (a.view + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.view+off)) := by
  rw [view, ← show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add .., fr.memory]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]

theorem subImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .sub d k) s = subResult s d k 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .add d k) s = addResult s d k 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q,
    Value.writeView, Flags.addResult,addResult]

def maskResult (s : Cpu) : Cpu :=
  let v := get s .rdx &&& get s .r9
  next {put s .rdx v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem maskStep (s : Cpu) (h : Live s) : step (binReg .and .rdx .r9) s = maskResult s := by
  rw [step_and_reg_op .q .rdx false _ h rfl]
  simp [maskResult,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.mask {i : Nat} (p : At e s i) : At e (maskResult s) (i+3) :=
  (((p.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) (get s .rdx &&& get s .r9)).flags
    (f := Flags.logic .q (get s .rdx &&& get s .r9) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem readMask (s : Cpu) (r : GPR) : get (maskResult s) r =
    get (put s .rdx (get s .rdx &&& get s .r9)) r := rfl

def rejectResult (s : Cpu) : Cpu :=
  let v := get s .rax &&& get s .rcx
  next {put s .rax v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem rejectStep (s : Cpu) (h : Live s) : step (binReg .and .rax .rcx) s = rejectResult s := by
  rw [step_and_reg_op .q .rax false _ h rfl]
  simp [rejectResult,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.reject {i : Nat} (p : At e s i) : At e (rejectResult s) (i+3) :=
  (((p.write (d := .rax) (by simp [kept,sysvCalleeSaved]) (get s .rax &&& get s .rcx)).flags
    (f := Flags.logic .q (get s .rax &&& get s .rcx) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem readReject (s : Cpu) (r : GPR) : get (rejectResult s) r =
    get (put s .rax (get s .rax &&& get s .rcx)) r := rfl

def uniteResult (s : Cpu) : Cpu :=
  let v := get s .r9 ||| get s .rax
  next {put s .r9 v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem uniteStep (s : Cpu) (h : Live s) : step (binReg .or .r9 .rax) s = uniteResult s := by
  rw [step_or_reg_op .q .r9 false _ h rfl]
  simp [uniteResult,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.unite {i : Nat} (p : At e s i) : At e (uniteResult s) (i+3) :=
  (((p.write (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s .r9 ||| get s .rax)).flags
    (f := Flags.logic .q (get s .r9 ||| get s .rax) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem readUnite (s : Cpu) (r : GPR) : get (uniteResult s) r =
    get (put s .r9 (get s .r9 ||| get s .rax)) r := rfl

def lowerResult (s : Cpu) : Cpu :=
  let v := get s .r9 ||| get s .r8
  next {put s .r9 v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem lowerStep (s : Cpu) (h : Live s) : step (binReg .or .r9 .r8) s = lowerResult s := by
  rw [step_or_reg_op .q .r9 false _ h rfl]
  simp [lowerResult,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.lower {i : Nat} (p : At e s i) : At e (lowerResult s) (i+3) :=
  (((p.write (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s .r9 ||| get s .r8)).flags
    (f := Flags.logic .q (get s .r9 ||| get s .r8) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem readLower (s : Cpu) (r : GPR) : get (lowerResult s) r =
    get (put s .r9 (get s .r9 ||| get s .r8)) r := rfl

def upperResult (s : Cpu) : Cpu :=
  let v := get s .r9 ||| get s .r10
  next {put s .r9 v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem upperStep (s : Cpu) (h : Live s) : step (binReg .or .r9 .r10) s = upperResult s := by
  rw [step_or_reg_op .q .r9 false _ h rfl]
  simp [upperResult,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.upper {i : Nat} (p : At e s i) : At e (upperResult s) (i+3) :=
  (((p.write (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s .r9 ||| get s .r10)).flags
    (f := Flags.logic .q (get s .r9 ||| get s .r10) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem readUpper (s : Cpu) (r : GPR) : get (upperResult s) r =
    get (put s .r9 (get s .r9 ||| get s .r10)) r := rfl

def shifted (s : Cpu) (kind : ShiftKind) (reg : GPR) (count : Nat) (value : Val) (len : Nat) : Cpu :=
  next { put s reg value with
    flags := Flags.shiftFlags kind .q (s.regs.get reg) value count
      (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
      (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } len

theorem At.shiftedAt {i : Nat} (p : At e s i) (kind : ShiftKind) {r : GPR} (hd : ¬kept r)
    (k : Nat) (v : Val) (len : Nat) : At e (shifted s kind r k v len) (i+len) :=
  (((p.write hd v).flags (f := Flags.shiftFlags kind .q (get s r) v k
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor+1))
    (s.oracle.bits (s.oracle.cursor+2)) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor+3}).next len

theorem readShifted (s : Cpu) (kind : ShiftKind) (r : GPR) (k : Nat) (v : Val) (len : Nat) (g : GPR) :
    get (shifted s kind r k v len) g = get (put s r v) g := rfl

theorem literalStep (s : Cpu) (d : GPR) (v : Word) (k : Nat) (h : Live s) :
    step (literal d v k) s = next (put s d (Value.trunc .d v)) k := by
  rw [step_mov_reg_imm .d d v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem shlStep (s : Cpu) (d : GPR) (bits : BitVec 8) (k bytes : Nat) (h : Live s)
    (hc : Flags.shiftCount .q bits = k) (hn : Flags.shiftCount .q bits ≠ 0) :
    step (fixed .shl d bits bytes) s = shifted s .shl d k (get s d <<< k) bytes := by
  rw [fixed,step_shift_reg_nonzero .shl .q d _ h hn]
  simp only [hc,getReg_q,trunc_q,Value.writeView]
  rfl

theorem shrStep (s : Cpu) (d : GPR) (bits : BitVec 8) (k bytes : Nat) (h : Live s)
    (hc : Flags.shiftCount .q bits = k) (hn : Flags.shiftCount .q bits ≠ 0) :
    step (fixed .shr d bits bytes) s = shifted s .shr d k (get s d >>> k) bytes := by
  rw [fixed,step_shift_reg_nonzero .shr .q d _ h hn]
  simp only [hc,getReg_q,trunc_q,Value.writeView]
  rfl

def byCount (s : Cpu) (n : Nat) :=
  if n = 0 then next (put s .r8 (get s .r8)) 3
  else shifted s .shl .r8 n (get s .r8 <<< n) 3

theorem readCount (s : Cpu) (n : Nat) (g : GPR) :
    get (byCount s n) g = get (put s .r8 (get s .r8 <<< n)) g := by
  unfold byCount
  split
  · subst n;rw [BitVec.shiftLeft_zero]
  · rfl

theorem At.byCountAt {i : Nat} (p : At e s i) (n : Nat) : At e (byCount s n) (i+3) := by
  unfold byCount
  split
  · exact (p.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  · exact p.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) _ _ 3

theorem dynamicStep (s : Cpu) (h : Live s) :
    step dynamic s = byCount s ((get s .rcx).toNat % 64) := by
  let bits := (s.getReg .b .rcx).setWidth 8
  have eq : Flags.shiftCount .q bits = (get s .rcx).toNat % 64 := by
    change ((s.getReg .b .rcx).setWidth 8).toNat % 64 = _
    simp only [Cpu.getReg, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and, get,ite_eq_right (by decide : ¬false = true),
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have same : step dynamic s = step ⟨.shift .shl .q (.reg .r8) (.imm8 bits),3⟩ s := by
    simp [dynamic, step, bits, h]
  rw [same,← eq,byCount]
  split
  next hz =>
    rw [step_shift_reg_zero _ _ _ _ h hz]
    simp only [getReg_q,trunc_q,Value.writeView,BitVec.shiftLeft_zero]
  next hn =>
    rw [step_shift_reg_nonzero _ _ _ _ h hn]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl

def byCountR (s : Cpu) (n : Nat) :=
  if n = 0 then next (put s .r8 (get s .r8)) 3
  else shifted s .shr .r8 n (get s .r8 >>> n) 3

theorem readCountR (s : Cpu) (n : Nat) (g : GPR) :
    get (byCountR s n) g = get (put s .r8 (get s .r8 >>> n)) g := by
  unfold byCountR
  split
  · subst n;rw [BitVec.ushiftRight_zero]
  · rfl

theorem At.byCountRAt {i : Nat} (p : At e s i) (n : Nat) : At e (byCountR s n) (i+3) := by
  unfold byCountR
  split
  · exact (p.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 3
  · exact p.shiftedAt .shr (r := .r8) (by simp [kept,sysvCalleeSaved]) _ _ 3

theorem dynamicRStep (s : Cpu) (h : Live s) :
    step dynamicR s = byCountR s ((get s .rcx).toNat % 64) := by
  let bits := (s.getReg .b .rcx).setWidth 8
  have eq : Flags.shiftCount .q bits = (get s .rcx).toNat % 64 := by
    change ((s.getReg .b .rcx).setWidth 8).toNat % 64 = _
    simp only [Cpu.getReg, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and, get,ite_eq_right (by decide : ¬false = true),
      show Size.b.mask.toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have same : step dynamicR s = step ⟨.shift .shr .q (.reg .r8) (.imm8 bits),3⟩ s := by
    simp [dynamicR, step, bits, h]
  rw [same,← eq,byCountR]
  split
  next hz =>
    rw [step_shift_reg_zero _ _ _ _ h hz]
    simp only [getReg_q,trunc_q,Value.writeView,BitVec.ushiftRight_zero]
  next hn =>
    rw [step_shift_reg_nonzero _ _ _ _ h hn]
    simp only [getReg_q,trunc_q,Value.writeView]
    rfl

end Lantern.Proofs.X86_64.lantern_ptc_at
