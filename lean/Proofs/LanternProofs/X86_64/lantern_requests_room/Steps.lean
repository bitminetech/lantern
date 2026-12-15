import LanternProofs.RequestsRoomMath
import LanternProofs.X86_64.lantern_requests_room.Loop

namespace Lantern.Proofs.X86_64.lantern_requests_room

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom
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

def uniteResult (s : Cpu) : Cpu :=
  let v := get s .rax ||| get s .rdx
  next {put s .rax v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem uniteStep (s : Cpu) (h : Live s) : step (binReg .or .rax .rdx) s = uniteResult s := by
  rw [step_or_reg_op .q .rax false _ h rfl]
  simp [uniteResult,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.unite {i : Nat} (p : At e s i) : At e (uniteResult s) (i+3) :=
  (((p.write (d := .rax) (by simp [kept,sysvCalleeSaved]) (get s .rax ||| get s .rdx)).flags
    (f := Flags.logic .q (get s .rax ||| get s .rdx) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem readUnite (s : Cpu) (r : GPR) : get (uniteResult s) r =
    get (put s .rax (get s .rax ||| get s .rdx)) r := rfl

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

end Lantern.Proofs.X86_64.lantern_requests_room
