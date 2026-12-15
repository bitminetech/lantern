import LanternProofs.E1AbiCheckStores
import LanternProofs.X86_64.lantern_e1_abi_check.Loop

namespace Lantern.Proofs.X86_64.lantern_e1_abi_check

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem addImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .add d k) s = addResult s d k 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q,
    Value.writeView, Flags.addResult,addResult]

theorem literalStep (s : Cpu) (v : Word) (h : Live s) :
    step (literal v) s = next (put s .rdx v) 10 := by
  rw [literal,step_mov_reg_imm .q .rdx _ h]
  simp [Value.writeView,trunc_q,next,put,addr]

def combined (s : Cpu) : Cpu :=
  let v := get s .rcx ||| get s .rax
  next {put s .rcx v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem combineStep (s : Cpu) (h : Live s) : step (binReg .or .rcx .rax) s = combined s := by
  rw [step_or_reg_op .q .rcx false _ h rfl]
  simp [combined,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.combine {i : Nat} (p : At e s i) : At e (combined s) (i+3) :=
  (((p.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) (get s .rcx ||| get s .rax)).flags
    (f := Flags.logic .q (get s .rcx ||| get s .rax) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

theorem zeroWord (he : Entry m a) (ha : admitted e m a)
    {i : Nat} {acc : Lantern.Reference.Address} (p0 : At e s i) (same : s.mem = e.cpu.mem)
    (accum : get s .rcx = acc) (d k : Nat) (fit : d+8 ≤ 576)
    (bound : i+k+3 ≤ 581)
    (op0 : instrAt (i) = some (load .rax (addr d) k))
    (op1 : instrAt (i+k) = some (binReg .or .rcx .rax))
    : ∃ t, At e t (i+k+3) ∧ t.mem = e.cpu.mem ∧ get t .rcx = update m a acc (d,0) ∧
      Fragment e s t [i,i+k] [readAt a d] := by
  let s1 := next (put s .rax (addr (u64At m (a.view+d)))) k
  obtain ⟨p1,w0⟩ := loadField he ha p0 same d .rax k op0 (by omega) fit (by simp [kept,sysvCalleeSaved])
  have p1 : At e s1 (i+k) := p1
  let s2 := combined s1
  have p2 := p1.combine
  have w1 := single (acs := []) ha p1 op1 (by exact bound)
    (combineStep _ p1.frame.live) rfl ⟨rfl,rfl⟩
  have all := (w0.append w1)
  refine ⟨s2,p2,same,?_,all⟩
  change get s .rcx ||| (addr (u64At m (a.view+d))) = _
  rw [accum];simp [update,addr]

theorem fieldWord (he : Entry m a) (ha : admitted e m a)
    {i : Nat} {acc : Lantern.Reference.Address} (p0 : At e s i) (same : s.mem = e.cpu.mem)
    (accum : get s .rcx = acc) (d k : Nat) (v : Nat) (fit : d+8 ≤ 576)
    (lit : Word) (constant : lit = addr (v*2^48))
    (bound : i+k+10+3+3 ≤ 581)
    (op0 : instrAt (i) = some (load .rax (addr d) k))
    (op1 : instrAt (i+k) = some (literal lit))
    (op2 : instrAt (i+k+10) = some (binReg .sub .rax .rdx))
    (op3 : instrAt (i+k+10+3) = some (binReg .or .rcx .rax))
    : ∃ t, At e t (i+k+10+3+3) ∧ t.mem = e.cpu.mem ∧ get t .rcx = update m a acc (d,v) ∧
      Fragment e s t [i,i+k,i+k+10,i+k+10+3] [readAt a d] := by
  let s1 := next (put s .rax (addr (u64At m (a.view+d)))) k
  obtain ⟨p1,w0⟩ := loadField he ha p0 same d .rax k op0 (by omega) fit (by simp [kept,sysvCalleeSaved])
  have p1 : At e s1 (i+k) := p1
  let s2 := next (put s1 .rdx lit) 10
  have p2 : At e s2 (i+k+10) := (p1.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 10
  have w1 := single (acs := []) ha p1 op1 (by change i+k+10 ≤ 581;omega)
    (show step (literal lit) s1 = s2 from literalStep _ _ p1.frame.live) rfl ⟨rfl,rfl⟩
  let s3 := subResult s2 .rax (get s2 .rdx) 3
  have p3 : At e s3 (i+k+10+3) := p2.sub (d := .rax) (by simp [kept,sysvCalleeSaved]) _ 3
  have w2 := single (acs := []) ha p2 op2 (by change i+k+10+3 ≤ 581;omega)
    (show step (binReg .sub .rax .rdx) s2 = s3 from subStep _ _ _ p2.frame.live) rfl ⟨rfl,rfl⟩
  let s4 := combined s3
  have p4 := p3.combine
  have w3 := single (acs := []) ha p3 op3 (by exact bound)
    (combineStep _ p3.frame.live) rfl ⟨rfl,rfl⟩
  have all := (((w0.append w1).append w2).append w3)
  refine ⟨s4,p4,same,?_,all⟩
  change get s .rcx ||| (addr (u64At m (a.view+d)) - (lit)) = _
  rw [accum,constant];rfl

end Lantern.Proofs.X86_64.lantern_e1_abi_check
