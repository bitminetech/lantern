import LanternProofs.E1AbiCheckStores
import LanternProofs.RISCV64.lantern_e1_abi_check.Loop

namespace Lantern.Proofs.RISCV64.lantern_e1_abi_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1AbiCheck


theorem addImm {i : Fin 153} (pos : At e b s i.val) (rd rs : Reg) (v : BitVec 12)
    (op : atIns i.val = addi rd rs v) (dead : ¬kept rd) (value : Addr)
    (eq : get s rs + v.signExtend 64 = value) :
    ∃ n, At e n (aluCpu s rd value) (i.val+1) ∧
      Fragment e b s n (aluCpu s rd value) [quietEvent e i.val] := by
  refine liftALU pos (by rw [op];exact retireAddi _ _ pos.core.agrees pos.core.board ..)
    (by rw [op];rfl) (by rw [op];rfl) rd value dead ?_
  rw [op,← eq];rfl


theorem zeroWord (he : Entry ref a) (ha : admitted e ref a)
    {i : Nat} {acc : Lantern.Reference.Address} (p0 : At e b s i) (same : s.mem = e.cpu.mem)
    (ptr : get s 10 = addr a.view) (accum : get s 7 = acc) (d : Nat) (off : BitVec 12)
    (enc : off.signExtend 64 = addr d) (align : d%8 = 0) (fit : d+8 ≤ 576)
    (bound : i+2 ≤ 153)
    (op0 : atIns (i) = load 5 off)
    (op1 : atIns (i+1) = alu 7 7 5 .OR)
    : ∃ bt t, At e bt t (i+2) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = update ref a acc (d,0) ∧
      Fragment e b s bt t [readEvent e i (a.view+d),quietEvent e (i+1)] := by
  let s1 := aluCpu s 5 (addr (u64At ref (a.view+d)))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨i,by omega⟩) p0 same ptr 5 d off op0 enc fit align
    (fun _ hj => readHeader he fit hj) (by decide)
  have p1 : At e b1 s1 (i+1) := p1
  let s2 := aluCpu s1 7 (get s1 7 ||| get s1 5)
  obtain ⟨b2,p2,w1⟩ := liftALU (i := ⟨i+1,by omega⟩) p1
    (by rw [op1];exact retireOr _ _ p1.core.agrees p1.core.board ..)
    (by rw [op1];rfl) (by rw [op1];rfl) 7 (get s1 7 ||| get s1 5) (by decide) (by rw [op1];rfl)
  have p2 : At e b2 s2 (i+2) := p2
  have all := (fragmentAppend w0 w1)
  refine ⟨b2,s2,p2,same,ptr,?_,all⟩
  change get s 7 ||| (addr (u64At ref (a.view+d))) = _
  rw [accum];simp [update,addr]

theorem fieldWord (he : Entry ref a) (ha : admitted e ref a)
    {i : Nat} {acc : Lantern.Reference.Address} (p0 : At e b s i) (same : s.mem = e.cpu.mem)
    (ptr : get s 10 = addr a.view) (accum : get s 7 = acc) (d : Nat) (off : BitVec 12)
    (enc : off.signExtend 64 = addr d) (align : d%8 = 0) (v : Nat) (fit : d+8 ≤ 576)
    (hi lo : BitVec 12) (constant : ((hi.signExtend 64 <<< (8:Nat)) + lo.signExtend 64) <<< (48:Nat) = addr (v*2^48))
    (bound : i+7 ≤ 153)
    (op0 : atIns (i) = load 5 off)
    (op1 : atIns (i+1) = addi 6 0 hi)
    (op2 : atIns (i+2) = shift 6 6 8 .SLLI)
    (op3 : atIns (i+3) = addi 6 6 lo)
    (op4 : atIns (i+4) = shift 6 6 48 .SLLI)
    (op5 : atIns (i+5) = alu 5 5 6 .SUB)
    (op6 : atIns (i+6) = alu 7 7 5 .OR)
    : ∃ bt t, At e bt t (i+7) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = update ref a acc (d,v) ∧
      Fragment e b s bt t [readEvent e i (a.view+d),quietEvent e (i+1),quietEvent e (i+2),quietEvent e (i+3),quietEvent e (i+4),quietEvent e (i+5),quietEvent e (i+6)] := by
  let s1 := aluCpu s 5 (addr (u64At ref (a.view+d)))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨i,by omega⟩) p0 same ptr 5 d off op0 enc fit align
    (fun _ hj => readHeader he fit hj) (by decide)
  have p1 : At e b1 s1 (i+1) := p1
  let s2 := aluCpu s1 6 (hi.signExtend 64)
  obtain ⟨b2,p2,w1⟩ := addImm (i := ⟨i+1,by omega⟩) p1 6 0 hi op1 (by decide)
    (hi.signExtend 64) (by change 0#64 + _ = _; rw [BitVec.zero_add])
  have p2 : At e b2 s2 (i+2) := p2
  let s3 := aluCpu s2 6 (get s2 6 <<< (8:Nat))
  obtain ⟨b3,p3,w2⟩ := liftALU (i := ⟨i+2,by omega⟩) p2
    (by rw [op2];exact retireSll _ _ p2.core.agrees p2.core.board ..)
    (by rw [op2];rfl) (by rw [op2];rfl) 6 (get s2 6 <<< (8:Nat)) (by decide) (by rw [op2];rfl)
  have p3 : At e b3 s3 (i+3) := p3
  let s4 := aluCpu s3 6 (get s3 6 + lo.signExtend 64)
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨i+3,by omega⟩) p3 6 6 lo op3 (by decide)
    (get s3 6 + lo.signExtend 64) rfl
  have p4 : At e b4 s4 (i+4) := p4
  let s5 := aluCpu s4 6 (get s4 6 <<< (48:Nat))
  obtain ⟨b5,p5,w4⟩ := liftALU (i := ⟨i+4,by omega⟩) p4
    (by rw [op4];exact retireSll _ _ p4.core.agrees p4.core.board ..)
    (by rw [op4];rfl) (by rw [op4];rfl) 6 (get s4 6 <<< (48:Nat)) (by decide) (by rw [op4];rfl)
  have p5 : At e b5 s5 (i+5) := p5
  let s6 := aluCpu s5 5 (get s5 5 - get s5 6)
  obtain ⟨b6,p6,w5⟩ := liftALU (i := ⟨i+5,by omega⟩) p5
    (by rw [op5];exact retireSub _ _ p5.core.agrees p5.core.board ..)
    (by rw [op5];rfl) (by rw [op5];rfl) 5 (get s5 5 - get s5 6) (by decide) (by rw [op5];rfl)
  have p6 : At e b6 s6 (i+6) := p6
  let s7 := aluCpu s6 7 (get s6 7 ||| get s6 5)
  obtain ⟨b7,p7,w6⟩ := liftALU (i := ⟨i+6,by omega⟩) p6
    (by rw [op6];exact retireOr _ _ p6.core.agrees p6.core.board ..)
    (by rw [op6];rfl) (by rw [op6];rfl) 7 (get s6 7 ||| get s6 5) (by decide) (by rw [op6];rfl)
  have p7 : At e b7 s7 (i+7) := p7
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6)
  refine ⟨b7,s7,p7,same,ptr,?_,all⟩
  change get s 7 ||| (addr (u64At ref (a.view+d)) - (((hi.signExtend 64 <<< (8:Nat)) + lo.signExtend 64) <<< (48:Nat))) = _
  rw [accum,constant];rfl

end Lantern.Proofs.RISCV64.lantern_e1_abi_check
