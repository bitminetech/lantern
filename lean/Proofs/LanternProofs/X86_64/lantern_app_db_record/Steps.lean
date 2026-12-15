import LanternProofs.AppDbRecordStores
import LanternProofs.X86_64.lantern_app_db_record.Loop

namespace Lantern.Proofs.X86_64.lantern_app_db_record

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 20000
set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.AppDbRecord
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

theorem recordFit (he : Entry m a) (ok : a.stop ≤ a.bytes) {d : Nat} (hd : d+8 ≤ 80) :
    Fits (a.base+d) 8 := by
  have := he.segmentFits
  unfold Args.base
  unfold Fits at *
  unfold Args.stop at ok
  omega

theorem subImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .sub d k) s = subResult s d k 4 := by
  rw [step_sub_reg_imm _ _ _ h, getReg_q]
  simp [subResult, Flags.subResult, Value.writeView]

theorem addImmStep (s : Cpu) (d : GPR) (k : Word) (h : Live s) :
    step (binImm .add d k) s = addResult s d k 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q,
    Value.writeView, Flags.addResult,addResult]

def combined (s : Cpu) : Cpu :=
  let v := get s .r9 ||| get s .r11
  next {put s .r9 v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 3

theorem combineStep (s : Cpu) (h : Live s) : step (binReg .or .r9 .r11) s = combined s := by
  rw [step_or_reg_op .q .r9 false _ h rfl]
  simp [combined,get,Cpu.readOperand,getReg_q,Value.writeView,trunc_q]

theorem At.combine {i : Nat} (p : At e s i) : At e (combined s) (i+3) :=
  (((p.write (d := .r9) (by simp [kept,sysvCalleeSaved]) (get s .r9 ||| get s .r11)).flags
    (f := Flags.logic .q (get s .r9 ||| get s .r11) (s.oracle.bits s.oracle.cursor) s.flags)
    rfl).oracle {s.oracle with cursor := s.oracle.cursor+1}).next 3

def recordRead (a : Args) (d : Nat) : DataAccess := ⟨false,addr (a.base+d),8⟩

theorem fromRecord (he : Entry m a) (ha : admitted e m a) {i : Nat}
    (p : At e s i) (same : s.mem = e.cpu.mem) (ok : a.stop ≤ a.bytes) (ptr : get s .rax = addr a.base)
    (d : Nat) (r : GPR) (code : instrAt i = some (record r (addr d)))
    (fits : i+4 ≤ 76) (hw : d+8 ≤ 80) (dead : ¬kept r) :
    At e (next (put s r (addr (u64At m (a.base+d)))) 4) (i+4) ∧
    Fragment e s (next (put s r (addr (u64At m (a.base+d)))) 4) [i] [recordRead a d] := by
  have loc : get s .rax + addr d = addr (a.base+d) := by rw [ptr];exact (BitVec.ofNat_add ..).symm
  refine ⟨(p.write dead _).next _,single ha p code fits ?_ ?_ ⟨rfl,rfl⟩⟩
  · have load : step (record r (addr d)) s =
        next (put s r (s.mem.readSize .q (get s .rax + addr d))) 4 := by
      rw [step_mov_reg_mem .q r _ p.frame.live rfl]
      simp [Ea.addr,Ea.offset,Value.writeView]
    rw [load,loc,same,readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory (recordFit he ok hw)]
  · simp [accessOf,dataAccesses,record,operandAccess,Ea.addr,Ea.offset,Size.bytes,recordRead]
    exact loc

end Lantern.Proofs.X86_64.lantern_app_db_record
