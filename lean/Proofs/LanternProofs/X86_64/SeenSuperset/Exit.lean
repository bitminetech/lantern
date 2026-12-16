import LanternProofs.X86_64.SeenSuperset.Advance

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def publishData (e : Env) (a : Args) := ⟨true,addr a.out,8⟩ :: returnData e

def emptyLog (e : Env) := (e.base+addr 151,op151) :: exitPath e 158

theorem store151 {s : Cpu} (h : s.ms = none) :
    step op151 s = (s.writeMem .q (s.regs.get .r8) (addr 0)).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op151,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

theorem emptyRun (he : Entry m a) (ha : admitted e m a)
    (b : Row e a m i s 151) (hit : ref m a = 0) :
    Runs e m a s (emptyLog e) (publishData e a) := by
  have out := b.out
  have B := b.live
  obtain ⟨u,eq⟩ : ∃ u, u = step op151 s := ⟨_,rfl⟩
  let buf := s.mem.writeSize .q (addr a.out) (addr 0)
  have H : At e u 158 buf := by
    rw [eq,store151 B.live,out]
    refine ⟨B.live,?_,rfl,B.regs,B.direction,B.fp⟩
    rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have acc : accessOf op151 s = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op151,storeAt,Ea.addr,Ea.offset,out]
  obtain ⟨img,w⟩ := writeWord ha (loaded ha B) a.out 0 he.outFit (by decide) (fun _ => id)
  have ok : Post m a 0 u.mem.read := by
    rw [H.memory]
    have mem : s.mem.read = m := by rw [B.memory]; exact funext ha.2.2.memory
    have wr : Write s.mem.read a.out 0 buf.read := w
    rw [mem] at wr
    refine ⟨⟨rfl,?_⟩,wr.frame⟩
    rw [hit];exact wr.holds
  have run := finish he ha H.self (by rw [H.memory];exact img) (enc158 _) (enc160 _) ok
  exact prepend ha B (loaded ha B) (enc151 _).1 (enc151 _).2 eq rfl rfl rfl acc run

def foundLog (e : Env) := (e.base+addr 161,op161) :: exitPath e 168

theorem store161 {s : Cpu} (h : s.ms = none) :
    step op161 s = (s.writeMem .q (s.regs.get .r8) (addr 1)).setRip (s.rip + addr 7) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op161,storeAt,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q] <;> rfl

theorem foundRun (he : Entry m a) (ha : admitted e m a)
    (b : Row e a m i s 161) (hit : ref m a = 1) :
    Runs e m a s (foundLog e) (publishData e a) := by
  have out := b.out
  have B := b.live
  obtain ⟨u,eq⟩ : ∃ u, u = step op161 s := ⟨_,rfl⟩
  let buf := s.mem.writeSize .q (addr a.out) (addr 1)
  have H : At e u 168 buf := by
    rw [eq,store161 B.live,out]
    refine ⟨B.live,?_,rfl,B.regs,B.direction,B.fp⟩
    rw [Cpu.setRip_rip,B.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have acc : accessOf op161 s = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,op161,storeAt,Ea.addr,Ea.offset,out]
  obtain ⟨img,w⟩ := writeWord ha (loaded ha B) a.out 1 he.outFit (by decide) (fun _ => id)
  have ok : Post m a 0 u.mem.read := by
    rw [H.memory]
    have mem : s.mem.read = m := by rw [B.memory]; exact funext ha.2.2.memory
    have wr : Write s.mem.read a.out 1 buf.read := w
    rw [mem] at wr
    refine ⟨⟨rfl,?_⟩,wr.frame⟩
    rw [hit];exact wr.holds
  have run := finish he ha H.self (by rw [H.memory];exact img) (enc168 _) (enc170 _) ok
  exact prepend ha B (loaded ha B) (enc161 _).1 (enc161 _).2 eq rfl rfl rfl acc run

end Lantern.X86_64.SeenSuperset
