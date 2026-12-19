import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.X86_64.AddBuilderToRegistry.Frame

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}



theorem exec313 (live : s.ms = none) (ht : t = step i313 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 66) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i313,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec317 (live : s.ms = none) (ht : t = step i317 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 18)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i317,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec322 (live : s.ms = none) (ht : t = step i322 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 67) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i322,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec326 (live : s.ms = none) (ht : t = step i326 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 19)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i326,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec331 (live : s.ms = none) (ht : t = step i331 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 68) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i331,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec335 (live : s.ms = none) (ht : t = step i335 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = s.mem.readSize .q (s.regs.get .r8) ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i335,lastField,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec338 (live : s.ms = none) (ht : t = step i338 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .rax + 72) (s.regs.get .r10) ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i338,lastField,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec342 (live : s.ms = none) (ht : t = step i342 s) :
    t.rip = s.rip + addr 3 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = s.mem.readSize .q (s.regs.get .r9) ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i342,lastField,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

theorem exec345 (pr : Preset) (live : s.ms = none) (ht : t = step (i345 pr) s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = s.regs.get .r10 >>> GetIndexForNewBuilder.log2SlotsPerEpoch pr ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  cases pr
  all_goals simp [X86.step,i345,lastField,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  all_goals repeat' apply And.intro
  all_goals first | exact live | rfl | (intro g hg; cases g <;> first | rfl | exact (hg rfl).elim)

end Lantern.Proofs.X86_64.AddBuilderToRegistry
