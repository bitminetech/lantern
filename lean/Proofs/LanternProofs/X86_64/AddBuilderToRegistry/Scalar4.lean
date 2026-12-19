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



theorem exec148 (live : s.ms = none) (ht : t = step i148 s) :
    t.rip = s.rip + addr 8 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .q (s.regs.get .rax + 64) 0 ∧ t.regs = s.regs := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,live]
  rw [ht]
  simp [X86.step,i148,lastField,GetIndexForNewBuilder.log2SlotsPerEpoch,GetIndexForNewBuilder.buildersOffset,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Ea.addr,Ea.offset,
    trunc_q,Flags.add,Flags.addCF,Flags.addResult,Flags.sub,Flags.subCF,uval_q,Flags.subResult,
    Flags.logic,Flags.fromResult,Value.isZero,Cc.eval]
  repeat' apply And.intro
  all_goals first | exact live | rfl

theorem exec156 (live : s.ms = none) (ht : t = step i156 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i156,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec160 (live : s.ms = none) (ht : t = step i160 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 49) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i160,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec164 (live : s.ms = none) (ht : t = step i164 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 1)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i164,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec169 (live : s.ms = none) (ht : t = step i169 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 50) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i169,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec173 (live : s.ms = none) (ht : t = step i173 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 2)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i173,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec178 (live : s.ms = none) (ht : t = step i178 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 51) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i178,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec182 (live : s.ms = none) (ht : t = step i182 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 3)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i182,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec187 (live : s.ms = none) (ht : t = step i187 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 52) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i187,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

end Lantern.Proofs.X86_64.AddBuilderToRegistry
