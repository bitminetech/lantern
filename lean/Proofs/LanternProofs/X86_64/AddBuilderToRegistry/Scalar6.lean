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



theorem exec232 (live : s.ms = none) (ht : t = step i232 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 57) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i232,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec236 (live : s.ms = none) (ht : t = step i236 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 9)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i236,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec241 (live : s.ms = none) (ht : t = step i241 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 58) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i241,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec245 (live : s.ms = none) (ht : t = step i245 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 10)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i245,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec250 (live : s.ms = none) (ht : t = step i250 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 59) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i250,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec254 (live : s.ms = none) (ht : t = step i254 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 11)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i254,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec259 (live : s.ms = none) (ht : t = step i259 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 60) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i259,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec263 (live : s.ms = none) (ht : t = step i263 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 12)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i263,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec268 (live : s.ms = none) (ht : t = step i268 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 61) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i268,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

end Lantern.Proofs.X86_64.AddBuilderToRegistry
