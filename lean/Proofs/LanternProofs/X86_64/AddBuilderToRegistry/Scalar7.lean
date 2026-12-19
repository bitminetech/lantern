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



theorem exec272 (live : s.ms = none) (ht : t = step i272 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 13)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i272,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec277 (live : s.ms = none) (ht : t = step i277 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 62) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i277,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec281 (live : s.ms = none) (ht : t = step i281 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 14)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i281,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec286 (live : s.ms = none) (ht : t = step i286 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 63) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i286,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec290 (live : s.ms = none) (ht : t = step i290 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 15)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i290,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec295 (live : s.ms = none) (ht : t = step i295 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 64) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i295,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec299 (live : s.ms = none) (ht : t = step i299 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 16)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i299,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec304 (live : s.ms = none) (ht : t = step i304 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 65) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i304,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec308 (live : s.ms = none) (ht : t = step i308 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 17)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i308,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.Proofs.X86_64.AddBuilderToRegistry
