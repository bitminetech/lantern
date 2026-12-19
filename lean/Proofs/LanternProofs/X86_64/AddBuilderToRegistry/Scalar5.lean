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



theorem exec191 (live : s.ms = none) (ht : t = step i191 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 4)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i191,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec196 (live : s.ms = none) (ht : t = step i196 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 53) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i196,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec200 (live : s.ms = none) (ht : t = step i200 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 5)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i200,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec205 (live : s.ms = none) (ht : t = step i205 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 54) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i205,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec209 (live : s.ms = none) (ht : t = step i209 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 6)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i209,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec214 (live : s.ms = none) (ht : t = step i214 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 55) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i214,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec218 (live : s.ms = none) (ht : t = step i218 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 7)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i218,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

theorem exec223 (live : s.ms = none) (ht : t = step i223 s) :
    t.rip = s.rip + addr 4 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem.writeSize .b (s.regs.get .rax + 56) (s.regs.get .r10) ∧ t.regs = s.regs := by
  rw [ht,i223,step_mov_mem_reg .b _ .r10 live rfl]
  refine ⟨rfl,live,rfl,?_,rfl⟩
  simp [Ea.addr,Ea.offset,Cpu.getReg,Value.trunc,Mem.writeSize,Size.bytes,Mem.writeN,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]
  rw [show 255#8 = BitVec.allOnes 8 by decide,BitVec.and_allOnes]

theorem exec227 (live : s.ms = none) (ht : t = step i227 s) :
    t.rip = s.rip + addr 5 ∧ t.ms = none ∧
    t.flags.df = s.flags.df ∧ t.mem = s.mem ∧ t.regs.get .r10 = (s.mem.read (s.regs.get .rcx + 8)).setWidth 64 ∧
      ∀ g, g ≠ .r10 → t.regs.get g = s.regs.get g := by
  rw [ht,i227,lantern_base64url.step_movzx_d_b s live .r10 _ _ rfl]
  simp [Ea.addr,Ea.offset,live]
  intro g hg;cases g <;> first | rfl | exact (hg rfl).elim

end Lantern.Proofs.X86_64.AddBuilderToRegistry
