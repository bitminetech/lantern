import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Load

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




theorem goto201 (ha : admitted e m a) (h : Ready e a s 201) :
    ∃ t, Ready e a t 140 ∧ Segment e s t [entry e 201 i201] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have pc : s.rip + addr 2 + (-63) = origin e + addr 140 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-63)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 140 (by rw [bodySize];decide)
  let t := {s with rip := origin e + addr 140}
  have eq : t = step i201 s := by rw [i201,step_jmp_rel _ h.live can,pc]
  have path := single ha h i201 rfl (by decide) (by decide) eq (xs := []) rfl
  exact ⟨t,⟨rfl,h.live,h.slot,h.fp,h.df,h.frame⟩,path,rfl,rfl⟩

theorem goto225 (ha : admitted e m a) (h : Ready e a s 225) :
    ∃ t, Ready e a t 205 ∧ Segment e s t [entry e 225 i225] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have pc : s.rip + addr 2 + (-22) = origin e + addr 205 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-22)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 205 (by rw [bodySize];decide)
  let t := {s with rip := origin e + addr 205}
  have eq : t = step i225 s := by rw [i225,step_jmp_rel _ h.live can,pc]
  have path := single ha h i225 rfl (by decide) (by decide) eq (xs := []) rfl
  exact ⟨t,⟨rfl,h.live,h.slot,h.fp,h.df,h.frame⟩,path,rfl,rfl⟩

theorem goto232 (ha : admitted e m a) (h : Ready e a s 232) :
    ∃ t, Ready e a t 205 ∧ Segment e s t [entry e 232 i232] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have pc : s.rip + addr 2 + (-29) = origin e + addr 205 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-29)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 205 (by rw [bodySize];decide)
  let t := {s with rip := origin e + addr 205}
  have eq : t = step i232 s := by rw [i232,step_jmp_rel _ h.live can,pc]
  have path := single ha h i232 rfl (by decide) (by decide) eq (xs := []) rfl
  exact ⟨t,⟨rfl,h.live,h.slot,h.fp,h.df,h.frame⟩,path,rfl,rfl⟩

theorem goto239 (ha : admitted e m a) (h : Ready e a s 239) :
    ∃ t, Ready e a t 205 ∧ Segment e s t [entry e 239 i239] [] ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  have pc : s.rip + addr 2 + (-36) = origin e + addr 205 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s.rip + addr 2 + (-36)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 205 (by rw [bodySize];decide)
  let t := {s with rip := origin e + addr 205}
  have eq : t = step i239 s := by rw [i239,step_jmp_rel _ h.live can,pc]
  have path := single ha h i239 rfl (by decide) (by decide) eq (xs := []) rfl
  exact ⟨t,⟨rfl,h.live,h.slot,h.fp,h.df,h.frame⟩,path,rfl,rfl⟩

end Lantern.X86_64.ComputeCommittee
