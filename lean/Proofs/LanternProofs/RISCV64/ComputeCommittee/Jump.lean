import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Load
import LanternProofs.RISCV64.ComputeCommittee.Decode7
import LanternProofs.RISCV64.ComputeCommittee.Decode8

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem goto224 (h : Ready e pr 224 u s) :
    ∃ v t, Ready e pr 156 v t ∧ Segment e u s v t [quiet e 224] ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  have rt : Retired u s (jump (-68)) := ProduceInSlashing.retireJump _ _ h.agree h.board _
    (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr 156}
  have cpu : effect s (jump (-68)) = t := by
    change {s with pc := s.pc + (-68#64)} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode224 pr _ h.board)
    rt rfl cpu h.code (quiet e 224) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨live,rfl,h.sp⟩,w,rfl,fun _ => rfl⟩

theorem goto288 (h : Ready e pr 288 u s) :
    ∃ v t, Ready e pr 232 v t ∧ Segment e u s v t [quiet e 288] ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  have rt : Retired u s (jump (-56)) := ProduceInSlashing.retireJump _ _ h.agree h.board _
    (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr 232}
  have cpu : effect s (jump (-56)) = t := by
    change {s with pc := s.pc + (-56#64)} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode288 pr _ h.board)
    rt rfl cpu h.code (quiet e 288) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨live,rfl,h.sp⟩,w,rfl,fun _ => rfl⟩

theorem goto296 (h : Ready e pr 296 u s) :
    ∃ v t, Ready e pr 232 v t ∧ Segment e u s v t [quiet e 296] ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  have rt : Retired u s (jump (-64)) := ProduceInSlashing.retireJump _ _ h.agree h.board _
    (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr 232}
  have cpu : effect s (jump (-64)) = t := by
    change {s with pc := s.pc + (-64#64)} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode296 pr _ h.board)
    rt rfl cpu h.code (quiet e 296) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨live,rfl,h.sp⟩,w,rfl,fun _ => rfl⟩

theorem goto304 (h : Ready e pr 304 u s) :
    ∃ v t, Ready e pr 232 v t ∧ Segment e u s v t [quiet e 304] ∧ t.mem = s.mem ∧ ∀ k, t.reg k = s.reg k := by
  have rt : Retired u s (jump (-72)) := ProduceInSlashing.retireJump _ _ h.agree h.board _
    (by decide) (by rw [h.pc,pcNat h.code (by decide)];have := h.code.aligned;omega)
  let t := {s with pc := start e + addr 232}
  have cpu : effect s (jump (-72)) = t := by
    change {s with pc := s.pc + (-72#64)} = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨v,live,w⟩ := execute h (by decide) (by decide) _ (by cases pr <;> decide) (decode304 pr _ h.board)
    rt rfl cpu h.code (quiet e 304) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  exact ⟨_,_,⟨live,rfl,h.sp⟩,w,rfl,fun _ => rfl⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
