import LanternProofs.RISCV64.StorePrune.Publish
import LanternProofs.RISCV64.lantern_zero_deltas.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


theorem op208 (ha : Admitted e m a) (h : At e 208 s) :
    ∃ t : Final, At e 142 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 208] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  let t := {s.cpu with pc := start e + addr 142}
  have eq : cpuStep s.cpu (.Make_instruction_C (.C_J 2015)) = t := by
    have jump : s.cpu.pc + ((2015#11 +++ 0#1).signExtend 64) = start e + addr 142 := by
      rw [r.pc,BitVec.add_assoc];rfl
    unfold t;rw [← jump];rfl
  obtain ⟨v,l,w⟩ := execute16 ha r (by decide) (by decide) (by decide) _ (width208 e.pr)
    (decode208 _ _ r.board) (lantern_zero_deltas.retireCJump _ _ r.agree r.board 2015 hp) rfl eq
    r.code (quiet e 208) (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,t⟩,⟨⟨l,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op318 (ha : Admitted e m a) (h : At e 318 s) :
    ∃ t : Final, At e 212 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 318] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  let t := {s.cpu with pc := start e + addr 212}
  have eq : cpuStep s.cpu (.Make_instruction_C (.C_J 1995)) = t := by
    have jump : s.cpu.pc + ((1995#11 +++ 0#1).signExtend 64) = start e + addr 212 := by
      rw [r.pc,BitVec.add_assoc];rfl
    unfold t;rw [← jump];rfl
  obtain ⟨v,l,w⟩ := execute16 ha r (by decide) (by decide) (by decide) _ (width318 e.pr)
    (decode318 _ _ r.board) (lantern_zero_deltas.retireCJump _ _ r.agree r.board 1995 hp) rfl eq
    r.code (quiet e 318) (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,t⟩,⟨⟨l,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op360 (ha : Admitted e m a) (h : At e 360 s) :
    ∃ t : Final, At e 330 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 360] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  let t := {s.cpu with pc := start e + addr 330}
  have eq : cpuStep s.cpu (.Make_instruction_C (.C_J 2033)) = t := by
    have jump : s.cpu.pc + ((2033#11 +++ 0#1).signExtend 64) = start e + addr 330 := by
      rw [r.pc,BitVec.add_assoc];rfl
    unfold t;rw [← jump];rfl
  obtain ⟨v,l,w⟩ := execute16 ha r (by decide) (by decide) (by decide) _ (width360 e.pr)
    (decode360 _ _ r.board) (lantern_zero_deltas.retireCJump _ _ r.agree r.board 2033 hp) rfl eq
    r.code (quiet e 360) (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,t⟩,⟨⟨l,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

end Lantern.Proofs.RISCV64.StorePrune
