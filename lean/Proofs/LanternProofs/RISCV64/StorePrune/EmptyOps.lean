import LanternProofs.RISCV64.StorePrune.Prepare
import LanternProofs.RISCV64.StorePrune.Decode4
import LanternProofs.RISCV64.StorePrune.Decode5
import LanternProofs.RISCV64.StorePrune.Decode13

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

open ForkDataRoot (Put)

theorem op94 (ha : Admitted e m a) (h : At e 94 s)
    (flag : Prop) [Decidable flag] (test : (s.cpu.reg 20 = s.cpu.reg 0) ↔ flag) :
    ∃ t : Final, At e (if flag then 394 else 98) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 94] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 394 else 98)}
  have r := h.ready
  have hp : s.cpu.pc.toNat % 2 = 0 := by rw [r.pc,pcNat r.code (by decide)];have := r.code.aligned;omega
  have rt : Retired s.sail s.cpu 4 (br 20 0 300 .BEQ) := by
    obtain ⟨v,w,f,g,d⟩ := lantern_validator_room.retireBeq _ _ r.agree r.board 20 0 300
      (by decide) hp
    refine ⟨v,w,f,?_,d⟩
    have eq : cpuStep s.cpu (br 20 0 300 .BEQ) =
        lantern_validator_room.cpuStep s.cpu (lantern_validator_room.branch 20 0 300 .BEQ) := by
      change (if decide (s.cpu.reg 20 = s.cpu.reg 0) then {s.cpu with pc := s.cpu.pc + (300#13).signExtend 64}
        else cpuAdvance s.cpu 4) = lantern_validator_room.branchCpu s.cpu (p:=s.cpu.reg 20 = s.cpu.reg 0) 300
      simp only [lantern_validator_room.branchCpu,decide_eq_true_eq];split <;> rfl
    rw [eq];exact g
  have act : cpuStep s.cpu (br 20 0 300 .BEQ) = c := by
    change (if decide (s.cpu.reg 20 = s.cpu.reg 0) then {s.cpu with pc := s.cpu.pc + (300#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width94 _) (decode94 _ _ r.board) rt rfl act r.code (quiet e 94)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

theorem op394 (ha : Admitted e m a) (h : At e 394 s) :
    ∃ t : Final, At e 398 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 394] ∧
      Put s.cpu t.cpu 10 (33) := by
  obtain ⟨v,c,rc,w,g⟩ := write32 ha h.ready (by decide) (by decide) _
    (width394 e.pr) (decode394 _ _ h.ready.board)
    (lantern_seen_size.retireAddi s.sail s.cpu h.ready.agree h.ready.board 10 0 33) rfl 10 (by decide) (33) rfl
    (y:=quiet e 394) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op138 (ha : Admitted e m a) (h : At e 138 s) :
    ∃ t : Final, At e 140 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 138] ∧
      Put s.cpu t.cpu 22 (0) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width138 e.pr) (decode138 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 22 0) rfl 22 (by decide) (0) rfl
    (y:=quiet e 138) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

theorem op140 (ha : Admitted e m a) (h : At e 140 s) :
    ∃ t : Final, At e 142 t ∧ Segment e s.sail s.cpu t.sail t.cpu [quiet e 140] ∧
      Put s.cpu t.cpu 23 (0) := by
  obtain ⟨v,c,rc,w,g⟩ := write16 ha h.ready (by decide) (by decide) (by decide) _
    (width140 e.pr) (decode140 _ _ h.ready.board)
    (lantern_seen_size.retireCLi s.sail s.cpu h.ready.agree h.ready.board 23 0) rfl 23 (by decide) (0) rfl
    (y:=quiet e 140) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,h.change rc g (by decide),w,g⟩

end Lantern.Proofs.RISCV64.StorePrune
