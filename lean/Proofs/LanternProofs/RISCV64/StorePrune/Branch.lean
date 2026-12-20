import LanternProofs.RISCV64.StorePrune.GateOps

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


theorem op46 (ha : Admitted e m a) (h : At e 46 s)
    (flag : Prop) [Decidable flag] (test : ((s.cpu.reg 5).toNat < (s.cpu.reg 7).toNat) ↔ flag) :
    ∃ t : Final, At e (if flag then 424 else 50) t ∧
      Segment e s.sail s.cpu t.sail t.cpu [quiet e 46] ∧
      (∀ g, t.cpu.reg g = s.cpu.reg g) ∧ t.cpu.mem = s.cpu.mem := by
  let c := {s.cpu with pc := start e + addr (if flag then 424 else 50)}
  have r := h.ready
  have rt : Retired s.sail s.cpu 4 (br 5 7 378 .BLTU) :=
    lantern_seen_size.retireBltu _ _ r.agree r.board 5 7 378
      (branchEven r (by decide) (by decide) _ (by decide))
  have act : cpuStep s.cpu (br 5 7 378 .BLTU) = c := by
    change (if decide ((s.cpu.reg 5).toNat < (s.cpu.reg 7).toNat) then {s.cpu with pc := s.cpu.pc + (378#13).signExtend 64}
        else cpuAdvance s.cpu 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [yes,↓reduceIte,c,r.pc,BitVec.add_assoc];rfl
    · simp only [yes,↓reduceIte,c,cpuAdvance,r.pc,BitVec.add_assoc];rfl
  obtain ⟨v,f,w⟩ := execute32 ha r (by decide) (by decide) _
    (width46 _) (decode46 _ _ r.board) rt rfl act r.code (quiet e 46)
    (Event.mk.injEq .. |>.mpr ⟨r.pc,h.sp,rfl,rfl⟩)
  exact ⟨⟨v,c⟩,⟨⟨f,rfl⟩,h.sp,h.saved,h.k3,h.k4,h.k8,h.k27⟩,w,fun _ => rfl,rfl⟩

end Lantern.Proofs.RISCV64.StorePrune
