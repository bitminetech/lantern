import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.RISCV64.AddValidatorToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddValidatorToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry hiding shift
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Profile}

open Lantern.Reference.ForkDataRoot (Wrote)
theorem zeroByte (ha : admitted e m a) (h : Ready e pr i u s)
    (even : i%2 = 0) (lim : i+4 ≤ 424) (base : Reg) (wide : isRVC (half pr i) = false)
    (dec : Dec32 pr u i (putByte 0 base 0)) (loc : Place a p 1) (ptr : s.reg base = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 1] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 1 0 := by
  have eq : s.reg base + (0 : BitVec 12).signExtend 64 = addr p := by rw [ptr];exact BitVec.add_zero _
  have win : RAMWindow (s.reg base + (0 : BitVec 12).signExtend 64) 1 := by
    rw [eq]
    have can := (ha.2.writePerm _ (loc.wr _ (first loc.fit))).1
    rw [ha.1.read] at can
    exact decide_eq_true_eq.mp can
  have rt : Retired u s (putByte 0 base 0) :=
    lantern_rlp_uint256.retireByte u s h.agree h.board base 0 0 win
  let c := writeMem1 s.mem (addr p) 0
  have step : effect s (putByte 0 base 0) = {cpuAdvance s 4 with mem := c} := by
    change {s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem (s.reg base + (0 : BitVec 12).signExtend 64) ((s.reg 0).setWidth 8)} = _
    rw [eq];rfl
  have w : Wrote s.mem c p 1 0 := by
    refine ⟨by simp [readLE,c,writeMem1,byteAt],?_⟩
    intro q z
    have := diff loc.fit z
    simp [c,writeMem1,this,Ne.symm this]
  exact putWord ha h even lim _ wide dec rt rfl step
    (fun q z => ha.2.dataApart q (loc.wr q z)) w
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 1]) eq,rfl⟩)

end Lantern.Proofs.RISCV64.AddValidatorToRegistry
