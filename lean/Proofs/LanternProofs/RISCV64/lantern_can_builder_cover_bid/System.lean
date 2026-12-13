import LanternProofs.RISCV64.lantern_can_builder_cover_bid.Linked

/-! Preserve the modeled system register files during scalar Sail retirement. -/

namespace Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid

set_option maxRecDepth 16384

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

theorem retireKeepsSystem {readable : Addr → Nat → Bool} {m m' mid : SailMachine} {s : CPU}
    {n : Nat} {i : instruction} {target : Addr} (h : StateAgrees readable m s)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar n i).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have hfinal : (retireScalar n i).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      he, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at hfinal
  have hm := (EStateM.Result.ok.inj hfinal).2
  exact hm.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

theorem retireExpandedKeepsSystem {readable : Addr → Nat → Bool} {m m' mid : SailMachine}
    {s : CPU} {n : Nat} {i expanded : instruction} {target : Addr} (h : StateAgrees readable m s)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar n i).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have hfinal : (retireScalar n i).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hx, he, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at hfinal
  have hm := (EStateM.Result.ok.inj hfinal).2
  exact hm.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

theorem retireGprKeepsSystem {readable : Addr → Nat → Bool} {m m' : SailMachine}
    {s : CPU} {n : Nat} {i : instruction} {dst : Reg} {value : Addr} (h : StateAgrees readable m s)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' :=
  retireKeepsSystem h he (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst value))

theorem retireExpandedGprKeepsSystem {readable : Addr → Nat → Bool} {m m' : SailMachine}
    {s : CPU} {n : Nat} {i expanded : instruction} {dst : Reg} {value : Addr}
    (h : StateAgrees readable m s)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value))
    (hr : (retireScalar n i).run m = .ok true m') : SystemRegistersAgree m m' :=
  retireExpandedKeepsSystem h hx he (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hr
    ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst value))

theorem retireGpr (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i : instruction) (dst : Reg) (value : Addr)
    (he : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s n) dst value) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_gpr m s agree board n i dst value he
  exact ⟨m', hr, hb, ha, retireGprKeepsSystem agree he hr⟩

theorem retireExpandedGpr (m : SailMachine) (s : CPU) (agree : StateAgrees ramWindowPred m s)
    (board : ScalarBoard m) (n : Nat) (i expanded : instruction) (dst : Reg) (value : Addr)
    (hx : (executeSupported i).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s n).pc))
    (he : (executeSupported expanded).run (setNextPC m (cpuAdvance s n).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s n).pc) dst value)) :
    ∃ m', (retireScalar n i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees ramWindowPred m' (cpuPut (cpuAdvance s n) dst value) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hr, hb, ha⟩ := retire_gpr_expanded m s agree board n i expanded dst value hx he
  exact ⟨m', hr, hb, ha, retireExpandedGprKeepsSystem agree hx he hr⟩

end Lantern.Proofs.RISCV64.lantern_can_builder_cover_bid
