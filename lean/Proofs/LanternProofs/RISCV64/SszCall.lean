import LanternProofs.RISCV64.Contract
import LanternReference.ExternalBridge

/-!
External callee bridge for `ssz_hash_tree_root` on RISC-V RV64 (`asm-ssz@c2761db2`).

Pinned `asm-ssz@c2761db2` builds `SszReference.Contract.ssz_hash_tree_root`
(`Ssz.Contract.HashTreeRoot.spec`) cleanly, while its ISA proof modules
`SszProofs.RISCV64.ssz_hash_tree_root` currently fail `lake build` at that pin
(stale `Code.lean` offsets after `progressive_root` / `active_fields_word` merge
plus `ValueLevelWalk` / `Spine` / `Copy` errors and `RISCV64/ssz_child_level/Shape.lean:42`
`sorry`).

This module therefore provides a zero-`sorry`, zero-axiom hypothesis-parameterized
callee bridge (`SszCalleeHyp`, `hash_tree_root_call_of_equal`, and
`hash_tree_root_ok_of_sufficient`) over `Lantern.Reference.ExternalBridge.sszHashTreeRootSpec`.
Once `asm-ssz` bumps to a green pin, plugging `SszProofs.RISCV64.ssz_hash_tree_root.equal`
into `hash_tree_root_call_of_equal` yields the concrete ISA call theorem directly.
-/
namespace Lantern.Proofs.RISCV64.SszCall

open Lantern.Reference
open Lantern.Reference.ExternalBridge

/-- Hypothesis witnessing a verified `ssz_hash_tree_root` `Spec.Equal` proof on `RISCV64`. -/
def SszCalleeHyp (M : Ssz.Contract.Machine Ssz.Contract.HashTreeRoot.Args)
    (stepBound : Memory → Ssz.Contract.HashTreeRoot.Args → Nat) : Prop :=
  sszHashTreeRootSpec.Equal .riscv64 stepBound M

/-- Concrete `Lantern`-compatible postconditions extracted from a verified `ssz_hash_tree_root` call. -/
structure HashTreeRootCallResult (M : Ssz.Contract.Machine Ssz.Contract.HashTreeRoot.Args)
    (stepBound : Memory → Ssz.Contract.HashTreeRoot.Args → Nat)
    (e : M.Env) (f : M.Final) (m : Memory) (a : Ssz.Contract.HashTreeRoot.Args)
    (run : Ssz.Contract.Run) : Prop where
  exec : M.exec e f run
  guarantees : sszHashTreeRootSpec.Guarantees .riscv64 stepBound (M.stack e) m a run
  returned : M.returned e f
  stackBound : run.stack ≤ Ssz.Contract.L2.hashTreeRootStack .riscv64
  callees : ∀ c ∈ run.calls, c ∈ sszHashTreeRootSpec.callees
  unchangedOutside : ∀ p, ¬Ssz.Contract.HashTreeRoot.writable m a p →
    ¬M.stack e p → run.after p = m p

/-- Lift an `SszCalleeHyp` (`Spec.Equal` witness) into `HashTreeRootCallResult` at an
admissible entry satisfying `Ssz.Contract.HashTreeRoot.entry`. -/
theorem hash_tree_root_call_of_equal
    {M : Ssz.Contract.Machine Ssz.Contract.HashTreeRoot.Args}
    {stepBound : Memory → Ssz.Contract.HashTreeRoot.Args → Nat}
    (hEq : SszCalleeHyp M stepBound)
    {e : M.Env} {m : Memory} {a : Ssz.Contract.HashTreeRoot.Args}
    (hentry : Ssz.Contract.HashTreeRoot.entry m a)
    (hadm : M.admissible e m a) :
    ∃ f run, HashTreeRootCallResult M stepBound e f m a run := by
  obtain ⟨⟨f, run, hexec⟩, hpost⟩ := hEq e m a hentry hadm
  obtain ⟨hguar, hret⟩ := hpost f run hexec
  exact ⟨f, run, ⟨hexec, hguar, hret, hguar.stack, hguar.calls, hguar.unchanged⟩⟩

/-- When `scratch` has sufficient capacity and `Ssz.Contract.HashTreeRoot.reference` succeeds
with `r`, a `HashTreeRootCallResult` yields `Status.OK` and `HoldsBytes run.after a.root r`. -/
theorem hash_tree_root_ok_of_sufficient
    {M : Ssz.Contract.Machine Ssz.Contract.HashTreeRoot.Args}
    {stepBound : Memory → Ssz.Contract.HashTreeRoot.Args → Nat}
    {e : M.Env} {f : M.Final} {m : Memory} {a : Ssz.Contract.HashTreeRoot.Args}
    {run : Ssz.Contract.Run} {r : ByteArray}
    (hres : HashTreeRootCallResult M stepBound e f m a run)
    (hsuff : Ssz.Contract.HashTreeRoot.sufficient m a)
    (href : Ssz.Contract.HashTreeRoot.reference m a = .ok r) :
    run.status = Status.OK ∧ HoldsBytes run.after a.root r := by
  have hnot : ¬Ssz.Layout.scratchSize m a.scratch < Ssz.Contract.L2.scratchNeed m a.type := by
    change Ssz.Contract.L2.scratchNeed m a.type ≤ Ssz.Layout.scratchSize m a.scratch at hsuff
    omega
  have hr := hres.guarantees.result
  change Ssz.Contract.HashTreeRoot.result m a run.status run.after at hr
  unfold Ssz.Contract.HashTreeRoot.result at hr
  simp only [hnot, ↓reduceIte, href] at hr
  exact ⟨hr.1, holdsBytes_of_sszRootAt run.after a.root r hr.2⟩

end Lantern.Proofs.RISCV64.SszCall
