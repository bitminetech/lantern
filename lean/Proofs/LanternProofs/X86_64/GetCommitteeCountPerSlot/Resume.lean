import LanternProofs.X86_64.lantern_get_seed.Equal
import LanternProofs.X86_64.lantern_committee_key.Equal
import LanternProofs.X86_64.lantern_committee_find.Equal
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Calls

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


/-- A completed RET to the caller is live. A fault would leave RIP on a
callee instruction, which cannot also be the continuation address. -/
theorem liveAfter {fetch : Cpu → Option Instr} {back : Val}
    (miss : ∀ s : Cpu, s.rip = back → fetch s = none)
    {s f : Cpu} {tr : List (Val × Instr)} {d : Nat}
    (hrun : Run fetch s tr f)
    (hcl : closes d tr = true)
    (hret : f.rip = back) : f.ms = none := by
  induction hrun generalizing d with
  | nil _ => simp [closes] at hcl
  | @step s i rest out live fetched hrest ih =>
    by_cases hr : isReturn i = true
    · cases d with
      | zero =>
        simp only [closes, hr, ↓reduceIte, List.isEmpty_iff] at hcl
        subst hcl
        cases hrest
        have hi : i.op = .ret := by
          unfold isReturn at hr
          cases hop : i.op <;> simp [hop] at hr
          rfl
        have hstop : s.stopped = false := by simp [Cpu.stopped, live]
        by_cases hcan : canonical (s.readMem Size.q (s.regs.get GPR.rsp)) = true
        · simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.setReg, live]
        · exfalso
          have hrip_stay : (X86.step i s).rip = s.rip := by
            simp [X86.step, hstop, hi, Op.lockIllegal, hcan, Cpu.halt, live]
          rw [hrip_stay] at hret
          have hnone := miss s hret
          rw [hnone] at fetched
          cases fetched
      | succ d' =>
        simp only [closes, hr, ↓reduceIte] at hcl
        exact ih hcl hret
    · by_cases hc : isCall i = true
      · simp only [closes, hr, Bool.false_eq_true, ↓reduceIte, hc] at hcl
        exact ih hcl hret
      · simp only [closes, hr, Bool.false_eq_true, ↓reduceIte, hc] at hcl
        exact ih hcl hret

theorem includeRun {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (includeRun hagree hrest)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
