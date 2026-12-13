import LanternProofs.X86_64.lantern_node_size.Lists
import LanternProofs.X86_64.lantern_node_size.Roots
import LanternProofs.X86_64.lantern_node_size.Finish

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def databaseHeaderTrace (e : Env) : List (Val × Instr) :=
  [(e.base + addr 478, imm .add .r8 64), (e.base + addr (478 + 4), ⟨.jcc .b (addr 18), 2⟩)]

def nodeHeaderTrace (e : Env) : List (Val × Instr) :=
  [(e.base + addr 484, mov64 .rax 6272)] ++ accumulationTrace e 491 2

theorem fixedDb {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} (p : Point e 478 tr acs) (total : Nat) (ht : total < 2^64)
    (hreg : p.state.regs.get .r8 = addr total) :
    if total + 64 < 2^64 then
      ∃ q : Point e 484 (tr ++ databaseHeaderTrace e) acs, q.state.regs.get .r8 = addr (total + 64)
    else Nonempty (Point e failureOffset (tr ++ databaseHeaderTrace e) acs) := by
  let q := addToRegister ha p .r8 64 (by decide) rfl (by decide)
  have hflag : Cc.eval .b q.state.flags = decide (2^64 ≤ total + 64) := by
    rw [addRegisterCarry ha p .r8 64 (by decide) rfl (by decide), hreg]
    exact carryAdd ht (by decide : 64 < 2^64) _
  have hs : q.state.regs.get .r8 = addr (total + 64) := by
    rw [addRegisterValue ha p .r8 64 (by decide) rfl (by decide), hreg]
    exact (BitVec.ofNat_add total 64).symm
  split
  · rename_i safe
    let j := jumpToFailure ha q .b 18 2 false rfl (by decide) (by decide)
      (hflag.trans (decide_eq_false (Nat.not_le_of_gt safe)))
    refine ⟨⟨j.state, ?_, j.pc, j.frame⟩, hs⟩
    simpa only [databaseHeaderTrace, List.append_assoc, List.singleton_append] using j.walked
  · rename_i overflow
    let j := jumpToFailure ha q .b 18 2 true rfl (by decide) (by decide)
      (hflag.trans (decide_eq_true (Nat.le_of_not_gt overflow)))
    refine ⟨⟨j.state, ?_, j.pc, j.frame⟩⟩
    simpa only [databaseHeaderTrace, List.append_assoc, List.singleton_append] using j.walked

theorem fixedNode {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {tr acs} (p : Point e 484 tr acs) (total : Nat) (ht : total < 2^64)
    (hreg : p.state.regs.get .r8 = addr total) :
    if total + 6272 < 2^64 then
      ∃ q : Point e 496 (tr ++ nodeHeaderTrace e) acs, q.state.regs.get .r8 = addr (total + 6272)
    else Nonempty (Point e failureOffset (tr ++ nodeHeaderTrace e) acs) := by
  let raw := assign ha p (mov64 .rax 6272) .rax 6272 (by decide) rfl (by decide)
    (movQImmStep _ _ _ _ p.frame.live) (data := []) rfl
  let q : Point e 491 (tr ++ [(e.base + addr 484, mov64 .rax 6272)]) acs :=
    ⟨raw.state, by simpa only [List.append_nil] using raw.walked, raw.pc, raw.frame⟩
  have sumreg : q.state.regs.get .r8 = addr total := hreg
  have amountreg : q.state.regs.get .rax = addr 6272 := rfl
  have replay := checkedAccumulate ha (off := 491) (len := 2) q rfl rfl (by decide)
    total 6272 ht (by decide) sumreg amountreg
  have htrace : (tr ++ [(e.base + addr 484, mov64 .rax 6272)]) ++ accumulationTrace e 491 2 =
      tr ++ nodeHeaderTrace e := List.append_assoc _ _ _
  rw [htrace] at replay
  exact replay

end Lantern.Proofs.X86_64.lantern_node_size
