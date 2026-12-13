import LanternProofs.ARM64.lantern_node_size.Roots

namespace Lantern.Proofs.ARM64.lantern_node_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize Lantern.Proofs.NodeSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem fixedDb {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} (p : Point e a 504 path) (total : Nat) (ht : total < 2^64)
    (hreg : value p.state 12 = addr total) :
    if total + 64 < 2^64 then
      ∃ q : Point e a 512 (path ++ [504, 508]), value q.state 12 = addr (total + 64)
    else Nonempty (Point e a failureOffset (path ++ [504, 508])) := by
  let flags := (AddWithCarry64 (value p.state 12) 64 false).2
  let s := flagAssign ha (i := ⟨126, by decide⟩) p 12 (value p.state 12 + 64) flags (by decide)
    (d := .addSubImm .W64 .ADDS (r 12) (r 12) 64 false) rfl rfl rfl rfl
    (addsImmStep e.prog p.state 12 12 64)
  have sum : value s.state 12 = addr (total + 64) := by
    change value ((put p.state 12 (value p.state 12 + 64)).setPState flags).advancePC 12 = _
    rw [value_advancePC, value_setPState, value_put_same _ _ (by decide : 12 < 31), hreg]
    exact addrAdd total 64
  have overflow : s.state.pstate.c = decide (2^64 ≤ total + 64) := by
    change flags.c = _
    dsimp only [flags]
    rw [addWithCarry64_false_c, hreg, addr_exact ht]
    rfl
  split
  · rename_i fit
    let q := checkCarry ha (i := ⟨127, by decide⟩) s false (by decide)
      (overflow.trans (decide_eq_false (Nat.not_le_of_gt fit))) rfl
    refine ⟨⟨q.state, ?_, q.frame, q.atPC⟩, (value_setPC _ _ _).trans sum⟩
    simpa only [List.append_assoc, List.singleton_append] using q.seg
  · rename_i bad
    let q := checkCarry ha (i := ⟨127, by decide⟩) s true (by decide)
      (overflow.trans (decide_eq_true (Nat.le_of_not_gt bad))) rfl
    refine ⟨⟨q.state, ?_, q.frame, q.atPC⟩⟩
    simpa only [List.append_assoc, List.singleton_append] using q.seg

theorem fixedNode {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {path : List Nat} (p : Point e a 512 path) (total : Nat) (ht : total < 2^64)
    (hreg : value p.state 12 = addr total) :
    if total + 6272 < 2^64 then
      ∃ q : Point e a 524 (path ++ [512, 516, 520]), value q.state 12 = addr (total + 6272)
    else Nonempty (Point e a failureOffset (path ++ [512, 516, 520])) := by
  let s := assign ha (i := ⟨128, by decide⟩) p 10 (addr 6272) (by decide) (d := movZ 10 6272)
      rfl rfl rfl rfl (moveStep e.prog p.state 10 6272)
  have amount : value s.state 10 = addr 6272 := by
    exact (value_advancePC _ _).trans (value_put_same _ _ (by decide) _)
  have before : value s.state 12 = addr total := by
    exact (value_advancePC _ _).trans ((value_put_ne _ _ _ (by decide) (by decide)
      (by decide : 12 ≠ 10) _).trans hreg)
  have out := checkedAdd ha (i := 129) s 10 total 6272 (by decide)
    (by decide) ht (by decide) before amount rfl rfl
  have shape : (path ++ [512]) ++ sumPrefix 129 = path ++ [512, 516, 520] := by
    simp only [sumPrefix, List.append_assoc, List.singleton_append]
  change (if total + 6272 < 2^64 then
    ∃ q : Point e a 524 ((path ++ [512]) ++ sumPrefix 129),
      value q.state 12 = addr (total + 6272)
    else Nonempty (Point e a failureOffset ((path ++ [512]) ++ sumPrefix 129))) at out
  rwa [shape] at out

end Lantern.Proofs.ARM64.lantern_node_size
