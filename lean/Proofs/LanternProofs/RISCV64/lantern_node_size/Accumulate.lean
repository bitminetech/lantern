import LanternProofs.RISCV64.lantern_node_size.Products

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

structure SumSite (off delta : Nat) : Prop where
  check : WordSite off (br 5 28 (BitVec.ofNat 13 delta) .BLTU)
  commit : HalfSite (off + 4) (cMv 28 5)
  target : off + delta = 538
  deltaWord : (BitVec.ofNat 13 delta).signExtend 64 = addr delta

def sumPath (e : Env) (a : Args) (off : Nat) : List Event :=
  [atOffset e a off, atOffset e a (off + 4)]

theorem sumThenMove {e : Env} {a : Args} {start delta : Nat} {path : List Event}
    (p : Point e start path) (whereAt : SumSite start delta) (total term : Nat)
    (ht : total < 2^64) (hw : term < 2^64)
    (hp : p.cursor.s.reg 5 = addr (total + term)) (hprev : p.cursor.s.reg 28 = addr total)
    (hPure : (atOffset e a start).accesses = [])
    (hCommit : (atOffset e a (start + 4)).accesses = []) :
    if total + term < 2^64 then
      ∃ q : Point e (start + 6) (path ++ sumPath e a start),
        q.cursor.s.reg 28 = addr (total + term) ∧ q.cursor.s.reg 10 = p.cursor.s.reg 10
    else Nonempty (Point e 538 (path ++ [atOffset e a start])) := by
  have guard := whereAt.check
  have flag := lowCarry ht hw hprev hp
  split
  · rename_i safe
    obtain ⟨q, regs⟩ := carryBranch p 5 28 delta false guard.fit guard.even guard.word
      (guard.decode _ p.cursor.board) hPure whereAt.target whereAt.deltaWord
      (flag.trans (decide_eq_false (Nat.not_le_of_gt safe)))
    let sum := q.cursor.s.reg 5
    have rt := retireCMv _ _ q.cursor.agree q.cursor.board 28 5
    obtain ⟨out, hOut⟩ := actHalf q whereAt.commit 28 sum rfl rt rfl hCommit.symm (by decide)
    have htrace : (path ++ [atOffset e a start]) ++ [atOffset e a (start + 4)] =
      path ++ sumPath e a start := by simp only [sumPath, List.append_assoc, List.singleton_append]
    have hsum : out.cursor.s.reg 28 = addr (total + term) := by
      rw [hOut, putSelf _ _ _ _ (by decide)]
      exact (regs 5).trans hp
    have harg : out.cursor.s.reg 10 = p.cursor.s.reg 10 := by
      rw [hOut, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 28), regs]
    exact htrace ▸ ⟨out, hsum, harg⟩
  · rename_i overflow
    obtain ⟨q, _⟩ := carryBranch p 5 28 delta true guard.fit guard.even guard.word
      (guard.decode _ p.cursor.board) hPure whereAt.target whereAt.deltaWord
      (flag.trans (decide_eq_true (Nat.le_of_not_gt overflow)))
    exact ⟨q⟩

theorem checkedAccumulate {e : Env} {a : Args} {start delta : Nat} {path : List Event}
    (p : Point e start path) (site : HalfSite start (cAdd 5 28))
    (whereAt : SumSite (start + 2) delta) (total term : Nat)
    (ht : total < 2^64) (hw : term < 2^64)
    (hp : p.cursor.s.reg 5 = addr term) (hprev : p.cursor.s.reg 28 = addr total)
    (hAdd : (atOffset e a start).accesses = [])
    (hPure : (atOffset e a (start + 2)).accesses = [])
    (hCommit : (atOffset e a (start + 2 + 4)).accesses = []) :
    if total + term < 2^64 then
      ∃ q : Point e (start + 8) ((path ++ [atOffset e a start]) ++ sumPath e a (start + 2)),
        q.cursor.s.reg 28 = addr (total + term) ∧ q.cursor.s.reg 10 = p.cursor.s.reg 10
    else Nonempty (Point e 538 ((path ++ [atOffset e a start]) ++ [atOffset e a (start + 2)])) := by
  let v := p.cursor.s.reg 5 + p.cursor.s.reg 28
  have rt := retireCAdd _ _ p.cursor.agree p.cursor.board 5 28
  obtain ⟨q, hq⟩ := actHalf p site 5 v rfl rt rfl hAdd.symm (by decide)
  have hword : q.cursor.s.reg 5 = addr (total + term) := by
    rw [hq, putSelf _ _ _ _ (by decide)]
    change p.cursor.s.reg 5 + p.cursor.s.reg 28 = _
    rw [hp, hprev, ← BitVec.ofNat_add, Nat.add_comm term total]
  have hs : q.cursor.s.reg 28 = addr total := by
    rw [hq, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5), hprev]
  have hx : q.cursor.s.reg 10 = p.cursor.s.reg 10 := by
    rw [hq, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5)]
  have go := sumThenMove q whereAt total term ht hw hword hs hPure hCommit
  split
  · rename_i good
    rw [ite_eq_left good] at go
    obtain ⟨out, reg, arg⟩ := go
    exact ⟨out, reg, arg.trans hx⟩
  · rename_i bad
    rwa [ite_eq_right bad] at go

end Lantern.Proofs.RISCV64.lantern_node_size
