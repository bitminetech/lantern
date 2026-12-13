import LanternProofs.RISCV64.lantern_node_size.Roots
import LanternProofs.RISCV64.lantern_node_size.Finish

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem responseSumSite : SumSite 74 464 :=
  ⟨⟨by decide, by decide, by decide, decode74⟩, ⟨by decide, by decide, by decide, by decide, decode78⟩,
    by decide, by decide⟩

theorem dbSumSite : SumSite 510 28 :=
  ⟨⟨by decide, by decide, by decide, decode510⟩, ⟨by decide, by decide, by decide, by decide, decode514⟩,
    by decide, by decide⟩

theorem fixedDb {e : Env} {a : Args} {path : List Event} (p : Point e 506 path)
    (total : Nat) (ht : total < 2^64) (hreg : p.cursor.s.reg 28 = addr total) :
    if total + 64 < 2^64 then
      ∃ q : Point e 516 ((path ++ [atOffset e a 506]) ++ sumPath e a 510),
        q.cursor.s.reg 28 = addr (total + 64)
    else Nonempty (Point e 538 ((path ++ [atOffset e a 506]) ++ [atOffset e a 510])) := by
  let v := p.cursor.s.reg 28 + addr 64
  have site506 : WordSite 506 (imm 5 28 64 .ADDI) := ⟨by decide, by decide, by decide, decode506⟩
  obtain ⟨q, hq⟩ := actWord (a := a) p site506 5 v rfl
    (retireAddi _ _ p.cursor.agree p.cursor.board 5 28 64) rfl rfl (by decide)
  have h5 : q.cursor.s.reg 5 = addr (total + 64) := by
    rw [hq, putSelf _ _ _ _ (by decide)]
    dsimp only [v]
    rw [hreg, ← BitVec.ofNat_add]
  have h28 : q.cursor.s.reg 28 = addr total := by
    rw [hq, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5), hreg]
  have go := sumThenMove (a := a) q dbSumSite total 64 ht (by decide) h5 h28 rfl rfl
  split
  · rename_i fits
    rw [ite_eq_left fits] at go
    obtain ⟨r, acc, _⟩ := go
    exact ⟨r, acc⟩
  · rename_i bad
    rwa [ite_eq_right bad] at go

theorem fixedNode {e : Env} {a : Args} {path : List Event} (p : Point e 516 path)
    (total : Nat) (ht : total < 2^64) (hreg : p.cursor.s.reg 28 = addr total) :
    if total + 6272 < 2^64 then
      ∃ q : Point e 530 (path ++ events e a [516, 518, 522, 526]),
        q.cursor.s.reg 5 = addr (total + 6272)
    else Nonempty (Point e 538 (path ++ events e a [516, 518, 522, 526])) := by
  have site516 : HalfSite 516 (cLui 6 2) := ⟨by decide, by decide, by decide, by decide, decode516⟩
  obtain ⟨q, hq⟩ := actHalf (a := a) p site516 6 8192 rfl
    (retireCLui _ _ p.cursor.agree p.cursor.board) rfl rfl (by decide)
  let s := q.cursor.s.reg 6 + (-1920#64)
  have site518 : WordSite 518 (imm 6 6 (-1920) .ADDI) := ⟨by decide, by decide, by decide, decode518⟩
  obtain ⟨r, hr⟩ := actWord (a := a) q site518 6 s rfl
    (retireAddi _ _ q.cursor.agree q.cursor.board 6 6 (-1920)) rfl rfl (by decide)
  have h6 : r.cursor.s.reg 6 = addr 6272 := by
    rw [hr, putSelf _ _ _ _ (by decide)]
    dsimp only [s]
    rw [hq, putSelf _ _ _ _ (by decide)]
    rfl
  have h28 : r.cursor.s.reg 28 = addr total := by
    rw [hr, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6), hq,
      putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 6), hreg]
  let result := r.cursor.s.reg 28 + r.cursor.s.reg 6
  have site522 : WordSite 522 (alu 5 28 6 .ADD) := ⟨by decide, by decide, by decide, decode522⟩
  obtain ⟨t, added⟩ := actWord (a := a) r site522 5 result rfl
    (retireAdd _ _ r.cursor.agree r.cursor.board 5 28 6) rfl rfl (by decide)
  have t5 : t.cursor.s.reg 5 = addr (total + 6272) := by
    rw [added, putSelf _ _ _ _ (by decide)]
    dsimp only [result]
    rw [h28, h6, ← BitVec.ofNat_add]
  have t28 : t.cursor.s.reg 28 = addr total := by
    rw [added, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5), h28]
  have overflow := lowCarry ht (by decide : 6272 < 2^64) t28 t5
  have eq : (((path ++ [atOffset e a 516]) ++ [atOffset e a 518]) ++
      [atOffset e a 522]) ++ [atOffset e a 526] = path ++ events e a [516, 518, 522, 526] := by
    simp only [events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  split
  · rename_i fit
    obtain ⟨u, regs⟩ := carryBranch (a := a) t 5 28 12 false (by decide) (by decide) (by decide)
      (decode526 _ t.cursor.board) rfl (by decide) (by decide)
      (overflow.trans (decide_eq_false (Nat.not_le_of_gt fit)))
    exact eq ▸ ⟨u, (regs 5).trans t5⟩
  · rename_i bad
    obtain ⟨u, _⟩ := carryBranch (a := a) t 5 28 12 true (by decide) (by decide) (by decide)
      (decode526 _ t.cursor.board) rfl (by decide) (by decide)
      (overflow.trans (decide_eq_true (Nat.le_of_not_gt bad)))
    exact ⟨eq ▸ u⟩

end Lantern.Proofs.RISCV64.lantern_node_size
