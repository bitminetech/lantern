import LanternProofs.RISCV64.lantern_node_size.Lists

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

attribute [local irreducible] NodeSize.decodeRoom

theorem rootsNonzero {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {path : List Event} (p : Point e 440 path) (hin : p.cursor.s.reg 10 = addr a.room) :
    let root := n (decodeRoom m a.room) .dbRoots
    if root ≠ 0 then
      ∃ q : Point e 448 (path ++ events e a [440, 444]),
        q.cursor.s.reg 5 = addr root ∧ q.cursor.s.reg 28 = p.cursor.s.reg 28 ∧ q.cursor.s.reg 10 = addr a.room
    else Nonempty (Point e 538 (path ++ events e a [440, 444])) := by
  let root := n (decodeRoom m a.room) .dbRoots
  have fit : root < 2^64 := (decodeRoom m a.room .dbRoots).toNat_lt
  obtain ⟨q, read⟩ := loadAt e m a ha he p 5 88 (by decide) (by decide) (by decide) (by decide)
    (by decide) (decode440 _ p.cursor.board) rfl (by decide) hin
  have v : q.cursor.s.reg 5 = addr root := by
    rw [read, putSelf _ _ _ _ (by decide)]
    exact congrArg addr (decodeField m a.room .dbRoots).symm
  have flag (take : Bool) (h : decide (root = 0) = take) : comparison q.cursor.s 5 0 .BEQ = take := by
    change decide (q.cursor.s.reg 5 = 0#64) = take
    rw [v]
    exact (decide_eq_decide.mpr (addr_zero_iff fit)).trans h
  have shape : (path ++ [atOffset e a 440]) ++ [atOffset e a 444] = path ++ events e a [440, 444] := by
    simp only [events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  dsimp only
  split
  · rename_i good
    obtain ⟨t, regs⟩ := zeroBranch (a := a) q 5 94 false (by decide) (by decide) (by decide)
      (decode444 _ q.cursor.board) rfl (by decide) (by decide) (flag false (decide_eq_false good))
    have acc : t.cursor.s.reg 28 = p.cursor.s.reg 28 := by
      rw [regs, read, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 5)]
    have arg : t.cursor.s.reg 10 = addr a.room := by
      rw [regs, read, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 5), hin]
    exact shape ▸ ⟨t, (regs 5).trans v, acc, arg⟩
  · rename_i bad
    obtain ⟨t, _⟩ := zeroBranch (a := a) q 5 94 true (by decide) (by decide) (by decide)
      (decode444 _ q.cursor.board) rfl (by decide) (by decide)
      (flag true (decide_eq_true (Classical.byContradiction bad)))
    exact ⟨shape ▸ t⟩

theorem rootsPower {e : Env} {a : Args} {path : List Event} (p : Point e 448 path)
    (root : Nat) (fit : root < 2^64) (nz : root ≠ 0) (hroot : p.cursor.s.reg 5 = addr root) :
    if root.isPowerOfTwo then
      ∃ q : Point e 460 (path ++ events e a [448, 452, 456]),
        q.cursor.s.reg 5 = addr root ∧ q.cursor.s.reg 28 = p.cursor.s.reg 28 ∧ q.cursor.s.reg 10 = p.cursor.s.reg 10
    else Nonempty (Point e 538 (path ++ events e a [448, 452, 456])) := by
  let minus := p.cursor.s.reg 5 + (-1#64)
  have site448 : WordSite 448 (imm 6 5 (-1) .ADDI) := ⟨by decide, by decide, by decide, decode448⟩
  obtain ⟨q, hq⟩ := actWord (a := a) p site448 6 minus rfl
    (retireAddi _ _ p.cursor.agree p.cursor.board 6 5 (-1)) rfl rfl (by decide)
  let bits := q.cursor.s.reg 6 &&& q.cursor.s.reg 5
  have site452 : WordSite 452 (alu 6 6 5 .AND) := ⟨by decide, by decide, by decide, decode452⟩
  obtain ⟨t, ht⟩ := actWord (a := a) q site452 6 bits rfl
    (retireAnd _ _ q.cursor.agree q.cursor.board 6 6 5) rfl rfl (by decide)
  have prev (r : Reg) (h : r ≠ 6) : t.cursor.s.reg r = p.cursor.s.reg r := by
    rw [ht, putOther _ _ _ _ _ h, hq, putOther _ _ _ _ _ h]
  have test : t.cursor.s.reg 6 = addr root &&& (addr root - 1#64) := by
    rw [ht, putSelf _ _ _ _ (by decide)]
    dsimp only [bits]
    rw [hq, putSelf _ _ _ _ (by decide), putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6)]
    dsimp only [minus]
    rw [hroot, BitVec.and_comm, BitVec.sub_eq_add_neg]
  have hpower : t.cursor.s.reg 6 = 0#64 ↔ root.isPowerOfTwo := test ▸ rootsTest fit nz
  have flag := nonzeroFlag root.isPowerOfTwo hpower
  have eq : ((path ++ [atOffset e a 448]) ++ [atOffset e a 452]) ++
      [atOffset e a 456] = path ++ events e a [448, 452, 456] := by
    simp only [events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  split
  · rename_i ok
    obtain ⟨u, regs⟩ := highBranch (a := a) t 6 82 false (by decide) (by decide) (by decide)
      (decode456 _ t.cursor.board) rfl (by decide) (by decide)
      (flag.trans (decide_eq_false (not_not_intro ok)))
    exact eq ▸ ⟨u, (regs 5).trans ((prev 5 (by decide)).trans hroot),
      (regs 28).trans (prev 28 (by decide)), (regs 10).trans (prev 10 (by decide))⟩
  · rename_i bad
    obtain ⟨u, _⟩ := highBranch (a := a) t 6 82 true (by decide) (by decide) (by decide)
      (decode456 _ t.cursor.board) rfl (by decide) (by decide) (flag.trans (decide_eq_true bad))
    exact ⟨eq ▸ u⟩

theorem rootsWidth {e : Env} {a : Args} {path : List Event} (p : Point e 460 path)
    (root : Nat) (fit : root < 2^64) (hroot : p.cursor.s.reg 5 = addr root) :
    if root * 8 < 2^64 then
      ∃ q : Point e 470 (path ++ events e a [460, 464, 468]),
        q.cursor.s.reg 5 = addr (root * 8) ∧ q.cursor.s.reg 28 = p.cursor.s.reg 28 ∧ q.cursor.s.reg 10 = p.cursor.s.reg 10
    else Nonempty (Point e 538 (path ++ events e a [460, 464])) := by
  let high := p.cursor.s.reg 5 >>> (61 : Nat)
  have site460 : WordSite 460 (shift 6 5 61 .SRLI) := ⟨by decide, by decide, by decide, decode460⟩
  obtain ⟨q, hq⟩ := actWord (a := a) p site460 6 high rfl
    (retireSrl _ _ p.cursor.agree p.cursor.board 6 5 61) rfl rfl (by decide)
  have q6 : q.cursor.s.reg 6 = addr root >>> (61 : Nat) := by
    rw [hq, putSelf _ _ _ _ (by decide)]
    dsimp only [high]
    rw [hroot]
  have hz : q.cursor.s.reg 6 = 0#64 ↔ root * 8 < 2^64 := q6 ▸ rootBytesHigh fit
  have flag := nonzeroFlag (root * 8 < 2^64) hz
  have eq : (path ++ [atOffset e a 460]) ++ [atOffset e a 464] = path ++ events e a [460, 464] := by
    simp only [events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  split
  · rename_i pass
    obtain ⟨t, regs⟩ := highBranch (a := a) q 6 74 false (by decide) (by decide) (by decide)
      (decode464 _ q.cursor.board) rfl (by decide) (by decide) (flag.trans (decide_eq_false (not_not_intro pass)))
    let scaled := t.cursor.s.reg 5 <<< (3 : Nat)
    have site468 : HalfSite 468 (cSll 5 3) := ⟨by decide, by decide, by decide, by decide, decode468⟩
    obtain ⟨u, hu⟩ := actHalf (a := a) t site468 5 scaled rfl
      (retireCSll _ _ t.cursor.agree t.cursor.board 5 3) rfl rfl (by decide)
    have out : u.cursor.s.reg 5 = addr (root * 8) := by
      rw [hu, putSelf _ _ _ _ (by decide)]
      dsimp only [scaled]
      rw [regs, hq, putOther _ _ _ _ _ (by decide : (5 : Reg) ≠ 6), hroot, rootBytesLow]
    have prev (r : Reg) (r5 : r ≠ 5) (r6 : r ≠ 6) : u.cursor.s.reg r = p.cursor.s.reg r := by
      rw [hu, putOther _ _ _ _ _ r5, regs, hq, putOther _ _ _ _ _ r6]
    have shape : (((path ++ [atOffset e a 460]) ++ [atOffset e a 464]) ++ [atOffset e a 468]) =
        path ++ events e a [460, 464, 468] := by
      simp only [events, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    exact shape ▸ ⟨u, out, prev 28 (by decide) (by decide), prev 10 (by decide) (by decide)⟩
  · rename_i bad
    obtain ⟨t, _⟩ := highBranch (a := a) q 6 74 true (by decide) (by decide) (by decide)
      (decode464 _ q.cursor.board) rfl (by decide) (by decide) (flag.trans (decide_eq_true bad))
    exact ⟨eq ▸ t⟩

theorem rootSumSite : SumSite 472 66 :=
  ⟨⟨by decide, by decide, by decide, decode472⟩, ⟨by decide, by decide, by decide, by decide, decode476⟩,
    by decide, by decide⟩

end Lantern.Proofs.RISCV64.lantern_node_size
