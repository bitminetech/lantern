import LanternProofs.RISCV64.lantern_seen_size.Products

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_size

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def bitsOffsets : List Nat := [58, 62, 66, 70, 74, 78, 82]

theorem checkedBits (e : Env) (a : Args) {path : List Event}
    (p58 : Point e 58 path) (x n : Nat) (hx : x < 2 ^ 64) (hn : n < 2 ^ 64)
    (hxreg : p58.cursor.s.reg 29 = addr x) (hnreg : p58.cursor.s.reg 6 = addr n) :
    if 2 ^ 64 ≤ n * 320 then
      Nonempty (Point e 148 (path ++ events e a (bitsOffsets.take 3)))
    else if 2 ^ 64 ≤ x + n * 320 then
      Nonempty (Point e 148 (path ++ events e a (bitsOffsets.take 6)))
    else ∃ q : Point e 84 (path ++ events e a bitsOffsets),
      q.cursor.s.reg 29 = addr (x + n * 320) ∧
      q.cursor.s.reg 7 = p58.cursor.s.reg 7 ∧
      q.cursor.s.reg 28 = p58.cursor.s.reg 28 ∧
      q.cursor.s.reg 10 = p58.cursor.s.reg 10 := by
  obtain ⟨p62, h62⟩ := placeWord (a := a) p58 (imm 30 0 320 .ADDI) 30
    (addr 320) (by decide) (by decide) (by decide) (decode58 _ p58.cursor.board)
    rfl
    (retireAddi _ _ p58.cursor.agree p58.cursor.board 30 0 320) rfl rfl (by decide)
  obtain ⟨p66, h66⟩ := placeWord (a := a) p62 (multiply 31 6 30 mulhuOp) 31
    (mult_to_bits_half (l := 64) .Unsigned .Unsigned (p62.cursor.s.reg 6) (p62.cursor.s.reg 30) .High) (by decide) (by decide) (by decide) (decode62 _ p62.cursor.board)
    rfl
    (retireMultiply _ _ p62.cursor.agree p62.cursor.board 31 6 30 mulhuOp) rfl rfl (by decide)
  have hhi : p66.cursor.s.reg 31 = addr (n * 320 / 2 ^ 64) := by
    rw [h66, putSelf _ _ _ _ (by decide), h62, putSelf _ _ _ _ (by decide),
      putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 30), hnreg]
    exact mulhuValue n (Or.inr rfl) hn
  have highFlag : comparison p66.cursor.s 31 0 .BNE = decide (2 ^ 64 ≤ n * 320) := by
    have h := nonzeroFlag (s := p66.cursor.s) (r := 31) (n * 320 < 2 ^ 64)
      (by rw [hhi]; exact highWordZero n (Or.inr rfl) hn)
    simpa only [Nat.not_lt] using h
  by_cases hp : 2 ^ 64 ≤ n * 320
  · rw [ite_eq_left hp]
    obtain ⟨p148, h148⟩ := highBranch (a := a) p66 31 82 true
      (by decide) (by decide) (by decide) (decode66 _ p66.cursor.board)
      rfl rfl rfl (highFlag.trans (decide_eq_true hp))
    exact ⟨⟨p148.cursor, by simpa only [events, bitsOffsets, List.take, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true] using p148.walked, p148.memory⟩⟩
  · rw [ite_eq_right hp]
    obtain ⟨p70, h70⟩ := highBranch (a := a) p66 31 82 false
      (by decide) (by decide) (by decide) (decode66 _ p66.cursor.board)
      rfl rfl rfl (highFlag.trans (decide_eq_false hp))
    obtain ⟨p74, h74⟩ := placeWord (a := a) p70 (multiply 30 6 30 mulOp) 30
      (mult_to_bits_half (l := 64) .Signed .Signed (p70.cursor.s.reg 6) (p70.cursor.s.reg 30) .Low) (by decide) (by decide) (by decide) (decode70 _ p70.cursor.board)
      rfl
      (retireMultiply _ _ p70.cursor.agree p70.cursor.board 30 6 30 mulOp) rfl rfl (by decide)
    obtain ⟨p78, h78⟩ := placeWord (a := a) p74 (alu 31 29 30 .ADD) 31
      (p74.cursor.s.reg 29 + p74.cursor.s.reg 30) (by decide) (by decide) (by decide) (decode74 _ p74.cursor.board)
      rfl
      (retireAdd _ _ p74.cursor.agree p74.cursor.board 31 29 30) rfl rfl (by decide)
    have hl : p74.cursor.s.reg 30 = addr (n * 320) := by
      rw [h74, putSelf _ _ _ _ (by decide), h70, h70, h66,
        putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 31),
        putOther _ _ _ _ _ (by decide : (30 : Reg) ≠ 31), h62,
        putOther _ _ _ _ _ (by decide : (6 : Reg) ≠ 30), putSelf _ _ _ _ (by decide), hnreg]
      exact mulValue n (Or.inr rfl) hn
    have keep (r : Reg) (h30 : r ≠ 30) (h31 : r ≠ 31) :
        p78.cursor.s.reg r = p58.cursor.s.reg r := by
      rw [h78, putOther _ _ _ _ _ h31, h74, putOther _ _ _ _ _ h30,
        h70, h66, putOther _ _ _ _ _ h31, h62, putOther _ _ _ _ _ h30]
    have hx16 : p74.cursor.s.reg 29 = addr x := by
      rw [h74, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30), h70,
        h66, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 31),
        h62, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30), hxreg]
    have total : p78.cursor.s.reg 31 = addr (x + n * 320) := by
      rw [h78, putSelf _ _ _ _ (by decide), hx16, hl, ← BitVec.ofNat_add]
    have sumFlag := lowCarry hx (Nat.lt_of_not_ge hp) ((keep 29 (by decide) (by decide)).trans hxreg) total
    by_cases hs : 2 ^ 64 ≤ x + n * 320
    · rw [ite_eq_left hs]
      obtain ⟨p148, h148⟩ := carryBranch (a := a) p78 31 29 70 true
        (by decide) (by decide) (by decide) (decode78 _ p78.cursor.board)
        rfl rfl rfl (sumFlag.trans (decide_eq_true hs))
      exact ⟨⟨p148.cursor, by simpa only [events, bitsOffsets, List.take, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true] using p148.walked, p148.memory⟩⟩
    · rw [ite_eq_right hs]
      obtain ⟨p82, h82⟩ := carryBranch (a := a) p78 31 29 70 false
        (by decide) (by decide) (by decide) (decode78 _ p78.cursor.board)
        rfl rfl rfl (sumFlag.trans (decide_eq_false hs))
      obtain ⟨p84, h84⟩ := placeHalf (a := a) p82 (cMv 29 31) 29
        (p82.cursor.s.reg 31) (by decide) (by decide) (by decide) (by decide) (decode82 _ p82.cursor.board)
        rfl (retireCMv _ _ p82.cursor.agree p82.cursor.board 29 31) rfl rfl (by decide)
      let q : Point e 84 (path ++ events e a bitsOffsets) :=
        ⟨p84.cursor, by simpa only [events, bitsOffsets, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true] using p84.walked, p84.memory⟩
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · change p84.cursor.s.reg 29 = _
        rw [h84, putSelf _ _ _ _ (by decide), h82, total]
      · change p84.cursor.s.reg 7 = _
        rw [h84, putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 29), h82]
        exact keep 7 (by decide) (by decide)
      · change p84.cursor.s.reg 28 = _
        rw [h84, putOther _ _ _ _ _ (by decide : (28 : Reg) ≠ 29), h82]
        exact keep 28 (by decide) (by decide)
      · change p84.cursor.s.reg 10 = _
        rw [h84, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 29), h82]
        exact keep 10 (by decide) (by decide)

def blocksOffsets : List Nat := [84, 88, 92, 96, 100, 104]

theorem checkedBlocks (e : Env) (a : Args) {path : List Event}
    (p84 : Point e 84 path) (x n : Nat) (hx : x < 2 ^ 64) (hn : n < 2 ^ 64)
    (hxreg : p84.cursor.s.reg 29 = addr x) (hnreg : p84.cursor.s.reg 7 = addr n) :
    if 2 ^ 64 ≤ n * 48 then
      Nonempty (Point e 148 (path ++ events e a (blocksOffsets.take 3)))
    else if 2 ^ 64 ≤ x + n * 48 then
      Nonempty (Point e 148 (path ++ events e a (blocksOffsets.take 6)))
    else ∃ q : Point e 108 (path ++ events e a blocksOffsets),
      q.cursor.s.reg 31 = addr (x + n * 48) ∧
      q.cursor.s.reg 7 = p84.cursor.s.reg 7 ∧
      q.cursor.s.reg 28 = p84.cursor.s.reg 28 ∧
      q.cursor.s.reg 10 = p84.cursor.s.reg 10 := by
  obtain ⟨p88, h88⟩ := placeWord (a := a) p84 (imm 30 0 48 .ADDI) 30
    (addr 48) (by decide) (by decide) (by decide) (decode84 _ p84.cursor.board)
    rfl
    (retireAddi _ _ p84.cursor.agree p84.cursor.board 30 0 48) rfl rfl (by decide)
  obtain ⟨p92, h92⟩ := placeWord (a := a) p88 (multiply 31 7 30 mulhuOp) 31
    (mult_to_bits_half (l := 64) .Unsigned .Unsigned (p88.cursor.s.reg 7) (p88.cursor.s.reg 30) .High) (by decide) (by decide) (by decide) (decode88 _ p88.cursor.board)
    rfl
    (retireMultiply _ _ p88.cursor.agree p88.cursor.board 31 7 30 mulhuOp) rfl rfl (by decide)
  have hhi : p92.cursor.s.reg 31 = addr (n * 48 / 2 ^ 64) := by
    rw [h92, putSelf _ _ _ _ (by decide), h88, putSelf _ _ _ _ (by decide),
      putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 30), hnreg]
    exact mulhuValue n (Or.inl rfl) hn
  have highFlag : comparison p92.cursor.s 31 0 .BNE = decide (2 ^ 64 ≤ n * 48) := by
    have h := nonzeroFlag (s := p92.cursor.s) (r := 31) (n * 48 < 2 ^ 64)
      (by rw [hhi]; exact highWordZero n (Or.inl rfl) hn)
    simpa only [Nat.not_lt] using h
  by_cases hp : 2 ^ 64 ≤ n * 48
  · rw [ite_eq_left hp]
    obtain ⟨p148, h148⟩ := highBranch (a := a) p92 31 56 true
      (by decide) (by decide) (by decide) (decode92 _ p92.cursor.board)
      rfl rfl rfl (highFlag.trans (decide_eq_true hp))
    exact ⟨⟨p148.cursor, by simpa only [events, blocksOffsets, List.take, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true] using p148.walked, p148.memory⟩⟩
  · rw [ite_eq_right hp]
    obtain ⟨p96, h96⟩ := highBranch (a := a) p92 31 56 false
      (by decide) (by decide) (by decide) (decode92 _ p92.cursor.board)
      rfl rfl rfl (highFlag.trans (decide_eq_false hp))
    obtain ⟨p100, h100⟩ := placeWord (a := a) p96 (multiply 30 7 30 mulOp) 30
      (mult_to_bits_half (l := 64) .Signed .Signed (p96.cursor.s.reg 7) (p96.cursor.s.reg 30) .Low) (by decide) (by decide) (by decide) (decode96 _ p96.cursor.board)
      rfl
      (retireMultiply _ _ p96.cursor.agree p96.cursor.board 30 7 30 mulOp) rfl rfl (by decide)
    obtain ⟨p104, h104⟩ := placeWord (a := a) p100 (alu 31 29 30 .ADD) 31
      (p100.cursor.s.reg 29 + p100.cursor.s.reg 30) (by decide) (by decide) (by decide) (decode100 _ p100.cursor.board)
      rfl
      (retireAdd _ _ p100.cursor.agree p100.cursor.board 31 29 30) rfl rfl (by decide)
    have hl : p100.cursor.s.reg 30 = addr (n * 48) := by
      rw [h100, putSelf _ _ _ _ (by decide), h96, h96, h92,
        putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 31),
        putOther _ _ _ _ _ (by decide : (30 : Reg) ≠ 31), h88,
        putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 30), putSelf _ _ _ _ (by decide), hnreg]
      exact mulValue n (Or.inl rfl) hn
    have keep (r : Reg) (h30 : r ≠ 30) (h31 : r ≠ 31) :
        p104.cursor.s.reg r = p84.cursor.s.reg r := by
      rw [h104, putOther _ _ _ _ _ h31, h100, putOther _ _ _ _ _ h30,
        h96, h92, putOther _ _ _ _ _ h31, h88, putOther _ _ _ _ _ h30]
    have hx16 : p100.cursor.s.reg 29 = addr x := by
      rw [h100, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30), h96,
        h92, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 31),
        h88, putOther _ _ _ _ _ (by decide : (29 : Reg) ≠ 30), hxreg]
    have total : p104.cursor.s.reg 31 = addr (x + n * 48) := by
      rw [h104, putSelf _ _ _ _ (by decide), hx16, hl, ← BitVec.ofNat_add]
    have sumFlag := lowCarry hx (Nat.lt_of_not_ge hp) ((keep 29 (by decide) (by decide)).trans hxreg) total
    by_cases hs : 2 ^ 64 ≤ x + n * 48
    · rw [ite_eq_left hs]
      obtain ⟨p148, h148⟩ := carryBranch (a := a) p104 31 29 44 true
        (by decide) (by decide) (by decide) (decode104 _ p104.cursor.board)
        rfl rfl rfl (sumFlag.trans (decide_eq_true hs))
      exact ⟨⟨p148.cursor, by simpa only [events, blocksOffsets, List.take, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true] using p148.walked, p148.memory⟩⟩
    · rw [ite_eq_right hs]
      obtain ⟨p108, h108⟩ := carryBranch (a := a) p104 31 29 44 false
        (by decide) (by decide) (by decide) (decode104 _ p104.cursor.board)
        rfl rfl rfl (sumFlag.trans (decide_eq_false hs))
      let q : Point e 108 (path ++ events e a blocksOffsets) :=
        ⟨p108.cursor, by simpa only [events, blocksOffsets, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true] using p108.walked, p108.memory⟩
      refine ⟨q, ?_, ?_, ?_, ?_⟩
      · exact (h108 31).trans total
      · exact (h108 7).trans (keep 7 (by decide) (by decide))
      · exact (h108 28).trans (keep 28 (by decide) (by decide))
      · exact (h108 10).trans (keep 10 (by decide) (by decide))

end Lantern.Proofs.RISCV64.lantern_seen_size
