import LanternProofs.RISCV64.lantern_seen_size.Finish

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

private theorem failWith (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (x : Exit) (hx : outcome true m a = x) (hne : x ≠ .success)
    {trace : List Event} (past : Point e 148 trace)
    (htrace : events e a (checkedOffsets m a x) = trace) :
    Nonempty (Replay e m a) := by
  apply failAt e m a ha past
  · simp only [offsets, hx, ite_eq_right hne, events, List.map_append, List.map_cons, List.map_nil]
    rw [← htrace]
    rfl
  · exact hx ▸ hne

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) : Nonempty (Replay e m a) := by
  let k := roomKeys m a
  let b := roomBits m a
  let c := roomBlocks m a
  let h := roomHeaders m a
  let r := roomRoots m a
  have kb : k < 2 ^ 64 := SeenSize.u64At_lt _ _
  have bb : b < 2 ^ 64 := SeenSize.u64At_lt _ _
  have cb : c < 2 ^ 64 := SeenSize.u64At_lt _ _
  have hb : h < 2 ^ 64 := SeenSize.u64At_lt _ _
  have rb : r < 2 ^ 64 := SeenSize.u64At_lt _ _
  have out : outcome true m a = exitFor true k b c h r := rfl
  have ix := indexed e m a ha he
  change (if k < 2 ^ 31 then Nonempty (IndexReady e m a)
    else Nonempty (Point e 148 (events e a setupOffsets))) at ix
  by_cases hbad : 2 ^ 31 ≤ k
  · rw [ite_eq_right (Nat.not_lt_of_ge hbad)] at ix
    obtain ⟨q⟩ := ix
    apply failWith e m a ha .tooManyKeys (by rw [out]; simp [exitFor, hbad]) (by decide) q
    rfl
  have hk : k < 2 ^ 31 := Nat.lt_of_not_ge hbad
  rw [ite_eq_left hk] at ix
  obtain ⟨i⟩ := ix
  obtain ⟨s⟩ := constantSize e m a hk i
  have bits := checkedBits e a s.p (initialSize k) b (baseBound _ hk) bb s.total s.bits
  have hkey : ¬2 ^ 31 ≤ k := Nat.not_le_of_gt hk
  by_cases hbp : 2 ^ 64 ≤ b * 320
  · rw [ite_eq_left hbp] at bits
    obtain ⟨q⟩ := bits
    apply failWith e m a ha .bitsProduct (by rw [out]; simp [exitFor, hkey, hbp]) (by decide) q
    exact List.map_append
  rw [ite_eq_right hbp] at bits
  by_cases hbs : 2 ^ 64 ≤ throughBits k b
  · rw [ite_eq_left (show 2 ^ 64 ≤ initialSize k + b * 320 from hbs)] at bits
    obtain ⟨q⟩ := bits
    apply failWith e m a ha .bitsSum (by rw [out]; simp [exitFor, hkey, hbp, hbs]) (by decide) q
    exact List.map_append
  rw [ite_eq_right (show ¬2 ^ 64 ≤ initialSize k + b * 320 from hbs)] at bits
  obtain ⟨p84, total84, blocks84, headers84, input84⟩ := bits
  have blocks := checkedBlocks e a p84 (throughBits k b) c (Nat.lt_of_not_ge hbs) cb
    total84 (blocks84.trans s.blocks)
  by_cases hcp : 2 ^ 64 ≤ c * 48
  · rw [ite_eq_left hcp] at blocks
    obtain ⟨q⟩ := blocks
    apply failWith e m a ha .blocksProduct (by rw [out]; simp [exitFor, hkey, hbp, hbs, hcp]) (by decide) q
    simp only [checkedOffsets, beforeBits, events, List.map_append]
  rw [ite_eq_right hcp] at blocks
  by_cases hcs : 2 ^ 64 ≤ throughBlocks k b c
  · rw [ite_eq_left (show 2 ^ 64 ≤ throughBits k b + c * 48 from hcs)] at blocks
    obtain ⟨q⟩ := blocks
    apply failWith e m a ha .blocksSum (by rw [out]; simp [exitFor, hkey, hbp, hbs, hcp, hcs]) (by decide) q
    simp only [checkedOffsets, beforeBits, events, List.map_append]
  rw [ite_eq_right (show ¬2 ^ 64 ≤ throughBits k b + c * 48 from hcs)] at blocks
  obtain ⟨p108, total108, _, headers108, input108⟩ := blocks
  obtain ⟨p112, h112⟩ := placeWord (a := a) p108 (alu 30 31 28 .ADD) 30
    (p108.cursor.s.reg 31 + p108.cursor.s.reg 28) (by decide) (by decide) (by decide)
    (decode108 _ p108.cursor.board) rfl
    (retireAdd _ _ p108.cursor.agree p108.cursor.board 30 31 28) rfl rfl (by decide)
  have headerWord : p108.cursor.s.reg 28 = addr h := headers108.trans (headers84.trans s.headers)
  have headerTotal : p112.cursor.s.reg 30 = addr (throughBlocks k b c + h) := by
    rw [h112, putSelf _ _ _ _ (by decide), total108, headerWord, ← BitVec.ofNat_add]
    rfl
  have blocks112 : p112.cursor.s.reg 31 = addr (throughBlocks k b c) := by
    rw [h112, putOther _ _ _ _ _ (by decide : (31 : Reg) ≠ 30)]
    exact total108
  have headFlag := lowCarry (Nat.lt_of_not_ge hcs) hb blocks112 headerTotal
  by_cases hhs : 2 ^ 64 ≤ throughBlocks k b c + h
  · obtain ⟨q, _⟩ := carryBranch (a := a) p112 30 31 36 true
      (by decide) (by decide) (by decide) (decode112 _ p112.cursor.board)
      rfl rfl rfl (headFlag.trans (decide_eq_true hhs))
    apply failWith e m a ha .headersSum (by rw [out]; simp [exitFor, hkey, hbp, hbs, hcp, hcs, hhs]) (by decide) q
    simp only [checkedOffsets, beforeBits, headerOffsets, events, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨p116, h116⟩ := carryBranch (a := a) p112 30 31 36 false
    (by decide) (by decide) (by decide) (decode112 _ p112.cursor.board)
    rfl rfl rfl (headFlag.trans (decide_eq_false hhs))
  have in116 : p116.cursor.s.reg 10 = addr a.room := by
    rw [h116, h112, putOther _ _ _ _ _ (by decide : (10 : Reg) ≠ 30)]
    exact input108.trans (input84.trans s.input)
  obtain ⟨p120, h120⟩ := loadAt e m a ha he p116 7 32
    (by decide) (by decide) (by decide) (by decide) (by decide) (decode116 _ p116.cursor.board)
    rfl (by decide) in116
  obtain ⟨p124, h124⟩ := placeWord (a := a) p120 (shift 31 7 57 .SRLI) 31
    (p120.cursor.s.reg 7 >>> (57 : Nat)) (by decide) (by decide) (by decide)
    (decode120 _ p120.cursor.board) rfl
    (retireSrl _ _ p120.cursor.agree p120.cursor.board 31 7 57) rfl rfl (by decide)
  have upper : p124.cursor.s.reg 31 = 0#64 ↔ r * 128 < 2 ^ 64 := by
    rw [h124, putSelf _ _ _ _ (by decide), h120, putSelf _ _ _ _ (by decide)]
    exact highRootTest rb
  have rootFlag : comparison p124.cursor.s 31 0 .BNE = decide (2 ^ 64 ≤ r * 128) := by
    simpa only [Nat.not_lt] using nonzeroFlag (r := 31) _ upper
  by_cases hrp : 2 ^ 64 ≤ r * 128
  · obtain ⟨q, _⟩ := highBranch (a := a) p124 31 24 true
      (by decide) (by decide) (by decide) (decode124 _ p124.cursor.board)
      rfl rfl rfl (rootFlag.trans (decide_eq_true hrp))
    apply failWith e m a ha .rootsProduct (by rw [out]; simp [exitFor, hkey, hbp, hbs, hcp, hcs, hhs, hrp]) (by decide) q
    simp only [checkedOffsets, beforeBits, headerOffsets, rootPrefixOffsets, events, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨p128, h128⟩ := highBranch (a := a) p124 31 24 false
    (by decide) (by decide) (by decide) (decode124 _ p124.cursor.board)
    rfl rfl rfl (rootFlag.trans (decide_eq_false hrp))
  obtain ⟨p130, h130⟩ := placeHalf (a := a) p128 (cSll 7 7) 7
    (p128.cursor.s.reg 7 <<< (7 : Nat)) (by decide) (by decide) (by decide) (by decide)
    (decode128 _ p128.cursor.board) rfl
    (retireCSll _ _ p128.cursor.agree p128.cursor.board 7 7) rfl rfl (by decide)
  obtain ⟨p134, h134⟩ := placeWord (a := a) p130 (alu 31 30 7 .ADD) 31
    (p130.cursor.s.reg 30 + p130.cursor.s.reg 7) (by decide) (by decide) (by decide)
    (decode130 _ p130.cursor.board) rfl
    (retireAdd _ _ p130.cursor.agree p130.cursor.board 31 30 7) rfl rfl (by decide)
  have header130 : p130.cursor.s.reg 30 = addr (throughBlocks k b c + h) := by
    rw [h130, putOther _ _ _ _ _ (by decide : (30 : Reg) ≠ 7), h128,
      h124, putOther _ _ _ _ _ (by decide : (30 : Reg) ≠ 31),
      h120, putOther _ _ _ _ _ (by decide : (30 : Reg) ≠ 7), h116, headerTotal]
  have roots130 : p130.cursor.s.reg 7 = addr (r * 128) := by
    rw [h130, putSelf _ _ _ _ (by decide), h128,
      h124, putOther _ _ _ _ _ (by decide : (7 : Reg) ≠ 31),
      h120, putSelf _ _ _ _ (by decide), shiftLow]
    rfl
  have final134 : p134.cursor.s.reg 31 = addr (exact m a) := by
    rw [h134, putSelf _ _ _ _ (by decide), header130, roots130, ← BitVec.ofNat_add]
    rfl
  have header134 : p134.cursor.s.reg 30 = addr (throughBlocks k b c + h) := by
    rw [h134, putOther _ _ _ _ _ (by decide : (30 : Reg) ≠ 31)]
    exact header130
  have finalFlag : comparison p134.cursor.s 31 30 .BLTU =
      decide (2 ^ 64 ≤ throughBlocks k b c + h + r * 128) :=
    lowCarry (Nat.lt_of_not_ge hhs) (Nat.lt_of_not_ge hrp) header134 final134
  by_cases hrs : 2 ^ 64 ≤ throughBlocks k b c + h + r * 128
  · obtain ⟨q, _⟩ := carryBranch (a := a) p134 31 30 14 true
      (by decide) (by decide) (by decide) (decode134 _ p134.cursor.board)
      rfl rfl rfl (finalFlag.trans (decide_eq_true hrs))
    apply failWith e m a ha .rootsSum (by rw [out]; simp [exitFor, hkey, hbp, hbs, hcp, hcs, hhs, hrp, hrs]) (by decide) q
    simp only [checkedOffsets, beforeBits, headerOffsets, rootPrefixOffsets, rootSumOffsets, events, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨p138, h138⟩ := carryBranch (a := a) p134 31 30 14 false
    (by decide) (by decide) (by decide) (decode134 _ p134.cursor.board)
    rfl rfl rfl (finalFlag.trans (decide_eq_false hrs))
  obtain ⟨p140, h140⟩ := placeHalf (a := a) p138 (cMv 30 31) 30
    (p138.cursor.s.reg 31) (by decide) (by decide) (by decide) (by decide)
    (decode138 _ p138.cursor.board) rfl
    (retireCMv _ _ p138.cursor.agree p138.cursor.board 30 31) rfl rfl (by decide)
  have hx : outcome true m a = .success := by
    rw [out]
    simp [exitFor, hkey, hbp, hbs, hcp, hcs, hhs, hrp, hrs]
  refine succeedAt e m a ha he p140 ?_ hx ?_
  · simp only [offsets, hx, ite_true, checkedOffsets, beforeBits, headerOffsets, rootPrefixOffsets, rootSumOffsets,
      rootFinishOffsets, successOffsets, events, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true]
  · rw [h140, putSelf _ _ _ _ (by decide), h138, final134]

end Lantern.Proofs.RISCV64.lantern_seen_size
