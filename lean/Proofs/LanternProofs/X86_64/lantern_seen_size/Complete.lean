import LanternProofs.X86_64.lantern_seen_size.Tail

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

attribute [local irreducible] Lantern.Reference.u64At loopPrefix

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := by
  let k := roomKeys m a
  let b := roomBits m a
  let c := roomBlocks m a
  let h := roomHeaders m a
  let r := roomRoots m a
  have hb : h < 2 ^ 64 := SeenSize.u64At_lt _ _
  have rb : r < 2 ^ 64 := SeenSize.u64At_lt _ _
  have out : outcome false m a = exitFor false k b c h r := rfl
  have start := begin e m a ha he
  by_cases hbad : 2 ^ 31 ≤ k
  · rw [ite_eq_right (Nat.not_lt_of_ge hbad)] at start
    obtain ⟨q⟩ := start
    apply failWith e m a ha .tooManyKeys (by rw [out]; unfold exitFor; rw [ite_eq_left hbad]) (by decide) q
    · rfl
    · rfl
  have hk : k < 2 ^ 31 := Nat.lt_of_not_ge hbad
  rw [ite_eq_left hk] at start
  obtain ⟨init⟩ := start
  obtain ⟨ix⟩ := indexed e m a ha init hk
  obtain ⟨p71, total71, out71⟩ := constantSize e m a ha he ix hk
  have hkey : ¬2 ^ 31 ≤ k := Nat.not_le_of_gt hk
  have bits := checkedProduct e m a ha he bitsPhase p71 (initialSize k) (baseBound k hk) total71 out71
  dsimp only at bits
  change (if 2 ^ 64 ≤ b * 320 then _ else if 2 ^ 64 ≤ throughBits k b then _ else _) at bits
  by_cases hbp : 2 ^ 64 ≤ b * 320
  · rw [ite_eq_left hbp] at bits
    obtain ⟨q⟩ := bits
    apply failWith e m a ha .bitsProduct (by rw [out]; unfold exitFor; rw [ite_eq_right hkey, ite_eq_left hbp]) (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, program, List.drop, List.take, List.map,
        List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  rw [ite_eq_right hbp] at bits
  by_cases hbs : 2 ^ 64 ≤ throughBits k b
  · rw [ite_eq_left hbs] at bits
    obtain ⟨q⟩ := bits
    apply failWith e m a ha .bitsSum (by rw [out]; unfold exitFor; rw [ite_eq_right hkey, ite_eq_right hbp, ite_eq_left hbs]) (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
        List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  rw [ite_eq_right hbs] at bits
  obtain ⟨p90, total90, out90⟩ := bits
  have blocks := checkedProduct e m a ha he blocksPhase p90 (throughBits k b) (Nat.lt_of_not_ge hbs) total90 out90
  dsimp only at blocks
  change (if 2 ^ 64 ≤ c * 48 then _ else if 2 ^ 64 ≤ throughBlocks k b c then _ else _) at blocks
  by_cases hcp : 2 ^ 64 ≤ c * 48
  · rw [ite_eq_left hcp] at blocks
    obtain ⟨q⟩ := blocks
    apply failWith e m a ha .blocksProduct (by rw [out]; unfold exitFor; rw [ite_eq_right hkey, ite_eq_right hbp, ite_eq_right hbs, ite_eq_left hcp]) (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
        List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  rw [ite_eq_right hcp] at blocks
  by_cases hcs : 2 ^ 64 ≤ throughBlocks k b c
  · rw [ite_eq_left hcs] at blocks
    obtain ⟨q⟩ := blocks
    apply failWith e m a ha .blocksSum (by rw [out]; unfold exitFor; rw [ite_eq_right hkey, ite_eq_right hbp, ite_eq_right hbs,
      ite_eq_right hcp, ite_eq_left hcs]) (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
        List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  rw [ite_eq_right hcs] at blocks
  obtain ⟨p109, total109, out109⟩ := blocks
  let p113 := loadRoomWord e m a ha he p109 .rax 32 4 (by decide) (by decide) rfl (by decide)
  let p116 := assign ha p113 (gmov .rcx .rax) .rcx (p113.state.regs.get .rax)
    (by decide) rfl (by decide) (movRegStep _ .rcx .rax p113.frame.2.2.1) (data := []) rfl
  let p120 := shiftRootsCheck e m a ha p116
  have root120 : p120.state.regs.get .rax = addr r := rfl
  have total120 : p120.state.regs.get .r8 = addr (throughBlocks k b c) := total109
  have out120 : p120.state.regs.get .r9 = addr a.size := out109
  have rootCarry : Cc.eval .ne p120.state.flags = decide (2 ^ 64 ≤ r * 128) := by
    change Cc.eval .ne (Flags.shiftFlags .shr .q (addr r) (addr r >>> 57) 57 _ _ _ _) = _
    rw [rootFlag]
    exact decide_eq_decide.mpr ((not_congr (highRootTest rb)).trans Nat.not_lt)
  by_cases hrp : 2 ^ 64 ≤ r * 128
  · let q := jumpToFailure e m a ha p120 .ne 21 true rfl (by decide) rfl
      (rootCarry.trans (decide_eq_true hrp))
    apply failWith e m a ha .rootsProduct
      (by rw [out]; simp only [exitFor, hkey, hbp, hbs, hcp, hcs, hrp, Bool.false_and,
        Bool.false_eq_true, ite_false, ite_true]) (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
        List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  let p122 := jumpToFailure e m a ha p120 .ne 21 false rfl (by decide) rfl
    (rootCarry.trans (decide_eq_false hrp))
  let p126 := shiftAccumulator e m a ha (k := 7) p122 7 rfl (by decide) (by decide) (by decide)
  have roots126 : p126.state.regs.get .rax = addr (r * 128) := by
    change p120.state.regs.get .rax <<< (7 : Nat) = _
    rw [root120, shiftLow]
  have total126 : p126.state.regs.get .r8 = addr (throughBlocks k b c) := total120
  have out126 : p126.state.regs.get .r9 = addr a.size := out120
  let p129 := addRegisters e m a ha p126 rfl (by decide)
  let withRoots := throughBlocks k b c + r * 128
  have total129 : p129.state.regs.get .r8 = addr withRoots := by
    change p126.state.regs.get .r8 + p126.state.regs.get .rax = _
    rw [total126, roots126, ← BitVec.ofNat_add]
  have rootsCarry : Cc.eval .b p129.state.flags = decide (2 ^ 64 ≤ withRoots) := by
    change (Flags.add .q (p126.state.regs.get .r8) (p126.state.regs.get .rax) _).cf = _
    rw [total126, roots126, addCarry (Nat.lt_of_not_ge hcs) (Nat.lt_of_not_ge hrp)]
  by_cases hrs : 2 ^ 64 ≤ withRoots
  · let q := jumpToFailure e m a ha p129 .b 12 true rfl (by decide) rfl
      (rootsCarry.trans (decide_eq_true hrs))
    apply failWith e m a ha .rootsSum
      (by have ht : 2 ^ 64 ≤ throughBlocks k b c + r * 128 := hrs;
          rw [out]; simp only [exitFor, hkey, hbp, hbs, hcp, hcs, hrp, Bool.false_and,
        Bool.false_eq_true, ite_false, Nat.add_zero, ht, ite_true])
      (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
        List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  let p131 := jumpToFailure e m a ha p129 .b 12 false rfl (by decide) rfl
    (rootsCarry.trans (decide_eq_false hrs))
  have total131 : p131.state.regs.get .r8 = addr withRoots := total129
  let p135 := sumHeaders e m a ha he p131
  have eqSize : withRoots + h = exact m a := by
    change throughBlocks k b c + r * 128 + h = throughBlocks k b c + h + r * 128
    omega
  have total135 : p135.state.regs.get .r8 = addr (exact m a) := by
    change p131.state.regs.get .r8 + addr h = _
    rw [total131, ← BitVec.ofNat_add, eqSize]
  have headersCarry : Cc.eval .b p135.state.flags = decide (2 ^ 64 ≤ exact m a) := by
    change (Flags.add .q (p131.state.regs.get .r8) (addr h) _).cf = _
    rw [total131, addCarry (Nat.lt_of_not_ge hrs) hb, eqSize]
  have hnr : ¬2 ^ 64 ≤ throughBlocks k b c + r * 128 := hrs
  have red : exitFor false k b c h r = if 2 ^ 64 ≤ exact m a then .headersSum else .success := by
    have ee : exactSize k b c h r = exact m a := rfl
    simp only [exitFor, hkey, hbp, hbs, hcp, hcs, hrp, Bool.false_and,
      Bool.false_eq_true, ite_false, Nat.add_zero, hnr, Bool.not_false, Bool.true_and, decide_eq_true_eq, ee]
  by_cases hhs : 2 ^ 64 ≤ exact m a
  · let q := jumpToFailure e m a ha p135 .b 6 true rfl (by decide) rfl
      (headersCarry.trans (decide_eq_true hhs))
    apply failWith e m a ha .headersSum (by rw [out, red, ite_eq_left hhs]) (by decide) q
    · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
        List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_false] <;> rfl
    · rfl
  let p137 := jumpToFailure e m a ha p135 .b 6 false rfl (by decide) rfl
    (headersCarry.trans (decide_eq_false hhs))
  refine succeedAt e m a ha he p137 ?_ ?_ (by rw [out, red, ite_eq_right hhs]) total135 out126
  · simp only [path, suffixCount, suffixSteps, productTrace, sumTrace, program, List.drop, List.take,
      List.map, List.append_assoc, List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub, reduceCtorEq, ite_true, ite_false,
      List.append_nil] <;> rfl
  · rfl

end Lantern.Proofs.X86_64.lantern_seen_size
