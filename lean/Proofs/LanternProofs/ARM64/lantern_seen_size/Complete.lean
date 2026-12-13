import LanternProofs.ARM64.lantern_seen_size.Products
import LanternProofs.ARM64.lantern_seen_size.Finish

namespace Lantern.Proofs.ARM64.lantern_seen_size

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Models.ARM64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem outcomeAfterKey (m : Lantern.Reference.Memory) (a : Args)
    (hk : roomKeys m a < 2 ^ 31) :
    outcome true m a =
      if roomBits m a * 320 < 2 ^ 64 then
        if throughBits (roomKeys m a) (roomBits m a) < 2 ^ 64 then
          if roomBlocks m a * 48 < 2 ^ 64 then
            if throughBlocks (roomKeys m a) (roomBits m a) (roomBlocks m a) < 2 ^ 64 then
              if throughBlocks (roomKeys m a) (roomBits m a) (roomBlocks m a) + roomHeaders m a < 2 ^ 64 then
                if roomRoots m a * 128 < 2 ^ 64 then
                  if exact m a < 2 ^ 64 then .success else .rootsSum
                else .rootsProduct
              else .headersSum
            else .blocksSum
          else .blocksProduct
        else .bitsSum
      else .bitsProduct := by
  simp only [outcome, exitFor, Nat.not_le_of_gt hk, ite_false, Bool.true_and,
    decide_eq_true_eq, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_true,
    ← Nat.not_lt, ite_not]
  rfl

private theorem exactArithmetic (m : Lantern.Reference.Memory) (a : Args) :
    exact m a = throughBlocks (roomKeys m a) (roomBits m a) (roomBlocks m a) +
      roomHeaders m a + roomRoots m a * 128 := rfl

set_option linter.constructorNameAsVariable false in
theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) : Nonempty (Replay e m a) := by
  have started := begin e m a ha he
  by_cases hk : roomKeys m a < 2 ^ 31
  · rw [ite_eq_left hk] at started
    obtain ⟨start⟩ := started
    let base := baseStage e m a ha hk start
    have hbits : roomBits m a < 2 ^ 64 := SeenSize.u64At_lt _ _
    have bits := product e m a ha .bits base.p (roomBits m a) (initialSize (roomKeys m a))
      hbits (baseBound _ hk) base.bits base.total
    have ho := outcomeAfterKey m a hk
    change (if roomBits m a * 320 < 2 ^ 64 then
        if throughBits (roomKeys m a) (roomBits m a) < 2 ^ 64 then _ else _ else _) at bits
    by_cases hbp : roomBits m a * 320 < 2 ^ 64
    · rw [ite_eq_left hbp] at bits ho
      by_cases hbs : throughBits (roomKeys m a) (roomBits m a) < 2 ^ 64
      · rw [ite_eq_left hbs] at bits ho
        obtain ⟨b⟩ := bits
        have hblocks : roomBlocks m a < 2 ^ 64 := SeenSize.u64At_lt _ _
        have blocks := product e m a ha .blocks b.p (roomBlocks m a)
          (throughBits (roomKeys m a) (roomBits m a)) hblocks hbs
          ((b.fixed 4 (by decide) (by decide) (by decide) (by decide)).trans base.blocks) b.total
        change (if roomBlocks m a * 48 < 2 ^ 64 then
            if throughBlocks (roomKeys m a) (roomBits m a) (roomBlocks m a) < 2 ^ 64
              then _ else _ else _) at blocks
        by_cases hcp : roomBlocks m a * 48 < 2 ^ 64
        · rw [ite_eq_left hcp] at blocks ho
          by_cases hcs : throughBlocks (roomKeys m a) (roomBits m a) (roomBlocks m a) < 2 ^ 64
          · rw [ite_eq_left hcs] at blocks ho
            obtain ⟨c⟩ := blocks
            let current := throughBlocks (roomKeys m a) (roomBits m a) (roomBlocks m a)
            let headers := roomHeaders m a
            let withHeaders := current + headers
            have hh : value c.p.state 5 <<< (0 : Nat) = addr headers := by
              rw [BitVec.shiftLeft_zero, c.fixed 5 (by decide) (by decide) (by decide) (by decide),
                b.fixed 5 (by decide) (by decide) (by decide) (by decide), base.headers]
            have header := addition e m a ha (i := 28) c.p (by decide) 5 0 36 current headers hcs
              (SeenSize.u64At_lt _ _) c.total hh (by decide) rfl rfl (by decide) (by decide) (by decide)
            by_cases hhs : withHeaders < 2 ^ 64
            · rw [ite_eq_left hhs] at header ho
              obtain ⟨h⟩ := header
              have ri : value h.p.state 0 = addr a.room :=
                (h.fixed 0 (by decide) (by decide)).trans
                  ((c.fixed 0 (by decide) (by decide) (by decide) (by decide)).trans
                    ((b.fixed 0 (by decide) (by decide) (by decide) (by decide)).trans base.input))
              have root := roots e m a ha he h.p ri
              by_cases hrp : roomRoots m a * 128 < 2 ^ 64
              · rw [ite_eq_left hrp] at root ho
                obtain ⟨r⟩ := root
                have rt : value r.p.state 4 <<< (7 : Nat) = addr (roomRoots m a * 128) := by
                  rw [r.roots, shiftLow]
                have final := addition e m a ha (i := 33) r.p (by decide) 4 7 16 withHeaders
                  (roomRoots m a * 128) hhs hrp
                  ((r.fixed 6 (by decide) (by decide) (by decide)).trans h.total)
                  rt (by decide) rfl rfl (by decide) (by decide) (by decide)
                by_cases hrs : exact m a < 2 ^ 64
                · rw [ite_eq_left hrs] at ho
                  rw [exactArithmetic] at hrs
                  rw [ite_eq_left hrs] at final
                  obtain ⟨done⟩ := final
                  have output : value done.p.state 1 = addr a.size :=
                    (done.fixed 1 (by decide) (by decide)).trans
                      ((r.fixed 1 (by decide) (by decide) (by decide)).trans
                        ((h.fixed 1 (by decide) (by decide)).trans
                          ((c.fixed 1 (by decide) (by decide) (by decide) (by decide)).trans
                            ((b.fixed 1 (by decide) (by decide) (by decide) (by decide)).trans base.output))))
                  refine successAt e m a ha he done.p output done.total ho ?_
                  simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
                    ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
                · rw [ite_eq_right hrs] at ho
                  rw [exactArithmetic] at hrs
                  rw [ite_eq_right hrs] at final
                  obtain ⟨f⟩ := final
                  refine failAt e m a ha f (by rw [ho]; decide) ?_
                  simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
                    ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
              · rw [ite_eq_right hrp] at root ho
                obtain ⟨f⟩ := root
                refine failAt e m a ha f (by rw [ho]; decide) ?_
                simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
                  ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
            · rw [ite_eq_right hhs] at header ho
              obtain ⟨f⟩ := header
              refine failAt e m a ha f (by rw [ho]; decide) ?_
              simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
                ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
          · rw [ite_eq_right hcs] at blocks ho
            obtain ⟨f⟩ := blocks
            refine failAt e m a ha f (by rw [ho]; decide) ?_
            simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
              ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
        · rw [ite_eq_right hcp] at blocks ho
          obtain ⟨f⟩ := blocks
          refine failAt e m a ha f (by rw [ho]; decide) ?_
          simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
            ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
      · rw [ite_eq_right hbs] at bits ho
        obtain ⟨f⟩ := bits
        refine failAt e m a ha f (by rw [ho]; decide) ?_
        simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
          ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
    · rw [ite_eq_right hbp] at bits ho
      obtain ⟨f⟩ := bits
      refine failAt e m a ha f (by rw [ho]; decide) ?_
      simp [offsets, ho, prefixOffsets, suffixOffsets, ProductPhase.path,
        ProductPhase.word, afterLoop, List.append_assoc] <;> rfl
  · rwa [ite_eq_right hk] at started

end Lantern.Proofs.ARM64.lantern_seen_size
