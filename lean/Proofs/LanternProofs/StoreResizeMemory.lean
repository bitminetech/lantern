import LanternReference.StoreCopy
import LanternProofs.ForkDataRoot
import LanternProofs.StoreResizeSpan

namespace Lantern.Proofs.StoreCopy

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.StoreCopy
open Lantern.Reference.StoreSize (nodeStride validatorStride fixedBytes)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}

theorem readLE_inj (m m' : Memory) (a b : Nat) :
    ∀ w, readLE m' a w = readLE m b w → ∀ i < w, m' (addr (a + i)) = m (addr (b + i))
  | 0, _, _, hi => by omega
  | w + 1, heq, i, hi => by
    have ih := readLE_inj m m' (a + 1) (b + 1) w
    have hb1 : (byteAt m' a).toNat < 256 := (byteAt m' a).toBitVec.isLt
    have hb2 : (byteAt m b).toNat < 256 := (byteAt m b).toBitVec.isLt
    simp only [readLE] at heq
    have hhead : (byteAt m' a).toNat = (byteAt m b).toNat := by omega
    have htail : readLE m' (a + 1) w = readLE m (b + 1) w := by omega
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      exact congrArg UInt8.toBitVec (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hhead))
    | succ j =>
      have hj := ih htail j (by omega)
      rwa [show a + (j + 1) = (a + 1) + j by omega, show b + (j + 1) = (b + 1) + j by omega]




variable {r : Region} {d : Memory} {src dst : Nat}

def Outside (b c : Memory) (p n : Nat) : Prop :=
  ∀ q, ¬Within p n q → c q = b q

def Unchanged (m : Memory) (a : Args) (b : Memory) : Prop :=
  ∀ q, ¬Writable a q → b q = m q

theorem Unchanged.push (h : Unchanged m a b) (span : Sink a p) (w : Wrote b c p 8 k) :
    Unchanged m a c :=
  fun q hq => (w.frame q (fun v => hq (span.wr q v))).trans (h q hq)

theorem Unchanged.read (he : Entry m a) (h : Unchanged m a b)
    (lo : a.store ≤ p) (hi : p+8 ≤ a.store+a.size) : u64At b p = u64At m p := by
  have := bounds he
  have := he.apart
  apply GetMaxPayloadGasLimit.readLE_congr
  intro l hl
  have := AddBuilderToRegistry.atByte (show Fits p 8 by unfold Fits;omega) hl
  apply h
  rintro ⟨en,w⟩
  have := enough en
  change Within (a.out+8) (2216+live a) _ ∨ Within (a.out+start a) (a.validators*32) _ at w
  unfold Within Apart at *
  omega

theorem Outside.read (h : Outside b c p n) (fit : Fits i 8) (sep : Apart i 8 p n) :
    u64At c i = u64At b i := by
  apply GetMaxPayloadGasLimit.readLE_congr
  intro j hj
  have := AddBuilderToRegistry.atByte fit hj
  apply h
  unfold Within Apart at *
  omega

theorem Outside.copy (h : Outside b c p n) (cp : Copied m b src dst k) (fit : Fits dst k)
    (sep : Apart dst k p n) : Copied m c src dst k := by
  intro j hj
  have := AddBuilderToRegistry.atByte fit hj
  rw [h _ (by unfold Within Apart at *;omega)]
  exact cp j hj

theorem Outside.append (h : Outside b c p i) (v : Outside c d (p+i) j) : Outside b d p (i+j) := by
  intro q hq
  exact (v q (by unfold Within at *;omega)).trans (h q (by unfold Within at *;omega))

structure Moved (b c : Memory) (src dst n : Nat) : Prop where
  copied : Copied b c src dst n
  frame : Outside b c dst n

theorem Moved.empty (b : Memory) (src dst : Nat) : Moved b b src dst 0 :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩

theorem Moved.word (w : Wrote b c dst 8 (u64At b src)) : Moved b c src dst 8 :=
  ⟨readLE_inj b c dst src 8 w.value,w.frame⟩

theorem Moved.append (h : Moved b c src dst i) (v : Moved c d (src+i) (dst+i) j)
    (srcFit : Fits src (i+j)) (dstFit : Fits dst (i+j)) (sep : Apart src (i+j) dst (i+j)) :
    Moved b d src dst (i+j) := by
  refine ⟨?_,h.frame.append v.frame⟩
  intro l hl
  by_cases lt : l < i
  · exact v.frame.copy h.copied (by unfold Fits at *;omega) (.inl (by omega)) l lt
  have := AddBuilderToRegistry.atByte srcFit hl
  have last := v.copied (l-i) (by omega)
  rw [show dst+i+(l-i) = dst+l by omega,show src+i+(l-i) = src+l by omega,
    h.frame _ (by unfold Within Apart at *;omega)] at last
  exact last

theorem Valid.sep (he : Entry m a) (v : Valid a r) : Apart r.src r.len r.dst r.len := by
  have := he.apart
  have := v.lo
  have := v.hi
  have := v.dest
  have := v.last
  unfold Apart at *
  omega

theorem Valid.moved (he : Entry m a) (v : Valid a r) (h : Unchanged m a b)
    (mv : Moved b c r.src r.dst r.len) : Unchanged m a c ∧ Copied m c r.src r.dst r.len := by
  refine ⟨fun q hw => (mv.frame q (fun hq => hw (v.wr q hq))).trans (h q hw),?_⟩
  intro j hj
  rw [mv.copied _ hj]
  have := AddBuilderToRegistry.atByte (v.fits he).1 hj
  have := v.lo
  have := v.hi
  have := he.apart
  apply h
  rintro ⟨en,w⟩
  have := enough en
  change Within (a.out+8) (2216+live a) _ ∨ Within (a.out+start a) (a.validators*32) _ at w
  unfold Within Apart at *;omega

end Lantern.Proofs.StoreCopy
