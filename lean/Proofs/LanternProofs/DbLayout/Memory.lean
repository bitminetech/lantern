import LanternReference.DbLayout
import LanternReference.SaturatingSub

namespace Lantern.Proofs.DbLayout

open Lantern.Reference Lantern.Reference.DbLayout Lantern.Contract
set_option maxHeartbeats 2500000

theorem addr_exact {n : Nat} (h : n < 2 ^ 64) : (addr n).toNat = n := by
  simp [addr, Nat.mod_eq_of_lt h]

theorem offsetAddr (base off : Nat) : addr base + addr off = addr (base + off) :=
  (BitVec.ofNat_add _ _).symm

theorem within_at {base len i : Nat} (hf : Fits base len) (hi : i < len) :
    Within base len (addr (base + i)) := by
  unfold Fits at hf
  rw [Within, addr_exact (by omega)]
  omega

theorem roomByte {m : Memory} {a : Args} (he : entry m a) {off i : Nat}
    (hi : off + i < 16) : readable m a (addr (a.room + off) + addr i) := by
  rw [offsetAddr, Nat.add_assoc]
  exact within_at he.2.1 hi

theorem layoutByte {m : Memory} {a : Args} (he : entry m a) {off i : Nat}
    (hi : off + i < layoutBytes) : writable m a (addr (a.layout + off) + addr i) := by
  rw [offsetAddr, Nat.add_assoc]
  exact within_at (layoutFits he) hi

theorem shortWordFits {base n k : Nat} (hf : Fits base n) (hk : k + 8 ≤ n) :
    Fits (base + k) 8 := by
  unfold Fits at hf ⊢
  omega

theorem roomOutsideLayout {m : Memory} {a : Args} (he : entry m a) {p : Address}
    (hp : readable m a p) : ¬writable m a p := by
  intro hw
  have hd := layoutWithin he hw
  have ha := he.2.2.2.2.1
  unfold readable Within at hp
  unfold Within at hd
  unfold Apart at ha
  omega

structure WordWrite (before after : Memory) (base value : Nat) : Prop where
  outside : ∀ p, ¬Within base 8 p → after p = before p
  word : HoldsU64 after base value

theorem WordWrite.keeps {before after : Memory} {dest word val old : Nat}
    (h : WordWrite before after dest val) (hf : Fits word 8) (hd : Apart word 8 dest 8)
    (hv : HoldsU64 before word old) : HoldsU64 after word old := by
  refine ⟨hv.1, ?_⟩
  rw [← hv.2]
  apply SaturatingSub.u64At_of_sameBytes
  intro i hi
  apply h.outside
  intro hp
  have hw := within_at hf hi
  unfold Apart at hd
  unfold Within at hp hw
  omega

theorem keeps_after {before after : Memory} {a : Args} {m : Memory} {i j v old : Nat}
    (he : entry m a) (hi : i + 8 ≤ layoutBytes) (hh : i + 8 ≤ j)
    (h : WordWrite before after (a.layout + j) v)
    (hv : HoldsU64 before (a.layout + i) old) : HoldsU64 after (a.layout + i) old :=
  h.keeps (shortWordFits (layoutFits he) hi) (Or.inl (by omega)) hv

structure Writes (before after : Memory) (a : Args) (p : Parts) : Prop where
  slotsOffset : HoldsU64 after a.layout p.slotsOffset
  slotsCount : HoldsU64 after (a.layout + 8) p.slotsCount
  rootsOffset : HoldsU64 after (a.layout + 16) p.rootsOffset
  rootsCount : HoldsU64 after (a.layout + 24) p.rootsCount
  frame : ∀ q, ¬writable before a q → after q = before q

theorem wordsWritten {m b m1 m2 m3 f : Memory} {a : Args} {p : Parts} (he : entry m a)
    (w0 : WordWrite b m1 a.layout p.slotsOffset)
    (w1 : WordWrite m1 m2 (a.layout + 8) p.slotsCount)
    (w2 : WordWrite m2 m3 (a.layout + 16) p.rootsOffset)
    (w3 : WordWrite m3 f (a.layout + 24) p.rootsCount) : Writes b f a p := by
  have preserve {k : Nat} (hk : k + 8 ≤ layoutBytes) (q : Address) (h : ¬writable b a q) :
      ¬Within (a.layout + k) 8 q := by
    unfold writable at h
    unfold Within at h ⊢
    omega
  have h0 : HoldsU64 m1 (a.layout + 0) p.slotsOffset := w0.word
  exact ⟨keeps_after he (by decide) (by decide : 0 + 8 ≤ 24) w3
      (keeps_after he (by decide) (by decide : 0 + 8 ≤ 16) w2
        (keeps_after he (by decide) (by decide : 0 + 8 ≤ 8) w1 h0)),
    keeps_after he (by decide) (by decide) w3 (keeps_after he (by decide) (by decide) w2 w1.word),
    keeps_after he (by decide) (by decide) w3 w2.word,
    w3.word, fun q h => (w3.outside _ (preserve (by decide) _ h)).trans
      ((w2.outside _ (preserve (by decide) _ h)).trans
        ((w1.outside _ (preserve (by decide) _ h)).trans (w0.outside _ (preserve (k := 0) (by decide) _ h))))⟩

theorem Writes.result {m before after : Memory} {a : Args} {status : Nat}
    (he : entry m a) (hs : status = Status.OK)
    (hw : Writes before after a (parts (roomSlots m a) (roomRoots m a))) :
    result m a status after :=
  ⟨hs, wellFormed he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2,
    hw.slotsOffset, hw.slotsCount, hw.rootsOffset, hw.rootsCount⟩

theorem rootOffsetWord (slots roots : Nat) :
    addr slots * 104 + 64 = addr (parts slots roots).rootsOffset := by
  simp only [parts, DbSize.slotStride, DbSize.fixedBytes]
  change addr slots * addr 104 + addr 64 = _
  rw [← BitVec.ofNat_mul, offsetAddr, Nat.add_comm]

end Lantern.Proofs.DbLayout
