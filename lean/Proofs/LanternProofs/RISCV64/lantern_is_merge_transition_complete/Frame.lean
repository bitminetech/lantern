import LanternProofs.RISCV64.lantern_is_merge_transition_complete.Leaf

/-! Stack subregions and independent span permissions for a linked RV64 scan. -/
namespace Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.IsMergeTransitionComplete
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000

structure Prepared (base : Addr) (m : Memory) (a : Args) (sc : Scan) (frame : Nat) (s : CPU) : Prop where
  bytes : s.reg 10#5 = addr (sc.base m a)
  lenPtr : s.reg 11#5 = addr (frame + 8)
  outPtr : s.reg 12#5 = addr (frame + 16)
  sp : s.reg 2#5 = addr frame
  aligned : frame % 16 = 0
  room : RAMWindow (addr frame) 128
  fits : Fits frame 128
  count : u64At s.mem (frame + 8) = sc.length
  frameApart : ∀ q, Within frame 128 q → ¬readable m a q ∧ ¬writable m a q
  leafApart : ∀ q, Within frame 128 q → ¬Within (leafBase base).toNat 52 q
  readPerm : ∀ q, readable m a q → ramWindowPred q 1 = true
  leafPlaced : lantern_all_zero.Placed ramWindowPred (leafBase base) s.mem
  fixed : ∀ q, ¬Within frame 128 q → s.mem q = m q

def callArgs (m : Memory) (a : Args) (sc : Scan) (frame : Nat) : AllZero.Args :=
  ⟨sc.base m a, frame + 8, frame + 16⟩

private theorem disjointApart {a b n k : Nat} (ha : Fits a n) (hb : Fits b k)
    (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p, Within a n p → Within b k p → False) : Apart a n b k := by
  unfold Apart
  by_cases hle : a ≤ b
  · left
    by_cases hr : a + n ≤ b
    · exact hr
    · exact (h (addr b) (by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hb; omega)]
        omega) (by simpa using within_addr hb (j := 0) hk)).elim
  · right
    by_cases hr : b + k ≤ a
    · exact hr
    · exact (h (addr a) (by simpa using within_addr ha (j := 0) hn) (by
        unfold Within
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at ha; omega)]
        omega)).elim

private theorem slotFits {frame k : Nat} (hf : Fits frame 128) (hk : k + 8 ≤ 128) :
    Fits (frame + k) 8 := by unfold Fits at *; omega

private theorem slotInside {frame k : Nat} (hk : k + 8 ≤ 128) {q : Address}
    (h : Within (frame + k) 8 q) : Within frame 128 q := by unfold Within at *; omega

private theorem slotPerm {frame k : Nat} (hf : Fits frame 128) (hr : RAMWindow (addr frame) 128)
    (hk : k + 8 ≤ 128) {q : Address} (h : Within (frame + k) 8 q) :
    ramWindowPred q 1 = true := by
  have h₁ := hr.1
  have h₂ := hr.2
  have hn : (addr frame).toNat = frame := by
    unfold Fits at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hn] at h₁ h₂
  unfold Within at h
  exact decide_eq_true ⟨by omega, by omega⟩

theorem preparedEntry {base : Addr} {m : Memory} {a : Args} {sc : Scan} {frame off : Nat} {s : CPU}
    (he : Entry m a) (hp : Prepared base m a sc frame s) :
    AllZero.Entry (calledState base off s).mem (callArgs m a sc frame) := by
  have hscan := he.subHeaderFits sc.fits
  have hlen := slotFits hp.fits (by decide : 8 + 8 ≤ 128)
  have hout := slotFits hp.fits (by decide : 16 + 8 ≤ 128)
  have hpositive : 0 < sc.length := by cases sc <;> decide
  have hcount : AllZero.count (calledState base off s).mem (callArgs m a sc frame) = sc.length := hp.count
  refine ⟨?_, ?_, ?_, ?_, ?_, hlen, hout, .inr ?_, ?_⟩
  · change sc.base m a < _
    unfold Scan.base Fits at *
    omega
  · change (headerBase m a + sc.offset) % 8 = 0
    simp [Nat.add_mod, he.headerBaseAligned, sc.aligned]
  · change (frame + 8) % 8 = 0
    have hal := hp.aligned
    omega
  · change (frame + 16) % 8 = 0
    have hal := hp.aligned
    omega
  · rw [hcount]
    exact hscan
  · rw [hcount]
    apply disjointApart hout hscan (by decide) hpositive
    intro q h₁ h₂
    exact (hp.frameApart q (slotInside (by decide : 16 + 8 ≤ 128) h₁)).1
      (he.headerReadable sc.fits q h₂)
  · change Apart (frame + 16) 8 (frame + 8) 8
    unfold Apart
    omega

private theorem calledReg {base : Addr} {off : Nat} {s : CPU} {r : Reg}
    (hr : r ≠ 1#5) : (calledState base off s).reg r = s.reg r := by
  by_cases hz : r = 0
  · subst r
    rfl
  · simp only [calledState, cpuPut_reg, hz, hr, ite_false]
    rfl

theorem preparedAdmit {base : Addr} {m : Memory} {a : Args} {sc : Scan} {frame off : Nat} {s : CPU}
    (he : Entry m a) (hp : Prepared base m a sc frame s)
    (hsite : base.toNat % 2 = 0) (hfit : Fits base.toNat (off + 9)) (hoff : off % 2 = 0)
    (sail : SailMachine) (hb : ScalarBoard sail) (hs : StateAgrees ramWindowPred sail (calledState base off s)) :
    Admissible (AllZero.argsList (callArgs m a sc frame)) 0
      (AllZero.readable (calledState base off s).mem (callArgs m a sc frame))
      (AllZero.writable (calledState base off s).mem (callArgs m a sc frame))
      (leafEnv base off sail s) (calledState base off s).mem := by
  let c := callArgs m a sc frame
  have hentry := preparedEntry (off := off) he hp
  have hlen : AllZero.count (calledState base off s).mem c = sc.length := hp.count
  have hsp : ((calledState base off s).reg 2#5).toNat = frame := by
    rw [calledReg (by decide), hp.sp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h := hp.fits
    unfold Fits at h
    omega
  refine { board := hb
           view := hs
           placed := hp.leafPlaced
           imageRead := hp.leafPlaced.mapped
           memory := fun _ => rfl
           pc := by change leafBase base = leafBase base + 0#64; simp
           argCount := by change 3 ≤ 8; decide
           argRegs := ?_
           argFit := ?_
           spAligned := by change ((calledState base off s).reg 2#5).toNat % 16 = 0; rw [hsp]; exact hp.aligned
           stackBound := rfl
           stackRAM := ?_
           raEven := ?_
           stackApart := ?_
           dataApart := ?_
           stackPerm := ?_
           readPerm := ?_
           writePerm := ?_ }
  · intro i hi
    have hi' : i < 3 := hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · change (calledState base off s).reg 10#5 = addr (sc.base m a)
      rw [calledReg (by decide)]
      exact hp.bytes
    · change (calledState base off s).reg 11#5 = addr (frame + 8)
      rw [calledReg (by decide)]
      exact hp.lenPtr
    · change (calledState base off s).reg 12#5 = addr (frame + 16)
      rw [calledReg (by decide)]
      exact hp.outPtr
  · intro z hz
    change z ∈ [c.bytes, c.length, c.out] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hentry.bytesValid
    · have h : Fits c.length 8 := hentry.lenFits; unfold Fits at h; omega
    · have h : Fits c.out 8 := hentry.outFits; unfold Fits at h; omega
  · change 0x80000000 + 0 ≤ ((calledState base off s).reg 2#5).toNat ∧
      ((calledState base off s).reg 2#5).toNat ≤ 0x100000000
    rw [hsp]
    have hlow := hp.room.1
    have high := hp.room.2
    have h : (addr frame).toNat = frame := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have h := hp.fits
      unfold Fits at h
      omega
    rw [h] at hlow high
    omega
  · change ((calledState base off s).reg 1#5).toNat % 2 = 0
    have hr : (calledState base off s).reg 1#5 = base + addr (off + 8) := by
      simp [calledState, cpuPut_reg]
    unfold Fits at hfit
    rw [hr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off + 8 < 2^64),
      Nat.mod_eq_of_lt (by omega : base.toNat + (off + 8) < 2^64)]
    omega
  · intro q h
    change ((calledState base off s).reg 2#5).toNat - 0 ≤ q.toNat ∧
      q.toNat < ((calledState base off s).reg 2#5).toNat at h
    omega
  · intro q h
    exact hp.leafApart q (slotInside (by decide : 16 + 8 ≤ 128) h)
  · intro q h
    change ((calledState base off s).reg 2#5).toNat - 0 ≤ q.toNat ∧
      q.toNat < ((calledState base off s).reg 2#5).toNat at h
    omega
  · intro q h
    rcases h with h | h
    · exact slotPerm hp.fits hp.room (by decide : 8 + 8 ≤ 128) h
    · rw [hlen] at h
      exact hp.readPerm q (he.headerReadable sc.fits q h)
  · intro q h
    have hw := slotPerm hp.fits hp.room (by decide : 16 + 8 ≤ 128) h
    exact ⟨hw, hw⟩

open Classical in
theorem preparedFlag {base : Addr} {m : Memory} {a : Args} {sc : Scan} {frame : Nat} {s : CPU}
    (he : Entry m a) (hp : Prepared base m a sc frame s) :
    AllZero.flag s.mem (callArgs m a sc frame) = if sc.zero m a then 1 else 0 := by
  refine sc.leafFlag m _ a (frame + 8) (frame + 16) hp.count (fun j hj => ?_)
  apply hp.fixed
  intro hz
  exact (hp.frameApart _ hz).1 (he.headerReadable sc.fits _ (within_addr (he.subHeaderFits sc.fits) hj))

end Lantern.Proofs.RISCV64.lantern_is_merge_transition_complete
