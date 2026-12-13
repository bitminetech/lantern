import LanternProofs.RISCV64.lantern_zero_deltas.Observe

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

noncomputable section

set_option maxHeartbeats 1300000
set_option maxRecDepth 100000
attribute [local irreducible] count

def EventSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) (ev : Event) : Prop :=
  (e.cpu.reg 2#5 - ev.sp).toNat ≤ 16 ∧ (ev.target = none ∨ ev.target = some c) ∧
  ∀ da ∈ ev.accesses, ∀ p ∈ da.addresses,
    stack e p ∨ if da.write then writable m a p else readable m a p

abbrev TraceSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) (vs : List Event) :=
  ∀ ev ∈ vs, EventSafe e m a c ev

theorem stackDistanceFrame (e : Env) : (e.cpu.reg 2#5 - frame e).toNat = 16 := by
  have h : e.cpu.reg 2#5 - frame e = 16#64 := by unfold frame; bv_omega
  rw [h]
  rfl

theorem safeFrameAccess {e m a c hi lo} (h : Ctx e m a c hi lo) (w : Bool) (off : Nat) (ho : off + 8 ≤ 16)
    (p : Address) (hp : p ∈ (DataAccess.mk w (frame e + addr off) 8).addresses) :
    stack e p := by
  obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi'
  have he : addr (frame e).toNat = frame e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hu := addr_within_sub (off := off) (frameWindow h).noWrap ho hi'
  rw [← addr_add, he] at hu
  apply frameSpan h
  unfold Within at hu ⊢
  omega

theorem addressInWord (base off size : Nat) (hf : Fits base size) (ho : off + 8 ≤ size)
    (w : Bool) (p : Address) (hp : p ∈ (DataAccess.mk w (addr (base + off)) 8).addresses) :
    Within (base + off) 8 p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  have hi := List.mem_range.mp hi
  have hh : Fits (base + off) 8 := by unfold Fits at *; omega
  simpa only [Nat.add_zero] using addr_within_sub (off := 0) hh (by decide) hi

theorem traceAppend {e : Env} {m : Lantern.Reference.Memory} {a : Args} {c : Addr}
    {xs ys : List Event} (hx : TraceSafe e m a c xs) (hy : TraceSafe e m a c ys) :
    TraceSafe e m a c (xs ++ ys) := by
  intro ev he
  exact (List.mem_append.mp he).elim (hx ev) (hy ev)

theorem safeEmpty (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) (i : Nat) :
    EventSafe e m a c (eventAt e i) :=
  ⟨by change (e.cpu.reg 2#5 - frame e).toNat ≤ 16; rw [stackDistanceFrame]; decide,
    Or.inl rfl, fun _ hd => (List.not_mem_nil hd).elim⟩

theorem safeOnEntryStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) (i : Nat) :
    EventSafe e m a c ⟨pcAt e i, e.cpu.reg 2#5, [], none⟩ :=
  ⟨by change (e.cpu.reg 2#5 - e.cpu.reg 2#5).toNat ≤ 16; simp,
    Or.inl rfl, fun _ hd => (List.not_mem_nil hd).elim⟩

theorem safeOne {e m a c} (i : Nat) (d : DataAccess)
    (hd : ∀ p ∈ d.addresses, stack e p ∨ if d.write then writable m a p else readable m a p) :
    EventSafe e m a c (eventAt e i [d]) := by
  refine ⟨by change (e.cpu.reg 2#5 - frame e).toNat ≤ 16; rw [stackDistanceFrame]; decide, Or.inl rfl, ?_⟩
  intro da hda p hp
  change da ∈ [d] at hda
  rw [List.mem_singleton] at hda
  subst da
  exact hd p hp

theorem traceCountSafe {e m a c hi lo} (h : Ctx e m a c hi lo) : TraceSafe e m a c (countTrace e a) := by
  intro ev hev
  simp only [countTrace, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl
  · exact safeOnEntryStack e m a c 0
  · exact safeOne 2 ⟨true, saveRA e, 8⟩ (fun p hp => Or.inl (safeFrameAccess h true 8 (by decide) p hp))
  · exact safeOne 4 ⟨false, addr a.countPtr, 8⟩ (fun p hp =>
      Or.inr (Or.inl (addressInWord a.countPtr 0 8 h.entry.countFits (by decide) false p hp)))
  · exact safeEmpty e m a c 6
  · exact safeEmpty e m a c 8
  · exact safeEmpty e m a c 10

theorem traceCapacitySafe {e m a c hi lo} (h : Ctx e m a c hi lo) : TraceSafe e m a c (capacityTrace e a) := by
  intro ev hev
  simp only [capacityTrace, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl
  · exact safeEmpty e m a c 14
  · exact safeEmpty e m a c 18
  · exact safeOne 22 ⟨false, addr a.list, 8⟩ (fun p hp =>
      Or.inr (Or.inr (addressInWord a.list 0 a.extent h.entry.listFits h.entry.headerFits false p hp)))
  · exact safeEmpty e m a c 24

theorem traceCallSafe {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a) :
    TraceSafe e m a c (callTrace e a c) := by
  intro ev hev
  simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at hev
  have hsize := hc
  unfold sufficient required at hsize
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact safeEmpty e m a c 28
  · exact safeOne 30 ⟨true, addr (a.list + 8), 8⟩ (fun p hp =>
      Or.inr (wordInList hc (off := 8) (by decide) (addressInWord a.list 8 a.extent h.entry.listFits (by omega) true p hp)))
  · exact safeOne 32 ⟨true, addr (a.list + 16), 8⟩ (fun p hp =>
      Or.inr (wordInList hc (off := 16) (by decide) (addressInWord a.list 16 a.extent h.entry.listFits (by omega) true p hp)))
  · apply safeOne 34 ⟨true, frame e, 8⟩
    intro p hp
    left
    apply safeFrameAccess h true 0 (by decide)
    simpa only [show addr 0 = 0#64 from rfl, BitVec.add_zero] using hp
  · exact safeEmpty e m a c 36
  · exact safeEmpty e m a c 38
  · exact safeEmpty e m a c 40
  · exact ⟨by change (e.cpu.reg 2#5 - frame e).toNat ≤ 16; rw [stackDistanceFrame]; decide, Or.inr rfl,
      fun _ hd => (List.not_mem_nil hd).elim⟩

theorem traceReturnSafe {e m a c hi lo} (h : Ctx e m a c hi lo) : TraceSafe e m a c (returnTrace e) := by
  intro ev hev
  simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl
  · exact safeOne 58 ⟨false, saveRA e, 8⟩ (fun p hp => Or.inl (safeFrameAccess h false 8 (by decide) p hp))
  · exact safeEmpty e m a c 60
  · exact safeOnEntryStack e m a c 62

theorem calleeShape {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) :
    (calleeEvents e m a c).length ≤ 5 * (8 * count m a) + 5 ∧
    ∀ ev ∈ calleeEvents e m a c, ev.sp = frame e ∧ ev.target = none ∧
      ∀ da ∈ ev.accesses, ∀ p ∈ da.addresses,
        if da.write then Within (a.list + 24) (8 * count m a) p else Within (frame e).toNat 8 p := by
  have hf := (leafEntry h hn hc).dstFits
  rw [exactLeafDst h hc, leafCount h hn] at hf
  exact Lantern.RISCV64.lantern_zero.expectedEvents_shape c (frame e) (frame e).toNat
    (a.list + 24) (8 * count m a) hf (leafLenFit h)

theorem traceLeafSafe {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) : TraceSafe e m a c (calleeEvents e m a c) := by
  intro ev hev
  obtain ⟨hsp, ht, hx⟩ := (calleeShape h hn hc).2 ev hev
  refine ⟨by rw [hsp, stackDistanceFrame]; decide, Or.inl ht, ?_⟩
  intro da hd p hp
  cases hwrite : da.write
  · left
    have hrd := hx da hd p hp
    simp only [hwrite, Bool.false_eq_true, ite_false] at hrd
    apply frameSpan h
    unfold Within at *
    omega
  · right
    have hwr := hx da hd p hp
    simp only [hwrite, ite_true] at hwr ⊢
    unfold sufficient required at hc
    unfold Within at hwr
    unfold writable Within
    omega

theorem canonicalTraceSafe {e m a c hi lo} (h : Ctx e m a c hi lo) : TraceSafe e m a c (canonicalTrace e m a c) := by
  unfold canonicalTrace
  apply traceAppend _ (traceReturnSafe h)
  apply traceAppend (traceCountSafe h)
  split
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl
    · exact safeEmpty e m a c 50
    · exact safeEmpty e m a c 54
  · rename_i hn
    apply traceAppend (traceCapacitySafe h)
    split
    · intro ev hev
      rw [List.mem_singleton] at hev
      subst ev
      exact safeEmpty e m a c 56
    · rename_i hc
      have hs : sufficient m a := Nat.le_of_not_lt hc
      apply traceAppend (traceAppend (traceCallSafe h hs) (traceLeafSafe h (Nat.le_of_not_lt hn) hs))
      intro ev hev
      rw [List.mem_singleton] at hev
      subst ev
      exact safeEmpty e m a c 48

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
