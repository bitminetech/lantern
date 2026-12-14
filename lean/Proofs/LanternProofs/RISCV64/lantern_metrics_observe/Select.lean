import LanternProofs.RISCV64.lantern_metrics_observe.Start

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.MetricsObserve.Linked

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem addrShift (p k : Nat) : addr p <<< k = addr (2 ^ k * p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

theorem descriptorWindow (a : Args) (off : Nat) (ho : off ≤ 8) :
    a.descriptors ≤ descriptor a + off ∧ descriptor a + off + 4 ≤ a.descriptors + descriptorBytes := by
  have h := descriptors_fit a.boundSet
  unfold descriptor
  omega

theorem limitsWindow (a : Args) (i : Nat) (hi : i < a.boundSet.count) :
    a.limits ≤ limit a i ∧ limit a i + 8 ≤ a.limits + limitsBytes := by
  have h := limits_fit a.boundSet hi
  unfold limit
  omega

theorem disjointSlice {p n q k : Nat} {x : Address}
    (hl : q ≤ p) (hr : p + n ≤ q + k) (hx : Within p n x) : Within q k x := by
  unfold Within at *
  omega

theorem descriptorFits {m : Memory} {a : Args} (he : Entry m a) (off : Nat) (ho : off ≤ 8) :
    Fits (descriptor a + off) 4 :=
  Nat.le_trans (descriptorWindow a off ho).2 he.descriptorsFit

theorem descriptorReadable {m : Memory} {a : Args} (off : Nat) (ho : off ≤ 8) (q : Address)
    (hq : Within (descriptor a + off) 4 q) : readable m a q := by
  obtain ⟨hl, hr⟩ := descriptorWindow a off ho
  exact Or.inr (Or.inr (Or.inr (Or.inl (disjointSlice hl hr hq))))

theorem descriptorAligned {m : Memory} {a : Args} (he : Entry m a) (off : Nat) (ho : off ≤ 8)
    (halign : off % 4 = 0) : (addr (descriptor a + off)).toNat % 4 = 0 := by
  have hf := descriptorFits he off ho
  rw [addrNat _ (by unfold Fits at hf; omega)]
  have h := he.descriptorsAlign
  unfold descriptor
  omega

private theorem byteAppend {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    (hi.append lo).toNat = hi.toNat * 256 + lo.toNat := by
  exact BitVec.toNat_append_eq_mul_add hi lo

private theorem byteNat (b : BitVec 8) : (⟨b⟩ : UInt8).toNat = b.toNat := rfl

private theorem read32Nat (m : Memory) (a : Nat) :
    (read32Mem m (addr a)).toNat = u32At m a := by
  simp only [read32Mem, u32At, readLE, byteAt]
  rw [byteAppend, byteAppend, byteAppend]
  rw [show addr a + 3#64 = addr (a + 3) from addAt a 3,
    show addr a + 2#64 = addr (a + 2) from addAt a 2,
    show addr a + 1#64 = addr (a + 1) from addAt a 1]
  simp only [byteNat, Nat.add_assoc, Nat.reduceAdd]
  omega

private theorem descriptorValue {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (he : Entry m a) (s : Started r e m a) (off v : Nat) (ho : off ≤ 8)
    (hv : u32At m (descriptor a + off) = v) :
    (read32Mem s.next.s.mem (addr (descriptor a + off))).zeroExtend 64 = addr v := by
  obtain ⟨hl, hr⟩ := descriptorWindow a off ho
  have hf := descriptorFits he off ho
  have heq : (read32Mem s.next.s.mem (addr (descriptor a + off))).toNat = v := by
    rw [read32Nat, ← hv]
    apply readLE_same
    intro i hi
    exact s.frame _ (fun hw =>
      disjoint he.apartDescriptors hw (disjointSlice hl hr (byte_within hf hi)))
  apply BitVec.eq_of_toNat_eq
  change ((read32Mem s.next.s.mem (addr (descriptor a + off))).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), heq,
    addrNat v (by have h := (read32Mem s.next.s.mem (addr (descriptor a + off))).isLt; omega)]

private theorem descriptorTarget {r : Relocated} {e : Env} {a : Args} (hm : Match e a r) :
    e.base + 24 + ((r.descriptorUpper ++ 0#12).signExtend 64) +
      r.descriptorLower.signExtend 64 = addr a.descriptors := by
  have h := hm.descriptorTarget
  simp only [rvAddress, descriptorHi, descriptorLo, BitVec.extractLsb'_append_eq_left] at h
  exact h

private theorem limitsTarget {r : Relocated} {e : Env} {a : Args} (hm : Match e a r) :
    e.base + 46 + ((r.limitsUpper ++ 0#12).signExtend 64) +
      r.limitsLower.signExtend 64 = addr a.limits := by
  have h := hm.limitsTarget
  simp only [rvAddress, limitsHi, limitsLo, BitVec.extractLsb'_append_eq_left] at h
  exact h

def threshold (b : BoundSet) (i : Nat) : Nat := b.limits[i]?.getD 0

theorem thresholdAt (b : BoundSet) (i : Nat) (hi : i < b.count) : threshold b i = b.limits[i] := by
  rw [threshold, List.getElem?_eq_getElem hi]
  rfl

theorem thresholdFits (b : BoundSet) (i : Nat) (hi : i < b.count) : threshold b i < 2 ^ 64 := by
  have h : ∀ j : Fin b.count, b.limits[j.val]'j.isLt < 2 ^ 64 := by cases b <;> decide
  rw [thresholdAt b i hi]
  exact h ⟨i, hi⟩

structure Selected {r : Relocated} {e : Env} {m : Memory} {a : Args} (s : Started r e m a) where
  next : Cursor (r := r) e.canRead e.base 60
  walk : Prefix s.next next (setupTrace e a)
  mem : next.s.mem = s.next.s.mem
  hist : next.s.reg 10 = addr a.histogram
  value : next.s.reg 12 = addr (sample m a)
  count : next.s.reg 6 = addr a.boundSet.count
  edge : next.s.reg 28 = addr (limit a 0)
  index : next.s.reg 29 = addr 0
  preserved : Preserved e next.s

theorem select (e : Env) (m : Memory) (a : Args) {r : Relocated} (he : Entry m a)
    (hm : Match e a r) (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    (s : Started r e m a) : Nonempty (Selected s) := by
  let c0 := s.next
  have mem0 : c0.s.mem = s.next.s.mem := rfl
  have h0 : Preserved e c0.s := s.preserved
  obtain ⟨t1⟩ := at24 (out := 28) c0
    (retireAuipc c0.m c0.s c0.agree c0.board 5 r.descriptorUpper)
    (advanceAt c0.pc 4) c0.placed
  let c1 := t1.next
  have s1 : c1.s = cpuPut (cpuAdvance c0.s 4) 5 (e.base + 24 + (r.descriptorUpper ++ 0#12).signExtend 64) := by
    rw [t1.cpu]
    change cpuPut (cpuAdvance c0.s 4) 5 (c0.s.pc + (r.descriptorUpper ++ 0#12).signExtend 64) = _
    rw [c0.pc]
    rfl
  have h1 : Preserved e c1.s := s1.symm ▸ h0.put 4 5 _ (by decide)
  have mem1 : c1.s.mem = s.next.s.mem := by
    rw [s1, cpuPut_mem, cpuAdvance_mem, mem0]
  have w1 := Prefix.one (e := e) t1 rfl h0.sp [] rfl
  have known1 : c1.s.reg 5 = (e.base + 24 + (r.descriptorUpper ++ 0#12).signExtend 64) := by
    rw [s1]
    exact putSelf _ _ _ _ (by decide)
  obtain ⟨t2⟩ := at28 (out := 32) c1
    (retireAddi c1.m c1.s c1.agree c1.board 5 5 r.descriptorLower)
    (advanceAt c1.pc 4) c1.placed
  let c2 := t2.next
  have s2 : c2.s = cpuPut (cpuAdvance c1.s 4) 5 (addr a.descriptors) := by
    rw [t2.cpu]
    change cpuPut (cpuAdvance c1.s 4) 5 (c1.s.reg 5 + r.descriptorLower.signExtend 64) = _
    rw [known1]
    congr 1
    exact descriptorTarget hm
  have h2 : Preserved e c2.s := s2.symm ▸ h1.put 4 5 _ (by decide)
  have mem2 : c2.s.mem = s.next.s.mem := by
    rw [s2, cpuPut_mem, cpuAdvance_mem, mem1]
  have w2 := Prefix.one (e := e) t2 rfl h1.sp [] rfl
  have known2 : c2.s.reg 5 = (addr a.descriptors) := by
    rw [s2]
    exact putSelf _ _ _ _ (by decide)
  have selector2 : c2.s.reg 11 = addr a.boundSet.selector := by
    rw [s2, putOther _ _ _ _ _ (by decide), s1, putOther _ _ _ _ _ (by decide)]
    exact s.selector
  obtain ⟨t3⟩ := at32 (out := 36) c2
    (retireShift c2.m c2.s c2.agree c2.board 6 11 4)
    (advanceAt c2.pc 4) c2.placed
  let c3 := t3.next
  have s3 : c3.s = cpuPut (cpuAdvance c2.s 4) 6 (addr (16 * a.boundSet.selector)) := by
    rw [t3.cpu]
    change cpuPut (cpuAdvance c2.s 4) 6 (c2.s.reg 11 <<< 4) = _
    rw [selector2]
    congr 1
    exact addrShift _ 4
  have h3 : Preserved e c3.s := s3.symm ▸ h2.put 4 6 _ (by decide)
  have mem3 : c3.s.mem = s.next.s.mem := by
    rw [s3, cpuPut_mem, cpuAdvance_mem, mem2]
  have w3 := Prefix.one (e := e) t3 rfl h2.sp [] rfl
  have known3 : c3.s.reg 6 = (addr (16 * a.boundSet.selector)) := by
    rw [s3]
    exact putSelf _ _ _ _ (by decide)
  have descriptor3 : c3.s.reg 5 = addr a.descriptors := by
    rw [s3, putOther _ _ _ _ _ (by decide), known2]
  obtain ⟨t4⟩ := at36 (out := 38) c3
    (retireCAdd c3.m c3.s c3.agree c3.board 5 6)
    (advanceAt c3.pc 2) c3.placed
  let c4 := t4.next
  have s4 : c4.s = cpuPut (cpuAdvance c3.s 2) 5 (addr (descriptor a)) := by
    rw [t4.cpu]
    change cpuPut (cpuAdvance c3.s 2) 5 (c3.s.reg 5 + c3.s.reg 6) = _
    rw [descriptor3, known3]
    congr 1
    exact addAt _ _
  have h4 : Preserved e c4.s := s4.symm ▸ h3.put 2 5 _ (by decide)
  have mem4 : c4.s.mem = s.next.s.mem := by
    rw [s4, cpuPut_mem, cpuAdvance_mem, mem3]
  have w4 := Prefix.one (e := e) t4 rfl h3.sp [] rfl
  have known4 : c4.s.reg 5 = (addr (descriptor a)) := by
    rw [s4]
    exact putSelf _ _ _ _ (by decide)
  have ea4 : c4.s.reg 5 + (0#12).signExtend 64 = addr (descriptor a + 0) := by
    rw [known4]; exact addZero _
  have fit4 := descriptorFits he 0 (by decide)
  have readable4 := descriptorReadable (m := m) (a := a) 0 (by decide)
  obtain ⟨t5⟩ := at38 (out := 42) c4
    (retireLwu c4.m c4.s c4.agree c4.board 6 5 0 (ea4.symm ▸ ramWindow hm ha fit4 (by decide) readable4)
      (ea4.symm ▸ descriptorAligned he 0 (by decide) (by decide))
      (ea4.symm ▸ accessSpan ha fit4 readable4))
    (advanceAt c4.pc 4) c4.placed
  let c5 := t5.next
  have s5 : c5.s = cpuPut (cpuAdvance c4.s 4) 6 (addr a.boundSet.count) := by
    rw [t5.cpu]
    change cpuPut (cpuAdvance c4.s 4) 6 ((read32Mem c4.s.mem (c4.s.reg 5 + (0#12).signExtend 64)).zeroExtend 64) = _
    rw [ea4, mem4]
    congr 1
    simpa only [Nat.add_zero] using descriptorValue he s 0 a.boundSet.count (by decide) (by simpa only [Nat.add_zero] using he.tables.count)
  have h5 : Preserved e c5.s := s5.symm ▸ h4.put 4 6 _ (by decide)
  have mem5 : c5.s.mem = s.next.s.mem := by
    rw [s5, cpuPut_mem, cpuAdvance_mem, mem4]
  have w5 := Prefix.one (e := e) t5 rfl h4.sp [readEvent (addr (descriptor a)) 4] (by
    change [readEvent (c4.s.reg 5 + (0#12).signExtend 64) 4] = _
    rw [ea4, Nat.add_zero])
  have descriptor5 : c5.s.reg 5 = addr (descriptor a) := by
    rw [s5, putOther _ _ _ _ _ (by decide), known4]
  have ea5 : c5.s.reg 5 + (8#12).signExtend 64 = addr (descriptor a + 8) := by
    rw [descriptor5]; exact addAt _ _
  have fit5 := descriptorFits he 8 (by decide)
  have readable5 := descriptorReadable (m := m) (a := a) 8 (by decide)
  obtain ⟨t6⟩ := at42 (out := 46) c5
    (retireLwu c5.m c5.s c5.agree c5.board 7 5 8 (ea5.symm ▸ ramWindow hm ha fit5 (by decide) readable5)
      (ea5.symm ▸ descriptorAligned he 8 (by decide) (by decide))
      (ea5.symm ▸ accessSpan ha fit5 readable5))
    (advanceAt c5.pc 4) c5.placed
  let c6 := t6.next
  have s6 : c6.s = cpuPut (cpuAdvance c5.s 4) 7 (addr a.boundSet.first) := by
    rw [t6.cpu]
    change cpuPut (cpuAdvance c5.s 4) 7 ((read32Mem c5.s.mem (c5.s.reg 5 + (8#12).signExtend 64)).zeroExtend 64) = _
    rw [ea5, mem5]
    congr 1
    exact descriptorValue he s 8 a.boundSet.first (by decide) he.tables.first
  have h6 : Preserved e c6.s := s6.symm ▸ h5.put 4 7 _ (by decide)
  have mem6 : c6.s.mem = s.next.s.mem := by
    rw [s6, cpuPut_mem, cpuAdvance_mem, mem5]
  have w6 := Prefix.one (e := e) t6 rfl h5.sp [readEvent (addr (descriptor a + 8)) 4] (by
    change [readEvent (c5.s.reg 5 + (8#12).signExtend 64) 4] = _
    rw [ea5])
  have known6 : c6.s.reg 7 = (addr a.boundSet.first) := by
    rw [s6]
    exact putSelf _ _ _ _ (by decide)
  obtain ⟨t7⟩ := at46 (out := 50) c6
    (retireAuipc c6.m c6.s c6.agree c6.board 28 r.limitsUpper)
    (advanceAt c6.pc 4) c6.placed
  let c7 := t7.next
  have s7 : c7.s = cpuPut (cpuAdvance c6.s 4) 28 (e.base + 46 + (r.limitsUpper ++ 0#12).signExtend 64) := by
    rw [t7.cpu]
    change cpuPut (cpuAdvance c6.s 4) 28 (c6.s.pc + (r.limitsUpper ++ 0#12).signExtend 64) = _
    rw [c6.pc]
    rfl
  have h7 : Preserved e c7.s := s7.symm ▸ h6.put 4 28 _ (by decide)
  have mem7 : c7.s.mem = s.next.s.mem := by
    rw [s7, cpuPut_mem, cpuAdvance_mem, mem6]
  have w7 := Prefix.one (e := e) t7 rfl h6.sp [] rfl
  have known7 : c7.s.reg 28 = (e.base + 46 + (r.limitsUpper ++ 0#12).signExtend 64) := by
    rw [s7]
    exact putSelf _ _ _ _ (by decide)
  obtain ⟨t8⟩ := at50 (out := 54) c7
    (retireAddi c7.m c7.s c7.agree c7.board 28 28 r.limitsLower)
    (advanceAt c7.pc 4) c7.placed
  let c8 := t8.next
  have s8 : c8.s = cpuPut (cpuAdvance c7.s 4) 28 (addr a.limits) := by
    rw [t8.cpu]
    change cpuPut (cpuAdvance c7.s 4) 28 (c7.s.reg 28 + r.limitsLower.signExtend 64) = _
    rw [known7]
    congr 1
    exact limitsTarget hm
  have h8 : Preserved e c8.s := s8.symm ▸ h7.put 4 28 _ (by decide)
  have mem8 : c8.s.mem = s.next.s.mem := by
    rw [s8, cpuPut_mem, cpuAdvance_mem, mem7]
  have w8 := Prefix.one (e := e) t8 rfl h7.sp [] rfl
  have known8 : c8.s.reg 28 = (addr a.limits) := by
    rw [s8]
    exact putSelf _ _ _ _ (by decide)
  have first8 : c8.s.reg 7 = addr a.boundSet.first := by
    rw [s8, putOther _ _ _ _ _ (by decide), s7, putOther _ _ _ _ _ (by decide), known6]
  obtain ⟨t9⟩ := at54 (out := 56) c8
    (retireCShift c8.m c8.s c8.agree c8.board 7 (Or.inr rfl))
    (advanceAt c8.pc 2) c8.placed
  let c9 := t9.next
  have s9 : c9.s = cpuPut (cpuAdvance c8.s 2) 7 (addr (16 * a.boundSet.first)) := by
    rw [t9.cpu]
    change cpuPut (cpuAdvance c8.s 2) 7 (c8.s.reg 7 <<< 4) = _
    rw [first8]
    congr 1
    exact addrShift _ 4
  have h9 : Preserved e c9.s := s9.symm ▸ h8.put 2 7 _ (by decide)
  have mem9 : c9.s.mem = s.next.s.mem := by
    rw [s9, cpuPut_mem, cpuAdvance_mem, mem8]
  have w9 := Prefix.one (e := e) t9 rfl h8.sp [] rfl
  have known9 : c9.s.reg 7 = (addr (16 * a.boundSet.first)) := by
    rw [s9]
    exact putSelf _ _ _ _ (by decide)
  have limits9 : c9.s.reg 28 = addr a.limits := by
    rw [s9, putOther _ _ _ _ _ (by decide), known8]
  obtain ⟨t10⟩ := at56 (out := 58) c9
    (retireCAdd c9.m c9.s c9.agree c9.board 28 7)
    (advanceAt c9.pc 2) c9.placed
  let c10 := t10.next
  have s10 : c10.s = cpuPut (cpuAdvance c9.s 2) 28 (addr (limit a 0)) := by
    rw [t10.cpu]
    change cpuPut (cpuAdvance c9.s 2) 28 (c9.s.reg 28 + c9.s.reg 7) = _
    rw [limits9, known9]
    congr 1
    simpa only [limit, Nat.add_zero] using addAt a.limits (16 * a.boundSet.first)
  have h10 : Preserved e c10.s := s10.symm ▸ h9.put 2 28 _ (by decide)
  have mem10 : c10.s.mem = s.next.s.mem := by
    rw [s10, cpuPut_mem, cpuAdvance_mem, mem9]
  have w10 := Prefix.one (e := e) t10 rfl h9.sp [] rfl
  have known10 : c10.s.reg 28 = (addr (limit a 0)) := by
    rw [s10]
    exact putSelf _ _ _ _ (by decide)
  obtain ⟨t11⟩ := at58 (out := 60) c10
    (retireClear c10.m c10.s c10.agree c10.board 29)
    (advanceAt c10.pc 2) c10.placed
  let c11 := t11.next
  have s11 : c11.s = cpuPut (cpuAdvance c10.s 2) 29 (addr 0) := by
    rw [t11.cpu]
    change cpuPut (cpuAdvance c10.s 2) 29 ((0#6).signExtend 64) = _
    rfl
  have h11 : Preserved e c11.s := s11.symm ▸ h10.put 2 29 _ (by decide)
  have mem11 : c11.s.mem = s.next.s.mem := by
    rw [s11, cpuPut_mem, cpuAdvance_mem, mem10]
  have w11 := Prefix.one (e := e) t11 rfl h10.sp [] rfl
  have known11 : c11.s.reg 29 = (addr 0) := by
    rw [s11]
    exact putSelf _ _ _ _ (by decide)
  have hist : c11.s.reg 10 = addr a.histogram := by
    rw [s11, putOther _ _ _ _ _ (by decide), s10, putOther _ _ _ _ _ (by decide),
      s9, putOther _ _ _ _ _ (by decide), s8, putOther _ _ _ _ _ (by decide),
      s7, putOther _ _ _ _ _ (by decide), s6, putOther _ _ _ _ _ (by decide),
      s5, putOther _ _ _ _ _ (by decide), s4, putOther _ _ _ _ _ (by decide),
      s3, putOther _ _ _ _ _ (by decide), s2, putOther _ _ _ _ _ (by decide),
      s1, putOther _ _ _ _ _ (by decide)]
    exact s.hist
  have value : c11.s.reg 12 = addr (sample m a) := by
    rw [s11, putOther _ _ _ _ _ (by decide), s10, putOther _ _ _ _ _ (by decide),
      s9, putOther _ _ _ _ _ (by decide), s8, putOther _ _ _ _ _ (by decide),
      s7, putOther _ _ _ _ _ (by decide), s6, putOther _ _ _ _ _ (by decide),
      s5, putOther _ _ _ _ _ (by decide), s4, putOther _ _ _ _ _ (by decide),
      s3, putOther _ _ _ _ _ (by decide), s2, putOther _ _ _ _ _ (by decide),
      s1, putOther _ _ _ _ _ (by decide)]
    exact s.value
  have count : c11.s.reg 6 = addr a.boundSet.count := by
    rw [s11, putOther _ _ _ _ _ (by decide), s10, putOther _ _ _ _ _ (by decide),
      s9, putOther _ _ _ _ _ (by decide), s8, putOther _ _ _ _ _ (by decide),
      s7, putOther _ _ _ _ _ (by decide), s6, putOther _ _ _ _ _ (by decide), s5]
    exact putSelf _ _ _ _ (by decide)
  have edge : c11.s.reg 28 = addr (limit a 0) := by
    rw [s11, putOther _ _ _ _ _ (by decide), known10]
  exact ⟨⟨c11, (((((((((w1.append w2).append w3).append w4).append w5).append w6).append
    w7).append w8).append w9).append w10).append w11, mem11, hist, value, count, edge, known11, h11⟩⟩

end Lantern.Proofs.RISCV64.lantern_metrics_observe
