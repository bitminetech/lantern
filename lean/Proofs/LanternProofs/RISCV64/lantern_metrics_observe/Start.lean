import LanternProofs.RISCV64.lantern_metrics_observe.Instructions

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_metrics_observe

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev wordAdd (x y : UInt64) : BitVec 64 := (wrapAdd x y).toBitVec

theorem bitsAdd (x y : UInt64) : wordAdd x y = x.toBitVec + y.toBitVec := by
  unfold wordAdd
  rw [wrapAdd_eq]
  rfl

theorem addrNat (n : Nat) (h : n < 2 ^ 64) : (addr n).toNat = n :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h)

theorem addZero (p : BitVec 64) : p + (0 : BitVec 64) = p := BitVec.add_zero _

theorem readLE_same {m n : Memory} {p bytes : Nat}
    (h : ∀ i < bytes, m (addr (p + i)) = n (addr (p + i))) :
    readLE m p bytes = readLE n p bytes := by
  induction bytes generalizing p with
  | zero => rfl
  | succ w ih =>
    unfold readLE byteAt
    have h₀ := h 0 (by omega)
    rw [Nat.add_zero] at h₀
    rw [h₀]
    have step : readLE m (p + 1) w = readLE n (p + 1) w := by
      apply ih
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
      exact h (i + 1) (by omega)
    rw [step]

theorem readWord (m : Memory) (p : Nat) (hf : Fits p 8) :
    read64Mem m (addr p) = (decode m p).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At m p hf]
  exact (decode_nat m p).symm

theorem sampleBits (m : Memory) (a : Args) : addr (sample m a) = (decode m a.value).toBitVec :=
  BitVec.eq_of_toNat_eq (addrNat _ (decode m a.value).toBitVec.isLt)

theorem partialWrite {m : Memory} {a : Args} {off : Nat} (hw : off + 8 ≤ histogramBytes)
    {q : Lantern.Reference.Address} (hq : Within (a.histogram + off) 8 q) : writable m a q := by
  unfold writable
  unfold Within at hq ⊢
  omega

theorem keepCode {r : Relocated} {e : Env} {m : Memory} {a : Args}
    (hm : Match e a r) (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m)
    {n : Memory} (hp : Placed r e.canRead e.base n) {p : Nat} (hf : Fits p 8)
    (hw : ∀ q, Within p 8 q → writable m a q) (v : BitVec 64) :
    Placed r e.canRead e.base (store64Mem n (addr p) v) := by
  have hp64 : p < 2 ^ 64 := by unfold Fits at hf; omega
  apply keepImage hp (by rwa [addrNat p hp64])
  intro q hq hnot
  apply ha.dataApart q (hw q (by rwa [addrNat p hp64] at hq))
  simpa only [image, hm.size] using hnot

theorem regKeeps {s t : CPU} (hm : t.reg = s.reg) (r : Reg) : t.reg r = s.reg r :=
  congrFun hm r

def Preserved (e : Env) (s : CPU) : Prop :=
  ∀ j : Reg, j ∉ ([5, 6, 7, 10, 11, 12, 28, 29, 30] : List Reg) → s.reg j = e.cpu.reg j

theorem Preserved.put {e : Env} {s : CPU} (h : Preserved e s) (n : Nat)
    (rd : Reg) (v : Addr) (ht : rd ∈ ([5, 6, 7, 10, 11, 12, 28, 29, 30] : List Reg)) :
    Preserved e (cpuPut (cpuAdvance s n) rd v) := by
  intro k hk
  rw [putOther s n rd k v (fun eq => hk (eq.symm ▸ ht))]
  exact h k hk

theorem Preserved.sp {e : Env} {s : CPU} (h : Preserved e s) : s.reg 2 = e.cpu.reg 2 :=
  h 2 (by decide)

theorem Preserved.ra {e : Env} {s : CPU} (h : Preserved e s) : s.reg 1 = e.cpu.reg 1 :=
  h 1 (by decide)

structure Started (r : Relocated) (e : Env) (m : Memory) (a : Args) where
  entry : Cursor (r := r) e.canRead e.base 0
  entryCpu : entry.s = e.cpu
  entrySail : entry.m = e.sail
  next : Cursor (r := r) e.canRead e.base 24
  memCount : Memory
  countWrite : WordWrite m memCount a.histogram (wrapAdd (decode m a.histogram) 1)
  sumWrite : WordWrite memCount next.s.mem (a.histogram + 8)
    (wrapAdd (decode m (a.histogram + 8)) (decode m a.value))
  walk : Prefix entry next (initTrace e a)
  hist : next.s.reg 10 = addr a.histogram
  selector : next.s.reg 11 = addr a.boundSet.selector
  value : next.s.reg 12 = addr (sample m a)
  preserved : Preserved e next.s
  frame : ∀ q, ¬writable m a q → next.s.mem q = m q

theorem start (e : Env) (m : Memory) (a : Args) {r : Relocated} (he : Entry m a)
    (hm : Match e a r) (ha : Admissible (argsList a) 0 (readable m a) (writable m a) e m) :
    Nonempty (Started r e m a) := by
  obtain ⟨c0, hc0, hc0s⟩ := cursorEntry hm ha
  have h0 : c0.s.reg 10 = addr a.histogram := by rw [hc0]; exact ha.argRegs 0 (by simp [argsList])
  have h1 : c0.s.reg 11 = addr a.selector := by rw [hc0]; exact ha.argRegs 1 (by simp [argsList])
  have h2 : c0.s.reg 12 = addr a.value := by rw [hc0]; exact ha.argRegs 2 (by simp [argsList])
  have m0 : c0.s.mem = m := by rw [hc0]; exact funext ha.memory
  have hpres0 : Preserved e c0.s := by rw [hc0]; intro j _; rfl
  have acSelector : ∀ p, Within a.selector 8 p → readable m a p := fun _ hp => Or.inr (Or.inl hp)
  obtain ⟨t1⟩ := at0 (out := 2) c0
    (retireCLd3 c0.m c0.s c0.agree c0.board
      (h1.symm ▸ ramWindow hm ha he.selectorFits (by decide) acSelector)
      (by rw [h1, addrNat _ (by have h := he.selectorFits; unfold Fits at h; omega)]; exact he.selectorAlign)
      (h1.symm ▸ accessSpan ha he.selectorFits acSelector))
    (advanceAt c0.pc 2) c0.placed
  have s1 : t1.next.s = cpuPut (cpuAdvance c0.s 2) 11 (addr a.boundSet.selector) := by
    rw [t1.cpu]
    change cpuPut (cpuAdvance c0.s 2) 11 (read64Mem c0.s.mem (c0.s.reg 11 + 0)) = _
    rw [addZero, h1, m0, read64Mem_eq_ofNat_u64At m _ he.selectorFits, he.selector]
  have sp1 := hpres0.put 2 11 (addr a.boundSet.selector) (by decide)
  have hp1 : Preserved e t1.next.s := s1.symm ▸ sp1
  have w1 := Prefix.one (e := e) t1 rfl hpres0.sp [readEvent (addr a.selector)] (by
    change [readEvent (c0.s.reg 11 + 0)] = _
    rw [h1, addZero])
  have v1 : t1.next.s.reg 12 = addr a.value := by
    rw [s1, putOther _ _ _ _ _ (by decide), h2]
  have q1 : t1.next.s.reg 10 = addr a.histogram := by
    rw [s1, putOther _ _ _ _ _ (by decide), h0]
  have m1 : t1.next.s.mem = m := by rw [s1, cpuPut_mem, cpuAdvance_mem]; exact m0
  have acValue : ∀ p, Within a.value 8 p → readable m a p := fun _ hp => Or.inr (Or.inr (Or.inl hp))
  obtain ⟨t2⟩ := at2 (out := 4) t1.next
    (retireCLd4 t1.next.m t1.next.s t1.next.agree t1.next.board
      (v1.symm ▸ ramWindow hm ha he.valueFits (by decide) acValue)
      (by rw [v1, addrNat _ (by have h := he.valueFits; unfold Fits at h; omega)]; exact he.valueAlign)
      (v1.symm ▸ accessSpan ha he.valueFits acValue))
    (advanceAt t1.next.pc 2) t1.next.placed
  let c2 := t2.next
  have s2 : c2.s = cpuPut (cpuAdvance t1.next.s 2) 12 (addr (sample m a)) := by
    rw [t2.cpu]
    change cpuPut (cpuAdvance t1.next.s 2) 12 (read64Mem t1.next.s.mem (t1.next.s.reg 12 + 0)) = _
    rw [addZero, v1, m1, readWord m _ he.valueFits, ← sampleBits]
  have hp2 : Preserved e c2.s := s2.symm ▸ hp1.put 2 12 (addr (sample m a)) (by decide)
  have w2 := Prefix.one (e := e) t2 rfl hp1.sp [readEvent (addr a.value)] (by
    change [readEvent (t1.next.s.reg 12 + 0)] = _
    rw [v1, addZero])
  have q2 : c2.s.reg 10 = addr a.histogram := by rw [s2, putOther _ _ _ _ _ (by decide), q1]
  have mv2 : c2.s.mem = m := by rw [s2, cpuPut_mem, cpuAdvance_mem]; exact m1
  have hv2 : c2.s.reg 12 = addr (sample m a) := by rw [s2]; exact putSelf _ _ _ _ (by decide)
  have hs2 : c2.s.reg 11 = addr a.boundSet.selector := by
    rw [s2, putOther _ _ _ _ _ (by decide), s1]
    exact putSelf _ _ _ _ (by decide)
  have countFits : Fits a.histogram 8 := by have h := he.histogramFits; unfold Fits histogramBytes at *; omega
  have sumFits : Fits (a.histogram + 8) 8 := by have h := he.histogramFits; unfold Fits histogramBytes at *; omega
  have cFits := (show a.histogram < 2 ^ 64 from by unfold Fits at countFits; omega)
  have sFits := (show a.histogram + 8 < 2 ^ 64 from by unfold Fits at sumFits; omega)
  have acCount : ∀ p, Within a.histogram 8 p → writable m a p := fun _ hq =>
    partialWrite (off := 0) (by decide) (by simpa only [Nat.add_zero] using hq)
  have acSum : ∀ p, Within (a.histogram + 8) 8 p → writable m a p :=
    fun _ hq => partialWrite (off := 8) (by decide) hq
  have aCount := ramWindow hm ha countFits (by decide) (fun p hp => Or.inl (acCount p hp))
  have aSum := ramWindow hm ha sumFits (by decide) (fun p hp => Or.inl (acSum p hp))
  have rCount := accessSpan ha countFits (fun p hp => Or.inl (acCount p hp))
  have rSum := accessSpan ha sumFits (fun p hp => Or.inl (acSum p hp))
  have alignCount : (addr a.histogram).toNat % 8 = 0 := by rw [addrNat _ cFits]; exact he.histogramAlign
  have alignSum : (addr (a.histogram + 8)).toNat % 8 = 0 := by
    rw [addrNat _ sFits, Nat.add_mod, he.histogramAlign]
  have ea2 : c2.s.reg 10 + (0#12).signExtend 64 = addr a.histogram := by rw [q2]; exact addZero _
  obtain ⟨t3⟩ := at4 (out := 8) c2
    (retireLd c2.m c2.s c2.agree c2.board 5 10 0 (ea2.symm ▸ aCount) (ea2.symm ▸ alignCount) (ea2.symm ▸ rCount))
    (advanceAt c2.pc 4) c2.placed
  let c3 := t3.next
  have s3 : c3.s = cpuPut (cpuAdvance c2.s 4) 5 (decode m a.histogram).toBitVec := by
    rw [t3.cpu]
    change cpuPut (cpuAdvance c2.s 4) 5 (read64Mem c2.s.mem (c2.s.reg 10 + (0#12).signExtend 64)) = _
    rw [ea2, mv2, readWord _ _ countFits]
  have hp3 : Preserved e c3.s := s3.symm ▸ hp2.put 4 5 _ (by decide)
  have w3 := Prefix.one (e := e) t3 rfl hp2.sp [readEvent (addr a.histogram)] (by
    change [readEvent (c2.s.reg 10 + (0#12).signExtend 64)] = _
    rw [ea2])
  obtain ⟨t4⟩ := at8 (out := 10) c3
    (retireCAddi c3.m c3.s c3.agree c3.board 5 1) (advanceAt c3.pc 2) c3.placed
  let c4 := t4.next
  let nc := wrapAdd (decode m a.histogram) 1
  have s4 : c4.s = cpuPut (cpuAdvance c3.s 2) 5 nc.toBitVec := by
    rw [t4.cpu]
    change cpuPut (cpuAdvance c3.s 2) 5 (c3.s.reg 5 + 1) = _
    have hr : c3.s.reg 5 = (decode m a.histogram).toBitVec := by
      rw [s3]
      exact putSelf _ _ _ _ (by decide)
    rw [hr, show nc.toBitVec = _ from bitsAdd _ _]
    rfl
  have hp4 : Preserved e c4.s := s4.symm ▸ hp3.put 2 5 _ (by decide)
  have w4 := Prefix.one (e := e) t4 rfl hp3.sp [] rfl
  have q4 : c4.s.reg 10 = addr a.histogram := by
    rw [s4, putOther _ _ _ _ _ (by decide), s3, putOther _ _ _ _ _ (by decide), q2]
  have nr4 : c4.s.reg 5 = nc.toBitVec := by rw [s4]; exact putSelf _ _ _ _ (by decide)
  have mv4 : c4.s.mem = m := by
    rw [s4, cpuPut_mem, cpuAdvance_mem, s3, cpuPut_mem, cpuAdvance_mem, mv2]
  have ea4 : c4.s.reg 10 + (0#12).signExtend 64 = addr a.histogram := by rw [q4]; exact addZero _
  have load5 : Placed r e.canRead e.base (cpuStep c4.s (sd 5 10 0)).mem := by
    change Placed r e.canRead e.base (store64Mem c4.s.mem (c4.s.reg 10 + (0#12).signExtend 64) (c4.s.reg 5))
    rw [ea4]
    exact keepCode hm ha c4.placed countFits acCount _
  obtain ⟨t5⟩ := at10 (out := 14) c4
    (retireSd c4.m c4.s c4.agree c4.board 5 10 0 (ea4.symm ▸ aCount) (ea4.symm ▸ alignCount))
    (advanceAt c4.pc 4) load5
  let c5 := t5.next
  let nMem := store64Mem m (addr a.histogram) nc.toBitVec
  have mv5 : c5.s.mem = nMem := by
    rw [t5.cpu]
    change store64Mem c4.s.mem (c4.s.reg 10 + (0#12).signExtend 64) (c4.s.reg 5) = _
    rw [ea4, nr4, mv4]
  have hcount : WordWrite m nMem a.histogram nc := wordWrite _ _ _ countFits
  have q5 : c5.s.reg 10 = addr a.histogram := by rw [t5.cpu]; exact q4
  have hp5 : Preserved e c5.s := by rw [t5.cpu]; exact hp4
  have w5 := Prefix.one (e := e) t5 rfl hp4.sp [writeEvent (addr a.histogram)] (by
    change [writeEvent (c4.s.reg 10 + (0#12).signExtend 64)] = _
    rw [ea4])
  have ea5 : c5.s.reg 10 + (8#12).signExtend 64 = addr (a.histogram + 8) := by rw [q5]; exact addAt _ _
  obtain ⟨t6⟩ := at14 (out := 18) c5
    (retireLd c5.m c5.s c5.agree c5.board 5 10 8 (ea5.symm ▸ aSum) (ea5.symm ▸ alignSum) (ea5.symm ▸ rSum))
    (advanceAt c5.pc 4) c5.placed
  let c6 := t6.next
  have oldSum : read64Mem c5.s.mem (addr (a.histogram + 8)) = (decode m (a.histogram + 8)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [mv5, read64Mem_eq_u64At nMem _ sumFits, show (decode m (a.histogram + 8)).toBitVec.toNat = _ from decode_nat _ _]
    unfold u64At
    apply readLE_same
    intro j hj
    exact hcount.outside _ (fun ho => disjoint (Or.inl (Nat.le_refl _)) ho (byte_within sumFits hj))
  have s6 : c6.s = cpuPut (cpuAdvance c5.s 4) 5 (decode m (a.histogram + 8)).toBitVec := by
    rw [t6.cpu]
    change cpuPut (cpuAdvance c5.s 4) 5 (read64Mem c5.s.mem (c5.s.reg 10 + (8#12).signExtend 64)) = _
    rw [ea5, oldSum]
  have hp6 : Preserved e c6.s := s6.symm ▸ hp5.put 4 5 _ (by decide)
  have w6 := Prefix.one (e := e) t6 rfl hp5.sp [readEvent (addr (a.histogram + 8))] (by
    change [readEvent (c5.s.reg 10 + (8#12).signExtend 64)] = _
    rw [ea5])
  obtain ⟨t7⟩ := at18 (out := 20) c6
    (retireCAdd c6.m c6.s c6.agree c6.board 5 12) (advanceAt c6.pc 2) c6.placed
  let c7 := t7.next
  have same7 (j : Reg) (hj : j ≠ 5) : c7.s.reg j = c2.s.reg j := by
    rw [t7.cpu]
    change (cpuPut (cpuAdvance c6.s 2) 5 (c6.s.reg 5 + c6.s.reg 12)).reg j = _
    rw [putOther _ _ _ _ _ hj, s6, putOther _ _ _ _ _ hj, t5.cpu]
    change c4.s.reg j = _
    rw [s4, putOther _ _ _ _ _ hj, s3, putOther _ _ _ _ _ hj]
  let ns := wrapAdd (decode m (a.histogram + 8)) (decode m a.value)
  have q7 : c7.s.reg 10 = addr a.histogram := (same7 _ (by decide)).trans q2
  have v6 : c6.s.reg 12 = addr (sample m a) := by
    rw [s6, putOther _ _ _ _ _ (by decide), t5.cpu]
    change c4.s.reg 12 = _
    rw [s4, putOther _ _ _ _ _ (by decide), s3, putOther _ _ _ _ _ (by decide), hv2]
  have load6 : c6.s.reg 5 = (decode m (a.histogram + 8)).toBitVec := by rw [s6]; exact putSelf _ _ _ _ (by decide)
  have hp7 : Preserved e c7.s := t7.cpu.symm ▸ hp6.put 2 5 _ (by decide)
  have w7 := Prefix.one (e := e) t7 rfl hp6.sp [] rfl
  have nr7 : c7.s.reg 5 = ns.toBitVec := by
    rw [t7.cpu]
    change (cpuPut (cpuAdvance c6.s 2) 5 (c6.s.reg 5 + c6.s.reg 12)).reg 5 = _
    rw [putSelf _ _ _ _ (by decide), load6, v6, sampleBits]
    exact (bitsAdd _ _).symm
  have ea7 : c7.s.reg 10 + (8#12).signExtend 64 = addr (a.histogram + 8) := by rw [q7]; exact addAt _ _
  have mv7 : c7.s.mem = nMem := by
    rw [t7.cpu]
    change (cpuPut (cpuAdvance c6.s 2) 5 _).mem = _
    rw [cpuPut_mem, cpuAdvance_mem, s6, cpuPut_mem, cpuAdvance_mem, mv5]
  have load8 : Placed r e.canRead e.base (cpuStep c7.s (sd 5 10 8)).mem := by
    change Placed r e.canRead e.base (store64Mem c7.s.mem (c7.s.reg 10 + (8#12).signExtend 64) (c7.s.reg 5))
    rw [ea7]
    exact keepCode hm ha c7.placed sumFits acSum _
  obtain ⟨t8⟩ := at20 (out := 24) c7
    (retireSd c7.m c7.s c7.agree c7.board 5 10 8 (ea7.symm ▸ aSum) (ea7.symm ▸ alignSum))
    (advanceAt c7.pc 4) load8
  let c8 := t8.next
  have w8 := Prefix.one (e := e) t8 rfl hp7.sp [writeEvent (addr (a.histogram + 8))] (by
    change [writeEvent (c7.s.reg 10 + (8#12).signExtend 64)] = _
    rw [ea7])
  have mv8 : c8.s.mem = store64Mem nMem (addr (a.histogram + 8)) ns.toBitVec := by
    rw [t8.cpu]
    change store64Mem c7.s.mem (c7.s.reg 10 + (8#12).signExtend 64) (c7.s.reg 5) = _
    rw [ea7, nr7, mv7]
  have hs : WordWrite nMem c8.s.mem (a.histogram + 8) ns := by rw [mv8]; exact wordWrite _ _ _ sumFits
  have h8 : Preserved e c8.s := by rw [t8.cpu]; exact hp7
  have finalHist : c8.s.reg 10 = addr a.histogram := by rw [t8.cpu]; exact q7
  have finalSelect : c8.s.reg 11 = addr a.boundSet.selector := by
    rw [t8.cpu]
    exact (same7 _ (by decide)).trans hs2
  have finalValue : c8.s.reg 12 = addr (sample m a) := by
    rw [t8.cpu]
    exact (same7 _ (by decide)).trans hv2
  have hw : Prefix c0 c8 (initTrace e a) :=
    (((((((w1.append w2).append w3).append w4).append w5).append w6).append w7).append w8)
  refine ⟨⟨c0, hc0, hc0s, c8, nMem, hcount, hs, hw, finalHist, finalSelect, finalValue, h8, ?_⟩⟩
  intro p hp
  exact (hs.outside p (fun hx => hp (acSum p hx))).trans (hcount.outside p (fun hx => hp (acCount p hx)))

end Lantern.Proofs.RISCV64.lantern_metrics_observe
