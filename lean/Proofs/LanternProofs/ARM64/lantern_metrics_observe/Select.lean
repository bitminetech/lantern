import LanternProofs.ARM64.lantern_metrics_observe.Start

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.MetricsObserve.Linked

set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem addrPlus (p k : Nat) : addr p + addr k = addr (p + k) := (BitVec.ofNat_add ..).symm

theorem addrShift (p k : Nat) : addr p <<< k = addr (2 ^ k * p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mul_comm]

@[simp] theorem valAdv (s : State) (k : Nat) : val s.advancePC k = val s k := rfl

theorem readLE_same {m n : RMemory} {p bytes : Nat}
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

theorem read32Nat (mem : Arm64.Memory) (m : RMemory) (a : Nat)
    (hm : ∀ j < 4, mem.read8 (addr (a + j)) = m (addr (a + j))) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hb (j : Nat) (hj : j < 4) :
      (mem.read8 (addr a + addr j)).toNat = (byteAt m (a + j)).toNat := by
    rw [addrPlus, hm j hj, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat, bv8_append_toNat, bv8_append_toNat]
  have b0 := hb 0 (by decide); have b1 := hb 1 (by decide)
  have b2 := hb 2 (by decide); have b3 := hb 3 (by decide)
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega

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

theorem windowFits {p n q k : Nat} (h : Fits q k) (hr : p + n ≤ q + k) : Fits p n :=
  Nat.le_trans hr h

theorem readWithPerm {mem : Arm64.Memory} {p n : Nat} (hf : Fits p n)
    (h : ∀ q, Within p n q → mem.canRead q 1 = true) : mem.canRead (addr p) n = true := by
  have h' : ∀ j < n, mem.canRead (addr p + addr j) 1 = true := fun j hj => by
    rw [addrPlus]
    exact h _ (byte_within hf hj)
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall n fun j hj => ?_, allNoLazyFree_of_canRead1 n h'⟩
  have hh := h' j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hh
  exact hh.1

private theorem descriptorWord {e : Env} {m : RMemory} {a : Args} (he : Entry m a)
    (s : Started e m a) (off v : Nat) (ho : off ≤ 8)
    (hv : u32At m (descriptor a + off) = v) :
    (s.state.mem.read32 (addr (descriptor a + off))).zeroExtend 64 = addr v := by
  obtain ⟨hl, hr⟩ := descriptorWindow a off ho
  have hf := windowFits he.descriptorsFit hr
  have bound : v < 2 ^ 64 := by
    have h : (s.state.mem.read32 (addr (descriptor a + off))).toNat = v :=
      (read32Nat _ _ _ fun j hj => s.frame _
        (fun hw => disjoint he.apartDescriptors hw (disjointSlice hl hr (byte_within hf hj)))).trans hv
    have hlt := (s.state.mem.read32 (addr (descriptor a + off))).isLt
    omega
  apply BitVec.eq_of_toNat_eq
  change ((s.state.mem.read32 (addr (descriptor a + off))).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have hw := read32Nat s.state.mem m _ fun j hj => s.frame _
    (fun hw => disjoint he.apartDescriptors hw (disjointSlice hl hr (byte_within hf hj)))
  exact hw.trans hv

def threshold (b : BoundSet) (i : Nat) : Nat := b.limits[i]?.getD 0

theorem thresholdAt (b : BoundSet) (i : Nat) (hi : i < b.count) : threshold b i = b.limits[i] := by
  rw [threshold, List.getElem?_eq_getElem hi]
  rfl

theorem thresholdFits (b : BoundSet) (i : Nat) (hi : i < b.count) : threshold b i < 2 ^ 64 := by
  have h : ∀ j : Fin b.count, b.limits[j.val]'j.isLt < 2 ^ 64 := by cases b <;> decide
  rw [thresholdAt b i hi]
  exact h ⟨i, hi⟩

private theorem edgeWord {e : Env} {m : RMemory} {a : Args} (he : Entry m a)
    (s : Started e m a) (i : Nat) (hi : i < a.boundSet.count) :
    s.state.mem.read64 (addr (limit a i)) = addr (threshold a.boundSet i) := by
  obtain ⟨hl, hr⟩ := limitsWindow a i hi
  have hf := windowFits he.limitsFit hr
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ (fun _ => rfl), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (thresholdFits _ _ hi), thresholdAt _ _ hi]
  unfold u64At
  exact (readLE_same (fun j hj => s.frame _
    (fun hw => disjoint he.apartLimits hw (disjointSlice hl hr (byte_within hf hj))))).trans (he.tables.edge i hi)

structure Selected (e : Env) (m : RMemory) (a : Args) (s : Started e m a) where
  state : State
  walked : Prefix e s.state state (setupTrace e a)
  pc : state.pc = e.base + addr 60
  mem : state.mem = s.state.mem
  preserved : Preserved s.state state
  hist : val state 0 = addr a.histogram
  value : val state 2 = addr (sample m a)
  count : val state 10 = addr a.boundSet.count
  ptr : val state 12 = addr (limit a 0)
  index : val state 13 = 0
  edge : ∀ i < a.boundSet.count, state.mem.read64 (addr (limit a i)) = addr (threshold a.boundSet i)
  edgeRead : ∀ i < a.boundSet.count, state.mem.canRead (addr (limit a i)) 8 = true

macro "readsRegs" : tactic =>
  `(tactic| repeat (first | rw [valAdv] | rw [getSame _ _ (by decide)] |
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide)]))

private theorem load32Known (p : Program) (s : State) (m : Arm64.Memory)
    (dst src : Nat) (off address word : BitVec 64)
    (hm : s.mem = m) (ha : val s src + off = address) (hr : m.canRead address 4 = true)
    (hv : (m.read32 address).zeroExtend 64 = word) :
    p.evalInst (load32 dst src off) s = (put s dst word).advancePC := by
  rw [load32Step p s dst src off (by rw [hm, ha]; exact hr), hm, ha, hv]

theorem afterPutSame (s : State) (i : Nat) (h : i < 31) (v : BitVec 64) :
    val (put s i v).advancePC i = v := getSame s i h v

theorem afterPutOther (s : State) (i j : Nat) (hj : j < 32) (hi : i < 32) (hne : j ≠ i)
    (v : BitVec 64) : val (put s i v).advancePC j = val s j := getDifferent s i j hj hi hne v

private theorem addImmKnown (p : Program) (s : State) (dst src : Nat) (k : BitVec 12)
    (v word : BitVec 64) (hv : val s src = v) (hw : v + k.zeroExtend 64 = word) :
    p.evalInst (addImm dst src k) s = (put s dst word).advancePC := by
  rw [addImmStep p s dst src k, hv, hw]

private theorem addShiftKnown (p : Program) (s : State) (dst src rhs n : Nat) (hn : n < 64)
    (v w word : BitVec 64) (hv : val s src = v) (hw : val s rhs = w)
    (hout : v + (w <<< n) = word) :
    p.evalInst (addShift dst src rhs n) s = (put s dst word).advancePC := by
  rw [addShiftStep p s dst src rhs n hn, hv, hw, hout]

private theorem limitsPageTarget {e : Env} {a : Args} {r : Relocated} {pc : BitVec 64}
    (hm : Match e a r) (hp : pc = e.base + addr 44) :
    ((pc >>> 12) <<< 12) + adrpOffset r.limitsPage + (immLo r.limitsLow).zeroExtend 64 =
      addr a.limits := by
  rw [hp]
  exact hm.limitsTarget

private theorem limitAddress (a : Args) :
    addr a.limits + (addr a.boundSet.first <<< 4) = addr (limit a 0) := by
  rw [addrShift, addrPlus]
  rfl

private def descriptorTrace (e : Env) (a : Args) : List Event :=
  (setupTrace e a).take 5

private structure DescriptorSelected (e : Env) (m : RMemory) (a : Args) (s : Started e m a) where
  state : State
  walked : Prefix e s.state state (descriptorTrace e a)
  pc : state.pc = e.base + addr 44
  mem : state.mem = s.state.mem
  preserved : Preserved s.state state
  hist : val state 0 = addr a.histogram
  value : val state 2 = addr (sample m a)
  count : val state 10 = addr a.boundSet.count
  first : val state 11 = addr a.boundSet.first

private theorem selectDescriptor (e : Env) (m : RMemory) (a : Args) (he : Entry m a) {r : Relocated}
    (hm : Match e a r) (hs : e.state.status = .Running) (s : Started e m a) : Nonempty (DescriptorSelected e m a s) := by
  let dPage := ((s.state.pc >>> 12) <<< 12) + adrpOffset r.descriptorPage
  let s1 := (put s.state 9 dPage).advancePC
  let s2 := (put s1 9 (addr a.descriptors)).advancePC
  let s3 := (put s2 9 (addr (descriptor a))).advancePC
  let s4 := (put s3 10 (addr a.boundSet.count)).advancePC
  let s5 := (put s4 11 (addr a.boundSet.first)).advancePC
  have p1 : s1.pc = e.base + addr 28 := addPC s.pc
  have p2 : s2.pc = e.base + addr 32 := addPC p1
  have p3 : s3.pc = e.base + addr 36 := addPC p2
  have p4 : s4.pc = e.base + addr 40 := addPC p3
  have p5 : s5.pc = e.base + addr 44 := addPC p4
  have n1 : e.prog.evalInst (.adr true (g 9) (adrpOffset r.descriptorPage)) s.state = s1 := adrpStep _ _ _ _
  have n2 : e.prog.evalInst (addImm 9 9 (immLo r.descriptorLow)) s1 = s2 := by
    rw [addImmStep]
    change (put s1 9 (val (put s.state 9 dPage) 9 + _)).advancePC = _
    rw [getSame _ _ (by decide)]
    have hb : dPage + (immLo r.descriptorLow).zeroExtend 64 = addr a.descriptors := by
      unfold dPage
      rw [s.pc]
      exact hm.descriptorTarget
    rw [hb]
  have n3 : e.prog.evalInst (addShift 9 9 1 4) s2 = s3 := by
    rw [addShiftStep _ _ _ _ _ _ (by decide)]
    unfold s2 s1
    readsRegs
    rw [s.selector, addrShift, addrPlus]
    rfl
  have d3 : val s3 9 = addr (descriptor a) := getSame _ _ (by decide) _
  have d4 : val s4 9 = addr (descriptor a) := by
    simp only [s4, valAdv]
    rw [getDifferent s3 10 9 (by decide) (by decide) (by decide), d3]
  have rd (off : Nat) (ho : off ≤ 8) : s.state.mem.canRead (addr (descriptor a + off)) 4 = true := by
    obtain ⟨hl, hr⟩ := descriptorWindow a off ho
    apply readWithPerm (windowFits he.descriptorsFit hr)
    intro q hq
    exact s.readPerm q (Or.inr (Or.inr (Or.inr (Or.inl (disjointSlice hl hr hq)))))
  have d3mem : s3.mem = s.state.mem := rfl
  have d4mem : s4.mem = s.state.mem := rfl
  have d3eq : val s3 9 + (0 : BitVec 64) = addr (descriptor a + 0) :=
    (congrArg (fun p : BitVec 64 => p + 0) d3).trans (BitVec.add_zero _)
  have d4eq : val s4 9 + addr 8 = addr (descriptor a + 8) :=
    (congrArg (fun p : BitVec 64 => p + addr 8) d4).trans (addrPlus _ _)
  have n4 : e.prog.evalInst (load32 10 9) s3 = s4 :=
    load32Known e.prog s3 s.state.mem 10 9 0 _ _ d3mem d3eq
      (rd 0 (by decide)) (descriptorWord he s 0 _ (by decide) he.tables.count)
  have n5 : e.prog.evalInst (load32 11 9 8) s4 = s5 :=
    load32Known e.prog s4 s.state.mem 11 9 8 _ _ d4mem d4eq
      (rd 8 (by decide)) (descriptorWord he s 8 _ (by decide) he.tables.first)
  have raw4 : dataAccesses (load32 10 9) s3 = [read (addr (descriptor a)) 4] := by
    change [read (val s3 9 + 0) 4] = _
    rw [d3, addZero]
  have raw5 : dataAccesses (load32 11 9 8) s4 = [read (addr (descriptor a + 8)) 4] := by
    change [read (val s4 9 + addr 8) 4] = _
    rw [d4, addrPlus]
  have hlive := s.preserved.status.trans hs
  have z := s.preserved.sp
  have hcode := s.code
  have w1 := Prefix.one (s := s.state) (t := s1) hm ⟨6, by decide⟩ [] hcode s.pc z hlive rfl rfl n1 rfl
  have w2 := Prefix.one (s := s1) (t := s2) hm ⟨7, by decide⟩ [] hcode p1 z hlive rfl rfl n2 rfl
  have w3 := Prefix.one (s := s2) (t := s3) hm ⟨8, by decide⟩ [] hcode p2 z hlive rfl rfl n3 rfl
  have w4 := Prefix.one (s := s3) (t := s4) hm ⟨9, by decide⟩ [read (addr (descriptor a)) 4]
    hcode p3 z hlive rfl rfl n4 raw4
  have w5 := Prefix.one (s := s4) (t := s5) hm ⟨10, by decide⟩ [read (addr (descriptor a + 8)) 4]
    hcode p4 z hlive rfl rfl n5 raw5
  have k1 : Preserved s.state s1 := keepPut _ 9 (by decide) _
  have k2 : Preserved s1 s2 := keepPut _ 9 (by decide) _
  have k3 : Preserved s2 s3 := keepPut _ 9 (by decide) _
  have k4 : Preserved s3 s4 := keepPut _ 10 (by decide) _
  have k5 : Preserved s4 s5 := keepPut _ 11 (by decide) _
  have keep (j : Nat) (hj : j < 32) (h9 : j ≠ 9) (h10 : j ≠ 10) (h11 : j ≠ 11) :
      val s5 j = val s.state j :=
    (afterPutOther s4 11 j hj (by decide) h11 _).trans
      ((afterPutOther s3 10 j hj (by decide) h10 _).trans
      ((afterPutOther s2 9 j hj (by decide) h9 _).trans
      ((afterPutOther s1 9 j hj (by decide) h9 _).trans
      (afterPutOther s.state 9 j hj (by decide) h9 _))))
  have count : val s5 10 = addr a.boundSet.count :=
    (afterPutOther s4 11 10 (by decide) (by decide) (by decide) _).trans (afterPutSame s3 10 (by decide) _)
  exact ⟨⟨s5, (((w1.append w2).append w3).append w4).append w5, p5, rfl,
    (((k1.trans k2).trans k3).trans k4).trans k5,
    (keep 0 (by decide) (by decide) (by decide) (by decide)).trans s.hist,
    (keep 2 (by decide) (by decide) (by decide) (by decide)).trans s.value,
    count, afterPutSame s4 11 (by decide) _⟩⟩

private theorem selectLimits (e : Env) (m : RMemory) (a : Args) (he : Entry m a) {r : Relocated}
    (hm : Match e a r) (hs : e.state.status = .Running) (s : Started e m a)
    (d : DescriptorSelected e m a s) : Nonempty (Selected e m a s) := by
  let s5 := d.state
  have p5 := d.pc
  let lPage := ((s5.pc >>> 12) <<< 12) + adrpOffset r.limitsPage
  let s6 := (put s5 12 lPage).advancePC
  let s7 := (put s6 12 (addr a.limits)).advancePC
  let s8 := (put s7 12 (addr (limit a 0))).advancePC
  let s9 := (put s8 13 0).advancePC
  have p6 : s6.pc = e.base + addr 48 := addPC p5
  have p7 : s7.pc = e.base + addr 52 := addPC p6
  have p8 : s8.pc = e.base + addr 56 := addPC p7
  have p9 : s9.pc = e.base + addr 60 := addPC p8
  have n6 : e.prog.evalInst (.adr true (g 12) (adrpOffset r.limitsPage)) s5 = s6 := adrpStep _ _ _ _
  have hb : lPage + (immLo r.limitsLow).zeroExtend 64 = addr a.limits :=
    limitsPageTarget hm p5
  have n7 : e.prog.evalInst (addImm 12 12 (immLo r.limitsLow)) s6 = s7 :=
    addImmKnown e.prog s6 12 12 _ lPage _ (afterPutSame s5 12 (by decide) lPage) hb
  have l7 : val s7 12 = addr a.limits := afterPutSame s6 12 (by decide) _
  have f5 : val s5 11 = addr a.boundSet.first := d.first
  have f6 : val s6 11 = addr a.boundSet.first :=
    (afterPutOther s5 12 11 (by decide) (by decide) (by decide) _).trans f5
  have f7 : val s7 11 = addr a.boundSet.first :=
    (afterPutOther s6 12 11 (by decide) (by decide) (by decide) _).trans f6
  have n8 : e.prog.evalInst (addShift 12 12 11 4) s7 = s8 :=
    addShiftKnown e.prog s7 12 12 11 4 (by decide) _ _ _ l7 f7 (limitAddress a)
  have n9 : e.prog.evalInst (clear 13) s8 = s9 := clearStep _ _ _
  have hcode : e.prog.CodeLoaded s5.mem := d.mem.symm ▸ s.code
  have hp := s.preserved.trans d.preserved
  have hlive := hp.status.trans hs
  have z := hp.sp
  have w6 := Prefix.one (s := s5) (t := s6) hm ⟨11, by decide⟩ [] hcode p5 z hlive rfl rfl n6 rfl
  have w7 := Prefix.one (s := s6) (t := s7) hm ⟨12, by decide⟩ [] hcode p6 z hlive rfl rfl n7 rfl
  have w8 := Prefix.one (s := s7) (t := s8) hm ⟨13, by decide⟩ [] hcode p7 z hlive rfl rfl n8 rfl
  have w9 := Prefix.one (s := s8) (t := s9) hm ⟨14, by decide⟩ [] hcode p8 z hlive rfl rfl n9 rfl
  have k6 : Preserved s5 s6 := keepPut _ 12 (by decide) _
  have k7 : Preserved s6 s7 := keepPut _ 12 (by decide) _
  have k8 : Preserved s7 s8 := keepPut _ 12 (by decide) _
  have k9 : Preserved s8 s9 := keepPut _ 13 (by decide) _
  have keep (j : Nat) (hj : j < 32) (h12 : j ≠ 12) (h13 : j ≠ 13) : val s9 j = val s5 j :=
    (afterPutOther s8 13 j hj (by decide) h13 _).trans
      ((afterPutOther s7 12 j hj (by decide) h12 _).trans
      ((afterPutOther s6 12 j hj (by decide) h12 _).trans
      (afterPutOther s5 12 j hj (by decide) h12 _)))
  have hmem : s9.mem = s.state.mem := d.mem
  refine ⟨⟨s9, d.walked.append (((w6.append w7).append w8).append w9),
    p9, hmem, (((d.preserved.trans k6).trans k7).trans k8).trans k9,
    (keep 0 (by decide) (by decide) (by decide)).trans d.hist,
    (keep 2 (by decide) (by decide) (by decide)).trans d.value,
    (keep 10 (by decide) (by decide) (by decide)).trans d.count,
    (afterPutOther s8 13 12 (by decide) (by decide) (by decide) _).trans
      (afterPutSame s7 12 (by decide) _),
    afterPutSame s8 13 (by decide) _, ?_, ?_⟩⟩
  · intro i hi
    rw [hmem]
    exact edgeWord he s i hi
  · intro i hi
    rw [hmem]
    obtain ⟨hl, hr⟩ := limitsWindow a i hi
    apply readWithPerm (windowFits he.limitsFit hr)
    intro q hq
    exact s.readPerm q (Or.inr (Or.inr (Or.inr (Or.inr (disjointSlice hl hr hq)))))

theorem select (e : Env) (m : RMemory) (a : Args) (he : Entry m a) {r : Relocated}
    (hm : Match e a r) (hs : e.state.status = .Running) (s : Started e m a) : Nonempty (Selected e m a s) := by
  obtain ⟨d⟩ := selectDescriptor e m a he hm hs s
  exact selectLimits e m a he hm hs s d

end Lantern.Proofs.ARM64.lantern_metrics_observe
