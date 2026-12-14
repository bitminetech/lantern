import LanternProofs.ARM64.lantern_metrics_observe.Path

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

structure Preserved (s t : State) : Prop where
  regs : ∀ k, 18 ≤ k → k ≤ 30 → val t k = val s k
  floating : floatingState t = floatingState s
  sp : t.sp = s.sp
  status : t.status = s.status

theorem Preserved.trans {s t u : State} (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨fun k hl hr => (g.regs k hl hr).trans (h.regs k hl hr), g.floating.trans h.floating,
    g.sp.trans h.sp, g.status.trans h.status⟩

theorem getSame (s : State) (i : Nat) (h : i < 31) (v : BitVec 64) : val (put s i v) i = v := by
  change (s.writeReg64 (.gpr (BitVec.ofNat 5 i)) v).readReg64 (.gpr (BitVec.ofNat 5 i)) = v
  exact writeReg64_readReg64_same s _ (by intro eq; have he := congrArg BitVec.toNat eq; simp at he; omega) v

theorem getDifferent (s : State) (i j : Nat) (hj : j < 32) (hi : i < 32) (hne : j ≠ i)
    (v : BitVec 64) : val (put s i v) j = val s j := by
  apply writeReg64_readReg64_diff
  intro eq
  have he := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  exact hne he

theorem keepPut (s : State) (i : Nat) (hi : i < 18) (v : BitVec 64) :
    Preserved s (put s i v).advancePC := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hlo hhi
    change val (put s i v) k = val s k
    exact getDifferent s i k (by omega) (by omega) (by omega) v
  · rfl
  · rfl
  · rfl

theorem keepPutBare (s : State) (i : Nat) (hi : i < 18) (v : BitVec 64) :
    Preserved s (put s i v) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro k hlo hhi
  exact getDifferent s i k (by omega) (by omega) (by omega) v

theorem keepMem (s : State) (mem : Arm64.Memory) : Preserved s (s.setMem mem).advancePC :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem keepPC (s : State) (pc : BitVec 64) : Preserved s (s.setPC pc) :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem keepFlags (s : State) (flags : PState) : Preserved s (s.setPState flags).advancePC :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem addZero (x : BitVec 64) : x + (0 : BitVec 64) = x := BitVec.add_zero x

theorem bitsAdd (x y : UInt64) : (wrapAdd x y).toBitVec = x.toBitVec + y.toBitVec := by rw [wrapAdd_eq]; rfl

theorem sampleBits (m : RMemory) (a : Args) : addr (sample m a) = (decode m a.value).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  change (decode m a.value).toBitVec.toNat % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (decode m a.value).toBitVec.isLt

theorem disjointSlice {p n base bytes : Nat} {q : Lantern.Reference.Address} (hl : base ≤ p)
    (hr : p + n ≤ base + bytes) (hq : Within p n q) : Within base bytes q := by
  unfold Within at hq ⊢
  omega

theorem partialWrite {m : RMemory} {a : Args} {offset : Nat} (hw : offset + 8 ≤ histogramBytes)
    {q : Lantern.Reference.Address} (hq : Within (a.histogram + offset) 8 q) : MetricsObserve.writable m a q :=
  disjointSlice (base := a.histogram) (bytes := histogramBytes) (by omega) (by omega) hq

theorem canRead1_write64 {mem : Arm64.Memory} {p a : BitVec 64} {v : BitVec 64}
    (h : mem.canRead p 1 = true) : (mem.write64 a v).canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Arm64.Memory.allPerm,
    Bool.and_eq_true, Bool.and_true, Bool.not_eq_true'] at h ⊢
  exact ⟨(perm_write64 mem a p v) ▸ h.1, isLazyFree_write64_false mem a p v h.2⟩

theorem canWrite1_write64 {mem : Arm64.Memory} {p a : BitVec 64} {v : BitVec 64}
    (h : mem.canWrite p 1 = true) : (mem.write64 a v).canWrite p 1 = true := by
  simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, perm_write64] using h

theorem startPairTrace {s : State} {a : Args} (h : val s 0 = addr a.histogram) :
    dataAccesses pairLoad s = [read (addr a.histogram), read (addr (a.histogram + 8))] := by
  simp [dataAccesses, evalAddrMode, h, ← show addr 8 = (8 : BitVec 64) from rfl, ← BitVec.ofNat_add]

theorem storePairTrace {s : State} {a : Args} (h : val s 0 = addr a.histogram) :
    dataAccesses pairStore s = [write (addr a.histogram), write (addr (a.histogram + 8))] := by
  simp [dataAccesses, evalAddrMode, h, ← show addr 8 = (8 : BitVec 64) from rfl, ← BitVec.ofNat_add]

structure Started (e : Env) (m : RMemory) (a : Args) where
  state : State
  countMem : Arm64.Memory
  countWrite : WordWrite m countMem.read8 a.histogram (wrapAdd (decode m a.histogram) 1)
  sumWrite : WordWrite countMem.read8 state.mem.read8 (a.histogram + 8)
    (wrapAdd (decode m (a.histogram + 8)) (decode m a.value))
  walked : Prefix e e.state state (startTrace e a)
  pc : state.pc = e.base + addr 24
  code : e.prog.CodeLoaded state.mem
  preserved : Preserved e.state state
  hist : val state 0 = addr a.histogram
  selector : val state 1 = addr a.boundSet.selector
  value : val state 2 = addr (sample m a)
  frame : ∀ q, ¬MetricsObserve.writable m a q → state.mem.read8 q = m q
  readPerm : ∀ q, MetricsObserve.readable m a q → state.mem.canRead q 1 = true
  writePerm : ∀ q, MetricsObserve.writable m a q → state.mem.canWrite q 1 = true

theorem start (e : Env) (m : RMemory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Started e m a) := by
  obtain ⟨⟨r, hm⟩, h⟩ := ha
  have p0 : val e.state 0 = addr a.histogram := h.argRegs 0 (by simp [argsList])
  have p1 : val e.state 1 = addr a.selector := h.argRegs 1 (by simp [argsList])
  have p2 : val e.state 2 = addr a.value := h.argRegs 2 (by simp [argsList])
  have ha : admitted e m a := ⟨⟨r, hm⟩, h⟩
  have hp0 : e.state.pc = e.base + addr 0 := by rw [h.pc, hm.offset]
  have hm0 : e.state.mem.read8 = m := funext h.memory
  have fcount : Fits a.histogram 8 := by
    have hf := he.histogramFits
    change a.histogram + 112 ≤ 2 ^ 64 at hf
    unfold Fits; omega
  have fsum : Fits (a.histogram + 8) 8 := by
    have hf := he.histogramFits
    change a.histogram + 112 ≤ 2 ^ 64 at hf
    unfold Fits; omega
  have wcount : ∀ q, Within a.histogram 8 q → MetricsObserve.writable m a q := by
    intro q hq
    exact partialWrite (offset := 0) (by decide) (by simpa using hq)
  have wsum : ∀ q, Within (a.histogram + 8) 8 q → MetricsObserve.writable m a q :=
    fun _ hq => partialWrite (offset := 8) (by decide) hq
  have rSelector := readAccess ha he.selectorFits (fun _ hq => Or.inr (Or.inl hq))
  have rValue := readAccess ha he.valueFits (fun _ hq => Or.inr (Or.inr (Or.inl hq)))
  have rCount := readAccess ha fcount (fun q hq => Or.inl (wcount q hq))
  have rSum := readAccess ha fsum (fun q hq => Or.inl (wsum q hq))
  have wCount := writeAccess ha fcount wcount
  have wSum := writeAccess ha fsum wsum
  let s1 := (put e.state 1 (addr a.boundSet.selector)).advancePC
  let s2 := (put s1 2 (addr (sample m a))).advancePC
  let s3 := (put (put s2 9 (decode m a.histogram).toBitVec) 10
    (decode m (a.histogram + 8)).toBitVec).advancePC
  let c := wrapAdd (decode m a.histogram) 1
  let u := wrapAdd (decode m (a.histogram + 8)) (decode m a.value)
  let s4 := (put s3 9 c.toBitVec).advancePC
  let s5 := (put s4 10 u.toBitVec).advancePC
  let afterCount := e.state.mem.write64 (addr a.histogram) c.toBitVec
  let afterSum := afterCount.write64 (addr (a.histogram + 8)) u.toBitVec
  let s6 := (s5.setMem afterSum).advancePC
  have addrSum : addr a.histogram + 8 = addr (a.histogram + 8) := (BitVec.ofNat_add ..).symm
  have hsel : (decode m a.selector).toBitVec = addr a.boundSet.selector := by
    apply BitVec.eq_of_toNat_eq
    have hs : a.boundSet.selector < 2 ^ 64 := by cases a.boundSet <;> decide
    change (decode m a.selector).toNat = (addr a.boundSet.selector).toNat
    rw [decode_nat, he.selector, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  have hs1 : e.prog.evalInst (load64 1 1) e.state = s1 := by
    rw [load64Step _ _ _ _ _ (by rw [p1, addZero]; exact rSelector),
      p1, addZero, readWord, hm0, hsel]
  have r12 : val s1 2 = addr a.value := by
    change val (put e.state 1 _) 2 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), p2]
  have hs2 : e.prog.evalInst (load64 2 2) s1 = s2 := by
    rw [load64Step _ _ _ _ _ (by rw [r12, addZero]; exact rValue),
      r12, addZero]
    change (put s1 2 (e.state.mem.read64 (addr a.value))).advancePC = _
    rw [readWord, hm0, ← sampleBits]
  have r20 : val s2 0 = addr a.histogram := by
    change val (put s1 2 _) 0 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide)]
    change val (put e.state 1 _) 0 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), p0]
  have hs3 : e.prog.evalInst pairLoad s2 = s3 := by
    rw [pairLoadStep _ _ (by rw [r20]; exact rCount) (by rw [r20, addrSum]; exact rSum), r20, addrSum]
    change (put (put s2 9 (e.state.mem.read64 _)) 10 (e.state.mem.read64 _)).advancePC = _
    rw [readWord, readWord, hm0]
  have r39 : val s3 9 = (decode m a.histogram).toBitVec := by
    change val (put (put s2 9 _) 10 _) 9 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide), getSame _ _ (by decide)]
  have r3Arg (j : Nat) (hj : j < 3) : val s3 j = val s2 j := by
    change val (put (put s2 9 _) 10 _) j = _
    rw [getDifferent _ _ _ (by omega) (by decide) (by omega),
      getDifferent _ _ _ (by omega) (by decide) (by omega)]
  have hs4 : e.prog.evalInst (addImm 9 9 1) s3 = s4 := by
    rw [addImmStep, r39]
    unfold s4 c
    rw [bitsAdd]
    rfl
  have r4Arg (j : Nat) (hj : j < 3) : val s4 j = val s2 j := by
    change val (put s3 9 _) j = _
    rw [getDifferent _ _ _ (by omega) (by decide) (by omega), r3Arg _ hj]
  have r410 : val s4 10 = (decode m (a.histogram + 8)).toBitVec := by
    change val (put s3 9 _) 10 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide)]
    change val (put (put s2 9 _) 10 _) 10 = _
    rw [getSame _ _ (by decide)]
  have hs5 : e.prog.evalInst (addShift 10 10 2 0) s4 = s5 := by
    rw [addShiftStep _ _ _ _ _ _ (by decide), r410, r4Arg _ (by decide)]
    change (put s4 10 ((decode m (a.histogram + 8)).toBitVec + (val (put s1 2 _) 2 <<< 0))).advancePC = _
    rw [getSame _ _ (by decide), BitVec.shiftLeft_zero, sampleBits]
    unfold s5 u
    rw [bitsAdd]
  have r5Arg (j : Nat) (hj : j < 3) : val s5 j = val s2 j := by
    change val (put s4 10 _) j = _
    rw [getDifferent _ _ _ (by omega) (by decide) (by omega), r4Arg _ hj]
  have r59 : val s5 9 = c.toBitVec := by
    change val (put s4 10 _) 9 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide)]
    change val (put s3 9 _) 9 = _
    rw [getSame _ _ (by decide)]
  have r510 : val s5 10 = u.toBitVec := getSame s4 10 (by decide) _
  have r50 : val s5 0 = addr a.histogram := (r5Arg _ (by decide)).trans r20
  have hs6 : e.prog.evalInst pairStore s5 = s6 := by
    rw [pairStoreStep _ _ (by rw [r50]; exact wCount) (by rw [r50, addrSum]; exact wSum),
      r50, r59, r510, addrSum]
    rfl
  have hp1 : s1.pc = e.base + addr 4 := addPC hp0
  have hp2 : s2.pc = e.base + addr 8 := addPC hp1
  have hp3 : s3.pc = e.base + addr 12 := addPC hp2
  have hp4 : s4.pc = e.base + addr 16 := addPC hp3
  have hp5 : s5.pc = e.base + addr 20 := addPC hp4
  have hp6 : s6.pc = e.base + addr 24 := addPC hp5
  have hc1 : e.prog.CodeLoaded afterCount := loadedAfterWrite hm ha h.loaded fcount wcount _
  have hc2 : e.prog.CodeLoaded s6.mem := loadedAfterWrite hm ha hc1 fsum wsum _
  have wc : WordWrite m afterCount.read8 a.histogram c := by
    have hw := writeWord e.state.mem a.histogram c fcount
    rw [hm0] at hw
    exact hw
  have ws : WordWrite afterCount.read8 afterSum.read8 (a.histogram + 8) u := writeWord _ _ _ fsum
  have raw1 : dataAccesses (load64 1 1) e.state = [read (addr a.selector)] := by
    change [read (val e.state 1 + 0)] = _
    rw [p1, addZero]
  have raw2 : dataAccesses (load64 2 2) s1 = [read (addr a.value)] := by
    change [read (val s1 2 + 0)] = _
    rw [r12, addZero]
  have hw1 := Prefix.one hm ⟨0, by decide⟩ [read (addr a.selector)] h.loaded hp0 rfl h.running rfl rfl hs1
    raw1
  have hw2 := Prefix.one (s := s1) (t := s2) hm ⟨1, by decide⟩ [read (addr a.value)] h.loaded hp1 rfl h.running rfl rfl hs2
    raw2
  have hw3 := Prefix.one (s := s2) (t := s3) hm ⟨2, by decide⟩ [read (addr a.histogram), read (addr (a.histogram + 8))]
    h.loaded hp2 rfl h.running rfl rfl hs3 (startPairTrace r20)
  have hw4 := Prefix.one (s := s3) (t := s4) hm ⟨3, by decide⟩ [] h.loaded hp3 rfl h.running rfl rfl hs4 rfl
  have hw5 := Prefix.one (s := s4) (t := s5) hm ⟨4, by decide⟩ [] h.loaded hp4 rfl h.running rfl rfl hs5 rfl
  have hw6 := Prefix.one (s := s5) (t := s6) hm ⟨5, by decide⟩ [write (addr a.histogram), write (addr (a.histogram + 8))]
    h.loaded hp5 rfl h.running rfl rfl hs6 (storePairTrace r50)
  have k1 : Preserved e.state s1 := keepPut _ _ (by decide) _
  have k2 : Preserved s1 s2 := keepPut _ _ (by decide) _
  have k3 : Preserved s2 s3 :=
    (show Preserved s2 (put s2 9 (decode m a.histogram).toBitVec) from keepPutBare s2 9 (by decide) _).trans
      (keepPut _ 10 (by decide) _)
  have k4 : Preserved s3 s4 := keepPut _ _ (by decide) _
  have k5 : Preserved s4 s5 := keepPut _ _ (by decide) _
  have k6 : Preserved s5 s6 := keepMem _ _
  have r61 : val s6 1 = addr a.boundSet.selector := by
    change val s5 1 = _
    rw [r5Arg _ (by decide)]
    change val (put s1 2 _) 1 = _
    rw [getDifferent _ _ _ (by decide) (by decide) (by decide)]
    exact getSame e.state 1 (by decide) _
  have r62 : val s6 2 = addr (sample m a) := by
    change val s5 2 = _
    rw [r5Arg _ (by decide)]
    exact getSame s1 2 (by decide) _
  have hf : ∀ q, ¬MetricsObserve.writable m a q → s6.mem.read8 q = m q := by
    intro q hq
    exact (ws.outside q (fun hp => hq (wsum q hp))).trans (wc.outside q (fun hp => hq (wcount q hp)))
  have hr : ∀ q, MetricsObserve.readable m a q → s6.mem.canRead q 1 = true := by
    intro q hq
    change afterSum.canRead q 1 = true
    have hr := h.readPerm q hq
    exact canRead1_write64 (canRead1_write64 hr)
  have hw : ∀ q, MetricsObserve.writable m a q → s6.mem.canWrite q 1 = true := by
    intro q hq
    change afterSum.canWrite q 1 = true
    have hw := (h.writePerm q hq).2
    exact canWrite1_write64 (canWrite1_write64 hw)
  have walked : Prefix e e.state s6 (startTrace e a) :=
    (((hw1.append hw2).append hw3).append hw4 |>.append hw5).append hw6
  have kept : Preserved e.state s6 :=
    (((k1.trans k2).trans k3).trans k4 |>.trans k5).trans k6
  exact ⟨⟨s6, afterCount, wc, ws, walked, hp6, hc2, kept, r50, r61, r62, hf, hr, hw⟩⟩

end Lantern.Proofs.ARM64.lantern_metrics_observe
