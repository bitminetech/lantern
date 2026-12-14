import LanternProofs.ARM64.lantern_metrics_observe.Scan

namespace Lantern.Proofs.ARM64.lantern_metrics_observe

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

private theorem oldBucket {e : Env} {m : RMemory} {a : Args} (s : Started e m a)
    (p : Lantern.Reference.Address) (hp : Within (bucketAddress a (chosen m a)) 8 p) :
    s.state.mem.read8 p = m p := by
  have hr : a.histogram + 8 + 8 ≤ bucketAddress a (chosen m a) := by
    unfold bucketAddress bucketOffset
    omega
  have hc : ¬Within a.histogram 8 p :=
    fun h => disjoint (Or.inl (by omega)) h hp
  have hs : ¬Within (a.histogram + 8) 8 p :=
    fun h => disjoint (Or.inl hr) h hp
  exact (s.sumWrite.outside p hs).trans (s.countWrite.outside p hc)

private theorem wireRead (mem : Arm64.Memory) (m : RMemory) (p : Nat)
    (hf : Fits p 8) (ho : ∀ q, Within p 8 q → mem.read8 q = m q) :
    mem.read64 (addr p) = (decode m p).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem mem.read8 (fun _ => rfl), show (decode m p).toBitVec.toNat = u64At m p from decode_nat m p]
  unfold u64At
  apply readLE_same
  intro i hi
  exact ho _ (byte_within hf hi)

private theorem bucketEA (a : Args) (i : Nat) :
    addr (a.histogram + 16) + (addr i <<< 3) = addr (bucketAddress a i) := by
  rw [addrShift, addrPlus]
  unfold bucketAddress bucketOffset
  congr 1
  omega

private theorem loadIndexedKnown (p : Program) (s : State) (m : Arm64.Memory) (a v : BitVec 64)
    (hm : s.mem = m) (ha : val s 9 + (val s 13 <<< 3) = a)
    (hr : m.canRead a 8 = true) (hv : m.read64 a = v) :
    p.evalInst bucketLoad s = (put s 10 v).advancePC := by
  rw [indexedLoadStep p s (by rw [hm, ha]; exact hr), hm, ha, hv]

private theorem storeIndexedKnown (p : Program) (s : State) (m : Arm64.Memory) (a v : BitVec 64)
    (hm : s.mem = m) (ha : val s 9 + (val s 13 <<< 3) = a)
    (hr : m.canWrite a 8 = true) (hv : val s 10 = v) :
    p.evalInst bucketStore s = (s.setMem (m.write64 a v)).advancePC := by
  rw [indexedStoreStep p s (by rw [hm, ha]; exact hr), hm, ha, hv]

private theorem nextWordStep (p : Program) (s : State) (w : UInt64)
    (hw : val s 10 = w.toBitVec) :
    p.evalInst (addImm 10 10 1) s = (put s 10 (wrapAdd w 1).toBitVec).advancePC := by
  rw [addImmStep p s 10 10 1, hw, bitsAdd]
  rfl

private theorem returnedAfterClose (e : Env) (s : State) (h : Preserved e.state s) :
    Returned e (s.setPC (val s 30)) := by
  refine ⟨?_, h.sp, ?_, ?_⟩
  · change val s 30 = val e.state 30
    exact h.regs 30 (by decide) (by decide)
  · intro j hj hk
    change val s j = val e.state j
    exact h.regs j (by omega) (by omega)
  · change val s 18 = val e.state 18
    exact h.regs 18 (by decide) (by decide)

structure Finished (e : Env) (m : RMemory) (a : Args) (s : State) where
  state : State
  walked : DWalk e.prog e.mkEvent 0 s state (finishTrace e m a)
  bucketWrite : WordWrite s.mem.read8 state.mem.read8 (bucketAddress a (chosen m a))
    (wrapAdd (decode m (bucketAddress a (chosen m a))) 1)
  abi : Returned e state ∧ floatingState state = floatingState e.state
  status : (val state 0).toNat = 0
  frame : ∀ q, ¬MetricsObserve.writable m a q → state.mem.read8 q = m q

theorem finish (e : Env) (m : RMemory) (a : Args) (he : Entry m a) (ha : admitted e m a)
    {r : Relocated} (hm : Match e a r) (start : Started e m a) {s : State}
    (hpc : s.pc = e.base + addr 92) (hpres : Preserved e.state s) (hmem : s.mem = start.state.mem)
    (hreg : val s 0 = addr a.histogram) (hidx : val s 13 = addr (chosen m a)) :
    Nonempty (Finished e m a s) := by
  let i := chosen m a
  let p := bucketAddress a i
  let nextWord := wrapAdd (decode m p) 1
  have hfitOff : bucketOffset i + 8 ≤ histogramBytes := bucket_fits (bucket_lt a.boundSet (sample m a))
  have hp : Fits p 8 :=
    windowFits he.histogramFits (show p + 8 ≤ a.histogram + histogramBytes from by
      change a.histogram + bucketOffset i + 8 ≤ _
      omega)
  have whitelist : ∀ q, Within p 8 q → MetricsObserve.writable m a q :=
    fun _ hq => partialWrite hfitOff hq
  have old : s.mem.read64 (addr p) = (decode m p).toBitVec := by
    apply wireRead _ _ _ hp
    intro q hq
    rw [hmem]
    exact oldBucket start q hq
  have rp : s.mem.canRead (addr p) 8 = true := by
    rw [hmem]
    exact readWithPerm hp fun q hq => start.readPerm q (Or.inl (whitelist q hq))
  have wp : s.mem.canWrite (addr p) 8 = true := by
    rw [hmem]
    apply canWrite8_of_canWrite1
    intro j hj
    rw [addrPlus]
    exact start.writePerm _ (whitelist _ (byte_within hp hj))
  let s1 := (put s 9 (addr (a.histogram + 16))).advancePC
  let s2 := (put s1 10 (decode m p).toBitVec).advancePC
  let s3 := (put s2 10 nextWord.toBitVec).advancePC
  let newMem := s.mem.write64 (addr p) nextWord.toBitVec
  let s4 := (s3.setMem newMem).advancePC
  let s5 := (put s4 0 0).advancePC
  let final := s5.setPC (val s5 30)
  have pc1 : s1.pc = e.base + addr 96 := addPC hpc
  have pc2 : s2.pc = e.base + addr 100 := addPC pc1
  have pc3 : s3.pc = e.base + addr 104 := addPC pc2
  have pc4 : s4.pc = e.base + addr 108 := addPC pc3
  have pc5 : s5.pc = e.base + addr 112 := addPC pc4
  have h1 : e.prog.evalInst (addImm 9 0 16) s = s1 := by
    rw [addImmStep, hreg]
    change (put s 9 (addr a.histogram + addr 16)).advancePC = _
    rw [addrPlus]
  have hb1 : val s1 9 = addr (a.histogram + 16) := afterPutSame s 9 (by decide) _
  have hi1 : val s1 13 = addr i :=
    (afterPutOther s 9 13 (by decide) (by decide) (by decide) _).trans hidx
  have ea1 : val s1 9 + (val s1 13 <<< 3) = addr p := by
    rw [hb1, hi1]
    exact bucketEA a i
  have h2 : e.prog.evalInst bucketLoad s1 = s2 :=
    loadIndexedKnown e.prog s1 s.mem (addr p) (decode m p).toBitVec rfl ea1 rp old
  have h3 : e.prog.evalInst (addImm 10 10 1) s2 = s3 :=
    nextWordStep e.prog s2 (decode m p) (afterPutSame s1 10 (by decide) _)
  have hb2 : val s2 9 = addr (a.histogram + 16) :=
    (afterPutOther s1 10 9 (by decide) (by decide) (by decide) _).trans hb1
  have hb3 : val s3 9 = addr (a.histogram + 16) :=
    (afterPutOther s2 10 9 (by decide) (by decide) (by decide) _).trans hb2
  have hi2 : val s2 13 = addr i :=
    (afterPutOther s1 10 13 (by decide) (by decide) (by decide) _).trans hi1
  have hi3 : val s3 13 = addr i :=
    (afterPutOther s2 10 13 (by decide) (by decide) (by decide) _).trans hi2
  have ea3 : val s3 9 + (val s3 13 <<< 3) = addr p := by
    rw [hb3, hi3]
    exact bucketEA a i
  have h4 : e.prog.evalInst bucketStore s3 = s4 :=
    storeIndexedKnown e.prog s3 s.mem (addr p) nextWord.toBitVec rfl ea3 wp (afterPutSame s2 10 (by decide) _)
  have h5 : e.prog.evalInst (clear 0) s4 = s5 := clearStep _ _ _
  have raw2 : dataAccesses bucketLoad s1 = [read (addr p)] := by
    change [read (evalAddrMode s1 bucketMode).1] = _
    rw [indexedEA, ea1]
  have raw4 : dataAccesses bucketStore s3 = [write (addr p)] := by
    change [write (evalAddrMode s3 bucketMode).1] = _
    rw [indexedEA, ea3]
  have hc : e.prog.CodeLoaded s.mem := hmem.symm ▸ start.code
  have hc' : e.prog.CodeLoaded s4.mem := loadedAfterWrite hm ha hc hp whitelist _
  have hlive := hpres.status.trans ha.2.running
  have hsp := hpres.sp
  have w1 := Prefix.one (s := s) (t := s1) hm ⟨23, by decide⟩ [] hc hpc hsp hlive rfl rfl h1 rfl
  have w2 := Prefix.one (s := s1) (t := s2) hm ⟨24, by decide⟩ [read (addr p)] hc pc1 hsp hlive rfl rfl h2 raw2
  have w3 := Prefix.one (s := s2) (t := s3) hm ⟨25, by decide⟩ [] hc pc2 hsp hlive rfl rfl h3 rfl
  have w4 := Prefix.one (s := s3) (t := s4) hm ⟨26, by decide⟩ [write (addr p)] hc pc3 hsp hlive rfl rfl h4 raw4
  have w5 := Prefix.one (s := s4) (t := s5) hm ⟨27, by decide⟩ [] hc' pc4 hsp hlive rfl rfl h5 rfl
  have w6 : DWalk e.prog e.mkEvent 0 s5 final [event e 112] := close (s := s5) hm hc' pc5 hsp hlive
  have k1 : Preserved s s1 := keepPut _ 9 (by decide) _
  have k2 : Preserved s1 s2 := keepPut _ 10 (by decide) _
  have k3 : Preserved s2 s3 := keepPut _ 10 (by decide) _
  have k4 : Preserved s3 s4 := keepMem _ _
  have k5 : Preserved s4 s5 := keepPut _ 0 (by decide) _
  have k6 : Preserved s5 final := keepPC _ _
  have beforeReturn : Preserved e.state s5 :=
    ((((hpres.trans k1).trans k2).trans k3).trans k4).trans k5
  have k : Preserved e.state final := beforeReturn.trans k6
  have w : DWalk e.prog e.mkEvent 0 s final (finishTrace e m a) :=
    ((((w1.append w2).append w3).append w4).append w5).extend w6
  have wr : WordWrite s.mem.read8 final.mem.read8 p nextWord := writeWord _ _ _ hp
  have habi : Returned e final := returnedAfterClose e s5 beforeReturn
  have hz : (val final 0).toNat = 0 :=
    congrArg BitVec.toNat (afterPutSame s4 0 (by decide) (0 : BitVec 64))
  refine ⟨⟨final, w, wr, ⟨habi, k.floating⟩, hz, ?_⟩⟩
  intro q hq
  exact (wr.outside q (fun hw => hq (whitelist q hw))).trans
    ((congrArg (fun mem : Arm64.Memory => mem.read8 q) hmem).trans (start.frame q hq))

end Lantern.Proofs.ARM64.lantern_metrics_observe
