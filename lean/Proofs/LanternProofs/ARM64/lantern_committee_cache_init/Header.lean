import LanternProofs.ARM64.lantern_committee_cache_init.Loop

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r BytesRelation spFrame liftStep)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def headerEvents (e : Env) (a : Args) : List Event :=
  [⟨e.base + 60, spFrame e.state, [⟨true, addr (a.cache + 8), 8⟩], none⟩,
   ⟨e.base + 64, spFrame e.state, [⟨true, addr (a.cache + 16), 8⟩], none⟩,
   ⟨e.base + 68, spFrame e.state, [], none⟩,
   ⟨e.base + 72, spFrame e.state, [], none⟩,
   ⟨e.base + 76, spFrame e.state, [], none⟩,
   ⟨e.base + 80, spFrame e.state, [], none⟩]

def headerMem (mem : Arm64.Memory) (a : Args) (n : Nat) : Arm64.Memory :=
  (mem.write64 (addr (a.cache + 8)) (addr n)).write64 (addr (a.cache + 16)) 0

structure Header (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) where
  out : State
  kept : Preserved s out
  mem : out.mem = headerMem s.mem a (count m a)
  relation : BytesRelation s.mem out.mem (writable m a)
  code : e.prog.CodeLoaded out.mem
  position : out.readReg64 (r 12) = addr (cursor a (count m a) 0)
  distance : out.readReg64 (r 10) = addr (stride (count m a))
  remaining : out.readReg64 (r 11) = 4
  pc : out.pc = e.base + addr 84
  walk : ∀ {final : State} {evs : List Event}, DWalk e.prog e.mkEvent 0 out final evs →
    DWalk e.prog e.mkEvent 0 s final (headerEvents e a ++ evs)

theorem replayHeader (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (he : entry m a) (ha : admitted e m a) (hcap : required m a ≤ a.extent) (hpc : s.pc = e.base + addr 60)
    (hl : e.prog.CodeLoaded s.mem)
    (hrel : BytesRelation e.state.mem s.mem (fun p => stack e p ∨ writable m a p))
    (hr : s.status = .Running) (hsp : s.sp = spFrame e.state)
    (hb : s.readReg64 (r 1) = addr a.cache) (hn : s.readReg64 (r 9) = addr (count m a))
    (hfit : count m a < 2 ^ 64) :
    Nonempty (Header e m a s) := by
  let n := count m a
  let p := a.cache + 8
  let q := a.cache + 16
  have hp := writeRange m a hcap (p, n) (by simp [p, n, writes])
  have hq := writeRange m a hcap (q, 0) (by simp [q, writes])
  obtain ⟨hpf, hpw⟩ := writableFit m a he (by unfold p; omega) hp.2.1
  obtain ⟨hqf, hqw⟩ := writableFit m a he (by unfold q; omega) hq.2.1
  have ha0 : s.readReg64 (r 1) + (8 : BitVec 64) = addr p := by
    rw [hb]
    exact (BitVec.ofNat_add _ _).symm
  have hWr0 := storeReady e m a s p ha hpf hpw hrel
  obtain ⟨lc1, rel1⟩ := association e m a s ha hl p hpf hpw (addr n)
  obtain ⟨s1, hs1⟩ : ∃ t, t = (s.setMem (s.mem.write64 (addr p) (addr n))).advancePC := ⟨_, rfl⟩
  have k1 : Preserved s s1 := by rw [hs1]; exact preserveMem _ _
  have h1m : s1.mem = s.mem.write64 (addr p) (addr n) := by rw [hs1] <;> rfl
  have hm1 : BytesRelation s.mem s1.mem (writable m a) := by rwa [h1m]
  have hl1 : e.prog.CodeLoaded s1.mem := by rwa [h1m]
  have hb1 : s1.readReg64 (r 1) = addr a.cache := by rw [hs1]; exact hb
  have hn1 : s1.readReg64 (r 9) = addr n := by rw [hs1]; exact hn
  have hp1 : s1.pc = e.base + addr 64 := by rw [hs1]; exact pcAdvance hpc
  have ha1 : s1.readReg64 (r 1) + (16 : BitVec 64) = addr q := by
    rw [hb1]
    exact (BitVec.ofNat_add _ _).symm
  have hWr1 := storeReady e m a s1 q ha hqf hqw (hrel.trans (hm1.mono (fun _ hp => Or.inr hp)))
  obtain ⟨lc2, rel2⟩ := association e m a s1 ha hl1 q hqf hqw 0
  obtain ⟨s2, hs2⟩ : ∃ t, t = (s1.setMem (s1.mem.write64 (addr q) 0)).advancePC := ⟨_, rfl⟩
  have k2 : Preserved s1 s2 := by rw [hs2]; exact preserveMem _ _
  have h2m : s2.mem = s1.mem.write64 (addr q) 0 := by rw [hs2] <;> rfl
  have hm2 : BytesRelation s1.mem s2.mem (writable m a) := by rwa [h2m]
  have hl2 : e.prog.CodeLoaded s2.mem := by rwa [h2m]
  have hb2 : s2.readReg64 (r 1) = addr a.cache := by rw [hs2]; exact hb1
  have hn2 : s2.readReg64 (r 9) = addr n := by rw [hs2]; exact hn1
  have hp2 : s2.pc = e.base + addr 68 := by rw [hs2]; exact pcAdvance hp1
  let scaled := addr n <<< (3 : Nat)
  obtain ⟨s3, hs3⟩ : ∃ t, t = (s2.writeReg64 (r 10) scaled).advancePC := ⟨_, rfl⟩
  have k3 : Preserved s2 s3 := by rw [hs3]; exact preserveWrite s2 10 (by decide) scaled
  have h3m : s3.mem = s2.mem := by rw [hs3] <;> rfl
  have hl3 : e.prog.CodeLoaded s3.mem := by rwa [h3m]
  have hb3 : s3.readReg64 (r 1) = addr a.cache := by
    rw [hs3, readAfterWriteDiff _ 10#5 1#5 _ (by decide)]
    exact hb2
  have h10 : s3.readReg64 (r 10) = scaled := by
    rw [hs3]
    exact readAfterWriteSame s2 10#5 (by decide) scaled
  have hp3 : s3.pc = e.base + addr 72 := by rw [hs3]; exact pcAdvance hp2
  let dist := addr (stride n)
  obtain ⟨s4, hs4⟩ : ∃ t, t = (s3.writeReg64 (r 10) dist).advancePC := ⟨_, rfl⟩
  have k4 : Preserved s3 s4 := by rw [hs4]; exact preserveWrite s3 10 (by decide) dist
  have h4m : s4.mem = s3.mem := by rw [hs4] <;> rfl
  have hl4 : e.prog.CodeLoaded s4.mem := by rwa [h4m]
  have hb4 : s4.readReg64 (r 1) = addr a.cache := by
    rw [hs4, readAfterWriteDiff _ 10#5 1#5 _ (by decide)]
    exact hb3
  have hd4 : s4.readReg64 (r 10) = dist := by
    rw [hs4]
    exact readAfterWriteSame s3 10#5 (by decide) dist
  have hp4 : s4.pc = e.base + addr 76 := by rw [hs4]; exact pcAdvance hp3
  let pos := addr (cursor a n 0)
  let s5 := (s4.writeReg64 (r 12) pos).advancePC
  let s6 := (s5.writeReg64 (r 11) 4).advancePC
  have k5 : Preserved s4 s5 := preserveWrite s4 12 (by decide) pos
  have k6 : Preserved s5 s6 := preserveWrite s5 11 (by decide) 4
  have hp5 : s5.pc = e.base + addr 80 := pcAdvance hp4
  have hp6 : s6.pc = e.base + addr 84 := pcAdvance hp5
  have t01 : e.prog.evalInst storeCount s = s1 := by
    rw [evalStore _ _ 1 _ 8 (by decide) (by rwa [ha0]), ha0, hn, hs1]
  have t12 : e.prog.evalInst storeNext s1 = s2 := by
    rw [evalStore _ _ 1 _ 16 (by decide) (by rwa [ha1]), ha1, hs2]
    rfl
  have t23 : e.prog.evalInst scaleCount s2 = s3 := by rw [evalScaleCount, hn2, hs3]
  have t34 : e.prog.evalInst entryStride s3 = s4 := by
    rw [evalEntryStride, h10, hs4]
    have hs : scaled + (152 : BitVec 64) = dist := by
      unfold scaled dist
      rw [wordShift _ _ hfit]
      change addr (8 * n) + addr 152 = addr (stride n)
      rw [← BitVec.ofNat_add, stride_eq, Nat.add_comm]
    rw [hs]
  have t45 : e.prog.evalInst entryCursor s4 = s5 := by
    rw [evalEntryCursor, hb4]
    change (s4.writeReg64 (r 12) (addr a.cache + addr 24)).advancePC = _
    have hzero : cursor a n 0 = a.cache + 24 := by simp [cursor, validOffset, CommitteeCacheSize.cacheHeader]
    change _ = (s4.writeReg64 (r 12) (addr (cursor a n 0))).advancePC
    rw [← BitVec.ofNat_add, hzero]
  have t56 : e.prog.evalInst entryCount s5 = s6 := rfl
  have k02 := k1.trans k2
  have k03 := k02.trans k3
  have k04 := k03.trans k4
  have k05 := k04.trans k5
  have hmem : s6.mem = headerMem s.mem a n := by
    change s4.mem = _
    rw [h4m, h3m, h2m, h1m]
    rfl
  have hrel6 : BytesRelation s.mem s6.mem (writable m a) := by
    change BytesRelation s.mem s4.mem _
    rw [h4m, h3m]
    exact hm1.trans hm2
  refine ⟨⟨s6, k05.trans k6, hmem, hrel6, hl4, ?_, ?_, ?_, hp6, ?_⟩⟩
  · have h := readAfterWriteSame s4 12#5 (by decide) pos
    exact (readAfterWriteDiff s5 11#5 12#5 4 (by decide)).trans h
  · exact (readAfterWriteDiff s5 11#5 10#5 4 (by decide)).trans
      ((readAfterWriteDiff s4 12#5 10#5 pos (by decide)).trans hd4)
  · exact readAfterWriteSame s5 11#5 (by decide) 4
  · intro final evs htail
    have f0 := fetch ha.1 hl ⟨15, by decide⟩ hpc rfl
    have f1 := fetch ha.1 hl1 ⟨16, by decide⟩ hp1 rfl
    have f2 := fetch ha.1 hl2 ⟨17, by decide⟩ hp2 rfl
    have f3 := fetch ha.1 hl3 ⟨18, by decide⟩ hp3 rfl
    have f4 := fetch ha.1 hl4 ⟨19, by decide⟩ hp4 rfl
    have f5 := fetch ha.1 (show e.prog.CodeLoaded s5.mem from hl4) ⟨20, by decide⟩ hp5 rfl
    have e0 := storeEvent ha.1 hpc hsp (r 9) 1 8 (addr p) ha0
    have e1 := storeEvent ha.1 hp1 (k1.sp.trans hsp) .xzr 1 16 (addr q) ha1
    have e2 := noDataEvent ha.1 hp2 (k02.sp.trans hsp) (show dataAccesses scaleCount s2 = [] from rfl)
    have e3 := noDataEvent ha.1 hp3 (k03.sp.trans hsp) (show dataAccesses entryStride s3 = [] from rfl)
    have e4 := noDataEvent ha.1 hp4 (k04.sp.trans hsp) (show dataAccesses entryCursor s4 = [] from rfl)
    have e5 := noDataEvent ha.1 hp5 (k05.sp.trans hsp) (show dataAccesses entryCount s5 = [] from rfl)
    have w5 := liftStep t56 (k05.running.trans hr) f5 rfl rfl htail
    have w4 := liftStep t45 (k04.running.trans hr) f4 rfl rfl w5
    have w3 := liftStep t34 (k03.running.trans hr) f3 rfl rfl w4
    have w2 := liftStep t23 (k02.running.trans hr) f2 rfl rfl w3
    have w1 := liftStep t12 (k1.running.trans hr) f1 rfl rfl w2
    have w0 := liftStep t01 hr f0 rfl rfl w1
    rw [e0, e1, e2, e3, e4, e5] at w0
    exact w0

end Lantern.Proofs.ARM64.lantern_committee_cache_init
