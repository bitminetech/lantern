import LanternProofs.ARM64.lantern_committee_cache_init.Prefix
import LanternProofs.ARM64.lantern_committee_cache_init.Ops

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open lantern_committee_cache_size (r mkEvent spFrame frameMem frameWrite wordAddr BytesRelation
  canRead_of_perm_mono setFailure setSuccess liftStep)

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

structure Preserved (s t : State) : Prop where
  sp : t.sp = s.sp
  running : t.status = s.status
  vectors : t.vregs = s.vregs
  fpStatus : t.fpsr = s.fpsr
  regs : ∀ k, ((18 ≤ k ∧ k ≤ 28)) → t.readReg64 (r k) = s.readReg64 (r k)

theorem Preserved.trans {s t u : State} (h₁ : Preserved s t) (h₂ : Preserved t u) :
    Preserved s u :=
  ⟨h₂.sp.trans h₁.sp, h₂.running.trans h₁.running, h₂.vectors.trans h₁.vectors,
   h₂.fpStatus.trans h₁.fpStatus, fun k hk => (h₂.regs k hk).trans (h₁.regs k hk)⟩

theorem preserveWrite (s : State) (q : Nat) (hq : q ≤ 12) (v : BitVec 64) :
    Preserved s (s.writeReg64 (r q) v).advancePC := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro k hk
  apply readAfterWriteDiff
  intro h
  have hh := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at hh
  omega

theorem preservePC (s : State) (pc : BitVec 64) : Preserved s (s.setPC pc) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem preserveMem (s : State) (mem : Arm64.Memory) : Preserved s (s.setMem mem).advancePC :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem preserveFlags (s : State) (ps : PState) : Preserved s (s.setPState ps).advancePC :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem noDataEvent {e : Env} {p : Preset} {f : Fork} (hm : Match e p f) {s : State}
    {i : Instr} {k : Nat} {sp : BitVec 64} (hp : s.pc = e.base + addr k) (hsp : s.sp = sp)
    (hd : dataAccesses i s = []) :
    e.mkEvent i s = ⟨e.base + addr k, sp, [], none⟩ := by
  rw [hm.2.2.2.2]
  simp only [mkEvent, hp, hsp, hd]

def capacityEvents (e : Env) (a : Args) : List Event :=
  [⟨e.base + 40, spFrame e.state, [], none⟩,
   ⟨e.base + 44, spFrame e.state, [⟨false, addr a.cache, 8⟩], none⟩,
   ⟨e.base + 48, spFrame e.state, [], none⟩,
   ⟨e.base + 52, spFrame e.state, [], none⟩,
   ⟨e.base + 56, spFrame e.state, [], none⟩]

structure CapacityReplay (e : Env) (m : Lantern.Reference.Memory) (a : Args) (entryState : State) where
  out : State
  mem : out.mem = entryState.mem
  kept : Preserved entryState out
  cache : out.readReg64 (r 1) = addr a.cache
  validators : out.readReg64 (r 9) = addr (count m a)
  small : out.readReg64 (r 0) = 1
  pc : out.pc = e.base + addr (if required m a ≤ a.extent then 60 else 104)
  walk : ∀ {final : State} {evs : List Event},
    DWalk e.prog e.mkEvent 0 out final evs →
    DWalk e.prog e.mkEvent 0 entryState final (capacityEvents e a ++ evs)

theorem replayCapacity (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) (hfit : ok m a) (pref : Prefix e m a) :
    Nonempty (CapacityReplay e m a pref.s.advancePC) := by
  obtain ⟨hm, hv⟩ := ha
  let s0 := pref.s.advancePC
  let n := count m a
  let v := addr (required m a)
  let ext := addr a.extent
  have hf : Fits a.cache 8 := by
    have hh := he.2.2.2.1
    have hy := he.2.2.2.2.1
    unfold Fits at *
    omega
  have hb : (addr a.cache).toNat = a.cache := by
    unfold Fits at hf
    exact Nat.mod_eq_of_lt (by omega)
  have F := frameWrite hv.stackBytes hv.stackRoom
  have hcode0 : e.prog.CodeLoaded s0.mem := by
    change e.prog.CodeLoaded pref.s.mem
    rw [pref.mem]
    exact loadAfterWrite F hm hv.placed (fun q hq => (hv.stackApart q hq).1) hv.loaded
  have hrd : (frameMem e.state).canRead (addr a.cache) 8 = true :=
    canRead_of_perm_mono F.perm F.lazy _ _
      (canRead8_of_canRead1 e.state.mem (addr a.cache)
        (fun i hi => hv.readPerm _ (Or.inr (wordAddr hf hi))))
  have hex : (frameMem e.state).read64 (addr a.cache) = ext := by
    rw [F.read64 (by rwa [hb]) (fun q hq hs => (hv.stackApart q hs).2.1 (Or.inr (by rwa [hb] at hq)))]
    have hn := read64_toNat_eq_u64At e.state.mem m hv.memory a.cache
    rw [he.2.2.2.2.2.2] at hn
    change _ = addr a.extent
    rw [← hn]
    simp
  have hvNat : v.toNat = required m a :=
    Nat.mod_eq_of_lt ((CommitteeCacheSize.fits_iff _ _).2 hfit)
  have hExtNat : ext.toNat = a.extent := by
    have hfit' : a.extent < 2 ^ 64 := by
      rw [← he.2.2.2.2.2.2]
      rw [← read64_toNat_eq_u64At e.state.mem m hv.memory a.cache]
      exact (e.state.mem.read64 (addr a.cache)).isLt
    exact Nat.mod_eq_of_lt hfit'
  have hs0 : s0.status = .Running := pref.running
  have hsp0 : s0.sp = spFrame e.state := pref.sp
  have hp0 : s0.pc = e.base + addr 40 := pcAdvance pref.pc
  obtain ⟨s1, hs1⟩ : ∃ s, s = (s0.writeReg64 (r 11) v).advancePC := ⟨_, rfl⟩
  have h1 : Preserved s0 s1 := by rw [hs1]; exact preserveWrite s0 11 (by decide) v
  have hm1 : s1.mem = frameMem e.state := by rw [hs1]; exact pref.mem
  have hp1 : s1.pc = e.base + addr 44 := by rw [hs1]; exact pcAdvance hp0
  have hc1 : s1.readReg64 (r 1) = addr a.cache := by
    rw [hs1, readAfterWriteDiff _ 11#5 1#5 _ (by decide)]
    exact pref.writeArg
  have hn1 : s1.readReg64 (r 9) = addr n := by
    rw [hs1, readAfterWriteDiff _ 11#5 9#5 _ (by decide)]
    exact pref.countWord
  have hv1 : s1.readReg64 (r 11) = v := by
    rw [hs1]
    exact readAfterWriteSame s0 11#5 (by decide) v
  obtain ⟨s2, hs2⟩ : ∃ s, s = (s1.writeReg64 (r 12) ext).advancePC := ⟨_, rfl⟩
  have h2 : Preserved s1 s2 := by rw [hs2]; exact preserveWrite s1 12 (by decide) ext
  have hp2 : s2.pc = e.base + addr 48 := by rw [hs2]; exact pcAdvance hp1
  have hv2 : s2.readReg64 (r 11) = v := by
    rw [hs2, readAfterWriteDiff _ 12#5 11#5 _ (by decide)]
    exact hv1
  have he2 : s2.readReg64 (r 12) = ext := by
    rw [hs2]
    exact readAfterWriteSame s1 12#5 (by decide) ext
  obtain ⟨s3, hs3⟩ : ∃ s, s = (s2.writeReg64 (r 0) 1).advancePC := ⟨_, rfl⟩
  have h3 : Preserved s2 s3 := by rw [hs3]; exact preserveWrite s2 0 (by decide) 1
  have hp3 : s3.pc = e.base + addr 52 := by rw [hs3]; exact pcAdvance hp2
  have hv3 : s3.readReg64 (r 11) = v := by
    rw [hs3, readAfterWriteDiff _ 0#5 11#5 _ (by decide)]
    exact hv2
  have he3 : s3.readReg64 (r 12) = ext := by
    rw [hs3, readAfterWriteDiff _ 0#5 12#5 _ (by decide)]
    exact he2
  let flags := (AddWithCarry64 ext (~~~v) true).2
  let s4 := (s3.setPState flags).advancePC
  let dest := if required m a ≤ a.extent then 60 else 104
  let s5 := s4.setPC (e.base + addr dest)
  have hp4 : s4.pc = e.base + addr 56 := pcAdvance hp3
  have t01 : e.prog.evalInst computeSize s0 = s1 := by
    rw [evalComputeSize, hs1]
    have hbase : s0.readReg64 (r 10) = addr (CommitteeCacheSize.baseBytes a.preset) := pref.baseWord
    have hn : s0.readReg64 (r 9) = addr n := pref.countWord
    rw [hbase, hn, wordShift n 5 pref.countFits, ← BitVec.ofNat_add]
    unfold v required
    rw [CommitteeCacheSize.byteSize_eq, Nat.add_comm]
  have t12 : e.prog.evalInst loadExtent s1 = s2 := by
    rw [evalLoadExtent _ _ (by rwa [hm1, hc1]), hc1, hm1, hex, hs2]
  have t23 : e.prog.evalInst setSmall s2 = s3 := hs3.symm
  have t34 : e.prog.evalInst compareExtent s3 = s4 := by
    rw [evalCompareExtent, he3, hv3]
  have t45 : e.prog.evalInst capacityBranch s4 = s5 := by
    change (if ConditionHolds .CC flags then s4.setPC (s4.pc + 48) else s4.advancePC) = _
    rw [below, hExtNat, hvNat]
    dsimp only [s5, dest]
    by_cases hc : required m a ≤ a.extent
    · have hnc : ¬ a.extent < required m a := by omega
      simp [hc, hnc, State.advancePC, hp4, BitVec.add_assoc]
      try rfl
    · have hnc : a.extent < required m a := by omega
      simp [hc, hnc, hp4, BitVec.add_assoc]
      try rfl
  have hm2 : s2.mem = s0.mem := by
    rw [hs2]
    change s1.mem = s0.mem
    exact hm1.trans pref.mem.symm
  have hm3 : s3.mem = s0.mem := by rw [hs3]; exact hm2
  have h13 := h2.trans h3
  have h03 := h1.trans h13
  have h34 := preserveFlags s3 flags
  have h04 := h03.trans h34
  have h14 (q : BitVec 5) (h12 : q ≠ 12#5) (h0 : q ≠ 0#5) :
      s4.readReg64 (.gpr q) = s1.readReg64 (.gpr q) := by
    simp only [s4, readAdvance, readFlags, hs3, hs2, readAfterWriteDiff _ _ _ _ h0,
      readAfterWriteDiff _ _ _ _ h12]
  refine ⟨⟨s5, hm3, h04.trans (preservePC _ _), ?_, ?_, ?_, rfl, ?_⟩⟩
  · exact (h14 1#5 (by decide) (by decide)).trans hc1
  · exact (h14 9#5 (by decide) (by decide)).trans hn1
  · change s4.readReg64 (r 0) = _
    rw [readAdvance, readFlags, hs3]
    exact readAfterWriteSame s2 0#5 (by decide) 1
  · intro final evs hw
    have hCode1 : e.prog.CodeLoaded s1.mem := by rwa [hm1, ← pref.mem]
    have hc2 : e.prog.CodeLoaded s2.mem := by rwa [hm2]
    have hc3 : e.prog.CodeLoaded s3.mem := by rwa [hm3]
    have f0 := fetch hm hcode0 ⟨10, by decide⟩ hp0 rfl
    have f1 := fetch hm hCode1 ⟨11, by decide⟩ hp1 rfl
    have f2 := fetch hm hc2 ⟨12, by decide⟩ hp2 rfl
    have f3 := fetch hm hc3 ⟨13, by decide⟩ hp3 rfl
    have f4 := fetch hm (show e.prog.CodeLoaded s4.mem from hc3) ⟨14, by decide⟩ hp4 rfl
    have e0 := noDataEvent hm hp0 hsp0 (show dataAccesses computeSize s0 = [] from rfl)
    have e1 : e.mkEvent loadExtent s1 = (capacityEvents e a)[1]'(by simp [capacityEvents]) := by
      rw [hm.2.2.2.2]
      simp [mkEvent, capacityEvents, hp1, h1.sp.trans hsp0, dataAccesses, evalAddrMode, hc1]
    have e2 := noDataEvent hm hp2 ((h1.trans h2).sp.trans hsp0) (show dataAccesses setSmall s2 = [] from rfl)
    have e3 := noDataEvent hm hp3 (h03.sp.trans hsp0) (show dataAccesses compareExtent s3 = [] from rfl)
    have e4 := noDataEvent hm hp4 (h04.sp.trans hsp0) (show dataAccesses capacityBranch s4 = [] from rfl)
    have w4 := liftStep t45 (h04.running.trans hs0) f4 rfl rfl hw
    have w3 := liftStep t34 (h03.running.trans hs0) f3 rfl rfl w4
    have w2 := liftStep t23 ((h1.trans h2).running.trans hs0) f2 rfl rfl w3
    have w1 := liftStep t12 (h1.running.trans hs0) f1 rfl rfl w2
    have w0 := liftStep t01 hs0 f0 rfl rfl w1
    rw [e0, e1, e2, e3, e4] at w0
    exact w0

end Lantern.Proofs.ARM64.lantern_committee_cache_init
