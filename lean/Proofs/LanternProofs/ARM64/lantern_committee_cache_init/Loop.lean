import LanternProofs.ARM64.lantern_committee_cache_init.Writes

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r BytesRelation spFrame liftStep)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def cursor (a : Args) (n i : Nat) : Nat := a.cache + validOffset n i

def markerEvents (e : Env) (a : Args) (n i : Nat) : List Event :=
  [⟨e.base + 84, spFrame e.state, [⟨true, addr (cursor a n i), 8⟩], none⟩,
   ⟨e.base + 88, spFrame e.state, [], none⟩,
   ⟨e.base + 92, spFrame e.state, [], none⟩,
   ⟨e.base + 96, spFrame e.state, [], none⟩]

structure Iteration (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat) where
  out : State
  kept : Preserved s out
  mem : out.mem = s.mem.write64 (addr (cursor a (count m a) i)) 0
  relation : BytesRelation s.mem out.mem (writable m a)
  code : e.prog.CodeLoaded out.mem
  position : out.readReg64 (r 12) = addr (cursor a (count m a) (i + 1))
  distance : out.readReg64 (r 10) = addr (stride (count m a))
  remaining : out.readReg64 (r 11) = addr (4 - (i + 1))
  pc : out.pc = e.base + addr (if i + 1 < 4 then 84 else 100)
  walk : ∀ {final : State} {evs : List Event},
    DWalk e.prog e.mkEvent 0 out final evs →
    DWalk e.prog e.mkEvent 0 s final (markerEvents e a (count m a) i ++ evs)

theorem replayMarker (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat)
    (he : entry m a) (ha : admitted e m a) (hcap : required m a ≤ a.extent) (hi : i < 4)
    (hl : e.prog.CodeLoaded s.mem)
    (hrel : BytesRelation e.state.mem s.mem (fun p => stack e p ∨ writable m a p))
    (hr : s.status = .Running) (hsp : s.sp = spFrame e.state)
    (hp : s.pc = e.base + addr 84) (hc : s.readReg64 (r 12) = addr (cursor a (count m a) i))
    (hd : s.readReg64 (r 10) = addr (stride (count m a)))
    (hn : s.readReg64 (r 11) = addr (4 - i)) :
    Nonempty (Iteration e m a s i) := by
  let n := count m a
  let p := cursor a n i
  have hwrite : (p, 0) ∈ writes a n := by
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  have hpos := writeRange m a hcap (p, 0) hwrite
  obtain ⟨hf, hw⟩ := writableFit m a he (by dsimp only at hpos; omega) hpos.2.1
  have hc0 : s.readReg64 (r 12) + 0 = addr p := by
    rw [hc]
    exact BitVec.add_zero _
  have hv : s.mem.canWrite (addr p) 8 = true := storeReady e m a s p ha hf hw hrel
  have ⟨hl1, hrel1⟩ := association e m a s ha hl p hf hw 0
  obtain ⟨s1, hs1⟩ : ∃ t, t = (s.setMem (s.mem.write64 (addr p) 0)).advancePC := ⟨_, rfl⟩
  let newCursor := addr (cursor a n (i + 1))
  obtain ⟨s2, hs2⟩ : ∃ t, t = (s1.writeReg64 (r 12) newCursor).advancePC := ⟨_, rfl⟩
  let flags := (AddWithCarry64 (addr (4 - i)) (~~~(1#64)) true).2
  obtain ⟨s3, hs3⟩ : ∃ t, t = ((s2.writeReg64 (r 11) (addr (4 - (i + 1)))).setPState flags).advancePC := ⟨_, rfl⟩
  let dest := if i + 1 < 4 then 84 else 100
  let s4 := s3.setPC (e.base + addr dest)
  have h1m : s1.mem = s.mem.write64 (addr p) 0 := by rw [hs1] <;> rfl
  have h1c : s1.readReg64 (r 12) = addr p := by rw [hs1]; exact hc
  have h1d : s1.readReg64 (r 10) = addr (stride n) := by rw [hs1]; exact hd
  have h1n : s1.readReg64 (r 11) = addr (4 - i) := by rw [hs1]; exact hn
  have k1 : Preserved s s1 := by rw [hs1]; exact preserveMem s (s.mem.write64 (addr p) 0)
  have k2 : Preserved s1 s2 := by rw [hs2]; exact preserveWrite s1 12 (by decide) newCursor
  have k3 : Preserved s2 s3 := by
    rw [hs3]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro k hk
    exact (preserveWrite s2 11 (by decide) (addr (4 - (i + 1)))).regs k hk
  have k4 : Preserved s3 s4 := preservePC _ _
  have s2mem : s2.mem = s1.mem := by rw [hs2] <;> rfl
  have s2left : s2.readReg64 (r 11) = addr (4 - i) := by
    rw [hs2, readAfterWriteDiff _ 12#5 11#5 _ (by decide)]
    exact h1n
  have hp1 : s1.pc = e.base + addr 88 := by rw [hs1]; exact pcAdvance hp
  have hp2 : s2.pc = e.base + addr 92 := by rw [hs2]; exact pcAdvance hp1
  have hp3 : s3.pc = e.base + addr 96 := by rw [hs3]; exact pcAdvance hp2
  have t01 : e.prog.evalInst clearEntry s = s1 := by
    rw [evalStore _ _ 12 _ 0 (by decide) (by rwa [hc0]), hc0, hs1] <;> rfl
  have t12 : e.prog.evalInst advanceEntry s1 = s2 := by
    rw [evalAdvance, hs2, h1c, h1d]
    have hh : addr p + addr (stride n) = newCursor := cursorWord a n i
    rw [hh]
  have t23 : e.prog.evalInst decrease s2 = s3 := by
    rw [evalDecrease, hs3]
    dsimp only
    rw [s2left, (decreaseCount i hi).1]
  have t34 : e.prog.evalInst nextEntry s3 = s4 := by
    have hflags : s3.pstate = flags := by rw [hs3] <;> rfl
    change (if ConditionHolds .NE s3.pstate then s3.setPC (s3.pc + (-12#64)) else s3.advancePC) = _
    rw [hflags]
    change (if ConditionHolds .NE (AddWithCarry64 (addr (4 - i)) (~~~(1#64)) true).2 then _ else _) = _
    rw [(decreaseCount i hi).2]
    dsimp only [s4, dest]
    by_cases hh : i + 1 < 4 <;> simp [hh, State.advancePC, hp3, BitVec.add_assoc] <;> rfl
  have hkept := k1.trans (k2.trans (k3.trans k4))
  have hcode1 : e.prog.CodeLoaded s1.mem := by rwa [h1m]
  have hcode2 : e.prog.CodeLoaded s2.mem := by rwa [s2mem]
  have h3m : s3.mem = s2.mem := by rw [hs3] <;> rfl
  have hcode3 : e.prog.CodeLoaded s3.mem := by rwa [h3m]
  have hrel2 : BytesRelation s.mem s4.mem (writable m a) := by
    change BytesRelation s.mem s3.mem _
    rwa [h3m, s2mem, h1m]
  have hmem : s4.mem = s.mem.write64 (addr p) 0 := h3m.trans (s2mem.trans h1m)
  refine ⟨⟨s4, hkept, hmem, hrel2, hcode3, ?_, ?_, ?_, rfl, ?_⟩⟩
  · change s3.readReg64 (r 12) = _
    rw [hs3, readAdvance, readFlags, writeReg64_readReg64_diff _ _ _ _ (by decide : (12#5 : BitVec 5) ≠ 11#5)]
    rw [hs2]
    exact readAfterWriteSame _ _ (by decide) newCursor
  · change s3.readReg64 (r 10) = _
    rw [hs3, readAdvance, readFlags, writeReg64_readReg64_diff _ _ _ _ (by decide : (10#5 : BitVec 5) ≠ 11#5)]
    rw [hs2, readAfterWriteDiff _ 12#5 10#5 _ (by decide)]
    exact h1d
  · change s3.readReg64 (r 11) = _
    rw [hs3, readAdvance, readFlags]
    exact writeReg64_readReg64_same s2 11#5 (by decide) (addr (4 - (i + 1)))
  · intro final evs htail
    have k12 := k1.trans k2
    have k13 := k12.trans k3
    have f0 := fetch ha.1 hl ⟨21, by decide⟩ hp rfl
    have f1 := fetch ha.1 hcode1 ⟨22, by decide⟩ hp1 rfl
    have f2 := fetch ha.1 hcode2 ⟨23, by decide⟩ hp2 rfl
    have f3 := fetch ha.1 hcode3 ⟨24, by decide⟩ hp3 rfl
    have e0 := storeEvent ha.1 hp hsp .xzr 12 0 (addr p) hc0
    have e1 := noDataEvent ha.1 hp1 (k1.sp.trans hsp) (show dataAccesses advanceEntry s1 = [] from rfl)
    have e2 := noDataEvent ha.1 hp2 (k12.sp.trans hsp) (show dataAccesses decrease s2 = [] from rfl)
    have e3 := noDataEvent ha.1 hp3 (k13.sp.trans hsp) (show dataAccesses nextEntry s3 = [] from rfl)
    have w3 := liftStep t34 (k13.running.trans hr) f3 rfl rfl htail
    have w2 := liftStep t23 (k12.running.trans hr) f2 rfl rfl w3
    have w1 := liftStep t12 (k1.running.trans hr) f1 rfl rfl w2
    have w0 := liftStep t01 hr f0 rfl rfl w1
    rw [e0, e1, e2, e3] at w0
    exact w0

end Lantern.Proofs.ARM64.lantern_committee_cache_init
