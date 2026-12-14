import LanternProofs.X86_64.lantern_committee_cache_init.Loop

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open lantern_committee_cache_size (put next)

set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

def headerPath (e : Env) (a : Args) := offsets a.preset e.base [54, 58, 66, 74, 78]

def headerWrites (mem : Mem) (a : Args) (n : Nat) : Mem :=
  (mem.writeSize .q (addr (a.cache + 8)) (addr n)).writeSize .q (addr (a.cache + 16)) 0

def markerWrites (mem : Mem) (a : Args) (n first length : Nat) : Mem :=
  ((List.range length).map (first + ·)).foldl
    (fun mem i => mem.writeSize .q (addr (cursor a n i)) 0) mem

structure HeaderReplay (e : Env) (m : Memory) (a : Args) (s : Cpu) where
  out : Cpu
  ran : Run e.fetch s (headerPath e a) out
  pc : out.rip = e.base + addr 83
  frame : FramePreserved s out
  cursorReg : out.regs.get .rax = addr (cursor a (count m a) 0)
  strideReg : out.regs.get .rdx = addr (stride (count m a))
  remaining : out.regs.get .rcx = addr 4
  mem : out.mem = headerWrites s.mem a (count m a)
  code : bytesLoaded (presetBytes a.preset) e.base out.mem
  accesses : accessList (observations s (headerPath e a)) =
    [⟨true, addr (a.cache + 8), 8⟩, ⟨true, addr (a.cache + 16), 8⟩]
  stack : ∀ obs ∈ observations s (headerPath e a), obs.1.regs.get .rsp = s.regs.get .rsp

theorem initializeHeader (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (ha : admitted e m a) (he : entry m a) (hcap : required m a ≤ a.extent)
    (hlive : Live s) (hsPc : s.rip = e.base + addr 54)
    (hl : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hout : s.regs.get .rsi = addr a.cache) (hcount : s.regs.get .rcx = addr (count m a)) :
    Nonempty (HeaderReplay e m a s) := by
  let n := count m a
  let b := a.cache
  have hw1 := writeRange m a hcap (b + 8, n) (by simp [writes, b, n])
  have hw2 := writeRange m a hcap (b + 16, 0) (by simp [writes, b])
  have hb1 : b ≤ b + 8 := by omega
  have hb2 : b ≤ b + 16 := by omega
  obtain ⟨hf1', hv1⟩ := writtenWithin ha he hb1 hw1.2.1
  obtain ⟨hf2', hv2⟩ := writtenWithin ha he hb2 hw2.2.1
  obtain ⟨s1, hs1⟩ : ∃ t : Cpu,
    t = next { s with mem := s.mem.writeSize .q (addr (b + 8)) (addr n) } 4 := ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ t : Cpu,
    t = next { s1 with mem := headerWrites s.mem a n } 8 := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ t : Cpu, t = next (put s2 .rdx (addr (stride n))) 8 := ⟨_, rfl⟩
  obtain ⟨s4, hs4⟩ : ∃ t : Cpu, t = next (put s3 .rax (addr (cursor a n 0))) 4 := ⟨_, rfl⟩
  let s5 := next (put s4 .rcx 4) 5
  have hf1 : FramePreserved s s1 := by rw [hs1]; exact ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hf2 : FramePreserved s1 s2 := by rw [hs2]; exact ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hf3 : FramePreserved s2 s3 := by
    rw [hs3]
    exact registerFrame s2 .rdx (addr (stride n)) (s2.rip + 8) s2.flags
      (by decide) (fun g hg => (calleeSavedExcludes g hg).2.2) rfl
  have hf4 : FramePreserved s3 s4 := by
    rw [hs4]
    exact registerFrame s3 .rax (addr (cursor a n 0)) (s3.rip + 4) s3.flags
      (by decide) (fun g hg => (calleeSavedExcludes g hg).1) rfl
  have hm1 : s1.mem = s.mem.writeSize .q (addr (b + 8)) (addr n) := by rw [hs1] <;> rfl
  have hm2 : s2.mem = headerWrites s.mem a n := by rw [hs2] <;> rfl
  have hm3 : s3.mem = s2.mem := by rw [hs3] <;> rfl
  have hm4 : s4.mem = s3.mem := by rw [hs4] <;> rfl
  have hout1 : s1.regs.get .rsi = addr a.cache := by rw [hs1]; exact hout
  have hout2 : s2.regs.get .rsi = addr a.cache := by rw [hs2]; exact hout1
  have hout3 : s3.regs.get .rsi = addr a.cache := by
    rw [hs3]
    exact (Regs.get_set_ne s2.regs .rdx .rsi _ (by decide)).trans hout2
  have hc1 : s1.regs.get .rcx = addr n := by rw [hs1]; exact hcount
  have hc2 : s2.regs.get .rcx = addr n := by rw [hs2]; exact hc1
  have hd3 : s3.regs.get .rdx = addr (stride n) := by rw [hs3] <;> rfl
  have hd4 : s4.regs.get .rdx = addr (stride n) := by
    rw [hs4]
    exact (Regs.get_set_ne s3.regs .rax .rdx _ (by decide)).trans hd3
  have hcur4 : s4.regs.get .rax = addr (cursor a n 0) := by rw [hs4] <;> rfl
  have hl1 : Live s1 := hf1.live.trans hlive
  have hl2 : Live s2 := hf2.live.trans hl1
  have hl3 : Live s3 := hf3.live.trans hl2
  have hl4 : Live s4 := hf4.live.trans hl3
  have hL1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
    rw [hm1]
    exact codeAfterWord ha hl hf1' hv1
  have hL2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by
    rw [hm2]
    change bytesLoaded _ _ ((s.mem.writeSize .q (addr (b + 8)) (addr n)).writeSize .q (addr (b + 16)) 0)
    rw [← hm1]
    exact codeAfterWord ha hL1 hf2' hv2
  have hL3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rwa [hm3]
  have hL4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rwa [hm4]
  have h01 : step storeCount s = s1 := by
    have hpos : addr a.cache + (8 : Val) = addr (b + 8) := (BitVec.ofNat_add _ _).symm
    rw [storeCountStep s hlive, hout, hcount, hs1, hpos]
    try rfl
  have h12 : step storeNext s1 = s2 := by
    have hpos : addr a.cache + (16 : Val) = addr (b + 16) := (BitVec.ofNat_add _ _).symm
    rw [storeImmStep s1 .rsi 16 8 hl1, hs2, hm1, hout1, hpos]
    try rfl
  have h23 : step entryStride s2 = s3 := by
    rw [addressStrideStep s2 hl2, hs3, hc2]
    have hstride : addr n * (8 : Val) + (152 : Val) = addr (stride n) := by
      change addr n * addr 8 + addr 152 = _
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, stride_eq]
      congr 1
      omega
    rw [hstride]
  have h34 : step entryCursor s3 = s4 := by
    have hpos : addr a.cache + (24 : Val) = addr (b + 24) := (BitVec.ofNat_add _ _).symm
    have hzero : cursor a n 0 = b + 24 := by simp [cursor, validOffset, CommitteeCacheSize.cacheHeader, b]
    rw [cursorStep s3 hl3, hs4, hout3, hpos, hzero] <;> rfl
  have h45 : step entryCount s4 = s5 := entryCountStep s4 hl4
  have hpc1 : s1.rip = e.base + addr 58 := by
    rw [hs1]
    change s.rip + 4 = _
    rw [hsPc, BitVec.add_assoc]
    rfl
  have hpc2 : s2.rip = e.base + addr 66 := by
    rw [hs2]
    change s1.rip + 8 = _
    rw [hpc1, BitVec.add_assoc]
    rfl
  have hpc3 : s3.rip = e.base + addr 74 := by
    rw [hs3]
    change s2.rip + 8 = _
    rw [hpc2, BitVec.add_assoc]
    rfl
  have hpc4 : s4.rip = e.base + addr 78 := by
    rw [hs4]
    change s3.rip + 4 = _
    rw [hpc3, BitVec.add_assoc]
    rfl
  have hpc5 : s5.rip = e.base + addr 83 := by
    change s4.rip + 5 = _
    rw [hpc4, BitVec.add_assoc]
    rfl
  refine ⟨⟨s5, ?_, hpc5, ?_, hcur4, hd4, rfl, hm4.trans (hm3.trans hm2), hL4, ?_, ?_⟩⟩
  · change Run e.fetch s [(e.base + addr 54, storeCount), (e.base + addr 58, storeNext),
      (e.base + addr 66, entryStride), (e.base + addr 74, entryCursor), (e.base + addr 78, entryCount)] s5
    exact runAt ha.1 hlive hl hsPc rfl (by decide) h01
      (runAt ha.1 hl1 hL1 hpc1 rfl (by decide) h12
        (runAt ha.1 hl2 hL2 hpc2 rfl (by decide) h23
          (runAt ha.1 hl3 hL3 hpc3 rfl (by decide) h34
            (runAt ha.1 hl4 hL4 hpc4 rfl (by decide) h45 (.nil _)))))
  · have hf5 : FramePreserved s4 s5 :=
      registerFrame s4 .rcx 4 (s4.rip + 5) s4.flags
        (by decide) (fun g hg => (calleeSavedExcludes g hg).2.1) rfl
    exact hf1.trans (hf2.trans (hf3.trans (hf4.trans hf5)))
  · change accessList (observe s [storeCount, storeNext, entryStride, entryCursor, entryCount]) = _
    simp only [observe, h01, h12, h23, h34, accessList, List.flatMap_cons, List.flatMap_nil,
      accessOf, dataAccesses, Ea.addr, Ea.offset, operandAccess, Option.getD]
    simp [hout, hout1, Size.bytes]
    simp only [← show addr 8 = 8#64 from rfl, ← show addr 16 = 16#64 from rfl, ← BitVec.ofNat_add]
    exact ⟨trivial, trivial⟩
  · intro obs ho
    change obs ∈ observe s [storeCount, storeNext, entryStride, entryCursor, entryCount] at ho
    simp only [observe, h01, h12, h23, h34, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hf1.sp
    · exact hf2.sp.trans hf1.sp
    · exact hf3.sp.trans (hf2.sp.trans hf1.sp)
    · exact hf4.sp.trans (hf3.sp.trans (hf2.sp.trans hf1.sp))

def markersPath (e : Env) (a : Args) (n : Nat) := (List.replicate n (loopPath e a)).flatten

structure MarkersReplay (e : Env) (m : Memory) (a : Args) (s : Cpu) (i n : Nat) where
  out : Cpu
  ran : Run e.fetch s (markersPath e a n) out
  pc : out.rip = e.base + addr (if i + n < 4 then 83 else 98)
  frame : FramePreserved s out
  cursorReg : out.regs.get .rax = addr (cursor a (count m a) (i + n))
  strideReg : out.regs.get .rdx = addr (stride (count m a))
  remaining : out.regs.get .rcx = addr (4 - (i + n))
  mem : out.mem = markerWrites s.mem a (count m a) i n
  code : bytesLoaded (presetBytes a.preset) e.base out.mem
  accesses : accessList (observations s (markersPath e a n)) =
    (List.range n).map (fun k => ⟨true, addr (cursor a (count m a) (i + k)), 8⟩)
  stack : ∀ obs ∈ observations s (markersPath e a n), obs.1.regs.get .rsp = s.regs.get .rsp

private theorem markerWrites_succ (mem : Mem) (a : Args) (count i n : Nat) :
    markerWrites mem a count i (n + 1) =
      markerWrites (mem.writeSize .q (addr (cursor a count i)) 0) a count (i + 1) n := by
  unfold markerWrites
  rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
  congr 2
  funext k
  simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem initializeMarkers (e : Env) (m : Memory) (a : Args)
    (ha : admitted e m a) (he : entry m a) (hcap : required m a ≤ a.extent)
    (n i : Nat) (hbound : i + n ≤ 4) (s : Cpu)
    (hlive : Live s) (hpc : s.rip = e.base + addr (if i < 4 then 83 else 98))
    (hl : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hc : s.regs.get .rax = addr (cursor a (count m a) i))
    (hs : s.regs.get .rdx = addr (stride (count m a)))
    (hr : s.regs.get .rcx = addr (4 - i)) :
    Nonempty (MarkersReplay e m a s i n) := by
  induction n generalizing i s with
  | zero =>
    exact ⟨⟨s, .nil _, hpc, ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, hc, hs, hr,
      rfl, hl, rfl, by simp [observations, markersPath, observe]⟩⟩
  | succ n ih =>
    have hi : i < 4 := by omega
    rw [ite_eq_left hi] at hpc
    obtain ⟨step⟩ := loopReplay e m a s i ha he hcap hi hlive hpc hl hc hs hr
    have hb : i + 1 + n ≤ 4 := by omega
    have hstepLive : Live step.out := step.frame.live.trans hlive
    obtain ⟨tail⟩ := ih (i + 1) hb step.out hstepLive step.pc step.code step.cursorReg
      step.strideReg step.remaining
    have hsum : i + 1 + n = i + (n + 1) := by omega
    have hpath : markersPath e a (n + 1) = loopPath e a ++ markersPath e a n := rfl
    refine ⟨⟨tail.out, ?_, ?_, step.frame.trans tail.frame, ?_, tail.strideReg, ?_,
      ?_, tail.code, ?_, ?_⟩⟩
    · rw [hpath]
      exact step.ran.append tail.ran
    · rw [← hsum]
      exact tail.pc
    · rw [← hsum]
      exact tail.cursorReg
    · rw [← hsum]
      exact tail.remaining
    · rw [tail.mem, step.mem, markerWrites_succ]
    · rw [hpath, observeSplits step.ran, accessList_append, step.accesses, tail.accesses,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    · intro obs ho
      rw [hpath, observeSplits step.ran, List.mem_append] at ho
      rcases ho with h | h
      · exact step.stack obs h
      · exact (tail.stack obs h).trans step.frame.sp


end Lantern.Proofs.X86_64.lantern_committee_cache_init
