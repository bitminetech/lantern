import LanternProofs.X86_64.lantern_committee_cache_init.Writes

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open lantern_committee_cache_size (put next)

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def loopPath (e : Env) (a : Args) : List (Val × Instr) :=
  offsets a.preset e.base [83, 90, 93, 96]

def cursor (a : Args) (n i : Nat) : Nat := a.cache + validOffset n i

structure LoopReplay (e : Env) (a : Args) (s : Cpu) (n i : Nat) where
  out : Cpu
  ran : Run e.fetch s (loopPath e a) out
  pc : out.rip = e.base + addr (if i + 1 < 4 then 83 else 98)
  frame : FramePreserved s out
  cursorReg : out.regs.get .rax = addr (cursor a n (i + 1))
  strideReg : out.regs.get .rdx = addr (stride n)
  remaining : out.regs.get .rcx = addr (4 - (i + 1))
  mem : out.mem = s.mem.writeSize .q (addr (cursor a n i)) 0
  code : bytesLoaded (presetBytes a.preset) e.base out.mem
  accesses : accessList (observations s (loopPath e a)) = [⟨true, addr (cursor a n i), 8⟩]
  stack : ∀ obs ∈ observations s (loopPath e a), obs.1.regs.get .rsp = s.regs.get .rsp

private theorem cursorAdvance (a : Args) (n i : Nat) :
    addr (cursor a n i) + addr (stride n) = addr (cursor a n (i + 1)) := by
  rw [← BitVec.ofNat_add]
  simp [cursor, validOffset, Nat.add_mul, Nat.add_assoc]

private theorem remainder (i : Nat) (hi : i < 4) :
    addr (4 - i) - 1 = addr (4 - (i + 1)) := by
  have hor : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hor with rfl | rfl | rfl | rfl <;> decide

private theorem loopCondition (i : Nat) (hi : i < 4) (f : Flags) :
    Cc.ne.eval (Flags.dec .q (addr (4 - i)) f) = decide (i + 1 < 4) := by
  have hor : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hor with rfl | rfl | rfl | rfl <;> rfl

theorem registerFrame (s : Cpu) (dst : GPR) (v pc : Val) (flags : Flags)
    (hsp : GPR.rsp ≠ dst) (hregs : ∀ g ∈ sysvCalleeSaved, g ≠ dst)
    (hdf : flags.df = s.flags.df) :
    FramePreserved s { s with regs := s.regs.set dst v, rip := pc, flags := flags } := by
  exact ⟨Regs.get_set_ne _ _ _ _ hsp.symm, rfl, fun g hg => Regs.get_set_ne _ _ _ _ (hregs g hg).symm,
    hdf, rfl, rfl, rfl⟩

theorem calleeSavedExcludes (g : GPR) (hg : g ∈ sysvCalleeSaved) : g ≠ .rax ∧ g ≠ .rcx ∧ g ≠ .rdx := by
  simp [sysvCalleeSaved] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem addDirection (x y : Val) (flags : Flags) :
    (Flags.add .q x y flags).df = flags.df := rfl

private theorem decDirection (x : Val) (flags : Flags) :
    (Flags.dec .q x flags).df = flags.df := rfl

theorem loopReplay (e : Env) (m : Memory) (a : Args) (s : Cpu) (i : Nat)
    (ha : admitted e m a) (he : entry m a) (hcap : required m a ≤ a.extent) (hi : i < 4)
    (hlive : Live s) (hpc : s.rip = e.base + addr 83)
    (hl : bytesLoaded (presetBytes a.preset) e.base s.mem)
    (hc : s.regs.get .rax = addr (cursor a (count m a) i))
    (hs : s.regs.get .rdx = addr (stride (count m a)))
    (hr : s.regs.get .rcx = addr (4 - i)) :
    Nonempty (LoopReplay e a s (count m a) i) := by
  let n := count m a
  have hbound : cursor a n i + 8 ≤ a.cache + a.extent := by
    have hlayout := layoutSize a.preset n
    have hstep := Nat.mul_le_mul_right (stride n) (Nat.le_of_lt hi)
    have hkey : 8 ≤ 4 * CommitteeCacheSize.keySumBlock a.preset := by cases a.preset <;> decide
    change CommitteeCacheSize.byteSize a.preset n ≤ a.extent at hcap
    unfold cursor validOffset at *
    omega
  obtain ⟨hfit, hw⟩ := writtenWithin ha he (by unfold cursor; omega) hbound
  obtain ⟨s1, hs1⟩ : ∃ t : Cpu,
    t = next { s with mem := s.mem.writeSize .q (addr (cursor a n i)) 0 } 7 := ⟨_, rfl⟩
  have hf1 : FramePreserved s s1 := by rw [hs1]; exact ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hm1 : s1.mem = s.mem.writeSize .q (addr (cursor a n i)) 0 := by rw [hs1] <;> rfl
  have hload1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by
    rw [hm1]
    exact codeAfterWord ha hl hfit hw
  have hc1 : s1.regs.get .rax = addr (cursor a n i) := by rw [hs1]; exact hc
  have hs1' : s1.regs.get .rdx = addr (stride n) := by rw [hs1]; exact hs
  have hr1 : s1.regs.get .rcx = addr (4 - i) := by rw [hs1]; exact hr
  obtain ⟨s2, hs2⟩ : ∃ t : Cpu,
    t = next { put s1 .rax (addr (cursor a n (i + 1))) with
      flags := Flags.add .q (s1.regs.get .rax) (s1.regs.get .rdx) s1.flags } 3 := ⟨_, rfl⟩
  have hf2 : FramePreserved s1 s2 := by
    rw [hs2]
    exact registerFrame s1 .rax (addr (cursor a n (i + 1))) (s1.rip + 3)
      (Flags.add .q (s1.regs.get .rax) (s1.regs.get .rdx) s1.flags)
      (by decide) (fun g hg => (calleeSavedExcludes g hg).1)
      (addDirection (s1.regs.get .rax) (s1.regs.get .rdx) s1.flags)
  have hm2 : s2.mem = s1.mem := by rw [hs2] <;> rfl
  have hc2 : s2.regs.get .rax = addr (cursor a n (i + 1)) := by
    rw [hs2]
    exact Regs.get_set_same s1.regs .rax (addr (cursor a n (i + 1)))
  have hs2' : s2.regs.get .rdx = addr (stride n) := by
    rw [hs2]
    exact (Regs.get_set_ne s1.regs .rax .rdx _ (by decide)).trans hs1'
  have hr2 : s2.regs.get .rcx = addr (4 - i) := by
    rw [hs2]
    exact (Regs.get_set_ne s1.regs .rax .rcx _ (by decide)).trans hr1
  let flags := Flags.dec .q (addr (4 - i)) s2.flags
  let s3 := next { put s2 .rcx (addr (4 - (i + 1))) with flags := flags } 3
  let dest := if i + 1 < 4 then 83 else 98
  let s4 := {s3 with rip := e.base + addr dest}
  have h01 : step clearEntry s = s1 := by
    rw [show clearEntry = ⟨.mov .q (.mem { base := some .rax, disp := 0 }) (.imm 0), 7⟩ from rfl,
      storeImmStep s .rax 0 7 hlive, hc, hs1]
    have hz : addr (cursor a n i) + (0 : Val) = addr (cursor a n i) := BitVec.add_zero _
    rw [hz]
    rfl
  have h12 : step advanceEntry s1 = s2 := by
    rw [advanceEntryStep s1 (hf1.live.trans hlive), hs2]
    rw [show s1.regs.get .rax + s1.regs.get .rdx = addr (cursor a n (i + 1)) by
      rw [hc1, hs1', cursorAdvance]]
  have h23 : step decrease s2 = s3 := by
    rw [decrementStep s2 (hf2.live.trans (hf1.live.trans hlive))]
    rw [hr2, remainder i hi]
  have hp1 : s1.rip = e.base + addr 90 := by
    rw [hs1]
    change s.rip + 7 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have hp2 : s2.rip = e.base + addr 93 := by
    rw [hs2]
    change s1.rip + 3 = _
    rw [hp1, BitVec.add_assoc]
    rfl
  have hp3 : s3.rip = e.base + addr 96 := by
    change s2.rip + 3 = _
    rw [hp2, BitVec.add_assoc]
    rfl
  have h34 : step nextEntry s3 = s4 := by
    have hcanon := bytesLoaded_canonical_at hl 83 (by rw [imageSize]; decide)
    have hh : canonical (s3.rip + 2 + (-15)) = true := by
      rw [hp3, BitVec.add_assoc, BitVec.add_assoc]
      exact hcanon
    rw [jumpStep s3 .ne (-15) (hf2.live.trans (hf1.live.trans hlive)) hh]
    change next s3 (if Cc.ne.eval flags then 2 + (-15) else 2) = _
    dsimp only [flags, next, s4, dest]
    rw [loopCondition i hi]
    by_cases h : i + 1 < 4 <;> (simp [h, hp3, BitVec.add_assoc]; try rfl)
  have hload2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rwa [hm2]
  have hf4 : FramePreserved s2 s4 :=
    registerFrame s2 .rcx (addr (4 - (i + 1))) (e.base + addr dest) flags
      (by decide) (fun g hg => (calleeSavedExcludes g hg).2.1)
      (decDirection (addr (4 - i)) s2.flags)
  have hc4 : s4.regs.get .rax = addr (cursor a n (i + 1)) := by
    change (s2.regs.set .rcx _).get .rax = _
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans hc2
  have hs4 : s4.regs.get .rdx = addr (stride n) := by
    change (s2.regs.set .rcx _).get .rdx = _
    exact (Regs.get_set_ne _ _ _ _ (by decide)).trans hs2'
  have hr4 : s4.regs.get .rcx = addr (4 - (i + 1)) := by
    change (s2.regs.set .rcx _).get .rcx = _
    exact Regs.get_set_same s2.regs .rcx (addr (4 - (i + 1)))
  refine ⟨⟨s4, ?_, rfl, hf1.trans (hf2.trans hf4), hc4, hs4, hr4, hm2.trans hm1, hload2, ?_, ?_⟩⟩
  · change Run e.fetch s
      [(e.base + addr 83, clearEntry), (e.base + addr 90, advanceEntry),
       (e.base + addr 93, decrease), (e.base + addr 96, nextEntry)] s4
    exact runAt ha.1 hlive hl hpc rfl (by decide) h01
      (runAt ha.1 (hf1.live.trans hlive) hload1 hp1 rfl (by decide) h12
        (runAt ha.1 (hf2.live.trans (hf1.live.trans hlive)) hload2 hp2 rfl (by decide) h23
          (runAt ha.1 (hf2.live.trans (hf1.live.trans hlive)) hload2 hp3 rfl (by decide) h34 (.nil _))))
  · change accessList (observe s [clearEntry, advanceEntry, decrease, nextEntry]) = _
    simp only [observe, h01, h12, h23, accessList, List.flatMap_cons, List.flatMap_nil,
      accessOf, dataAccesses, Ea.addr, Ea.offset, Option.getD]
    simp [hc, Size.bytes, operandAccess]
    change s.regs.get .rax + 0#64 + 0#64 = _
    simp only [hc, BitVec.add_zero]
  · intro observed hm
    change observed ∈ observe s [clearEntry, advanceEntry, decrease, nextEntry] at hm
    simp only [observe, h01, h12, h23, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rfl
    · exact hf1.sp
    · exact hf2.sp.trans hf1.sp
    · exact hf2.sp.trans hf1.sp

end Lantern.Proofs.X86_64.lantern_committee_cache_init
