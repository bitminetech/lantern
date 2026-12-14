import LanternProofs.X86_64.lantern_committee_cache_init.Prefix

namespace Lantern.Proofs.X86_64.lantern_committee_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open lantern_committee_cache_size (put next stepAdd)

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

structure FramePreserved (before after : Cpu) : Prop where
  sp : after.regs.get .rsp = before.regs.get .rsp
  live : after.ms = before.ms
  regs : ∀ g ∈ sysvCalleeSaved, after.regs.get g = before.regs.get g
  direction : after.flags.df = before.flags.df
  mxcsr : after.mxcsr = before.mxcsr
  fs : after.fsBase = before.fsBase
  gs : after.gsBase = before.gsBase

theorem FramePreserved.trans {a b c : Cpu} (h₁ : FramePreserved a b) (h₂ : FramePreserved b c) :
    FramePreserved a c :=
  ⟨h₂.sp.trans h₁.sp, h₂.live.trans h₁.live,
    fun g hg => (h₂.regs g hg).trans (h₁.regs g hg),
    h₂.direction.trans h₁.direction, h₂.mxcsr.trans h₁.mxcsr, h₂.fs.trans h₁.fs, h₂.gs.trans h₁.gs⟩

def observations (s : Cpu) (tr : List (Val × Instr)) := observe s (tr.map Prod.snd)

theorem observeSplits {s t : Cpu} {e : Env} {l r : List (Val × Instr)} (hr : Run e.fetch s l t) :
    observations s (l ++ r) = observations s l ++ observations t r := by
  unfold observations
  rw [List.map_append, observe_append, run_foldl_eq hr]

theorem accessList_append (x y : List (Cpu × Instr)) :
    accessList (x ++ y) = accessList x ++ accessList y := List.flatMap_append ..

structure CapacityReplay (e : Env) (m : Memory) (a : Args) (s : Cpu) where
  out : Cpu
  ran : Run e.fetch s (capacityPrefix e a) out
  pc : out.rip = e.base + addr (if required m a ≤ a.extent then 54 else 100)
  mem : out.mem = s.mem
  output : out.regs.get .rsi = addr a.cache
  validators : out.regs.get .rcx = addr (count m a)
  status : out.regs.get .rax = 1
  frame : FramePreserved s out
  accesses : accessList (observations s (capacityPrefix e a)) = [⟨false, addr a.cache, 8⟩]
  stack : ∀ obs ∈ observations s (capacityPrefix e a), obs.1.regs.get .rsp = s.regs.get .rsp

theorem checkedCapacityRun (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (ha : admitted e m a) (he : entry m a) (hlive : Live s)
    (hpc : s.rip = e.base + addr 27) (hmem : s.mem = e.cpu.mem)
    (hcount : s.regs.get .rcx = addr (count m a)) (hout : s.regs.get .rsi = addr a.cache)
    (hfit : count m a ≤ CommitteeCacheSize.maxValidators a.preset) :
    Nonempty (CapacityReplay e m a s) := by
  obtain ⟨hm, hav⟩ := ha
  have hl : bytesLoaded (presetBytes a.preset) e.base s.mem := by
    simpa only [hmem, hm.2.2.2.2.1] using hav.loaded
  have hf : Fits a.cache 8 := by
    have hmin := he.2.2.2.1
    have hfit := he.2.2.2.2.1
    unfold Fits at *
    omega
  have hdr := readSize_q_eq_ofNat_u64At e.cpu.mem m a.cache hav.memory hf
  rw [he.2.2.2.2.2.2] at hdr
  have hn : (addr (count m a)).toNat = count m a := by
    unfold count
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt _ _)]
  have hsNat : (addr (required m a)).toNat = required m a := by
    unfold required
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((CommitteeCacheSize.fits_iff _ _).2 hfit)]
  have heNat : (addr a.extent).toNat = a.extent := by
    rw [← he.2.2.2.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt _ _)]
  have hcanon := bytesLoaded_canonical_at hl 100 (by rw [imageSize]; decide)
  obtain ⟨s1, hs1⟩ : ∃ t : Cpu, t = next (put s .rdx (addr (count m a))) 3 := ⟨_, rfl⟩
  have hsp1 : s1.regs.get .rsp = s.regs.get .rsp := by rw [hs1] <;> rfl
  have hl1 : Live s1 := by rw [hs1]; exact hlive
  have hm1 : s1.mem = s.mem := by rw [hs1] <;> rfl
  have hc1 : s1.regs.get .rcx = addr (count m a) := by rw [hs1]; exact hcount
  have ho1 : s1.regs.get .rsi = addr a.cache := by rw [hs1]; exact hout
  have hd1 : s1.regs.get .rdx = addr (count m a) := by rw [hs1] <;> rfl
  obtain ⟨s2, hs2⟩ : ∃ t : Cpu, t = scaleState s1 := ⟨_, rfl⟩
  have hsp2 : s2.regs.get .rsp = s.regs.get .rsp := by rw [hs2]; exact hsp1
  have hl2 : Live s2 := by rw [hs2]; exact hl1
  have hm2 : s2.mem = s.mem := by rw [hs2]; exact hm1
  have hc2 : s2.regs.get .rcx = addr (count m a) := by rw [hs2]; exact hc1
  have ho2 : s2.regs.get .rsi = addr a.cache := by rw [hs2]; exact ho1
  have hd2 : s2.regs.get .rdx = addr (32 * count m a) := by
    rw [hs2]
    change s1.regs.get .rdx <<< (5 : Nat) = _
    rw [hd1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hn, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm (count m a)]
  obtain ⟨s3, hs3⟩ :
    ∃ t : Cpu, t = next { put s2 .rdx (addr (required m a)) with
      flags := Flags.add .q (s2.regs.get .rdx) (addr (CommitteeCacheSize.baseBytes a.preset)) s2.flags } 7 := ⟨_, rfl⟩
  have hsp3 : s3.regs.get .rsp = s.regs.get .rsp := by rw [hs3]; exact hsp2
  have hl3 : Live s3 := by rw [hs3]; exact hl2
  have hm3 : s3.mem = s.mem := by rw [hs3]; exact hm2
  have hc3 : s3.regs.get .rcx = addr (count m a) := by rw [hs3]; exact hc2
  have ho3 : s3.regs.get .rsi = addr a.cache := by rw [hs3]; exact ho2
  have hd3 : s3.regs.get .rdx = addr (required m a) := by rw [hs3] <;> rfl
  obtain ⟨s4, hs4⟩ : ∃ t : Cpu, t = next (put s3 .r8 (addr a.extent)) 3 := ⟨_, rfl⟩
  have hsp4 : s4.regs.get .rsp = s.regs.get .rsp := by rw [hs4]; exact hsp3
  have hl4 : Live s4 := by rw [hs4]; exact hl3
  have hm4 : s4.mem = s.mem := by rw [hs4]; exact hm3
  have hc4 : s4.regs.get .rcx = addr (count m a) := by rw [hs4]; exact hc3
  have ho4 : s4.regs.get .rsi = addr a.cache := by rw [hs4]; exact ho3
  have hd4 : s4.regs.get .rdx = addr (required m a) := by rw [hs4]; exact hd3
  have h84 : s4.regs.get .r8 = addr a.extent := by rw [hs4] <;> rfl
  obtain ⟨s5, hs5⟩ : ∃ t : Cpu, t = next (put s4 .rax 1) 5 := ⟨_, rfl⟩
  have hsp5 : s5.regs.get .rsp = s.regs.get .rsp := by rw [hs5]; exact hsp4
  have hl5 : Live s5 := by rw [hs5]; exact hl4
  have hm5 : s5.mem = s.mem := by rw [hs5]; exact hm4
  have hc5 : s5.regs.get .rcx = addr (count m a) := by rw [hs5]; exact hc4
  have ho5 : s5.regs.get .rsi = addr a.cache := by rw [hs5]; exact ho4
  have hd5 : s5.regs.get .rdx = addr (required m a) := by rw [hs5]; exact hd4
  have h85 : s5.regs.get .r8 = addr a.extent := by rw [hs5]; exact h84
  have ha5 : s5.regs.get .rax = 1 := by rw [hs5] <;> rfl
  let flags := Flags.sub .q (addr a.extent) (addr (required m a)) s5.flags
  let s6 := next { s5 with flags := flags } 3
  let dest := if required m a ≤ a.extent then 54 else 100
  let s7 := { s6 with rip := e.base + addr dest }
  have hs01 : step copyCount s = s1 := by
    rw [copyStep s hlive, hcount, hs1]
  have hs12 : step scale s1 = s2 := by rw [scaleStep s1 hl1, hs2]
  have hs23 : step (addFixed a.preset) s2 = s3 := by
    rw [addFixed, stepAdd s2 .rdx _ _ hl2, hs3]
    have hb : s2.regs.get .rdx + addr (CommitteeCacheSize.baseBytes a.preset) = addr (required m a) := by
      rw [hd2, ← BitVec.ofNat_add, required, CommitteeCacheSize.byteSize_eq]
    rw [hb] <;> rfl
  have hs34 : step loadExtent s3 = s4 := by
    rw [extentLoadStep s3 hl3, hm3, ho3, hmem, hdr, hs4]
  have hs45 : step small s4 = s5 := by rw [smallStep s4 hl4, hs5]
  have hs56 : step compareExtent s5 = s6 := by
    rw [extentCompareStep s5 hl5, h85, hd5]
  have hp1 : s1.rip = e.base + addr 30 := by
    rw [hs1]
    change s.rip + 3 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have hp2 : s2.rip = e.base + addr 34 := by
    rw [hs2]
    change s1.rip + 4 = _
    rw [hp1, BitVec.add_assoc]
    rfl
  have hp3 : s3.rip = e.base + addr 41 := by
    rw [hs3]
    change s2.rip + 7 = _
    rw [hp2, BitVec.add_assoc]
    rfl
  have hp4 : s4.rip = e.base + addr 44 := by
    rw [hs4]
    change s3.rip + 3 = _
    rw [hp3, BitVec.add_assoc]
    rfl
  have hp5 : s5.rip = e.base + addr 49 := by
    rw [hs5]
    change s4.rip + 5 = _
    rw [hp4, BitVec.add_assoc]
    rfl
  have hp6 : s6.rip = e.base + addr 52 := by
    change s5.rip + 3 = _
    rw [hp5, BitVec.add_assoc]
    rfl
  have hs67 : step capacityBranch s6 = s7 := by
    have hc : canonical (s6.rip + 2 + 46) = true := by
      rw [hp6, BitVec.add_assoc, BitVec.add_assoc]
      exact hcanon
    rw [jumpStep s6 .b 46 hl5 hc]
    change next s6 (if Cc.b.eval flags then 2 + 46 else 2) = _
    rw [below, heNat, hsNat]
    dsimp only [next, s7, dest]
    by_cases hh : required m a ≤ a.extent
    · have hn' : ¬a.extent < required m a := by omega
      simp [hh, hn', hp6, BitVec.add_assoc]
      rfl
    · have hp' : a.extent < required m a := by omega
      simp [hh, hp', hp6, BitVec.add_assoc]
      rfl
  refine ⟨⟨s7, ?_, rfl, hm5, ho5, hc5, ha5, ?_, ?_, ?_⟩⟩
  · change Run e.fetch s
      [(e.base + addr 27, copyCount), (e.base + addr 30, scale), (e.base + addr 34, addFixed a.preset),
       (e.base + addr 41, loadExtent), (e.base + addr 44, small), (e.base + addr 49, compareExtent),
       (e.base + addr 52, capacityBranch)] s7
    have hL1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rwa [hm1]
    have hL2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rwa [hm2]
    have hL3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rwa [hm3]
    have hL4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rwa [hm4]
    have hL5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rwa [hm5]
    exact runAt hm hlive hl hpc rfl (by decide) hs01
      (runAt hm hl1 hL1 hp1 rfl (by decide) hs12
        (runAt hm hl2 hL2 hp2 rfl (by change 34 + 7 ≤ 105; decide) hs23
          (runAt hm hl3 hL3 hp3 rfl (by decide) hs34
            (runAt hm hl4 hL4 hp4 rfl (by decide) hs45
              (runAt hm hl5 hL5 hp5 rfl (by decide) hs56
                (runAt hm hl5 hL5 hp6 rfl (by decide) hs67 (.nil _)))))))
  · have hf1 : FramePreserved s s1 := by
      rw [hs1]
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro g hg
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hf2 : FramePreserved s1 s2 := by
      rw [hs2]
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro g hg
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hf3 : FramePreserved s2 s3 := by
      rw [hs3]
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro g hg
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hf4 : FramePreserved s3 s4 := by
      rw [hs4]
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro g hg
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hf5 : FramePreserved s4 s5 := by
      rw [hs5]
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro g hg
      simp [sysvCalleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hf6 : FramePreserved s5 s7 := ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    exact hf1.trans (hf2.trans (hf3.trans (hf4.trans (hf5.trans hf6))))
  · change accessList (observe s [copyCount, scale, addFixed a.preset, loadExtent, small,
      compareExtent, capacityBranch]) = _
    simp only [observe, hs01, hs12, hs23, hs34, hs45, hs56, accessList, List.flatMap_cons,
      List.flatMap_nil, accessOf, dataAccesses, Ea.addr, Ea.offset, operandAccess, Option.getD]
    simp [ho3, addFixed, Size.bytes]
  · intro obs ho
    change obs ∈ observe s [copyCount, scale, addFixed a.preset, loadExtent, small,
      compareExtent, capacityBranch] at ho
    simp only [observe, hs01, hs12, hs23, hs34, hs45, hs56, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact hsp1
    · exact hsp2
    · exact hsp3
    · exact hsp4
    · exact hsp5
    · exact hsp5

end Lantern.Proofs.X86_64.lantern_committee_cache_init
