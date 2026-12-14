import LanternProofs.X86_64.lantern_seen_size.Finish

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem appendLoop (e : Env) {s t : Cpu} {tr visits : List (Val × Instr)}
    {acs : List DataAccess} (p : Prefix e s tr acs) (loop : LoopWalk e s visits t)
    (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    Prefix e t (tr ++ visits) acs := by
  have h : observe e.cpu ((tr ++ visits).map Prod.snd) =
      observe e.cpu (tr.map Prod.snd) ++ observe s (visits.map Prod.snd) := by
    rw [List.map_append, observe_append, run_foldl_eq p.walked]
  refine ⟨p.walked.append loop.run, ?_, ?_⟩
  · rw [h]
    simp only [accessList, List.flatMap_append]
    change accessList (observe e.cpu (tr.map Prod.snd)) ++ accessList (observe s (visits.map Prod.snd)) = _
    rw [p.accesses, loop.access, List.append_nil]
  · intro q hq
    rw [h, List.mem_append] at hq
    rcases hq with hq | hq
    · exact p.stack q hq
    · exact (loop.stack q hq).trans hsp

structure Indexed (e : Env) (m : Memory) (a : Args) where
  p : Point e 46 (loopPrefix e m a) [keyAccess a]
  slots : p.state.regs.get .rax = addr (indexSlots (roomKeys m a))
  fixed : p.state.regs.get .r8 = 112
  output : p.state.regs.get .r9 = addr a.size

theorem indexed (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (b : Begin e m a) (hk : roomKeys m a < 2 ^ 31) :
    Nonempty (Indexed e m a) := by
  obtain ⟨hn, hs⟩ := loopCount_spec hk
  have loaded : bytesLoaded bytes0 e.base b.p.state.mem := by
    rw [b.p.frame.1, ← ha.1.loaded]
    exact ha.2.loaded
  have slots : b.p.state.regs.get .rax = addr (2 ^ 0) := b.slots
  obtain ⟨t, walk, pc, live, mem, df, fp, finalSlots, regs⟩ :=
    traverseLoop e a ha.1 (roomKeys m a) hk _ hn hs 0 _ (Nat.zero_add _) b.p.state b.p.pc
      b.p.frame.2.2.1 loaded slots b.target
  obtain ⟨inmem, insp, _, indir, inptr, infp, inregs⟩ := b.p.frame
  have fr : Frame e t := ⟨mem.trans inmem, walk.finalSp.trans insp, live, df.trans indir,
    (regs .rdi (by decide)).trans inptr, fp.trans infp, fun r hr =>
      (regs r (Ne.symm (saveSet .rax (by decide) r hr))).trans (inregs r hr)⟩
  exact ⟨⟨⟨t, appendLoop e b.p.walked walk insp, pc, fr⟩,
    finalSlots, (regs .r8 (by decide)).trans b.total, (regs .r9 (by decide)).trans b.output⟩⟩

def loadRoomWord (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (he : entry m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (disp len : Nat)
    (hd : disp + 8 ≤ 40) (hreg : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hins : instrAt off = some (load dst disp len)) (hsize : off + len ≤ 149) :
    Point e (off + len) (tr ++ [(e.base + addr off, load dst disp len)])
      (acs ++ [⟨false, addr (a.room + disp), 8⟩]) := by
  have hptr : p.state.regs.get .rdi = addr a.room :=
    p.frame.2.2.2.2.1.trans (ha.2.argValues 0 (by simp [argsList]))
  refine assign ha p (load dst disp len) dst (addr (u64At m (a.room + disp))) hreg hins hsize ?_ ?_
  · rw [movMemStep _ _ _ _ p.frame.2.2.1, readWord e m a ha p.frame he disp hd]
  · change [DataAccess.mk false (p.state.regs.get .rdi + 0 + addr disp) 8] = _
    rw [hptr]
    change [DataAccess.mk false (addr a.room + 0#64 + addr disp) 8] = _
    rw [BitVec.add_zero, ← BitVec.ofNat_add]

def shiftAccumulator (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off k : Nat} {tr acs} (p : Point e off tr acs) (count : BitVec 8)
    (hc : instrAt off = some (shl .rax count 4)) (hf : off + 4 ≤ 149)
    (hk : Flags.shiftCount .q count = k) (hn : k ≠ 0) :
    Point e (off + 4) (tr ++ [(e.base + addr off, shl .rax count 4)]) acs := by
  let s := p.state
  let x := s.regs.get .rax
  let v := x <<< k
  let out := next { put s .rax v with
    flags := Flags.shiftFlags .shl .q x v k (s.oracle.bits s.oracle.cursor)
      (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4
  have shifted := shiftLeftStep s .rax count k 4 p.frame.2.2.1 hk hn
  let p' := p.advance ha hc hf (out := out) shifted
    (data := []) rfl (afterPC p 4) (framePut p.frame .rax v (by decide))
  exact ⟨p'.state, by simpa only [List.append_nil] using p'.walked, p'.pc, p'.frame⟩

theorem shiftValue (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off k : Nat} {tr acs} (p : Point e off tr acs) (count : BitVec 8)
    (hc : instrAt off = some (shl .rax count 4)) (hf : off + 4 ≤ 149)
    (hk : Flags.shiftCount .q count = k) (hn : k ≠ 0) :
    let s := (shiftAccumulator e m a ha p count hc hf hk hn).state
    s.regs.get .rax = p.state.regs.get .rax <<< k ∧
      s.regs.get .r8 = p.state.regs.get .r8 ∧ s.regs.get .r9 = p.state.regs.get .r9 :=
  ⟨rfl, rfl, rfl⟩

def addRegisters (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hc : instrAt off = some (add .r8 .rax)) (hl : off + 3 ≤ 149) :
    Point e (off + 3) (tr ++ [(e.base + addr off, add .r8 .rax)]) acs := by
  let left := p.state.regs.get .r8
  let right := p.state.regs.get .rax
  let out := next { put p.state .r8 (left + right) with flags := Flags.add .q left right p.state.flags } 3
  let p' := p.advance ha hc hl (out := out) (addRegStep _ .r8 .rax p.frame.2.2.1)
    (data := []) rfl (afterPC p 3) (framePut p.frame .r8 (left + right) (by decide))
  exact ⟨p'.state, by simpa only [List.append_nil] using p'.walked, p'.pc, p'.frame⟩

theorem addValues (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs)
    (hc : instrAt off = some (add .r8 .rax)) (hl : off + 3 ≤ 149) :
    let s := (addRegisters e m a ha p hc hl).state
    s.regs.get .r8 = p.state.regs.get .r8 + p.state.regs.get .rax ∧
      s.regs.get .r9 = p.state.regs.get .r9 ∧
      s.flags.cf = (Flags.add .q (p.state.regs.get .r8) (p.state.regs.get .rax) p.state.flags).cf :=
  ⟨rfl, rfl, rfl⟩

theorem constantSize (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) (start : Indexed e m a) (hk : roomKeys m a < 2 ^ 31) :
    ∃ p : Point e 71 (loopPrefix e m a ++ suffixSteps e 6) [keyAccess a, keyAccess a],
      p.state.regs.get .r8 = addr (initialSize (roomKeys m a)) ∧
      p.state.regs.get .r9 = addr a.size := by
  let p46 := start.p
  let s46 := p46.state
  let s54 := next (put s46 .rax (s46.regs.get .rax * 4 + 7)) 8
  let p54 := assign ha p46 roundPre .rax (s46.regs.get .rax * 4 + 7)
    (by decide) rfl (by decide) (roundStep _ p46.frame.2.2.1) (data := []) rfl
  let masked := s54.regs.get .rax &&& -8#64
  let s58 := next { put s54 .rax masked with
    flags := Flags.logic .q masked (s54.oracle.bits s54.oracle.cursor) s54.flags
    oracle := { s54.oracle with cursor := s54.oracle.cursor + 1 } } 4
  let p58 := p54.advance ha (code := indexMask) (out := s58) rfl (by decide)
    (maskStep _ p54.frame.2.2.1) (data := []) rfl (afterPC p54 4)
    (framePut p54.frame .rax masked (by decide))
  let s61 := next { put s58 .r8 (s58.regs.get .r8 + s58.regs.get .rax) with
    flags := Flags.add .q (s58.regs.get .r8) (s58.regs.get .rax) s58.flags } 3
  let p61 := p58.advance ha (code := add .r8 .rax) (out := s61) rfl (by decide)
    (addRegStep _ .r8 .rax p58.frame.2.2.1) (data := []) rfl (afterPC p58 3)
    (framePut p58.frame .r8 _ (by decide))
  let p64 := loadRoomWord e m a ha he p61 .rax 0 3 (by decide) (by decide) rfl (by decide)
  let s64 := p64.state
  have operand64 : s64.regs.get .rax = addr (roomKeys m a) := rfl
  have subtotal64 : s64.regs.get .r8 = s61.regs.get .r8 := rfl
  have output64 : s64.regs.get .r9 = s46.regs.get .r9 := rfl
  let p68 := shiftAccumulator e m a ha (k := 5) p64 5 rfl (by decide) (by decide) (by decide)
  let p71 := addRegisters e m a ha p68 rfl (by decide)
  let s71 := p71.state
  let out : Point e 71 (loopPrefix e m a ++ suffixSteps e 6) [keyAccess a, keyAccess a] :=
    ⟨s71, (by simpa only [suffixSteps, program, List.drop, List.take, List.map,
      List.append_assoc, List.singleton_append, List.nil_append, List.cons_append, keyAccess, Nat.add_zero]
      using p71.walked), p71.pc, p71.frame⟩
  have shVal := shiftValue e m a ha (k := 5) p64 5 rfl (by decide) (by decide) (by decide)
  have addVal := addValues e m a ha p68 rfl (by decide)
  have sum := addVal.1.trans
    ((congrArg (· + p68.state.regs.get .rax) shVal.2.1).trans
      (congrArg (s64.regs.get .r8 + ·) shVal.1))
  refine ⟨out, sum.trans ?_, addVal.2.1.trans (shVal.2.2.trans (output64.trans start.output))⟩
  rw [subtotal64, operand64]
  change s46.regs.get .r8 + masked + (addr (roomKeys m a) <<< (5 : Nat)) = _
  let k := roomKeys m a
  have s46fixed : s46.regs.get .r8 = addr 112 := start.fixed
  have s46slots : s46.regs.get .rax = addr (indexSlots k) := start.slots
  have normMasked (v : Val) (hv : v = addr (indexSlots k)) :
      (v * 4 + 7) &&& -8#64 = addr (indexBytes k) := by
    rw [hv]
    change (addr (indexSlots k) * addr 4 + addr 7) &&& -8#64 = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    exact roundedIndex hk
  have index : masked = addr (indexBytes k) := normMasked _ s46slots
  calc
    _ = addr 112 + addr (indexBytes k) + (addr k <<< (5 : Nat)) :=
      (congrArg (fun x : Val => x + masked + (addr k <<< (5 : Nat))) s46fixed).trans
        (congrArg (fun y : Val => addr 112 + y + (addr k <<< (5 : Nat))) index)
    _ = addr (initialSize k) := by
      rw [shiftLow, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rfl

end Lantern.Proofs.X86_64.lantern_seen_size
