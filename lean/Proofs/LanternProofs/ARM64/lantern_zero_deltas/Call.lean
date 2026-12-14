import LanternProofs.ARM64.lantern_zero_deltas.Capacity

namespace Lantern.Proofs.ARM64.lantern_zero_deltas

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ZeroDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
attribute [local irreducible] count

abbrev savedLength (e : Env) := frame e + 16#64

def publish (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Arm64.Memory :=
  ((frameMem e).write64 (addr (a.list + 8)) 24).write64 (addr (a.list + 16)) (addr (count m a))

def callMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Arm64.Memory :=
  (publish e m a).write64 (savedLength e) (addr (8 * count m a))

abbrev afterOffset (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (capacityBranch e m a) 4 24).advancePC

abbrev afterPublish (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ((afterOffset e m a).setMem (publish e m a)).advancePC

abbrev afterStage (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  ((afterPublish e m a).setMem (callMem e m a)).advancePC

abbrev afterArg0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (afterStage e m a) 0 (savedLength e)).advancePC

abbrev atCall (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  (put (afterArg0 e m a) 1 (addr (a.list + 24))).advancePC

abbrev inLeaf (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) :=
  (put (atCall e m a) 30 (pc e 17)).setPC c

def callEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) : List Event :=
  [e.mkEvent (inst e c 11) (capacityBranch e m a), e.mkEvent (inst e c 12) (afterOffset e m a),
   e.mkEvent (inst e c 13) (afterPublish e m a), e.mkEvent (inst e c 14) (afterStage e m a),
   e.mkEvent (inst e c 15) (afterArg0 e m a), e.mkEvent (inst e c 16) (atCall e m a)]

theorem publishPerm (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Lantern.Reference.Address) :
    (publish e m a).perm p = e.state.mem.perm p := by
  simp only [publish, frameMem, perm_write64]

theorem callPerm (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Lantern.Reference.Address) :
    (callMem e m a).perm p = e.state.mem.perm p := by
  rw [callMem, perm_write64, publishPerm]

theorem callNoLazy (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Lantern.Reference.Address)
    (h : e.state.mem.isLazyFree p = false) : (callMem e m a).isLazyFree p = false :=
  isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _
    (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h))))

theorem layoutFits (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (hcap : sufficient m a) : Fits (a.list + 8) 8 ∧ Fits (a.list + 16) 8 ∧ Fits (a.list + 24) (8 * count m a) := by
  have hl := he.listFits
  unfold sufficient required at hcap
  unfold Fits at hl ⊢
  omega

theorem writeFits (m : Lantern.Reference.Memory) (a : Args) (hcap : sufficient m a)
    (off : Nat) (ho : off + 8 ≤ 24) {p : Lantern.Reference.Address} (hp : Within (a.list + off) 8 p) :
    writable m a p := by
  unfold sufficient required at hcap
  unfold writable
  unfold Within at hp ⊢
  omega

theorem permitWriteAfterWrite (m : Arm64.Memory) (p a v : BitVec 64) (n : Nat)
    (h : m.canWrite p n = true) : (m.write64 a v).canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  have ho : (m.write64 a v).allPerm (fun p => p.w && !p.x) p n =
      m.allPerm (fun p => p.w && !p.x) p n := by
    clear h
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, perm_write64, ih]
  rwa [ho]

theorem publishSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (hcap : sufficient m a) {p : Lantern.Reference.Address} (hp : ¬writable m a p) :
    (publish e m a).read8 p = (frameMem e).read8 p := by
  have hl := layoutFits m a he hcap
  unfold publish
  rw [read8_write64_outside _ _ hl.2.1 _ _ (fun h => hp (writeFits m a hcap 16 (by decide) h)),
    read8_write64_outside _ _ hl.1 _ _ (fun h => hp (writeFits m a hcap 8 (by decide) h))]

theorem stageAddress (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a) :
    (savedLength e).toNat = e.state.sp.toNat - 32 + 16 := by
  have hr := ha.stackRoom
  have hs := e.state.sp.isLt
  rw [BitVec.toNat_add, frameNat e m a ha]
  rw [show (16#64).toNat = 16 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem stageFits (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a) :
    Fits (savedLength e).toNat 8 := by
  have hr := ha.stackRoom
  have hs := e.state.sp.isLt
  unfold Fits
  rw [stageAddress e m a ha]
  omega

theorem stageStack (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a)
    {p : Lantern.Reference.Address} (hp : Within (savedLength e).toNat 8 p) : stack e p := by
  have hroom := ha.stackRoom
  unfold stack Within at *
  rw [stageAddress e m a ha] at hp
  rw [ha.stackBytes]
  omega

theorem callSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a) (he : Entry m a)
    (hcap : sufficient m a) {p : Lantern.Reference.Address} (hs : ¬stack e p) (hw : ¬writable m a p) :
    (callMem e m a).read8 p = e.state.mem.read8 p := by
  have eq : addr (savedLength e).toNat = savedLength e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h := read8_write64_outside (publish e m a) _ (stageFits e m a ha) (addr (8 * count m a)) p (fun h => hs (stageStack e m a ha h))
  rw [eq] at h
  exact h.trans ((publishSafe e m a he hcap hw).trans (frameSafe e m a ha hs))

theorem publishStep (p : Program) (s : State)
    (h₈ : s.mem.canWrite (reg s 1 + 8#64) 8 = true) (h₁₆ : s.mem.canWrite (reg s 1 + 16#64) 8 = true) :
    p.evalInst (.stp .W64 (r 4) (r 2) (.Offset (r 1) 8)) s =
      (s.setMem ((s.mem.write64 (reg s 1 + 8#64) (reg s 4)).write64
        (reg s 1 + 16#64) (reg s 2))).advancePC := by
  have hx : reg s 1 + 8#64 + 8#64 = reg s 1 + 16#64 := by rw [BitVec.add_assoc]; rfl
  change s.readReg64 (.gpr 1#5) + 8#64 + 8#64 = s.readReg64 (.gpr 1#5) + 16#64 at hx
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + 8#64) 8 = true at h₈
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + 16#64) 8 = true at h₁₆
  simp [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, r, argReg, reg, State.readReg, State.writeReg,
    Arm64.Memory.writeSized, hx, h₈, h₁₆]

theorem stageStep (p : Program) (s : State) (hs : s.spAligned = true)
    (hw : s.mem.canWrite (s.sp + 16#64) 8 = true) :
    p.evalInst (.str .X64 (r 3) (.Offset .sp 16)) s =
      (s.setMem (s.mem.write64 (s.sp + 16#64) (reg s 3))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, State.readReg, State.readReg64,
    State.writeReg, Arm64.Memory.writeSized, r, argReg, reg, hs, hw]

theorem frameAligned (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : Admitted e m a) :
    (frame e).toNat % 16 = 0 := by
  have hs := ha.spAligned
  have hr := ha.stackRoom
  rw [frameNat e m a ha]
  omega

theorem protectedCodeLoaded (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (_ha : Admitted e m a) {prog : Program} (h : prog.CodeLoaded e.state.mem)
    (after : Arm64.Memory) (pEq : ∀ p, after.perm p = e.state.mem.perm p)
    (lEq : ∀ p, e.state.mem.isLazyFree p = false → after.isLazyFree p = false)
    (rEq : ∀ i < prog.code.length, after.read8 (prog.base + addr i) = e.state.mem.read8 (prog.base + addr i)) :
    prog.CodeLoaded after := by
  unfold Program.CodeLoaded at *
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := h.2.2 i hi
  exact ⟨(rEq i hi).trans hr, (pEq _).trans hp, lEq _ hl⟩

theorem codeWithin (e : Env) (c : BitVec 64) (hm : Match e c) (h : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (i : Nat) (hi : i < e.prog.code.length) : image e (e.prog.base + addr i) := by
  have hbase : e.prog.base = e.base := by rw [hm.image]; rfl
  have hsize : e.prog.code.length = 92 := by rw [hm.image, ofWords_code_length]; rfl
  rw [hsize] at hi
  rw [hbase, image, Within, hm.textSize, BitVec.toNat_add]
  rw [hm.textSize] at h
  rw [show (addr i).toNat = i from Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem regPutSame (s : State) (n : Nat) (v : BitVec 64) (h : n < 31) :
    reg (put s n v) n = v :=
  writeReg64_readReg64_same _ _ (by intro hh; have h' := congrArg BitVec.toNat hh; simp [Nat.mod_eq_of_lt (by omega : n < 32)] at h'; omega) _

theorem regPutOther (s : State) (n k : Nat) (v : BitVec 64) (h : n < 32 ∧ k < 32 ∧ n ≠ k) :
    reg (put s n v) k = reg s k := by
  apply writeReg64_readReg64_diff
  intro hh
  have h' := congrArg BitVec.toNat hh
  simp [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2.1] at h'
  exact h.2.2 h'.symm

theorem regAdvance (s : State) (k : Nat) :
    reg s.advancePC k = reg s k := rfl

theorem regSetMem (s : State) (mem : Arm64.Memory) (k : Nat) :
    reg (s.setMem mem) k = reg s k := rfl

theorem callFromCapacity (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    {c : BitVec 64} (ha : Admitted e m a) (hm : Match e c)
    (hcap : sufficient m a)
    {f : State} {rest : List Event}
    (hrest : DWalk e.prog e.mkEvent 1 (inLeaf e m a c) f rest) :
    DWalk e.prog e.mkEvent 0 (capacityBranch e m a) f (callEvents e m a c ++ rest) := by
  have hl := frameCodeLoaded e m a ha ha.loaded (codeApart e m a ha c hm)
  have localImage (i : Nat) (hi : i < e.prog.code.length) := codeWithin e c hm ha.placed i hi
  have hl' : e.prog.CodeLoaded (publish e m a) :=
    protectedCodeLoaded e m a ha ha.loaded _ (publishPerm e m a)
      (fun _ h => isLazyFree_write64_false _ _ _ _
        (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h))))
      (fun i hi => (publishSafe e m a he hcap (fun hw => ha.dataApart _ hw (localImage i hi))).trans
        (frameSafe e m a ha (fun hs => (ha.stackApart _ hs).1 (localImage i hi))))
  have hl'' : e.prog.CodeLoaded (callMem e m a) :=
    protectedCodeLoaded e m a ha ha.loaded _ (callPerm e m a) (callNoLazy e m a)
      (fun i hi => callSafe e m a ha he hcap (fun hs => (ha.stackApart _ hs).1 (localImage i hi))
        (fun hw => ha.dataApart _ hw (localImage i hi)))
  have hp11 : (capacityBranch e m a).pc = pc e 11 := by
    unfold sufficient at hcap
    simp only [capacityBranch, ite_eq_right (Nat.not_lt.mpr hcap)]
    rfl
  have hp12 : (afterOffset e m a).pc = pc e 12 := pcAdvance e hp11
  have hp13 : (afterPublish e m a).pc = pc e 13 := pcAdvance e hp12
  have hp14 : (afterStage e m a).pc = pc e 14 := pcAdvance e hp13
  have hp15 : (afterArg0 e m a).pc = pc e 15 := pcAdvance e hp14
  have hp16 : (atCall e m a).pc = pc e 16 := pcAdvance e hp15
  have h4 : reg (afterOffset e m a) 4 = 24 := regPutSame _ _ _ (by decide)
  have hc1 : reg (capacityBranch e m a) 1 = addr a.list := by
    change reg (put (afterRequired e m a) 5 (addr a.extent)) 1 = _
    rw [regPutOther _ 5 1 _ (by decide)]
    change reg (put (afterShift e m a) 4 (addr (required m a))) 1 = _
    rw [regPutOther _ 4 1 _ (by decide)]
    change reg (put (countBranch e m a) 3 (addr (8 * count m a))) 1 = _
    rw [regPutOther _ 3 1 _ (by decide)]
    change reg (put (afterCount e m a) 3 (addr validatorLimit)) 1 = _
    rw [regPutOther _ 3 1 _ (by decide)]
    change reg (put (afterFrame e) 2 (addr (count m a))) 1 = _
    rw [regPutOther _ 2 1 _ (by decide)]
    change reg (put (savedFrame e) 29 (frame e)) 1 = _
    rw [regPutOther _ 29 1 _ (by decide)]
    exact ha.argRegs 1 (by simp [argsList])
  have hc2 : reg (capacityBranch e m a) 2 = addr (count m a) := by
    change reg (put (afterRequired e m a) 5 (addr a.extent)) 2 = _
    rw [regPutOther _ 5 2 _ (by decide)]
    change reg (put (afterShift e m a) 4 (addr (required m a))) 2 = _
    rw [regPutOther _ 4 2 _ (by decide)]
    change reg (put (countBranch e m a) 3 (addr (8 * count m a))) 2 = _
    rw [regPutOther _ 3 2 _ (by decide)]
    change reg (put (afterCount e m a) 3 (addr validatorLimit)) 2 = _
    rw [regPutOther _ 3 2 _ (by decide)]
    exact regPutSame _ 2 _ (by decide)
  have hc3 : reg (capacityBranch e m a) 3 = addr (8 * count m a) := by
    change reg (put (afterRequired e m a) 5 (addr a.extent)) 3 = _
    rw [regPutOther _ 5 3 _ (by decide)]
    change reg (put (afterShift e m a) 4 (addr (required m a))) 3 = _
    rw [regPutOther _ 4 3 _ (by decide)]
    exact regPutSame _ 3 _ (by decide)
  have hadd (i : Nat) : addr a.list + addr i = addr (a.list + i) := by simp only [addr, ← BitVec.ofNat_add]
  have hw (off : Nat) (ho : off + 8 ≤ 24) : (frameMem e).canWrite (addr (a.list + off)) 8 = true := by
    apply permitWriteAfterWrite
    apply permitWriteAfterWrite
    apply canWrite8_of_canWrite1
    intro j hj
    apply (ha.writePerm _ (writeFits m a hcap off ho _)).2
    have hf := he.listFits
    have hcc := hcap
    unfold Fits at hf
    unfold sufficient required at hcc
    have := addr_within_sub (base := a.list + off) (off := 0) (len := 8) (by omega) (by decide) hj
    simpa only [Nat.add_zero] using this
  have hp : e.prog.evalInst (inst e c 12) (afterOffset e m a) = afterPublish e m a := by
    change e.prog.evalInst (.stp .W64 (r 4) (r 2) (.Offset (r 1) 8)) (afterOffset e m a) = _
    have h1 : reg (afterOffset e m a) 1 = addr a.list := (regPutOther _ 4 1 _ (by decide)).trans hc1
    have h2 : reg (afterOffset e m a) 2 = addr (count m a) := (regPutOther _ 4 2 _ (by decide)).trans hc2
    have hw8 : (afterOffset e m a).mem.canWrite (reg (afterOffset e m a) 1 + 8#64) 8 = true := by
      rw [h1, show (8#64) = addr 8 from rfl, hadd]
      exact hw 8 (by decide)
    have hw16 : (afterOffset e m a).mem.canWrite (reg (afterOffset e m a) 1 + 16#64) 8 = true := by
      rw [h1, show (16#64) = addr 16 from rfl, hadd]
      exact hw 16 (by decide)
    rw [publishStep _ _ hw8 hw16, h1, h2, h4, show (8#64) = addr 8 from rfl,
      show (16#64) = addr 16 from rfl, hadd, hadd]
    rfl
  have hstage : e.prog.evalInst (inst e c 13) (afterPublish e m a) = afterStage e m a := by
    change e.prog.evalInst (.str .X64 (r 3) (.Offset .sp 16)) (afterPublish e m a) = _
    have hal : (afterPublish e m a).spAligned = true := by
      change ((frame e &&& 15#64) == 0#64) = true
      apply beq_iff_eq.mpr
      apply BitVec.eq_of_toNat_eq
      change ((frame e).toNat &&& 15) = 0
      rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact frameAligned e m a ha
    have hw : (afterPublish e m a).mem.canWrite ((afterPublish e m a).sp + 16#64) 8 = true := by
      change (publish e m a).canWrite (savedLength e) 8 = true
      apply permitWriteAfterWrite
      apply permitWriteAfterWrite
      apply permitWriteAfterWrite
      apply permitWriteAfterWrite
      exact frameCanWrite e m a ha 16 (by decide)
    rw [stageStep _ _ hal hw]
    have h3 : reg (afterPublish e m a) 3 = addr (8 * count m a) :=
      (regPutOther _ 4 3 _ (by decide)).trans hc3
    rw [h3]
    rfl
  have ha0 : e.prog.evalInst (inst e c 14) (afterStage e m a) = afterArg0 e m a := by
    change e.prog.evalInst (.addSubImm .W64 .ADD (r 0) .sp 16 false) (afterStage e m a) = _
    rw [moveFromSP]
    rfl
  have ha1 : e.prog.evalInst (inst e c 15) (afterArg0 e m a) = atCall e m a := by
    change e.prog.evalInst (.addSubImm .W64 .ADD (r 1) (r 1) 24 false) (afterArg0 e m a) = _
    rw [addImm]
    have h1 : reg (afterArg0 e m a) 1 = addr a.list := by
      simp only [afterArg0, regAdvance, regPutOther _ 0 1 _ (by decide),
        afterStage, regSetMem, afterPublish, afterOffset, regPutOther _ 4 1 _ (by decide), hc1]
    rw [h1]
    change (put (afterArg0 e m a) 1 (addr a.list + addr 24)).advancePC = _
    rw [hadd]
  have hcall : e.prog.evalInst (inst e c 16) (atCall e m a) = inLeaf e m a c := by
    change e.prog.evalInst (.bl (((callImm e.base c).signExtend 64) <<< 2)) (atCall e m a) = _
    simp only [Program.evalInst, execInstWithSvc, hp16, inLeaf]
    change ((atCall e m a).writeReg64 (.gpr 30#5) (pc e 16 + 4)).setPC
        (pc e 16 + ((callImm e.base c).signExtend 64 <<< 2)) = _
    rw [show pc e 16 + ((callImm e.base c).signExtend 64 <<< 2) = c from hm.calleePlacement]
    rw [show pc e 16 + 4 = pc e 17 by simp only [pc, BitVec.add_assoc]; rfl]
    rfl
  have hmove : e.prog.evalInst (inst e c 11) (capacityBranch e m a) = afterOffset e m a := by
    change e.prog.evalInst (.moveWide .W64 .MOVZ (r 4) 24 0) (capacityBranch e m a) = _
    rw [moveWide]
    rfl
  have p11 := (Prefix.nil e (capacityBranch e m a)).push ha.running (fetch e hm hl ⟨11, by decide⟩ hp11)
    hmove rfl rfl
  have p12 := p11.push ha.running (fetch e hm hl ⟨12, by decide⟩ hp12) hp rfl rfl
  have p13 := p12.push ha.running (fetch e hm hl' ⟨13, by decide⟩ hp13) hstage rfl rfl
  have p14 := p13.push ha.running (fetch e hm hl'' ⟨14, by decide⟩ hp14) ha0 rfl rfl
  have p15 := p14.push ha.running (fetch e hm hl'' ⟨15, by decide⟩ hp15) ha1 rfl rfl
  apply p15
  rw [← hcall] at hrest
  exact DWalk.step ha.running (fetch e hm hl'' ⟨16, by decide⟩ hp16) (fun h => Bool.noConfusion h.1) hrest

end Lantern.Proofs.ARM64.lantern_zero_deltas
