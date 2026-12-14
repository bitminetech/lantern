import LanternProofs.X86_64.lantern_merkle_add.Hash

/-! Digest copy and carry control flow for the relocated Merkle-add image. -/
namespace Lantern.Proofs.X86_64.lantern_merkle_add

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference
open Lantern.Reference.MerkleAdd

private abbrev setupCopyDst : Instr :=
  ⟨.lea .q .rcx { base := some .rsp, disp := 64#64 }, 5⟩

private abbrev setupCopySrc : Instr :=
  ⟨.lea .q .rax { base := some .rsp, disp := 96#64 }, 5⟩

set_option maxHeartbeats 1800000 in
/-- Copy the digest into the right half of the pair for the next carry iteration. -/
theorem copyDigest (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (layout : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (bound : e.bound = 864) (s : Cpu) (root : Root)
    (live : s.ms = none) (pc : s.rip = caller e + 0x86#64)
    (sp : s.regs.get .rsp = e.cpu.regs.get .rsp - 200#64)
    (loaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (digest : HoldsRoot s.mem.read ((e.cpu.regs.get .rsp - 200#64).toNat + 96) root) :
    let frame := e.cpu.regs.get .rsp - 200#64
    ∃ f tr,
      Run e.fetch s tr f ∧ tr.length = 6 ∧
      (∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      f.ms = none ∧ f.rip = caller e + 0xa2#64 ∧
      f.flags.df = s.flags.df ∧
      (∀ g, g ≠ .rcx → g ≠ .rax → f.regs.get g = s.regs.get g) ∧
      HoldsRoot f.mem.read (frame.toNat + 64) root ∧
      (∀ p, ¬Within (frame.toNat + 64) 32 p → f.mem.read p = s.mem.read p) ∧
      bytesLoaded (linkedBytes (shortDisp e)) (caller e) f.mem ∧
      (TraceSafe e m a (observe s (tr.map Prod.snd)) ∧
        publicView e s tr = ⟨[], [], [], 6⟩) := by
  intro frame
  have fits := adm.stackFits
  rw [bound] at fits
  have frameNat : frame.toNat = (e.cpu.regs.get .rsp).toNat - 200 :=
    addr_sub_eq _ 200 (by omega)
  have rangeInOuter := stack_sub_range (e := e) fits rfl bound
  have fromFrame (off : Nat) (h : off ≤ 128) :
      frame + BitVec.ofNat 64 off = addr (frame.toNat + off) := by
    apply BitVec.eq_of_toNat_eq
    rw [addr_add_eq frame off (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have fitsNode : Fits (frame.toNat + 64) 32 := by unfold Fits; omega
  have fitsDigest : Fits (frame.toNat + 96) 32 := by unfold Fits; omega
  have callerCode := (codeRanges e layout).1
  have place := layout.placed
  have order := layout.cryptoAfterCaller
  have callerFits : Fits (caller e).toNat 231 := by
    unfold caller Fits
    rw [addr_add_eq e.base e.entryOffset (by omega)]
    omega
  have codeApart : Apart (frame.toNat + 64) 32 (caller e).toNat 231 := by
    by_cases hle : (caller e).toNat + 231 ≤ frame.toNat + 64
    · exact Or.inr hle
    · apply Or.inl
      by_contra h
      simp only [not_le] at h hle
      let k := max (caller e).toNat (frame.toNat + 64)
      have kNat : (addr k).toNat = k := by
        unfold addr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at fitsNode callerFits; dsimp only [k]; omega)]
      have onStack : stack e (addr k) :=
        rangeInOuter _ (by rw [kNat]; dsimp only [k]; omega)
      have onCode : code e (addr k) :=
        callerCode _ (by unfold Within; rw [kNat]; dsimp only [k]; omega)
      exact (adm.stackApart _ onStack).1 onCode
  have fetchDst := callerFetch layout s 0x86 setupCopyDst loaded pc rfl (by decide) (by decide)
  obtain ⟨s1, dstStep⟩ : ∃ s1, s1 = X86.step setupCopyDst s := ⟨_, rfl⟩
  obtain ⟨live1, rip1, dst, regs1, mem1, df1, _⟩ :=
    dstStep ▸ step_lea_q .rcx { base := some .rsp, disp := 64#64 } live rfl
  have pc1 : s1.rip = caller e + 0x8b#64 := by rw [rip1, pc, BitVec.add_assoc]; rfl
  have fetchSrc := callerFetch layout s1 0x8b setupCopySrc (mem1 ▸ loaded) pc1 rfl (by decide) (by decide)
  obtain ⟨s2, srcStep⟩ : ∃ s2, s2 = X86.step setupCopySrc s1 := ⟨_, rfl⟩
  obtain ⟨live2, rip2, src, regs2, mem2, df2, _⟩ :=
    srcStep ▸ step_lea_q .rax { base := some .rsp, disp := 96#64 } live1 rfl
  have pc2 : s2.rip = caller e + 0x90#64 := by rw [rip2, pc1, BitVec.add_assoc]; rfl
  have dstAddr : s2.regs.get .rcx = addr (frame.toNat + 64) := by
    rw [regs2 .rcx (by decide), dst]
    change s.regs.get .rsp + (0#64) + 64#64 = _
    rw [BitVec.add_zero, sp]
    exact fromFrame 64 (by decide)
  have srcAddr : s2.regs.get .rax = addr (frame.toNat + 96) := by
    rw [src]
    change s1.regs.get .rsp + (0#64) + 96#64 = _
    rw [BitVec.add_zero, regs1 .rsp (by decide), sp]
    exact fromFrame 96 (by decide)
  obtain ⟨f, copiedTrace, ranCopy, liveF, pcF, regsF, flagsF, copied, untouched,
    loadF, steps, noCallCopy, stackCopy, readCopy, writeCopy⟩ :=
    runCopy32 e layout s2 0x90 .rax .rcx _ _ srcAddr dstAddr fitsDigest fitsNode
      live2 pc2 (mem2 ▸ mem1 ▸ loaded) (by decide) rfl rfl rfl rfl codeApart
  let tr := (s.rip, setupCopyDst) :: (s1.rip, setupCopySrc) :: copiedTrace
  refine ⟨f, tr, .step live fetchDst (dstStep ▸ .step live1 fetchSrc (srcStep ▸ ranCopy)),
    by simp [tr, steps], ?_, liveF, pcF, by rw [flagsF, df2, df1], ?_, ?_, ?_, loadF, ?_⟩
  · intro p hp
    simp only [tr, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact noCallCopy p hp
  · intro g hrcx hrax
    rw [regsF, regs2 g hrax, regs1 g hrcx]
  · intro i
    have hi : i.val < 32 := by have := i.isLt; simpa [ByteArray.size] using this
    unfold byteAt
    rw [copied i.val hi, mem2, mem1]
    exact digest i
  · intro p h
    rw [untouched p h, mem2, mem1]

  · have allCopyStack (off : Nat) (h1 : 64 ≤ off) (h2 : off + 32 ≤ 128) (w : Bool) :
        (([⟨w, addr (frame.toNat + off), 16⟩, ⟨w, addr (frame.toNat + off + 16), 16⟩]
          |>.flatMap DataAccess.addresses).filter
            (fun p => !decide (stack e p) && !decide (code e p))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨d, rfl | rfl, hp⟩ := hp
      all_goals
        have hit := dataAccess_addresses_within
          (by unfold Fits addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hp
        unfold Within addr at hit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hit
        have onStack := rangeInOuter p (by rw [frameNat] at hit; omega)
        simp [onStack]
    have read : fnDataBytes e false (observe s2 (copiedTrace.map Prod.snd)) = [] :=
      readCopy.trans (allCopyStack 96 (by decide) (by decide) false)
    have write : fnDataBytes e true (observe s2 (copiedTrace.map Prod.snd)) = [] :=
      writeCopy.trans (allCopyStack 64 (by decide) (by decide) true)
    have sp1 := (regs1 .rsp (by decide)).trans sp
    have sp2 := (regs2 .rsp (by decide)).trans sp1
    have stackAt (x : Cpu) (atFrame : x.regs.get .rsp = frame) :
        (e.cpu.regs.get .rsp + 8 - x.regs.get .rsp).toNat ≤ 864 := by
      rw [atFrame]
      exact localStackDepth _ _ fits.2 (by rw [frameNat]) (by rw [frameNat]; omega)
    have copyObs : observe s (tr.map Prod.snd) =
        [(s, setupCopyDst), (s1, setupCopySrc)] ++ observe s2 (copiedTrace.map Prod.snd) := by
      simp only [tr, List.map_cons, observe, ← dstStep, ← srcStep, List.cons_append, List.nil_append]
    have reads : fnDataBytes e false (observe s (tr.map Prod.snd)) = [] := by
      rw [copyObs, fnDataBytes_append, read]
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses,
        setupCopyDst, setupCopySrc]
    have writes : fnDataBytes e true (observe s (tr.map Prod.snd)) = [] := by
      rw [copyObs, fnDataBytes_append, write]
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses,
        setupCopyDst, setupCopySrc]
    have noCalls : calls e (observe s (tr.map Prod.snd)) = [] := by
      apply noCallsObserved
      intro p hp
      simp only [tr, List.mem_cons] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact noCallCopy p hp
    refine ⟨TraceSafe.ofNoData e m a _ reads writes noCalls ?_, ?_⟩
    · intro x hx
      simp only [tr, List.map_cons, observe, ← dstStep, ← srcStep, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact stackAt _ sp
      · exact stackAt _ sp1
      · exact stackAt _ ((stackCopy x hx).trans sp2)
    · have len : tr.length = 6 := by simp [tr, steps]
      unfold publicView
      dsimp only
      rw [reads, writes, noCalls, len]

private theorem step_shr_1 {s : Cpu} {len : Nat} (r : GPR) (h : s.ms = none) :
    let s1 := X86.step ⟨.shift .shr .q (.reg r) (.imm8 1#8), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs.get r = s.regs.get r >>> 1 ∧
    (∀ g, g ≠ r → s1.regs.get g = s.regs.get g) ∧
    s1.mem = s.mem ∧ s1.flags.df = s.flags.df ∧ s1.xmm = s.xmm := by
  have heq := X86.step_shift_reg_nonzero (s := s) .shr .q r 1#8 (len := len) (by simpa [Live] using h) (by decide)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · rw [Regs.get_set_same, getReg_q, Value.writeView, trunc_q]
    simp [Flags.shiftCount]
  · intro g hg; exact Regs.get_set_ne _ _ _ _ hg.symm
  · unfold Flags.shiftFlags; simp [Flags.shiftCount, Flags.fromResult]

private theorem step_cmp_q_imm {s : Cpu} {len : Nat} (r : GPR) (v : Val) (h : s.ms = none) :
    let s1 := X86.step ⟨.bin .cmp .q (.reg r) (.imm v), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len ∧
    s1.regs = s.regs ∧ s1.mem = s.mem ∧ s1.xmm = s.xmm ∧
    s1.flags.df = s.flags.df ∧
    s1.flags.cf = decide ((s.regs.get r).toNat < v.toNat) := by
  have heq := X86.step_cmp_reg_imm (s := s) .q r v (len := len) (by simpa [Live] using h)
  dsimp only
  rw [heq]
  refine ⟨h, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [Flags.sub, Flags.subCF, getReg_q, Value.uval]

private theorem step_jmp_inst {s : Cpu} {len : Nat} (d : Val) (h : s.ms = none)
    (hcan : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    let s1 := X86.step ⟨.jmp (.rel d), len⟩ s
    s1.ms = none ∧ s1.rip = s.rip + BitVec.ofNat 64 len + d ∧
    s1.regs = s.regs ∧ s1.mem = s.mem ∧ s1.flags = s.flags ∧ s1.xmm = s.xmm := by
  have heq := X86.step_jmp_rel (s := s) d (len := len) (by simpa [Live] using h) hcan
  dsimp only
  rw [heq]
  exact ⟨h, rfl, rfl, rfl, rfl, rfl⟩


private abbrev shiftSize : Instr := ⟨.shift .shr .q (.reg .rbp) (.imm8 1#8), 3⟩
private abbrev incrementLevel : Instr := ⟨.un .inc .q (.reg .r12), 3⟩
private abbrev compareLevel : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm 40#64), 4⟩
private abbrev repeatCarry : Instr := ⟨.jcc .b 0xffffffffffffff95#64, 2⟩
private abbrev finishCarry : Instr := ⟨.jmp (.rel 0x23#64), 2⟩

/-- The real loop back edge and the exhaustion path use the same update to
the size and level registers, and leave memory unchanged. -/
theorem advanceCarry (e : Env) (layout : HasLinkedCode e) (s : Cpu) (size level : Nat)
    (sizeFits : size < 2^64) (levelFits : level < MERKLE_DEPTH)
    (live : s.ms = none) (pc : s.rip = caller e + 0xa2#64)
    (loaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) s.mem)
    (sizeReg : s.regs.get .rbp = BitVec.ofNat 64 size)
    (levelReg : s.regs.get .r12 = BitVec.ofNat 64 level) :
    ∃ f tr,
      Run e.fetch s tr f ∧
      tr.length = (if level + 1 < MERKLE_DEPTH then 4 else 5) ∧
      (∀ p ∈ tr, isCall p.2 = false ∧ isReturn p.2 = false) ∧
      f.ms = none ∧
      f.rip = caller e + (if level + 1 < MERKLE_DEPTH then 0x43#64 else 0xd3#64) ∧
      f.regs.get .rbp = BitVec.ofNat 64 (size >>> 1) ∧
      f.regs.get .r12 = BitVec.ofNat 64 (level + 1) ∧
      (∀ g, g ≠ .rbp → g ≠ .r12 → f.regs.get g = s.regs.get g) ∧
      f.mem = s.mem ∧ f.flags.df = s.flags.df ∧
      (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) ∧
      fnDataBytes e false (observe s (tr.map Prod.snd)) = [] ∧
      fnDataBytes e true (observe s (tr.map Prod.snd)) = [] := by
  have fetchShift := callerFetch layout s 0xa2 shiftSize loaded pc rfl (by decide) (by decide)
  obtain ⟨s1, step1⟩ : ∃ s1, s1 = X86.step shiftSize s := ⟨_, rfl⟩
  obtain ⟨live1, ip1, shift1, regs1, mem1, df1, _⟩ := step1 ▸ step_shr_1 .rbp live
  have pc1 : s1.rip = caller e + 0xa5#64 := by rw [ip1, pc, BitVec.add_assoc]; rfl
  have size1 : s1.regs.get .rbp = BitVec.ofNat 64 (size >>> 1) := by
    rw [shift1, sizeReg]
    apply BitVec.eq_of_toNat_eq
    have hlt : size >>> 1 < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le size 1) sizeFits
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sizeFits,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have fetchInc := callerFetch layout s1 0xa5 incrementLevel (mem1 ▸ loaded) pc1 rfl (by decide) (by decide)
  obtain ⟨s2, step2⟩ : ∃ s2, s2 = X86.step incrementLevel s1 := ⟨_, rfl⟩
  obtain ⟨live2, ip2, inc2, regs2, mem2, df2, _⟩ := step2 ▸ step_inc_q .r12 live1
  have pc2 : s2.rip = caller e + 0xa8#64 := by rw [ip2, pc1, BitVec.add_assoc]; rfl
  have level2 : s2.regs.get .r12 = BitVec.ofNat 64 (level + 1) := by
    rw [inc2, regs1 .r12 (by decide), levelReg]
    apply BitVec.eq_of_toNat_eq
    unfold MERKLE_DEPTH at levelFits
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : Val).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have fetchCmp := callerFetch layout s2 0xa8 compareLevel (mem2 ▸ mem1 ▸ loaded) pc2 rfl (by decide) (by decide)
  obtain ⟨s3, step3⟩ : ∃ s3, s3 = X86.step compareLevel s2 := ⟨_, rfl⟩
  obtain ⟨live3, ip3, regs3, mem3, _, df3, cf3⟩ := step3 ▸ step_cmp_q_imm .r12 40#64 live2
  have pc3 : s3.rip = caller e + 0xac#64 := by rw [ip3, pc2, BitVec.add_assoc]; rfl
  have carry3 : Cc.eval .b s3.flags = decide (level + 1 < MERKLE_DEPTH) := by
    unfold MERKLE_DEPTH at levelFits ⊢
    simp only [Cc.eval, cf3, level2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : level + 1 < 2^64)]
  have fetchBranch := callerFetch layout s3 0xac repeatCarry
    (mem3 ▸ mem2 ▸ mem1 ▸ loaded) pc3 rfl (by decide) (by decide)
  have target3 : s3.rip + 2#64 + 0xffffffffffffff95#64 = caller e + 0x43#64 := by
    rw [pc3, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon3 : Cc.eval .b s3.flags = true →
      canonical (s3.rip + 2#64 + 0xffffffffffffff95#64) = true := by
    intro _
    rw [target3]
    exact (loaded.2 ⟨0x43, by rw [linkedBytes_size]; decide⟩).1
  obtain ⟨s4, step4⟩ : ∃ s4, s4 = X86.step repeatCarry s3 := ⟨_, rfl⟩
  obtain ⟨live4, ip4, regs4, mem4, flags4, _⟩ :=
    step4 ▸ step_jcc_inst .b 0xffffffffffffff95#64 live3 canon3
  have nextPc : s4.rip = caller e + (if level + 1 < MERKLE_DEPTH then 0x43#64 else 0xae#64) := by
    rw [ip4, carry3]
    by_cases h : level + 1 < MERKLE_DEPTH
    · simpa [h] using target3
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, pc3, BitVec.add_assoc]
      rfl
  have nextMem : s4.mem = s.mem := by rw [mem4, mem3, mem2, mem1]
  have nextDf : s4.flags.df = s.flags.df := by rw [flags4, df3, df2, df1]
  have nextSize : s4.regs.get .rbp = BitVec.ofNat 64 (size >>> 1) := by
    rw [regs4, regs3, regs2 .rbp (by decide), size1]
  have nextLevel : s4.regs.get .r12 = BitVec.ofNat 64 (level + 1) := by
    rw [regs4, regs3, level2]
  have nextRegs (g : GPR) (hSize : g ≠ .rbp) (hLevel : g ≠ .r12) :
      s4.regs.get g = s.regs.get g := by
    rw [regs4, regs3, regs2 g hLevel, regs1 g hSize]
  let bodyTrace := [(s.rip, shiftSize), (s1.rip, incrementLevel),
    (s2.rip, compareLevel), (s3.rip, repeatCarry)]
  have runPrefix : Run e.fetch s bodyTrace s4 :=
    .step live fetchShift (step1 ▸ .step live1 fetchInc (step2 ▸ .step live2 fetchCmp
      (step3 ▸ .step live3 fetchBranch (step4 ▸ .nil s4))))
  have prefixPlain : ∀ p ∈ bodyTrace, isCall p.2 = false ∧ isReturn p.2 = false := by
    intro p hp
    simp only [bodyTrace, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have bodyObs : observe s (bodyTrace.map Prod.snd) =
      [(s, shiftSize), (s1, incrementLevel), (s2, compareLevel), (s3, repeatCarry)] := by
    simp only [bodyTrace, List.map_cons, List.map_nil, observe, ← step1, ← step2, ← step3]
  have bodySp (x : Cpu × Instr) (hx : x ∈ observe s (bodyTrace.map Prod.snd)) :
      x.1.regs.get .rsp = s.regs.get .rsp := by
    rw [bodyObs] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact regs1 .rsp (by decide)
    · rw [regs2 .rsp (by decide), regs1 .rsp (by decide)]
    · rw [regs3, regs2 .rsp (by decide), regs1 .rsp (by decide)]
  have bodyData (b : Bool) : fnDataBytes e b (observe s (bodyTrace.map Prod.snd)) = [] := by
    rw [bodyObs]
    simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, operandAccess,
      shiftSize, incrementLevel, compareLevel, repeatCarry]
  by_cases again : level + 1 < MERKLE_DEPTH
  · refine ⟨s4, bodyTrace, runPrefix, by simp [again, bodyTrace], prefixPlain, live4,
      ?_, nextSize, nextLevel, nextRegs, nextMem, nextDf, bodySp, bodyData false, bodyData true⟩
    simpa [again] using nextPc
  · have pc4 : s4.rip = caller e + 0xae#64 := by simpa [again] using nextPc
    have fetchJump := callerFetch layout s4 0xae finishCarry (nextMem ▸ loaded)
      pc4 rfl (by decide) (by decide)
    have jump : s4.rip + 2#64 + 0x23#64 = caller e + 0xd3#64 := by
      rw [pc4, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have canon4 : canonical (s4.rip + 2#64 + 0x23#64) = true := by
      rw [jump]
      exact (loaded.2 ⟨0xd3, by rw [linkedBytes_size]; decide⟩).1
    obtain ⟨s5, step5⟩ : ∃ s5, s5 = X86.step finishCarry s4 := ⟨_, rfl⟩
    obtain ⟨live5, ip5, regs5, mem5, flags5, _⟩ := step5 ▸ step_jmp_inst 0x23#64 live4 canon4
    have runJump : Run e.fetch s4 [(s4.rip, finishCarry)] s5 :=
      .step live4 fetchJump (step5 ▸ .nil s5)
    refine ⟨s5, bodyTrace ++ [(s4.rip, finishCarry)], runPrefix.append runJump,
      by simp [again, bodyTrace], ?_, live5, ?_, regs5 ▸ nextSize, regs5 ▸ nextLevel,
      fun g hSize hLevel => regs5 ▸ nextRegs g hSize hLevel, mem5.trans nextMem,
      flags5 ▸ nextDf, ?_, ?_, ?_⟩
    · intro p hp
      rw [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact prefixPlain p hp
      · exact ⟨rfl, rfl⟩
    · simpa [again, ip5] using jump

    · intro x hx
      rw [List.map_append, observe_append, run_foldl_eq runPrefix] at hx
      simp only [List.map_cons, List.map_nil, observe, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact bodySp x hx
      · exact nextRegs .rsp (by decide) (by decide)
    · rw [List.map_append, observe_append, run_foldl_eq runPrefix, fnDataBytes_append, bodyData]
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, finishCarry, observe]
    · rw [List.map_append, observe_append, run_foldl_eq runPrefix, fnDataBytes_append, bodyData]
      simp [fnDataBytes, fnAccessList, fnAccessOf, fnDataAccesses, dataAccesses, finishCarry, observe]


private theorem sameU64 (m1 m2 : Mem) (p : Nat)
    (same : ∀ j < 8, m1.read (addr (p + j)) = m2.read (addr (p + j))) :
    u64At m1.read p = u64At m2.read p := by
  have readSame (off n : Nat) (bounded : off + n ≤ 8) :
      readLE m1.read (p + off) n = readLE m2.read (p + off) n := by
    induction n generalizing off with
    | zero => rfl
    | succ k ih =>
      unfold readLE
      have head : byteAt m1.read (p + off) = byteAt m2.read (p + off) :=
        congrArg UInt8.ofBitVec (same off (by omega))
      rw [head, Nat.add_assoc, ih (off + 1) (by omega)]
  exact readSame 0 8 (by decide)

def evenView (e : Env) (a : Args) (level : Nat) (more : Bool) : PublicView :=
  ⟨frontierBytes e a level false, [], ["lantern_sha256_short", "crypto_sha256"],
    14 + 64 + 17 + Crypto.X86_64.callSteps 64 + (if more then 10 else 20)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- An even carry either re-establishes the loop invariant for the next level,
or exhausts the frontier and returns the unchanged branch and new count. -/
theorem runEvenCarry (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (entry : spec.entry m a) (layout : HasLinkedCode e)
    (adm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (bound : e.bound = 864) (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat)
    (node : Root) (s : Cpu) (inv : LoopState e m a branch size level rem node s)
    (even : size % 2 = 0) :
    if 1 < rem then
      ∃ f tr, Run e.fetch s tr f ∧
        (∀ tail, closes 0 (tr ++ tail) = closes 0 tail) ∧
        tr.length ≤ 14 + 64 + 17 + Crypto.X86_64.callSteps 64 + 10 ∧
        TraceSafe e m a (observe s (tr.map Prod.snd)) ∧
        publicView e s tr = evenView e a level true ∧
        LoopState e m a branch (size / 2) (level + 1) (rem - 1)
          (EthLib.Consensus.DepositMerkleTree.hashPair branch[level]! node) f
    else
      ∃ f tr, Run e.fetch s tr f ∧ closes 0 tr = true ∧ Returned e f ∧ f.ms = none ∧
        f.regs.get .rax = 0#64 ∧ HoldsU64 f.mem.read a.tree (expectedSize m a.tree) ∧
        (∀ i : Fin MERKLE_DEPTH, HoldsRoot f.mem.read (a.tree + 8 + 32 * i.val) branch[i]) ∧
        (∀ p, ¬Within a.tree TREE_BYTES p → ¬stack e p → f.mem.read p = e.cpu.mem.read p) ∧
        tr.length ≤ 14 + 64 + 17 + Crypto.X86_64.callSteps 64 + 20 ∧
        TraceSafe e m a (observe s (tr.map Prod.snd)) ∧
        publicView e s tr = evenView e a level false := by
  have levelRem := inv.level_rem
  have remPos := inv.rem_pos
  have levelFits : level < MERKLE_DEPTH := by omega
  have fit := entry.2.1
  unfold Fits at fit
  obtain ⟨mid, hashTrace, hash⟩ := runEvenToDigest e m a entry layout adm bound
    branch size level rem node s inv even
  let frame := e.cpu.regs.get .rsp - 200#64
  have fits := adm.stackFits
  rw [bound] at fits
  have frameNat : frame.toNat = (e.cpu.regs.get .rsp).toNat - 200 :=
    addr_sub_eq _ 200 (by omega)
  have nestedFit : 656 ≤ frame.toNat := by omega
  have writesOnStack (p : Val) (h : Within (frame.toNat - 656) 784 p) : stack e p := by
    refine stack_sub_range (e := e) fits rfl bound p ?_
    unfold Within at h
    rw [frameNat, Nat.sub_sub] at h
    refine ⟨h.1, h.2.trans_le ?_⟩
    have lo : 856 ≤ (e.cpu.regs.get .rsp).toNat := by omega
    calc
      (e.cpu.regs.get .rsp).toNat - 856 + 784 ≤ (e.cpu.regs.get .rsp).toNat - 856 + 856 :=
        Nat.add_le_add_left (by decide) _
      _ = (e.cpu.regs.get .rsp).toNat := Nat.sub_add_cancel lo
      _ ≤ (e.cpu.regs.get .rsp).toNat + 8 := Nat.le_add_right ..
  have widePreserved (p : Val) (h : ¬Within (frame.toNat - 656) 784 p) :
      mid.mem.read p = s.mem.read p := by
    refine hash.preserved p ?_ ?_ ?_
    · change ¬Within (frame.toNat + 32) 32 p
      unfold Within at *
      omega
    · change ¬Within (frame.toNat + 96) 32 p
      unfold Within at *
      omega
    · change ¬Within (frame.toNat - 656) 656 p
      unfold Within at *
      omega
  have codePreserved (p : Val) (codeHere : code e p) : mid.mem.read p = s.mem.read p :=
    widePreserved p (fun h => (adm.stackApart _ (writesOnStack p h)).1 codeHere)
  have midLoaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) mid.mem :=
    bytesLoaded_preserved (fun p h => codePreserved p ((codeRanges e layout).1 p
      (by rwa [linkedBytes_size] at h))) inv.loadCaller
  obtain ⟨copied, copyTrace, copyRun, copySteps, copyPlain, copyLive, copyPC, copyDirection,
    copyRegs, copyNode, copyPreserved, copyLoaded, copySafe, copyView⟩ :=
    copyDigest e m a layout adm bound mid _ hash.live hash.rip hash.rsp midLoaded hash.digestWritten
  have copySaved (g : GPR) (saved : g ∈ sysvCalleeSaved) :
      copied.regs.get g = s.regs.get g := by
    have distinct : g ≠ .rcx ∧ g ≠ .rax := by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at saved
      rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [copyRegs g distinct.1 distinct.2, hash.saved g saved]
  have copySize : copied.regs.get .rbp = BitVec.ofNat 64 size :=
    (copySaved .rbp (by simp [sysvCalleeSaved])).trans inv.rbp
  have copyLevel : copied.regs.get .r12 = BitVec.ofNat 64 level :=
    (copySaved .r12 (by simp [sysvCalleeSaved])).trans inv.r12
  obtain ⟨next, advanceTrace, advanceRun, advanceSteps, advancePlain, nextLive, nextPC,
    nextSize, nextLevel, advanceRegs, nextMem, advanceDf, advanceSp, advanceRead, advanceWrite⟩ :=
    advanceCarry e layout copied size level inv.size_lt levelFits copyLive copyPC copyLoaded
      copySize copyLevel
  have nextDirection : next.flags.df = false := by rw [advanceDf, copyDirection, hash.direction]
  have nextSP : next.regs.get .rsp = frame := by
    rw [advanceRegs .rsp (by decide) (by decide), copyRegs .rsp (by decide) (by decide), hash.rsp]
  have preserved (p : Val) (h : ¬Within (frame.toNat - 656) 784 p) :
      next.mem.read p = s.mem.read p := by
    have awayCopy : ¬Within (frame.toNat + 64) 32 p := by
      unfold Within at *
      omega
    rw [nextMem, copyPreserved p awayCopy]
    exact widePreserved p h
  have nonstack (p : Val) (h : ¬stack e p) : next.mem.read p = s.mem.read p :=
    preserved p (fun hw => h (writesOnStack p hw))
  have nextOutside (p : Val) (nt : ¬Within a.tree TREE_BYTES p) (ns : ¬stack e p) :
      next.mem.read p = e.cpu.mem.read p :=
    (nonstack p ns).trans (inv.outsideOk p nt ns)
  have codeSame (p : Val) (h : code e p) : next.mem.read p = s.mem.read p :=
    nonstack p (fun ns => (adm.stackApart _ ns).1 h)
  have treeSame (p : Val) (h : Within a.tree TREE_BYTES p) : next.mem.read p = s.mem.read p :=
    nonstack p (fun ns => (adm.stackApart _ ns).2.2 h)
  have treeAt (off : Nat) (h : off < TREE_BYTES) : Within a.tree TREE_BYTES (addr (a.tree + off)) := by
    unfold addr Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have nextCount : HoldsU64 next.mem.read a.tree (expectedSize m a.tree) := by
    refine ⟨inv.treeSize.1, (sameU64 next.mem s.mem a.tree ?_).trans inv.treeSize.2⟩
    intro j hj
    exact treeSame _ (treeAt j (by unfold TREE_BYTES MERKLE_DEPTH; omega))
  have nextBranch (i : Fin MERKLE_DEPTH) :
      HoldsRoot next.mem.read (a.tree + 8 + 32 * i.val) branch[i] := by
    apply holdsRoot_congr (m₁ := s.mem.read) _ (inv.branchOk i)
    intro j hj
    simpa only [Nat.add_assoc] using (treeSame _ (treeAt (8 + 32 * i.val + j) (by
      have hi := i.isLt
      unfold TREE_BYTES MERKLE_DEPTH at *
      omega))).symm
  have nextSlots (off : Nat) (lo : 128 ≤ off) (hi : off + 8 ≤ 208) :
      next.mem.readSize .q (frame + BitVec.ofNat 64 off) =
        s.mem.readSize .q (frame + BitVec.ofNat 64 off) := by
    have offsetNat : (frame + BitVec.ofNat 64 off).toNat = frame.toNat + off :=
      addr_add_eq _ _ (by omega)
    apply readSize_q_congr (by unfold Fits; rw [offsetNat]; omega)
    intro j hj
    apply preserved
    unfold Within
    rw [addr_add_eq _ j (by rw [offsetNat]; omega), offsetNat]
    omega
  have nextReturn : next.mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    have h := nextSlots 200 (by decide) (by decide)
    rw [show frame + 200#64 = e.cpu.regs.get .rsp from rsp_sub_add_eq _ 200] at h
    exact h.trans inv.retSlot
  have saveRbx := (nextSlots 192 (by decide) (by decide)).trans inv.savedRbx
  have saveRbp := (nextSlots 184 (by decide) (by decide)).trans inv.savedRbp
  have saveR12 := (nextSlots 176 (by decide) (by decide)).trans inv.savedR12
  have saveR13 := (nextSlots 168 (by decide) (by decide)).trans inv.savedR13
  have saveR14 := (nextSlots 160 (by decide) (by decide)).trans inv.savedR14
  have saveR15 := (nextSlots 152 (by decide) (by decide)).trans inv.savedR15
  have aCopy := Run.append copyRun advanceRun
  let trace := hashTrace ++ (copyTrace ++ advanceTrace)
  have run : Run e.fetch s trace next := hash.run.append aCopy
  have advanceSafe : TraceSafe e m a (observe copied (advanceTrace.map Prod.snd)) := by
    apply TraceSafe.ofNoData e m a _ advanceRead advanceWrite
      (noCallsObserved e copied advanceTrace advancePlain)
    intro x hx
    rw [advanceSp x hx, copyRegs .rsp (by decide) (by decide), hash.rsp]
    exact localStackDepth _ _ fits.2 (by rw [frameNat]) (by rw [frameNat]; omega)
  have safe : TraceSafe e m a (observe s (trace.map Prod.snd)) :=
    hash.observed.1.runAppend hash.run (copySafe.runAppend copyRun advanceSafe)
  have balanced (tail : List (Val × Instr)) : closes 0 (trace ++ tail) = closes 0 tail := by
    dsimp only [trace]
    rw [List.append_assoc, hash.balanced, List.append_assoc, closesPlain copyPlain,
      closesPlain advancePlain]
  have nextLoaded : bytesLoaded (linkedBytes (shortDisp e)) (caller e) next.mem :=
    nextMem ▸ copyLoaded
  have hashView : publicView e s hashTrace =
      ⟨frontierBytes e a level false, [], ["lantern_sha256_short", "crypto_sha256"],
        14 + 64 + 17 + Crypto.X86_64.callSteps 64⟩ := by
    simp [publicView, hash.observed.2.1, hash.observed.2.2.1, hash.observed.2.2.2, hash.steps]
  have advanceView : publicView e copied advanceTrace =
      ⟨[], [], [], (if level + 1 < MERKLE_DEPTH then 4 else 5)⟩ := by
    simp [publicView, advanceRead, advanceWrite, advanceSteps,
      noCallsObserved e copied advanceTrace advancePlain]
  have views : publicView e s trace =
      (publicView e s hashTrace).append
        ((publicView e mid copyTrace).append (publicView e copied advanceTrace)) := by
    unfold trace
    rw [publicView_append hash.run, publicView_append copyRun]
  have hashSteps := Nat.le_of_eq hash.steps
  have shortLength : (lantern_sha256_short.linkedBytes (cryptoDisp e)).size = 69 := Array.size_ofFn
  by_cases more : 1 < rem
  · have moreLevel : level + 1 < MERKLE_DEPTH := by omega
    rw [ite_eq_left more]
    refine ⟨next, trace, run, balanced, ?_, safe, ?_, {
      rem_pos := by omega
      level_rem := by omega
      size_lt := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) inv.size_lt
      live := nextLive
      rip := by simpa [moreLevel] using nextPC
      rsp := nextSP
      rbx := by rw [advanceRegs .rbx (by decide) (by decide), copySaved .rbx (by simp [sysvCalleeSaved]), inv.rbx]
      rbp := by simpa [Nat.shiftRight_eq_div_pow] using nextSize
      r12 := nextLevel
      df := nextDirection
      retSlot := nextReturn
      savedRbx := saveRbx
      savedRbp := saveRbp
      savedR12 := saveR12
      savedR13 := saveR13
      savedR14 := saveR14
      savedR15 := saveR15
      loadCaller := nextLoaded
      loadSha := bytesLoaded_preserved (fun p h => codeSame p ((codeRanges e layout).2.1 p
        (by rwa [shortLength] at h))) inv.loadSha
      loadCrypto := shaLoaded_preserved (fun p h => codeSame p ((codeRanges e layout).2.2 p h)) ?_ inv.loadCrypto
      lengthOk := (sameU64 next.mem s.mem (frame.toNat + 128) ?_).trans inv.lengthOk
      treeSize := nextCount
      nodeOk := nextMem ▸ copyNode
      branchOk := nextBranch
      outsideOk := nextOutside }⟩
    · simp only [trace, List.length_append, copySteps, advanceSteps, moreLevel, ↓reduceIte]
      omega
    · rw [views, hashView, copyView, advanceView]
      simp [evenView, PublicView.append, moreLevel, Nat.add_assoc]
    · have placed := layout.placed
      have order := layout.cryptoAfterCaller
      unfold crypto
      rw [addr_add_eq _ _ (by omega)]
      omega
    · intro j hj
      apply preserved
      unfold Within addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · have exhausted : ¬level + 1 < MERKLE_DEPTH := by omega
    have exitPC : next.rip = caller e + 0xd3#64 := by simpa [exhausted] using nextPC
    obtain ⟨f, tail, tailRun, tailClosed, returned, live, mem, status, tailSteps, tailStack, tailReads, tailWrites, tailCalls⟩ :=
      runEpilogue e m a layout adm bound next nextLive exitPC nextSP nextDirection nextLoaded
        nextReturn saveRbx saveRbp saveR12 saveR13 saveR14 saveR15
    rw [ite_eq_right more]
    refine ⟨f, trace ++ tail, run.append tailRun, (balanced tail).trans tailClosed,
      returned, live, status, mem ▸ nextCount, fun i => mem ▸ nextBranch i, ?_, ?_, ?_, ?_⟩
    · intro p nt ns
      rw [mem]
      exact nextOutside p nt ns
    · simp only [trace, List.length_append, copySteps, advanceSteps, exhausted, ↓reduceIte,
        tailSteps]
      omega

    · apply safe.runAppend run
      apply TraceSafe.ofNoData e m a _ tailReads tailWrites tailCalls
      intro x hx
      obtain ⟨lo, hi⟩ := tailStack x hx
      exact localStackDepth _ _ fits.2 lo hi

    · have tailView : publicView e next tail = ⟨[], [], [], 9⟩ := by
        simp [publicView, tailReads, tailWrites, tailCalls, tailSteps]
      rw [publicView_append run, views, hashView, copyView, advanceView, tailView]
      simp [evenView, PublicView.append, exhausted, Nat.add_assoc]

end Lantern.Proofs.X86_64.lantern_merkle_add
