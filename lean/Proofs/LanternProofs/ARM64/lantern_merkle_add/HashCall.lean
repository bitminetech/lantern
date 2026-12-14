import LanternProofs.ARM64.lantern_merkle_add.EvenPrefix
import LanternProofs.ARM64.lantern_merkle_add.MemoryMetadata

/-! Stage the three pointer arguments and call the linked SHA wrapper. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

private def argAdd (r : BitVec 5) (imm : BitVec 12) : Arm64.Instr :=
  .addSubImm .W64 .ADD (.gpr r) .sp imm false

private def setArg (s : Arm64.State) (r : BitVec 5) (imm : BitVec 12) : Arm64.State :=
  (s.writeReg64 (.gpr r) (s.sp + imm.zeroExtend 64)).advancePC

private theorem evalArg (e : Contract.Env) (layout : HasLinkedCode e)
    (s : Arm64.State) (r : BitVec 5) (imm : BitVec 12) :
    e.prog.evalInst (argAdd r imm) s = setArg s r imm := by
  rw [layout.program, linkedProg, evalInst_ofWords]
  exact exec_addSub_add_noflags (.gpr r) .sp imm s

private theorem setArg_keep (s : Arm64.State) (r rr : BitVec 5) (imm : BitVec 12) (h : rr ≠ r) :
    (setArg s r imm).readReg64 (.gpr rr) = s.readReg64 (.gpr rr) :=
  writeReg64_readReg64_diff _ _ _ _ h

private theorem setArg_val (s : Arm64.State) (r : BitVec 5) (imm : BitVec 12) (hne : r ≠ 31#5) :
    (setArg s r imm).readReg64 (.gpr r) = s.sp + imm.zeroExtend 64 :=
  writeReg64_readReg64_same s r hne _

def callSetupEvents (e : Contract.Env) (sp : BitVec 64) : List Event :=
  [evNoMem (caller e) 27 sp, evNoMem (caller e) 28 sp, evNoMem (caller e) 29 sp,
   evNoMem (caller e) 30 sp (some e.base)]

theorem runCallSetup (e : Contract.Env) (layout : HasLinkedCode e) (s : Arm64.State)
    (hcl : e.prog.CodeLoaded s.mem) (hpc : s.pc = caller e + 108#64)
    (hrun : s.status = .Running) :
    ∃ f, DWalkSeg e.prog e.mkEvent 0 1 s f (callSetupEvents e s.sp) ∧
      f.mem = s.mem ∧ f.sp = s.sp ∧ f.status = .Running ∧ f.pc = e.base ∧
      f.readReg64 (.gpr 0#5) = s.sp + 96#64 ∧
      f.readReg64 (.gpr 1#5) = s.sp + 192#64 ∧
      f.readReg64 (.gpr 2#5) = s.sp + 160#64 ∧
      f.readReg64 (.gpr 30#5) = caller e + 124#64 ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 29 →
        f.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  let s1 := setArg s 0#5 96#12
  let s2 := setArg s1 1#5 192#12
  let s3 := setArg s2 2#5 160#12
  let f := (s3.writeReg64 (.gpr 30#5) (caller e + 124#64)).setPC e.base
  have hpc1 : s1.pc = caller e + 112#64 := by change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have hpc2 : s2.pc = caller e + 116#64 := by change s1.pc + 4#64 = _; rw [hpc1]; bv_omega
  have hpc3 : s3.pc = caller e + 120#64 := by change s2.pc + 4#64 = _; rw [hpc2]; bv_omega
  have fetch0 : e.prog.fetchMem s.mem s.pc = some (argAdd 0#5 96#12) := by
    rw [hpc]
    exact (fetchCaller layout s hcl ⟨27, by decide⟩).trans (by change Arm64.decode 0x910183e0#32 = _; rfl)
  have fetch1 : e.prog.fetchMem s1.mem s1.pc = some (argAdd 1#5 192#12) := by
    rw [hpc1]
    exact (fetchCaller layout s hcl ⟨28, by decide⟩).trans (by change Arm64.decode 0x910303e1#32 = _; rfl)
  have fetch2 : e.prog.fetchMem s2.mem s2.pc = some (argAdd 2#5 160#12) := by
    rw [hpc2]
    exact (fetchCaller layout s hcl ⟨29, by decide⟩).trans (by change Arm64.decode 0x910283e2#32 = _; rfl)
  let bl : Arm64.Instr := .bl ((shortImm e).signExtend 64 <<< 2)
  have hc := stepCall layout s3 (show e.prog.CodeLoaded s3.mem from hcl) hpc3
  have fetch3 : e.prog.fetchMem s3.mem s3.pc = some bl := hc.1
  have eval3 : e.prog.evalInst bl s3 = f := hc.2
  have walk : DWalkSeg e.prog e.mkEvent 0 1 s f
      [e.mkEvent (argAdd 0#5 96#12) s, e.mkEvent (argAdd 1#5 192#12) s1,
       e.mkEvent (argAdd 2#5 160#12) s2, e.mkEvent bl s3] := by
    refine .step hrun fetch0 (by simp [argAdd, isReturn]) ?_
    rw [evalArg e layout]; change DWalkSeg e.prog e.mkEvent 0 1 s1 f _
    refine .step hrun fetch1 (by simp [argAdd, isReturn]) ?_
    rw [evalArg e layout]; change DWalkSeg e.prog e.mkEvent 0 1 s2 f _
    refine .step hrun fetch2 (by simp [argAdd, isReturn]) ?_
    rw [evalArg e layout]; change DWalkSeg e.prog e.mkEvent 0 1 s3 f _
    refine .step hrun fetch3 (by simp [bl, isReturn]) ?_
    rw [eval3]; exact .refl 1 f
  have htrace : [e.mkEvent (argAdd 0#5 96#12) s, e.mkEvent (argAdd 1#5 192#12) s1,
       e.mkEvent (argAdd 2#5 160#12) s2, e.mkEvent bl s3] = callSetupEvents e s.sp := by
    rw [layout.event]
    have hsp1 : s1.sp = s.sp := rfl
    have hsp2 : s2.sp = s.sp := rfl
    have hsp3 : s3.sp = s.sp := rfl
    simp only [callSetupEvents, evNoMem, argAdd, bl, lantern_sha256_short.mkEvent,
      dataAccesses, hpc, hpc1, hpc2, hpc3, hsp1, hsp2, hsp3]
    rw [shortTarget layout]
  rw [htrace] at walk
  have keep (r : BitVec 5) (h : r ≠ 30#5) :
      f.readReg64 (.gpr r) = s3.readReg64 (.gpr r) := writeReg64_readReg64_diff _ _ _ _ h
  refine ⟨f, walk, rfl, rfl, hrun, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keep _ (by decide)]; change (setArg s2 2#5 160#12).readReg64 _ = _
    rw [setArg_keep _ _ _ _ (by decide)]; change (setArg s1 1#5 192#12).readReg64 _ = _
    rw [setArg_keep _ _ _ _ (by decide)]; exact setArg_val s _ _ (by decide)
  · rw [keep _ (by decide)]; change (setArg s2 2#5 160#12).readReg64 _ = _
    rw [setArg_keep _ _ _ _ (by decide)]; exact setArg_val s1 _ _ (by decide)
  · rw [keep _ (by decide)]; exact setArg_val s2 _ _ (by decide)
  · exact writeReg64_readReg64_same s3 30#5 (by decide) _
  · intro r h18 h29
    have hne (k : BitVec 5) (hk : k.toNat < 18 ∨ 29 < k.toNat) : r ≠ k := by
      intro heq; subst k; omega
    rw [keep _ (hne 30#5 (by decide))]
    change (setArg s2 2#5 160#12).readReg64 _ = _
    rw [setArg_keep _ _ _ _ (hne 2#5 (by decide))]
    change (setArg s1 1#5 192#12).readReg64 _ = _
    rw [setArg_keep _ _ _ _ (hne 1#5 (by decide))]
    exact setArg_keep s _ _ _ (hne 0#5 (by decide))


set_option maxRecDepth 2048 in
private theorem short_admission
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (s : Arm64.State)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hsl : (shortProg e).CodeLoaded s.mem)
    (hsp : s.sp = e.state.sp - 208#64)
    (hrun : s.status = .Running) (hpc : s.pc = e.base)
    (h0 : s.readReg64 (.gpr 0#5) = s.sp + 96#64)
    (h1 : s.readReg64 (.gpr 1#5) = s.sp + 192#64)
    (h2 : s.readReg64 (.gpr 2#5) = s.sp + 160#64)
    (hlen : HoldsU64 (fun p => s.mem.read8 p) (s.sp.toNat + 192) 64)
    (hp : ∀ p, s.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false)) :
    let mS : Lantern.Reference.Memory := fun p => s.mem.read8 p
    let aS := shortArgs s.sp
    Lantern.Reference.Sha256Short.entry mS aS ∧
      Admissible (Lantern.Reference.Sha256Short.argsList aS) 560
        (Lantern.Reference.Sha256Short.readable mS aS)
        (Lantern.Reference.Sha256Short.writable mS aS) (shortEnv e s) mS := by
  intro mS aS
  have hroom := hadm.stackRoom
  have hal := hadm.spAligned
  have hsn : s.sp.toNat = e.state.sp.toNat - 208 := by rw [hsp, bv_sub_toNat (by omega)]
  have hsf : s.sp.toNat + 200 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hlen' : u64At mS (s.sp.toNat + 192) = 64 := hlen.2
  have haCount : aS.byteCount mS = 64 := hlen'
  have readFit {p} (hr : Lantern.Reference.Sha256Short.readable mS aS p) :
      s.sp.toNat + 96 ≤ p.toNat ∧ p.toNat < s.sp.toNat + 200 := by
    unfold Lantern.Reference.Sha256Short.readable at hr
    rw [haCount] at hr
    dsimp only [aS, shortArgs] at hr
    rcases hr with h | h <;> exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  have writeFit {p} (hw : Lantern.Reference.Sha256Short.writable mS aS p) :
      s.sp.toNat + 96 ≤ p.toNat ∧ p.toNat < s.sp.toNat + 200 := by
    unfold Lantern.Reference.Sha256Short.writable at hw
    dsimp only [aS, shortArgs] at hw
    exact ⟨by have := hw.1; omega, by have := hw.2; omega⟩
  have stackFit {p} (hs : stack (shortEnv e s) p) : stack e p := by
    have lo := hs.1
    have hi := hs.2
    change s.sp.toNat - 560 ≤ p.toNat at lo
    change p.toNat < s.sp.toNat at hi
    exact stack_of_sub_range e hadm.stackBytes p (by omega) (by omega)
  have dataFit {p : BitVec 64} (h : s.sp.toNat + 96 ≤ p.toNat ∧ p.toNat < s.sp.toNat + 200) :
      stack e p := by
    exact stack_of_sub_range e hadm.stackBytes p (by omega) (by omega)
  have perm {p} (hs : stack e p) : s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
    have hout := hadm.stackPerm p hs
    have hpp := hp p
    simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
      Arm64.Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hout ⊢
    rw [hpp.1]
    exact ⟨⟨hout.1.1, hpp.2 hout.1.2⟩, hout.2⟩
  refine ⟨shortEntry s.sp mS (by omega) hsf hlen', ?_⟩
  have hpcShort : s.pc = e.base + BitVec.ofNat 64 0 := by simpa using hpc
  refine
    { loaded := hsl
      placed := hadm.placed
      running := hrun
      pc := hpcShort
      memory := fun _ => rfl
      argCount := by change 3 ≤ 8; decide
      argRegs := ?_
      argFit := ?_
      spAligned := by change s.sp.toNat % 16 = 0; omega
      stackBytes := rfl
      stackRoom := by change 560 ≤ s.sp.toNat; omega
      stackApart := ?_
      dataApart := ?_
      stackPerm := fun _ hs => perm (stackFit hs)
      readPerm := fun _ hp => (perm (dataFit (readFit hp))).1
      writePerm := fun _ hp => perm (dataFit (writeFit hp)) }
  · intro i hi
    have hi3 : i < 3 := hi
    have ha0 : s.sp + 96#64 = addr (s.sp.toNat + 96) := by
      apply BitVec.eq_of_toNat_eq; rw [bv_add_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ha1 : s.sp + 192#64 = addr (s.sp.toNat + 192) := by
      apply BitVec.eq_of_toNat_eq; rw [bv_add_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ha2 : s.sp + 160#64 = addr (s.sp.toNat + 160) := by
      apply BitVec.eq_of_toNat_eq; rw [bv_add_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    interval_cases i
    · exact h0.trans ha0
    · exact h1.trans ha1
    · exact h2.trans ha2
  · intro ptr hptr
    change ptr ∈ [s.sp.toNat + 96, s.sp.toNat + 192, s.sp.toNat + 160] at hptr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hptr
    rcases hptr with rfl | rfl | rfl <;> omega
  · intro p hs
    have upper : p.toNat < s.sp.toNat := hs.2
    exact ⟨(hadm.stackApart p (stackFit hs)).1,
      fun hr => by have := (readFit hr).1; omega,
      fun hw => by have := (writeFit hw).1; omega⟩
  · intro p hw
    exact (hadm.stackApart p (dataFit (writeFit hw))).1


theorem dwalk_to_seg {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d0 d : Nat} {s t : Arm64.State} {evs : List Event}
    (w : DWalk prog mkEv d0 s t evs) :
    DWalkSeg prog mkEv (d0 + (d + 1)) d s t evs := by
  induction w with
  | last r f ir _ =>
    refine .step r f (by omega) ?_
    rw [depthAfter_ret _ ir, show 0 + (d + 1) - 1 = d by omega]
    exact .refl d _
  | @step d0 s t i evs r f inner _ ih =>
    refine .step r f (by omega) ?_
    rw [depthAfter_shift i d0 (d + 1) inner]
    exact ih

set_option maxRecDepth 2048 in
theorem runHash
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (s : Arm64.State)
    (layout : HasLinkedCode e)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hcl : e.prog.CodeLoaded s.mem)
    (hsl : (shortProg e).CodeLoaded s.mem)
    (hcr : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem)
    (hsp : s.sp = e.state.sp - 208#64)
    (hrun : s.status = .Running) (hpc : s.pc = e.base)
    (h0 : s.readReg64 (.gpr 0#5) = s.sp + 96#64)
    (h1 : s.readReg64 (.gpr 1#5) = s.sp + 192#64)
    (h2 : s.readReg64 (.gpr 2#5) = s.sp + 160#64)
    (h30 : s.readReg64 (.gpr 30#5) = caller e + 124#64)
    (hLen : HoldsU64 (fun p => s.mem.read8 p) (s.sp.toNat + 192) 64)
    (hp : ∀ p, s.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false))
    (left right : Root)
    (hleft : HoldsRoot (fun p => s.mem.read8 p) (s.sp.toNat + 96) left)
    (hright : HoldsRoot (fun p => s.mem.read8 p) (s.sp.toNat + 128) right) :
    ∃ f evs, DWalkSeg e.prog e.mkEvent 1 0 s f evs ∧
      f.status = .Running ∧ f.pc = caller e + 124#64 ∧ f.sp = s.sp ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = s.readReg64 (argReg 18) ∧
      (∀ p, f.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ p, ¬Within (s.sp.toNat + 160) 32 p → ¬stack (shortEnv e s) p → f.mem.cells p = s.mem.cells p) ∧
      HoldsRoot (fun p => f.mem.read8 p) (s.sp.toNat + 160)
        (EthLib.Consensus.DepositMerkleTree.hashPair left right) ∧
      e.prog.CodeLoaded f.mem ∧ (shortProg e).CodeLoaded f.mem ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded f.mem ∧
      evs.length ≤ lantern_sha256_short.stepBound (fun p => s.mem.read8 p) (shortArgs s.sp) ∧
      Lantern.Reference.Sha256Short.entry (fun p => s.mem.read8 p) (shortArgs s.sp) ∧
      lantern_sha256_short.machine.admissible (shortEnv e s) (fun p => s.mem.read8 p) (shortArgs s.sp) ∧
      DWalk (shortProg e) e.mkEvent 0 s f evs := by
  let mS : Lantern.Reference.Memory := fun p => s.mem.read8 p
  let aS := shortArgs s.sp
  let eS := shortEnv e s
  obtain ⟨hEntry, hAdm⟩ := short_admission e m a s hadm hsl hsp hrun hpc h0 h1 h2 hLen hp
  have hFull : lantern_sha256_short.machine.admissible eS mS aS := ⟨layout.toShort hcr, hAdm⟩
  obtain ⟨evs, f, hWalk, hG, returned, alive, frame⟩ :=
    lantern_sha256_short.runWithFrame eS mS aS hEntry hFull
  have hCallerWalk : DWalk e.prog e.mkEvent 0 s f evs := liftShort layout hWalk
  have hSeg : DWalkSeg e.prog e.mkEvent 1 0 s f evs := dwalk_to_seg (d := 0) hCallerWalk
  have hProg : DWalk (Arm64.Program.ofWords (caller e) (linkedWords (shortImm e)) [] Arm64.noSyscalls)
      e.mkEvent 0 s f evs := by simpa only [layout.program, linkedProg] using hCallerWalk
  obtain ⟨perms, lazy⟩ := dwalk_noSyscalls_perm_lazy hProg
  have hImage : ∀ p, image e p → f.mem.cells p = s.mem.cells p := by
    intro p hi
    have hroom := hadm.stackRoom
    have hsn : s.sp.toNat = e.state.sp.toNat - 208 := by rw [hsp, bv_sub_toNat (by omega)]
    apply frame p
    · intro hd; have hlo := hd.1; have hhi := hd.2
      change s.sp.toNat + 160 ≤ p.toNat at hlo
      change p.toNat < s.sp.toNat + 160 + 32 at hhi
      exact (hadm.stackApart p (stack_of_sub_range e hadm.stackBytes p (by omega) (by omega))).1 hi
    · intro hs; have hlo := hs.1; have hhi := hs.2
      change s.sp.toNat - 560 ≤ p.toNat at hlo
      change p.toNat < s.sp.toNat at hhi
      exact (hadm.stackApart p (stack_of_sub_range e hadm.stackBytes p (by omega) (by omega))).1 hi
  obtain ⟨cl, sl, cr⟩ := preserveLoaded layout hadm.placed hImage hcl hsl hcr
  have hOut := hG.result.2
  have hDigest : HoldsRoot (fun p => f.mem.read8 p) (s.sp.toNat + 160)
      (EthLib.Consensus.DepositMerkleTree.hashPair left right) := by
    exact holdsRoot_of_sha256Short mS (s.sp.toNat + 96) (s.sp.toNat + 192) (s.sp.toNat + 160)
      left right hLen.2 hleft
      (by rw [show s.sp.toNat + 96 + 32 = s.sp.toNat + 128 by omega]; exact hright) _ hOut
  exact ⟨f, evs, hSeg, alive, returned.1.trans h30, returned.2.1, returned.2.2.1, returned.2.2.2,
    fun p => ⟨perms p, lazy p⟩, frame, hDigest, cl, sl, cr, hG.steps, hEntry, hFull, hWalk⟩


def digestCopyEvents (base sp0 : BitVec 64) : List Event :=
  let sp1 := sp0 - 208#64
  [evNoMem base 31 sp1, evNoMem base 32 sp1] ++
    copy32Events base sp0 (addr (sp0.toNat - 80)) (addr (sp0.toNat - 48)) 33

set_option maxRecDepth 2048 in
theorem runDigestCopy
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (s : Arm64.State)
    (layout : HasLinkedCode e)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hcl : e.prog.CodeLoaded s.mem)
    (hsl : (shortProg e).CodeLoaded s.mem)
    (hcr : (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded s.mem)
    (hsp : s.sp = e.state.sp - 208#64)
    (hrun : s.status = .Running) (hpc : s.pc = caller e + 124#64)
    (hp : ∀ p, s.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false))
    (digest : Root)
    (hdigest : HoldsRoot (fun p => s.mem.read8 p) (e.state.sp.toNat - 48) digest) :
    ∃ f, DWalkSeg e.prog e.mkEvent 0 0 s f (digestCopyEvents (caller e) e.state.sp) ∧
      f.status = .Running ∧ f.pc = caller e + 148#64 ∧ f.sp = s.sp ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 16#5 → r ≠ 17#5 →
        f.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ p, f.mem.perm p = s.mem.perm p ∧ (s.mem.isLazyFree p = false → f.mem.isLazyFree p = false)) ∧
      (∀ p, ¬Within (e.state.sp.toNat - 80) 32 p → f.mem.cells p = s.mem.cells p) ∧
      HoldsRoot (fun p => f.mem.read8 p) (e.state.sp.toNat - 80) digest ∧
      e.prog.CodeLoaded f.mem ∧ (shortProg e).CodeLoaded f.mem ∧
      (Crypto.ARM64.Imported.program (lantern_sha256_short.shaAddress e)).CodeLoaded f.mem := by
  let s1 := setArg s 9#5 128#12
  let s2 := setArg s1 10#5 160#12
  have hsp1 : s1.sp = s.sp := rfl
  have hsp2 : s2.sp = s.sp := rfl
  have hpc1 : s1.pc = caller e + 128#64 := by change s.pc + 4#64 = _; rw [hpc]; bv_omega
  have hpc2 : s2.pc = caller e + 132#64 := by change s1.pc + 4#64 = _; rw [hpc1]; bv_omega
  have fetch0 : e.prog.fetchMem s.mem s.pc = some (argAdd 9#5 128#12) := by
    rw [hpc]
    exact (fetchCaller layout s hcl ⟨31, by decide⟩).trans (by change Arm64.decode 0x910203e9#32 = _; rfl)
  have fetch1 : e.prog.fetchMem s1.mem s1.pc = some (argAdd 10#5 160#12) := by
    rw [hpc1]
    exact (fetchCaller layout s hcl ⟨32, by decide⟩).trans (by change Arm64.decode 0x910283ea#32 = _; rfl)
  have hroom := hadm.stackRoom
  have hadd (k : Nat) (hk : k ≤ 208) : s.sp + BitVec.ofNat 64 k = addr (e.state.sp.toNat - (208 - k)) := by
    have hsn : s.sp.toNat = e.state.sp.toNat - 208 := by rw [hsp, bv_sub_toNat (by omega)]
    have hx := e.state.sp.isLt
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by omega), addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsn]
    omega
  have hx9 : s2.readReg64 (.gpr 9#5) = addr (e.state.sp.toNat - 80) := by
    rw [show s2 = setArg s1 10#5 160#12 from rfl, setArg_keep _ _ _ _ (by decide)]
    exact (setArg_val s 9#5 128#12 (by decide)).trans (hadd 128 (by decide))
  have hx10 : s2.readReg64 (.gpr 10#5) = addr (e.state.sp.toNat - 48) :=
    (setArg_val s1 10#5 160#12 (by decide)).trans (by rw [hsp1]; exact hadd 160 (by decide))
  have dstStack : ∀ p, Within (e.state.sp.toNat - 80) 32 p → stack e p := by
    intro p h; have := h.1; have := h.2
    exact stack_of_sub_range e hadm.stackBytes p (by omega) (by omega)
  have srcRead : ∀ off : Nat, off ≤ 24 → s2.mem.canRead (addr (e.state.sp.toNat - 48 + off)) 8 = true := fun off hoff =>
    canRead8_of_perm_eq _ (fun _ _ => (hp _).1) (fun _ _ => (hp _).2)
      (Mem.canRead8_of_canRead1 _ _ (fun j hj => (hadm.stackPerm _ (stack_of_sub_range e hadm.stackBytes _
        (by rw [addr_add_nat_toNat (e.state.sp.toNat - 48 + off) j (by omega)]; omega)
        (by rw [addr_add_nat_toNat (e.state.sp.toNat - 48 + off) j (by omega)]; omega))).1))
  have dstWrite : ∀ off : Nat, off ≤ 24 → s2.mem.canWrite (addr (e.state.sp.toNat - 80 + off)) 8 = true := fun off hoff =>
    canWrite8_of_perm_eq _ (fun _ _ => (hp _).1)
      (Mem.canWrite8_of_canWrite1 _ _ (fun j hj => (hadm.stackPerm _ (stack_of_sub_range e hadm.stackBytes _
        (by rw [addr_add_nat_toNat (e.state.sp.toNat - 80 + off) j (by omega)]; omega)
        (by rw [addr_add_nat_toNat (e.state.sp.toNat - 80 + off) j (by omega)]; omega))).2))
  obtain ⟨s3, s4, s5, f, wcopy, hs3_sp, hs4_sp, hs5_sp, hfrun, hfpc, hfsp, _, hfReg, hfperm,
      hframe, hcopied, cl, sl, cr, hs3_x10, hs3_x9, hs4_x10, hs4_x9, hs5_x10, hs5_x9,
      hs3_pc, hs4_pc, hs5_pc⟩ :=
    exec_copy32 e layout s2 hcl hadm.placed hsl hcr (e.state.sp.toNat - 80) (e.state.sp.toNat - 48)
      (fun p h => (hadm.stackApart p (dstStack p h)).1) ⟨33, by decide⟩ (by decide) 9#5 10#5
      (by decide) (by decide) (by decide) (by decide) hx9 hx10
      (by change Arm64.decode 0xa9404550#32 = _; rfl) (by change Arm64.decode 0xa9004530#32 = _; rfl)
      (by change Arm64.decode 0xa9414550#32 = _; rfl) (by change Arm64.decode 0xa9014530#32 = _; rfl)
      hrun hpc2
      (by simpa using srcRead 0 (by omega)) (srcRead 8 (by omega)) (srcRead 16 (by omega)) (srcRead 24 (by omega))
      (by simpa using dstWrite 0 (by omega)) (dstWrite 8 (by omega)) (dstWrite 16 (by omega)) (dstWrite 24 (by omega))
      (by unfold Fits; omega) (by unfold Fits; omega) (by omega)
  have trCopy : [e.mkEvent (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 0#64)) s2,
      e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)) s3,
      e.mkEvent (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 10#5) 16#64)) s4,
      e.mkEvent (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 16#64)) s5] =
      copy32Events (caller e) e.state.sp (addr (e.state.sp.toNat - 80)) (addr (e.state.sp.toNat - 48)) 33 := by
    rw [layout.event]
    simp only [copy32Events, evPairOff, lantern_sha256_short.mkEvent, dataAccesses, Arm64.evalAddrMode,
      hpc2, hsp2, hsp, hx10, hs3_pc, hs3_sp, hs3_x9, hs4_pc, hs4_sp, hs4_x10, hs5_pc, hs5_sp, hs5_x9,
      Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte]
  rw [trCopy] at wcopy
  have walk : DWalkSeg e.prog e.mkEvent 0 0 s f
      (e.mkEvent (argAdd 9#5 128#12) s :: e.mkEvent (argAdd 10#5 160#12) s1 ::
       copy32Events (caller e) e.state.sp (addr (e.state.sp.toNat - 80)) (addr (e.state.sp.toNat - 48)) 33) := by
    refine .step hrun fetch0 (by simp [argAdd, isReturn]) ?_
    rw [evalArg e layout]; change DWalkSeg e.prog e.mkEvent 0 0 s1 f _
    refine .step hrun fetch1 (by simp [argAdd, isReturn]) ?_
    rw [evalArg e layout]; exact wcopy
  have trAddr : [e.mkEvent (argAdd 9#5 128#12) s, e.mkEvent (argAdd 10#5 160#12) s1] =
      [evNoMem (caller e) 31 (e.state.sp - 208#64), evNoMem (caller e) 32 (e.state.sp - 208#64)] := by
    rw [layout.event]
    simp only [evNoMem, argAdd, lantern_sha256_short.mkEvent, dataAccesses, hpc, hpc1, hsp1, hsp]
  have walk' : DWalkSeg e.prog e.mkEvent 0 0 s f (digestCopyEvents (caller e) e.state.sp) := by
    dsimp only [digestCopyEvents]
    rw [← trAddr]
    exact walk
  refine ⟨f, walk', hfrun, hfpc, hfsp.trans hsp2, ?_, hfperm, hframe, ?_, cl, sl, cr⟩
  · intro r h9 h10 h16 h17
    exact (hfReg r h16 h17).trans ((setArg_keep s1 10#5 r 160#12 h10).trans (setArg_keep s 9#5 r 128#12 h9))
  · intro j
    have hj : j.val < 32 := by simpa [ByteArray.size] using j.isLt
    exact (congrArg UInt8.ofBitVec (hcopied j.val hj)).trans (hdigest j)

end Lantern.Proofs.ARM64.lantern_merkle_add
