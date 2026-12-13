import LanternProofs.ARM64.lantern_merkle_add.CarryTail

/-! Compose the physical SHA call through the carry loop invariant. -/
noncomputable section
namespace Lantern.Proofs.ARM64.lantern_merkle_add

open Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.MerkleAdd
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

def evenEvents (e : Contract.Env) (a : Args) (level : Nat) (hash : List Event) : List Event :=
  preHashEvents (caller e) e.state.sp a level ++ callSetupEvents e (e.state.sp - 208#64) ++
    hash ++ digestCopyEvents (caller e) e.state.sp ++ carryTailEvents (caller e) (e.state.sp - 208#64) level

set_option maxRecDepth 2048 in
set_option maxHeartbeats 650000 in
theorem stepEven
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (branch : Vector Root MERKLE_DEPTH) (size level rem : Nat) (node : Root) (s : Arm64.State)
    (layout : HasLinkedCode e) (hent : entry m a)
    (hadm : Admissible (argsList a) 768 (spec.readable m a) (spec.writable m a) e m)
    (hl : LoopInv e m a branch size level rem node s)
    (hlevel : level < MERKLE_DEPTH) (heven : size % 2 = 0) :
    ∃ f hash input output,
      DWalkSeg e.prog e.mkEvent 0 0 s f (evenEvents e a level hash) ∧
      LoopInv e m a branch (size / 2) (level + 1) (rem - 1)
        (EthLib.Consensus.DepositMerkleTree.hashPair branch[level] node) f
        (if level + 1 < MERKLE_DEPTH then 19 else 49) ∧
      input.sp = e.state.sp - 208#64 ∧ input.pc = e.base ∧
      input.readReg64 (.gpr 0#5) = input.sp + 96#64 ∧
      input.readReg64 (.gpr 1#5) = input.sp + 192#64 ∧
      input.readReg64 (.gpr 2#5) = input.sp + 160#64 ∧
      input.readReg64 (.gpr 30#5) = caller e + 124#64 ∧
      HoldsU64 (fun p => input.mem.read8 p) (input.sp.toNat + 192) 64 ∧
      hash.length ≤ lantern_sha256_short.stepBound (fun p => input.mem.read8 p) (shortArgs input.sp) ∧
      Lantern.Reference.Sha256Short.entry (fun p => input.mem.read8 p) (shortArgs input.sp) ∧
      lantern_sha256_short.machine.admissible (shortEnv e input) (fun p => input.mem.read8 p) (shortArgs input.sp) ∧
      DWalk (shortProg e) e.mkEvent 0 input output hash := by
  have hroom := hadm.stackRoom
  have hsize := hl.sizeLt
  have htreeFit := hent.2.1
  have htreeNat : a.tree + 1288 ≤ 2 ^ 64 := htreeFit
  have hl40 : level < 40 := hlevel
  obtain ⟨staged, wPre, stagedRun, stagedPc, stagedSp, stagedRegs, stagedPerm, stagedCells, stagedLeft,
    stagedCl, stagedSl, stagedCr⟩ :=
    runPreHash e m a branch size level rem node s layout hent hadm hl hlevel heven
  obtain ⟨input, wSetup, inputMem, inputSp, inputRun, inputPc, inputX0, inputX1, inputX2, inputX30, inputRegs⟩ :=
    runCallSetup e layout staged stagedCl stagedPc stagedRun
  have hs : input.sp = e.state.sp - 208#64 := inputSp.trans stagedSp
  have hsNat : input.sp.toNat = e.state.sp.toNat - 208 := by rw [hs, bv_sub_toNat (by omega)]
  have inLeft : HoldsRoot (fun p => input.mem.read8 p) (input.sp.toNat + 96) branch[level] := by
    rw [inputMem, hsNat, show e.state.sp.toNat - 208 + 96 = e.state.sp.toNat - 112 by omega]
    exact stagedLeft
  have inByte {k n : Nat} (hk : 80 ≤ k) (hn : n < k) (hkn : k ≤ 208)
      (hlo : e.state.sp.toNat - k + n ≥ e.state.sp.toNat - 80) :
      input.mem.read8 (addr (e.state.sp.toNat - k + n)) =
          s.mem.read8 (addr (e.state.sp.toNat - k + n)) := by
    rw [inputMem]
    apply read8_of_cells_eq
    apply stagedCells
    intro h
    have haddr : (addr (e.state.sp.toNat - k + n)).toNat = e.state.sp.toNat - k + n := by
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := e.state.sp.isLt; omega)]
    have hu := h.2
    rw [haddr] at hu
    omega
  have inRight : HoldsRoot (fun p => input.mem.read8 p) (input.sp.toNat + 128) node := by
    rw [hsNat, show e.state.sp.toNat - 208 + 128 = e.state.sp.toNat - 80 by omega]
    exact holdsRoot_congr (fun n hn => (inByte (k := 80) (by decide) (by omega) (by decide) (by omega)).symm)
      hl.nodeHolds
  have inLen : HoldsU64 (fun p => input.mem.read8 p) (input.sp.toNat + 192) 64 := by
    rw [hsNat, show e.state.sp.toNat - 208 + 192 = e.state.sp.toNat - 16 by omega]
    have hB (n : Nat) (hn : n < 8) : input.mem.read8 (addr (e.state.sp.toNat - 16 + n)) =
        s.mem.read8 (addr (e.state.sp.toNat - 16 + n)) := by
      rw [inputMem]; apply read8_of_cells_eq; apply stagedCells
      intro h
      have hu := h.2
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := e.state.sp.isLt; omega)] at hu
      omega
    exact ⟨hl.lengthHolds.1,
      (readLE_congr (fun p => input.mem.read8 p) (fun p => s.mem.read8 p) _ _ hB).trans hl.lengthHolds.2⟩
  have inPerm (p : BitVec 64) : input.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → input.mem.isLazyFree p = false) := by
    rw [inputMem]
    exact ⟨(stagedPerm p).1.trans (hl.perm p).1, fun h => (stagedPerm p).2 ((hl.perm p).2 h)⟩
  obtain ⟨output, hash, wHash, outRun, outPc, outSp, outNV, outX18, outPerm, outFrame, outDigest,
    outCl, outSl, outCr, hashBound, shortEntry, shortAdm, shortExec⟩ :=
    runHash e m a input layout hadm (inputMem ▸ stagedCl) (inputMem ▸ stagedSl) (inputMem ▸ stagedCr)
      hs inputRun inputPc (inputSp ▸ inputX0) (inputSp ▸ inputX1) (inputSp ▸ inputX2) inputX30
      inLen inPerm branch[level] node inLeft inRight
  have outPerm' (p : BitVec 64) : output.mem.perm p = e.state.mem.perm p ∧
      (e.state.mem.isLazyFree p = false → output.mem.isLazyFree p = false) :=
    ⟨(outPerm p).1.trans (inPerm p).1, fun h => (outPerm p).2 ((inPerm p).2 h)⟩
  have outDigest' : HoldsRoot (fun p => output.mem.read8 p) (e.state.sp.toNat - 48)
      (EthLib.Consensus.DepositMerkleTree.hashPair branch[level] node) := by
    rwa [hsNat, show e.state.sp.toNat - 208 + 160 = e.state.sp.toNat - 48 by omega] at outDigest
  obtain ⟨copied, wCopy, copiedRun, copiedPc, copiedSp, copiedRegs, copiedPerm, copiedCells, copiedNode,
    copiedCl, copiedSl, copiedCr⟩ :=
    runDigestCopy e m a output layout hadm outCl outSl outCr (outSp.trans hs) outRun outPc outPerm' _ outDigest'
  have regKeep (r : Nat) (lo : 18 ≤ r) (hi : r ≤ 29) : copied.readReg64 (argReg r) = s.readReg64 (argReg r) := by
    have hn : (BitVec.ofNat 5 r).toNat = r := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hne (x : BitVec 5) (hx : x.toNat < 18) : BitVec.ofNat 5 r ≠ x := by
      intro h; have := congrArg BitVec.toNat h; rw [hn] at this; omega
    change copied.readReg64 (.gpr (BitVec.ofNat 5 r)) = _
    rw [copiedRegs _ (hne 9#5 (by decide)) (hne 10#5 (by decide)) (hne 16#5 (by decide)) (hne 17#5 (by decide))]
    change output.readReg64 (argReg r) = _
    have hNV : output.readReg64 (argReg r) = input.readReg64 (argReg r) := by
      by_cases h : r = 18
      · subst r; exact outX18
      · exact outNV r (by omega) hi
    rw [hNV]
    change input.readReg64 (.gpr (BitVec.ofNat 5 r)) = _
    rw [inputRegs _ (by omega) (by omega)]
    exact stagedRegs _ (hne 9#5 (by decide)) (hne 10#5 (by decide)) (hne 16#5 (by decide)) (hne 17#5 (by decide))
  obtain ⟨f, wTail, fRun, fPc, fMem, fSp, fSize, fLv, fRegs⟩ :=
    runCarryTail e layout copied copiedCl copiedPc copiedRun size level hl.sizeLt hlevel
      ((regKeep 20 (by decide) (by decide)).trans hl.x20) ((regKeep 21 (by decide) (by decide)).trans hl.x21)
  have wFinal : DWalkSeg e.prog e.mkEvent 0 0 s f (evenEvents e a level hash) := by
    have hw := wPre.trans (wSetup.trans (wHash.trans (wCopy.trans wTail)))
    rw [stagedSp, copiedSp, outSp, hs] at hw
    simpa [evenEvents, List.append_assoc] using hw
  have frame (p : BitVec 64) (hNested : ¬stack (shortEnv e input) p)
      (hLocal : ¬Within (e.state.sp.toNat - 112) 96 p) : f.mem.cells p = s.mem.cells p := by
    have no (off count : Nat) (ho : 112 - off + count ≤ 96) (hof : off ≤ 112) :
        ¬Within (e.state.sp.toNat - off) count p := by
      intro h; apply hLocal; exact ⟨by have := h.1; omega, by have := h.2; omega⟩
    rw [fMem, copiedCells p (no 80 32 (by decide) (by decide))]
    have hd : ¬Within (input.sp.toNat + 160) 32 p := by
      rw [hsNat, show e.state.sp.toNat - 208 + 160 = e.state.sp.toNat - 48 by omega]
      exact no 48 32 (by decide) (by decide)
    rw [outFrame p hd hNested, inputMem, stagedCells p (no 112 32 (by decide) (by decide))]
  have nestedOuter (p : BitVec 64) (hn : stack (shortEnv e input) p) : stack e p := by
    simp only [stack, shortEnv] at hn
    exact stack_of_sub_range e hadm.stackBytes p (by have := hn.1; omega) (by have := hn.2; omega)
  have localOuter (p : BitVec 64) (hn : Within (e.state.sp.toNat - 112) 96 p) : stack e p := by
    exact stack_of_sub_range e hadm.stackBytes p (by have := hn.1; omega) (by have := hn.2; omega)
  have treeBytes (p : BitVec 64) (hTree : Within a.tree TREE_BYTES p) : f.mem.cells p = s.mem.cells p := by
    have noOuter (hstk : stack e p) := (hadm.stackApart p hstk).2.2 hTree
    exact frame p (fun hn => noOuter (nestedOuter p hn)) (fun hn => noOuter (localOuter p hn))
  have frameSaved (p : BitVec 64) (hlo : e.state.sp.toNat - 208 ≤ p.toNat) (hhi : p.toNat < e.state.sp.toNat - 112) :
      f.mem.cells p = s.mem.cells p := by
    refine frame p ?_ ?_
    · intro h; simp only [stack, shortEnv] at h
      have h' := h.2
      omega
    · intro h; have := h.1; omega
  have treeRead (k n : Nat) (hk : k + n < 1288) :
      f.mem.read8 (addr (a.tree + (k + n))) = s.mem.read8 (addr (a.tree + (k + n))) := by
    apply read8_of_cells_eq
    apply treeBytes
    unfold Within
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change a.tree ≤ a.tree + (k + n) ∧ a.tree + (k + n) < a.tree + 1288
    omega
  refine ⟨f, hash, input, output, wFinal, ?_, hs, inputPc, inputSp ▸ inputX0, inputSp ▸ inputX1,
    inputSp ▸ inputX2, inputX30, inLen, hashBound, shortEntry, shortAdm, shortExec⟩
  refine
    { sizeLt := by omega
      run := fRun
      pc := ?_
      sp := fSp.trans (copiedSp.trans (outSp.trans hs))
      x18 := ?_
      x19 := ?_
      x20 := fSize
      x21 := fLv
      x29 := ?_
      saved29 := ?_
      saved30 := ?_
      saved := ?_
      nodeHolds := by rw [fMem]; exact copiedNode
      lengthHolds := ?_
      sizeHolds := ?_
      branchHolds := ?_
      perm := ?_
      out := ?_
      cl := fMem ▸ copiedCl
      short := fMem ▸ copiedSl
      cr := fMem ▸ copiedCr }
  · by_cases h : level + 1 < MERKLE_DEPTH <;> simpa [h] using fPc
  · exact (fRegs 18#5 (by decide) (by decide)).trans ((regKeep 18 (by decide) (by decide)).trans hl.x18)
  · exact (fRegs 19#5 (by decide) (by decide)).trans ((regKeep 19 (by decide) (by decide)).trans hl.x19)
  · exact (fRegs 29#5 (by decide) (by decide)).trans ((regKeep 29 (by decide) (by decide)).trans hl.x29)
  · rw [← hl.saved29]; apply read64_of_cells_eq; intro j hj
    apply frameSaved
    · rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    · rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
  · rw [← hl.saved30]; apply read64_of_cells_eq; intro j hj
    apply frameSaved
    · rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    · rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
  · intro k hk0 hk1
    rw [← hl.saved k hk0 hk1]; apply read64_of_cells_eq; intro j hj
    apply frameSaved
    · rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    · rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
  · refine ⟨hl.lengthHolds.1,
      (readLE_congr (fun p => f.mem.read8 p) (fun p => s.mem.read8 p) _ _ ?_).trans hl.lengthHolds.2⟩
    intro j hj
    refine read8_of_cells_eq _ _ _ (frame _ ?_ ?_)
    · intro h; simp only [stack, shortEnv] at h
      have hu := h.2
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := e.state.sp.isLt; omega)] at hu
      omega
    · intro h
      have hu := h.2
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := e.state.sp.isLt; omega)] at hu
      omega
  · exact ⟨hl.sizeHolds.1,
      (readLE_congr (fun p => f.mem.read8 p) (fun p => s.mem.read8 p) _ _
        (fun j hj => by simpa using treeRead 0 j (by omega))).trans hl.sizeHolds.2⟩
  · intro i
    have hi : i.val < 40 := i.isLt
    refine holdsRoot_congr (fun j hj => ?_) (hl.branchHolds i)
    simpa only [Nat.add_assoc] using (treeRead (8 + 32 * i.val) j (by omega)).symm
  · intro p
    rw [fMem]
    exact ⟨(copiedPerm p).1.trans (outPerm' p).1, fun h => (copiedPerm p).2 ((outPerm' p).2 h)⟩
  · intro p hstk htr
    rw [← hl.out p hstk htr]
    exact frame p (fun hn => hstk (nestedOuter p hn)) (fun hn => hstk (localOuter p hn))

end Lantern.Proofs.ARM64.lantern_merkle_add
