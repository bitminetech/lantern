import LanternProofs.SeenRebuild
import LanternProofs.ARM64.SeenIndex.Steps

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


open Lantern.Reference.SeenProbe (WriteIndex holdsIndex)
theorem canWrite4_of_canWrite1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m.canWrite base 4 = true := by
  apply allPerm_of_forall 4
  intro j hj
  have hj1 := h j hj
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at hj1
  exact hj1

private theorem read8_write32_byte (m : Arm64.Memory) (base : Nat) (hFits : Fits base 4)
    (v : BitVec 32) (j : Nat) (hj : j < 4) :
    (m.write32 (addr base) v).read8 (addr (base + j)) = v.extractLsb' (8 * j) 8 := by
  have hAddr : ∀ k : Nat, addr base + BitVec.ofNat 64 k = addr (base + k) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hInj : ∀ k < 4, k ≠ j → addr (base + j) ≠ addr base + BitVec.ofNat 64 k := by
    intro k hk hne heq
    rw [hAddr k] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by unfold Fits at hFits; omega),
      Nat.mod_eq_of_lt (by unfold Fits at hFits; omega)] at ht
    omega
  simp only [Arm64.Memory.write32]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · rw [read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 1 (by omega) (by omega)),
      show addr (base + 0) = addr base + 0#64 by simp, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      read8_write8_ne _ _ (hInj 2 (by omega) (by omega)),
      show addr (base + 1) = addr base + 1#64 by exact (hAddr 1).symm, read8_write8_eq]
  · rw [read8_write8_ne _ _ (hInj 3 (by omega) (by omega)),
      show addr (base + 2) = addr base + 2#64 by exact (hAddr 2).symm, read8_write8_eq]
  · rw [show addr (base + 3) = addr base + 3#64 by exact (hAddr 3).symm, read8_write8_eq]

private theorem read8_write32_outside (m : Arm64.Memory) (base : Nat) (hFits : Fits base 4)
    (v : BitVec 32) (p : BitVec 64) (hOut : ¬Within base 4 p) :
    (m.write32 (addr base) v).read8 p = m.read8 p := by
  have hNe : ∀ j < 4, p ≠ addr base + BitVec.ofNat 64 j := by
    intro j hj heq
    apply hOut
    rw [heq, addr_add_nat base j (by unfold Fits at hFits; omega)]
    unfold Within at ⊢; unfold Fits at hFits
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Arm64.Memory.write32]
  rw [read8_write8_ne _ _ (hNe 3 (by omega)), read8_write8_ne _ _ (hNe 2 (by omega)),
    read8_write8_ne _ _ (hNe 1 (by omega)), read8_write8_ne _ _ (hNe 0 (by omega))]

private theorem perm_write32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write32, perm_write8]

private theorem isLazyFree_write32_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write32]
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))

theorem codeAfterIndex {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 4) (v : BitVec 32) (apart : ∀ p, Within out 4 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write32 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 4 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write32_outside _ out hf v _ hout]
  · rwa [perm_write32]
  · exact isLazyFree_write32_false _ _ _ _ hl


theorem indexWrite (m : Arm64.Memory) (p n : Nat) (hf : Fits p 4) (hn : n < 2^32) :
    WriteIndex m.read8 p n (m.write32 (addr p) ((addr n).setWidth 32)).read8 := by
  refine ⟨(holdsIndex _ (read8_write32_byte m p hf _)).trans ?_,read8_write32_outside m p hf _⟩
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt hn]

theorem zeroCell (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2 + (get s 3 <<< 2)) 4 = true) :
    p.evalInst (.str .W32 .xzr (.RegOffset (r 2) (r 3) .UXTX 2)) s =
      (s.setMem (s.mem.write32 (get s 2 + (get s 3 <<< 2)) (((0#64)).setWidth 32))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + (s.readReg64 (.gpr 3#5) <<< 2)) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,extendVal,hc] <;> rfl

theorem writeCell (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2 + (get s 6 <<< 2)) 4 = true) :
    p.evalInst (.str .W32 (r 5) (.RegOffset (r 2) (r 6) .UXTX 2)) s =
      (s.setMem (s.mem.write32 (get s 2 + (get s 6 <<< 2)) ((get s 5).setWidth 32))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + (s.readReg64 (.gpr 6#5) <<< 2)) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,extendVal,hc] <;> rfl

theorem At.afterIndex (H : At e a s k) (p : Nat) (v : BitVec 32)
    (code : e.prog.CodeLoaded (s.mem.write32 (addr p) v)) :
    At e a (s.setMem (s.mem.write32 (addr p) v)).advancePC (k+1) := by
  apply H.memNext _ code
  · intro q hq
    have h1 := H.read q hq
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true,Bool.and_true,Bool.not_eq_true'] at h1 ⊢
    exact ⟨by rw [perm_write32];exact h1.1,by rw [isLazyFree_write32_false _ _ _ _ h1.2]⟩
  · intro q hq
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write32] using H.write q hq

end Lantern.ARM64.SeenIndex
