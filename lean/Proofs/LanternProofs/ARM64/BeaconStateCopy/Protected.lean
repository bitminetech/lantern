import LanternProofs.StateRelocationChunk
import LanternProofs.ARM64.BeaconStateCopy.Facts

namespace Lantern.ARM64.BeaconStateCopy

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat} {z : Part} {rs : List Part}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

private theorem cells_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).cells p = m.cells p := by
  simp [Arm64.Memory.write8, h]

private theorem cells_write64_outside (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).cells p = m.cells p := by
  simp only [Arm64.Memory.write64]
  rw [cells_write8_ne _ _ _ _ (h 7 (by omega)), cells_write8_ne _ _ _ _ (h 6 (by omega)),
    cells_write8_ne _ _ _ _ (h 5 (by omega)), cells_write8_ne _ _ _ _ (h 4 (by omega)),
    cells_write8_ne _ _ _ _ (h 3 (by omega)), cells_write8_ne _ _ _ _ (h 2 (by omega)),
    cells_write8_ne _ _ _ _ (h 1 (by omega)), cells_write8_ne _ _ _ _ (by simpa using h 0 (by omega))]


structure Protected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Arm64.Memory) : Prop where
  loaded : e.prog.CodeLoaded c
  read : ∀ p, Readable a p → c.canRead p 1 = true
  write : ∀ p, Writable a p → c.canWrite p 1 = true
  outside : ∀ q, ¬Writable a q → c.read8 q = m q
  perms : ∀ q, c.perm q = e.state.mem.perm q
  lazy : ∀ q, e.state.mem.isLazyFree q = false → c.isLazyFree q = false
  cells : ∀ q, ¬Writable a q → c.cells q = e.state.mem.cells q


theorem Ready.protectedMem (h : Ready e m a i s) : Protected e m a s.mem :=
  ⟨h.loaded,h.read,h.write,h.outside,h.perms,h.lazy,h.cells⟩

theorem Ready.changeMem {c : Arm64.Memory} (h : Ready e m a i s) (hc : Protected e m a c) :
    Ready e m a (i+1) (s.setMem c).advancePC :=
  ⟨advancePcAt (s:=s.setMem c) h.pc,h.running,h.sp,⟨h.vectors.1,h.vectors.2⟩,h.saved,hc.loaded,hc.read,hc.write,
    hc.outside,hc.perms,hc.lazy,hc.cells⟩

variable {c : Arm64.Memory}

private theorem codeWrite64 {e : Env} (h : Image e a) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 404 := by
    rw [h.prog, program, ofWords_code_length]
    rfl
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 404 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl


theorem Protected.store64 (h : Protected e m a c) (ha : admitted e m a)
    (g : Grant a true p 8) (v : BitVec 64) :
    Protected e m a (c.write64 (addr p) v) := by
  let post := c.write64 (addr p) v
  have same : ∀ q, ¬Within p 8 q → post.read8 q = c.read8 q :=
    read8_write64_outside c p g.fits v
  refine ⟨codeWrite64 ha.1 g.fits _ (fun q hq => ha.2.dataApart q (g.inside q hq)) h.loaded,?_,?_,?_,?_,?_,?_⟩
  · intro q hp
    have hr := h.read q hp
    change post.canRead q 1 = true
    simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
    refine ⟨hr.1,?_⟩
    have hl : c.isLazyFree q = false := by simpa using hr.2
    simp [isLazyFree_write64_false c (addr p) q v hl]
  · intro q hp
    change post.canWrite q 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hp
  · intro q hw
    exact (same q (fun hq => hw (g.inside q hq))).trans (h.outside q hw)

  · exact fun q => (perm_write64 c (addr p) q v).trans (h.perms q)
  · exact fun q g => isLazyFree_write64_false c (addr p) q v (h.lazy q g)
  · intro q hw
    refine (cells_write64_outside _ (addr p) q v ?_).trans (h.cells q hw)
    intro j hj eq
    subst q
    exact hw (g.inside _ (by rw [← BitVec.ofNat_add];exact byteIn g.fits hj))

private theorem codeWrite8 {e : Env} (h : Image e a) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 1) (v : BitVec 8) (apart : ∀ p, Within out 1 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 404 := by
    rw [h.prog, program, ofWords_code_length]
    rfl
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 1 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 404 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne mem v (show e.prog.base + addr i ≠ addr out by intro eq;apply hout;rw [eq];exact byteIn hf (i:=0) (by decide))]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl


theorem Protected.store8 (h : Protected e m a c) (ha : admitted e m a)
    (g : Grant a true p 1) (v : BitVec 8) :
    Protected e m a (c.write8 (addr p) v) := by
  let post := c.write8 (addr p) v
  have same : ∀ q, ¬Within p 1 q → post.read8 q = c.read8 q :=
    fun q nq => read8_write8_ne c v (show q ≠ addr p by rintro rfl;exact nq (byteIn g.fits (i:=0) (by decide)))
  refine ⟨codeWrite8 ha.1 g.fits _ (fun q hq => ha.2.dataApart q (g.inside q hq)) h.loaded,?_,?_,?_,?_,?_,?_⟩
  · intro q hp
    have hr := h.read q hp
    change post.canRead q 1 = true
    simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true,perm_write8] at hr ⊢
    refine ⟨hr.1,?_⟩
    have hl : c.isLazyFree q = false := by simpa using hr.2
    simp [isLazyFree_write8_false c (addr p) q v hl]
  · intro q hp
    change post.canWrite q 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write8] using h.write q hp
  · intro q hw
    exact (same q (fun hq => hw (g.inside q hq))).trans (h.outside q hw)

  · exact fun q => (perm_write8 c (addr p) q v).trans (h.perms q)
  · exact fun q g => isLazyFree_write8_false c (addr p) q v (h.lazy q g)
  · intro q hw
    have ne : q ≠ addr p := by rintro rfl;exact hw (g.inside _ (byteIn g.fits (i:=0) (by decide)))
    exact (cells_write8_ne _ _ _ _ ne).trans (h.cells q hw)


end Lantern.ARM64.BeaconStateCopy
