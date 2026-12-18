import LanternProofs.RISCV64.ForkDataRoot.Walk

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem putWord (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Ready e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 128)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : cpuStep s ins = {cpuAdvance s 4 with mem := b})
    (g : Mutable a p n) (store : Wrote s.mem b p n k)
    (obs : lantern_sha256_at.Steps.instrAccesses s ins = [⟨true,addr p,n⟩]) :
    ∃ v t, Ready e m a (i+4) v t ∧ Segment e u s v t [rwEvent e i true p n] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p n k := by
  have code : Placed ramWindowPred (start e) b := by
    refine ⟨h.code.window,h.code.aligned,fun j hj => ?_,h.code.mapped⟩
    have im : image e (start e + addr j) := by
      rw [start,BitVec.add_assoc,← BitVec.ofNat_add]
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      have := ha.1.space
      unfold shaOffset lantern_sha256_at.Linked.shaDelta at this
      omega
    exact (store.frame _ (fun hw => ha.2.dataApart _ (g.wr space _ hw) im)).trans (h.code.loaded j hj)
  have mem (q : Addr) (hq : ¬Within (a.work+32) 72 q) : b q = m q := by
    refine (store.frame _ ?_).trans (h.memory q hq)
    unfold Mutable at g
    unfold Within at *
    omega
  obtain ⟨v,l,w⟩ := execute h even lim _ wide dec rt nr eq code h.held mem obs
  exact ⟨_,_,⟨l,StateCopySize.advanceAt h.pc 4⟩,w,fun _ => rfl,store⟩

theorem store4 (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Ready e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 128)
     (off : BitVec 12) (wide : isRVC (half i) = false) (dec : Dec32 u i (sw off))
    (p : Nat) (g : Mutable a p 4) (al : p%4 = 0) (ptr : s.reg 12 + off.signExtend 64 = addr p)
    (k : Nat) (small : k < 2^32) (val : s.reg 5 = addr k) :
    ∃ v t, Ready e m a (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 4] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 4 k := by
  have fit := g.fits he space
  have win := lantern_sha256_at.readWindow fit (by decide) (fun q hq => by
    rw [← ha.1.read];exact (ha.2.writePerm q (g.wr space q hq)).1)
  have aligned : (addr p).toNat % 4 = 0 := by
    unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  have rt : Retired u s (sw off) :=
    SeenIndex.retire_store_4 u s h.agree h.board 4 5 12 off
      (ptr.symm ▸ win) (ptr.symm ▸ aligned)
  let b := store32Mem s.mem (addr p) ((addr k).setWidth 32)
  have eq : cpuStep s (sw off) = {cpuAdvance s 4 with mem := b} := by
    change {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg 12 + off.signExtend 64) ((s.reg 5).setWidth 32)} = _
    rw [ptr,val]
  apply putWord ha space h even lim _ wide dec rt rfl eq g _ (congrArg (fun q => [DataAccess.mk true q 4]) ptr)
  have wr := SeenIndex.indexWrite s.mem p k fit small
  exact ⟨wr.value,wr.frame⟩

theorem store8 (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity)
    (h : Ready e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 128)
    (d : Reg) (off : BitVec 12) (wide : isRVC (half i) = false) (dec : Dec32 u i (publish d 12 off))
    (p : Nat) (g : Mutable a p 8) (al : p%8 = 0) (ptr : s.reg 12 + off.signExtend 64 = addr p)
    (k : Nat) (small : k < 2^64) (val : s.reg d = addr k) :
    ∃ v t, Ready e m a (i+4) v t ∧ Segment e u s v t [rwEvent e i true p 8] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p 8 k := by
  have fit := g.fits he space
  have win := lantern_sha256_at.readWindow fit (by decide) (fun q hq => by
    rw [← ha.1.read];exact (ha.2.writePerm q (g.wr space q hq)).1)
  have aligned : (addr p).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  have rt : Retired u s (publish d 12 off) :=
    lantern_validator_room.retire_store_8 u s h.agree h.board 4 d 12 off
      (ptr.symm ▸ win) (ptr.symm ▸ aligned)
  let b := store64Mem s.mem (addr p) (addr k)
  have eq : cpuStep s (publish d 12 off) = {cpuAdvance s 4 with mem := b} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 12 + off.signExtend 64) (s.reg d)} = _
    rw [ptr,val]
  apply putWord ha space h even lim _ wide dec rt rfl eq g _ (congrArg (fun q => [DataAccess.mk true q 8]) ptr)
  exact ⟨(u64At_store64Mem _ _ _ fit).trans (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]),
    store64Mem_outside _ _ _ fit⟩

end Lantern.Proofs.RISCV64.ForkDataRoot
