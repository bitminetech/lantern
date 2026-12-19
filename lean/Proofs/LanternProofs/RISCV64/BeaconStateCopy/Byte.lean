import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.RISCV64.BeaconStateCopy.Store

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



open Lantern.Proofs.StoreCopy (Moved)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src dst len idx off : Nat}

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}


def byteEv (e : Env) (i : Nat) (wr : Bool) (p : Nat) := row e i (low e) [⟨wr,addr p,1⟩]

theorem loadOne (ha : admitted e m a) (h : Live e m a 260 u s)
    (g : Grant a false p 1) (atSrc : s.reg 15 = addr p) :
    ∃ v t, Live e m a 264 v t ∧ Segment e u s v t [byteEv e 260 false p] ∧
      t.reg 28 = (s.mem (addr p)).zeroExtend 64 ∧ (∀ k, k ≠ 28 → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have loc : s.reg 15 + (0 : BitVec 12).signExtend 64 = addr p := by rw [atSrc];exact BitVec.add_zero _
  have ok : Free 28 := by decide
  have can := ha.2.1.readPerm (addr p) (g.inside _ (byteIn g.fits (i:=0) (by decide)))
  have perm : canReadSpan e.canRead (addr p) 1 = true := by simp [canReadSpan,can]
  have rt : Retired e.canRead u s 4 (getByte 28 15 0) :=
    lantern_rlp_uint256.retire_load_1 u s h.ready.agree h.ready.board 4 15 28 0
      (loc.symm ▸ ha.1.readableRAM _ can) (Nat.mod_one _) (loc.symm ▸ perm)
  let x := (s.mem (addr p)).zeroExtend 64
  let t := cpuPut (cpuAdvance s 4) 28 x
  have eq : cpuStep s (getByte 28 15 0) = t := by
    change cpuPut _ 28 ((s.mem (s.reg 15 + (0 : BitVec 12).signExtend 64)).zeroExtend 64) = _
    rw [loc]
  have pc : t.pc = e.base + addr (260+4) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 4
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute h.ready (by decide) (by decide) _ (tailWide (by decide) (by decide))
    (decode260 _ _ h.ready.board) rt rfl eq pc (mem.symm ▸ h.ready.code) (ev := byteEv e 260 false p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 1]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.put 28 x ok,mem.symm ▸ h.memory⟩,w,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,mem⟩

theorem storeOne (ha : admitted e m a) (h : Live e m a 264 u s)
    (g : Grant a true p 1) (atDest : s.reg 16 = addr p) :
    ∃ v t, Live e m a 268 v t ∧ Segment e u s v t [byteEv e 264 true p] ∧
      (∀ k, t.reg k = s.reg k) ∧ t.mem (addr p) = (s.reg 28).setWidth 8 ∧
      ∀ q, ¬Within p 1 q → t.mem q = s.mem q := by
  have loc : s.reg 16 + (0 : BitVec 12).signExtend 64 = addr p := by rw [atDest];exact BitVec.add_zero _
  have can := ha.2.1.writePerm (addr p) (g.inside _ (byteIn g.fits (i:=0) (by decide)))
  have rt : Retired e.canRead u s 4 (putByte 28 16 0) :=
    lantern_rlp_uint256.retireByte u s h.ready.agree h.ready.board 16 28 0
      (loc.symm ▸ ha.1.readableRAM _ can.1)
  let t := {cpuAdvance s 4 with mem := fun q => if q = addr p then (s.reg 28).setWidth 8 else s.mem q}
  have eq : cpuStep s (putByte 28 16 0) = t := by
    change {cpuAdvance s 4 with mem := fun q => if q = s.reg 16 + (0 : BitVec 12).signExtend 64 then (s.reg 28).setWidth 8 else s.mem q} = _
    rw [loc]
  have same (q : Addr) (hw : ¬Within p 1 q) : t.mem q = s.mem q :=
    ite_eq_right (show q ≠ addr p by rintro rfl; exact hw (byteIn g.fits (i:=0) (by decide)))
  have outside (q : Addr) (hw : ¬Writable a q) : t.mem q = m q :=
    (same q (fun hq => hw (g.inside q hq))).trans (h.memory q hw)
  have code : Placed (reloc e.base a) e.canRead e.base t.mem := by
    have old := h.ready.code
    refine ⟨old.window,old.aligned,fun j hj => ?_,old.mapped⟩
    have q : image e (e.base+addr j) := by
      unfold image Within
      rw [ha.1.size,pcNat old hj];omega
    exact (same _ (fun hw => ha.2.1.dataApart _ (g.inside _ hw) q)).trans (old.loaded j hj)
  obtain ⟨v,hv,w⟩ := execute h.ready (by decide) (by decide) _ (tailWide (by decide) (by decide)) (decode264 _ _ h.ready.board) rt rfl eq (advanceAt h.ready.pc 4)
    code (ev := byteEv e 264 true p)
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 1]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.held,outside⟩,w,fun _ => rfl,ite_eq_left rfl,same⟩

end Lantern.Proofs.RISCV64.BeaconStateCopy
