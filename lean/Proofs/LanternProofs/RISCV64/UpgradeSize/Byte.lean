import LanternProofs.RISCV64.lantern_rlp_uint256.Retire
import LanternProofs.RISCV64.UpgradeSize.Select

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Part} {rs : List Part}

theorem retireSLTIU (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s) (b : ScalarBoard m)
    (d x : Reg) (v : BitVec 12) : Retired canRead m s 4
      (.Make_instruction_I (.ITYPE (v, .Regidx x, .Regidx d, .SLTIU))) :=
  lantern_validator_room.retireGpr h b 4 _ d _ (exec_ITYPE _ s (h.regs.next _) v x d .SLTIU)

theorem load188 (ha : admitted e m a) (h : Live e m a 188 u s)
    (g : Grant a false p) (atSrc : s.reg 29 + 48 = addr p) :
    ∃ v t, Live e m a 192 v t ∧ Segment e u s v t [row e 188 (low e) [⟨false,addr p,1⟩]] ∧
      t.reg 7 = (s.mem (addr p)).zeroExtend 64 ∧ (∀ k, k ≠ 7 → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have loc : s.reg 29 + (48 : BitVec 12).signExtend 64 = addr p := atSrc
  have ok : Free 7 := by decide
  have can := ha.2.1.readPerm (addr p) (g.inside _ (byteIn g.fits (i:=0) (by decide)))
  have perm : canReadSpan e.canRead (addr p) 1 = true := by simp [canReadSpan,can]
  have rt : Retired e.canRead u s 4 (getByte 7 29 48) :=
    lantern_rlp_uint256.retire_load_1 u s h.ready.agree h.ready.board 4 29 7 48
      (loc.symm ▸ ha.1.readableRAM _ can) (Nat.mod_one _) (loc.symm ▸ perm)
  let x := (s.mem (addr p)).zeroExtend 64
  let t := cpuPut (cpuAdvance s 4) 7 x
  have eq : cpuStep s (getByte 7 29 48) = t := by
    change cpuPut _ 7 ((s.mem (s.reg 29 + (48 : BitVec 12).signExtend 64)).zeroExtend 64) = _
    rw [loc]
  have pc : t.pc = e.base + addr (188+4) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 4
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute h.ready (by decide) (by decide) _ (tailWide (by decide) (by decide))
    (decode188 _ _ h.ready.board) rt rfl eq pc (mem.symm ▸ h.ready.code) (ev := row e 188 (low e) [⟨false,addr p,1⟩])
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 1]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.put 7 x ok,mem.symm ▸ h.memory⟩,w,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,mem⟩

theorem load240 (ha : admitted e m a) (h : Live e m a 240 u s)
    (g : Grant a false p) (atSrc : s.reg 29 + 48 = addr p) :
    ∃ v t, Live e m a 244 v t ∧ Segment e u s v t [row e 240 (low e) [⟨false,addr p,1⟩]] ∧
      t.reg 7 = (s.mem (addr p)).zeroExtend 64 ∧ (∀ k, k ≠ 7 → t.reg k = s.reg k) ∧ t.mem = s.mem := by
  have loc : s.reg 29 + (48 : BitVec 12).signExtend 64 = addr p := atSrc
  have ok : Free 7 := by decide
  have can := ha.2.1.readPerm (addr p) (g.inside _ (byteIn g.fits (i:=0) (by decide)))
  have perm : canReadSpan e.canRead (addr p) 1 = true := by simp [canReadSpan,can]
  have rt : Retired e.canRead u s 4 (getByte 7 29 48) :=
    lantern_rlp_uint256.retire_load_1 u s h.ready.agree h.ready.board 4 29 7 48
      (loc.symm ▸ ha.1.readableRAM _ can) (Nat.mod_one _) (loc.symm ▸ perm)
  let x := (s.mem (addr p)).zeroExtend 64
  let t := cpuPut (cpuAdvance s 4) 7 x
  have eq : cpuStep s (getByte 7 29 48) = t := by
    change cpuPut _ 7 ((s.mem (s.reg 29 + (48 : BitVec 12).signExtend 64)).zeroExtend 64) = _
    rw [loc]
  have pc : t.pc = e.base + addr (240+4) := by unfold t;rw [cpuPut_pc];exact advanceAt h.ready.pc 4
  have mem : t.mem = s.mem := cpuPut_mem ..
  obtain ⟨v,hv,w⟩ := execute h.ready (by decide) (by decide) _ (tailWide (by decide) (by decide))
    (decode240 _ _ h.ready.board) rt rfl eq pc (mem.symm ▸ h.ready.code) (ev := row e 240 (low e) [⟨false,addr p,1⟩])
    (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 1]) loc,rfl⟩)
  exact ⟨_,_,⟨hv,h.put 7 x ok,mem.symm ▸ h.memory⟩,w,
    putSelf _ _ _ _ ok.1,fun k hk => putOther _ _ _ _ _ hk,mem⟩

end Lantern.Proofs.RISCV64.UpgradeSize
