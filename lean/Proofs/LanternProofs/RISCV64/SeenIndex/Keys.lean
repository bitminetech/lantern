import LanternProofs.RISCV64.SeenIndex.Clear

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

variable {l : Layout} {T : Index}

def keysLog (e : Env) (a : Args) :=
  [quiet e 26,readLog e 28 (a.seen+16),readLog e 30 (a.seen+8),quiet e 32,quiet e 34,quiet e 38,quiet e 42]

theorem beginKeys (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    {s26 : CPU} (b : Clear e a l l.slots u s26 26) (c : Installed m l s26.mem empty) :
    ∃ v t, Row e a l 0 v t 44 ∧ Installed m l t.mem empty ∧ Path e m a u s26 v t (keysLog e a) := by
  have H26 := b.live
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have hv : Valid l a := eq.symm ▸ he.valid
  obtain ⟨u28,f26,H28⟩ := setShort (s := s26) H26 (by decide)
    (by cases a.preset <;> decide) i26 (by cases a.preset <;> decide) (decode26 _ _ H26.board)
    (retire26 _ _ H26.agree H26.board) rfl 11 (s26.reg 11 - 1#64) (by decide) (by change cpuPut (cpuAdvance s26 2) 11 (s26.reg 11 + (-1#64)) = _;rw [← BitVec.sub_eq_add_neg])
    (ev := quiet e 26) (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  let s28 := cpuPut (cpuAdvance s26 2) 11 (s26.reg 11 - 1#64)
  have argAt28 : s28.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s28,b.seen,putOther,putSelf]
  have win28 : RAMWindow (s28.reg 10 + addr 16) 8 := by rw [argAt28];exact ha.2.2.offset (by omega)
  have al28 : (s28.reg 10 + addr 16).toNat % 8 = 0 := by
    have hf := he.geom.extentFits
    have := he.geom.baseAligned
    unfold Fits at hf
    rw [argAt28,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.seen+16 < 2^64)]
    omega
  have can28 : canReadSpan e.canRead (s28.reg 10 + addr 16) 8 = true := by
    rw [argAt28,← BitVec.ofNat_add]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (cwWithin he.geom.extentFits (off := 16) (by omega) hj))
  have val28 : read64Mem s28.mem (s28.reg 10 + addr 16) = addr (u64At m (a.seen+16)) := by
    have hf := he.geom.extentFits
    unfold Fits at hf
    rw [argAt28,← BitVec.ofNat_add,read64Mem_eq_ofNat_u64At _ _ (by unfold Fits;omega),show u64At s28.mem (a.seen+16) = _ from c.keep.head hv (i := 16) (by decide)]
  have ptr28 : s28.reg 10 + addr 16 = addr (a.seen+16) := by rw [argAt28,← BitVec.ofNat_add]
  obtain ⟨u30,f28,H30⟩ := setShort (s := s28) H28 (by decide) (by cases a.preset <;> decide) i28
    (by cases a.preset <;> decide) (decode28 _ _ H28.board)
    (retire28 _ _ H28.agree H28.board win28 al28 can28) rfl 14 (addr (u64At m (a.seen+16))) (by decide) (by
      change cpuPut (cpuAdvance s28 2) 14 (read64Mem s28.mem (s28.reg 10 + addr 16)) = _
      rw [val28])
    (ev := readLog e 28 (a.seen+16)) (Event.mk.injEq .. |>.mpr
      ⟨H28.pc,H28.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr28,rfl⟩)
  let s30 := cpuPut (cpuAdvance s28 2) 14 (addr (u64At m (a.seen+16)))
  have argAt30 : s30.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s30,s28,b.seen,putOther,putSelf]
  have win30 : RAMWindow (s30.reg 10 + addr 8) 8 := by rw [argAt30];exact ha.2.2.offset (by omega)
  have al30 : (s30.reg 10 + addr 8).toNat % 8 = 0 := by
    have hf := he.geom.extentFits
    have := he.geom.baseAligned
    unfold Fits at hf
    rw [argAt30,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.seen+8 < 2^64)]
    omega
  have can30 : canReadSpan e.canRead (s30.reg 10 + addr 8) 8 = true := by
    rw [argAt30,← BitVec.ofNat_add]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (cwWithin he.geom.extentFits (off := 8) (by omega) hj))
  have val30 : read64Mem s30.mem (s30.reg 10 + addr 8) = addr (u64At m (a.seen+8)) := by
    have hf := he.geom.extentFits
    unfold Fits at hf
    rw [argAt30,← BitVec.ofNat_add,read64Mem_eq_ofNat_u64At _ _ (by unfold Fits;omega),show u64At s30.mem (a.seen+8) = _ from c.keep.head hv (i := 8) (by decide)]
  have ptr30 : s30.reg 10 + addr 8 = addr (a.seen+8) := by rw [argAt30,← BitVec.ofNat_add]
  obtain ⟨u32,f30,H32⟩ := setShort (s := s30) H30 (by decide) (by cases a.preset <;> decide) i30
    (by cases a.preset <;> decide) (decode30 _ _ H30.board)
    (retire30 _ _ H30.agree H30.board win30 al30 can30) rfl 13 (addr (u64At m (a.seen+8))) (by decide) (by
      change cpuPut (cpuAdvance s30 2) 13 (read64Mem s30.mem (s30.reg 10 + addr 8)) = _
      rw [val30])
    (ev := readLog e 30 (a.seen+8)) (Event.mk.injEq .. |>.mpr
      ⟨H30.pc,H30.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr30,rfl⟩)
  let s32 := cpuPut (cpuAdvance s30 2) 13 (addr (u64At m (a.seen+8)))
  obtain ⟨u34,f32,H34⟩ := setShort (s := s32) H32 (by decide)
    (by cases a.preset <;> decide) i32 (by cases a.preset <;> decide) (decode32 _ _ H32.board)
    (retire32 _ _ H32.agree H32.board) rfl 13 (s32.reg 13 + s32.reg 10) (by decide) (rfl)
    (ev := quiet e 32) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  let s34 := cpuPut (cpuAdvance s32 2) 13 (s32.reg 13 + s32.reg 10)
  obtain ⟨u38,f34,H38⟩ := setReg (s := s34) H34 (by decide)
    (by cases a.preset <;> decide) i34 (by cases a.preset <;> decide) (decode34 _ _ H34.board)
    (retire34 _ _ H34.agree H34.board) rfl 17 (0xffffffff9e378000#64) (by decide) (rfl)
    (ev := quiet e 34) (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  let s38 := cpuPut (cpuAdvance s34 4) 17 (0xffffffff9e378000#64)
  obtain ⟨u42,f38,H42⟩ := setReg (s := s38) H38 (by decide)
    (by cases a.preset <;> decide) i38 (by cases a.preset <;> decide) (decode38 _ _ H38.board)
    (retireAddi _ _ H38.agree H38.board _ _ _) rfl 17 (0xffffffff9e3779b1#64) (by decide) (by change cpuPut (cpuAdvance s38 4) 17 (s38.reg 17 + 0xfffffffffffff9b1#64) = _;rw [show s38.reg 17 = 0xffffffff9e378000#64 by simp (config := {decide := true}) only [s38,putSelf]];rfl)
    (ev := quiet e 38) (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  let s42 := cpuPut (cpuAdvance s38 4) 17 (0xffffffff9e3779b1#64)
  obtain ⟨u44,f42,H44⟩ := setShort (s := s42) H42 (by decide)
    (by cases a.preset <;> decide) i42 (by cases a.preset <;> decide) (decode42 _ _ H42.board)
    (retire42 _ _ H42.agree H42.board) rfl 15 (0) (by decide) (rfl)
    (ev := quiet e 42) (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  let s44 := cpuPut (cpuAdvance s42 2) 15 (0)
  refine ⟨u44,s44,⟨H44,?_,?_,?_,?_,?_,?_⟩,c,fun _ run => f26.pre (f28.pre (f30.pre (f32.pre (f34.pre (f38.pre (f42.pre (run)))))))⟩
  all_goals simp (config := {decide := true}) only [s44,s42,s38,s34,s32,s30,s28,b.lim,b.tab,b.seen,Layout.mask,Layout.row,Nat.zero_mul,Nat.add_zero,putOther,putSelf] <;>
    simp only [eq,layout,SeenProbe.slots,SeenProbe.table,SeenProbe.keys,SeenProbe.count,Args.base,addr,BitVec.ofNat_add] <;> first | rfl | exact BitVec.add_comm _ _

end Lantern.Proofs.RISCV64.SeenIndex
