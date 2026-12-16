import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.SeenFindKey.Prepare

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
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

def shortLog (e : Env) (p : Nat) : Event := ⟨pcAt e 68,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩

theorem readCell (he : Entry .find m a) (ha : admitted e m a)
    (H : Ready e a.preset 68 u s) (hs : s.mem = m) (ptr : s.reg 14 = addr (cell m a h)) :
    let dest := cpuPut (cpuAdvance s 4) 5 (addr (pos m a h))
    ∃ v, Fragment e u s v dest (shortLog e (cell m a h)) ∧ Ready e a.preset 72 v dest := by
  have loc : s.reg 14 + (0#12).signExtend 64 = addr (cell m a h) := by rw [ptr];exact BitVec.add_zero _
  have fit := he.cellFit h
  have base := he.geom.extentFits
  have lo := (he.cellBounds h).1
  have hi := (he.cellBounds h).2
  obtain ⟨_,_,r,g,_⟩ := he.bounds
  unfold row at r
  unfold Fits at fit base
  have win : RAMWindow (s.reg 14 + (0#12).signExtend 64) 4 := by
    rw [loc,show cell m a h = a.seen + (cell m a h - a.seen) by omega,addr,BitVec.ofNat_add]
    exact ha.2.2.1.offset (by omega)
  have al : (s.reg 14 + (0#12).signExtend 64).toNat % 4 = 0 := by
    rw [loc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show cell m a h < 2^64 by omega)]
    have := he.geom.indexAligned
    have := he.geom.baseAligned
    unfold cell table
    omega
  have span : canReadSpan e.canRead (s.reg 14 + (0#12).signExtend 64) 4 = true := by
    rw [loc]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (he.cellByte (h := h)
      (by rw [← BitVec.ofNat_add];exact inRange fit hj)))
  have ret : Retired e.canRead u s 4 i68 :=
    lantern_node_aggregate.retire_load_4 u s H.agree H.board 4 14 5 0 win al span
  apply setReg H (by decide) (by cases a.preset <;> decide) i68 (by cases a.preset <;> decide)
    (decode68 _ _ H.board) ret rfl 5 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 5 ((read32Mem s.mem (s.reg 14 + (0#12).signExtend 64)).zeroExtend 64) = _
    rw [loc,hs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat _ _ fit,BitVec.toNat_ofNat];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩

def probeLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Addr) :=
  [quiet e 58,quiet e 62,quiet e 66,shortLog e (cell m a h),quiet e 72]

theorem probe (he : Entry .find m a) (ha : admitted e m a)
    {s58 : CPU} {u58 : SailMachine} (b : Row e a m h 58 u58 s58) :
    ∃ w t, Row e a m (slot m a h) (if pos m a h = 0 then 134 else 76) w t ∧
      t.reg 5 = addr (pos m a h) ∧ ∀ l, Runs e m a w t l → Runs e m a u58 s58 (probeLog e m a h ++ l) := by
  have H58 := b.live
  obtain ⟨u62,f58,H62⟩ := setReg (s := s58) H58 (by decide)
    (by cases a.preset <;> decide) i58 (by cases a.preset <;> decide) (decode58 _ _ H58.board)
    (retire58 _ _ H58.agree H58.board) rfl 15 (slot m a h) (by decide) (by
      change cpuPut (cpuAdvance s58 4) 15 (s58.reg 15 &&& s58.reg 6) = _
      rw [b.ix,b.mask];rfl)
    (ev := quiet e 58) (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩)
  let s62 := cpuPut (cpuAdvance s58 4) 15 (slot m a h)
  obtain ⟨u66,f62,H66⟩ := setReg (s := s62) H62 (by decide)
    (by cases a.preset <;> decide) i62 (by cases a.preset <;> decide) (decode62 _ _ H62.board)
    (retireSll _ _ H62.agree H62.board _ _ _) rfl 14 (slot m a h <<< (2 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s62 4) 14 (s62.reg 15 <<< (2 : Nat)) = _
      rw [show s62.reg 15 = slot m a h by simp (config := {decide := true}) only [s62,putSelf]])
    (ev := quiet e 62) (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩)
  let s66 := cpuPut (cpuAdvance s62 4) 14 (slot m a h <<< (2 : Nat))
  obtain ⟨u68,f66,H68⟩ := setShort (s := s66) H66 (by decide)
    (by cases a.preset <;> decide) i66 (by cases a.preset <;> decide) (decode66 _ _ H66.board)
    (retire66 _ _ H66.agree H66.board) rfl 14 (addr (cell m a h)) (by decide) (by
      change cpuPut (cpuAdvance s66 2) 14 (s66.reg 14 + s66.reg 13) = _
      rw [cell_eq,BitVec.add_comm]
      simp (config := {decide := true}) only [s66,s62,putSelf,putOther,b.table])
    (ev := quiet e 66) (Event.mk.injEq .. |>.mpr ⟨H66.pc,H66.sp,rfl,rfl⟩)
  let s68 := cpuPut (cpuAdvance s66 2) 14 (addr (cell m a h))

  have ptr : s68.reg 14 = addr (cell m a h) := by simp (config := {decide := true}) only [s68,putSelf]
  obtain ⟨u72,f68,H72⟩ := readCell he ha H68 b.mem ptr
  let s72 := cpuPut (cpuAdvance s68 4) 5 (addr (pos m a h))
  let k := if pos m a h = 0 then 134 else 76
  have cpu : cpuStep s72 i72 = {s72 with pc := pcAt e k} := by
    have reg : s72.reg 5 = addr (pos m a h) := by simp (config := {decide := true}) only [s72,putSelf]
    have eq : (s72.reg 5 = s72.reg 0) ↔ pos m a h = 0 := by
      rw [reg,show s72.reg 0 = 0#64 from rfl,← BitVec.toNat_inj,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := he.posLt h;omega)]
      rfl
    change (if decide (s72.reg 5 = s72.reg 0) then {s72 with pc := s72.pc + 62} else cpuAdvance s72 4) = _
    have pc : s72.pc = pcAt e 72 := H72.pc
    simp only [decide_eq_true_eq,eq,pc,pcAt,k,cpuAdvance]
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨w,f72,H76⟩ := branch H72 (by decide) (by cases a.preset <;> decide) i72
    (by cases a.preset <;> decide) (decode72 _ _ H72.board)
    (retire72 _ _ H72.agree H72.board (H72.even (by decide) (by cases a.preset <;> decide))) rfl k cpu rfl
  refine ⟨w,_,⟨H76,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ run =>
    f58.pre (f62.pre (f66.pre (f68.pre (f72.pre run))))⟩
  all_goals change s72.reg _ = _;simp (config := {decide := true}) only
    [s72,s68,s66,s62,putOther,putSelf,b.key,b.out,b.table,b.keys,b.mask]

end Lantern.Proofs.RISCV64.SeenFindKey
