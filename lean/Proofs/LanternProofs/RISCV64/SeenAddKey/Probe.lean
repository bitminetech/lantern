import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.SeenAddKey.Prepare

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddKey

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

def shortLog (e : Env) (p : Nat) : Event := ⟨pcAt e 62,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩

theorem readCell (he : Entry .add m a) (ha : admitted e m a)
    (H : Ready e a.preset 62 u s) (hs : s.mem = m) (ptr : s.reg 14 = addr (cell m a h)) :
    let dest := cpuPut (cpuAdvance s 4) 5 (addr (pos m a h))
    ∃ v, Fragment e u s v dest (shortLog e (cell m a h)) ∧ Ready e a.preset 66 v dest := by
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
  have ret : Retired e.canRead u s 4 i62 :=
    lantern_node_aggregate.retire_load_4 u s H.agree H.board 4 14 5 0 win al span
  apply setReg H (by decide) (by cases a.preset <;> decide) i62 (by cases a.preset <;> decide)
    (decode62 _ _ H.board) ret rfl 5 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 5 ((read32Mem s.mem (s.reg 14 + (0#12).signExtend 64)).zeroExtend 64) = _
    rw [loc,hs]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat _ _ fit,BitVec.toNat_ofNat];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩

def probeLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Addr) :=
  [quiet e 52,quiet e 56,quiet e 60,shortLog e (cell m a h),quiet e 66]

theorem probe (he : Entry .add m a) (ha : admitted e m a)
    {s52 : CPU} {u52 : SailMachine} (b : Row e a m h 52 u52 s52) :
    ∃ w t, Row e a m (slot m a h) (if pos m a h = 0 then 74 else 70) w t ∧
      t.reg 14 = addr (cell m a h) ∧ ∀ l, Runs e m a w t l → Runs e m a u52 s52 (probeLog e m a h ++ l) := by
  have H52 := b.live
  obtain ⟨u56,f52,H56⟩ := setReg (s := s52) H52 (by decide)
    (by cases a.preset <;> decide) i52 (by cases a.preset <;> decide) (decode52 _ _ H52.board)
    (retire52 _ _ H52.agree H52.board) rfl 15 (slot m a h) (by decide) (by
      change cpuPut (cpuAdvance s52 4) 15 (s52.reg 15 &&& s52.reg 6) = _
      rw [b.ix,b.mask];rfl)
    (ev := quiet e 52) (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩)
  let s56 := cpuPut (cpuAdvance s52 4) 15 (slot m a h)
  obtain ⟨u60,f56,H60⟩ := setReg (s := s56) H56 (by decide)
    (by cases a.preset <;> decide) i56 (by cases a.preset <;> decide) (decode56 _ _ H56.board)
    (retireSll _ _ H56.agree H56.board _ _ _) rfl 14 (slot m a h <<< (2 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s56 4) 14 (s56.reg 15 <<< (2 : Nat)) = _
      rw [show s56.reg 15 = slot m a h by simp (config := {decide := true}) only [s56,putSelf]])
    (ev := quiet e 56) (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  let s60 := cpuPut (cpuAdvance s56 4) 14 (slot m a h <<< (2 : Nat))
  obtain ⟨u62,f60,H62⟩ := setShort (s := s60) H60 (by decide)
    (by cases a.preset <;> decide) i60 (by cases a.preset <;> decide) (decode60 _ _ H60.board)
    (retire60 _ _ H60.agree H60.board) rfl 14 (addr (cell m a h)) (by decide) (by
      change cpuPut (cpuAdvance s60 2) 14 (s60.reg 14 + s60.reg 13) = _
      rw [cell_eq,BitVec.add_comm]
      simp (config := {decide := true}) only [s60,s56,putSelf,putOther,b.table])
    (ev := quiet e 60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  let s62 := cpuPut (cpuAdvance s60 2) 14 (addr (cell m a h))

  have ptr : s62.reg 14 = addr (cell m a h) := by simp (config := {decide := true}) only [s62,putSelf]
  obtain ⟨u66,f62,H66⟩ := readCell he ha H62 b.mem ptr
  let s66 := cpuPut (cpuAdvance s62 4) 5 (addr (pos m a h))
  let k := if pos m a h = 0 then 74 else 70
  have cpu : cpuStep s66 i66 = {s66 with pc := pcAt e k} := by
    have reg : s66.reg 5 = addr (pos m a h) := by simp (config := {decide := true}) only [s66,putSelf]
    have eq : (s66.reg 5 = s66.reg 0) ↔ pos m a h = 0 := by
      rw [reg,show s66.reg 0 = 0#64 from rfl,← BitVec.toNat_inj,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := he.posLt h;omega)]
      rfl
    change (if decide (s66.reg 5 = s66.reg 0) then {s66 with pc := s66.pc + 8} else cpuAdvance s66 4) = _
    have pc : s66.pc = pcAt e 66 := H66.pc
    simp only [decide_eq_true_eq,eq,pc,pcAt,k,cpuAdvance]
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨w,f66,H70⟩ := branch H66 (by decide) (by cases a.preset <;> decide) i66
    (by cases a.preset <;> decide) (decode66 _ _ H66.board)
    (retire66 _ _ H66.agree H66.board (H66.even (by decide) (by cases a.preset <;> decide))) rfl k cpu rfl
  refine ⟨w,_,⟨H70,b.mem,?_,?_,?_,?_,?_⟩,?_,fun _ run =>
    f52.pre (f56.pre (f60.pre (f62.pre (f66.pre run))))⟩
  all_goals change s66.reg _ = _;simp (config := {decide := true}) only
    [s66,s62,s60,s56,putOther,putSelf,b.key,b.table,b.keys,b.mask]

end Lantern.Proofs.RISCV64.SeenAddKey
