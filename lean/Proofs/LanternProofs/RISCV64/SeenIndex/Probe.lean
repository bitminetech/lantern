import LanternProofs.RISCV64.lantern_node_aggregate.Body
import LanternProofs.RISCV64.SeenIndex.Digest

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
def shortLog (e : Env) (p : Nat) : Event := ⟨pcAt e 102,e.cpu.reg 2,[⟨false,addr p,4⟩],none⟩

theorem readCell (he : Entry m a) (ha : admitted e m a)
    (H : Ready e a.preset 102 u s) (eq : l = layout m a) (hindex : i < l.slots) (ptr : s.reg 5 = addr (l.cell i)) :
    let dest := cpuPut (cpuAdvance s 4) 6 (addr (u32At s.mem (l.cell i)))
    ∃ v, Fragment e u s v dest (shortLog e (l.cell i)) ∧ Ready e a.preset 106 v dest := by
  have loc : s.reg 5 + (0#12).signExtend 64 = addr (l.cell i) := by rw [ptr];exact BitVec.add_zero _
  have hv : Valid l a := eq.symm ▸ he.valid
  have fit := hv.cellFit hindex
  have base := hv.fits
  have lo := hv.fixed
  have hi := hv.index
  have rows := hv.rows
  unfold Layout.row at rows
  unfold Fits at fit base
  have bounds : a.seen ≤ l.cell i ∧ l.cell i + 4 ≤ a.seen + a.extent := by unfold Layout.cell;omega
  have win : RAMWindow (s.reg 5 + (0#12).signExtend 64) 4 := by
    rw [loc,show l.cell i = a.seen + (l.cell i - a.seen) by omega,addr,BitVec.ofNat_add]
    exact ha.2.2.offset (by omega)
  have al : (s.reg 5 + (0#12).signExtend 64).toNat % 4 = 0 := by
    rw [loc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show l.cell i < 2^64 by omega)]
    have := he.geom.indexAligned
    have := he.geom.baseAligned
    simp only [eq,Layout.cell,layout,SeenProbe.table,Args.base]
    omega

  have span : canReadSpan e.canRead (s.reg 5 + (0#12).signExtend 64) 4 = true := by
    rw [loc]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (hv.cellByte hindex
      (by rw [← BitVec.ofNat_add];exact inRange fit hj)))
  have ret : Retired e.canRead u s 4 i102 :=
    lantern_node_aggregate.retire_load_4 u s H.agree H.board 4 5 6 0 win al span
  apply setReg H (by decide) (by cases a.preset <;> decide) i102 (by cases a.preset <;> decide)
    (decode102 _ _ H.board) ret rfl 6 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 6 ((read32Mem s.mem (s.reg 5 + (0#12).signExtend 64)).zeroExtend 64) = _
    rw [loc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,lantern_node_aggregate.readOffsetNat _ _ fit,BitVec.toNat_ofNat]
  · exact Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩


def probeLog (e : Env) (l : Layout) (h : Addr) :=
  [quiet e 92,quiet e 96,quiet e 100,shortLog e (l.cell (l.slot h).toNat),quiet e 106]

theorem inspectCell (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    {s92 : CPU} (b : Cursor e a l i h u s92 92) (c : Installed m l s92.mem T) :
    ∃ v t, Cursor e a l i (l.slot h) v t (if T (l.slot h).toNat = 0 then 114 else 110) ∧
      Installed m l t.mem T ∧ t.reg 5 = addr (l.cell (l.slot h).toNat) ∧
      Path e m a u s92 v t (probeLog e l h) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  have H92 := b.live
  obtain ⟨u96,f92,H96⟩ := setReg (s := s92) H92 (by decide)
    (by cases a.preset <;> decide) i92 (by cases a.preset <;> decide) (decode92 _ _ H92.board)
    (retire92 _ _ H92.agree H92.board) rfl 16 (l.slot h) (by decide) (by
      change cpuPut (cpuAdvance s92 4) 16 (s92.reg 16 &&& s92.reg 11) = _
      rw [b.ix,b.mask];rfl)
    (ev := quiet e 92) (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)
  let s96 := cpuPut (cpuAdvance s92 4) 16 (l.slot h)
  obtain ⟨u100,f96,H100⟩ := setReg (s := s96) H96 (by decide)
    (by cases a.preset <;> decide) i96 (by cases a.preset <;> decide) (decode96 _ _ H96.board)
    (retireSll _ _ H96.agree H96.board _ _ _) rfl 5 (l.slot h <<< (2 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s96 4) 5 (s96.reg 16 <<< (2 : Nat)) = _
      rw [show s96.reg 16 = l.slot h by simp (config := {decide := true}) only [s96,putSelf]])
    (ev := quiet e 96) (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩)
  let s100 := cpuPut (cpuAdvance s96 4) 5 (l.slot h <<< (2 : Nat))
  obtain ⟨u102,f100,H102⟩ := setShort (s := s100) H100 (by decide)
    (by cases a.preset <;> decide) i100 (by cases a.preset <;> decide) (decode100 _ _ H100.board)
    (retire100 _ _ H100.agree H100.board) rfl 5 (addr (l.cell (l.slot h).toNat)) (by decide) (by
      change cpuPut (cpuAdvance s100 2) 5 (s100.reg 5 + s100.reg 12) = _
      rw [slot_eq,BitVec.add_comm]
      simp (config := {decide := true}) only [s100,s96,putSelf,putOther,b.tab])
    (ev := quiet e 100) (Event.mk.injEq .. |>.mpr ⟨H100.pc,H100.sp,rfl,rfl⟩)
  let s102 := cpuPut (cpuAdvance s100 2) 5 (addr (l.cell (l.slot h).toNat))

  have ptr : s102.reg 5 = addr (l.cell (l.slot h).toNat) := by simp (config := {decide := true}) only [s102,putSelf]
  obtain ⟨u106,f102,H106⟩ := readCell he ha H102 eq (hv.slotLt h) ptr
  have val : u32At s102.mem (l.cell (l.slot h).toNat) = T (l.slot h).toNat := c.data _ (hv.slotLt h)
  rw [val] at f102 H106
  let s106 := cpuPut (cpuAdvance s102 4) 6 (addr (T (l.slot h).toNat))
  change Ready e a.preset 106 u106 s106 at H106
  let k := if T (l.slot h).toNat = 0 then 114 else 110
  have cpu : cpuStep s106 i106 = {s106 with pc := pcAt e k} := by
    have reg : s106.reg 6 = addr (T (l.slot h).toNat) := by simp (config := {decide := true}) only [s106,putSelf]
    have lt := narrow s102.mem (l.cell (l.slot h).toNat)
    rw [val] at lt
    have cond : (s106.reg 6 = s106.reg 0) ↔ T (l.slot h).toNat = 0 := by
      rw [reg,show s106.reg 0 = 0#64 from rfl,← BitVec.toNat_inj,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    change (if decide (s106.reg 6 = s106.reg 0) then {s106 with pc := s106.pc + 8} else cpuAdvance s106 4) = _
    have pc : s106.pc = pcAt e 106 := H106.pc
    simp only [decide_eq_true_eq,cond,pc,pcAt,k,cpuAdvance]
    split <;> rw [BitVec.add_assoc] <;> rfl
  obtain ⟨w,f106,H110⟩ := branch H106 (by decide) (by cases a.preset <;> decide) i106
    (by cases a.preset <;> decide) (decode106 _ _ H106.board)
    (retire106 _ _ H106.agree H106.board (H106.even (by decide) (by cases a.preset <;> decide))) rfl k cpu rfl
  refine ⟨w,_,⟨H110,?_,?_,?_,?_,?_,?_,?_⟩,c,?_,fun _ run =>
    f92.pre (f96.pre (f100.pre (f102.pre (f106.pre run))))⟩
  all_goals change s106.reg _ = _;simp (config := {decide := true}) only
    [s106,s102,s100,s96,putOther,putSelf,b.tab,b.mask,b.ptr,b.lim,b.num,b.mul]

end Lantern.Proofs.RISCV64.SeenIndex
