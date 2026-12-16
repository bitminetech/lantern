import LanternProofs.RISCV64.SeenIndex.Store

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

open Lantern.Reference.SeenProbe (WriteIndex)
def indexLog (e : Env) (k p : Nat) : Event := ⟨pcAt e k,e.cpu.reg 2,[⟨true,addr p,4⟩],none⟩
structure Clear (e : Env) (a : Args) (l : Layout) (i : Nat) (u : SailMachine) (s : CPU) (k : Nat) : Prop where
  live : Ready e a.preset k u s
  seen : s.reg 10 = addr a.seen
  lim : s.reg 11 = addr l.slots
  tab : s.reg 12 = addr l.table
  num : s.reg 13 = addr i

structure Row (e : Env) (a : Args) (l : Layout) (i : Nat) (u : SailMachine) (s : CPU) (k : Nat) : Prop where
  live : Ready e a.preset k u s
  mask : s.reg 11 = l.mask
  tab : s.reg 12 = addr l.table
  ptr : s.reg 13 = addr (l.row i)
  lim : s.reg 14 = addr l.count
  num : s.reg 15 = addr i
  mul : s.reg 17 = 0xffffffff9e3779b1#64
theorem store18 (he : Entry m a) (eq : l = layout m a) (hindex : i < l.slots) {n : Nat} (bound : n < 2^32) (ha : admitted e m a) (H : Ready e a.preset 18 u s)
    (ptr : s.reg 5 = addr (l.cell i)) (value : s.reg 0 = addr (n)) :
    let post := store32Mem s.mem (addr (l.cell i)) ((addr (n)).setWidth 32)
    let dest := {cpuAdvance s 4 with mem := post}
    ∃ v, Fragment e u s v dest (indexLog e 18 (l.cell i)) ∧ Ready e a.preset 22 v dest ∧
      WriteIndex s.mem (l.cell i) (n) post := by
  intro post dest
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

  have rt : Retired e.canRead u s 4 i18 := retire_store_4 u s H.agree H.board 4 0 5 0 win al
  have cpu : cpuStep s i18 = dest := by
    change {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg 5 + (0#12).signExtend 64) ((s.reg 0).setWidth 32)} = _
    rw [loc,value]
  have obs : (⟨s.pc,s.reg 2,accesses s i18,none⟩ : Event) = indexLog e 18 (l.cell i) :=
    Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun x => [DataAccess.mk true x 4]) loc,rfl⟩
  have w : WriteIndex s.mem (l.cell i) (n) post := indexWrite _ _ _ fit bound
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨H.code.window,H.code.aligned,?_,H.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have := len a.preset
      have hw := H.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (w.frame _ (fun hw => ha.2.1.dataApart _ (hv.cellByte hindex hw) hi)).trans (H.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 H (by decide) (by cases a.preset <;> decide) _
    (by cases a.preset <;> decide) (decode18 _ _ H.board) rt rfl cpu obs (j := 22)
    (advanceAt (s := s) (i := 18) H.pc 4) code H.saved
  exact ⟨v,frag,rdy,w⟩

theorem store114 (he : Entry m a) (eq : l = layout m a) (hindex : i < l.slots) {n : Nat} (bound : n < 2^32) (ha : admitted e m a) (H : Ready e a.preset 114 u s)
    (ptr : s.reg 5 = addr (l.cell i)) (value : s.reg 15 = addr (n)) :
    let post := store32Mem s.mem (addr (l.cell i)) ((addr (n)).setWidth 32)
    let dest := {cpuAdvance s 4 with mem := post}
    ∃ v, Fragment e u s v dest (indexLog e 114 (l.cell i)) ∧ Ready e a.preset 118 v dest ∧
      WriteIndex s.mem (l.cell i) (n) post := by
  intro post dest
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

  have rt : Retired e.canRead u s 4 i114 := retire_store_4 u s H.agree H.board 4 15 5 0 win al
  have cpu : cpuStep s i114 = dest := by
    change {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg 5 + (0#12).signExtend 64) ((s.reg 15).setWidth 32)} = _
    rw [loc,value]
  have obs : (⟨s.pc,s.reg 2,accesses s i114,none⟩ : Event) = indexLog e 114 (l.cell i) :=
    Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun x => [DataAccess.mk true x 4]) loc,rfl⟩
  have w : WriteIndex s.mem (l.cell i) (n) post := indexWrite _ _ _ fit bound
  have code : Placed a.preset e.canRead e.base post := by
    refine ⟨H.code.window,H.code.aligned,?_,H.code.mapped⟩
    intro j hj
    have hi : image e (e.base + addr j) := by
      have := len a.preset
      have hw := H.code.window.noWrap
      unfold image Within
      rw [ha.1.size,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact (w.frame _ (fun hw => ha.2.1.dataApart _ (hv.cellByte hindex hw) hi)).trans (H.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 H (by decide) (by cases a.preset <;> decide) _
    (by cases a.preset <;> decide) (decode114 _ _ H.board) rt rfl cpu obs (j := 118)
    (advanceAt (s := s) (i := 114) H.pc 4) code H.saved
  exact ⟨v,frag,rdy,w⟩

end Lantern.Proofs.RISCV64.SeenIndex
