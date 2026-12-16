import LanternProofs.RISCV64.SeenAddKey.Store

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
theorem close (ha : admitted e m a) (h : Ready e a.preset 132 u s)
    (ok : Post .add m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e 132] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i132
    (by cases a.preset <;> decide) (decode132 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i132⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i132,none⟩ : Event) = quiet e 132 := by
    rw [h.pc,h.sp];rfl
  refine ⟨final,?_,⟨?_,?_⟩,sys,ok⟩
  · rw [← obs]
    exact .last rfl step rfl ag
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even,h.unchanged 1 (by decide)]
  · intro r hr
    apply h.unchanged
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨l,hl⟩


def indexLog (e : Env) (p : Nat) : Event := ⟨pcAt e 126,e.cpu.reg 2,[⟨true,addr p,4⟩],none⟩
def endLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Addr) :=
  [writeLog e 122 (a.seen+16),indexLog e (cell m a h),quiet e 130,quiet e 132]

theorem writeCell (he : Entry .add m a) (ha : admitted e m a) (H : Ready e a.preset 126 u s)
    (ptr : s.reg 14 = addr (cell m a h)) (value : s.reg 6 = addr (count m a+1)) :
    let post := store32Mem s.mem (addr (cell m a h)) ((addr (count m a+1)).setWidth 32)
    let dest := {cpuAdvance s 4 with mem := post}
    ∃ v, Fragment e u s v dest (indexLog e (cell m a h)) ∧ Ready e a.preset 130 v dest ∧
      WriteIndex s.mem (cell m a h) (count m a+1) post := by
  intro post dest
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

  have rt : Retired e.canRead u s 4 i126 := retire_store_4 u s H.agree H.board 4 6 14 0 win al
  have cpu : cpuStep s i126 = dest := by
    change {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg 14 + (0#12).signExtend 64) ((s.reg 6).setWidth 32)} = _
    rw [loc,value]
  have obs : (⟨s.pc,s.reg 2,accesses s i126,none⟩ : Event) = indexLog e (cell m a h) :=
    Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,congrArg (fun x => [DataAccess.mk true x 4]) loc,rfl⟩
  have w : WriteIndex s.mem (cell m a h) (count m a+1) post := indexWrite _ _ _ fit he.countBound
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
    exact (w.frame _ (fun hw => ha.2.1.dataApart _ (he.indexByte hw) hi)).trans (H.code.loaded j hj)
  obtain ⟨v,frag,rdy⟩ := exec32 H (by decide) (by cases a.preset <;> decide) _
    (by cases a.preset <;> decide) (decode126 _ _ H.board) rt rfl cpu obs (j := 130)
    (advanceAt (s := s) (i := 126) H.pc 4) code H.saved
  exact ⟨v,frag,rdy,w⟩

theorem publishCount (he : Entry .add m a) (ha : admitted e m a) {last : Addr} {ans : Nat}
    (p : Seek .add m a (start m a) n last ans) (H : Ready e a.preset 122 u s)
    (seen : s.reg 10 = addr a.seen) (value : s.reg 6 = addr (count m a+1))
    (ptr : s.reg 14 = addr (cell m a last)) (prog : Copy m a s.mem 32) :
    Runs e m a u s (endLog e m a last) := by
  have bound := he.countBound
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have ram : RAMWindow (addr (a.seen+16)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact ha.2.2.1.offset (by omega)
  obtain ⟨u126,f122,H126,w⟩ := write ha H (by decide) (by cases a.preset <;> decide)
    6 10 16 (a.seen+16) (count m a+1) (by rw [seen];unfold addr;rw [BitVec.ofNat_add];rfl)
    value he.counterFit (by have := he.geom.baseAligned;omega) ram (by omega) (fun _ => he.counterByte)
    (by cases a.preset <;> decide) (decode122 _ _ H.board)
  obtain ⟨u130,f126,H130,x⟩ := writeCell (h := last) he ha H126 ptr value
  let s126 := {cpuAdvance s 4 with mem := store64Mem s.mem (addr (a.seen+16)) (addr (count m a+1))}
  let s130 := {cpuAdvance s126 4 with mem := store32Mem s126.mem (addr (cell m a last)) ((addr (count m a+1)).setWidth 32)}
  obtain ⟨u132,f130,H132⟩ := setShort (s := s130) H130 (by decide)
    (by cases a.preset <;> decide) i130 (by cases a.preset <;> decide) (decode130 _ _ H130.board)
    (retire130 _ _ H130.agree H130.board) rfl 10 (addr 0) (by decide) (rfl)
    (ev := quiet e 130) (Event.mk.injEq .. |>.mpr ⟨H130.pc,H130.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s130 2) 10 (addr 0)
  have ok : Post .add m a (s132.reg 10).toNat s132.mem := by
    have status : s132.reg 10 = addr 0 := by simp (config := {decide := true}) only [s132,putSelf]
    rw [status]
    exact finishInsert he p prog w x
  exact f122.pre (f126.pre (f130.pre (close ha H132 ok)))

end Lantern.Proofs.RISCV64.SeenAddKey
