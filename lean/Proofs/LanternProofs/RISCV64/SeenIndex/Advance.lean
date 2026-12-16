import LanternProofs.RISCV64.SeenIndex.Probe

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

def advanceLog (e : Env) := [quiet e 110,quiet e 112]

theorem advance {s110 : CPU}
    (b : Cursor e a l i (l.slot h) u s110 110) (c : Installed m l s110.mem T) :
    ∃ v t, Cursor e a l i (l.next h) v t 92 ∧ Installed m l t.mem T ∧
      Path e m a u s110 v t (advanceLog e) := by
  have H110 := b.live
  obtain ⟨u112,f110,H112⟩ := setShort (s := s110) H110 (by decide)
    (by cases a.preset <;> decide) i110 (by cases a.preset <;> decide) (decode110 _ _ H110.board)
    (retire110 _ _ H110.agree H110.board) rfl 16 (l.next h) (by decide) (by change cpuPut (cpuAdvance s110 2) 16 (s110.reg 16 + 1) = _;rw [b.ix];rfl)
    (ev := quiet e 110) (Event.mk.injEq .. |>.mpr ⟨H110.pc,H110.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s110 2) 16 (l.next h)
  have target : cpuStep s112 i112 = {s112 with pc := pcAt e 92} := by
    change ({s112 with pc := s112.pc + (-20#64)} : CPU) = _
    rw [show s112.pc = pcAt e 112 from H112.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w',f112,J⟩ := shortBranch H112 (by decide) (by cases a.preset <;> decide)
    i112 (by cases a.preset <;> decide) (decode112 _ _ H112.board)
    (retire112 _ _ H112.agree H112.board (H112.even (by decide) (by cases a.preset <;> decide))) rfl 92 target rfl

  refine ⟨_,_,⟨J,?_,?_,?_,?_,?_,?_,?_⟩,c,fun _ run => f110.pre (f112.pre run)⟩
  all_goals change s112.reg _ = _
  all_goals simp (config := {decide := true}) only [s112,putOther,putSelf,b.mask,b.tab,b.ptr,b.num,b.lim,b.mul]

def putLog (e : Env) (l : Layout) (h : Addr) :=
  [indexLog e 114 (l.cell (l.slot h).toNat),quiet e 118,quiet e 122]

theorem putKey (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.count) {s114 : CPU}
    (b : Cursor e a l i (l.slot h) u s114 114) (c : Installed m l s114.mem T)
    (ptr : s114.reg 5 = addr (l.cell (l.slot h).toNat)) :
    ∃ v t, Row e a l (i+1) v t 44 ∧ Installed m l t.mem (place T (l.slot h).toNat (i+1)) ∧
      Path e m a u s114 v t (putLog e l h) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  obtain ⟨u118,f114,H118,w⟩ := store114 he eq (hv.slotLt h) (hv.index32 hi) ha b.live ptr b.num
  let s118 := {cpuAdvance s114 4 with mem := store32Mem s114.mem (addr (l.cell (l.slot h).toNat)) ((addr (i+1)).setWidth 32)}
  change Ready e a.preset 118 u118 s118 at H118
  obtain ⟨u122,f118,H122⟩ := setReg (s := s118) H118 (by decide)
    (by cases a.preset <;> decide) i118 (by cases a.preset <;> decide) (decode118 _ _ H118.board)
    (retireAddi _ _ H118.agree H118.board _ _ _) rfl 13 (addr (l.row (i+1))) (by decide) (by change cpuPut (cpuAdvance s118 4) 13 (s118.reg 13 + 32#64) = _;rw [show s118.reg 13 = addr (l.row i) from b.ptr,row_succ];unfold addr;rw [BitVec.ofNat_add])
    (ev := quiet e 118) (Event.mk.injEq .. |>.mpr ⟨H118.pc,H118.sp,rfl,rfl⟩)
  let s122 := cpuPut (cpuAdvance s118 4) 13 (addr (l.row (i+1)))
  have target : cpuStep s122 i122 = {s122 with pc := pcAt e 44} := by
    change ({s122 with pc := s122.pc + (-78#64)} : CPU) = _
    rw [show s122.pc = pcAt e 122 from H122.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w',f122,J⟩ := shortBranch H122 (by decide) (by cases a.preset <;> decide)
    i122 (by cases a.preset <;> decide) (decode122 _ _ H122.board)
    (retire122 _ _ H122.agree H122.board (H122.even (by decide) (by cases a.preset <;> decide))) rfl 44 target rfl

  refine ⟨_,_,⟨J,?_,?_,?_,?_,?_,?_⟩,c.set hv (hv.slotLt h) w,fun _ run => f114.pre (f118.pre (f122.pre run))⟩
  all_goals change s122.reg _ = _
  all_goals simp (config := {decide := true}) only [s122,putOther,putSelf]
  · exact b.mask
  · exact b.tab
  · exact b.lim
  · exact b.num
  · exact b.mul

end Lantern.Proofs.RISCV64.SeenIndex
