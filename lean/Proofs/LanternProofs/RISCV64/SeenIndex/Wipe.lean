import LanternProofs.RISCV64.SeenIndex.Prepare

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

def wipeLog (e : Env) (l : Layout) (i : Nat) :=
  [quiet e 12, quiet e 16,indexLog e 18 (l.cell i),quiet e 22,quiet e 24]

theorem wipe (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.slots) {s12 : CPU} (b : Clear e a l i u s12 12) (c : Cleared m l s12.mem 0 i) :
    ∃ v t, Clear e a l (i+1) v t 8 ∧ Cleared m l t.mem 0 (i+1) ∧
      Path e m a u s12 v t (wipeLog e l i) := by
  have H12 := b.live
  obtain ⟨u16,f12,H16⟩ := setReg (s := s12) H12 (by decide)
    (by cases a.preset <;> decide) i12 (by cases a.preset <;> decide) (decode12 _ _ H12.board)
    (retireSll _ _ H12.agree H12.board _ _ _) rfl 5 (s12.reg 13 <<< (2 : Nat)) (by decide) (rfl)
    (ev := quiet e 12) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  let s16 := cpuPut (cpuAdvance s12 4) 5 (s12.reg 13 <<< (2 : Nat))
  obtain ⟨u18,f16,H18⟩ := setShort (s := s16) H16 (by decide)
    (by cases a.preset <;> decide) i16 (by cases a.preset <;> decide) (decode16 _ _ H16.board)
    (retire16 _ _ H16.agree H16.board) rfl 5 (s16.reg 5 + s16.reg 12) (by decide) (rfl)
    (ev := quiet e 16) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  let s18 := cpuPut (cpuAdvance s16 2) 5 (s16.reg 5 + s16.reg 12)

  have ptr : s18.reg 5 = addr (l.cell i) := by
    simp (config := {decide := true}) only [s18,s16,putSelf,putOther,b.tab,b.num,cell_eq]
    exact BitVec.add_comm _ _
  obtain ⟨u22,f18,H22,w⟩ := store18 (n := 0) he eq hi (by decide) ha H18 ptr rfl
  let s22 := {cpuAdvance s18 4 with mem := store32Mem s18.mem (addr (l.cell i)) 0}
  obtain ⟨u24,f22,H24⟩ := setShort (s := s22) H22 (by decide)
    (by cases a.preset <;> decide) i22 (by cases a.preset <;> decide) (decode22 _ _ H22.board)
    (retire22 _ _ H22.agree H22.board) rfl 13 (s22.reg 13 + 1) (by decide) (rfl)
    (ev := quiet e 22) (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  let s24 := cpuPut (cpuAdvance s22 2) 13 (s22.reg 13 + 1)
  have target : cpuStep s24 i24 = {s24 with pc := pcAt e 8} := by
    change ({s24 with pc := s24.pc + (-16#64)} : CPU) = _
    rw [show s24.pc = pcAt e 24 from H24.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w',f24,J⟩ := shortBranch H24 (by decide) (by cases a.preset <;> decide)
    i24 (by cases a.preset <;> decide) (decode24 _ _ H24.board)
    (retire24 _ _ H24.agree H24.board (H24.even (by decide) (by cases a.preset <;> decide))) rfl 8 target rfl

  have hv : Valid l a := eq.symm ▸ he.valid
  refine ⟨_,_,⟨J,?_,?_,?_,?_⟩,c.up hv hi w,fun _ run => f12.pre (f16.pre (f18.pre (f22.pre (f24.pre run))))⟩
  all_goals change s24.reg _ = _
  all_goals simp (config := {decide := true}) only [s24,putOther,putSelf]
  · exact b.seen
  · exact b.lim
  · exact b.tab
  · rw [show s22.reg 13 = addr i from b.num];unfold addr;rw [BitVec.ofNat_add];rfl

end Lantern.Proofs.RISCV64.SeenIndex
