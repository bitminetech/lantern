import LanternProofs.RISCV64.SeenFindKey.Words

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

def advanceLog (e : Env) := [quiet e 130,quiet e 132]

theorem advance {s130 : CPU} (b : Row e a m (slot m a h) 130 u s130) :
    ∃ w t, Row e a m (SeenProbe.next m a h) 58 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s130 (advanceLog e ++ l) := by
  have H130 := b.live
  obtain ⟨u132,f130,H132⟩ := setShort (s := s130) H130 (by decide)
    (by cases a.preset <;> decide) i130 (by cases a.preset <;> decide) (decode130 _ _ H130.board)
    (retire130 _ _ H130.agree H130.board) rfl 15 (SeenProbe.next m a h) (by decide) (by
      change cpuPut (cpuAdvance s130 2) 15 (s130.reg 15 + 1) = _
      rw [b.ix];rfl)
    (ev := quiet e 130) (Event.mk.injEq .. |>.mpr ⟨H130.pc,H130.sp,rfl,rfl⟩)
  let s132 := cpuPut (cpuAdvance s130 2) 15 (SeenProbe.next m a h)
  have target : cpuStep s132 i132 = {s132 with pc := pcAt e 58} := by
    change ({s132 with pc := s132.pc + (-74#64)} : CPU) = _
    rw [show s132.pc = pcAt e 132 from H132.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w,f132,H'⟩ := shortBranch H132 (by decide) (by cases a.preset <;> decide)
    i132 (by cases a.preset <;> decide) (decode132 _ _ H132.board)
    (retire132 _ _ H132.agree H132.board (H132.even (by decide) (by cases a.preset <;> decide)))
    rfl 58 target rfl

  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f130.pre (f132.pre run)⟩
  all_goals change s132.reg _ = _;simp (config := {decide := true}) only
    [s132,putOther,putSelf,b.key,b.out,b.table,b.keys,b.mask]

theorem close (ha : admitted e m a) (h : Ready e a.preset 144 u s)
    (ok : Post .find m a (s.reg 10).toNat s.mem) :
    Runs e m a u s [quiet e 144] := by
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [h.unchanged 1 (by decide)];exact ha.2.1.raEven
  obtain ⟨v,rt,_,ag,sys⟩ := retireReturn u s h.agree h.board even
  have step := step16 h.agree h.board h.code _ (by cases a.preset <;> decide)
    (by cases a.preset <;> decide) h.pc (by cases a.preset <;> decide) i144
    (by cases a.preset <;> decide) (decode144 _ _ h.board) rt
  let final : Final := ⟨v,cpuStep s i144⟩
  have obs : (⟨s.pc,s.reg 2,accesses s i144,none⟩ : Event) = quiet e 144 := by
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

end Lantern.Proofs.RISCV64.SeenFindKey
