import LanternProofs.RISCV64.SeenAddKey.Probe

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

def advanceLog (e : Env) := [quiet e 70,quiet e 72]

theorem advance {s70 : CPU} (b : Row e a m (slot m a h) 70 u s70) :
    ∃ w t, Row e a m (SeenProbe.next m a h) 52 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s70 (advanceLog e ++ l) := by
  have H70 := b.live
  obtain ⟨u72,f70,H72⟩ := setShort (s := s70) H70 (by decide)
    (by cases a.preset <;> decide) i70 (by cases a.preset <;> decide) (decode70 _ _ H70.board)
    (retire70 _ _ H70.agree H70.board) rfl 15 (SeenProbe.next m a h) (by decide) (by
      change cpuPut (cpuAdvance s70 2) 15 (s70.reg 15 + 1) = _
      rw [b.ix];rfl)
    (ev := quiet e 70) (Event.mk.injEq .. |>.mpr ⟨H70.pc,H70.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s70 2) 15 (SeenProbe.next m a h)
  have target : cpuStep s72 i72 = {s72 with pc := pcAt e 52} := by
    change ({s72 with pc := s72.pc + (-20#64)} : CPU) = _
    rw [show s72.pc = pcAt e 72 from H72.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w,f72,H'⟩ := shortBranch H72 (by decide) (by cases a.preset <;> decide)
    i72 (by cases a.preset <;> decide) (decode72 _ _ H72.board)
    (retire72 _ _ H72.agree H72.board (H72.even (by decide) (by cases a.preset <;> decide)))
    rfl 52 target rfl

  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_⟩,fun _ run => f70.pre (f72.pre run)⟩
  all_goals change s72.reg _ = _;simp (config := {decide := true}) only
    [s72,putOther,putSelf,b.key,b.table,b.keys,b.mask]

end Lantern.Proofs.RISCV64.SeenAddKey
