import LanternProofs.RISCV64.SeenSuperset.Check

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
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

def advanceLog (e : Env) := [quiet e 158,quiet e 162,quiet e 164]

theorem advance (hi : i < count m a) {s158 : CPU} (b : Row e a m i 158 u s158) :
    ∃ w t, Row e a m (i+1) 10 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s158 (advanceLog e ++ l) := by
  have H158 := b.live
  obtain ⟨u162,f158,H162⟩ := setReg (s := s158) H158 (by decide)
    (by cases a.preset <;> decide) i158 (by cases a.preset <;> decide) (decode158 _ _ H158.board)
    (retireAddi _ _ H158.agree H158.board _ _ _) rfl 5 (addr (row m a (i+1))) (by decide) (by
      change cpuPut (cpuAdvance s158 4) 5 (s158.reg 5 + addr 320) = _
      rw [b.ptr,← BitVec.ofNat_add,show row m a (i+1) = row m a i + 320 by unfold row;omega])
    (ev := quiet e 158) (Event.mk.injEq .. |>.mpr ⟨H158.pc,H158.sp,rfl,rfl⟩)
  let s162 := cpuPut (cpuAdvance s158 4) 5 (addr (row m a (i+1)))
  obtain ⟨u164,f162,H164⟩ := setShort (s := s162) H162 (by decide)
    (by cases a.preset <;> decide) i162 (by cases a.preset <;> decide) (decode162 _ _ H162.board)
    (retire162 _ _ H162.agree H162.board) rfl 6 (addr (count m a - (i+1))) (by decide) (by
      change cpuPut (cpuAdvance s162 2) 6 (s162.reg 6 + (-1#64)) = _
      rw [show s162.reg 6 = addr (count m a - i) by simp (config := {decide := true}) only [s162,putOther,b.rem],
        show count m a - i = count m a - (i+1)+1 by omega]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc,show (BitVec.ofNat 64 1) + (-1#64) = 0#64 by decide,BitVec.add_zero])
    (ev := quiet e 162) (Event.mk.injEq .. |>.mpr ⟨H162.pc,H162.sp,rfl,rfl⟩)
  let s164 := cpuPut (cpuAdvance s162 2) 6 (addr (count m a - (i+1)))
  have target : cpuStep s164 i164 = {s164 with pc := pcAt e 10} := by
    change ({s164 with pc := s164.pc + (-154#64)} : CPU) = _
    rw [show s164.pc = pcAt e 164 from H164.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w,f164,H'⟩ := shortBranch H164 (by decide) (by cases a.preset <;> decide)
    i164 (by cases a.preset <;> decide) (decode164 _ _ H164.board)
    (retire164 _ _ H164.agree H164.board (H164.even (by decide) (by cases a.preset <;> decide)))
    rfl 10 target rfl

  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f158.pre (f162.pre (f164.pre run))⟩
  all_goals change s164.reg _ = _;simp (config := {decide := true}) only [s164,s162,putOther,putSelf,b.sel,b.root,b.bits,b.out]

theorem nextByte {s154 : CPU} (b : ByteRow e a m i j 154 u s154) :
    ∃ w t, ByteRow e a m i (j+1) 122 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s154 (quiet e 154 :: quiet e 156 :: l) := by
  have H154 := b.live
  obtain ⟨u156,f154,H156⟩ := setShort (s := s154) H154 (by decide)
    (by cases a.preset <;> decide) i154 (by cases a.preset <;> decide) (decode154 _ _ H154.board)
    (retire154 _ _ H154.agree H154.board) rfl 28 (addr (j+1)) (by decide) (by
      change cpuPut (cpuAdvance s154 2) 28 (s154.reg 28 + addr 1) = _
      rw [b.num,← BitVec.ofNat_add])
    (ev := quiet e 154) (Event.mk.injEq .. |>.mpr ⟨H154.pc,H154.sp,rfl,rfl⟩)
  let s156 := cpuPut (cpuAdvance s154 2) 28 (addr (j+1))
  have target : cpuStep s156 i156 = {s156 with pc := pcAt e 122} := by
    change ({s156 with pc := s156.pc + (-34#64)} : CPU) = _
    rw [show s156.pc = pcAt e 156 from H156.pc,pcAt,BitVec.add_assoc];rfl
  obtain ⟨w,f156,H'⟩ := shortBranch H156 (by decide) (by cases a.preset <;> decide)
    i156 (by cases a.preset <;> decide) (decode156 _ _ H156.board)
    (retire156 _ _ H156.agree H156.board (H156.even (by decide) (by cases a.preset <;> decide)))
    rfl 122 target rfl

  refine ⟨w,_,⟨⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,fun _ run => f154.pre (f156.pre run)⟩
  all_goals change s156.reg _ = _;simp (config := {decide := true}) only [s156,putOther,putSelf,
    b.sel,b.root,b.bits,b.out,b.lim,b.ptr,b.rem]

end Lantern.Proofs.RISCV64.SeenSuperset
