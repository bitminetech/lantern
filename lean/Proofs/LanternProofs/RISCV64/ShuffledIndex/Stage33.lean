import LanternProofs.RISCV64.ShuffledIndex.Frame
import LanternProofs.RISCV64.ShuffledIndex.Call33

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem prepare33 {x y : Nat} (ha : admitted e m a) (h : Round e m a u s 124 x j)
    (value : s.reg 19 = addr y) (fit : y < 2^64) :
    ∃ v t, Round e m a v t 140 x j ∧ Segment e u s v t (prepareEvents e 124) ∧ Same s t ∧
      t.reg 10 = addr (low e) ∧ u64At t.mem (low e+32) = y ∧ u64At t.mem (low e+72) = 33 := by
  let s124 := s
  have h124 : Ready e a.preset 124 u s124 := h.toReady
  obtain ⟨u128,s128,h128,w124,r124,m124⟩ := save ha h124 (by decide) (by decide) (by decide)
    19 32 (by cases a.preset <;> decide) (decode124 a.preset _ h124.board) 32 (by decide) (by decide) (by
      rw [h124.sp];exact (BitVec.ofNat_add (low e) 32).symm)
  obtain ⟨u132,s132,h132,w128,z128⟩ := writeReg h128 (by decide) (by decide) (addi 10 2 0) (by cases a.preset <;> decide) (decode128 a.preset _ h128.board)
    (lantern_store_size.retireAddi _ _ h128.agree h128.board 10 2 0) rfl 10 (by decide) (s128.reg 2) (by change cpuPut (cpuAdvance s128 4) 10 (s128.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  obtain ⟨u136,s136,h136,w132,z132⟩ := writeReg h132 (by decide) (by decide) (addi 5 0 33) (by cases a.preset <;> decide) (decode132 a.preset _ h132.board)
    (lantern_store_size.retireAddi _ _ h132.agree h132.board 5 0 33) rfl 5 (by decide) ((33#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  obtain ⟨u140,s140,h140,w136,r136,m136⟩ := save ha h136 (by decide) (by decide) (by decide)
    5 72 (by cases a.preset <;> decide) (decode136 a.preset _ h136.board) 72 (by decide) (by decide) (by
      rw [h136.sp];exact (BitVec.ofNat_add (low e) 72).symm)
  have same : Same s s140 := (show Same s s from fun _ _ => rfl) |>.regs r124
    |>.put z128 (by decide) |>.put z132 (by decide) |>.regs r136
  have frame (q) (a1 : ¬Within (low e+32) 8 q) (a2 : ¬Within (low e+72) 8 q) :
      s140.mem q = s.mem q := by rw [m136.frame q a2,z132.mem,z128.mem,m124.frame q a1]
  refine ⟨_,_,h.rebuild ha h140 same ?_ ?_,(((w124.join w128).join w132).join w136),same,?_,?_,?_⟩
  · intro q ns
    exact (frame q (fun z => ns (localByte ha (i := 32) (n := 8) (by decide) z))
      (fun z => ns (localByte ha (i := 72) (n := 8) (by decide) z))).trans (h.original q ns)
  · intro q hq
    apply frame <;> unfold Within at * <;> omega
  · rw [r136,z132.other _ (by decide),z128.value,h128.sp];rfl
  · refine Eq.trans (b := u64At s128.mem (low e+32)) (wordEq (localFit ha (by decide)) ?_) ?_
    · intro q hq
      rw [m136.frame q (by unfold Within at *;omega),z132.mem,z128.mem]
    · rw [u64At,m124.value,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · rw [u64At,m136.value,z132.value];rfl

end Lantern.Proofs.RISCV64.ShuffledIndex
