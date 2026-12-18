import LanternProofs.RISCV64.ShuffledPermutation.Frame
import LanternProofs.RISCV64.ShuffledPermutation.Call37

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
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


theorem prepare37 {x y : Nat} (l : Layout m a x) (ha : admitted e m a) (h : Round e m a u s 268 x j)
    (value : s.reg 5 = addr y) (fit : y < 2^64) :
    ∃ v t, Round e m a v t 284 x j ∧ Segment e u s v t (prepareEvents e 268) ∧ Same s t ∧ Outside e s.mem t.mem ∧
      t.reg 10 = addr (low e) ∧ u64At t.mem (low e+32) = y ∧ u64At t.mem (low e+72) = 37 := by
  let s268 := s
  have h268 : Ready e a.preset 268 u s268 := h.toReady
  obtain ⟨u272,s272,h272,w268,r268,m268⟩ := save ha h268 (by decide) (by decide) (by decide)
    5 32 (by cases a.preset <;> decide) (decode268 a.preset _ h268.board) 32 (by decide) (by decide) (by
      rw [h268.sp];exact (BitVec.ofNat_add (low e) 32).symm)
  obtain ⟨u276,s276,h276,w272,z272⟩ := writeReg h272 (by decide) (by decide) (addi 10 2 0) (by cases a.preset <;> decide) (decode272 a.preset _ h272.board)
    (lantern_store_size.retireAddi _ _ h272.agree h272.board 10 2 0) rfl 10 (by decide) (s272.reg 2) (by change cpuPut (cpuAdvance s272 4) 10 (s272.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h272.pc,h272.sp,rfl,rfl⟩)
  obtain ⟨u280,s280,h280,w276,z276⟩ := writeReg h276 (by decide) (by decide) (addi 5 0 37) (by cases a.preset <;> decide) (decode276 a.preset _ h276.board)
    (lantern_store_size.retireAddi _ _ h276.agree h276.board 5 0 37) rfl 5 (by decide) ((37#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h276.pc,h276.sp,rfl,rfl⟩)
  obtain ⟨u284,s284,h284,w280,r280,m280⟩ := save ha h280 (by decide) (by decide) (by decide)
    5 72 (by cases a.preset <;> decide) (decode280 a.preset _ h280.board) 72 (by decide) (by decide) (by
      rw [h280.sp];exact (BitVec.ofNat_add (low e) 72).symm)
  have same : Same s s284 := (show Same s s from fun _ _ => rfl) |>.regs r268
    |>.put z272 (by decide) |>.put z276 (by decide) |>.regs r280
  have frame (q) (a1 : ¬Within (low e+32) 8 q) (a2 : ¬Within (low e+72) 8 q) :
      s284.mem q = s.mem q := by rw [m280.frame q a2,z276.mem,z272.mem,m268.frame q a1]
  have orig : Outside e s.mem s284.mem := by
    intro q ns
    exact frame q (fun z => ns (localByte ha (i := 32) (n := 8) (by decide) z))
      (fun z => ns (localByte ha (i := 72) (n := 8) (by decide) z))
  refine ⟨_,_,h.rebuild ha h284 same (fun q nw ns => (orig q ns).trans (h.frame q nw ns))
    (keepHeaders l h.heads (orig.keep ha)) ?_,(((w268.join w272).join w276).join w280),same,orig,?_,?_,?_⟩
  · intro q hq
    apply frame <;> unfold Within at * <;> omega
  · rw [r280,z276.other _ (by decide),z272.value,h272.sp];rfl
  · refine Eq.trans (b := u64At s272.mem (low e+32)) (wordEq (localFit ha (by decide)) ?_) ?_
    · intro q hq
      rw [m280.frame q (by unfold Within at *;omega),z276.mem,z272.mem]
    · rw [u64At,m268.value,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · rw [u64At,m280.value,z276.value];rfl

end Lantern.Proofs.RISCV64.ShuffledPermutation
