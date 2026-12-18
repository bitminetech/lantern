import LanternProofs.RISCV64.ShuffledIndex.Frame
import LanternProofs.RISCV64.ShuffledIndex.Call37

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


theorem prepare37 {x y : Nat} (ha : admitted e m a) (h : Round e m a u s 200 x j)
    (value : s.reg 5 = addr y) (fit : y < 2^64) :
    ∃ v t, Round e m a v t 216 x j ∧ Segment e u s v t (prepareEvents e 200) ∧ Same s t ∧
      t.reg 10 = addr (low e) ∧ u64At t.mem (low e+32) = y ∧ u64At t.mem (low e+72) = 37 := by
  let s200 := s
  have h200 : Ready e a.preset 200 u s200 := h.toReady
  obtain ⟨u204,s204,h204,w200,r200,m200⟩ := save ha h200 (by decide) (by decide) (by decide)
    5 32 (by cases a.preset <;> decide) (decode200 a.preset _ h200.board) 32 (by decide) (by decide) (by
      rw [h200.sp];exact (BitVec.ofNat_add (low e) 32).symm)
  obtain ⟨u208,s208,h208,w204,z204⟩ := writeReg h204 (by decide) (by decide) (addi 10 2 0) (by cases a.preset <;> decide) (decode204 a.preset _ h204.board)
    (lantern_store_size.retireAddi _ _ h204.agree h204.board 10 2 0) rfl 10 (by decide) (s204.reg 2) (by change cpuPut (cpuAdvance s204 4) 10 (s204.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  obtain ⟨u212,s212,h212,w208,z208⟩ := writeReg h208 (by decide) (by decide) (addi 5 0 37) (by cases a.preset <;> decide) (decode208 a.preset _ h208.board)
    (lantern_store_size.retireAddi _ _ h208.agree h208.board 5 0 37) rfl 5 (by decide) ((37#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  obtain ⟨u216,s216,h216,w212,r212,m212⟩ := save ha h212 (by decide) (by decide) (by decide)
    5 72 (by cases a.preset <;> decide) (decode212 a.preset _ h212.board) 72 (by decide) (by decide) (by
      rw [h212.sp];exact (BitVec.ofNat_add (low e) 72).symm)
  have same : Same s s216 := (show Same s s from fun _ _ => rfl) |>.regs r200
    |>.put z204 (by decide) |>.put z208 (by decide) |>.regs r212
  have frame (q) (a1 : ¬Within (low e+32) 8 q) (a2 : ¬Within (low e+72) 8 q) :
      s216.mem q = s.mem q := by rw [m212.frame q a2,z208.mem,z204.mem,m200.frame q a1]
  refine ⟨_,_,h.rebuild ha h216 same ?_ ?_,(((w200.join w204).join w208).join w212),same,?_,?_,?_⟩
  · intro q ns
    exact (frame q (fun z => ns (localByte ha (i := 32) (n := 8) (by decide) z))
      (fun z => ns (localByte ha (i := 72) (n := 8) (by decide) z))).trans (h.original q ns)
  · intro q hq
    apply frame <;> unfold Within at * <;> omega
  · rw [r212,z208.other _ (by decide),z204.value,h204.sp];rfl
  · refine Eq.trans (b := u64At s204.mem (low e+32)) (wordEq (localFit ha (by decide)) ?_) ?_
    · intro q hq
      rw [m212.frame q (by unfold Within at *;omega),z208.mem,z204.mem]
    · rw [u64At,m200.value,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · rw [u64At,m212.value,z208.value];rfl

end Lantern.Proofs.RISCV64.ShuffledIndex
