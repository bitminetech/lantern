import LanternProofs.RISCV64.ShuffledPermutation.Frame
import LanternProofs.RISCV64.ShuffledPermutation.Call33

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


theorem prepare33 {x y : Nat} (l : Layout m a x) (ha : admitted e m a) (h : Round e m a u s 212 x j)
    (value : s.reg 22 = addr y) (fit : y < 2^64) :
    ∃ v t, Round e m a v t 228 x j ∧ Segment e u s v t (prepareEvents e 212) ∧ Same s t ∧ Outside e s.mem t.mem ∧
      t.reg 10 = addr (low e) ∧ u64At t.mem (low e+32) = y ∧ u64At t.mem (low e+72) = 33 := by
  let s212 := s
  have h212 : Ready e a.preset 212 u s212 := h.toReady
  obtain ⟨u216,s216,h216,w212,r212,m212⟩ := save ha h212 (by decide) (by decide) (by decide)
    22 32 (by cases a.preset <;> decide) (decode212 a.preset _ h212.board) 32 (by decide) (by decide) (by
      rw [h212.sp];exact (BitVec.ofNat_add (low e) 32).symm)
  obtain ⟨u220,s220,h220,w216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 10 2 0) (by cases a.preset <;> decide) (decode216 a.preset _ h216.board)
    (lantern_store_size.retireAddi _ _ h216.agree h216.board 10 2 0) rfl 10 (by decide) (s216.reg 2) (by change cpuPut (cpuAdvance s216 4) 10 (s216.reg 2 + 0#64) = _;rw [BitVec.add_zero]) (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  obtain ⟨u224,s224,h224,w220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 5 0 33) (by cases a.preset <;> decide) (decode220 a.preset _ h220.board)
    (lantern_store_size.retireAddi _ _ h220.agree h220.board 5 0 33) rfl 5 (by decide) ((33#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  obtain ⟨u228,s228,h228,w224,r224,m224⟩ := save ha h224 (by decide) (by decide) (by decide)
    5 72 (by cases a.preset <;> decide) (decode224 a.preset _ h224.board) 72 (by decide) (by decide) (by
      rw [h224.sp];exact (BitVec.ofNat_add (low e) 72).symm)
  have same : Same s s228 := (show Same s s from fun _ _ => rfl) |>.regs r212
    |>.put z216 (by decide) |>.put z220 (by decide) |>.regs r224
  have frame (q) (a1 : ¬Within (low e+32) 8 q) (a2 : ¬Within (low e+72) 8 q) :
      s228.mem q = s.mem q := by rw [m224.frame q a2,z220.mem,z216.mem,m212.frame q a1]
  have orig : Outside e s.mem s228.mem := by
    intro q ns
    exact frame q (fun z => ns (localByte ha (i := 32) (n := 8) (by decide) z))
      (fun z => ns (localByte ha (i := 72) (n := 8) (by decide) z))
  refine ⟨_,_,h.rebuild ha h228 same (fun q nw ns => (orig q ns).trans (h.frame q nw ns))
    (keepHeaders l h.heads (orig.keep ha)) ?_,(((w212.join w216).join w220).join w224),same,orig,?_,?_,?_⟩
  · intro q hq
    apply frame <;> unfold Within at * <;> omega
  · rw [r224,z220.other _ (by decide),z216.value,h216.sp];rfl
  · refine Eq.trans (b := u64At s216.mem (low e+32)) (wordEq (localFit ha (by decide)) ?_) ?_
    · intro q hq
      rw [m224.frame q (by unfold Within at *;omega),z220.mem,z216.mem]
    · rw [u64At,m212.value,value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  · rw [u64At,m224.value,z220.value];rfl

end Lantern.Proofs.RISCV64.ShuffledPermutation
