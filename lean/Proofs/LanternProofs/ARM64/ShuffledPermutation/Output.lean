import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.ARM64.ShuffledPermutation.Exit

namespace Lantern.ARM64.ShuffledPermutation

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (store src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, store, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl



variable {x j : Nat} {b f : Reference.Memory}
theorem outWrite (ha : admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → Within a.out a.outBytes q) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
    (ha.2.writePerm _ (.inr (out _ (ForkDataRoot.byteIn fit hj)))).2)

theorem saveOutput (ha : admitted e m a) (h : Ready e i s) (hi : i < 114)
    (fit : Fits p 8) (out : ∀ q, Within p 8 q → Within a.out a.outBytes q)
    (valid : x < 2^64) (op : Instr) (code : (ops a.preset)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = (s.setMem (s.mem.write64 (addr p) (addr x))).advancePC)
    (obs : mkEvent op s = ev e i (wr p 8)) (saved : Saved e s.mem.read8)
    (frame : Frame e a m s.mem.read8) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr p 8)] ∧
      Wrote s.mem.read8 t.mem.read8 p 8 x ∧ Saved e t.mem.read8 ∧ Frame e a m t.mem.read8 ∧
      ∀ j, get t j = get s j := by
  let b := s.mem.write64 (addr p) (addr x)
  have stable : Stable e b := stableWrite h.stable fit (fun q hq => ha.2.dataApart q (.inr (out q hq))) _
  have w : Wrote s.mem.read8 b.read8 p 8 x :=
    ⟨(readLE_write64 s.mem _ (addr x) fit).trans (Nat.mod_eq_of_lt valid),
      read8_write64_outside s.mem _ fit (addr x)⟩
  refine ⟨(s.setMem b).advancePC,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h hi code nr nc cpu _ obs,w,saved.keep ha ?_,?_,fun _ => rfl⟩
  · intro q hq
    exact w.frame q (fun z => (ha.2.stackApart q (localStack ha (by unfold Within at *;omega))).2.2 (.inr (out q z)))
  · intro q nw ns
    exact (w.frame q (fun z => nw (.inr (out q z)))).trans (frame q nw ns)

def metadata (e : Env) (a : Args) := [ev e 26,ev e 27 (wr (a.out+8) 8),ev e 28 (wr (a.out+16) 8)]

theorem writeHeaders {s26 : State} (l : Layout m a n) (ha : admitted e m a)
    (h26 : Ready e 26 s26) (args : Inputs a n s26) (saved : Saved e s26.mem.read8)
    (mem : Original e m s26.mem.read8) (bc : get s26 26 = addr (buckets n)) :
    ∃ t, Ready e 29 t ∧ Segment e s26 t (metadata e a) ∧ Inputs a n t ∧ get t 26 = addr (buckets n) ∧
      Saved e t.mem.read8 ∧ Frame e a m t.mem.read8 ∧ Headers a t.mem.read8 n := by
  have small := l.limit
  obtain ⟨s27,h27,p26,x26,r26,m26⟩ := register ha h26 (by decide)
    (op := movZ 9 24) rfl rfl rfl 9 (by decide) (addr 24) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,rfl,rfl⟩)
  have sv27 : Saved e s27.mem.read8 := by rw [m26];exact saved
  have fr27 : Frame e a m s27.mem.read8 := by rw [m26];exact fun q _ ns => mem q ns
  have loc27 : get s27 22 + 8#64 = addr (a.out+8) := by
    rw [r26 _ (by decide) (by decide),args.out];exact (BitVec.ofNat_add _ 8).symm
  have fit27 : Fits (a.out+8) 8 := l.outFit (by omega)
  have out27 (q) (hq : Within (a.out+8) 8 q) := l.outRange (by omega : 8+8 ≤ 24+8*n) hq
  obtain ⟨s28,h28,p27,w27,sv28,fr28,r27⟩ := saveOutput ha h27 (by decide)
    fit27 out27 (x := 24) (by omega) (store 9 22 8#64) rfl rfl rfl (by
      rw [storeStep _ _ _ _ _ (loc27.symm ▸ outWrite ha h27 fit27 out27),loc27,
        ite_eq_right (by decide : ¬(9 : Nat) = 31),x26])
    (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc27,rfl⟩)
    sv27 fr27
  have loc28 : get s28 22 + 16#64 = addr (a.out+16) := by
    rw [r27,r26 _ (by decide) (by decide),args.out];exact (BitVec.ofNat_add _ 16).symm
  have fit28 : Fits (a.out+16) 8 := l.outFit (by omega)
  have out28 (q) (hq : Within (a.out+16) 8 q) := l.outRange (by omega : 16+8 ≤ 24+8*n) hq
  obtain ⟨s29,h29,p28,w28,sv29,fr29,r28⟩ := saveOutput ha h28 (by decide)
    fit28 out28 (x := n) (by omega) (store 19 22 16#64) rfl rfl rfl (by
      rw [storeStep _ _ _ _ _ (loc28.symm ▸ outWrite ha h28 fit28 out28),loc28,
        ite_eq_right (by decide : ¬(19 : Nat) = 31),r27,r26 _ (by decide) (by decide),args.count])
    (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc28,rfl⟩)
    sv28 fr28

  refine ⟨_,h29,(p26.join p27).join p28,args.keep ?_,?_,sv29,fr29,headers l ?_ w27 w28⟩
  · intro j lo hi;rw [r28,r27,r26 _ (by omega) (by omega)]
  · rw [r28,r27,r26 _ (by decide) (by decide),bc]
  · rw [m26];exact fun q hr => mem q fun hs => (ha.2.stackApart q hs).2.1 hr

end Lantern.ARM64.ShuffledPermutation
