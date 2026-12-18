import LanternProofs.ARM64.ShuffledIndex.Pop
import LanternProofs.ARM64.ShuffledIndex.Loop

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


def closing (failed : Bool) (e : Env) := [ev e (lastPair failed-6)] ++ recover failed e

theorem close (ha : admitted e m a) (failed : Bool) (h : Ready e (lastPair failed-6) s)
    (saved : Saved e s.mem.read8) :
    ∃ f, Walk e s f (closing failed e) ∧ machine.returned e f ∧ f.mem = s.mem ∧ get f 0 = statusWord failed := by
  have hpc : lastPair failed - 6 + 1 = lastPair failed - 5 := by cases failed <;> decide
  obtain ⟨t,ht,seg,x,_,mem⟩ := register ha h (by cases failed <;> decide)
    (op := movZ 0 (if failed then 5 else 0)) (by cases failed <;> rfl) rfl rfl 0 (by decide)
    (statusWord failed) (by rw [movZStep];cases failed <;> rfl) []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [hpc] at ht
  have ok : Restoring failed e t 5 := ⟨ht,by rw [mem];exact saved,x,by intro j lo hi;omega⟩
  obtain ⟨f,path,ret,eq,z⟩ := returnAll ha ok
  exact ⟨f,seg path,ret,eq.trans mem,z⟩

def outputLog (e : Env) (a : Args) := [ev e 58 (wr a.out 8)] ++ closing false e

def Completed (e : Env) (m : Reference.Memory) (a : Args) (f : State) :=
  machine.returned e f ∧ result m a (get f 0).toNat f.mem.read8 ∧
    ∀ q, ¬Writable a q → ¬stack e q → f.mem.read8 q = m q

theorem reject (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 67 i)
    (bad : ¬Accepted m a) : ∃ f, Walk e s f (closing true e) ∧ Completed e m a f := by
  obtain ⟨f,w,ret,mem,z⟩ := close ha true h.toReady h.regs
  refine ⟨f,w,ret,?_,?_⟩
  · rw [z,mem]
    apply failure bad
    intro j hj
    exact h.mem _ (fun hs => (ha.2.stackApart _ hs).2.2 (inside he.outFit hj))
  · intro q _ ns;rw [mem];exact h.mem q ns

theorem publish (he : Entry m a) (ha : admitted e m a)
    (h : Base e m a s 58 (finalIndex m a)) (ok : Accepted m a) :
    ∃ f, Walk e s f (outputLog e a) ∧ Completed e m a f := by
  let x := finalIndex m a
  have fit : x < 2^64 := Nat.lt_trans (prefixBound _ ok.1 _) (GetRandaoMix.u64At_lt m _)
  let b := s.mem.write64 (addr a.out) (addr x)
  let t := (s.setMem b).advancePC
  have loc : get s 23 + 0#64 = addr a.out := by rw [h.output,BitVec.add_zero]
  have perm : s.mem.canWrite (get s 23 + 0#64) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
      (ha.2.writePerm _ (ForkDataRoot.byteIn he.outFit hj)).2)
  have cpu : e.prog.evalInst (store 19 23 0#64) s = t := by
    rw [storeStep _ _ _ _ _ perm,loc,ite_eq_right (by decide : ¬(19 : Nat) = 31),h.idx]
  have stable : Stable e b := stableWrite h.stable he.outFit (fun q hq => ha.2.dataApart q hq) _
  have ht : Ready e 59 t := ⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩
  have evs := one ha h.toReady (by decide) (op := store 19 23 0#64) rfl rfl rfl cpu _
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
  have keep : ∀ q, ¬Writable a q → t.mem.read8 q = s.mem.read8 q :=
    read8_write64_outside s.mem _ he.outFit (addr x)
  have saved : Saved e t.mem.read8 := h.regs.keep ha (fun q hq =>
    keep q (ha.2.stackApart q (localStack ha (by unfold Within at *;omega))).2.2)
  obtain ⟨f,w,ret,mem,z⟩ := close ha false ht saved
  refine ⟨f,evs w,ret,?_,?_⟩
  · rw [z,mem];exact success ok ((readLE_write64 s.mem _ (addr x) he.outFit).trans (Nat.mod_eq_of_lt fit))
  · intro q nw ns;rw [mem];exact (keep q nw).trans (h.mem q ns)

end Lantern.ARM64.ShuffledIndex
