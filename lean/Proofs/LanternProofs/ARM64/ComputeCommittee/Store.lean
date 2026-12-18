import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Jump

namespace Lantern.ARM64.ComputeCommittee

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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




variable {j : Nat}
def writeEvents (e : Env) (a : Args) (j : Nat) := [ev e 50 (wr (slot a j) 8),ev e 51,ev e 52,ev e 53]

theorem publishMember (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (h : Loop e m a s 50 j)
    (val : get s 9 = addr (memberAt m a j)) :
    ∃ t, Loop e m a t 37 (j+1) ∧ Segment e s t (writeEvents e a j) := by
  have loc : get s 24 + 0 = addr (slot a j) := by rw [h.dest];exact BitVec.add_zero _
  have out (q) (hq : Within (slot a j) 8 q) := l.slotRange hi hq
  have lt : memberAt m a j < 2^64 := GetRandaoMix.u64At_lt _ _
  obtain ⟨s51,h51,p50,w,sv,fr,r50⟩ := saveOutput ha h.toReady (by decide)
    (l.slotFit hi) out lt (store 9 24 0) rfl rfl rfl (by
      rw [storeStep _ _ _ _ _ (loc.symm ▸ outWrite ha h.toReady (l.slotFit hi) out),loc,
        ite_eq_right (by decide : ¬(9 : Nat) = 31),val])
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) loc,rfl⟩)
    h.savedData h.frame
  obtain ⟨s52,h52,p51,x51,r51,m51⟩ := register ha h51 (by decide)
    (op := immOp .ADD 24 24 8) rfl rfl rfl 24 (by decide) (get s51 24 + 8) (ForkDataRoot.addImm _ _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h51.pc,h51.sp,rfl,rfl⟩)
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := register ha h52 (by decide)
    (op := immOp .ADD 21 21 1) rfl rfl rfl 21 (by decide) (get s52 21 + 1) (ForkDataRoot.addImm _ _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)

  obtain ⟨t,ht,p53,m53,r53⟩ := goto53 ha h53
  have mm : t.mem = s51.mem := by rw [m53,m52,m51]
  have cnt : u64At s51.mem.read8 (low e+96) = len m a := by
    refine (wordEq (localFit ha (by decide)) ?_).trans h.count
    exact fun q hq => w.frame q (fun z => (ha.2.stackApart q (localByte ha (by decide) hq)).2.2 (out q z))
  refine ⟨_,⟨ht,by rw [mm];exact sv,by rw [mm];exact fr,by rw [mm];exact cnt,
    by rw [mm];exact h.list.step l hi w,?_,?_,?_,?_,?_,?_⟩,((p50.join p51).join p52).join p53⟩
  · rw [r53,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50,h.input]
  · rw [r53,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50,h.seed]
  · rw [r53,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50,h.work]
  · rw [r53,x52,r51 _ (by decide) (by decide),r50,h.cursor,← Nat.add_assoc]
    exact (BitVec.ofNat_add _ 1).symm
  · rw [r53,r52 _ (by decide) (by decide),r51 _ (by decide) (by decide),r50,h.last]
  · rw [r53,r52 _ (by decide) (by decide),x51,r50,h.dest,show slot a (j+1) = slot a j+8 by unfold slot;omega]
    exact (BitVec.ofNat_add _ 8).symm

end Lantern.ARM64.ComputeCommittee
