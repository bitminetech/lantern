import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Resume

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



variable {j : Nat}
def setupEvents (e : Env) := [ev e 39 (wr (low e+104) 8),ev e 40,ev e 41,ev e 42,ev e 43,ev e 44,callEvent e 45]

theorem shuffle (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (p : Loop e m a s 39 j) :
    ∃ t f log, Loop e m a f 46 j ∧ get f 0 = 0#64 ∧ u64At f.mem.read8 (low e+112) = selected m a j ∧
      Segment e s f (setupEvents e++log) ∧ ChildTrace e a m j t log := by
  have small := curLt (m := m) (a := a) ⟨l.valid.1,l.valid.2.1⟩ hi.le
  obtain ⟨s40,h40,p39,r39,w39⟩ := saveCount ha p.toReady (by decide) (r 21) 104 rfl (by decide)
    (start m a+j) small p.cursor
  obtain ⟨s41,h41,p40,x40,r40,m40⟩ := register ha h40 (by decide)
    (op := spReg 0 104) rfl rfl rfl 0 (by decide) (addr (low e+104)) (by
      rw [spReg,addSP,h40.sp]
      exact congrArg (fun x => (put s40 0 x).advancePC) (BitVec.ofNat_add (low e) 104).symm) [] (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  obtain ⟨s42,h42,p41,x41,r41,m41⟩ := register ha h41 (by decide)
    (op := spReg 1 96) rfl rfl rfl 1 (by decide) (addr (low e+96)) (by
      rw [spReg,addSP,h41.sp]
      exact congrArg (fun x => (put s41 1 x).advancePC) (BitVec.ofNat_add (low e) 96).symm) [] (Event.mk.injEq .. |>.mpr ⟨h41.pc,h41.sp,rfl,rfl⟩)
  obtain ⟨s43,h43,p42,x42,r42,m42⟩ := register ha h42 (by decide)
    (op := mv 2 20) rfl rfl rfl 2 (by decide) (get s42 20) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h42.pc,h42.sp,rfl,rfl⟩)
  obtain ⟨s44,h44,p43,x43,r43,m43⟩ := register ha h43 (by decide)
    (op := mv 3 23) rfl rfl rfl 3 (by decide) (get s43 23) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h43.pc,h43.sp,rfl,rfl⟩)
  obtain ⟨s45,h45,p44,x44,r44,m44⟩ := register ha h44 (by decide)
    (op := spReg 4 112) rfl rfl rfl 4 (by decide) (addr (low e+112)) (by
      rw [spReg,addSP,h44.sp]
      exact congrArg (fun x => (put s44 4 x).advancePC) (BitVec.ofNat_add (low e) 112).symm) [] (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)

  obtain ⟨t,h,w45,mem,regs⟩ := invoke ha h45 (by decide) (-948) rfl (by
    rw [atPC,startPC,ShuffledIndex.startPC,BitVec.add_assoc,BitVec.add_assoc];rfl)
    (by rw [r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),r42 _ (by decide) (by decide),r41 _ (by decide) (by decide),x40])
    (by rw [r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),r42 _ (by decide) (by decide),x41])
    (by rw [r44 _ (by decide) (by decide),r43 _ (by decide) (by decide),x42,r41 _ (by decide) (by decide),r40 _ (by decide) (by decide),r39,p.seed])
    (by rw [r44 _ (by decide) (by decide),x43,r42 _ (by decide) (by decide),r41 _ (by decide) (by decide),r40 _ (by decide) (by decide),r39,p.work])
    (by rw [x44])

  have eq : t.mem = s40.mem := by rw [mem,m44,m43,m42,m41,m40]
  have keep (k : Nat) (lo : 19 ≤ k) (hi : k ≤ 28) : get t k = get s k := by
    rw [regs _ (by omega) hi,r44 _ (by omega) (by omega),r43 _ (by omega) (by omega),
      r42 _ (by omega) (by omega),r41 _ (by omega) (by omega),r40 _ (by omega) (by omega),r39]
  have saved (k : Nat) (lo : k = 18 ∨ 25 ≤ k) (hi : k ≤ 28) : get t k = get e.state k :=
    (regs _ (by omega) hi).trans (h45.saved k lo hi)
  have same (q) (ns : ¬stack e q) : t.mem.read8 q = s.mem.read8 q := by
    rw [eq];exact w39.frame q (fun sk => ns (localByte ha (by decide) sk))
  have tc : ToChild e s t (setupEvents e) := by
    intro f log tail
    exact p39 (p40 (p41 (p42 (p43 (p44 (w45 tail))))))
  exact ⟨t,p.runChild l hi ha h keep (fun q nw ns => (same q ns).trans (p.frame q nw ns))
    (by rw [eq];exact w39.value) (by
      intro q hq
      rcases hq with r|r|ns
      · rw [eq];exact w39.frame q (by unfold Within at *;omega)
      · rw [eq];exact w39.frame q (by unfold Within buf at *;omega)
      · exact same q ns) saved tc⟩

end Lantern.ARM64.ComputeCommittee
