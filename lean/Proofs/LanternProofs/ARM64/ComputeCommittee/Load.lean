import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Test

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
abbrev element := AddrMode.RegOffset (r 10) (r 9) .UXTX 3
theorem elemLoc (s : State) (out : get s 10 = addr (a.input+24))
    (ix : get s 9 = addr j) :
    evalAddrMode s element = (addr (source a j),none) := by
  have loc : get s 10 + (get s 9 <<< 3) = addr (source a j) := by
    rw [out,ix,source,show addr (a.input+24+8*j) = addr (a.input+24) + addr (8*j) from BitVec.ofNat_add _ _]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_mul_mod];simp [Nat.mul_comm]
  simp [element,evalAddrMode,extendVal]
  exact loc


def loadEvents (e : Env) (a : Args) (x : Nat) :=
  [ev e 47 (rd (low e+112) 8),ev e 48,ev e 49 (rd (source a x) 8)]

theorem loadMember (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (h : Loop e m a s 47 j)
    (ix : u64At s.mem.read8 (low e+112) = selected m a j) :
    ∃ t, Loop e m a t 50 j ∧ get t 9 = addr (memberAt m a j) ∧
      Segment e s t (loadEvents e a (selected m a j)) := by
  have lt := selectedLt l.valid hi
  have same (q) (r : Source a q) : s.mem.read8 q = m q :=
    (h.frame q (r.sep l.entry) (fun st => (ha.2.stackApart q st).2.1 r.read)).trans rfl
  have val := sourceValue l hi same
  let v := s.mem.read64 (addr (low e+112))
  have loc : s.sp+112#64 = addr (low e+112) := by rw [h.sp];exact (BitVec.ofNat_add _ 112).symm
  have ld : e.prog.evalInst (.ldr .W64 .X64 false (r 9) (.Offset .sp 112)) s = (put s 9 v).advancePC := by
    have hc : checkAddrSPAligned s (.Offset .sp 112) = true := h.toReady.alignedSP ha
    have hev : evalAddrMode s (.Offset .sp 112) = (s.sp+112#64, none) := rfl
    have perm := canGet ha h.stable (i := 112) (by decide)
    simp only [Program.evalInst,execInstWithSvc,execLdr,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,loc,perm,Arm64.Memory.readSized,State.writeReg]
    rfl
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h.toReady (by decide)
    (op := .ldr .W64 .X64 false (r 9) (.Offset .sp 112)) rfl rfl rfl 9 (by decide) _ ld
    (rd (low e+112) 8) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩)

  have ptr : get s48 9 = addr (selected m a j) := by
    rw [x47]
    apply BitVec.eq_of_toNat_eq
    unfold v
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← ix,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨s49,h49,p48,x48,r48,m48⟩ := register ha h48 (by decide)
    (op := immOp .ADD 10 19 24) rfl rfl rfl 10 (by decide) (addr (a.input+24)) (by
      rw [ForkDataRoot.addImm,r47 _ (by decide) (by decide),h.input]
      exact congrArg (fun x => (put s48 10 x).advancePC) (BitVec.ofNat_add a.input 24).symm) [] (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)

  have loc' := elemLoc s49 x48 ((r48 9 (by decide) (by decide)).trans ptr)
  have perm := inRead ha h49 (l.entry.sourceFit lt) (fun _ z => (l.entry.sourceRead lt z).read)
  have word : s49.mem.read64 (addr (source a (selected m a j))) = addr (memberAt m a j) := by
    apply BitVec.eq_of_toNat_eq
    rw [m48,m47,read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)]
  obtain ⟨s50,h50,p49,x49,r49,m49⟩ := register ha h49 (by decide)
    (op := .ldr .W64 .X64 false (r 9) element) rfl rfl rfl 9 (by decide) (addr (memberAt m a j)) (by
      simp only [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
        AddrMode.baseReg,loc',MemWidth.bytes,perm,Bool.not_true,Bool.false_eq_true,ite_false,
        Arm64.Memory.readSized,word]
      rfl) _ (Event.mk.injEq .. |>.mpr ⟨h49.pc,h49.sp,
        congrArg (fun p => [DataAccess.mk false p 8]) (congrArg Prod.fst loc'),rfl⟩)
  refine ⟨_,⟨h50,by rw [m49,m48,m47];exact h.savedData,by rw [m49,m48,m47];exact h.frame,
    by rw [m49,m48,m47];exact h.count,by rw [m49,m48,m47];exact h.list,?_,?_,?_,?_,?_,?_⟩,x49,(p47.join p48).join p49⟩
  · rw [r49 _ (by decide) (by decide),r48 _ (by decide) (by decide),r47 _ (by decide) (by decide)];exact h.input
  · rw [r49 _ (by decide) (by decide),r48 _ (by decide) (by decide),r47 _ (by decide) (by decide)];exact h.seed
  · rw [r49 _ (by decide) (by decide),r48 _ (by decide) (by decide),r47 _ (by decide) (by decide)];exact h.work
  · rw [r49 _ (by decide) (by decide),r48 _ (by decide) (by decide),r47 _ (by decide) (by decide)];exact h.cursor
  · rw [r49 _ (by decide) (by decide),r48 _ (by decide) (by decide),r47 _ (by decide) (by decide)];exact h.last
  · rw [r49 _ (by decide) (by decide),r48 _ (by decide) (by decide),r47 _ (by decide) (by decide)];exact h.dest

end Lantern.ARM64.ComputeCommittee
