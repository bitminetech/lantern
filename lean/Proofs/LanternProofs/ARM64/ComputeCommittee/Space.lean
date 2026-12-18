import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Range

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



def sizeLog (e : Env) (a : Args) :=
  [ev e 27,ev e 28,ev e 29,ev e 30 (rd a.out 8),ev e 31,ev e 32]

theorem space (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 27) (v : Valid m a)
    (first : get s 21 = addr (start m a)) (last : get s 22 = addr (stop m a)) :
    ∃ t, Base e m a t (if 24+8*width m a ≤ a.outBytes then 33 else 66) ∧
      Segment e s t (sizeLog e a) ∧ get t 21 = addr (start m a) ∧
      get t 22 = addr (stop m a) ∧ get t 12 = addr (width m a) := by
  let s27 := s
  have h27 : Ready e 27 s27 := h.toReady
  have lim := requiredFits he v
  obtain ⟨s28,h28,p27,x27,r27,m27⟩ := register ha h27 (by decide)
    (op := .addSubShift .W64 .SUB (r 12) (r 22) (r 21) .LSL 0) rfl rfl rfl 12 (by decide) (addr (width m a)) (by
      rw [subRegStep,show get s27 21 = _ from first,show get s27 22 = _ from last,widthEq]) [] (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  obtain ⟨s29,h29,p28,x28,r28,m28⟩ := register ha h28 (by decide)
    (op := .bitfield .W64 .UBFM (r 13) (r 12) 61 60) rfl rfl rfl 13 (by decide) (addr (8*width m a)) (by
      change (put s28 13 (get s28 12 <<< 3)).advancePC = _
      rw [x27];congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : width m a < 2^64),
        Nat.shiftLeft_eq,BitVec.toNat_ofNat];omega) [] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩)
  obtain ⟨s30,h30,p29,x29,r29,m29⟩ := register ha h29 (by decide)
    (op := immOp .ADD 13 13 24) rfl rfl rfl 13 (by decide) (addr (8*width m a+24)) (by
      rw [ForkDataRoot.addImm,x28]
      exact congrArg (fun v => (put s29 13 v).advancePC) (BitVec.ofNat_add (8*width m a) 24).symm) [] (Event.mk.injEq .. |>.mpr ⟨h29.pc,h29.sp,rfl,rfl⟩)
  have fit : Fits a.out 8 := by
    have := he.outFit
    have := he.outHeader
    unfold Fits at *;omega
  have rd' (q) (hq : Within a.out 8 q) : Readable a q := .inr (.inr (.inr (.inr (.inr hq))))
  have val : u64At s30.mem.read8 a.out = a.outBytes := by
    rw [m29,m28,m27];exact (h.mem.input ha fit rd').trans he.outSize
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := readAt ha h30 (by decide) 14 5 0 (by decide) rfl
    (inRead ha h30 fit rd') (by rw [BitVec.add_zero,r29 5 (by decide) (by decide),r28 5 (by decide) (by decide),r27 5 (by decide) (by decide),show get s27 5 = _ from h.out]) _ val
  have req : get s31 13 = addr (24+8*width m a) := by
    rw [r30 _ (by decide) (by decide),x29,Nat.add_comm]
  have maxSize := he.outSize ▸ (GetRandaoMix.u64At_lt m a.out)
  obtain ⟨t,ht,p,mt,rt⟩ := compareBranch ha h31 (by decide)
    (cmp 14 13) rfl rfl rfl (x := a.outBytes) (y := 24+8*width m a) maxSize lim
    (by rw [← x30,← req];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩) .CC 136 66 rfl (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if 24+8*width m a ≤ a.outBytes then 33 else 66)
    (.inr (.inl ⟨rfl,fun lt => ite_eq_right (by omega),fun le => ite_eq_left le⟩))
  have same (k : Nat) (ok : k = 5 ∨ 19 ≤ k) (hi : k < 31) : get t k = get s k := by
    rw [rt,r30 k hi (by omega),r29 k hi (by omega),r28 k hi (by omega),r27 k hi (by omega)]
  refine ⟨_,h.carry ht (by rw [mt,m30,m29,m28,m27]) (fun k hk => same k (by omega) (by omega)),
    (((p27.join p28).join p29).join p30).join p,(same 21 (by decide) (by decide)).trans first,(same 22 (by decide) (by decide)).trans last,?_⟩
  rw [rt,r30 12 (by decide) (by decide),r29 12 (by decide) (by decide),r28 12 (by decide) (by decide),x27]

end Lantern.ARM64.ComputeCommittee
