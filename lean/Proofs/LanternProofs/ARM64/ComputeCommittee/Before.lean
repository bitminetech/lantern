import LanternProofs.ComputeCommitteeBounds
import LanternProofs.ARM64.ComputeCommittee.Read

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



structure Base (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop
    extends Ready e i s where
  input : get s 19 = addr a.input
  seed : get s 20 = addr a.seed
  work : get s 23 = addr a.work
  out : get s 5 = addr a.out
  savedRegs : Saved e s.mem.read8
  mem : Original e m s.mem.read8
  count : u64At s.mem.read8 (low e+96) = len m a

def opening (e : Env) (a : Args) :=
  front e ++ [ev e 7,ev e 8,ev e 9,ev e 10 (rd (a.input+16) 8),ev e 11 (wr (low e+96) 8),
    ev e 12 (rd a.index 8),ev e 13 (rd a.count 8)]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Base e m a s 14 ∧ Segment e e.state s (opening e a) ∧
      get s 9 = addr (len m a) ∧ get s 10 = addr (u64At m a.index) ∧ get s 11 = addr (u64At m a.count) := by
  obtain ⟨s7,h7,init,saved,mem,eq⟩ := setup ha
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide)
    (op := mv 19 0) rfl rfl rfl 19 (by decide) (get s7 0) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op := mv 20 1) rfl rfl rfl 20 (by decide) (get s8 1) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op := mv 23 4) rfl rfl rfl 23 (by decide) (get s9 4) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  have inp : get s10 19 = addr a.input := by
    rw [r9 19 (by decide) (by decide),r8 19 (by decide) (by decide),x7,eq _ (by decide) (by decide)]
    exact ha.2.argRegs 0 (by simp [argsList])
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := readAt ha h10 (by decide) 9 19 16 (by decide) rfl
    (inRead ha h10 he.inputCount (fun _ => he.inputRead)) (by rw [inp,← BitVec.ofNat_add])
    (len m a) (by rw [m9,m8,m7];exact mem.input ha he.inputCount (fun _ => he.inputRead))
  obtain ⟨s12,h12,p11,r11,w11⟩ := saveCount ha h11 (by decide) (r 9) 96 rfl (by decide)
    (len m a) (GetRandaoMix.u64At_lt _ _) x10
  have orig : Original e m s12.mem.read8 := by
    intro q ns
    rw [w11.frame q (fun sk => ns (localByte ha (by decide) sk)),m10,m9,m8,m7]
    exact mem q ns
  have ix (q) (hq : Within a.index 8 q) : Readable a q := .inr (.inr (.inl hq))
  have ct (q) (hq : Within a.count 8 q) : Readable a q := .inr (.inr (.inr (.inl hq)))
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := readAt ha h12 (by decide) 10 2 0 (by decide) rfl
    (inRead ha h12 he.indexFit ix) (by
      rw [BitVec.add_zero,r11 2,r10 2 (by decide) (by decide),r9 2 (by decide) (by decide),r8 2 (by decide) (by decide),r7 2 (by decide) (by decide),eq _ (by decide) (by decide)]
      exact ha.2.argRegs 2 (by simp [argsList])) (u64At m a.index) (by exact orig.input ha he.indexFit ix)
  obtain ⟨s14,h14,p13,x13,r13,m13⟩ := readAt ha h13 (by decide) 11 3 0 (by decide) rfl
    (inRead ha h13 he.countFit ct) (by
      rw [BitVec.add_zero,r12 3 (by decide) (by decide),r11 3,r10 3 (by decide) (by decide),r9 3 (by decide) (by decide),r8 3 (by decide) (by decide),r7 3 (by decide) (by decide),eq _ (by decide) (by decide)]
      exact ha.2.argRegs 3 (by simp [argsList])) (u64At m a.count) (by rw [m12];exact orig.input ha he.countFit ct)
  refine ⟨_,⟨h14,?_,?_,?_,?_,?_,?_,?_⟩,(((((((init.join p7).join p8).join p9).join p10).join p11).join p12).join p13),?_,?_,x13⟩
  · rw [r13 19 (by decide) (by decide),r12 19 (by decide) (by decide),r11 19,r10 19 (by decide) (by decide),inp]
  · rw [r13 20 (by decide) (by decide),r12 20 (by decide) (by decide),r11 20,r10 20 (by decide) (by decide),r9 20 (by decide) (by decide),x8,r7 1 (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [r13 23 (by decide) (by decide),r12 23 (by decide) (by decide),r11 23,r10 23 (by decide) (by decide),x9,r8 4 (by decide) (by decide),r7 4 (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 4 (by simp [argsList])
  · rw [r13 5 (by decide) (by decide),r12 5 (by decide) (by decide),r11 5,r10 5 (by decide) (by decide),r9 5 (by decide) (by decide),r8 5 (by decide) (by decide),r7 5 (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 5 (by simp [argsList])
  · rw [m13,m12]
    apply Saved.keep ha (b := s11.mem.read8) (by rw [m10,m9,m8,m7];exact saved)
    intro q z;exact w11.frame q (by unfold Within at *;omega)
  · rw [m13,m12];exact orig
  · rw [m13,m12];exact w11.value
  · rw [r13 9 (by decide) (by decide),r12 9 (by decide) (by decide),r11 9,x10]
  · rw [r13 10 (by decide) (by decide),x12]

end Lantern.ARM64.ComputeCommittee
