import LanternProofs.ARM64.ShuffledIndex.Guard
import LanternProofs.ShuffledIndexMath
import LanternProofs.ARM64.ShuffledIndex.SeedPair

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


variable {x j : Nat}
def buf (e : Env) := low e + 96

structure Round (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i x j : Nat) : Prop
    extends Base e m a s i x where
  number : get s 22 = addr j
  seed : seedAt s.mem.read8 (buf e) = seedAt m a.seed

def seedCopy (e : Env) (a : Args) :=
  [ev e 15] ++ seedEvents e a 16 0 ++ seedEvents e a 18 16 ++ [ev e 20]

theorem toRound (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 15 x)
    (src : get s 2 = addr a.seed) :
    ∃ t, Round e m a t 21 x 0 ∧ Segment e s t (seedCopy e a) := by
  obtain ⟨u,hu,p15,x15,r15,m15⟩ := register ha h.toReady (by decide)
    (op := spReg 9 96) rfl rfl rfl 9 (by decide) (addr (low e+96)) (by
      rw [spReg,addSP,h.sp]
      exact congrArg (fun x => (put s 9 x).advancePC) (BitVec.ofNat_add (low e) 96).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have bu := baseCarry h hu m15 fun k l r => r15 k (by omega) (by omega)
  obtain ⟨v,hv,p16,src1,dst1,w0,w1,_⟩ := seedPair he ha bu (by decide) (o := 0) (by decide)
    rfl rfl ((r15 2 (by decide) (by decide)).trans src) x15
  obtain ⟨w,hw,p18,_,_,w2,w3,keep⟩ := seedPair he ha hv (by decide) (o := 16) (by decide)
    rfl rfl src1 dst1
  obtain ⟨t,ht,p20,x20,r20,m20⟩ := register ha hw.toReady (by decide)
    (op := movZ 22 0) rfl rfl rfl 22 (by decide) (addr 0) (movZStep _ _ _ _)
    [] (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩)
  have first (j) (hj : j+8 ≤ 16) : u64At w.mem.read8 (low e+96+j) = u64At v.mem.read8 (low e+96+j) := by
    apply wordEq
    · rw [Nat.add_assoc];exact localFit ha (by omega)
    · intro q hq;exact keep q (by unfold Within at *;omega)
  have seed : seedAt t.mem.read8 (buf e) = seedAt m a.seed := by
    rw [m20]
    apply MerkleBranch.foldZero.mp
    simp only [MerkleBranch.fold,MerkleBranch.diffZero,MerkleBranch.chunkEq,true_and]
    exact ⟨⟨⟨(first 0 (by decide)).trans w0,(first 8 (by decide)).trans w1⟩,w2⟩,w3⟩
  have bt : Base e m a t 21 x :=
    ⟨ht,(r20 _ (by decide) (by decide)).trans hw.output,(r20 _ (by decide) (by decide)).trans hw.idx,
      (r20 _ (by decide) (by decide)).trans hw.count,by rw [m20];exact hw.regs,by rw [m20];exact hw.mem⟩
  exact ⟨_,⟨bt,x20,seed⟩,((p15.join p16).join p18).join p20⟩

theorem testRounds (ha : admitted e m a) (h : Round e m a s 21 x j)
    (hj : j ≤ rounds a.preset) :
    ∃ t, Round e m a t (if j < rounds a.preset then 23 else 58) x j ∧
      Segment e s t [ev e 21,ev e 22] := by
  have hr := roundBound a.preset
  have cpu : e.prog.evalInst (checkRounds a.preset) s =
      (s.setPState (AddWithCarry64 (addr j) (~~~addr (rounds a.preset)) true).2).advancePC := by
    rw [← h.number]
    cases a.preset <;> rfl
  obtain ⟨t,ht,path,mem,regs⟩ := compareBranch ha h.toReady (by decide) (checkRounds a.preset)
    rfl rfl rfl (x := j) (y := rounds a.preset) (by omega) (by omega)
    cpu (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CS 144 58 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if j < rounds a.preset then 23 else 58)
    (.inl ⟨rfl,fun ge => ite_eq_right (by omega),fun lt => ite_eq_left lt⟩)
  exact ⟨_,⟨baseCarry h.toBase ht mem (fun k _ _ => regs k),(regs 22).trans h.number,
    by rw [mem];exact h.seed⟩,path⟩

end Lantern.ARM64.ShuffledIndex
