import LanternProofs.ARM64.ShuffledIndex.Bits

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


open EthLib.Consensus.Shuffle
variable {v : Seed} {x y j : Nat}

theorem update (ha : admitted e m a) (h : Round e m a s 53 x j)
    (val : get s 9 = (v[jbyte p]'(byteBound p)).toBitVec.zeroExtend 64)
    (bit : get s 10 = addr (p%8)) (other : get s 21 = addr y) :
    ∃ t, Round e m a t 56 (if bitAt v p then y else x) j ∧
      Segment e s t [ev e 53,ev e 54,ev e 55] := by
  let byte := v[jbyte p]'(byteBound p)
  let a9 : BitVec 64 := (byte.toBitVec.zeroExtend 32 >>> (p%8)).zeroExtend 64
  obtain ⟨u,hu,p53,x53,r53,_⟩ := h.write ha (by decide) (op := lsr) rfl rfl rfl 9 (by decide)
    a9 (shiftByte _ _ p byte val bit) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let w := (u.setPState (flags a9)).advancePC
  have ready : Ready e 55 w := ⟨forward (s := u.setPState (flags a9)) hu.pc,
    hu.running,hu.sp,hu.fp,hu.saved,hu.stable⟩
  have cpu : e.prog.evalInst tst u = w := by rw [flagByte,x53]
  have p54 := one ha hu.toReady (by decide) (op := tst) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  have flag : ConditionHolds .NE w.pstate = bitAt v p := matchBit byte p
  have alt : get w 21 = addr y := (r53 _ (by decide) (by decide)).trans other
  obtain ⟨t,ht,p55,x55,r55,m55⟩ := register ha ready (by decide) (op := select) rfl rfl rfl 19 (by decide)
    (addr (if bitAt v p then y else x)) (by
      change (put w 19 (if ConditionHolds .NE w.pstate then get w 21 else get w 19)).advancePC = _
      rw [flag,alt,show get w 19 = addr x from hu.idx]
      split <;> rfl) [] (Event.mk.injEq .. |>.mpr ⟨ready.pc,ready.sp,rfl,rfl⟩)
  have mem : t.mem = u.mem := m55
  refine ⟨_,⟨⟨ht,(r55 _ (by decide) (by decide)).trans hu.output,x55,
    (r55 _ (by decide) (by decide)).trans hu.count,by rw [mem];exact hu.regs,by rw [mem];exact hu.mem⟩,
    (r55 _ (by decide) (by decide)).trans hu.number,by rw [mem];exact hu.seed⟩,(p53.join p54).join p55⟩

theorem advance (ha : admitted e m a) (h : Round e m a s 56 x j) :
    ∃ t, Round e m a t 21 x (j+1) ∧ Segment e s t [ev e 56,ev e 57] := by
  obtain ⟨u,hu,p56,x56,r56,m56⟩ := register ha h.toReady (by decide)
    (op := immOp .ADD 22 22 1) rfl rfl rfl 22 (by decide) (addr (j+1)) (by
      rw [ForkDataRoot.addImm,h.number];exact congrArg (fun x => (put s 22 x).advancePC) (BitVec.ofNat_add j 1).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let t := u.setPC (atPC e 21)
  have ht : Ready e 21 t := ⟨rfl,hu.running,hu.sp,hu.fp,hu.saved,hu.stable⟩
  have pc : u.pc+(-144#64) = atPC e 21 := by rw [hu.pc,atPC,atPC,BitVec.add_assoc];rfl
  have p57 := one ha hu (by decide) (op := .b (-144)) rfl rfl rfl (congrArg u.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  have mem : t.mem = s.mem := m56
  exact ⟨t,⟨⟨ht,(r56 _ (by decide) (by decide)).trans h.output,(r56 _ (by decide) (by decide)).trans h.idx,
    (r56 _ (by decide) (by decide)).trans h.count,by rw [mem];exact h.regs,by rw [mem];exact h.mem⟩,
    x56,by rw [mem];exact h.seed⟩,p56.join p57⟩

def finishRound (e : Env) (p : Nat) :=
  byteLog e p ++ [ev e 53,ev e 54,ev e 55,ev e 56,ev e 57]

theorem afterBucket (ha : admitted e m a) (h : Round e m a s 49 x j)
    (hp : p < 2^64) (pos : get s 24 = addr p) (alt : get s 21 = addr y)
    (digest : seedAt s.mem.read8 (low e+136) = v) :
    ∃ t, Round e m a t 21 (if bitAt v p then y else x) (j+1) ∧ Segment e s t (finishRound e p) := by
  obtain ⟨u,hu,l,b,k,r⟩ := bucketByteStep ha h hp pos digest
  obtain ⟨w,hw,z⟩ := update ha hu b k (r.trans alt)
  obtain ⟨t,ht,q⟩ := advance ha hw
  exact ⟨_,ht,(l.join z).join q⟩

end Lantern.ARM64.ShuffledIndex
