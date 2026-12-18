import LanternProofs.ARM64.ShuffledPermutation.Pivot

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



open EthLib.Consensus.Shuffle
variable {j : Nat} {v : Seed}

def preparedPivot (e : Env) (log : List Event) := preparations e 45 ++ log ++ pivotEvents e
theorem startRound (l : Layout m a n) (ha : admitted e m a)
    (h : Round e m a s 45 n j) (hj : j < 256) (pos : 0 < n)
    (arr : Table a s.mem.read8 (seedAt m a.seed) n j 0) :
    ∃ u w t log, HashRun e 51 33 (buf e+40) u w log ∧ Round e m a t 56 n j ∧
      Segment e s t (preparedPivot e log) ∧ get t 25 = addr (pivot (seedAt m a.seed) j n) ∧
      get t 28 = addr 0 ∧ Table a t.mem.read8 (seedAt m a.seed) n j 0 := by
  obtain ⟨u,w,log,run,hw,p1,seed,last,_,_,out,_⟩ :=
    resume l ha h (pivotSite a.preset) (by omega : j < 2^64) h.number (pivotDest ha) (by simp)
  have dg : u64At w.mem.read8 (low e+136) % n = pivot (seedAt m a.seed) j n :=
    ShuffledIndex.pivotValue seed hj last run.len run.result.result
  obtain ⟨t,ht,p2,pivot,bc,mem⟩ := reducePivot ha hw pos l.limit dg
  exact ⟨_,_,_,_,run,ht,p1.join p2,pivot,bc,by rw [mem];exact arr.keep l out⟩

theorem bucketCheck (ha : admitted e m a) (h : Round e m a s 56 n j) (bound : n ≤ 2^40)
    (hk : k ≤ buckets n) (bc : get s 28 = addr k) :
    ∃ t, Round e m a t (if k < buckets n then 58 else 69) n j ∧
      Segment e s t [ev e 56,ev e 57] ∧ t.mem = s.mem ∧ get t 28 = addr k ∧ get t 25 = get s 25 := by
  have small : buckets n ≤ 2^32 := by unfold buckets;omega
  obtain ⟨t,ht,path,mem,regs⟩ := compareBranch ha h.toReady (by decide) (cmp 28 26)
    rfl rfl rfl (x := k) (y := buckets n) (by omega) (by omega)
    (by rw [← bc,← h.bc];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CS 48 69 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if k < buckets n then 58 else 69)
    (.inl ⟨rfl,fun ge => ite_eq_right (by omega),fun lt => ite_eq_left lt⟩)
  exact ⟨_,h.carry ht mem (fun k _ _ _ => regs k),path,mem,(regs _).trans bc,regs 25⟩

theorem pack (ha : admitted e m a) (h : Round e m a s 58 n j)
    (hj : j < 256) (hk : k < 2^32) (bc : get s 28 = addr k) :
    ∃ t, Round e m a t 60 n j ∧ Segment e s t [ev e 58,ev e 59] ∧
      get t 9 = addr (j+256*k) ∧ get t 25 = get s 25 ∧ get t 28 = addr k ∧ t.mem = s.mem := by
  obtain ⟨u,hu,p58,x58,r58,m58⟩ := h.write ha (by decide)
    (op := .bitfield .W64 .UBFM (r 9) (r 28) 56 55) rfl rfl rfl 9 (by decide)
    (addr k <<< 8) (by
      change (put s 9 (get s 28 <<< 8)).advancePC = _
      rw [bc]) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨t,ht,p59,x59,r59,m59⟩ := hu.write ha (by decide)
    (op := .logicalShift .W64 .ORR (r 9) (r 9) (r 24) .LSL 0) rfl rfl rfl 9 (by decide)
    (addr (j+256*k)) (by
      have step : e.prog.evalInst (.logicalShift .W64 .ORR (r 9) (r 9) (r 24) .LSL 0) u =
          (put u 9 (get u 9 ||| get u 24)).advancePC := by
        simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,shiftVal,shift64,evalLogical]
      rw [step,x58,hu.number,packedValue hk hj])
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨_,ht,p58.join p59,x59,by rw [r59 _ (by decide) (by decide),r58 _ (by decide) (by decide)],
    by rw [r59 _ (by decide) (by decide),r58 _ (by decide) (by decide),bc],m59.trans m58⟩

theorem increment (ha : admitted e m a) (h : Round e m a s 67 n j)
    (bc : get s 28 = addr k) :
    ∃ t, Round e m a t 56 n j ∧ Segment e s t [ev e 67,ev e 68] ∧
      get t 28 = addr (k+1) ∧ get t 25 = get s 25 ∧ t.mem = s.mem := by
  obtain ⟨u,hu,p,x,r,mem⟩ := h.write ha (by decide)
    (op := immOp .ADD 28 28 1) rfl rfl rfl 28 (by decide) (addr (k+1)) (by
      rw [ForkDataRoot.addImm,bc];exact congrArg (fun x => (put s 28 x).advancePC) (BitVec.ofNat_add k 1).symm)
    [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  let t := u.setPC (atPC e 56)
  have ht : Ready e 56 t := ⟨rfl,hu.running,hu.sp,hu.fp,hu.saved,hu.stable⟩
  have pc : u.pc+(-48#64) = atPC e 56 := by rw [hu.pc,atPC,atPC,BitVec.add_assoc];rfl
  have q := one ha hu.toReady (by decide) (op := .b (-48)) rfl rfl rfl (congrArg u.setPC pc) []
    (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨_,hu.carry ht rfl (fun _ _ _ _ => rfl),p.join q,x,r _ (by decide) (by decide),mem⟩

end Lantern.ARM64.ShuffledPermutation
