import LanternProofs.ARM64.ShuffledIndex.Compare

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


open GetRandaoMix (u64At_lt)

theorem firstCheck (ha : admitted e m a) (h : Base e m a s 10 (u64At m a.index)) :
    ∃ t, Base e m a t (if u64At m a.index < u64At m a.count then 12 else 67) (u64At m a.index) ∧
      Segment e s t [ev e 10,ev e 11] ∧ get t 2 = get s 2 := by
  obtain ⟨t,ht,path,mem,regs⟩ := compareBranch ha h.toReady (by decide) (cmp 19 20) rfl rfl rfl
    (u64At_lt m a.index) (u64At_lt m a.count)
    (by rw [← h.idx,← h.count];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CS 224 67 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if u64At m a.index < u64At m a.count then 12 else 67)
    (.inl ⟨rfl,fun ge => ite_eq_right (by omega),fun lt => ite_eq_left lt⟩)
  exact ⟨_,baseCarry h ht mem (fun k _ _ => regs k),path,regs _⟩

private theorem highBits {n : Nat} (hn : n < 2^64) (pos : 0 < n) :
    ((addr n - 1#64) >>> 40 = 0#64) ↔ n ≤ 2^40 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  change ((2^64 - 1 + n) % 2^64)/2^40 = 0 ↔ _
  omega

theorem nonzero (pr : Program) (v : State) :
    pr.evalInst (.cbz .W64 true (r 9) 212) v =
    (if !(get v 9 == 0#64) then v.setPC (v.pc+212#64) else v.advancePC) := by
  simp [Program.evalInst,execInstWithSvc,State.readReg]

theorem highStep (pr : Program) (u : State) :
    pr.evalInst (.bitfield .W64 .UBFM (r 9) (r 9) 40 63) u = (put u 9 (get u 9 >>> 40)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,evalBitfield,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]

theorem decrement (pr : Program) (u : State) :
    pr.evalInst (immOp .SUB 9 20 1) u = (put u 9 (get u 20 - 1#64)).advancePC := by
  change (put u 9 (AddWithCarry64 (get u 20) (~~~1#64) true).1).advancePC = _
  rw [subResult]

set_option maxHeartbeats 300000 in
theorem secondCheck (ha : admitted e m a) (h : Base e m a s 12 (k))
    (ct : n = u64At m a.count) (lt : k < n) :
    ∃ t, Base e m a t (if n ≤ 2^40 then 15 else 67) (k) ∧
      Segment e s t [ev e 12,ev e 13,ev e 14] ∧ get t 2 = get s 2 := by
  obtain ⟨u,hu,pu,x12,r12,m12⟩ := register ha h.toReady (by decide)
    (op := immOp .SUB 9 20 1) rfl rfl rfl 9 (by decide) (addr (n) - 1#64) (by
      rw [decrement,h.count,← ct]) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨v,hv,pv,x13,r13,m13⟩ := register ha hu (by decide)
    (op := .bitfield .W64 .UBFM (r 9) (r 9) 40 63) rfl rfl rfl 9 (by decide)
    ((addr (n) - 1#64) >>> 40) (by
      rw [highStep,x12]) [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  let j := if n ≤ 2^40 then 15 else 67
  let t := v.setPC (atPC e j)
  have ht : Ready e j t := ⟨rfl,hv.running,hv.sp,hv.fp,hv.saved,hv.stable⟩
  have cpu : e.prog.evalInst (.cbz .W64 true (r 9) 212) v = t := by
    rw [nonzero]
    have z : get v 9 = 0#64 ↔ n ≤ 2^40 := by
      rw [x13];exact highBits (by rw [ct];exact u64At_lt m a.count : n < 2^64) (by omega)
    by_cases small : n ≤ 2^40
    · rw [z.mpr small,ite_eq_right (by decide)]
      dsimp only [t,j]
      rw [ite_eq_left small]
      exact congrArg v.setPC (forward hv.pc)
    · rw [beq_eq_false_iff_ne.mpr (mt z.mp small),ite_eq_left (by decide),hv.pc]
      dsimp only [t,j]
      rw [ite_eq_right small,atPC,atPC,BitVec.add_assoc];rfl
  have last := one ha hv (by decide) (op := .cbz .W64 true (r 9) 212) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨hv.pc,hv.sp,rfl,rfl⟩)
  have same (k : Nat) (lo : k = 2 ∨ 19 ≤ k) (hi : k ≤ 24) : get t k = get s k :=
    (r13 k (by omega) (by omega)).trans (r12 k (by omega) (by omega))
  exact ⟨t,baseCarry (t := t) h ht (m13.trans m12) (fun k l u => same k (.inr l) u),
    (pu.join pv).join last,same _ (.inl rfl) (by decide)⟩

end Lantern.ARM64.ShuffledIndex
