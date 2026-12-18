import LanternProofs.ARM64.ConsolidationUpdate.Read

namespace Lantern.Proofs.ARM64.ConsolidationUpdate

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ChurnUpdate Lantern.Proofs.ChurnUpdate
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64


theorem shiftSlot (s : State) (prog : Program) (pr : Preset) :
    prog.evalInst (.bitfield .W64 .UBFM (r 3) (r 3) (ComputeEpochAtSlot.log2SlotsPerEpoch pr) 63) s =
      (put s 3 (get s 3 >>> ComputeEpochAtSlot.log2SlotsPerEpoch pr)).advancePC := by
  cases pr <;> rfl

theorem firstEpoch (ha : admitted e m a) (h : Base e m a s 16)
    (v : get s 3 = addr (u64At m (slot a))) :
    ∃ t, Base e m a t 18 ∧ Segment e s t [ev e 16,ev e 17] ∧
      get t 3 = addr (x m a).first ∧ ∀ j, j ≤ 2 → get t j = get s j := by
  let s16 := s
  have h16 : Ready e 16 s16 := h.ready
  have cpu16 : e.prog.evalInst (.bitfield .W64 .UBFM (r 3) (r 3) (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset) 63) s16 = (put s16 3 (addr (current m a))).advancePC := by
    rw [shiftSlot,v]
    have eq : addr (u64At m (slot a)) >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset = addr (current m a) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt _ _),
        ← ComputeEpochAtSlot.ref_eq_shift a.preset _ (GetTotalActiveBalance.u64At_lt _ _),
        BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show current m a < 2^64 from GetTotalActiveBalance.currentEpoch_lt _ _)]
      rfl
    rw [eq]
  obtain ⟨s17,h17,w16,z16,r16,m16⟩ := register ha h16 (by decide)
    (op:=.bitfield .W64 .UBFM (r 3) (r 3) (ComputeEpochAtSlot.log2SlotsPerEpoch a.preset) 63) rfl rfl rfl 3 (by decide) _ cpu16 [] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  have cpu17 : e.prog.evalInst (immOp .ADD 3 3 5) s17 = (put s17 3 (addr (x m a).first)).advancePC := by
    have step : e.prog.evalInst (immOp .ADD 3 3 5) s17 = (put s17 3 (get s17 3 + 5#64)).advancePC := by
      simp [Program.evalInst,immOp,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]
    rw [step,z16]
    exact congrArg (fun v => (put s17 3 v).advancePC) (BitVec.ofNat_add (current m a) 5).symm
  obtain ⟨s18,h18,w17,z17,r17,m17⟩ := register ha h17 (by decide)
    (op:=immOp .ADD 3 3 5) rfl rfl rfl 3 (by decide) _ cpu17 [] (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩)
  exact ⟨s18,h.carry h18 (m17.trans m16) (fun j hj => by rw [r17 j (by omega) (by omega),r16 j (by omega) (by omega)]),
    w16.join w17,z17,fun j hj => by rw [r17 j (by omega) (by omega),r16 j (by omega) (by omega)]⟩


theorem offset (a : Args) : off a.preset (later a) = queueOffset .consolidation a.preset a.fork := by
  unfold off queueOffset later
  by_cases g : a.fork = .gloas <;> simp [g]

theorem address (ha : admitted e m a) (h : Base e m a s 18) (st : get s 0 = addr a.state) :
    ∃ t, Base e m a t 21 ∧ Segment e s t [ev e 18,ev e 19,ev e 20] ∧
      get t 9 = addr (queue .consolidation a) ∧ ∀ j, j ≤ 3 → get t j = get s j := by
  let d := off a.preset (later a)
  let s18 := s
  have h18 : Ready e 18 s18 := h.ready
  have cpu18 : e.prog.evalInst (movZ 9 (BitVec.ofNat 16 d)) s18 = (put s18 9 ((BitVec.ofNat 16 d).zeroExtend 64)).advancePC := by
    exact movZStep _ _ _ _
  obtain ⟨s19,h19,w18,z18,r18,m18⟩ := register ha h18 (by decide)
    (op:=movZ 9 (BitVec.ofNat 16 d)) rfl rfl rfl 9 (by decide) _ cpu18 [] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have cpu19 : e.prog.evalInst (.moveWide .W64 .MOVK (r 9) (BitVec.ofNat 16 (d/65536)) 16) s19 = (put s19 9 (addr d)).advancePC := by
    simp only [Program.evalInst,execInstWithSvc,State.writeReg,State.readReg]
    change (put s19 9 (((get s19 9) &&& ~~~(0xffff#64 <<< 16)) |||
      ((BitVec.ofNat 16 (d/65536)).zeroExtend 64 <<< 16))).advancePC = _
    rw [z18]
    unfold d
    generalize a.preset = pr
    generalize later a = late
    cases pr <;> cases late <;> rfl
  obtain ⟨s20,h20,w19,z19,r19,m19⟩ := register ha h19 (by decide)
    (op:=.moveWide .W64 .MOVK (r 9) (BitVec.ofNat 16 (d/65536)) 16) rfl rfl rfl 9 (by decide) _ cpu19 [] (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have cpu20 : e.prog.evalInst (regOp .ADD (r 9) (r 0) (r 9)) s20 = (put s20 9 (addr (queue .consolidation a))).advancePC := by
    rw [addRegStep,z19,r19 0 (by decide) (by decide),r18 0 (by decide) (by decide),st]
    unfold d queue
    rw [offset,addr,addr,addr,BitVec.ofNat_add]
  obtain ⟨s21,h21,w20,z20,r20,m20⟩ := register ha h20 (by decide)
    (op:=regOp .ADD (r 9) (r 0) (r 9)) rfl rfl rfl 9 (by decide) _ cpu20 [] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,rfl,rfl⟩)
  exact ⟨s21,h.carry h21 ((m20.trans m19).trans m18) (fun j hj => by rw [r20 j (by omega) (by omega),r19 j (by omega) (by omega),r18 j (by omega) (by omega)]),
    w18.join (w19.join (w20)),z20,fun j hj => by rw [r20 j (by omega) (by omega),r19 j (by omega) (by omega),r18 j (by omega) (by omega)]⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
