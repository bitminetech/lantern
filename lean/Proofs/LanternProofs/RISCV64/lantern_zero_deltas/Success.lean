import LanternProofs.RISCV64.lantern_zero_deltas.Failure
import LanternProofs.RISCV64.lantern_zero_deltas.Call
import LanternProofs.RISCV64.lantern_zero_deltas.Leaf

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2200000
set_option maxRecDepth 100000
attribute [local irreducible] count

def calleeEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr) : List Event :=
  Lantern.RISCV64.lantern_zero.expectedEvents c (frame e) (frame e).toNat (a.list + 24) (8 * count m a)

def successReturn (s : CPU) := cpuStep s (cjump 5)

def successEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : Addr)
    (hi : BitVec 20) (lo : BitVec 12) (s : CPU) : List Event :=
  priorEvents e ++ callEvents e hi lo ++ calleeEvents e m a c ++ [stepEvent false s (cjump 5)] ++
    returnEvents (successReturn s)

theorem savedRAWithin {e m a c hi lo} (h : Ctx e m a c hi lo) {p : Address}
    (hp : Within (saveRA e).toNat 8 p) :
    Within (frame e).toNat 16 p ∧ ¬Within (frame e).toNat 8 p := by
  have hf := (frameWindow h).noWrap
  have hs : (saveRA e).toNat = (frame e).toNat + 8 := by
    change (frame e + 8#64).toNat = _
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hs] at hp
  unfold Within at *
  omega

theorem stagedRA {e m a c hi lo} (h : Ctx e m a c hi lo) (hc : sufficient m a)
    (p : Address) (hp : Within (saveRA e).toNat 8 p) :
    stagedMem e m a p = (sSave e).mem p := by
  obtain ⟨hspan, hout⟩ := savedRAWithin h hp
  have hstack := frameSpan h hspan
  have hnw := (h.admissible.stackApart p hstack).2.2
  have hframe : addr (frame e).toNat = frame e := by simp only [addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change store64Mem (publishCount e m a) (frame e) (addr (8 * count m a)) p = _
  rw [← hframe, store64Mem_outside _ _ _ (leafLenFit h) p hout,
    show publishCount e m a p = publishOffset e a p from
      wroteOnlyList h.entry hc (publishOffset e a) 16 (by decide) _ p hnw,
    show publishOffset e a p = (sSave e).mem p from
      wroteOnlyList h.entry hc (sSave e).mem 8 (by decide) _ p hnw]

theorem calleePreserves {e m a c hi lo} (_h : Ctx e m a c hi lo) (r : Nat)
    (hr : r ∈ lp64dPreservedRegs) (h₂ : BitVec.ofNat 5 r ≠ 2#5) :
    (sCallee e hi lo).reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r) := by
  obtain ⟨h₁, h₁₀, h₁₁, _, _, h₁₄, _⟩ := preservedExcluded r hr
  rw [calleeReg e hi lo _ h₁, sAuipcReg e hi _ h₁, sArg1Reg e _ h₁₁, sArg0Reg e _ h₁₀,
    sLengthSavedReg, sCountSavedReg, sOffsetSavedReg, sOffsetReg e _ h₁₄, capacityOther e r hr h₂]

theorem leafFinalAgrees {canRead : Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU}
    {evs : List Event} (h : Lantern.RISCV64.lantern_zero.SailWalk canRead m s m' s' evs) :
    StateAgrees canRead m' s' := by
  induction h with
  | last _ _ _ ha => exact ha
  | step _ _ _ _ _ ih => exact ih

structure SuccessState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : Addr) (hi : BitVec 20) (lo : BitVec 12) (s : CPU) : Prop where
  pc : s.pc = pcAt e 48
  sp : s.reg 2#5 = frame e
  status : s.reg 10#5 = 0#64
  preserved : ∀ r ∈ lp64dPreservedRegs, BitVec.ofNat 5 r ≠ 2#5 →
    s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
  zeroed : ∀ j < 8 * count m a, s.mem (addr (a.list + 24 + j)) = 0#8
  unchanged : ∀ p, ¬Within (a.list + 24) (8 * count m a) p → s.mem p = stagedMem e m a p

theorem leafExecution {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) {mS : SailMachine}
    (hr : Reached e c hi lo mS (sAuipc e hi) (priorEvents e ++ (callEvents e hi lo).take 7))
    (hp : (sAuipc e hi).pc = pcAt e 44) (harg : (sArg1 e).pc = pcAt e 40) :
    ∃ mCall mRet sRet,
      stepScalar.run mS = .ok (some (jalrInst lo)) mCall ∧
      StateAgrees e.canRead mCall (sCallee e hi lo) ∧
      Lantern.RISCV64.lantern_zero.SailWalk e.canRead mCall (sCallee e hi lo) mRet sRet (calleeEvents e m a c) ∧
      SystemRegistersAgree mS mRet ∧ Ready e hi lo mRet sRet ∧ SuccessState e m a c hi lo sRet := by
  obtain ⟨mCall, hstep, hb, ha, hsys⟩ := executeCall h.linked hr.ready hp (branchTarget h harg)
  change ScalarBoard mCall at hb
  change StateAgrees e.canRead mCall (sCallee e hi lo) at ha
  have hmem : (sCallee e hi lo).mem = (sAuipc e hi).mem := (calleeMem h).trans (callMem h).symm
  have hl : Lantern.RISCV64.lantern_zero.Loaded c (sCallee e hi lo) :=
    leafLoadedAfter h hr.leafLoaded (fun p _ _ => congrFun hmem p)
  obtain ⟨mRet,sRet,hw,hs,hpc,hstat,hpres,hzero,hunch⟩ :=
    Lantern.RISCV64.lantern_zero.eval_fn (leafEnv e c hi lo mCall) (leafData e m a) (leafArgs e a)
      (leafEntry h hn hc) (leafFix e c hi lo mCall h.linked.canReadRAM) (leafAdmitted h hn hc hb ha hl hp harg)
  have hsp : (sCallee e hi lo).reg 2#5 = frame e := (calleeReg e hi lo 2#5 (by decide)).trans (callSP e hi)
  change Lantern.RISCV64.lantern_zero.SailWalk e.canRead mCall (sCallee e hi lo) mRet sRet
    (Lantern.RISCV64.lantern_zero.expectedEvents c ((sCallee e hi lo).reg 2#5)
      (frame e).toNat (leafArgs e a).dst (Zero.count (leafData e m a) (leafArgs e a))) at hw
  rw [hsp, exactLeafDst h hc, leafCount h hn] at hw
  change ∀ p, ¬Within (leafArgs e a).dst (Zero.count (leafData e m a) (leafArgs e a)) p →
    sRet.mem p = stagedMem e m a p at hunch
  rw [exactLeafDst h hc, leafCount h hn] at hunch
  have hloaded := loadedAfter h hr.ready.loaded (s' := sRet) (fun p _ hnw => by
    have hn' : ¬Within (a.list + 24) (8 * count m a) p := by
      intro hw'
      apply hnw
      unfold Within at hw'
      unfold writable Within
      unfold sufficient required at hc
      omega
    rw [hunch p hn', callMem h])
  refine ⟨mCall,mRet,sRet,hstep,ha,hw,hsys.trans hs,
    ⟨hb.of_system hs, leafFinalAgrees hw, hloaded, hr.ready.executable⟩, ?_⟩
  refine ⟨hpc.trans (returnSlot e hi lo hp), ?_, hstat, ?_, ?_, hunch⟩
  · have hr' : 2 ∈ lp64dPreservedRegs := by decide
    exact (hpres 2 hr').trans hsp
  · intro r hr' h₂
    exact (hpres r hr').trans (calleePreserves h r hr' h₂)
  · change ∀ j < Zero.count (leafData e m a) (leafArgs e a),
      sRet.mem (addr ((leafArgs e a).dst + j)) = 0#8 at hzero
    rw [exactLeafDst h hc, leafCount h hn] at hzero
    exact hzero

theorem returnedSuccess {e m a c hi lo} (h : Ctx e m a c hi lo) (s : CPU) (fS : SailMachine)
    (hs : SuccessState e m a c hi lo s) (hc : sufficient m a) :
    Returned e ⟨fS, sFinal (successReturn s)⟩ := by
  refine returnedFrom h _ _ hs.sp ?_ hs.preserved
  intro p hp
  have hn : ¬Within (a.list + 24) (8 * count m a) p := by
    intro hp'
    have hstack := frameSpan h (savedRAWithin h hp).1
    apply (h.admissible.stackApart p hstack).2.2
    unfold sufficient required at hc
    unfold Within at hp'
    unfold writable Within
    omega
  exact (hs.unchanged p hn).trans (stagedRA h hc p hp)

theorem successRun {e m a c hi lo} (h : Ctx e m a c hi lo) (hn : count m a ≤ validatorLimit)
    (hc : sufficient m a) :
    ∃ fS s, Walk e.canRead false e.sail e.cpu fS (sFinal (successReturn s)) (successEvents e m a c hi lo s) ∧
      SystemRegistersAgree e.sail fS ∧ Returned e ⟨fS, sFinal (successReturn s)⟩ ∧
      SuccessState e m a c hi lo s := by
  obtain ⟨mCount,hCount⟩ := countPrefix h
  obtain ⟨mCap,hCap⟩ := capacityPrefix h hn hCount
  obtain ⟨mS,hPre,hp,harg⟩ := callPreparation h hn hc hCap
  obtain ⟨mCall,mRet,s,hstep,ha,hw,hsys,hReady,hs⟩ := leafExecution h hn hc hPre hp harg
  obtain ⟨mJoin,hjoin,hbj,haj,hsj⟩ := executeShort h.linked hReady
    (entry := (48, 0xa029, cjump 5)) (by simp [shortInstructions]) hs.pc (quietData rfl) (fun f => Bool.noConfusion f)
  have hpJ : (successReturn s).pc = pcAt e 58 := by
    change s.pc + addr 10 = _
    rw [hs.pc, pcAdd]
  have hj : Ready e hi lo mJoin (successReturn s) := ⟨hbj, haj, hReady.loaded, hReady.executable⟩
  have hkeep : ∀ p, Within (saveRA e).toNat 8 p → (successReturn s).mem p = (sSave e).mem p := by
    intro p hp'
    have hstack := frameSpan h (savedRAWithin h hp').1
    have hno := (h.admissible.stackApart p hstack).2.2
    have hnot : ¬Within (a.list + 24) (8 * count m a) p := by
      intro hq
      apply hno
      unfold sufficient required at hc
      unfold Within at hq
      unfold writable Within
      omega
    exact (hs.unchanged p hnot).trans (stagedRA h hc p hp')
  obtain ⟨fS,hret,hsret⟩ := returnSuffix h hj hpJ hs.sp hkeep
  have hTail : Walk e.canRead false mRet s fS (sFinal (successReturn s))
      (stepEvent false s (cjump 5) :: returnEvents (successReturn s)) :=
    Walk.step (Or.inr rfl) hjoin rfl haj hret
  have hFull : Walk e.canRead false mS (sAuipc e hi) fS (sFinal (successReturn s))
      (stepEvent false (sAuipc e hi) (jalrInst lo) :: (calleeEvents e m a c ++
        stepEvent false s (cjump 5) :: returnEvents (successReturn s))) :=
    Walk.step (Or.inr (by
      change isRetIns (jalrInst lo) = false
      unfold isRetIns
      split <;> simp_all [jalrInst])) hstep rfl ha (leafWalk hw hTail)
  refine ⟨fS,s,?_,((hPre.system.trans hsys).trans hsj).trans hsret,returnedSuccess h s fS hs hc,hs⟩
  simpa only [successEvents, List.append_assoc, List.cons_append, List.nil_append, callEvents, List.take_succ_cons,
    List.take_zero] using hPre.compose hFull

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
