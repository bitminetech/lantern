import LanternProofs.ARM64.ConsolidationUpdate.Gate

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

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 49)
    (d b off : Nat) (small : d < 18 ∨ d = 29) (code : inst e a i = field d b (addr off))
    (perm : s.mem.canRead (addr p) 8 = true) (loc : get s b + addr off = addr p) (v : Nat) (val : u64At s.mem.read8 p = v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8)] ∧ get t d = addr v ∧
      (∀ k, k < 31 → k ≠ d → get t k = get s k) ∧ t.mem = s.mem := by
  have data : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]
  refine register ha h hi code rfl rfl d small _ ?_ _ ?_
  · rw [loadField _ _ _ _ _ (loc.symm ▸ perm),loc,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩


theorem inRead (ha : admitted e m a) (h : Ready e i s)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → readable a q) :
    s.mem.canRead (addr p) 8 = true :=
  canRead8_of_canRead1 _ _ fun _ hj => h.stable.read (ha.2.readPerm _ (rd _ (ForkDataRoot.byteIn fit hj)))

theorem Original.input (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun stack => (ha.2.stackApart q stack).2.1 (rd q hq)


abbrev x (m : Reference.Memory) (a : Args) := input .consolidation m a
def slot (a : Args) := a.state + 48
def readLog (e : Env) (a : Args) :=
  [ev e 12 (slots e false 16),ev e 13 (rd a.amount 8),ev e 14 (rd (tmp e) 8),ev e 15 (rd (slot a) 8)]

theorem limitLoad (ha : admitted e m a) (h : Ready e 14 s)
    (val : HoldsU64 s.mem.read8 (tmp e) (x m a).rate) :
    ∃ t, Ready e 15 t ∧ Segment e s t [ev e 14 (rd (tmp e) 8)] ∧ get t 2 = addr (x m a).rate ∧
      (∀ k, k < 31 → k ≠ 2 → get t k = get s k) ∧ t.mem = s.mem := by
  let op := Instr.ldr .W64 .X64 false (r 2) (.Offset .sp 48)
  have loc : s.sp + 48#64 = addr (tmp e) := by rw [h.sp];exact (BitVec.ofNat_add _ 48).symm
  have perm : s.mem.canRead (s.sp+48#64) 8 = true := loc.symm ▸ canGet ha h.stable (i:=48) (by decide)
  have data : s.mem.read64 (s.sp+48#64) = addr (x m a).rate := by
    rw [loc]
    exact readWord (val.2.trans (Nat.mod_eq_of_lt val.1).symm)
  refine register ha h (by decide) (op:=op) rfl rfl rfl 2 (by decide) _ ?_ _ ?_
  · have cs : checkAddrSPAligned s (.Offset .sp 48) = true := h.alignedSP ha
    have ad : evalAddrMode s (.Offset .sp 48) = (s.sp+48#64,none) := rfl
    simp only [op,Program.evalInst,execInstWithSvc,execLdr,cs,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,ad,MemWidth.bytes,perm,Memory.readSized,State.writeReg,data]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

theorem loadArgs (ha : admitted e m a) (he : Entry .consolidation m a) (h : Base e m a s 12)
    (sv : Saved e s.mem.read8) (val : HoldsU64 s.mem.read8 (tmp e) (x m a).rate) :
    ∃ t, Base e m a t 16 ∧ Segment e s t (readLog e a) ∧ get t 0 = addr a.state ∧
      get t 1 = addr (x m a).amount ∧ get t 2 = addr (x m a).rate ∧ get t 3 = addr (u64At m (slot a)) := by
  obtain ⟨u,hu,wu,mu,u0,u1,ru⟩ := restore ha h.ready (by decide) sv (n:=1) (by decide) (by decide) rfl
  have st : get u 0 = addr a.state := u0.trans (ha.2.argRegs 0 (by change 0 < 6;decide))
  have amount : get u 1 = addr a.amount := u1.trans (ha.2.argRegs 1 (by change 1 < 6;decide))
  have rd1 (q : Reference.Address) (hq : Within a.amount 8 q) : readable a q := .inr (.inr (.inr hq))
  obtain ⟨v,hv,wv,v1,rv,mv⟩ := readAt ha hu (by decide) 1 1 0 (by decide) rfl
    (inRead ha hu he.amountFit rd1) (by rw [amount];exact BitVec.add_zero _)
    _ (by rw [mu];exact h.outside.input ha he.amountFit rd1 : u64At u.mem.read8 a.amount = u64At m a.amount)
  obtain ⟨w,hw,ww,w2,rw',mw⟩ := limitLoad ha hv (by rw [mv,mu];exact val)
  have fs : Fits (slot a) 8 := by
    have f := stateFit he;have := slotInside he
    unfold slot Fits at *;omega
  have slotEq : u64At w.mem.read8 (slot a) = u64At m (slot a) := by
    rw [mw,mv,mu];exact h.outside.input ha fs (fun _ z => slotRead he z)
  obtain ⟨t,ht,wt,t3,rt,mt⟩ := readAt ha hw (by decide) 3 0 48 (by decide) rfl
    (inRead ha hw fs (fun _ z => slotRead he z)) (by
      rw [rw' 0 (by decide) (by decide),rv 0 (by decide) (by decide),st];exact (BitVec.ofNat_add _ _).symm)
    _ slotEq
  refine ⟨t,h.carry ht (mt.trans (mw.trans (mv.trans mu))) ?_,wu.join (wv.join (ww.join wt)),?_,?_,?_,t3⟩
  · intro j hj
    rw [rt j (by omega) (by omega),rw' j (by omega) (by omega),rv j (by omega) (by omega),
      ru j (by omega) (by omega) (by omega)]
  · rw [rt 0 (by decide) (by decide),rw' 0 (by decide) (by decide),rv 0 (by decide) (by decide),st]
  · rw [rt 1 (by decide) (by decide),rw' 1 (by decide) (by decide),v1];rfl
  · rw [rt 2 (by decide) (by decide),w2]

end Lantern.Proofs.ARM64.ConsolidationUpdate
