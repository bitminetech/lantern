import LanternProofs.ARM64.ConsolidationUpdate.Offset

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


structure Data (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i : Nat)
    extends Base e m a s i where
  amount : get s 1 = addr (x m a).amount
  rate : get s 2 = addr (x m a).rate
  queue : get s 9 = addr (queue .consolidation a)

theorem Data.carry {j : Nat} (h : Data e m a s i) (ht : Ready e j t)
    (same : t.mem = s.mem) (eq : ∀ k, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 9 → get t k = get s k) :
    Data e m a t j :=
  ⟨h.toBase.carry ht same (fun k hk => eq k (by omega)), (eq 1 (by decide)).trans h.amount,
    (eq 2 (by decide)).trans h.rate,(eq 9 (by decide)).trans h.queue⟩

def pair (p : Nat) (w : Bool) : List DataAccess :=
  [⟨w,addr p,8⟩,⟨w,addr (p+8),8⟩]

theorem getPair (ha : admitted e m a) (he : Entry .consolidation m a) (h : Data e m a s 21) :
    ∃ t, Data e m a t 22 ∧ Segment e s t [ev e 21 (pair (queue .consolidation a) false)] ∧
      get t 6 = addr (x m a).left ∧ get t 7 = addr (x m a).earliest ∧ get t 3 = get s 3 := by
  let q := queue .consolidation a
  have ft : Fits q 16 := queueFit he
  have load8 (p : Nat) (lo : q ≤ p) (hi : p+8 ≤ q+16) :
      s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At m p) := by
    have fit : Fits p 8 := Nat.le_trans hi ft
    have rd8 (u : Reference.Address) (hu : Within p 8 u) : readable a u :=
      .inl (queueIn he (show Within q 16 u by unfold Within at *;omega))
    exact ⟨inRead ha h.ready fit rd8,readWord ((h.outside.input ha fit rd8).trans
      (Nat.mod_eq_of_lt (GetTotalActiveBalance.u64At_lt m p)).symm)⟩
  have ⟨r1,v1⟩ := load8 q (by omega) (by omega)
  have ⟨r2,v2⟩ := load8 (q+8) (by omega) (by omega)
  let op := Instr.ldp .W64 false (r 6) (r 7) (.Offset (r 9) 0)
  let u := put (put s 6 (addr (x m a).left)) 7 (addr (x m a).earliest)
  have ad : evalAddrMode s (.Offset (r 9) 0) = (addr q,none) := by
    change (get s 9 + 0#64,none) = _
    rw [BitVec.add_zero,h.queue]
  have loc : addr q + 8#64 = addr (q+8) := (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst op s = u.advancePC := by
    have cs : checkAddrSPAligned s (.Offset (r 9) 0) = true := rfl
    simp only [op,Program.evalInst,execInstWithSvc,execLdp,cs,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,ad,MemWidth.bytes,loc,r1,r2,Bool.and_self,Memory.readSized,State.writeReg,v1,v2]
    rfl
  have obs : mkEvent op s = ev e 21 (pair q false) := by
    change Event.mk s.pc s.sp [⟨false,get s 9+0#64,8⟩,⟨false,get s 9+0#64+8#64,8⟩] none = _
    rw [BitVec.add_zero,show get s 9 = addr q from h.queue,loc,h.ready.sp,h.ready.pc];rfl
  have keep (j : Nat) (hj : j ≤ 28) (n6 : j ≠ 6) (n7 : j ≠ 7) :
      get u.advancePC j = get s j := by
    unfold u
    rw [getNext,getPutOther,getPutOther] <;>
      (intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)
  have ht : Ready e 22 u.advancePC :=
    ⟨forward (s:=u) h.ready.pc,h.ready.running,h.ready.sp,
      fun j lo hi => (keep j hi (by omega) (by omega)).trans (h.ready.saved j lo hi),h.ready.stable⟩
  exact ⟨u.advancePC,h.carry ht rfl (fun j hj => keep j (by omega) (by omega) (by omega)),
    one ha h.ready (by decide) (op:=op) rfl rfl rfl cpu _ obs,rfl,rfl,rfl⟩

def queueLog (e : Env) (a : Args) :=
  readLog e a ++ [ev e 16,ev e 17,ev e 18,ev e 19,ev e 20,ev e 21 (pair (queue .consolidation a) false)]

theorem loadQueue (ha : admitted e m a) (he : Entry .consolidation m a) (h : Base e m a s 12)
    (sv : Saved e s.mem.read8) (val : HoldsU64 s.mem.read8 (tmp e) (x m a).rate) :
    ∃ t, Data e m a t 22 ∧ Segment e s t (queueLog e a) ∧ get t 6 = addr (x m a).left ∧
      get t 7 = addr (x m a).earliest ∧ get t 3 = addr (x m a).first := by
  obtain ⟨u,hu,wu,u0,u1,u2,u3⟩ := loadArgs ha he h sv val
  obtain ⟨v,hv,wv,v3,rv⟩ := firstEpoch ha hu u3
  obtain ⟨w,hw,ww,w9,rw'⟩ := address ha hv ((rv 0 (by decide)).trans u0)
  have d : Data e m a w 21 := ⟨hw,
    (rw' 1 (by decide)).trans ((rv 1 (by decide)).trans u1),
    (rw' 2 (by decide)).trans ((rv 2 (by decide)).trans u2),w9⟩
  obtain ⟨t,ht,wt,t6,t7,t3⟩ := getPair ha he d
  exact ⟨t,ht,wu.join (wv.join (ww.join wt)),t6,t7,t3.trans ((rw' 3 (by decide)).trans v3)⟩

end Lantern.Proofs.ARM64.ConsolidationUpdate
