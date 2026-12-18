import LanternProofs.ARM64.ShuffledIndex.Pivot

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


variable {x y j : Nat}

def flipEvents (e : Env) (z n : Nat) :=
  [ev e 35,ev e 36] ++ if z < n then [] else [ev e 37]

theorem flipStep (ha : admitted e m a) (h : Round e m a s 35 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (bound : n ≤ 2^40) (hp : p < n)
    (v : get s 21 = addr (p+n-x)) :
    ∃ t, Round e m a t 38 x j ∧ Segment e s t (flipEvents e (p+n-x) n) ∧
      get t 21 = addr (candidate x n p) := by
  obtain ⟨u,hu,path,mem,regs⟩ := compareBranch ha h.toReady (by decide)
    (cmp 21 20) rfl rfl rfl (x := p+n-x) (y := n) (by omega) (by omega)
    (by rw [← v,← cnt,← h.count];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) .CC 8 38 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl)
    (j := if p+n-x < n then 38 else 37)
    (.inr ⟨rfl,fun lt => ite_eq_left lt,fun ge => ite_eq_right (by omega)⟩)
  have mid := h.carry hu mem (fun k _ => regs k)
  have value := (regs 21).trans v
  rw [candidateValue lt hp,flipEvents]
  by_cases small : p+n-x < n
  · rw [ite_eq_left small] at mid ⊢
    rw [ite_eq_left small]
    exact ⟨u,mid,path,value⟩
  · rw [ite_eq_right small] at mid ⊢
    rw [ite_eq_right small]
    obtain ⟨t,ht,p37,x37,_,_⟩ := mid.write ha (by decide)
      (op := regOp .SUB (r 21) (r 21) (r 20)) rfl rfl rfl 21 (by decide) (addr (p+n-x-n)) (by
        rw [subRegStep,value,mid.count,cnt,subAddr (by omega)])
      [] (Event.mk.injEq .. |>.mpr ⟨mid.pc,mid.sp,rfl,rfl⟩)
    exact ⟨_,ht,path.join p37,x37⟩

private theorem higher (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  change ((AddWithCarry64 x (~~~y) true).2.c && !(AddWithCarry64 x (~~~y) true).2.z) = _
  rw [subC,subZ]
  by_cases he : x = y
  · subst y;simp
  · have nz : x - y ≠ 0 := by
      intro h
      have eq := congrArg (· + y) h
      rw [BitVec.sub_add_cancel,show (0 : BitVec 64) = 0#64 from rfl,BitVec.zero_add] at eq
      exact he eq
    have ne : x.toNat ≠ y.toNat := fun hn => he (BitVec.eq_of_toNat_eq hn)
    rw [beq_eq_false_iff_ne.mpr nz]
    simp [show y.toNat ≤ x.toNat ↔ y.toNat < x.toNat by omega]

theorem larger (ha : admitted e m a) (h : Round e m a s 38 x j)
    (hx : x < 2^64) (hy : y < 2^64) (v : get s 21 = addr y) :
    ∃ t, Round e m a t 40 x j ∧ Segment e s t [ev e 38,ev e 39] ∧
      get t 24 = addr (max x y) ∧ get t 21 = addr y := by
  let flags := (AddWithCarry64 (addr x) (~~~addr y) true).2
  let u := (s.setPState flags).advancePC
  have ready : Ready e 39 u := ⟨forward (s := s.setPState flags) h.pc,h.running,h.sp,h.fp,h.saved,h.stable⟩
  have hu : Round e m a u 39 x j := h.carry ready rfl (fun _ _ => rfl)
  have cmpCPU : e.prog.evalInst (cmp 19 21) s = u := by
    unfold u flags;rw [← h.idx,← v];exact cmpStep _ _ _ _
  have path := one ha h.toReady (by decide) (op := cmp 19 21) rfl rfl rfl cmpCPU []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have choose : ConditionHolds .HI u.pstate = decide (y < x) := by
    change ConditionHolds .HI flags = _
    unfold flags
    rw [higher,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hx]
  obtain ⟨t,ht,p39,x39,r39,_⟩ := hu.write ha (by decide)
    (op := .condSelect .W64 .CSEL (r 24) (r 19) (r 21) .HI) rfl rfl rfl 24 (by decide)
    (addr (max x y)) (by
      change (put u 24 (if ConditionHolds .HI u.pstate then get u 19 else get u 21)).advancePC = _
      rw [choose,hu.idx,show get u 21 = addr y from v]
      by_cases lt : y < x
      · rw [decide_eq_true lt,ite_eq_left rfl,Nat.max_eq_left (by omega)]
      · rw [decide_eq_false lt,ite_eq_right (by decide),Nat.max_eq_right (by omega)])
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨_,ht,path.join p39,x39,(r39 21 (by decide) (by decide)).trans v⟩

end Lantern.ARM64.ShuffledIndex
