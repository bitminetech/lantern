import LanternProofs.ARM64.ShuffledIndex.Flip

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
theorem pack (ha : admitted e m a) (h : Round e m a s 40 x j)
    (hj : j < 256) (hp : p < 2^40) (v : get s 24 = addr p) :
    ∃ t, Round e m a t 42 x j ∧ Segment e s t [ev e 40,ev e 41] ∧
      get t 9 = addr (packed j p) ∧ get t 21 = get s 21 ∧ get t 24 = addr p := by
  obtain ⟨u,hu,p40,x40,r40,_⟩ := h.write ha (by decide)
    (op := .logicalImm .W64 .AND (r 9) (r 24) (-256)) rfl rfl rfl 9 (by decide)
    (addr p &&& (-256#64)) (by
      change (put s 9 (get s 24 &&& (-256#64))).advancePC = _
      rw [v]) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨t,ht,p41,x41,r41,_⟩ := hu.write ha (by decide)
    (op := .logicalShift .W64 .ORR (r 9) (r 9) (r 22) .LSL 0) rfl rfl rfl 9 (by decide)
    (addr (packed j p)) (by
      have step : e.prog.evalInst (.logicalShift .W64 .ORR (r 9) (r 9) (r 22) .LSL 0) u =
          (put u 9 (get u 9 ||| get u 22)).advancePC := by
        simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,shiftVal,shift64,evalLogical]
      rw [step,x40,hu.number,packedValue hp hj])
    [] (Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩)
  exact ⟨_,ht,p40.join p41,x41,(r41 21 (by decide) (by decide)).trans (r40 21 (by decide) (by decide)),
    (r41 24 (by decide) (by decide)).trans ((r40 24 (by decide) (by decide)).trans v)⟩

def middle (e : Env) (x n p : Nat) :=
  pivotEvents e ++ flipEvents e (p+n-x) n ++ [ev e 38,ev e 39] ++ [ev e 40,ev e 41]

theorem chooseBucket (ha : admitted e m a) (h : Round e m a s 30 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (bound : n ≤ 2^40) (hj : j < 256)
    (digest : u64At s.mem.read8 (low e+136) % n = p) :
    ∃ t, Round e m a t 42 x j ∧ Segment e s t (middle e x n p) ∧
      get t 9 = addr (packed j (position x n p)) ∧ get t 21 = addr (candidate x n p) ∧
      get t 24 = addr (position x n p) := by
  have hp : p < n := digest ▸ Nat.mod_lt _ (by omega)
  obtain ⟨u,hu,p1,d⟩ := reducePivot ha h cnt lt bound digest
  obtain ⟨v,hv,p2,c⟩ := flipStep ha hu cnt lt bound hp d
  have hc := candidateBound (p := p) lt
  obtain ⟨w,hw,p3,pos,c'⟩ := larger ha hv (by omega) (by omega : candidate x n p < 2^64) c
  obtain ⟨t,ht,p4,msg,c'',pos'⟩ := pack ha hw hj (by have := positionBound (p := p) lt;omega : position x n p < 2^40) pos
  exact ⟨_,ht,((p1.join p2).join p3).join p4,msg,c''.trans c',pos'⟩

end Lantern.ARM64.ShuffledIndex
