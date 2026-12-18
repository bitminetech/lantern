import LanternProofs.ARM64.ShuffledPermutation.Resume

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
open ShuffledIndex (modWord)
variable {j : Nat}

def pivotEvents (e : Env) :=
  [ev e 52 (rd (low e+136) 8),ev e 53,ev e 54,ev e 55]

theorem reducePivot (ha : admitted e m a) (h : Round e m a s 52 n j)
    (pos : 0 < n) (bound : n ≤ 2^40)
    (digest : u64At s.mem.read8 (low e+136) % n = p) :
    ∃ t, Round e m a t 56 n j ∧ Segment e s t (pivotEvents e) ∧ get t 25 = addr p ∧
      get t 28 = addr 0 ∧ t.mem = s.mem := by
  let v := s.mem.read64 (addr (low e+136))
  have loc : s.sp+136#64 = addr (low e+136) := by rw [h.sp];exact (BitVec.ofNat_add _ 136).symm
  have ld : e.prog.evalInst (.ldr .W64 .X64 false (r 9) (.Offset .sp 136)) s = (put s 9 v).advancePC := by
    have hc : checkAddrSPAligned s (.Offset .sp 136) = true := h.toReady.alignedSP ha
    have hev : evalAddrMode s (.Offset .sp 136) = (s.sp+136#64, none) := rfl
    have perm := canGet ha h.stable (i := 136) (by decide)
    simp only [Program.evalInst,execInstWithSvc,execLdr,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,loc,perm,Arm64.Memory.readSized,State.writeReg]
    rfl
  obtain ⟨s53,h53,p52,x52,r52,m52⟩ := h.write ha (by decide)
    (op := .ldr .W64 .X64 false (r 9) (.Offset .sp 136)) rfl rfl rfl 9 (by decide) _ ld
    (rd (low e+136) 8) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩)
  have nz : addr n ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)] at this
    change n = 0 at this
    omega
  obtain ⟨s54,h54,p53,x53,r53,m53⟩ := h53.write ha (by decide)
    (op := .dataProc2 .W64 .UDIV (r 10) (r 9) (r 19)) rfl rfl rfl 10 (by decide) (v / addr n) (by
      change (put s53 10 (if get s53 19 == 0#64 then 0#64 else get s53 9 / get s53 19)).advancePC = _
      rw [x52,h53.args.count,beq_eq_false_iff_ne.mpr nz,ite_eq_right (by decide)])
    [] (Event.mk.injEq .. |>.mpr ⟨h53.pc,h53.sp,rfl,rfl⟩)
  have vp : v.toNat % n = p := by
    rw [show v.toNat = u64At s.mem.read8 (low e+136) from read64_toNat_eq_u64At _ _ (fun _ => rfl) _]
    exact digest
  obtain ⟨s55,h55,p54,x54,r54,m54⟩ := h54.write ha (by decide)
    (op := .dataProc3 .W64 .MSUB (r 25) (r 10) (r 19) (r 9)) rfl rfl rfl 25 (by decide) (addr p) (by
      change (put s54 25 (get s54 9 - get s54 10 * get s54 19)).advancePC = _
      rw [r53 9 (by decide) (by decide),x52,x53,h54.args.count,modWord (by omega : n < 2^64),vp])
    [] (Event.mk.injEq .. |>.mpr ⟨h54.pc,h54.sp,rfl,rfl⟩)

  obtain ⟨t,ht,p55,x55,r55,m55⟩ := h55.write ha (by decide)
    (op := movZ 28 0) rfl rfl rfl 28 (by decide) (addr 0) (movZStep _ _ _ _)
    [] (Event.mk.injEq .. |>.mpr ⟨h55.pc,h55.sp,rfl,rfl⟩)
  exact ⟨_,ht,((p52.join p53).join p54).join p55,(r55 _ (by decide) (by decide)).trans x54,
    x55,by rw [m55,m54,m53,m52]⟩

end Lantern.ARM64.ShuffledPermutation
