import LanternProofs.ARM64.MerkleRoot.Enter

namespace Lantern.ARM64.MerkleRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_at
  (linkedWords linkedArr linkedWords_length callDisp shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 70)
    (d b off : Nat) (small : d < 18 ∨ 19 ≤ d ∧ d ≤ 24 ∨ d = 29) (code : ops[i]! = field d b (addr off))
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
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true :=
  canRead8_of_canRead1 _ _ fun _ hj => h.stable.read (ha.2.readPerm _ (rd _ (by rw [← BitVec.ofNat_add];exact inside fit hj)))

theorem Original.input (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun stack => (ha.2.stackApart q stack).2.1 (rd q hq)

theorem Original.root (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 32) (rd : ∀ q, Within p 32 q → Readable a q) : rootAt b p = rootAt m p :=
  rootExt fun _ hi => congrArg UInt8.ofBitVec (h _ fun stack =>
    (ha.2.stackApart _ stack).2.1 (rd _ (inside fit hi)))

end Lantern.ARM64.MerkleRoot
