import LanternProofs.ShuffledPermutationDigests
import LanternProofs.ARM64.ShuffledPermutation.Enter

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


private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 114)
    (d b off : Nat) (small : d < 18 ∨ 19 ≤ d ∧ d ≤ 29) (code : (ops a.preset)[i]! = field d b (addr off))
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


structure Inputs (a : Args) (n : Nat) (s : State) : Prop where
  count : get s 19 = addr n
  seed : get s 20 = addr a.seed
  work : get s 21 = addr a.work
  out : get s 22 = addr a.out

theorem Inputs.keep (h : Inputs a n s) (same : ∀ j, 19 ≤ j → j ≤ 22 → get t j = get s j) :
    Inputs a n t :=
  ⟨(same 19 (by decide) (by decide)).trans h.count,(same 20 (by decide) (by decide)).trans h.seed,
    (same 21 (by decide) (by decide)).trans h.work,(same 22 (by decide) (by decide)).trans h.out⟩

def initial (e : Env) (a : Args) :=
  front e ++ [ev e 7 (rd a.count 8),ev e 8,ev e 9,ev e 10,ev e 11]

theorem beginWalk (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Ready e 12 s ∧ Segment e e.state s (initial e a) ∧ Inputs a (u64At m a.count) s ∧
      Saved e s.mem.read8 ∧ Original e m s.mem.read8 ∧ get s 9 = addr (2^40) := by
  obtain ⟨s7,h7,start,saved,mem,eq⟩ := setup ha
  have ct (q) (hq : Within a.count 8 q) : Readable a q := .inl hq
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := readAt ha h7 (by decide) 19 0 0 (by decide) rfl
    (inRead ha h7 he.countFit ct) (by
      rw [BitVec.add_zero,eq _ (by decide) (by decide)]
      exact ha.2.argRegs 0 (by simp [argsList])) _ (mem.input ha he.countFit ct)
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := register ha h8 (by decide)
    (op := mv 20 1) rfl rfl rfl 20 (by decide) (get s8 1) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide)
    (op := mv 21 2) rfl rfl rfl 21 (by decide) (get s9 2) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide)
    (op := mv 22 3) rfl rfl rfl 22 (by decide) (get s10 3) (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide)
    (op := .moveWide .W64 .MOVZ (r 9) 256 32) rfl rfl rfl 9 (by decide) (addr (2^40)) (rfl) [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  refine ⟨_,h12,(((((start.join p7).join p8).join p9).join p10).join p11),⟨?_,?_,?_,?_⟩,by rw [m11,m10,m9,m8,m7];exact saved,
    by rw [m11,m10,m9,m8,m7];exact mem,x11⟩
  · rw [r11 19 (by decide) (by decide),r10 19 (by decide) (by decide),r9 19 (by decide) (by decide),r8 19 (by decide) (by decide),x7]
  · rw [r11 20 (by decide) (by decide),r10 20 (by decide) (by decide),r9 20 (by decide) (by decide),x8,
      r7 1 (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [r11 21 (by decide) (by decide),r10 21 (by decide) (by decide),x9,
      r8 2 (by decide) (by decide),r7 2 (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])
  · rw [r11 22 (by decide) (by decide),x10,
      r9 3 (by decide) (by decide),r8 3 (by decide) (by decide),r7 3 (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])

end Lantern.ARM64.ShuffledPermutation
