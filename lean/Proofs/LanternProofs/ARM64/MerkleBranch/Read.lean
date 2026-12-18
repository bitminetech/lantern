import LanternProofs.ARM64.MerkleBranch.Enter

namespace Lantern.ARM64.MerkleBranch

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.MerkleBranch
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

theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 75)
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

structure Loop (e : Env) (m : Reference.Memory) (a : Args) (s : State)
    (p idx n cur : Nat) (value : Reference.MerkleBranch.Root) : Prop where
  ready : Ready e 13 s
  saved : Saved e s.mem.read8
  original : Original e m s.mem.read8
  branch : get s 19 = addr p
  depth : get s 20 = addr n
  index : get s 21 = addr idx
  root : get s 22 = addr a.root
  out : get s 23 = addr a.out
  node : get s 24 = addr cur
  range : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count
  idxFit : idx < 2^64
  loc : cur = a.leaf ∨ cur = low e + 192
  val : rootAt s.mem.read8 cur = value

def prefixEvents (e : Env) (a : Args) :=
  front e ++ [ev e 7,ev e 8 (rd a.depth 8),ev e 9 (rd a.index 8),ev e 10,ev e 11,ev e 12]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Loop e m a s a.branch a.position a.count a.leaf (rootAt m a.leaf) ∧
      Segment e e.state s (prefixEvents e a) := by
  obtain ⟨s7,h7,path,saved,mem,eq⟩ := setup ha
  have de (q) (hq : Within a.depth 8 q) : Readable a q := .inr (.inr (.inl hq))
  have ix (q) (hq : Within a.index 8 q) : Readable a q := .inr (.inr (.inr (.inl hq)))
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := register ha h7 (by decide) (op := mv 19 1) rfl rfl rfl 19 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := readAt ha h8 (by decide) 20 2 0 (by decide) rfl
    (inRead ha h8 he.depthFit de) (by
      rw [BitVec.add_zero,r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
      exact ha.2.argRegs 2 (by simp [argsList])) a.count
    (by rw [m7];exact (mem.input ha he.depthFit de).trans he.depthValue)
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := readAt ha h9 (by decide) 21 3 0 (by decide) rfl
    (inRead ha h9 he.indexFit ix) (by
      rw [BitVec.add_zero,r8 _ (by decide) (by decide),r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
      exact ha.2.argRegs 3 (by simp [argsList])) a.position
    (by rw [m8,m7];exact (mem.input ha he.indexFit ix).trans he.indexValue)
  obtain ⟨s11,h11,p10,x10,r10,m10⟩ := register ha h10 (by decide) (op := mv 22 4) rfl rfl rfl 22 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
  obtain ⟨s12,h12,p11,x11,r11,m11⟩ := register ha h11 (by decide) (op := mv 23 5) rfl rfl rfl 23 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
  obtain ⟨s13,h13,p12,x12,r12,m12⟩ := register ha h12 (by decide) (op := mv 24 0) rfl rfl rfl 24 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)

  have mm := m12.trans (m11.trans (m10.trans (m9.trans (m8.trans m7))))
  refine ⟨s13,⟨h13,mm.symm ▸ saved,mm.symm ▸ mem,?_,?_,?_,?_,?_,?_,⟨le_rfl,rfl⟩,?_,.inl rfl,?_⟩,
    (((((path.join p7).join p8).join p9).join p10).join p11).join p12⟩
  · rw [r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        x7,
        eq _ (by decide) (by decide)]
    exact ha.2.argRegs 1 (by simp [argsList])
  · rw [r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        x8]
  · rw [r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        x9]
  · rw [r12 _ (by decide) (by decide),
        r11 _ (by decide) (by decide),
        x10,
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
    exact ha.2.argRegs 4 (by simp [argsList])
  · rw [r12 _ (by decide) (by decide),
        x11,
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
    exact ha.2.argRegs 5 (by simp [argsList])
  · rw [x12,
        r11 _ (by decide) (by decide),
        r10 _ (by decide) (by decide),
        r9 _ (by decide) (by decide),
        r8 _ (by decide) (by decide),
        r7 _ (by decide) (by decide),
        eq _ (by decide) (by decide)]
    exact ha.2.argRegs 0 (by simp [argsList])

  · rw [← he.indexValue];exact ComputeForkVersion.u64At_lt _ _
  · rw [mm];exact mem.root ha he.leafFit fun _ h => .inl h

end Lantern.ARM64.MerkleBranch
