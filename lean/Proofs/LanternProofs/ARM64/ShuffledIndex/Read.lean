import LanternProofs.ARM64.ShuffledIndex.Enter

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

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, field, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem readAt (ha : admitted e m a) (h : Ready e i s) (hi : i < 75)
    (d b off : Nat) (small : d < 18 ∨ 19 ≤ d ∧ d ≤ 24 ∨ d = 29) (code : (ops a.preset)[i]! = field d b (addr off))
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

abbrev countStore (reg : Reg) (o : BitVec 64) : Instr := .str .X64 reg (.Offset .sp o)

private theorem storeCount (prog : Program) (s : State) (reg : Reg) (o : BitVec 64)
    (al : s.spAligned = true) (perm : s.mem.canWrite (s.sp+o) 8 = true) :
    prog.evalInst (countStore reg o) s = (s.setMem (s.mem.write64 (s.sp+o) (s.readReg64 reg))).advancePC := by
  have hc : checkAddrSPAligned s (.Offset .sp o) = true := al
  have hev : evalAddrMode s (.Offset .sp o) = (s.sp+o, none) := rfl
  simp only [Program.evalInst,countStore,execInstWithSvc,execStr,hc,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte,hev,MemWidth.bytes,perm,Arm64.Memory.writeSized]

theorem saveCount (ha : admitted e m a) (h : Ready e i s) (hi : i < 75)
    (reg : Reg) (o : Nat) (code : (ops a.preset)[i]! = countStore reg (addr o)) (ho : o+8 ≤ 176)
    (v : Nat) (hv : v < 2^64) (val : s.readReg64 reg = addr v) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (low e+o) 8)] ∧
      (∀ j, get t j = get s j) ∧ Wrote s.mem.read8 t.mem.read8 (low e+o) 8 v := by
  let b := s.mem.write64 (addr (low e+o)) (addr v)
  let t := (s.setMem b).advancePC
  have loc : s.sp + addr o = addr (low e+o) := by rw [h.sp,← BitVec.ofNat_add]
  have cpu : e.prog.evalInst (countStore reg (addr o)) s = t := by
    rw [storeCount _ _ _ _ (h.alignedSP ha) (by rw [loc];exact canPut ha h.stable ho),loc,val]
  have obs : mkEvent (countStore reg (addr o)) s = ev e i (wr (low e+o) 8) := by
    change Event.mk s.pc s.sp [⟨true,s.sp+addr o,8⟩] none = _
    rw [loc,h.sp,h.pc];rfl
  have stable : Stable e b := stableWrite h.stable (localFit ha ho)
    (fun q hq => (ha.2.stackApart q (localByte ha ho hq)).1) _
  exact ⟨t,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.fp,h.saved,stable⟩,
    one ha h hi code rfl rfl cpu _ obs,fun _ => rfl,
    (readLE_write64 s.mem _ (addr v) (localFit ha ho)).trans (Nat.mod_eq_of_lt hv),
    read8_write64_outside s.mem _ (localFit ha ho) _⟩


structure Base (e : Env) (m : Reference.Memory) (a : Args) (s : State) (i x : Nat) : Prop
    extends Ready e i s where
  output : get s 23 = addr a.out
  idx : get s 19 = addr x
  count : get s 20 = addr (u64At m a.count)
  regs : Saved e s.mem.read8
  mem : Original e m s.mem.read8

def initial (e : Env) (a : Args) :=
  front e ++ [ev e 7 (rd a.index 8),ev e 8 (rd a.count 8),ev e 9]

theorem beginWalk (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Base e m a s 10 (u64At m a.index) ∧ get s 2 = addr a.seed ∧
      Segment e e.state s (initial e a) := by
  obtain ⟨s7,h7,path,saved,mem,eq⟩ := setup ha
  have ix (q) (hq : Within a.index 8 q) : Readable a q := .inl hq
  have ct (q) (hq : Within a.count 8 q) : Readable a q := .inr (.inl hq)
  obtain ⟨s8,h8,p7,x7,r7,m7⟩ := readAt ha h7 (by decide) 19 0 0 (by decide) rfl
    (inRead ha h7 he.indexFit ix) (by
      rw [BitVec.add_zero,eq _ (by decide) (by decide)]
      exact ha.2.argRegs 0 (by simp [argsList])) _ (mem.input ha he.indexFit ix)
  obtain ⟨s9,h9,p8,x8,r8,m8⟩ := readAt ha h8 (by decide) 20 1 0 (by decide) rfl
    (inRead ha h8 he.countFit ct) (by
      rw [BitVec.add_zero,r7 _ (by decide) (by decide),eq _ (by decide) (by decide)]
      exact ha.2.argRegs 1 (by simp [argsList])) (u64At m a.count)
    (by rw [m7];exact mem.input ha he.countFit ct)
  obtain ⟨s10,h10,p9,x9,r9,m9⟩ := register ha h9 (by decide) (op := mv 23 4) rfl rfl rfl 23 (by decide)
    _ (move _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
  refine ⟨_,⟨h10,?_,?_,?_,by rw [m9,m8,m7];exact saved,by rw [m9,m8,m7];exact mem⟩,?_,((path.join p7).join p8).join p9⟩
  · rw [x9,r8 _ (by decide) (by decide),r7 _ (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 4 (by simp [argsList])
  · rw [r9 _ (by decide) (by decide),r8 _ (by decide) (by decide),x7]
  · rw [r9 _ (by decide) (by decide),x8]
  · rw [r9 _ (by decide) (by decide),r8 _ (by decide) (by decide),r7 _ (by decide) (by decide),eq _ (by decide) (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])

end Lantern.ARM64.ShuffledIndex
