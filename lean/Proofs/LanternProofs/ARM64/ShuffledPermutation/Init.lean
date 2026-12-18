import LanternProofs.ARM64.ShuffledPermutation.Output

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



variable {x j : Nat}
theorem ifEmpty (ha : admitted e m a) (h : Ready e 29 s) (args : Inputs a n s)
    (fit : n ≤ 2^40) :
    ∃ t, Ready e (if n = 0 then 90 else 30) t ∧ Segment e s t [ev e 29] ∧
       t.mem = s.mem ∧ ∀ j, get t j = get s j := by
  let t := s.setPC (atPC e (if n = 0 then 90 else 30))
  have cpu : e.prog.evalInst (.cbz .W64 false (r 19) 244) s = t := by
    have z : addr n = 0#64 ↔ n = 0 := by
      constructor
      · intro eq
        have h := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)] at h;exact h
      · intro eq;rw [eq]
    change (if get s 19 == 0#64 then s.setPC (s.pc+244#64) else s.advancePC) = _
    rw [args.count]
    by_cases he : n = 0
    · rw [z.mpr he,ite_eq_left (by decide),h.pc];unfold t;rw [ite_eq_left he,atPC,atPC,BitVec.add_assoc];rfl
    · rw [beq_eq_false_iff_ne.mpr (mt z.mp he),ite_eq_right (by decide)]
      unfold t;rw [ite_eq_right he]
      exact congrArg s.setPC (forward h.pc)
  exact ⟨t,⟨rfl,h.running,h.sp,h.fp,h.saved,h.stable⟩,
    one ha h (by decide) rfl rfl rfl cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩),
    rfl,fun _ => rfl⟩

abbrev element := AddrMode.RegOffset (r 23) (r 9) .UXTX 3
theorem elemLoc (s : State) (out : get s 23 = addr (a.out+24))
    (ix : get s 9 = addr j) :
    evalAddrMode s element = (addr (slot a j),none) := by
  have loc : get s 23 + (get s 9 <<< 3) = addr (slot a j) := by
    rw [out,ix,slot,show addr (a.out+24+8*j) = addr (a.out+24) + addr (8*j) from BitVec.ofNat_add _ _]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.mod_mul_mod];simp [Nat.mul_comm]
  simp [element,evalAddrMode,extendVal]
  exact loc

theorem writeElement (l : Layout m a n) (ha : admitted e m a)
    (h : Ready e i s) (hi : i < 114) (d : Nat)
    (code : (ops a.preset)[i]! = .str .X64 (r d) element)
    (out : get s 23 = addr (a.out+24)) (ix : get s 9 = addr j) (lt : j < n)
    (src : get s d = addr x) (fit : x < 2^64) (saved : Saved e s.mem.read8)
    (frame : Frame e a m s.mem.read8) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (slot a j) 8)] ∧
      Wrote s.mem.read8 t.mem.read8 (slot a j) 8 x ∧ Saved e t.mem.read8 ∧ Frame e a m t.mem.read8 ∧
      ∀ k, get t k = get s k := by
  have perm := outWrite ha h (l.slotFit lt) (fun _ => l.slotRange lt)
  have loc := elemLoc s out ix
  refine saveOutput ha h hi (l.slotFit lt) (fun _ => l.slotRange lt) fit _ code rfl rfl ?_ ?_ saved frame
  · rw [← src]
    simp only [Program.evalInst,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,loc,MemWidth.bytes,perm,Bool.not_true,Bool.false_eq_true,ite_false,
      Arm64.Memory.writeSized]
    rfl
  · have ptr := congrArg Prod.fst loc
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩

structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (s : State) (n : Nat) : Prop where
  args : Inputs a n s
  bc : get s 26 = addr (buckets n)
  base : get s 23 = addr (a.out+24)
  regs : Saved e s.mem.read8
  frame : Frame e a m s.mem.read8
  heads : Headers a s.mem.read8 n

theorem Prepared.keep (h : Prepared e m a s n) (mem : t.mem = s.mem)
    (same : ∀ j, 19 ≤ j → j ≤ 26 → get t j = get s j) : Prepared e m a t n :=
  ⟨h.args.keep (fun j lo hi => same j lo (by omega)),(same 26 (by decide) (by decide)).trans h.bc,
   (same 23 (by decide) (by decide)).trans h.base,by rw [mem];exact h.regs,
   by rw [mem];exact h.frame,by rw [mem];exact h.heads⟩

theorem setupArray {s30 : State} (ha : admitted e m a) (h30 : Ready e 30 s30) (args : Inputs a n s30)
    (bc : get s30 26 = addr (buckets n)) (sv : Saved e s30.mem.read8) (fr : Frame e a m s30.mem.read8)
    (heads : Headers a s30.mem.read8 n) :
    ∃ t, Ready e 32 t ∧ Segment e s30 t [ev e 30,ev e 31] ∧ Prepared e m a t n ∧ get t 9 = addr 0 := by
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := register ha h30 (by decide)
    (op := immOp .ADD 23 22 24) rfl rfl rfl 23 (by decide) (addr (a.out+24)) (by
      rw [ForkDataRoot.addImm,args.out]
      exact congrArg (fun v => (put s30 23 v).advancePC) (BitVec.ofNat_add (a.out) 24).symm) [] (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,rfl,rfl⟩)
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := register ha h31 (by decide)
    (op := movZ 9 0) rfl rfl rfl 9 (by decide) (addr 0) (movZStep _ _ _ _) [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)

  refine ⟨_,h32,p30.join p31,⟨args.keep ?_,?_,?_,by rw [m31,m30];exact sv,
    by rw [m31,m30];exact fr,by rw [m31,m30];exact heads⟩,x31⟩
  · intro j lo hi;rw [r31 _ (by omega) (by omega),r30 _ (by omega) (by omega)]
  · rw [r31 _ (by decide) (by decide),r30 _ (by decide) (by decide),bc]
  · rw [r31 _ (by decide) (by decide),x30]

def initEvents (e : Env) (a : Args) (j : Nat) :=
  [ev e 32 (wr (slot a j) 8),ev e 33,ev e 34,ev e 35]

theorem initStep (l : Layout m a n) (ha : admitted e m a) (h : Ready e 32 s)
    (pre : Prepared e m a s n) (ix : get s 9 = addr j) (lt : j < n) (arr : Init a s.mem.read8 j) :
    ∃ t, Ready e (if j+1 < n then 32 else 36) t ∧ Segment e s t (initEvents e a j) ∧
      Prepared e m a t n ∧ get t 9 = addr (j+1) ∧ Init a t.mem.read8 (j+1) := by
  have bound := l.limit
  obtain ⟨s33,h33,p32,w,sv,fr,r32⟩ := writeElement l ha h (by decide) 9 rfl pre.base ix lt ix
    (by omega) pre.regs pre.frame
  have p : Prepared e m a s33 n := ⟨pre.args.keep (fun j _ _ => r32 j),
    (r32 _).trans pre.bc,(r32 _).trans pre.base,sv,fr,pre.heads.write l lt w⟩
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := register ha h33 (by decide)
    (op := immOp .ADD 9 9 1) rfl rfl rfl 9 (by decide) (addr (j+1)) (by
      rw [ForkDataRoot.addImm,r32,ix]
      exact congrArg (fun v => (put s33 9 v).advancePC) (BitVec.ofNat_add (j) 1).symm) [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)

  have p' := p.keep m33 (fun j lo hi => r33 j (by omega) (by omega))
  obtain ⟨t,ht,br,mem,regs⟩ := compareBranch ha h34 (by decide)
    (cmp 9 19) rfl rfl rfl (x := j+1) (y := n) (by omega) (by omega)
    (by rw [← x33,← p'.args.count];exact cmpStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩) .CC (-12) 32 rfl
    (by rw [atPC,atPC,BitVec.add_assoc];rfl) (j := if j+1 < n then 32 else 36)
    (.inr (.inl ⟨rfl,fun lt => ite_eq_left lt,fun ge => ite_eq_right (by omega)⟩))
  exact ⟨_,ht,(p32.join p33).join br,p'.keep mem (fun j _ _ => regs j),(regs _).trans x33,
    by rw [mem,m33];exact arr.step l lt w⟩

def identityLog (e : Env) (a : Args) (k : Nat) := (List.range k).flatMap (initEvents e a)

theorem initLoop (l : Layout m a n) (ha : admitted e m a) (h : Ready e 32 s)
    (pre : Prepared e m a s n) (ix : get s 9 = addr 0) (pos : 0 < n) (le : k ≤ n) :
    ∃ t, Ready e (if k < n then 32 else 36) t ∧ Segment e s t (identityLog e a k) ∧
      Prepared e m a t n ∧ get t 9 = addr k ∧ Init a t.mem.read8 k := by
  induction k with
  | zero =>
    rw [ite_eq_left pos];exact ⟨_,h,fun _ _ w => w,pre,ix,by intro j hj;omega⟩
  | succ k ih =>
    obtain ⟨u,hu,pu,ready,id,arr⟩ := ih (by omega)
    rw [ite_eq_left (show k < n by omega)] at hu
    obtain ⟨t,ht,pt,prep,val,out⟩ := initStep l ha hu ready id (by omega) arr
    rw [identityLog,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,ht,pu.join pt,prep,val,out⟩

end Lantern.ARM64.ShuffledPermutation
