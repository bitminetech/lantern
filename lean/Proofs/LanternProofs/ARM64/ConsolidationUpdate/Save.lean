import LanternProofs.ARM64.ConsolidationUpdate.Enter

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

def Saved (e : Env) (b : Reference.Memory) (n : Nat := 3) :=
  savedRegs e b ∧ ∀ j, 1 ≤ j → j < n →
    u64At b (low e+16*j) = (get e.state (4*(j-1))).toNat ∧
    u64At b (low e+16*j+8) = (get e.state (4*(j-1)+1)).toNat

theorem Saved.keep {b c : Reference.Memory} (ha : admitted e m a) (h : Saved e b)
    (same : ∀ q, Within (low e) 48 q → c q = b q) : Saved e c := by
  have keep (j : Nat) (hj : j+8 ≤ 48) : u64At c (low e+j) = u64At b (low e+j) :=
    wordEq (localFit ha (by omega)) fun q hq => same q (by unfold Within at *;omega)
  refine ⟨⟨(keep 0 (by decide)).trans h.1.1,(keep 8 (by decide)).trans h.1.2⟩,fun j lo hi => ?_⟩
  exact ⟨(keep _ (by omega)).trans (h.2 j lo hi).1,
    (keep (16*j+8) (by omega)).trans (h.2 j lo hi).2⟩

theorem saveStep (ha : admitted e m a) (h : Ready e i s)
    (lo : 1 ≤ n) (hi : n ≤ 2) (ix : i < 49)
    (code : inst e a i = save (4*(n-1)) (addr (16*n)))
    (regs : Saved e s.mem.read8 n) (mem : Original e m s.mem.read8) (eq : Initial e s) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (slots e true (16*n))] ∧
      Saved e t.mem.read8 (n+1) ∧ Original e m t.mem.read8 ∧ Initial e t := by
  let j := 4*(n-1)
  let o := 16*n
  have jo : j+1 < 29 := by unfold j;omega
  have a1 : 16 ≤ o := by unfold o;omega
  have a2 : o+16 ≤ 48 := by unfold o;omega
  let b := pairStore s.mem (low e+o) (get e.state j) (get e.state (j+1))
  let t := (s.setMem b).advancePC
  have p1 : s.sp+addr o = addr (low e+o) := by rw [h.sp];exact (BitVec.ofNat_add _ _).symm
  have p2 : s.sp+addr o+8#64 = addr (low e+o+8) := by rw [p1];exact (BitVec.ofNat_add _ 8).symm
  have cpu : e.prog.evalInst (save j (addr o)) s = t := by
    rw [saveCPU _ _ _ _ (h.alignedSP ha)
      (by rw [p1];exact canPut ha h.stable (i := o) (by omega))
      (by rw [p2];exact canPut ha h.stable (i := o+8) (by omega)),p2,p1,
      eq j (by omega) (by omega),eq (j+1) (by omega) (by omega)]
    rfl
  have obs : mkEvent (save j (addr o)) s = ev e i (slots e true o) := by
    change Event.mk s.pc s.sp [⟨true,s.sp+addr o,8⟩,⟨true,s.sp+addr o+8#64,8⟩] none = _
    rw [p2,p1,h.sp,h.pc];rfl
  have stable : Stable e b := pairStable ha h.stable (i := o) (by omega) _ _
  obtain ⟨x,y,out⟩ := pairResult s.mem (get e.state j) (get e.state (j+1))
    (localFit ha (i := o) (n := 16) (by omega))
  have tmp (k : Nat) (hk : k+8 ≤ o) : u64At b.read8 (low e+k) = u64At s.mem.read8 (low e+k) :=
    wordEq (localFit ha (by omega)) (fun q hq => out q (by unfold Within at *;omega))
  refine ⟨t,⟨forward (s := s.setMem b) h.pc,h.running,h.sp,h.saved,stable⟩,
    one ha h ix code rfl rfl cpu _ obs,
    ⟨⟨(tmp 0 (by omega)).trans regs.1.1,(tmp 8 (by omega)).trans regs.1.2⟩,?_⟩,?_,eq⟩
  · intro k hk le
    by_cases z : k = n
    · subst k;exact ⟨x,y⟩
    obtain ⟨l,r⟩ := regs.2 k hk (by omega)
    exact ⟨(tmp (16*k) (by unfold o;omega)).trans l,(tmp (16*k+8) (by unfold o;omega)).trans r⟩
  · intro q ns
    have hh : ¬Within (low e) 64 q := mt (localStack ha) ns
    exact (out q (by unfold Within at *;omega)).trans (mem q ns)

def front (e : Env) :=
  [startEvent e,ev e 1,ev e 2 (slots e true 16),ev e 3 (slots e true 32)]

theorem setup (ha : admitted e m a) :
    ∃ s, Ready e 4 s ∧ Segment e e.state s (front e) ∧
      Saved e s.mem.read8 ∧ Original e m s.mem.read8 ∧ Initial e s := by
  obtain ⟨s,h,p,regs,mem,eq⟩ := enterStep ha
  have cpu : e.prog.evalInst frame s = (put s 29 s.sp).advancePC := by
    rw [frame,addSP,show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
  obtain ⟨t,ht,q,_,other,mt⟩ := register ha h (by decide) rfl rfl rfl 29 (by decide)
    _ cpu [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)

  have e2 : Initial e t := fun j nej hj => (other j hj nej).trans (eq j)
  have r2 : Saved e t.mem.read8 1 := by rw [mt]; exact ⟨regs,by intro j lo hi;omega⟩
  have m2 : Original e m t.mem.read8 := by
    rw [mt]
    intro q ns
    have hq := _root_.mt (localStack ha (q := q)) ns
    exact mem q (by unfold Within at *;omega)
  obtain ⟨s3,h3,p2,r3,m3,e3⟩ := saveStep ha ht (n := 1) (by decide)
    (by decide) (by decide) rfl r2 m2 e2
  obtain ⟨s4,h4,p3,r4,m4,e4⟩ := saveStep ha h3 (n := 2) (by decide)
    (by decide) (by decide) rfl r3 m3 e3

  exact ⟨_,h4,((p.join q).join p2).join p3,r4,m4,e4⟩

def prep (e : Env) := front e ++ [ev e 4,ev e 5,ev e 6]

structure Prepared (e : Env) (m : Reference.Memory) (a : Args) (s : State) : Prop where
  ready : Ready e 7 s
  path : Segment e e.state s (prep e)
  saved : Saved e s.mem.read8
  outside : Original e m s.mem.read8
  x0 : get s 0 = addr a.state
  x1 : get s 1 = addr a.config
  x2 : get s 2 = addr a.scratch
  x3 : get s 3 = addr (tmp e)

theorem prepare (ha : admitted e m a) : ∃ s, Prepared e m a s := by
  obtain ⟨u,h,p,regs,mem,eq⟩ := setup ha
  obtain ⟨v,h5,p4,x1,o1,m1⟩ := register ha h (by decide) rfl rfl rfl 1 (by decide)
    _ (move _ u 1 2) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  obtain ⟨w,h6,p5,x2,o2,m2⟩ := register ha h5 (by decide) rfl rfl rfl 2 (by decide)
    _ (move _ v 2 3) [] (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  obtain ⟨t,h7,p6,x3,o3,m3⟩ := register ha h6 (by decide) rfl rfl rfl 3 (by decide)
    _ (addSP _ w 3 48) [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
  refine ⟨_,h7,p.join (p4.join (p5.join p6)),by rw [m3,m2,m1];exact regs,
    by rw [m3,m2,m1];exact mem,?_,?_,?_,?_⟩
  · rw [o3 0 (by decide) (by decide),o2 0 (by decide) (by decide),o1 0 (by decide) (by decide),
      eq 0 (by decide) (by decide)]
    exact ha.2.argRegs 0 (by simp [argsList])
  · rw [o3 1 (by decide) (by decide),o2 1 (by decide) (by decide),x1,eq 2 (by decide) (by decide)]
    exact ha.2.argRegs 2 (by simp [argsList])
  · rw [o3 2 (by decide) (by decide),x2,o1 3 (by decide) (by decide),eq 3 (by decide) (by decide)]
    exact ha.2.argRegs 3 (by simp [argsList])
  · rw [x3,h6.sp]
    exact (BitVec.ofNat_add _ 48).symm

end Lantern.Proofs.ARM64.ConsolidationUpdate
