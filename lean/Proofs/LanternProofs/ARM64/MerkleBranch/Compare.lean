import LanternProofs.ARM64.MerkleBranch.Advance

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

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem flagStep (p : Program) (s : State) :
    p.evalInst flag ((s.setPState (AddWithCarry64 (get s 9) (~~~0) true).2).advancePC) =
      (put (s.setPState (AddWithCarry64 (get s 9) (~~~0) true).2).advancePC 9
        (if get s 9 = 0 then 1 else 0)).advancePC := by
  change (put _ 9 (if ConditionHolds .NE (AddWithCarry64 (get s 9) (~~~0) true).2 then 0 else 1)).advancePC = _
  have h : ConditionHolds .NE (AddWithCarry64 (get s 9) (~~~0) true).2 = !(decide (get s 9 = 0)) := by
    rw [← condEQ]
    rfl
  rw [h]
  split <;> simp_all

variable {cur idx : Nat} {v : Reference.MerkleBranch.Root} {b : Reference.Memory}

def cmpEvents (e : Env) (a : Args) (cur j : Nat) :=
  [ev e (48+4*j) (rd (cur+8*j) 8),ev e (48+4*j+1) (rd (a.root+8*j) 8),
    ev e (48+4*j+2),ev e (48+4*j+3)]

structure Compare (e : Env) (a : Args) (b : Reference.Memory) (s : State) (cur n : Nat) : Prop where
  ready : Ready e (48+4*n) s
  mem : s.mem.read8 = b
  node : get s 24 = addr cur
  root : get s 22 = addr a.root
  out : get s 23 = addr a.out
  acc : get s 9 = fold b cur b a.root n

theorem compareChunk (he : Entry m a) (ha : admitted e m a) (src : Source e a cur)
    (h : Compare e a b s cur n) (hn : n < 4)
    (c0 : ops[48+4*n]! = field 10 24 (addr (8*n))) (c1 : ops[48+4*n+1]! = field 11 22 (addr (8*n)))
    (c2 : ops[48+4*n+2]! = xorOp) (c3 : ops[48+4*n+3]! = orOp) :
    ∃ t, Compare e a b t cur (n+1) ∧ Segment e s t (cmpEvents e a cur n) := by
  have z : Source e a a.root := .inl ⟨he.rootFit,fun _ hq => .inr (.inr (.inr (.inr hq)))⟩
  obtain ⟨u,hu,p0,x0,r0,m0⟩ := readAt ha h.ready (by omega) 10 24 _ (by decide) c0
    (src.read ha h.ready (k := 8*n) (by omega)) (by rw [h.node,← BitVec.ofNat_add])
    (u64At b (cur+8*n)) (by rw [h.mem])
  obtain ⟨w,hw,p1,x1,r1,m1⟩ := readAt ha hu (by omega) 11 22 _ (by decide) c1
    (z.read ha hu (k := 8*n) (by omega)) (by rw [r0 _ (by decide) (by decide),h.root,← BitVec.ofNat_add])
    (u64At b (a.root+8*n)) (by rw [m0,h.mem])
  obtain ⟨y,hy,p2,x2,r2,m2⟩ := register ha hw (by omega) c2 rfl rfl 10 (by decide)
    (get w 10 ^^^ get w 11) (by
      simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,xorOp])
    [] (Event.mk.injEq .. |>.mpr ⟨hw.pc,hw.sp,rfl,rfl⟩)
  obtain ⟨t,ht,p3,x3,r3,m3⟩ := register ha hy (by omega) c3 rfl rfl 9 (by decide)
    (get y 9 ||| get y 10) (by
      simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,orOp])
    [] (Event.mk.injEq .. |>.mpr ⟨hy.pc,hy.sp,rfl,rfl⟩)
  have other (j : Nat) (lo : 22 ≤ j) (hi : j ≤ 24) : get t j = get s j := by
    rw [r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),
      r1 _ (by omega) (by omega),r0 _ (by omega) (by omega)]
  rw [show 48+4*n+3+1 = 48+4*(n+1) by omega] at ht
  refine ⟨t,⟨ht,by rw [m3,m2,m1,m0,h.mem],
    (other _ (by decide) (by decide)).trans h.node,(other _ (by decide) (by decide)).trans h.root,
    (other _ (by decide) (by decide)).trans h.out,?_⟩,((p0.join p1).join p2).join p3⟩
  rw [x3,x2,x1,r2 _ (by decide) (by decide),r1 _ (by decide) (by decide),
    r1 _ (by decide) (by decide),x0,r0 _ (by decide) (by decide),h.acc,fold]
  rfl

def comparison (e : Env) (a : Args) (cur : Nat) :=
  [ev e 13,ev e 47] ++ (List.range 4).flatMap (cmpEvents e a cur) ++ [ev e 64,ev e 65]

theorem finalCompare (he : Entry m a) (ha : admitted e m a)
    (h : Loop e m a s p idx 0 cur v) :
    ∃ t, Ready e 66 t ∧ Segment e s t (comparison e a cur) ∧ t.mem.read8 = s.mem.read8 ∧
      get t 23 = addr a.out ∧ get t 9 = addr (v == rootAt m a.root).toNat := by
  obtain ⟨s47,h47,p13,m13,r13⟩ := stopStep ha h.ready (i := 47) (.inl ⟨h.depth,rfl⟩)
  obtain ⟨s48,h48,p47,x47,r47,m47⟩ := register ha h47 (by decide) (op := movZ 9 0)
    rfl rfl rfl 9 (by decide) _ (movZStep ..) [] (Event.mk.injEq .. |>.mpr ⟨h47.pc,h47.sp,rfl,rfl⟩)
  have src : Source e a cur := h.loc.elim (fun loc => loc.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,fun _ hq => .inl hq⟩)) Or.inr
  have h0 : Compare e a s.mem.read8 s48 cur 0 :=
    ⟨h48,by rw [m47,m13],by rw [r47 _ (by decide) (by decide),r13,h.node],
      by rw [r47 _ (by decide) (by decide),r13,h.root],
      by rw [r47 _ (by decide) (by decide),r13,h.out],x47⟩
  obtain ⟨s1,h1,w1⟩ := compareChunk he ha src h0 (by decide) rfl rfl rfl rfl
  obtain ⟨s2,h2,w2⟩ := compareChunk he ha src h1 (by decide) rfl rfl rfl rfl
  obtain ⟨s3,h3,w3⟩ := compareChunk he ha src h2 (by decide) rfl rfl rfl rfl
  obtain ⟨s4,h4,w4⟩ := compareChunk he ha src h3 (by decide) rfl rfl rfl rfl
  have r := h4.ready
  let u := (s4.setPState (AddWithCarry64 (get s4 9) (~~~0) true).2).advancePC
  have cpu : e.prog.evalInst zeroCmp s4 = u := by
    simp [Program.evalInst,zeroCmp,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,u]
  have p64 := one ha r (by decide) (op := zeroCmp) rfl rfl rfl cpu []
    (Event.mk.injEq .. |>.mpr ⟨r.pc,r.sp,rfl,rfl⟩)
  have h65 : Ready e 65 u :=
    ⟨forward (s := s4.setPState _) r.pc,r.running,r.sp,r.fp,r.saved,r.stable⟩
  obtain ⟨t,ht,p65,x65,r65,m65⟩ := register ha h65 (by decide) (op := flag) rfl rfl rfl 9 (by decide)
    _ (flagStep _ s4) [] (Event.mk.injEq .. |>.mpr ⟨h65.pc,h65.sp,rfl,rfl⟩)
  refine ⟨t,ht,((((((p13.join p47).join w1).join w2).join w3).join w4).join p64).join p65,
    by rw [m65];exact h4.mem,(r65 _ (by decide) (by decide)).trans h4.out,?_⟩
  have root := h.original.root ha he.rootFit fun _ hq => .inr (.inr (.inr (.inr hq)))
  rw [x65,h4.acc]
  split
  · rename_i eq
    have z := foldZero.mp eq
    rw [h.val,root] at z
    rw [z,beq_self_eq_true];rfl
  · rename_i ne
    have z := mt foldZero.mpr ne
    rw [h.val,root] at z
    rw [beq_eq_false_iff_ne.mpr z];rfl

end Lantern.ARM64.MerkleBranch
