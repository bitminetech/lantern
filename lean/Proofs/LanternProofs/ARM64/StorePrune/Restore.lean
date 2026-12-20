import LanternProofs.ARM64.StorePrune.Enter
import LanternProofs.ARM64.ChurnUpdate.Steps

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}

set_option linter.unusedSimpArgs false

inductive Exit where
  | success
  | unknown
  | short

abbrev restorePC (path : Exit) (k : Nat) :=
  (match path with | .success => 104 | .unknown => 112 | .short => 120) + k

theorem stackRead (ha : Admitted e m a) (h : Ready e i s)
    (lo : frame e ≤ p) (hi : p + 8 ≤ frame e + 96) :
    s.mem.canRead (addr p) 8 = true := by
  have ft := frameFit ha
  have f : Fits p 8 := by unfold Fits at *;omega
  apply canRead8_of_canRead1 _ _
  intro k hk
  have w := Lantern.ARM64.ForkDataRoot.byteIn f hk
  exact h.stable.read (ha.entry.stackPerm _ (inFrame ha (by unfold Within addr at *;omega))).1

theorem wordRead (s : State) (p : Nat) :
    s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (ComputeForkVersion.u64At_lt _ _)]

def pairLoad (x y : Nat) (off : BitVec 64) :=
  Instr.ldp .W64 false (r x) (r y) (.Offset .sp off)

theorem slotValue (s : State) (sec : Secured e s) (hj : j < 12) :
    s.mem.read64 (addr (slot e j)) = savedWord e j := by
  rw [wordRead,sec _ hj,addr,BitVec.ofNat_toNat];rfl

theorem restorePair (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    (sp : s.sp = addr (frame e)) (sec : Secured e s) (lt : j+1 < 12)
    (x y : Nat) (xs : x < 31) (ys : y < 31) (ne : x ≠ y)
    (ins : inst e i = pairLoad x y (addr (8*j))) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd (slot e j) 8 ++ rd (slot e (j+1)) 8)] ∧
      get t x = savedWord e j ∧ get t y = savedWord e (j+1) ∧
      (∀ k, k < 31 → k ≠ x → k ≠ y → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have loc : s.sp + addr (8*j) = addr (slot e j) := by rw [sp,← BitVec.ofNat_add];rfl
  have more : s.sp + addr (8*j) + 8#64 = addr (slot e (j+1)) := by
    rw [loc,show slot e (j+1) = slot e j+8 by unfold slot;omega];exact (BitVec.ofNat_add ..).symm
  have ra := stackRead (p := slot e j) ha h (by unfold slot;omega) (by unfold slot;omega)
  have rb := stackRead (p := slot e (j+1)) ha h (by unfold slot;omega) (by unfold slot;omega)
  have act : e.env.prog.evalInst (pairLoad x y (addr (8*j))) s =
      (put (put s x (savedWord e j)) y (savedWord e (j+1))).advancePC := by
    have al := inFrameAligned ha sp
    have next := more
    rw [loc] at next
    simp [Program.evalInst,pairLoad,execInstWithSvc,execLdp,checkAddrSPAligned,checkRegSPAligned,
      evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,argReg,put,
      al,State.readReg64,next,loc,ra,rb,slotValue s sec lt,slotValue s sec (by omega : j < 12)]
  have distinct (k l : Nat) (hk : k < 31) (hl : l < 31) (hne : k ≠ l) :
      BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l := by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  refine ⟨_,⟨forward (s := put (put s x _) y _) h.pc,h.running,h.stable⟩,
    one ha h hi ins rfl rfl act ?_,?_,?_,?_,rfl,rfl⟩
  · change Event.mk s.pc s.sp [⟨false,s.sp+addr (8*j),8⟩,⟨false,s.sp+addr (8*j)+8#64,8⟩] none = _
    rw [h.pc,more,loc,sp];rfl
  · rw [getNext,getPutOther _ _ _ _ (distinct x y xs ys ne),getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · rw [getNext,getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · intro k hk dx dy
    rw [getNext,getPutOther _ _ _ _ (distinct k y hk ys dy),getPutOther _ _ _ _ (distinct k x hk xs dx)]
theorem lastPair (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    (sp : s.sp = addr (frame e)) (sec : Secured e s)
    (ins : inst e i = .ldp .W64 false (r 29) (r 30) (.PostIndex .sp 96)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd (slot e 0) 8 ++ rd (slot e 1) 8)] ∧
      get t 29 = savedWord e 0 ∧ get t 30 = savedWord e 1 ∧
      (∀ k, k < 31 → k ≠ 29 → k ≠ 30 → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = e.state.sp := by
  have loc : s.sp+8#64 = addr (slot e 1) := by rw [sp];exact (BitVec.ofNat_add _ _).symm
  have top : s.sp+96#64 = e.state.sp := by rw [sp,returnTop ha];exact (BitVec.ofNat_add _ _).symm
  let u := put (put s 29 (savedWord e 0)) 30 (savedWord e 1)
  let t := (u.writeReg64 .sp e.state.sp).advancePC
  have cpu : e.env.prog.evalInst (.ldp .W64 false (r 29) (r 30) (.PostIndex .sp 96)) s = t := by
    have z := ChurnUpdate.exec_ldp_post_29_30 (evalSvc e.env.prog.svc) s 96#64 (inFrameAligned ha sp)
      (by rw [sp]; exact stackRead ha h le_rfl (by omega))
      (by rw [loc]; exact stackRead ha h (by unfold slot;omega) (by unfold slot;omega))
    have p0 : s.sp = addr (slot e 0) := sp
    rw [loc,top,p0,slotValue s sec (by decide : 0 < 12),slotValue s sec (by decide : 1 < 12)] at z
    exact z
  refine ⟨t,⟨forward (s := u.writeReg64 .sp e.state.sp) h.pc,h.running,h.stable⟩,
    one ha h hi ins rfl rfl cpu ?_,rfl,rfl,?_,rfl,rfl⟩
  · change Event.mk s.pc s.sp [⟨false,s.sp,8⟩,⟨false,s.sp+8#64,8⟩] none = _
    rw [loc,sp,h.pc];rfl
  · intro k hk nx ny
    change get u k = _
    have diff (l : Nat) (hl : l = 29 ∨ l = 30) :
        BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l := by
      intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
    unfold u
    rw [getPutOther _ _ _ _ (diff 30 (Or.inr rfl)),getPutOther _ _ _ _ (diff 29 (Or.inl rfl))]

def restoreLog (e : Setup) (path : Exit) : List Event :=
  [ev e (restorePC path 0) (rd (slot e 10) 8 ++ rd (slot e 11) 8),
    ev e (restorePC path 1) (rd (slot e 8) 8 ++ rd (slot e 9) 8),
    ev e (restorePC path 2) (rd (slot e 6) 8 ++ rd (slot e 7) 8),
    ev e (restorePC path 3) (rd (slot e 4) 8 ++ rd (slot e 5) 8),
    ev e (restorePC path 4) (rd (slot e 2) 8 ++ rd (slot e 3) 8),
    ev e (restorePC path 5) (rd (slot e 0) 8 ++ rd (slot e 1) 8)]

structure Restored (e : Setup) (t : State) : Prop where
  sp : t.sp = e.state.sp
  k29 : get t 29 = get e.state 29
  k30 : get t 30 = get e.state 30
  k19 : get t 19 = get e.state 19
  k20 : get t 20 = get e.state 20
  k21 : get t 21 = get e.state 21
  k22 : get t 22 = get e.state 22
  k23 : get t 23 = get e.state 23
  k24 : get t 24 = get e.state 24
  k25 : get t 25 = get e.state 25
  k26 : get t 26 = get e.state 26
  k27 : get t 27 = get e.state 27
  k28 : get t 28 = get e.state 28
  k18 : get t 18 = get e.state 18

theorem restore (ha : Admitted e m a) (path : Exit)
    (h0 : Ready e (restorePC path 0) s) (sp0 : s.sp = addr (frame e)) (sec0 : Secured e s)
    (k18 : get s 18 = get e.state 18)
    : ∃ t, Ready e (restorePC path 6) t ∧
      Segment e s t (restoreLog e path) ∧
      t.mem = s.mem ∧ get t 0 = get s 0 ∧ Restored e t := by
  obtain ⟨s1,h1,l1,x1,y1,r1,m1,p1⟩ :=
    restorePair ha h0 (by unfold restorePC;cases path <;> decide) sp0 sec0 (j := 10) (by decide) 27 28 (by decide) (by decide) (by decide)
      (by unfold inst;unfold restorePC;cases path <;> cases e.pr <;> rfl)
  have sp1 := p1.trans sp0
  have sec1 : Secured e s1 := by unfold Secured;rw [m1];exact sec0
  obtain ⟨s2,h2,l2,x2,y2,r2,m2,p2⟩ :=
    restorePair ha h1 (by unfold restorePC;cases path <;> decide) sp1 sec1 (j := 8) (by decide) 25 26 (by decide) (by decide) (by decide)
      (by unfold inst;unfold restorePC;cases path <;> cases e.pr <;> rfl)
  have sp2 := p2.trans sp1
  have sec2 : Secured e s2 := by unfold Secured;rw [m2];exact sec1
  obtain ⟨s3,h3,l3,x3,y3,r3,m3,p3⟩ :=
    restorePair ha h2 (by unfold restorePC;cases path <;> decide) sp2 sec2 (j := 6) (by decide) 23 24 (by decide) (by decide) (by decide)
      (by unfold inst;unfold restorePC;cases path <;> cases e.pr <;> rfl)
  have sp3 := p3.trans sp2
  have sec3 : Secured e s3 := by unfold Secured;rw [m3];exact sec2
  obtain ⟨s4,h4,l4,x4,y4,r4,m4,p4⟩ :=
    restorePair ha h3 (by unfold restorePC;cases path <;> decide) sp3 sec3 (j := 4) (by decide) 21 22 (by decide) (by decide) (by decide)
      (by unfold inst;unfold restorePC;cases path <;> cases e.pr <;> rfl)
  have sp4 := p4.trans sp3
  have sec4 : Secured e s4 := by unfold Secured;rw [m4];exact sec3
  obtain ⟨s5,h5,l5,x5,y5,r5,m5,p5⟩ :=
    restorePair ha h4 (by unfold restorePC;cases path <;> decide) sp4 sec4 (j := 2) (by decide) 19 20 (by decide) (by decide) (by decide)
      (by unfold inst;unfold restorePC;cases path <;> cases e.pr <;> rfl)
  have sp5 := p5.trans sp4
  have sec5 : Secured e s5 := by unfold Secured;rw [m5];exact sec4
  obtain ⟨s6,h6,l6,x6,y6,r6,m6,p6⟩ :=
    lastPair ha h5 (by unfold restorePC;cases path <;> decide) sp5 sec5
      (by unfold inst;unfold restorePC;cases path <;> cases e.pr <;> rfl)
  have sp6 := p6
  refine ⟨_,h6,(((((l1.join l2).join l3).join l4).join l5).join l6),?_,?_,⟨sp6,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [m6,m5,m4,m3,m2,m1]
  · rw [r6 0 (by decide) (by decide) (by decide),r5 0 (by decide) (by decide) (by decide),r4 0 (by decide) (by decide) (by decide),
      r3 0 (by decide) (by decide) (by decide),r2 0 (by decide) (by decide) (by decide),r1 0 (by decide) (by decide) (by decide)]
  · rw [x6];rfl
  · rw [y6];rfl
  · rw [r6 19 (by decide) (by decide) (by decide),x5];rfl
  · rw [r6 20 (by decide) (by decide) (by decide),y5];rfl
  · rw [r6 21 (by decide) (by decide) (by decide),r5 21 (by decide) (by decide) (by decide),x4];rfl
  · rw [r6 22 (by decide) (by decide) (by decide),r5 22 (by decide) (by decide) (by decide),y4];rfl
  · rw [r6 23 (by decide) (by decide) (by decide),r5 23 (by decide) (by decide) (by decide),r4 23 (by decide) (by decide) (by decide),
      x3];rfl
  · rw [r6 24 (by decide) (by decide) (by decide),r5 24 (by decide) (by decide) (by decide),r4 24 (by decide) (by decide) (by decide),
      y3];rfl
  · rw [r6 25 (by decide) (by decide) (by decide),r5 25 (by decide) (by decide) (by decide),r4 25 (by decide) (by decide) (by decide),
      r3 25 (by decide) (by decide) (by decide),x2];rfl
  · rw [r6 26 (by decide) (by decide) (by decide),r5 26 (by decide) (by decide) (by decide),r4 26 (by decide) (by decide) (by decide),
      r3 26 (by decide) (by decide) (by decide),y2];rfl
  · rw [r6 27 (by decide) (by decide) (by decide),r5 27 (by decide) (by decide) (by decide),r4 27 (by decide) (by decide) (by decide),
      r3 27 (by decide) (by decide) (by decide),r2 27 (by decide) (by decide) (by decide),x1];rfl
  · rw [r6 28 (by decide) (by decide) (by decide),r5 28 (by decide) (by decide) (by decide),r4 28 (by decide) (by decide) (by decide),
      r3 28 (by decide) (by decide) (by decide),r2 28 (by decide) (by decide) (by decide),y1];rfl
  · rw [r6 18 (by decide) (by decide) (by decide),r5 18 (by decide) (by decide) (by decide),r4 18 (by decide) (by decide) (by decide),
      r3 18 (by decide) (by decide) (by decide),r2 18 (by decide) (by decide) (by decide),r1 18 (by decide) (by decide) (by decide),
      k18]
open Lantern.Proofs.ARM64.lantern_app_store_slot (retStep)
def returnEvent (e : Setup) (path : Exit) : Event :=
  ⟨atPC e (restorePC path 6),e.state.sp,[],none⟩

theorem finish (ha : Admitted e m a) (path : Exit)
    (h : Ready e (restorePC path 6) s) (r : Restored e s) :
    ∃ f, DWalk e.env.prog e.env.mkEvent 0 s f [returnEvent e path] ∧
      Returned e.env f ∧ f.mem = s.mem ∧ get f 0 = get s 0 := by
  have hi : restorePC path 6 < 127 := by
    unfold restorePC;cases path <;> decide
  have op : inst e (restorePC path 6) = retInst := by
    unfold inst restorePC;cases path <;> cases e.pr <;> rfl
  have hf := (fetch ha h hi).trans (congrArg some op)
  have run : DWalk e.env.prog e.env.mkEvent 0 s (s.setPC (get s 30)) [returnEvent e path] := by
    have evr : e.env.mkEvent retInst s = returnEvent e path :=
      Event.mk.injEq .. |>.mpr ⟨h.pc,r.sp,rfl,rfl⟩
    rw [← evr,← retStep e.env.prog s]
    exact .last h.running hf rfl h.running
  refine ⟨_,run,⟨r.k30,r.sp,?_,r.k18⟩,rfl,rfl⟩
  intro k lo hi'
  change get s k = get e.state k
  interval_cases k
  · exact r.k19
  · exact r.k20
  · exact r.k21
  · exact r.k22
  · exact r.k23
  · exact r.k24
  · exact r.k25
  · exact r.k26
  · exact r.k27
  · exact r.k28
  · exact r.k29

end Lantern.Proofs.ARM64.StorePrune
