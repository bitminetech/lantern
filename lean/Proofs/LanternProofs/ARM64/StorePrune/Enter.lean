import LanternProofs.ARM64.StorePrune.Frame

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
theorem stackFit (ha : Admitted e m a) (_lo : frame e ≤ p) (hi : p+n ≤ frame e+96) : Fits p n := by
  have := frameFit ha
  unfold Fits at *;omega

theorem stacked (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → stack e.env z := by
  intro z hz
  apply inFrame ha
  unfold Within at *;omega

theorem frameSafe (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → ¬image e.env z :=
  fun z hz => (ha.entry.stackApart z (stacked ha lo hi z hz)).1

abbrev slot (e : Setup) (j : Nat) := frame e+0+8*j

def savedWord (e : Setup) : Nat → BitVec 64
  | 0 => get e.state 29
  | 1 => get e.state 30
  | 2 => get e.state 19
  | 3 => get e.state 20
  | 4 => get e.state 21
  | 5 => get e.state 22
  | 6 => get e.state 23
  | 7 => get e.state 24
  | 8 => get e.state 25
  | 9 => get e.state 26
  | 10 => get e.state 27
  | 11 => get e.state 28
  | _ => 0

structure Snapshot (e : Setup) (m b : Lantern.Reference.Memory) (lo hi : Nat) : Prop where
  before : Before (stack e.env) m b
  word : ∀ j, lo ≤ j → j < hi → u64At b (slot e j) = (savedWord e j).toNat

variable {b₀ b₁ : Lantern.Reference.Memory} {lo hi : Nat}

theorem slotFit (ha : Admitted e m a) (lt : j < 12) : Fits (slot e j) 8 :=
  stackFit ha (by unfold slot;omega) (by unfold slot;omega)

theorem Snapshot.keep (ha : Admitted e m a) (snap : Snapshot e m b₀ lo hi)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (_lt : i < 12)
    (hj : lo ≤ j) (hj' : j < hi) (ne : i ≠ j) (bound : hi ≤ 12) :
    u64At b₁ (slot e j) = (savedWord e j).toNat := by
  have keep := w.kept (slotFit ha (j := j) (by omega)) (by unfold Apart slot;omega)
  exact (sameRead keep).trans (snap.word j hj hj')

theorem Snapshot.add (ha : Admitted e m a) (snap : Snapshot e m b₀ 0 i)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (lt : i < 12) :
    Snapshot e m b₁ 0 (i+1) := by
  refine ⟨w.before snap.before (stacked ha (by unfold slot;omega) (by unfold slot;omega)),?_⟩
  intro j hj hj'
  by_cases same : i = j
  · subst j;exact w.value
  exact snap.keep ha w lt (by omega) (by omega) same (by omega)

def Secured (e : Setup) (s : State) :=
  ∀ j, j < 12 → u64At s.mem.read8 (slot e j) = (savedWord e j).toNat

theorem returnTop (ha : Admitted e m a) :
    e.state.sp = addr (frame e+96) := by
  have sz := limits ha
  rw [show frame e+96 = (e.state.sp).toNat by unfold frame top at *;omega,addr,BitVec.ofNat_toNat];rfl

theorem frameWrite (ha : Admitted e m a) (h : Ready e i s)
    (lo : frame e ≤ p) (hi : p+8 ≤ frame e+96) :
    s.mem.canWrite (addr p) 8 = true :=
  canWrite8_of_canWrite1 _ _ (fun _ hj => h.stable.write
    (ha.entry.stackPerm _ (stacked ha lo hi _ (Lantern.ARM64.ForkDataRoot.byteIn (stackFit ha lo hi) hj))).2)

theorem spAlign (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (15#64 : BitVec 64).toNat = 2^4-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,h];rfl

theorem inFrameAligned (ha : Admitted e m a) (sp : s.sp = addr (frame e)) : s.spAligned = true := by
  apply spAlign
  have fit := frameFit ha
  rw [sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : frame e < 2^64)]
  exact frameAligned ha

private theorem exec_stp_pre_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + off)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp off) = (s.sp + off, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]


def firstLog (e : Setup) : Event :=
  ⟨atPC e 0,addr (top e),wr (slot e 0) 8 ++ wr (slot e 1) 8,none⟩

theorem startFrame (ha : Admitted e m a) :
    ∃ t, Ready e 1 t ∧ Segment e e.state t [firstLog e] ∧
      Snapshot e m t.mem.read8 0 2 ∧ t.sp = addr (frame e) ∧
      ∀ k, get t k = get e.state k := by
  have h := Ready.initial ha
  have loc : e.state.sp + (-96#64) = addr (slot e 0) := by
    rw [returnTop ha,addr,BitVec.ofNat_add]
    change _ = BitVec.ofNat 64 (frame e)
    bv_omega
  have nxt : e.state.sp + (-96#64) + 8#64 = addr (slot e 1) := by
    rw [loc];exact (BitVec.ofNat_add ..).symm
  have op : inst e 0 = .stp .W64 (r 29) (r 30) (.PreIndex .sp (-96)) := by
    unfold inst;cases e.pr <;> rfl
  have ok := exec_stp_pre_29_30 e.env.prog.svc e.state (-96#64) (spAlign ha.entry.spAligned)
    (by rw [loc];exact frameWrite ha h (by unfold slot;omega) (by unfold slot;omega))
    (by rw [nxt];exact frameWrite ha h (by unfold slot;omega) (by unfold slot;omega))
  rw [nxt,loc] at ok
  let b := e.state.mem.write64 (addr (slot e 0)) (savedWord e 0)
  let c := b.write64 (addr (slot e 1)) (savedWord e 1)
  let t := ((e.state.setMem c).writeReg64 .sp (addr (frame e))).advancePC
  have f0 := slotFit (j := 0) ha (by decide)
  have f1 := slotFit (j := 1) ha (by decide)
  have w0 : Stored e.state.mem.read8 b.read8 (slot e 0) 8 (savedWord e 0).toNat :=
    ⟨readLE_write64 _ _ _ f0,read8_write64_outside _ _ f0 _⟩
  have w1 : Stored b.read8 c.read8 (slot e 1) 8 (savedWord e 1).toNat :=
    ⟨readLE_write64 _ _ _ f1,read8_write64_outside _ _ f1 _⟩
  have snap : Snapshot e m e.state.mem.read8 0 0 :=
    ⟨fun p _ => ha.entry.memory p,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have st0 := stableWrite h.stable f0 (frameSafe ha (by unfold slot;omega) (by unfold slot;omega)) (savedWord e 0)
  have st1 := stableWrite st0 f1 (frameSafe ha (by unfold slot;omega) (by unfold slot;omega)) (savedWord e 1)
  refine ⟨t,⟨forward (s := (e.state.setMem c).writeReg64 .sp (addr (frame e))) h.pc,h.running,st1⟩,
    one ha h (by decide) op rfl rfl (t := t) ok ?_,
    (snap.add ha w0 (by decide)).add ha w1 (by decide),rfl,fun _ => rfl⟩
  change Event.mk e.state.pc e.state.sp [⟨true,e.state.sp + (-96#64),8⟩,
    ⟨true,e.state.sp + (-96#64) + 8#64,8⟩] none = _
  rw [nxt,loc,h.pc]
  unfold firstLog top addr
  rw [BitVec.ofNat_toNat];rfl

abbrev storePair (x y : Nat) (reg : Reg) (off : BitVec 64) : Instr :=
  .stp .W64 (r x) (r y) (.Offset reg off)

theorem pairStoreStep (pg : Program) (s : State) (x y : Nat) (reg : Reg) (off : BitVec 64)
    (al : checkAddrSPAligned s (.Offset reg off) = true)
    (first : s.mem.canWrite (s.readReg64 reg + off) 8 = true)
    (second : s.mem.canWrite (s.readReg64 reg + off + 8#64) 8 = true) :
    pg.evalInst (storePair x y reg off) s =
      (s.setMem ((s.mem.write64 (s.readReg64 reg + off) (get s x)).write64
        (s.readReg64 reg + off + 8#64) (get s y))).advancePC := by
  have loc : evalAddrMode s (.Offset reg off) = (s.readReg64 reg + off,none) := rfl
  simp only [Program.evalInst,execInstWithSvc,execStp,al,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,loc,MemWidth.bytes,first,second,Bool.and_self,Memory.writeSized]

theorem storeBoth (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    (sp : s.sp = addr (frame e)) (x y : Nat) (reg : Reg) (off : Nat)
    (op : inst e i = storePair x y reg (addr off))
    (al : checkAddrSPAligned s (.Offset reg (addr off)) = true)
    (ptr : s.readReg64 reg + addr off = addr p)
    (lo : frame e ≤ p) (up : p+16 ≤ frame e+96)
    {l k : Nat} (lt : l < 2^64) (kt : k < 2^64)
    (xs : get s x = addr l) (ys : get s y = addr k) :
    ∃ (t : State) (b : Lantern.Reference.Memory), Ready e (i+1) t ∧
      Segment e s t [ev e i (wr p 8 ++ wr (p+8) 8)] ∧
      Stored s.mem.read8 b p 8 l ∧ Stored b t.mem.read8 (p+8) 8 k ∧
      (∀ j, get t j = get s j) ∧ t.sp = s.sp := by
  have next : s.readReg64 reg + addr off + 8#64 = addr (p+8) := by
    rw [ptr];exact (BitVec.ofNat_add ..).symm
  have cpu := pairStoreStep e.env.prog s x y reg (addr off) al
    (by rw [ptr];exact frameWrite ha h lo (by omega))
    (by rw [next];exact frameWrite ha h (by omega) (by omega))
  rw [next,ptr,xs,ys] at cpu
  have fit₁ : Fits p 8 := stackFit ha lo (by omega)
  have fit₂ : Fits (p+8) 8 := stackFit ha (by omega) (by omega)
  let b := s.mem.write64 (addr p) (addr l)
  let c := b.write64 (addr (p+8)) (addr k)
  have st := stableWrite h.stable fit₁ (frameSafe ha lo (by omega)) (addr l)
  have st' : Stable e.env c := stableWrite st fit₂ (frameSafe ha (by omega) (by omega)) (addr k)
  refine ⟨(s.setMem c).advancePC,b.read8,⟨forward (s := s.setMem c) h.pc,h.running,st'⟩,
    one ha h hi op rfl rfl cpu ?_,⟨(readLE_write64 s.mem _ (addr l) fit₁).trans
      (Nat.mod_eq_of_lt lt),read8_write64_outside _ _ fit₁ _⟩,
    ⟨(readLE_write64 b _ (addr k) fit₂).trans (Nat.mod_eq_of_lt kt),
      read8_write64_outside _ _ fit₂ _⟩,fun _ => rfl,rfl⟩
  change Event.mk s.pc s.sp [⟨true,s.readReg64 reg+addr off,8⟩,
    ⟨true,s.readReg64 reg+addr off+8#64,8⟩] none = _
  rw [h.pc,sp,next,ptr];rfl

theorem savePair (ha : Admitted e m a) (h : Ready e i s) (sp : s.sp = addr (frame e))
    (snap : Snapshot e m s.mem.read8 0 j) (lt : j+1 < 12)
    (hi : i < 127) (x y : Nat)
    (op : inst e i = storePair x y .sp (addr (8*j)))
    (hx : get s x = savedWord e j) (hy : get s y = savedWord e (j+1)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (wr (slot e j) 8 ++ wr (slot e j+8) 8)] ∧
      Snapshot e m t.mem.read8 0 (j+2) ∧ t.sp = addr (frame e) ∧ ∀ k, get t k = get s k := by
  have ptr : s.readReg64 .sp + addr (8*j) = addr (slot e j) := by
    change s.sp + _ = _
    rw [sp,← BitVec.ofNat_add];rfl
  have repr (j : Nat) : savedWord e j = addr (savedWord e j).toNat := by
    unfold addr;rw [BitVec.ofNat_toNat];rfl
  obtain ⟨t,b,ht,w,w₁,w₂,regs,same⟩ := storeBoth ha h hi sp x y .sp (8*j) op
    (inFrameAligned ha sp) ptr (by unfold slot;omega) (by unfold slot;omega)
    (savedWord e j).isLt (savedWord e (j+1)).isLt (hx.trans (repr _)) (hy.trans (repr _))
  rw [show slot e j+8 = slot e (j+1) by unfold slot;omega] at w₂
  exact ⟨t,ht,w,(snap.add ha w₁ (by omega)).add ha w₂ lt,same.trans sp,regs⟩

abbrev addStack (d : Nat) (n : BitVec 12) : Instr := .addSubImm .W64 .ADD (r d) .sp n false
theorem addStackStep (pg : Program) (s : State) (d : Nat) (n : BitVec 12) :
    pg.evalInst (addStack d n) s = (put s d (s.sp + n.setWidth 64)).advancePC := by
  simp [addStack,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res]

theorem exec1 (ha : Admitted e m a) (h : Ready e 1 s)
    (sp : s.sp = addr (frame e)) :
    ∃ t, Ready e (1+1) t ∧ Segment e s t [ev e 1] ∧
      get t 29 = s.sp + 0 ∧ (∀ k, k < 31 → k ≠ 29 → get t k = get s k) ∧
      t.mem = s.mem ∧ t.sp = s.sp := by
  exact register ha h (by decide) (op := addStack 29 0) (by unfold inst;cases e.pr <;> rfl)
    rfl rfl 29 (by decide) _ (addStackStep _ _ 29 0) [] (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

def saveLog (e : Setup) : List Event :=
  [firstLog e,
    ev e 1,
    ev e 2 (wr (slot e 2) 8 ++ wr (slot e 2+8) 8),
    ev e 3 (wr (slot e 4) 8 ++ wr (slot e 4+8) 8),
    ev e 4 (wr (slot e 6) 8 ++ wr (slot e 6+8) 8),
    ev e 5 (wr (slot e 8) 8 ++ wr (slot e 8+8) 8),
    ev e 6 (wr (slot e 10) 8 ++ wr (slot e 10+8) 8)]

theorem saveFrame (ha : Admitted e m a) :
    ∃ t, Ready e 7 t ∧
      Segment e e.state t (saveLog e) ∧
      Snapshot e m t.mem.read8 0 12 ∧ t.sp = addr (frame e) ∧
      ∀ k, k < 31 → k ≠ 29 → get t k = get e.state k := by
  obtain ⟨s1,h1,l1,b1,sp1,r1⟩ := startFrame ha
  obtain ⟨s2,h2,l2,_,r2,m2,p2⟩ := exec1 ha h1 sp1
  have sp2 := p2.trans sp1
  have b2 : Snapshot e m s2.mem.read8 0 2 := by rw [m2];exact b1
  have keep2 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r2 k hk ne).trans (r1 k)
  obtain ⟨s3,h3,l3,b3,sp3,r3⟩ :=
    savePair ha h2 sp2 b2 (by decide) (by decide) 19 20
      (by unfold inst;cases e.pr <;> rfl) (keep2 _ (by decide) (by decide)) (keep2 _ (by decide) (by decide))
  have keep3 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r3 k).trans (keep2 k hk ne)
  obtain ⟨s4,h4,l4,b4,sp4,r4⟩ :=
    savePair ha h3 sp3 b3 (by decide) (by decide) 21 22
      (by unfold inst;cases e.pr <;> rfl) (keep3 _ (by decide) (by decide)) (keep3 _ (by decide) (by decide))
  have keep4 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r4 k).trans (keep3 k hk ne)
  obtain ⟨s5,h5,l5,b5,sp5,r5⟩ :=
    savePair ha h4 sp4 b4 (by decide) (by decide) 23 24
      (by unfold inst;cases e.pr <;> rfl) (keep4 _ (by decide) (by decide)) (keep4 _ (by decide) (by decide))
  have keep5 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r5 k).trans (keep4 k hk ne)
  obtain ⟨s6,h6,l6,b6,sp6,r6⟩ :=
    savePair ha h5 sp5 b5 (by decide) (by decide) 25 26
      (by unfold inst;cases e.pr <;> rfl) (keep5 _ (by decide) (by decide)) (keep5 _ (by decide) (by decide))
  have keep6 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r6 k).trans (keep5 k hk ne)
  obtain ⟨s7,h7,l7,b7,sp7,r7⟩ :=
    savePair ha h6 sp6 b6 (by decide) (by decide) 27 28
      (by unfold inst;cases e.pr <;> rfl) (keep6 _ (by decide) (by decide)) (keep6 _ (by decide) (by decide))
  have keep7 (k : Nat) (hk : k < 31) (ne : k ≠ 29) := (r7 k).trans (keep6 k hk ne)
  exact ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),b7,sp7,keep7⟩

theorem rollback (ha : Admitted e m a) {after : Lantern.Reference.Memory}
    (h : Before (stack e.env) m after) : Unchanged m after a := by
  intro q hq
  apply h
  rcases hq with hs|hs
  · exact fun st => (ha.entry.stackApart q st).2.1 (.inl hs)
  · exact (ha.scratch q hs).1

end Lantern.Proofs.ARM64.StorePrune
