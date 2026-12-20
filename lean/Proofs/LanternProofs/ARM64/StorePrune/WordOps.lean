import LanternProofs.ARM64.StorePrune.Payload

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
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


open Lantern.Proofs.ARM64.lantern_app_store_slot
  (movZStep addRegStep subRegStep cmpStep subC subZ addOneStep subOneStep)


abbrev postLd : Instr := .ldr .W64 .X64 false (r 17) (.PostIndex (r 15) 8)
abbrev postSt : Instr := .str .X64 (r 17) (.PostIndex (r 16) 8)

theorem op82 (ha : Admitted e m a) (h : At e 82 s) (rp : Read a p)
    (src : get s 15 = addr p) :
    ∃ t, At e 83 t ∧ Segment e s t [ev e 82 (rd p 8)] ∧
      get t 15 = get s 15 + 8 ∧ get t 17 = addr (u64At s.mem.read8 p) ∧
      (∀ g, BitVec.ofNat 5 g ≠ 15#5 → BitVec.ofNat 5 g ≠ 17#5 → get t g = get s g) ∧ t.mem = s.mem := by
  let u := put (put s 15 (get s 15 + 8)) 17 (addr (u64At s.mem.read8 p))
  have act : e.env.prog.evalInst postLd s = u.advancePC := by
    have can := inRead ha h.ready rp.fit rp.inside
    have hs : s.readReg64 (r 15) = addr p := src
    have sp : checkAddrSPAligned s (.PostIndex (r 15) 8) = true := rfl
    dsimp only [Program.evalInst,execInstWithSvc,postLd,execLdr,evalAddrMode]
    simp only [sp,Bool.not_true,Bool.false_eq_true,↓reduceIte,hs,can,MemWidth.bytes]
    unfold u;rw [src,← wordRead];rfl
  have op : inst e 82 = postLd := by unfold inst;cases e.pr <;> rfl
  have ready : Ready e 83 u.advancePC := ⟨forward (s:=u) h.ready.pc,h.ready.running,h.ready.stable⟩
  have reg (g : Nat) (h1 : BitVec.ofNat 5 g ≠ 15#5) (h2 : BitVec.ofNat 5 g ≠ 17#5) :
      get u.advancePC g = get s g := by
    unfold u;rw [getNext,getPutOther _ _ _ _ h2,getPutOther _ _ _ _ h1]
  refine ⟨_,h.change ready rfl rfl (reg 18 (by decide) (by decide)),
    one ha h.ready (by decide) op rfl rfl act (Event.mk.injEq .. |>.mpr
      ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) src,rfl⟩),?_,?_,reg,rfl⟩
  · unfold u;rw [getNext,getPutOther _ _ _ _ (by decide),getPutSame _ _ _ (by decide)]
  · unfold u;rw [getNext,getPutSame _ _ _ (by decide)]

theorem op83 (ha : Admitted e m a) (h : At e 83 s) (wp : Write a p)
    (dst : get s 16 = addr p) (lt : k < 2^64) (val : get s 17 = addr k) :
    ∃ t, At e 84 t ∧ Segment e s t [ev e 83 (wr p 8)] ∧
      get t 16 = get s 16 + 8 ∧ (∀ g, BitVec.ofNat 5 g ≠ 16#5 → get t g = get s g) ∧
      Stored (bytes s) (bytes t) p 8 k := by
  let b := s.mem.write64 (addr p) (addr k)
  let u := put (s.setMem b) 16 (get s 16 + 8)
  have act : e.env.prog.evalInst postSt s = u.advancePC := by
    have can := canStore ha h wp
    have hs : s.readReg64 (r 16) = addr p := dst
    have hv : s.readReg64 (r 17) = addr k := val
    have sp : checkAddrSPAligned s (.PostIndex (r 16) 8) = true := rfl
    dsimp only [Program.evalInst,execInstWithSvc,postSt,execStr,evalAddrMode,Arm64.Memory.writeSized]
    simp only [sp,Bool.not_true,Bool.false_eq_true,↓reduceIte,hs,hv,can,MemWidth.bytes]
    unfold u;rw [dst]
  have w : Stored s.mem.read8 b.read8 p 8 k :=
    ⟨(readLE_write64 s.mem _ (addr k) wp.fit).trans (Nat.mod_eq_of_lt lt),
      read8_write64_outside s.mem p wp.fit (addr k)⟩
  have op : inst e 83 = postSt := by unfold inst;cases e.pr <;> rfl
  have stable := stableWrite h.ready.stable wp.fit (fun _ hz => ha.entry.dataApart _ (wp.valid _ hz)) (addr k)
  have ready : Ready e 84 u.advancePC := ⟨forward (s:=u) h.ready.pc,h.ready.running,stable⟩
  have reg (g : Nat) (h1 : BitVec.ofNat 5 g ≠ 16#5) : get u.advancePC g = get s g := by
    unfold u;rw [getNext,getPutOther _ _ _ _ h1];rfl
  refine ⟨_,⟨ready,h.sp,fun _ hj => keepFrame ha h wp w hj,(reg 18 (by decide)).trans h.k18⟩,
    one ha h.ready (by decide) op rfl rfl act (Event.mk.injEq .. |>.mpr
      ⟨h.ready.pc,h.sp,congrArg (fun q => [DataAccess.mk true q 8]) dst,rfl⟩),?_,reg,w⟩
  unfold u;rw [getNext,getPutSame _ _ _ (by decide)]

theorem op84 (ha : Admitted e m a) (h : At e 84 s)
    (flag : Prop) [Decidable flag] (test : get s 14 ≠ 1 ↔ flag) :
    ∃ t, At e (if flag then 82 else 86) t ∧ Segment e s t [ev e 84,ev e 85] ∧
      get t 14 = get s 14 - 1 ∧ (∀ g, BitVec.ofNat 5 g ≠ 14#5 → get t g = get s g) ∧
      t.mem = s.mem := by
  let u := (put s 14 (get s 14 - 1)).setPState (AddWithCarry64 (get s 14) (~~~1) true).2
  have op : inst e 84 = immOp .SUBS 14 14 1 := by unfold inst;cases e.pr <;> rfl
  have pre := one ha h.ready (by decide) op rfl rfl (t:=u.advancePC) (subOneStep _ _ _)
    (x:=ev e 84) (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  have ready : Ready e 85 u.advancePC := ⟨forward (s:=u) h.ready.pc,h.ready.running,h.ready.stable⟩
  have test' : ConditionHolds .NE u.advancePC.pstate = true ↔ flag := by
    apply Iff.trans _ test
    change (!(AddWithCarry64 (get s 14) (~~~1) true).2.z) = true ↔ _
    rw [subZ];simp [BitVec.sub_eq_iff_eq_add]
  obtain ⟨t,rt,w,mt,st,g⟩ := takeBranch ha ready (by decide) h.sp .NE (-12) (j:=82)
    (by unfold atPC;rw [BitVec.add_assoc];rfl) (by unfold inst;cases e.pr <;> rfl) flag test'
  have reg (k : Nat) (hk : BitVec.ofNat 5 k ≠ 14#5) : get t k = get s k :=
    (g k).trans (getPutOther s k 14 _ hk)
  exact ⟨t,h.change rt mt st (reg 18 (by decide)),pre.join w,
    (g 14).trans (getPutSame s 14 _ (by decide)),reg,mt⟩

end Lantern.Proofs.ARM64.StorePrune
