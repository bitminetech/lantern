import LanternProofs.ARM64.StorePrune.Gate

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

abbrev pair (x y b : Nat) (off : BitVec 64) : Instr :=
  .ldp .W64 false (r x) (r y) (.Offset (r b) off)
theorem pairStep (p : Program) (s : State) (x y b : Nat) (off : BitVec 64)
    (ha : s.mem.canRead (get s b + off) 8 = true)
    (hb : s.mem.canRead (get s b + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (r x) (r y) (.Offset (r b) off)) s =
      (put (put s x (s.mem.read64 (get s b + off)))
        y (s.mem.read64 (get s b + off + 8#64))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 b)) + off) 8 = true at ha
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 b)) + off + 8#64) 8 = true at hb
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, argReg, put, ha, hb];rfl



theorem readPair (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    (sp : s.sp = addr (frame e)) (x y b off : Nat) (xs : x < 31) (ys : y < 31) (ne : x ≠ y)
    (ins : inst e i = pair x y b (addr off)) (loc : get s b + addr off = addr p)
    (lo : Read a p) (up : Read a (p+8)) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i (rd p 8 ++ rd (p+8) 8)] ∧
      get t x = addr (u64At s.mem.read8 p) ∧ get t y = addr (u64At s.mem.read8 (p+8)) ∧
      (∀ k, k < 31 → k ≠ x → k ≠ y → get t k = get s k) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have more : get s b + addr off + 8#64 = addr (p+8) := by rw [loc];exact (BitVec.ofNat_add ..).symm
  have act := pairStep e.env.prog s x y b (addr off) (by rw [loc];exact inRead ha h lo.fit lo.inside)
    (by rw [more];exact inRead ha h up.fit up.inside)
  rw [more,loc,wordRead,wordRead] at act
  have distinct (k l : Nat) (hk : k < 31) (hl : l < 31) (hne : k ≠ l) :
      BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l := by
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  refine ⟨_,⟨forward (s := put (put s x _) y _) h.pc,h.running,h.stable⟩,
    one ha h hi ins rfl rfl act ?_,?_,?_,?_,rfl,rfl⟩
  · change Event.mk s.pc s.sp [⟨false,get s b+addr off,8⟩,⟨false,get s b+addr off+8#64,8⟩] none = _
    rw [h.pc,sp,more,loc];rfl
  · rw [getNext,getPutOther _ _ _ _ (distinct x y xs ys ne),getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · rw [getNext,getPutSame]
    intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega
  · intro k hk dx dy
    rw [getNext,getPutOther _ _ _ _ (distinct k y hk ys dy),getPutOther _ _ _ _ (distinct k x hk xs dx)]


theorem op17 (ha : Admitted e m a) (h : At e 17 s) :
    ∃ t, At e 18 t ∧ Segment e s t [ev e 17] ∧
      get t 9 = get s 9 &&& 0xfffffffffffffff8 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=.logicalImm .W64 .AND (r 9) (r 9) 0xfffffffffffffff8) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 9 &&& 0xfffffffffffffff8) (by rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op18 (ha : Admitted e m a) (h : At e 18 s) :
    ∃ t, At e 19 t ∧ Segment e s t [ev e 18] ∧
      get t 9 = get s 9 - get s 10 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=regOp .SUB (r 9) (r 9) (r 10)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 9 - get s 10) (subRegStep _ _ 9 9 10) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op19 (ha : Admitted e m a) (h : At e 19 s) :
    ∃ t, At e 20 t ∧ Segment e s t [ev e 19] ∧
      get t 20 = get s 1 + get s 9 ∧ (∀ g, g < 31 → g ≠ 20 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=regOp .ADD (r 20) (r 1) (r 9)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 20 (by decide)
    (get s 1 + get s 9) (addRegStep _ _ 20 1 9) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op21 (ha : Admitted e m a) (h : At e 21 s) :
    ∃ t, At e 22 t ∧ Segment e s t [ev e 21] ∧
      get t 23 = get s 19 + get s 23 ∧ (∀ g, g < 31 → g ≠ 23 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=regOp .ADD (r 23) (r 19) (r 23)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 23 (by decide)
    (get s 19 + get s 23) (addRegStep _ _ 23 19 23) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op20 (ha : Admitted e m a) (h : At e 20 s) (r : Read a p)
    (loc : get s 19 + addr 264 = addr p) :
    ∃ t, At e 21 t ∧ Segment e s t [ev e 20 (rd p 8)] ∧
      get t 23 = addr (u64At s.mem.read8 p) ∧ (∀ g, g < 31 → g ≠ 23 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := readAt ha h.ready (by decide) 23 19 264
    (by decide) (by unfold inst;cases e.pr <;> rfl) h.sp (inRead ha h.ready r.fit r.inside) loc _ rfl
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op22 (ha : Admitted e m a) (h : At e 22 s) :
    ∃ t, At e 23 t ∧ Segment e s t [ev e 22] ∧
      get t 26 = (if e.pr = .mainnet then 576 else 328) ∧ (∀ g, g < 31 → g ≠ 26 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=movZ 26 (if e.pr = .mainnet then 576 else 328)) (by unfold inst;cases e.pr <;> rfl) rfl rfl 26 (by decide)
    ((if e.pr = .mainnet then 576 else 328)) (by cases e.pr <;> rfl) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op23 (ha : Admitted e m a) (h : At e 23 s) :
    ∃ t, At e 24 t ∧ Segment e s t [ev e 23] ∧
      get t 9 = get s 19 + 72 ∧ (∀ g, g < 31 → g ≠ 9 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=immOp .ADD 9 19 72) (by unfold inst;cases e.pr <;> rfl) rfl rfl 9 (by decide)
    (get s 19 + 72) (by simp [immOp,Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

theorem op26 (ha : Admitted e m a) (h : At e 26 s) :
    ∃ t, At e 27 t ∧ Segment e s t [ev e 26] ∧
      get t 22 = get s 21 ∧ (∀ g, g < 31 → g ≠ 22 → get t g = get s g) ∧ t.mem = s.mem := by
  obtain ⟨t,rdy,w,x,regs,mem,sp⟩ := register ha h.ready (by decide)
    (op:=mv 22 21) (by unfold inst;cases e.pr <;> rfl) rfl rfl 22 (by decide)
    (get s 21) (mvStep _ _ 22 21) [] (Event.mk.injEq .. |>.mpr ⟨h.ready.pc,h.sp,rfl,rfl⟩)
  exact ⟨t,h.change rdy mem sp (regs 18 (by decide) (by decide)),w,x,regs,mem⟩

end Lantern.Proofs.ARM64.StorePrune
