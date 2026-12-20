import LanternProofs.RISCV64.StorePrune.Stack
import LanternProofs.RISCV64.StorePrune.Decode0
import LanternProofs.RISCV64.StorePrune.Decode1

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}

open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored)
open StateCopySize (advanceAt)
def entryEvent (e : Setup) : Event := ⟨start e,addr (top e),[],none⟩

theorem allocate (ha : Admitted e m a) :
    ∃ v t, Ready e 2 v t ∧ Segment e e.sail e.cpu v t [entryEvent e] ∧
      Snapshot e m t.mem 0 0 ∧ t.reg 2 = addr (frame e) ∧ ∀ k, k ≠ 2 → t.reg k = e.cpu.reg k := by
  have h := Ready.initial ha
  have pc : e.cpu.pc = start e := by rw [h.pc];simp [addr]
  have sp : e.cpu.reg 2 = addr (top e) := by unfold top addr;rw [BitVec.ofNat_toNat];rfl
  have act : cpuStep e.cpu i0 = cpuPut (cpuAdvance e.cpu 2) 2 (addr (frame e)) := by
    change cpuPut (cpuAdvance e.cpu 2) 2 (e.cpu.reg 2 + (58#6 +++ 0#4).signExtend 64) = _
    rw [returnTop ha,addr,addr,BitVec.ofNat_add]
    apply congrArg (cpuPut _ _)
    rw [show (58#6 +++ 0#4).signExtend 64 = -96#64 by decide];bv_omega
  obtain ⟨v,t,ht,l,r⟩ := write16 ha h (by decide) (by decide) (by decide)
    i0 (width0 e.pr) (decode0 _ _ h.board) (retire0 h) rfl 2 (by decide) _ act
    (y := entryEvent e) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨_,_,ht,l,⟨?_,fun j _ hj => False.elim (Nat.not_lt_zero j hj)⟩,r.value,r.other⟩
  rw [r.mem];exact fun p _ => ha.entry.memory p

theorem saveSlot (ha : Admitted e m a) (h : Ready e i u s) (sp : s.reg 2 = addr (frame e))
    (snap : Snapshot e m s.mem 0 j) (lt : j < 11)
    (even : i % 2 = 0) (lim : i+2 ≤ 452) (room : i+4 ≤ 452 ∨ i%4 = 2)
    (imm : BitVec 6) (g : Reg) (off : (imm +++ 0#3).zeroExtend 64 = addr (0+8*j))
    (val : s.reg g = savedWord e j)
    (wide : isRVC (half e.pr i) = true)
    (dec : Dec16 e.pr u i (.Make_instruction_C (.C_SDSP (imm,.Regidx g)))) :
    ∃ v t, Ready e (i+2) v t ∧ Segment e u s v t [rwEvent e i true (slot e j) 8] ∧
      Snapshot e m t.mem 0 (j+1) ∧ ∀ k, t.reg k = s.reg k := by
  have fit := slotFit ha lt
  have ptr : s.reg 2 + (imm +++ 0#3).zeroExtend 64 = addr (slot e j) := by
    rw [sp,off,← BitVec.ofNat_add];unfold slot addr;rw [Nat.add_assoc]
  obtain ⟨win,al,_⟩ := span fit (framePerm ha (by unfold slot;omega) (by unfold slot;omega))
    (by decide) (by have := frameAligned ha;unfold slot;omega) ptr
  let b := store64Mem s.mem (addr (slot e j)) (s.reg g)
  have w : Stored s.mem b (slot e j) 8 (savedWord e j).toNat :=
    ⟨(u64At_store64Mem _ _ _ fit).trans (congrArg BitVec.toNat val),store64Mem_outside _ _ _ fit⟩
  have eq : cpuStep s (.Make_instruction_C (.C_SDSP (imm,.Regidx g))) =
      {cpuAdvance s 2 with mem := b} := by
    change {cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2 + (imm +++ 0#3).zeroExtend 64) (s.reg g)} = _
    rw [ptr]
  obtain ⟨v,l,z⟩ := execute16 ha h even lim room _ wide dec (retire_sdsp h imm g win al) rfl eq
    (storeCode ha h w (frameSafe ha (by unfold slot;omega) (by unfold slot;omega))) _
    (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩)
  exact ⟨_,_,⟨l,advanceAt h.pc 2⟩,z,snap.add ha w lt,fun _ => rfl⟩

open ForkDataRoot (Put)
theorem restoreSlot (ha : Admitted e m a) (h : Ready e i u s) (sp : s.reg 2 = addr (frame e))
    (sec : Secured e s) (lt : j < 11)
    (even : i%2 = 0) (lim : i+2 ≤ 452) (room : i+4 ≤ 452 ∨ i%4 = 2)
    (imm : BitVec 6) (g : Reg) (ng : g ≠ 0) (off : (imm +++ 0#3).zeroExtend 64 = addr (0+8*j))
    (wide : isRVC (half e.pr i) = true)
    (dec : Dec16 e.pr u i (.Make_instruction_C (.C_LDSP (imm,.Regidx g)))) :
    ∃ v t, Ready e (i+2) v t ∧ Segment e u s v t [rwEvent e i false (slot e j) 8] ∧
      Put s t g (savedWord e j) := by
  have fit := slotFit ha lt
  have ptr : s.reg 2 + (imm +++ 0#3).zeroExtend 64 = addr (slot e j) := by
    rw [sp,off,← BitVec.ofNat_add];unfold slot addr;rw [Nat.add_assoc]
  obtain ⟨win,al,perm⟩ := span fit (framePerm ha (by unfold slot;omega) (by unfold slot;omega))
    (by decide) (by have := frameAligned ha;unfold slot;omega) ptr
  apply write16 ha h even lim room _ wide dec (retire_ldsp h imm g perm win al) rfl g ng _ _
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  · change cpuPut (cpuAdvance s 2) g (read64Mem s.mem (s.reg 2 + (imm +++ 0#3).zeroExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit,sec j lt,BitVec.ofNat_toNat];rfl
def saveLog (e : Setup) : List Event :=
  [entryEvent e,
    rwEvent e 2 true (slot e 0) 8,
    rwEvent e 4 true (slot e 1) 8,
    rwEvent e 6 true (slot e 2) 8,
    rwEvent e 8 true (slot e 3) 8,
    rwEvent e 10 true (slot e 4) 8,
    rwEvent e 12 true (slot e 5) 8,
    rwEvent e 14 true (slot e 6) 8,
    rwEvent e 16 true (slot e 7) 8,
    rwEvent e 18 true (slot e 8) 8,
    rwEvent e 20 true (slot e 9) 8,
    rwEvent e 22 true (slot e 10) 8]

theorem saveFrame (ha : Admitted e m a) :
    ∃ v t, Ready e 24 v t ∧
      Segment e e.sail e.cpu v t (saveLog e) ∧
      Snapshot e m t.mem 0 11 ∧ t.reg 2 = addr (frame e) ∧
      ∀ k, k ≠ 2 → t.reg k = e.cpu.reg k := by
  obtain ⟨v1,s1,h1,l1,b1,sp1,keep1⟩ := allocate ha
  obtain ⟨v2,s2,h2,l2,b2,r2⟩ :=
    saveSlot ha h1 sp1 b1 (by decide) (by decide) (by decide)
      (by decide) 0 1 rfl (keep1 1 (by decide))
      (width2 e.pr) (decode2 _ _ h1.board)
  have sp2 := (r2 2).trans sp1
  have keep2 (k : Reg) (ne : k ≠ 2) := (r2 k).trans (keep1 k ne)
  obtain ⟨v3,s3,h3,l3,b3,r3⟩ :=
    saveSlot ha h2 sp2 b2 (by decide) (by decide) (by decide)
      (by decide) 1 9 rfl (keep2 9 (by decide))
      (width4 e.pr) (decode4 _ _ h2.board)
  have sp3 := (r3 2).trans sp2
  have keep3 (k : Reg) (ne : k ≠ 2) := (r3 k).trans (keep2 k ne)
  obtain ⟨v4,s4,h4,l4,b4,r4⟩ :=
    saveSlot ha h3 sp3 b3 (by decide) (by decide) (by decide)
      (by decide) 2 18 rfl (keep3 18 (by decide))
      (width6 e.pr) (decode6 _ _ h3.board)
  have sp4 := (r4 2).trans sp3
  have keep4 (k : Reg) (ne : k ≠ 2) := (r4 k).trans (keep3 k ne)
  obtain ⟨v5,s5,h5,l5,b5,r5⟩ :=
    saveSlot ha h4 sp4 b4 (by decide) (by decide) (by decide)
      (by decide) 3 19 rfl (keep4 19 (by decide))
      (width8 e.pr) (decode8 _ _ h4.board)
  have sp5 := (r5 2).trans sp4
  have keep5 (k : Reg) (ne : k ≠ 2) := (r5 k).trans (keep4 k ne)
  obtain ⟨v6,s6,h6,l6,b6,r6⟩ :=
    saveSlot ha h5 sp5 b5 (by decide) (by decide) (by decide)
      (by decide) 4 20 rfl (keep5 20 (by decide))
      (width10 e.pr) (decode10 _ _ h5.board)
  have sp6 := (r6 2).trans sp5
  have keep6 (k : Reg) (ne : k ≠ 2) := (r6 k).trans (keep5 k ne)
  obtain ⟨v7,s7,h7,l7,b7,r7⟩ :=
    saveSlot ha h6 sp6 b6 (by decide) (by decide) (by decide)
      (by decide) 5 21 rfl (keep6 21 (by decide))
      (width12 e.pr) (decode12 _ _ h6.board)
  have sp7 := (r7 2).trans sp6
  have keep7 (k : Reg) (ne : k ≠ 2) := (r7 k).trans (keep6 k ne)
  obtain ⟨v8,s8,h8,l8,b8,r8⟩ :=
    saveSlot ha h7 sp7 b7 (by decide) (by decide) (by decide)
      (by decide) 6 22 rfl (keep7 22 (by decide))
      (width14 e.pr) (decode14 _ _ h7.board)
  have sp8 := (r8 2).trans sp7
  have keep8 (k : Reg) (ne : k ≠ 2) := (r8 k).trans (keep7 k ne)
  obtain ⟨v9,s9,h9,l9,b9,r9⟩ :=
    saveSlot ha h8 sp8 b8 (by decide) (by decide) (by decide)
      (by decide) 7 23 rfl (keep8 23 (by decide))
      (width16 e.pr) (decode16 _ _ h8.board)
  have sp9 := (r9 2).trans sp8
  have keep9 (k : Reg) (ne : k ≠ 2) := (r9 k).trans (keep8 k ne)
  obtain ⟨v10,s10,h10,l10,b10,r10⟩ :=
    saveSlot ha h9 sp9 b9 (by decide) (by decide) (by decide)
      (by decide) 8 24 rfl (keep9 24 (by decide))
      (width18 e.pr) (decode18 _ _ h9.board)
  have sp10 := (r10 2).trans sp9
  have keep10 (k : Reg) (ne : k ≠ 2) := (r10 k).trans (keep9 k ne)
  obtain ⟨v11,s11,h11,l11,b11,r11⟩ :=
    saveSlot ha h10 sp10 b10 (by decide) (by decide) (by decide)
      (by decide) 9 25 rfl (keep10 25 (by decide))
      (width20 e.pr) (decode20 _ _ h10.board)
  have sp11 := (r11 2).trans sp10
  have keep11 (k : Reg) (ne : k ≠ 2) := (r11 k).trans (keep10 k ne)
  obtain ⟨v12,s12,h12,l12,b12,r12⟩ :=
    saveSlot ha h11 sp11 b11 (by decide) (by decide) (by decide)
      (by decide) 10 26 rfl (keep11 26 (by decide))
      (width22 e.pr) (decode22 _ _ h11.board)
  have sp12 := (r12 2).trans sp11
  have keep12 (k : Reg) (ne : k ≠ 2) := (r12 k).trans (keep11 k ne)
  exact ⟨_, _,h12,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12),b12,sp12,keep12⟩

theorem rollback (ha : Admitted e m a) {b : Lantern.Reference.Memory}
    (h : Before (stack e.env) m b) : Unchanged m b a := by
  intro q hq
  apply h
  rcases hq with hs|hs
  · exact fun st => (ha.entry.stackApart q st).2.1 (.inl hs)
  · exact ha.scratch q hs

end Lantern.Proofs.RISCV64.StorePrune
