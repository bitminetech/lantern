import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.RestoreOps


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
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


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

def restoreLog (e : Setup) (bad : Bool) : List Event :=
  [rwEvent e (restorePC e bad 0) false (slot e 0) 8,
    rwEvent e (restorePC e bad 2) false (slot e 1) 8,
    rwEvent e (restorePC e bad 4) false (slot e 2) 8,
    rwEvent e (restorePC e bad 6) false (slot e 3) 8,
    rwEvent e (restorePC e bad 8) false (slot e 4) 8,
    rwEvent e (restorePC e bad 10) false (slot e 5) 8,
    rwEvent e (restorePC e bad 12) false (slot e 6) 8,
    rwEvent e (restorePC e bad 14) false (slot e 7) 8,
    rwEvent e (restorePC e bad 16) false (slot e 8) 8,
    rwEvent e (restorePC e bad 18) false (slot e 9) 8,
    rwEvent e (restorePC e bad 20) false (slot e 10) 8,
    quiet e (restorePC e bad 22)]

structure Restored (e : Setup) (t : CPU) : Prop where
  sp : t.reg 2 = e.cpu.reg 2
  k1 : t.reg 1 = e.cpu.reg 1
  k9 : t.reg 9 = e.cpu.reg 9
  k18 : t.reg 18 = e.cpu.reg 18
  k19 : t.reg 19 = e.cpu.reg 19
  k20 : t.reg 20 = e.cpu.reg 20
  k21 : t.reg 21 = e.cpu.reg 21
  k22 : t.reg 22 = e.cpu.reg 22
  k23 : t.reg 23 = e.cpu.reg 23
  k24 : t.reg 24 = e.cpu.reg 24
  k25 : t.reg 25 = e.cpu.reg 25
  k26 : t.reg 26 = e.cpu.reg 26
  k3 : t.reg 3 = e.cpu.reg 3
  k4 : t.reg 4 = e.cpu.reg 4
  k8 : t.reg 8 = e.cpu.reg 8
  k27 : t.reg 27 = e.cpu.reg 27

theorem restore (ha : Admitted e m a) (bad : Bool)
    (h0 : Ready e (restorePC e bad 0) u s) (sp0 : s.reg 2 = addr (frame e)) (sec0 : Secured e s)
    (k3 : s.reg 3 = e.cpu.reg 3)
    (k4 : s.reg 4 = e.cpu.reg 4)
    (k8 : s.reg 8 = e.cpu.reg 8)
    (k27 : s.reg 27 = e.cpu.reg 27)
    : ∃ v t, Ready e (restorePC e bad 24) v t ∧
      Segment e u s v t (restoreLog e bad) ∧
      t.mem = s.mem ∧ t.reg 10 = s.reg 10 ∧ Restored e t := by
  obtain ⟨u1,s1,h1,l1,r1⟩ :=
    restoreSlot ha h0 sp0 sec0 (j := 0) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 30 1 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode428 _ _ _ h0.board
          · cases e.pr <;> exact decode456 _ _ _ h0.board)
  have sp1 := (r1.other 2 (by decide)).trans sp0
  have m1 := r1.mem
  have sec1 : Secured e s1 := by unfold Secured;rw [m1];exact sec0
  obtain ⟨u2,s2,h2,l2,r2⟩ :=
    restoreSlot ha h1 sp1 sec1 (j := 1) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 31 9 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode430 _ _ _ h1.board
          · cases e.pr <;> exact decode458 _ _ _ h1.board)
  have sp2 := (r2.other 2 (by decide)).trans sp1
  have m2 := r2.mem
  have sec2 : Secured e s2 := by unfold Secured;rw [m2];exact sec1
  obtain ⟨u3,s3,h3,l3,r3⟩ :=
    restoreSlot ha h2 sp2 sec2 (j := 2) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 32 18 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode432 _ _ _ h2.board
          · cases e.pr <;> exact decode460 _ _ _ h2.board)
  have sp3 := (r3.other 2 (by decide)).trans sp2
  have m3 := r3.mem
  have sec3 : Secured e s3 := by unfold Secured;rw [m3];exact sec2
  obtain ⟨u4,s4,h4,l4,r4⟩ :=
    restoreSlot ha h3 sp3 sec3 (j := 3) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 33 19 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode434 _ _ _ h3.board
          · cases e.pr <;> exact decode462 _ _ _ h3.board)
  have sp4 := (r4.other 2 (by decide)).trans sp3
  have m4 := r4.mem
  have sec4 : Secured e s4 := by unfold Secured;rw [m4];exact sec3
  obtain ⟨u5,s5,h5,l5,r5⟩ :=
    restoreSlot ha h4 sp4 sec4 (j := 4) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 34 20 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode436 _ _ _ h4.board
          · cases e.pr <;> exact decode464 _ _ _ h4.board)
  have sp5 := (r5.other 2 (by decide)).trans sp4
  have m5 := r5.mem
  have sec5 : Secured e s5 := by unfold Secured;rw [m5];exact sec4
  obtain ⟨u6,s6,h6,l6,r6⟩ :=
    restoreSlot ha h5 sp5 sec5 (j := 5) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 35 21 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode438 _ _ _ h5.board
          · cases e.pr <;> exact decode466 _ _ _ h5.board)
  have sp6 := (r6.other 2 (by decide)).trans sp5
  have m6 := r6.mem
  have sec6 : Secured e s6 := by unfold Secured;rw [m6];exact sec5
  obtain ⟨u7,s7,h7,l7,r7⟩ :=
    restoreSlot ha h6 sp6 sec6 (j := 6) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 36 22 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode440 _ _ _ h6.board
          · cases e.pr <;> exact decode468 _ _ _ h6.board)
  have sp7 := (r7.other 2 (by decide)).trans sp6
  have m7 := r7.mem
  have sec7 : Secured e s7 := by unfold Secured;rw [m7];exact sec6
  obtain ⟨u8,s8,h8,l8,r8⟩ :=
    restoreSlot ha h7 sp7 sec7 (j := 7) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 37 23 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode442 _ _ _ h7.board
          · cases e.pr <;> exact decode470 _ _ _ h7.board)
  have sp8 := (r8.other 2 (by decide)).trans sp7
  have m8 := r8.mem
  have sec8 : Secured e s8 := by unfold Secured;rw [m8];exact sec7
  obtain ⟨u9,s9,h9,l9,r9⟩ :=
    restoreSlot ha h8 sp8 sec8 (j := 8) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 38 24 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode444 _ _ _ h8.board
          · cases e.pr <;> exact decode472 _ _ _ h8.board)
  have sp9 := (r9.other 2 (by decide)).trans sp8
  have m9 := r9.mem
  have sec9 : Secured e s9 := by unfold Secured;rw [m9];exact sec8
  obtain ⟨u10,s10,h10,l10,r10⟩ :=
    restoreSlot ha h9 sp9 sec9 (j := 9) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 39 25 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode446 _ _ _ h9.board
          · cases e.pr <;> exact decode474 _ _ _ h9.board)
  have sp10 := (r10.other 2 (by decide)).trans sp9
  have m10 := r10.mem
  have sec10 : Secured e s10 := by unfold Secured;rw [m10];exact sec9
  obtain ⟨u11,s11,h11,l11,r11⟩ :=
    restoreSlot ha h10 sp10 sec10 (j := 10) (by decide) (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) 40 26 (by decide) rfl
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode448 _ _ _ h10.board
          · cases e.pr <;> exact decode476 _ _ _ h10.board)
  have sp11 := (r11.other 2 (by decide)).trans sp10
  have m11 := r11.mem
  have sec11 : Secured e s11 := by unfold Secured;rw [m11];exact sec10
  have eq : cpuStep s11 i450 = cpuPut (cpuAdvance s11 2) 2 (e.cpu.reg 2) := by
    change cpuPut (cpuAdvance s11 2) 2 (s11.reg 2 + 336#64) = _
    rw [sp11,returnTop ha];exact congrArg (cpuPut _ _) (BitVec.ofNat_add ..).symm
  obtain ⟨u12,s12,h12,l12,r12⟩ :=
    write16 ha h11 (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide)
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> decide) i450
      (by unfold restorePC shortPC finalPos;cases bad <;> cases e.pr <;> simp (config := {decide := true}) only
        [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold restorePC shortPC finalPos;cases bad
          · cases e.pr <;> exact decode450 _ _ _ h11.board
          · cases e.pr <;> exact decode478 _ _ _ h11.board)
      (retire450 h11) rfl 2 (by decide) _ eq
      (y := quiet e (restorePC e bad 22)) (Event.mk.injEq .. |>.mpr ⟨h11.pc,sp11,rfl,rfl⟩)
  have sp12 := r12.value
  have m12 := r12.mem
  refine ⟨_,_,h12,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12),?_,?_,⟨sp12,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1]
  · rw [r12.other 10 (by decide),r11.other 10 (by decide),r10.other 10 (by decide),
      r9.other 10 (by decide),r8.other 10 (by decide),r7.other 10 (by decide),
      r6.other 10 (by decide),r5.other 10 (by decide),r4.other 10 (by decide),
      r3.other 10 (by decide),r2.other 10 (by decide),r1.other 10 (by decide)]
  · rw [r12.other 1 (by decide),r11.other 1 (by decide),r10.other 1 (by decide),
      r9.other 1 (by decide),r8.other 1 (by decide),r7.other 1 (by decide),
      r6.other 1 (by decide),r5.other 1 (by decide),r4.other 1 (by decide),
      r3.other 1 (by decide),r2.other 1 (by decide),r1.value];rfl
  · rw [r12.other 9 (by decide),r11.other 9 (by decide),r10.other 9 (by decide),
      r9.other 9 (by decide),r8.other 9 (by decide),r7.other 9 (by decide),
      r6.other 9 (by decide),r5.other 9 (by decide),r4.other 9 (by decide),
      r3.other 9 (by decide),r2.value];rfl
  · rw [r12.other 18 (by decide),r11.other 18 (by decide),r10.other 18 (by decide),
      r9.other 18 (by decide),r8.other 18 (by decide),r7.other 18 (by decide),
      r6.other 18 (by decide),r5.other 18 (by decide),r4.other 18 (by decide),
      r3.value];rfl
  · rw [r12.other 19 (by decide),r11.other 19 (by decide),r10.other 19 (by decide),
      r9.other 19 (by decide),r8.other 19 (by decide),r7.other 19 (by decide),
      r6.other 19 (by decide),r5.other 19 (by decide),r4.value];rfl
  · rw [r12.other 20 (by decide),r11.other 20 (by decide),r10.other 20 (by decide),
      r9.other 20 (by decide),r8.other 20 (by decide),r7.other 20 (by decide),
      r6.other 20 (by decide),r5.value];rfl
  · rw [r12.other 21 (by decide),r11.other 21 (by decide),r10.other 21 (by decide),
      r9.other 21 (by decide),r8.other 21 (by decide),r7.other 21 (by decide),
      r6.value];rfl
  · rw [r12.other 22 (by decide),r11.other 22 (by decide),r10.other 22 (by decide),
      r9.other 22 (by decide),r8.other 22 (by decide),r7.value];rfl
  · rw [r12.other 23 (by decide),r11.other 23 (by decide),r10.other 23 (by decide),
      r9.other 23 (by decide),r8.value];rfl
  · rw [r12.other 24 (by decide),r11.other 24 (by decide),r10.other 24 (by decide),
      r9.value];rfl
  · rw [r12.other 25 (by decide),r11.other 25 (by decide),r10.value];rfl
  · rw [r12.other 26 (by decide),r11.value];rfl
  · rw [r12.other 3 (by decide),r11.other 3 (by decide),r10.other 3 (by decide),
      r9.other 3 (by decide),r8.other 3 (by decide),r7.other 3 (by decide),
      r6.other 3 (by decide),r5.other 3 (by decide),r4.other 3 (by decide),
      r3.other 3 (by decide),r2.other 3 (by decide),r1.other 3 (by decide),
      k3]
  · rw [r12.other 4 (by decide),r11.other 4 (by decide),r10.other 4 (by decide),
      r9.other 4 (by decide),r8.other 4 (by decide),r7.other 4 (by decide),
      r6.other 4 (by decide),r5.other 4 (by decide),r4.other 4 (by decide),
      r3.other 4 (by decide),r2.other 4 (by decide),r1.other 4 (by decide),
      k4]
  · rw [r12.other 8 (by decide),r11.other 8 (by decide),r10.other 8 (by decide),
      r9.other 8 (by decide),r8.other 8 (by decide),r7.other 8 (by decide),
      r6.other 8 (by decide),r5.other 8 (by decide),r4.other 8 (by decide),
      r3.other 8 (by decide),r2.other 8 (by decide),r1.other 8 (by decide),
      k8]
  · rw [r12.other 27 (by decide),r11.other 27 (by decide),r10.other 27 (by decide),
      r9.other 27 (by decide),r8.other 27 (by decide),r7.other 27 (by decide),
      r6.other 27 (by decide),r5.other 27 (by decide),r4.other 27 (by decide),
      r3.other 27 (by decide),r2.other 27 (by decide),r1.other 27 (by decide),
      k27]

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
