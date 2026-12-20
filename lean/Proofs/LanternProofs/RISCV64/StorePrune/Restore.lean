import LanternProofs.RISCV64.StorePrune.Enter
import LanternProofs.RISCV64.StorePrune.Decode12
import LanternProofs.RISCV64.StorePrune.Decode13
import LanternProofs.RISCV64.StorePrune.Decode14
import LanternProofs.RISCV64.StorePrune.Decode15
import LanternProofs.RISCV64.StorePrune.Decode16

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


inductive Exit where
  | success
  | unknown
  | short

abbrev restorePC (exit : Exit) (k : Nat) :=
  (match exit with | .success => 368 | .unknown => 398 | .short => 426) + k

def restoreLog (e : Setup) (path : Exit) : List Event :=
  [rwEvent e (restorePC path 0) false (slot e 0) 8,
    rwEvent e (restorePC path 2) false (slot e 1) 8,
    rwEvent e (restorePC path 4) false (slot e 2) 8,
    rwEvent e (restorePC path 6) false (slot e 3) 8,
    rwEvent e (restorePC path 8) false (slot e 4) 8,
    rwEvent e (restorePC path 10) false (slot e 5) 8,
    rwEvent e (restorePC path 12) false (slot e 6) 8,
    rwEvent e (restorePC path 14) false (slot e 7) 8,
    rwEvent e (restorePC path 16) false (slot e 8) 8,
    rwEvent e (restorePC path 18) false (slot e 9) 8,
    rwEvent e (restorePC path 20) false (slot e 10) 8,
    quiet e (restorePC path 22)]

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

theorem restore (ha : Admitted e m a) (path : Exit)
    (h0 : Ready e (restorePC path 0) u s) (sp0 : s.reg 2 = addr (frame e)) (sec0 : Secured e s)
    (k3 : s.reg 3 = e.cpu.reg 3)
    (k4 : s.reg 4 = e.cpu.reg 4)
    (k8 : s.reg 8 = e.cpu.reg 8)
    (k27 : s.reg 27 = e.cpu.reg 27)
    : ∃ v t, Ready e (restorePC path 24) v t ∧
      Segment e u s v t (restoreLog e path) ∧
      t.mem = s.mem ∧ t.reg 10 = s.reg 10 ∧ Restored e t := by
  obtain ⟨u1,s1,h1,l1,r1⟩ :=
    restoreSlot ha h0 sp0 sec0 (j := 0) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 0 1 (by decide) rfl
      (by cases path
          · exact width368 e.pr
          · exact width398 e.pr
          · exact width426 e.pr
      )
      (by cases path
          · exact decode368 _ _ h0.board
          · exact decode398 _ _ h0.board
          · exact decode426 _ _ h0.board
      )
  have sp1 := (r1.other 2 (by decide)).trans sp0
  have m1 := r1.mem
  have sec1 : Secured e s1 := by unfold Secured;rw [m1];exact sec0
  obtain ⟨u2,s2,h2,l2,r2⟩ :=
    restoreSlot ha h1 sp1 sec1 (j := 1) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 1 9 (by decide) rfl
      (by cases path
          · exact width370 e.pr
          · exact width400 e.pr
          · exact width428 e.pr
      )
      (by cases path
          · exact decode370 _ _ h1.board
          · exact decode400 _ _ h1.board
          · exact decode428 _ _ h1.board
      )
  have sp2 := (r2.other 2 (by decide)).trans sp1
  have m2 := r2.mem
  have sec2 : Secured e s2 := by unfold Secured;rw [m2];exact sec1
  obtain ⟨u3,s3,h3,l3,r3⟩ :=
    restoreSlot ha h2 sp2 sec2 (j := 2) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 2 18 (by decide) rfl
      (by cases path
          · exact width372 e.pr
          · exact width402 e.pr
          · exact width430 e.pr
      )
      (by cases path
          · exact decode372 _ _ h2.board
          · exact decode402 _ _ h2.board
          · exact decode430 _ _ h2.board
      )
  have sp3 := (r3.other 2 (by decide)).trans sp2
  have m3 := r3.mem
  have sec3 : Secured e s3 := by unfold Secured;rw [m3];exact sec2
  obtain ⟨u4,s4,h4,l4,r4⟩ :=
    restoreSlot ha h3 sp3 sec3 (j := 3) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 3 19 (by decide) rfl
      (by cases path
          · exact width374 e.pr
          · exact width404 e.pr
          · exact width432 e.pr
      )
      (by cases path
          · exact decode374 _ _ h3.board
          · exact decode404 _ _ h3.board
          · exact decode432 _ _ h3.board
      )
  have sp4 := (r4.other 2 (by decide)).trans sp3
  have m4 := r4.mem
  have sec4 : Secured e s4 := by unfold Secured;rw [m4];exact sec3
  obtain ⟨u5,s5,h5,l5,r5⟩ :=
    restoreSlot ha h4 sp4 sec4 (j := 4) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 4 20 (by decide) rfl
      (by cases path
          · exact width376 e.pr
          · exact width406 e.pr
          · exact width434 e.pr
      )
      (by cases path
          · exact decode376 _ _ h4.board
          · exact decode406 _ _ h4.board
          · exact decode434 _ _ h4.board
      )
  have sp5 := (r5.other 2 (by decide)).trans sp4
  have m5 := r5.mem
  have sec5 : Secured e s5 := by unfold Secured;rw [m5];exact sec4
  obtain ⟨u6,s6,h6,l6,r6⟩ :=
    restoreSlot ha h5 sp5 sec5 (j := 5) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 5 21 (by decide) rfl
      (by cases path
          · exact width378 e.pr
          · exact width408 e.pr
          · exact width436 e.pr
      )
      (by cases path
          · exact decode378 _ _ h5.board
          · exact decode408 _ _ h5.board
          · exact decode436 _ _ h5.board
      )
  have sp6 := (r6.other 2 (by decide)).trans sp5
  have m6 := r6.mem
  have sec6 : Secured e s6 := by unfold Secured;rw [m6];exact sec5
  obtain ⟨u7,s7,h7,l7,r7⟩ :=
    restoreSlot ha h6 sp6 sec6 (j := 6) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 6 22 (by decide) rfl
      (by cases path
          · exact width380 e.pr
          · exact width410 e.pr
          · exact width438 e.pr
      )
      (by cases path
          · exact decode380 _ _ h6.board
          · exact decode410 _ _ h6.board
          · exact decode438 _ _ h6.board
      )
  have sp7 := (r7.other 2 (by decide)).trans sp6
  have m7 := r7.mem
  have sec7 : Secured e s7 := by unfold Secured;rw [m7];exact sec6
  obtain ⟨u8,s8,h8,l8,r8⟩ :=
    restoreSlot ha h7 sp7 sec7 (j := 7) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 7 23 (by decide) rfl
      (by cases path
          · exact width382 e.pr
          · exact width412 e.pr
          · exact width440 e.pr
      )
      (by cases path
          · exact decode382 _ _ h7.board
          · exact decode412 _ _ h7.board
          · exact decode440 _ _ h7.board
      )
  have sp8 := (r8.other 2 (by decide)).trans sp7
  have m8 := r8.mem
  have sec8 : Secured e s8 := by unfold Secured;rw [m8];exact sec7
  obtain ⟨u9,s9,h9,l9,r9⟩ :=
    restoreSlot ha h8 sp8 sec8 (j := 8) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 8 24 (by decide) rfl
      (by cases path
          · exact width384 e.pr
          · exact width414 e.pr
          · exact width442 e.pr
      )
      (by cases path
          · exact decode384 _ _ h8.board
          · exact decode414 _ _ h8.board
          · exact decode442 _ _ h8.board
      )
  have sp9 := (r9.other 2 (by decide)).trans sp8
  have m9 := r9.mem
  have sec9 : Secured e s9 := by unfold Secured;rw [m9];exact sec8
  obtain ⟨u10,s10,h10,l10,r10⟩ :=
    restoreSlot ha h9 sp9 sec9 (j := 9) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 9 25 (by decide) rfl
      (by cases path
          · exact width386 e.pr
          · exact width416 e.pr
          · exact width444 e.pr
      )
      (by cases path
          · exact decode386 _ _ h9.board
          · exact decode416 _ _ h9.board
          · exact decode444 _ _ h9.board
      )
  have sp10 := (r10.other 2 (by decide)).trans sp9
  have m10 := r10.mem
  have sec10 : Secured e s10 := by unfold Secured;rw [m10];exact sec9
  obtain ⟨u11,s11,h11,l11,r11⟩ :=
    restoreSlot ha h10 sp10 sec10 (j := 10) (by decide) (by cases path <;> decide)
      (by cases path <;> decide) (by cases path <;> decide) 10 26 (by decide) rfl
      (by cases path
          · exact width388 e.pr
          · exact width418 e.pr
          · exact width446 e.pr
      )
      (by cases path
          · exact decode388 _ _ h10.board
          · exact decode418 _ _ h10.board
          · exact decode446 _ _ h10.board
      )
  have sp11 := (r11.other 2 (by decide)).trans sp10
  have m11 := r11.mem
  have eq : cpuStep s11 releaseSP = cpuPut (cpuAdvance s11 2) 2 (e.cpu.reg 2) := by
    change cpuPut (cpuAdvance s11 2) 2 (s11.reg 2 + 96#64) = _
    rw [sp11,returnTop ha];exact congrArg (cpuPut _ _) (BitVec.ofNat_add ..).symm
  obtain ⟨u12,s12,h12,l12,r12⟩ :=
    write16 ha h11 (by cases path <;> decide) (by cases path <;> decide)
      (by cases path <;> decide) releaseSP
      (by cases path
          · exact width390 e.pr
          · exact width420 e.pr
          · exact width448 e.pr)
      (by cases path
          · exact decode390 _ _ h11.board
          · exact decode420 _ _ h11.board
          · exact decode448 _ _ h11.board)
      (retireRelease h11) rfl 2 (by decide) _ eq
      (y := quiet e (restorePC path 22)) (Event.mk.injEq .. |>.mpr ⟨h11.pc,sp11,rfl,rfl⟩)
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
def returnEvent (e : Setup) (path : Exit) : Event :=
  ⟨start e + addr (restorePC path 24),e.cpu.reg 2,[],none⟩

theorem finish (ha : Admitted e m a) (path : Exit)
    (h : Ready e (restorePC path 24) u s) (keep : Restored e s) :
    ∃ f : Final, Walk u s f.sail f.cpu [returnEvent e path] ∧
      Returned e.env f ∧ f.cpu.mem = s.mem ∧ f.cpu.reg 10 = s.reg 10 := by
  have even : (s.reg 1).toNat % 2 = 0 := by rw [keep.k1];exact ha.entry.raEven
  have rt : Retired u s 2 returnInst := lantern_store_size.retireReturn _ _ h.agree h.board even
  obtain ⟨fin,ret,_,ag,_⟩ := rt
  have dec : Dec16 e.pr u (restorePC path 24) returnInst := by
    cases path
    · exact decode392 _ _ h.board
    · exact decode422 _ _ h.board
    · exact decode450 _ _ h.board
  have wide : isRVC (half e.pr (restorePC path 24)) = true := by
    cases path
    · exact width392 e.pr
    · exact width422 e.pr
    · exact width450 e.pr
  have step := step16 h.agree h.board h.code _ (by cases path <;> decide)
    (by cases path <;> decide) h.pc (by cases path <;> decide) _ wide dec ret
  have run : Walk u s fin (cpuStep s returnInst) [returnEvent e path] := by
    have obs : record s returnInst = returnEvent e path :=
      Event.mk.injEq .. |>.mpr ⟨h.pc,keep.sp,rfl,rfl⟩
    rw [← obs]
    exact .last step rfl ag
  refine ⟨⟨fin,cpuStep s returnInst⟩,run,⟨(lantern_store_size.evenMask _ even).trans keep.k1,?_⟩,rfl,rfl⟩
  intro j hj
  simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keep.sp
  · exact keep.k3
  · exact keep.k4
  · exact keep.k8
  · exact keep.k9
  · exact keep.k18
  · exact keep.k19
  · exact keep.k20
  · exact keep.k21
  · exact keep.k22
  · exact keep.k23
  · exact keep.k24
  · exact keep.k25
  · exact keep.k26
  · exact keep.k27

end Lantern.Proofs.RISCV64.StorePrune
