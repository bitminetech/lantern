import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.SaveOps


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
    saveSlot ha h1 sp1 b1 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 30 1 rfl (keep1 1 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode2 _ _ _ h1.board)
  have sp2 := (r2 2).trans sp1
  have keep2 (k : Reg) (ne : k ≠ 2) := (r2 k).trans (keep1 k ne)
  obtain ⟨v3,s3,h3,l3,b3,r3⟩ :=
    saveSlot ha h2 sp2 b2 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 31 9 rfl (keep2 9 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode4 _ _ _ h2.board)
  have sp3 := (r3 2).trans sp2
  have keep3 (k : Reg) (ne : k ≠ 2) := (r3 k).trans (keep2 k ne)
  obtain ⟨v4,s4,h4,l4,b4,r4⟩ :=
    saveSlot ha h3 sp3 b3 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 32 18 rfl (keep3 18 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode6 _ _ _ h3.board)
  have sp4 := (r4 2).trans sp3
  have keep4 (k : Reg) (ne : k ≠ 2) := (r4 k).trans (keep3 k ne)
  obtain ⟨v5,s5,h5,l5,b5,r5⟩ :=
    saveSlot ha h4 sp4 b4 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 33 19 rfl (keep4 19 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode8 _ _ _ h4.board)
  have sp5 := (r5 2).trans sp4
  have keep5 (k : Reg) (ne : k ≠ 2) := (r5 k).trans (keep4 k ne)
  obtain ⟨v6,s6,h6,l6,b6,r6⟩ :=
    saveSlot ha h5 sp5 b5 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 34 20 rfl (keep5 20 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode10 _ _ _ h5.board)
  have sp6 := (r6 2).trans sp5
  have keep6 (k : Reg) (ne : k ≠ 2) := (r6 k).trans (keep5 k ne)
  obtain ⟨v7,s7,h7,l7,b7,r7⟩ :=
    saveSlot ha h6 sp6 b6 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 35 21 rfl (keep6 21 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode12 _ _ _ h6.board)
  have sp7 := (r7 2).trans sp6
  have keep7 (k : Reg) (ne : k ≠ 2) := (r7 k).trans (keep6 k ne)
  obtain ⟨v8,s8,h8,l8,b8,r8⟩ :=
    saveSlot ha h7 sp7 b7 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 36 22 rfl (keep7 22 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode14 _ _ _ h7.board)
  have sp8 := (r8 2).trans sp7
  have keep8 (k : Reg) (ne : k ≠ 2) := (r8 k).trans (keep7 k ne)
  obtain ⟨v9,s9,h9,l9,b9,r9⟩ :=
    saveSlot ha h8 sp8 b8 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 37 23 rfl (keep8 23 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode16 _ _ _ h8.board)
  have sp9 := (r9 2).trans sp8
  have keep9 (k : Reg) (ne : k ≠ 2) := (r9 k).trans (keep8 k ne)
  obtain ⟨v10,s10,h10,l10,b10,r10⟩ :=
    saveSlot ha h9 sp9 b9 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 38 24 rfl (keep9 24 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode18 _ _ _ h9.board)
  have sp10 := (r10 2).trans sp9
  have keep10 (k : Reg) (ne : k ≠ 2) := (r10 k).trans (keep9 k ne)
  obtain ⟨v11,s11,h11,l11,b11,r11⟩ :=
    saveSlot ha h10 sp10 b10 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 39 25 rfl (keep10 25 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode20 _ _ _ h10.board)
  have sp11 := (r11 2).trans sp10
  have keep11 (k : Reg) (ne : k ≠ 2) := (r11 k).trans (keep10 k ne)
  obtain ⟨v12,s12,h12,l12,b12,r12⟩ :=
    saveSlot ha h11 sp11 b11 (by decide) (by decide) (by cases e.pr <;> decide)
      (by cases e.pr <;> decide) 40 26 rfl (keep11 26 (by decide))
      (by cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (decode22 _ _ _ h11.board)
  have sp12 := (r12 2).trans sp11
  have keep12 (k : Reg) (ne : k ≠ 2) := (r12 k).trans (keep11 k ne)
  exact ⟨_, _,h12,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12),b12,sp12,keep12⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
