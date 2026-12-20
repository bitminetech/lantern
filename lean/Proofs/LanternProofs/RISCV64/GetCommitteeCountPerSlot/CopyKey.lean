import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Copy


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
set_option maxHeartbeats 10000000

abbrev copyPC (e : Setup) := if e.pr = .mainnet then 148 else 146

def copyLog (e : Setup) :=
  [rwEvent e (copyPC e+0) false (srcAt e 0) 8,rwEvent e (copyPC e+4) true (dstAt e 3) 8,
    rwEvent e (copyPC e+8) false (srcAt e 1) 8,rwEvent e (copyPC e+12) true (dstAt e 4) 8,
    rwEvent e (copyPC e+16) false (srcAt e 2) 8,rwEvent e (copyPC e+20) true (dstAt e 5) 8,
    rwEvent e (copyPC e+24) false (srcAt e 3) 8,rwEvent e (copyPC e+28) true (dstAt e 6) 8,
    rwEvent e (copyPC e+32) false (srcAt e 4) 8,rwEvent e (copyPC e+36) true (dstAt e 7) 8,
    rwEvent e (copyPC e+40) false (srcAt e 5) 8,rwEvent e (copyPC e+44) true (dstAt e 8) 8,
    rwEvent e (copyPC e+48) false (srcAt e 6) 8,rwEvent e (copyPC e+52) true (dstAt e 9) 8,
    rwEvent e (copyPC e+56) false (srcAt e 7) 8,rwEvent e (copyPC e+60) true (dstAt e 10) 8,
    rwEvent e (copyPC e+64) false (srcAt e 8) 8,rwEvent e (copyPC e+68) true (dstAt e 11) 8,
    rwEvent e (copyPC e+72) false (srcAt e 9) 8,rwEvent e (copyPC e+76) true (dstAt e 12) 8,
    rwEvent e (copyPC e+80) false (srcAt e 10) 8,rwEvent e (copyPC e+84) true (dstAt e 13) 8,
    rwEvent e (copyPC e+88) false (srcAt e 11) 8,rwEvent e (copyPC e+92) true (dstAt e 14) 8]

theorem copyKey (ha : Admitted e m a) (hc : Cache m a)
    {b₀ : Lantern.Reference.Memory} {u0 : SailMachine} {s0 : CPU}
    (h0 : Ready e (copyPC e) u0 s0) (d0 : Filling e m a b₀ s0.mem 3)
    (sp0 : s0.reg 2 = addr (frame e)) (src0 : s0.reg 12 = addr (area e))
    (dst0 : s0.reg 5 = addr (area e+96)) :
    ∃ v t, Ready e (copyPC e+96) v t ∧ Segment e u0 s0 v t (copyLog e) ∧
      Filling e m a b₀ t.mem 15 ∧ ∀ k, k ≠ 6 → t.reg k = s0.reg k := by
  obtain ⟨u1,s1,h1,l1,d1,r1⟩ := copyStep (j := 0) ha hc h0 d0 (by decide)
    sp0 src0 dst0 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode148 _ _ _ h0.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode152 _ _ _ hw)
  have sp1 := (r1 2 (by decide)).trans sp0
  have src1 := (r1 12 (by decide)).trans src0
  have dst1 := (r1 5 (by decide)).trans dst0
  obtain ⟨u2,s2,h2,l2,d2,r2⟩ := copyStep (j := 1) ha hc h1 d1 (by decide)
    sp1 src1 dst1 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode156 _ _ _ h1.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode160 _ _ _ hw)
  have sp2 := (r2 2 (by decide)).trans sp1
  have src2 := (r2 12 (by decide)).trans src1
  have dst2 := (r2 5 (by decide)).trans dst1
  obtain ⟨u3,s3,h3,l3,d3,r3⟩ := copyStep (j := 2) ha hc h2 d2 (by decide)
    sp2 src2 dst2 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode164 _ _ _ h2.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode168 _ _ _ hw)
  have sp3 := (r3 2 (by decide)).trans sp2
  have src3 := (r3 12 (by decide)).trans src2
  have dst3 := (r3 5 (by decide)).trans dst2
  obtain ⟨u4,s4,h4,l4,d4,r4⟩ := copyStep (j := 3) ha hc h3 d3 (by decide)
    sp3 src3 dst3 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode172 _ _ _ h3.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode176 _ _ _ hw)
  have sp4 := (r4 2 (by decide)).trans sp3
  have src4 := (r4 12 (by decide)).trans src3
  have dst4 := (r4 5 (by decide)).trans dst3
  obtain ⟨u5,s5,h5,l5,d5,r5⟩ := copyStep (j := 4) ha hc h4 d4 (by decide)
    sp4 src4 dst4 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode180 _ _ _ h4.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode184 _ _ _ hw)
  have sp5 := (r5 2 (by decide)).trans sp4
  have src5 := (r5 12 (by decide)).trans src4
  have dst5 := (r5 5 (by decide)).trans dst4
  obtain ⟨u6,s6,h6,l6,d6,r6⟩ := copyStep (j := 5) ha hc h5 d5 (by decide)
    sp5 src5 dst5 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode188 _ _ _ h5.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode192 _ _ _ hw)
  have sp6 := (r6 2 (by decide)).trans sp5
  have src6 := (r6 12 (by decide)).trans src5
  have dst6 := (r6 5 (by decide)).trans dst5
  obtain ⟨u7,s7,h7,l7,d7,r7⟩ := copyStep (j := 6) ha hc h6 d6 (by decide)
    sp6 src6 dst6 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode196 _ _ _ h6.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode200 _ _ _ hw)
  have sp7 := (r7 2 (by decide)).trans sp6
  have src7 := (r7 12 (by decide)).trans src6
  have dst7 := (r7 5 (by decide)).trans dst6
  obtain ⟨u8,s8,h8,l8,d8,r8⟩ := copyStep (j := 7) ha hc h7 d7 (by decide)
    sp7 src7 dst7 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode204 _ _ _ h7.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode208 _ _ _ hw)
  have sp8 := (r8 2 (by decide)).trans sp7
  have src8 := (r8 12 (by decide)).trans src7
  have dst8 := (r8 5 (by decide)).trans dst7
  obtain ⟨u9,s9,h9,l9,d9,r9⟩ := copyStep (j := 8) ha hc h8 d8 (by decide)
    sp8 src8 dst8 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode212 _ _ _ h8.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode216 _ _ _ hw)
  have sp9 := (r9 2 (by decide)).trans sp8
  have src9 := (r9 12 (by decide)).trans src8
  have dst9 := (r9 5 (by decide)).trans dst8
  obtain ⟨u10,s10,h10,l10,d10,r10⟩ := copyStep (j := 9) ha hc h9 d9 (by decide)
    sp9 src9 dst9 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode220 _ _ _ h9.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode224 _ _ _ hw)
  have sp10 := (r10 2 (by decide)).trans sp9
  have src10 := (r10 12 (by decide)).trans src9
  have dst10 := (r10 5 (by decide)).trans dst9
  obtain ⟨u11,s11,h11,l11,d11,r11⟩ := copyStep (j := 10) ha hc h10 d10 (by decide)
    sp10 src10 dst10 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode228 _ _ _ h10.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode232 _ _ _ hw)
  have sp11 := (r11 2 (by decide)).trans sp10
  have src11 := (r11 12 (by decide)).trans src10
  have dst11 := (r11 5 (by decide)).trans dst10
  obtain ⟨u12,s12,h12,l12,d12,r12⟩ := copyStep (j := 11) ha hc h11 d11 (by decide)
    sp11 src11 dst11 (by unfold copyPC;cases e.pr <;> decide) (by unfold copyPC;cases e.pr <;> decide)
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    (by unfold copyPC;cases hp : e.pr <;> exact decode236 _ _ _ h11.board)
    (by intro w hw;unfold copyPC;cases hp : e.pr <;> exact decode240 _ _ _ hw)
  refine ⟨_,_,h12,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12),d12,?_⟩
  intro k hk
  exact (r12 k hk).trans
    ((r11 k hk).trans
    ((r10 k hk).trans
    ((r9 k hk).trans
    ((r8 k hk).trans
    ((r7 k hk).trans
    ((r6 k hk).trans
    ((r5 k hk).trans
    ((r4 k hk).trans
    ((r3 k hk).trans
    ((r2 k hk).trans
    ((r1 k hk))))))))))))

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
