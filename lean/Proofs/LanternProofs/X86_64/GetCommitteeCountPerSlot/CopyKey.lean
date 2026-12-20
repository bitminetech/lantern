import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Copy

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 10000000

def copyLog (e : Setup) :=
  [entry e 183 i183,entry e 186 i186,
    entry e 190 i190,entry e 194 i194,
    entry e 198 i198,entry e 202 i202,
    entry e 206 i206,entry e 210 i210,
    entry e 214 i214,entry e 218 i218,
    entry e 222 i222,entry e 226 i226,
    entry e 230 i230,entry e 234 i234,
    entry e 238 i238,entry e 242 i242,
    entry e 246 i246,entry e 250 i250,
    entry e 254 i254,entry e 258 i258,
    entry e 262 i262,entry e 266 i266,
    entry e 270 i270,entry e 274 i274]

def copyAccess (e : Setup) :=
  [rd (srcAt e 0) 8,wr (dstAt e 3) 8,
    rd (srcAt e 1) 8,wr (dstAt e 4) 8,
    rd (srcAt e 2) 8,wr (dstAt e 5) 8,
    rd (srcAt e 3) 8,wr (dstAt e 6) 8,
    rd (srcAt e 4) 8,wr (dstAt e 7) 8,
    rd (srcAt e 5) 8,wr (dstAt e 8) 8,
    rd (srcAt e 6) 8,wr (dstAt e 9) 8,
    rd (srcAt e 7) 8,wr (dstAt e 10) 8,
    rd (srcAt e 8) 8,wr (dstAt e 11) 8,
    rd (srcAt e 9) 8,wr (dstAt e 12) 8,
    rd (srcAt e 10) 8,wr (dstAt e 13) 8,
    rd (srcAt e 11) 8,wr (dstAt e 14) 8]

theorem copyKey (ha : Admitted e m a) (hc : Cache m a)
    {b₀ : Lantern.Reference.Memory} {s0 : Cpu}
    (h0 : Ready e 183 s0) (d0 : Filling e m a b₀ s0.mem.read 3)
    (src0 : s0.regs.get .rdx = addr (area e))
    (dst0 : s0.regs.get .rcx = addr (area e+96)) :
    ∃ t, Ready e 278 t ∧ Segment e s0 t (copyLog e) (copyAccess e) ∧
      Filling e m a b₀ t.mem.read 15 ∧ ∀ k, k ≠ .rax → t.regs.get k = s0.regs.get k := by
  obtain ⟨s1,h1,l1,d1,r1⟩ := copyStep (j := 0) ha hc h0 d0 (by decide)
    src0 dst0 3 (by cases e.pr <;> decide) rfl rfl
  have src1 := (r1 .rdx (by decide)).trans src0
  have dst1 := (r1 .rcx (by decide)).trans dst0
  obtain ⟨s2,h2,l2,d2,r2⟩ := copyStep (j := 1) ha hc h1 d1 (by decide)
    src1 dst1 4 (by cases e.pr <;> decide) rfl rfl
  have src2 := (r2 .rdx (by decide)).trans src1
  have dst2 := (r2 .rcx (by decide)).trans dst1
  obtain ⟨s3,h3,l3,d3,r3⟩ := copyStep (j := 2) ha hc h2 d2 (by decide)
    src2 dst2 4 (by cases e.pr <;> decide) rfl rfl
  have src3 := (r3 .rdx (by decide)).trans src2
  have dst3 := (r3 .rcx (by decide)).trans dst2
  obtain ⟨s4,h4,l4,d4,r4⟩ := copyStep (j := 3) ha hc h3 d3 (by decide)
    src3 dst3 4 (by cases e.pr <;> decide) rfl rfl
  have src4 := (r4 .rdx (by decide)).trans src3
  have dst4 := (r4 .rcx (by decide)).trans dst3
  obtain ⟨s5,h5,l5,d5,r5⟩ := copyStep (j := 4) ha hc h4 d4 (by decide)
    src4 dst4 4 (by cases e.pr <;> decide) rfl rfl
  have src5 := (r5 .rdx (by decide)).trans src4
  have dst5 := (r5 .rcx (by decide)).trans dst4
  obtain ⟨s6,h6,l6,d6,r6⟩ := copyStep (j := 5) ha hc h5 d5 (by decide)
    src5 dst5 4 (by cases e.pr <;> decide) rfl rfl
  have src6 := (r6 .rdx (by decide)).trans src5
  have dst6 := (r6 .rcx (by decide)).trans dst5
  obtain ⟨s7,h7,l7,d7,r7⟩ := copyStep (j := 6) ha hc h6 d6 (by decide)
    src6 dst6 4 (by cases e.pr <;> decide) rfl rfl
  have src7 := (r7 .rdx (by decide)).trans src6
  have dst7 := (r7 .rcx (by decide)).trans dst6
  obtain ⟨s8,h8,l8,d8,r8⟩ := copyStep (j := 7) ha hc h7 d7 (by decide)
    src7 dst7 4 (by cases e.pr <;> decide) rfl rfl
  have src8 := (r8 .rdx (by decide)).trans src7
  have dst8 := (r8 .rcx (by decide)).trans dst7
  obtain ⟨s9,h9,l9,d9,r9⟩ := copyStep (j := 8) ha hc h8 d8 (by decide)
    src8 dst8 4 (by cases e.pr <;> decide) rfl rfl
  have src9 := (r9 .rdx (by decide)).trans src8
  have dst9 := (r9 .rcx (by decide)).trans dst8
  obtain ⟨s10,h10,l10,d10,r10⟩ := copyStep (j := 9) ha hc h9 d9 (by decide)
    src9 dst9 4 (by cases e.pr <;> decide) rfl rfl
  have src10 := (r10 .rdx (by decide)).trans src9
  have dst10 := (r10 .rcx (by decide)).trans dst9
  obtain ⟨s11,h11,l11,d11,r11⟩ := copyStep (j := 10) ha hc h10 d10 (by decide)
    src10 dst10 4 (by cases e.pr <;> decide) rfl rfl
  have src11 := (r11 .rdx (by decide)).trans src10
  have dst11 := (r11 .rcx (by decide)).trans dst10
  obtain ⟨s12,h12,l12,d12,r12⟩ := copyStep (j := 11) ha hc h11 d11 (by decide)
    src11 dst11 4 (by cases e.pr <;> decide) rfl rfl
  refine ⟨_,h12,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12),d12,?_⟩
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

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
