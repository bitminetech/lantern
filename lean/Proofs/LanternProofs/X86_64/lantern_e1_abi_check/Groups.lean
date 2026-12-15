import LanternProofs.E1AbiCheckStores
import LanternProofs.X86_64.lantern_e1_abi_check.Steps

namespace Lantern.Proofs.X86_64.lantern_e1_abi_check

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def chunk0 : List (Nat × Nat) := [(0,0),(8,0),(16,0),(24,40960),(32,0),(40,0)]

def rows0 : List Nat := [2,5,8,12,15,19,22,26,36,39,42,46,49,53]
def reads0 (a : Args) := [readAt a 0,readAt a 8,readAt a 16,readAt a 24,readAt a 32,readAt a 40]

theorem group0 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 2) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (56) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk0.foldl (update m a) acc ∧
      Fragment e s t rows0 (reads0 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 2) he ha p0 mem0 a0
    0 3 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := zeroWord (i := 8) he ha p1 mem1 a1
    8 4 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 15) he ha p2 mem2 a2
    16 4 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := fieldWord (i := 22) he ha p3 mem3 a3
    24 4 40960 (by decide) (addr (40960*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 42) he ha p4 mem4 a4
    32 4 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := zeroWord (i := 49) he ha p5 mem5 a5
    40 4 (by decide) (by decide) rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk1 : List (Nat × Nat) := [(48,0),(56,1),(64,0),(72,0),(80,0),(88,16385)]

def rows1 : List Nat := [56,60,63,67,77,80,83,87,90,94,97,101,104,108,118,121]
def reads1 (a : Args) := [readAt a 48,readAt a 56,readAt a 64,readAt a 72,readAt a 80,readAt a 88]

theorem group1 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 56) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (124) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk1.foldl (update m a) acc ∧
      Fragment e s t rows1 (reads1 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 56) he ha p0 mem0 a0
    48 4 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := fieldWord (i := 63) he ha p1 mem1 a1
    56 4 1 (by decide) (addr (1*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 83) he ha p2 mem2 a2
    64 4 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := zeroWord (i := 90) he ha p3 mem3 a3
    72 4 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 97) he ha p4 mem4 a4
    80 4 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := fieldWord (i := 104) he ha p5 mem5 a5
    88 4 16385 (by decide) (addr (16385*2^48)) rfl (by decide) rfl rfl rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk2 : List (Nat × Nat) := [(96,0),(104,0),(112,0),(120,32769),(128,0),(136,0)]

def rows2 : List Nat := [124,128,131,135,138,142,145,149,159,162,165,172,175,182]
def reads2 (a : Args) := [readAt a 96,readAt a 104,readAt a 112,readAt a 120,readAt a 128,readAt a 136]

theorem group2 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 124) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (185) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk2.foldl (update m a) acc ∧
      Fragment e s t rows2 (reads2 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 124) he ha p0 mem0 a0
    96 4 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := zeroWord (i := 131) he ha p1 mem1 a1
    104 4 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 138) he ha p2 mem2 a2
    112 4 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := fieldWord (i := 145) he ha p3 mem3 a3
    120 4 32769 (by decide) (addr (32769*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 165) he ha p4 mem4 a4
    128 7 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := zeroWord (i := 175) he ha p5 mem5 a5
    136 7 (by decide) (by decide) rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk3 : List (Nat × Nat) := [(144,0),(152,2),(160,0),(168,0),(176,0),(184,12288)]

def rows3 : List Nat := [185,192,195,202,212,215,218,225,228,235,238,245,248,255,265,268]
def reads3 (a : Args) := [readAt a 144,readAt a 152,readAt a 160,readAt a 168,readAt a 176,readAt a 184]

theorem group3 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 185) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (271) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk3.foldl (update m a) acc ∧
      Fragment e s t rows3 (reads3 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 185) he ha p0 mem0 a0
    144 7 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := fieldWord (i := 195) he ha p1 mem1 a1
    152 7 2 (by decide) (addr (2*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 218) he ha p2 mem2 a2
    160 7 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := zeroWord (i := 228) he ha p3 mem3 a3
    168 7 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 238) he ha p4 mem4 a4
    176 7 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := fieldWord (i := 248) he ha p5 mem5 a5
    184 7 12288 (by decide) (addr (12288*2^48)) rfl (by decide) rfl rfl rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk4 : List (Nat × Nat) := [(240,0),(248,0),(256,0),(264,0),(272,0),(280,8192)]

def rows4 : List Nat := [271,278,281,288,291,298,301,308,311,318,321,328,338,341]
def reads4 (a : Args) := [readAt a 240,readAt a 248,readAt a 256,readAt a 264,readAt a 272,readAt a 280]

theorem group4 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 271) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (344) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk4.foldl (update m a) acc ∧
      Fragment e s t rows4 (reads4 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 271) he ha p0 mem0 a0
    240 7 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := zeroWord (i := 281) he ha p1 mem1 a1
    248 7 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 291) he ha p2 mem2 a2
    256 7 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := zeroWord (i := 301) he ha p3 mem3 a3
    264 7 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 311) he ha p4 mem4 a4
    272 7 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := fieldWord (i := 321) he ha p5 mem5 a5
    280 7 8192 (by decide) (addr (8192*2^48)) rfl (by decide) rfl rfl rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk5 : List (Nat × Nat) := [(320,0),(328,0),(336,0),(344,2048),(360,0),(368,0)]

def rows5 : List Nat := [344,351,354,361,364,371,374,381,391,394,397,404,407,414]
def reads5 (a : Args) := [readAt a 320,readAt a 328,readAt a 336,readAt a 344,readAt a 360,readAt a 368]

theorem group5 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 344) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (417) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk5.foldl (update m a) acc ∧
      Fragment e s t rows5 (reads5 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 344) he ha p0 mem0 a0
    320 7 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := zeroWord (i := 354) he ha p1 mem1 a1
    328 7 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 364) he ha p2 mem2 a2
    336 7 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := fieldWord (i := 374) he ha p3 mem3 a3
    344 7 2048 (by decide) (addr (2048*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 397) he ha p4 mem4 a4
    360 7 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := zeroWord (i := 407) he ha p5 mem5 a5
    368 7 (by decide) (by decide) rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk6 : List (Nat × Nat) := [(376,0),(384,0),(392,0),(400,0),(408,24576),(512,0)]

def rows6 : List Nat := [417,424,427,434,437,444,447,454,457,464,474,477,480,487]
def reads6 (a : Args) := [readAt a 376,readAt a 384,readAt a 392,readAt a 400,readAt a 408,readAt a 512]

theorem group6 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 417) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (490) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk6.foldl (update m a) acc ∧
      Fragment e s t rows6 (reads6 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 417) he ha p0 mem0 a0
    376 7 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := zeroWord (i := 427) he ha p1 mem1 a1
    384 7 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := zeroWord (i := 437) he ha p2 mem2 a2
    392 7 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := zeroWord (i := 447) he ha p3 mem3 a3
    400 7 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := fieldWord (i := 457) he ha p4 mem4 a4
    408 7 24576 (by decide) (addr (24576*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := zeroWord (i := 480) he ha p5 mem5 a5
    512 7 (by decide) (by decide) rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

def chunk7 : List (Nat × Nat) := [(520,0),(528,0),(536,2048),(552,0),(560,0),(568,0)]

def rows7 : List Nat := [490,497,500,507,510,517,527,530,533,540,543,550,553,560]
def reads7 (a : Args) := [readAt a 520,readAt a 528,readAt a 536,readAt a 552,readAt a 560,readAt a 568]

theorem group7 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 490) (mem0 : s.mem = e.cpu.mem) (a0 : get s .rcx = acc) :
    ∃ t, At e t (563) ∧ t.mem = e.cpu.mem ∧ get t .rcx = chunk7.foldl (update m a) acc ∧
      Fragment e s t rows7 (reads7 a) := by
  obtain ⟨t1,p1,mem1,a1,w1⟩ := zeroWord (i := 490) he ha p0 mem0 a0
    520 7 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,a2,w2⟩ := zeroWord (i := 500) he ha p1 mem1 a1
    528 7 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,a3,w3⟩ := fieldWord (i := 510) he ha p2 mem2 a2
    536 7 2048 (by decide) (addr (2048*2^48)) rfl (by decide) rfl rfl rfl rfl
  obtain ⟨t4,p4,mem4,a4,w4⟩ := zeroWord (i := 533) he ha p3 mem3 a3
    552 7 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,a5,w5⟩ := zeroWord (i := 543) he ha p4 mem4 a4
    560 7 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,a6,w6⟩ := zeroWord (i := 553) he ha p5 mem5 a5
    568 7 (by decide) (by decide) rfl rfl
  have all := (((((w1.append w2).append w3).append w4).append w5).append w6)
  exact ⟨t6,p6,mem6,a6,all⟩

end Lantern.Proofs.X86_64.lantern_e1_abi_check
