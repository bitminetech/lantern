import LanternProofs.E1AbiCheckStores
import LanternProofs.RISCV64.lantern_e1_abi_check.Steps

namespace Lantern.Proofs.RISCV64.lantern_e1_abi_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1AbiCheck


def chunk0 : List (Nat × Nat) := [(0,0),(8,0),(16,0),(24,40960),(32,0),(40,0)]

def events0 (e : Env) (a : Args) :=
  [readEvent e 1 (a.view+0),quietEvent e 2,
   readEvent e 3 (a.view+8),quietEvent e 4,
   readEvent e 5 (a.view+16),quietEvent e 6,
   readEvent e 7 (a.view+24),quietEvent e 8,quietEvent e 9,quietEvent e 10,quietEvent e 11,quietEvent e 12,quietEvent e 13,
   readEvent e 14 (a.view+32),quietEvent e 15,
   readEvent e 16 (a.view+40),quietEvent e 17]

theorem group0 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 1) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (18) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk0.foldl (update ref a) acc ∧
      Fragment e b s bt t (events0 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 1) he ha p0 mem0 ptr0 a0
    0 0 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 3) he ha p1 mem1 ptr1 a1
    8 8 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 5) he ha p2 mem2 ptr2 a2
    16 16 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := fieldWord (i := 7) he ha p3 mem3 ptr3 a3
    24 24 (by decide) (by decide) 40960 (by decide) 160 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 14) he ha p4 mem4 ptr4 a4
    32 32 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 16) he ha p5 mem5 ptr5 a5
    40 40 (by decide) (by decide) (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk1 : List (Nat × Nat) := [(48,0),(56,1),(64,0),(72,0),(80,0),(88,16385)]

def events1 (e : Env) (a : Args) :=
  [readEvent e 18 (a.view+48),quietEvent e 19,
   readEvent e 20 (a.view+56),quietEvent e 21,quietEvent e 22,quietEvent e 23,quietEvent e 24,quietEvent e 25,quietEvent e 26,
   readEvent e 27 (a.view+64),quietEvent e 28,
   readEvent e 29 (a.view+72),quietEvent e 30,
   readEvent e 31 (a.view+80),quietEvent e 32,
   readEvent e 33 (a.view+88),quietEvent e 34,quietEvent e 35,quietEvent e 36,quietEvent e 37,quietEvent e 38,quietEvent e 39]

theorem group1 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 18) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (40) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk1.foldl (update ref a) acc ∧
      Fragment e b s bt t (events1 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 18) he ha p0 mem0 ptr0 a0
    48 48 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := fieldWord (i := 20) he ha p1 mem1 ptr1 a1
    56 56 (by decide) (by decide) 1 (by decide) 0 1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 27) he ha p2 mem2 ptr2 a2
    64 64 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 29) he ha p3 mem3 ptr3 a3
    72 72 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 31) he ha p4 mem4 ptr4 a4
    80 80 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := fieldWord (i := 33) he ha p5 mem5 ptr5 a5
    88 88 (by decide) (by decide) 16385 (by decide) 64 1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk2 : List (Nat × Nat) := [(96,0),(104,0),(112,0),(120,32769),(128,0),(136,0)]

def events2 (e : Env) (a : Args) :=
  [readEvent e 40 (a.view+96),quietEvent e 41,
   readEvent e 42 (a.view+104),quietEvent e 43,
   readEvent e 44 (a.view+112),quietEvent e 45,
   readEvent e 46 (a.view+120),quietEvent e 47,quietEvent e 48,quietEvent e 49,quietEvent e 50,quietEvent e 51,quietEvent e 52,
   readEvent e 53 (a.view+128),quietEvent e 54,
   readEvent e 55 (a.view+136),quietEvent e 56]

theorem group2 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 40) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (57) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk2.foldl (update ref a) acc ∧
      Fragment e b s bt t (events2 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 40) he ha p0 mem0 ptr0 a0
    96 96 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 42) he ha p1 mem1 ptr1 a1
    104 104 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 44) he ha p2 mem2 ptr2 a2
    112 112 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := fieldWord (i := 46) he ha p3 mem3 ptr3 a3
    120 120 (by decide) (by decide) 32769 (by decide) 128 1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 53) he ha p4 mem4 ptr4 a4
    128 128 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 55) he ha p5 mem5 ptr5 a5
    136 136 (by decide) (by decide) (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk3 : List (Nat × Nat) := [(144,0),(152,2),(160,0),(168,0),(176,0),(184,12288)]

def events3 (e : Env) (a : Args) :=
  [readEvent e 57 (a.view+144),quietEvent e 58,
   readEvent e 59 (a.view+152),quietEvent e 60,quietEvent e 61,quietEvent e 62,quietEvent e 63,quietEvent e 64,quietEvent e 65,
   readEvent e 66 (a.view+160),quietEvent e 67,
   readEvent e 68 (a.view+168),quietEvent e 69,
   readEvent e 70 (a.view+176),quietEvent e 71,
   readEvent e 72 (a.view+184),quietEvent e 73,quietEvent e 74,quietEvent e 75,quietEvent e 76,quietEvent e 77,quietEvent e 78]

theorem group3 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 57) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (79) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk3.foldl (update ref a) acc ∧
      Fragment e b s bt t (events3 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 57) he ha p0 mem0 ptr0 a0
    144 144 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := fieldWord (i := 59) he ha p1 mem1 ptr1 a1
    152 152 (by decide) (by decide) 2 (by decide) 0 2 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 66) he ha p2 mem2 ptr2 a2
    160 160 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 68) he ha p3 mem3 ptr3 a3
    168 168 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 70) he ha p4 mem4 ptr4 a4
    176 176 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := fieldWord (i := 72) he ha p5 mem5 ptr5 a5
    184 184 (by decide) (by decide) 12288 (by decide) 48 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk4 : List (Nat × Nat) := [(240,0),(248,0),(256,0),(264,0),(272,0),(280,8192)]

def events4 (e : Env) (a : Args) :=
  [readEvent e 79 (a.view+240),quietEvent e 80,
   readEvent e 81 (a.view+248),quietEvent e 82,
   readEvent e 83 (a.view+256),quietEvent e 84,
   readEvent e 85 (a.view+264),quietEvent e 86,
   readEvent e 87 (a.view+272),quietEvent e 88,
   readEvent e 89 (a.view+280),quietEvent e 90,quietEvent e 91,quietEvent e 92,quietEvent e 93,quietEvent e 94,quietEvent e 95]

theorem group4 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 79) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (96) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk4.foldl (update ref a) acc ∧
      Fragment e b s bt t (events4 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 79) he ha p0 mem0 ptr0 a0
    240 240 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 81) he ha p1 mem1 ptr1 a1
    248 248 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 83) he ha p2 mem2 ptr2 a2
    256 256 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 85) he ha p3 mem3 ptr3 a3
    264 264 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 87) he ha p4 mem4 ptr4 a4
    272 272 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := fieldWord (i := 89) he ha p5 mem5 ptr5 a5
    280 280 (by decide) (by decide) 8192 (by decide) 32 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk5 : List (Nat × Nat) := [(320,0),(328,0),(336,0),(344,2048),(360,0),(368,0)]

def events5 (e : Env) (a : Args) :=
  [readEvent e 96 (a.view+320),quietEvent e 97,
   readEvent e 98 (a.view+328),quietEvent e 99,
   readEvent e 100 (a.view+336),quietEvent e 101,
   readEvent e 102 (a.view+344),quietEvent e 103,quietEvent e 104,quietEvent e 105,quietEvent e 106,quietEvent e 107,quietEvent e 108,
   readEvent e 109 (a.view+360),quietEvent e 110,
   readEvent e 111 (a.view+368),quietEvent e 112]

theorem group5 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 96) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (113) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk5.foldl (update ref a) acc ∧
      Fragment e b s bt t (events5 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 96) he ha p0 mem0 ptr0 a0
    320 320 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 98) he ha p1 mem1 ptr1 a1
    328 328 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 100) he ha p2 mem2 ptr2 a2
    336 336 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := fieldWord (i := 102) he ha p3 mem3 ptr3 a3
    344 344 (by decide) (by decide) 2048 (by decide) 8 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 109) he ha p4 mem4 ptr4 a4
    360 360 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 111) he ha p5 mem5 ptr5 a5
    368 368 (by decide) (by decide) (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk6 : List (Nat × Nat) := [(376,0),(384,0),(392,0),(400,0),(408,24576),(512,0)]

def events6 (e : Env) (a : Args) :=
  [readEvent e 113 (a.view+376),quietEvent e 114,
   readEvent e 115 (a.view+384),quietEvent e 116,
   readEvent e 117 (a.view+392),quietEvent e 118,
   readEvent e 119 (a.view+400),quietEvent e 120,
   readEvent e 121 (a.view+408),quietEvent e 122,quietEvent e 123,quietEvent e 124,quietEvent e 125,quietEvent e 126,quietEvent e 127,
   readEvent e 128 (a.view+512),quietEvent e 129]

theorem group6 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 113) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (130) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk6.foldl (update ref a) acc ∧
      Fragment e b s bt t (events6 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 113) he ha p0 mem0 ptr0 a0
    376 376 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 115) he ha p1 mem1 ptr1 a1
    384 384 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 117) he ha p2 mem2 ptr2 a2
    392 392 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 119) he ha p3 mem3 ptr3 a3
    400 400 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := fieldWord (i := 121) he ha p4 mem4 ptr4 a4
    408 408 (by decide) (by decide) 24576 (by decide) 96 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 128) he ha p5 mem5 ptr5 a5
    512 512 (by decide) (by decide) (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

def chunk7 : List (Nat × Nat) := [(520,0),(528,0),(536,2048),(552,0),(560,0),(568,0)]

def events7 (e : Env) (a : Args) :=
  [readEvent e 130 (a.view+520),quietEvent e 131,
   readEvent e 132 (a.view+528),quietEvent e 133,
   readEvent e 134 (a.view+536),quietEvent e 135,quietEvent e 136,quietEvent e 137,quietEvent e 138,quietEvent e 139,quietEvent e 140,
   readEvent e 141 (a.view+552),quietEvent e 142,
   readEvent e 143 (a.view+560),quietEvent e 144,
   readEvent e 145 (a.view+568),quietEvent e 146]

theorem group7 (he : Entry ref a) (ha : admitted e ref a) {acc : Lantern.Reference.Address}
    (p0 : At e b s 130) (mem0 : s.mem = e.cpu.mem)
    (ptr0 : get s 10 = addr a.view) (a0 : get s 7 = acc) :
    ∃ bt t, At e bt t (147) ∧ t.mem = e.cpu.mem ∧ get t 10 = addr a.view ∧ get t 7 = chunk7.foldl (update ref a) acc ∧
      Fragment e b s bt t (events7 e a) := by
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 130) he ha p0 mem0 ptr0 a0
    520 520 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 132) he ha p1 mem1 ptr1 a1
    528 528 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := fieldWord (i := 134) he ha p2 mem2 ptr2 a2
    536 536 (by decide) (by decide) 2048 (by decide) 8 0 (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 141) he ha p3 mem3 ptr3 a3
    552 552 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 143) he ha p4 mem4 ptr4 a4
    560 560 (by decide) (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 145) he ha p5 mem5 ptr5 a5
    568 568 (by decide) (by decide) (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨bt6,t6,p6,mem6,ptr6,a6,all⟩

end Lantern.Proofs.RISCV64.lantern_e1_abi_check
