import LanternProofs.E1AbiCheckStores
import LanternProofs.ARM64.lantern_e1_abi_check.Steps

namespace Lantern.Proofs.ARM64.lantern_e1_abi_check

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def chunk0 : List (Nat × Nat) := [(0,0),(8,0),(16,0),(24,40960),(32,0),(40,0)]

def events0 (e : Env) (a : Args) :=
  [readEvent e 1 (a.view+0),quietEvent e 2,
   readEvent e 3 (a.view+8),quietEvent e 4,
   readEvent e 5 (a.view+16),quietEvent e 6,
   readEvent e 7 (a.view+24),quietEvent e 8,quietEvent e 9,quietEvent e 10,
   readEvent e 11 (a.view+32),quietEvent e 12,
   readEvent e 13 (a.view+40),quietEvent e 14]

theorem group0 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 1) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (15) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk0.foldl (update m a) acc ∧
      Fragment e s t (events0 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 1) he ha p0 mem0 ptr0 a0
    0 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 3) he ha p1 mem1 ptr1 a1
    8 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 5) he ha p2 mem2 ptr2 a2
    16 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := fieldWord (i := 7) he ha p3 mem3 ptr3 a3
    24 40960 (by decide) 40960 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 11) he ha p4 mem4 ptr4 a4
    32 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 13) he ha p5 mem5 ptr5 a5
    40 (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk1 : List (Nat × Nat) := [(48,0),(56,1),(64,0),(72,0),(80,0),(88,16385)]

def events1 (e : Env) (a : Args) :=
  [readEvent e 15 (a.view+48),quietEvent e 16,
   readEvent e 17 (a.view+56),quietEvent e 18,quietEvent e 19,quietEvent e 20,
   readEvent e 21 (a.view+64),quietEvent e 22,
   readEvent e 23 (a.view+72),quietEvent e 24,
   readEvent e 25 (a.view+80),quietEvent e 26,
   readEvent e 27 (a.view+88),quietEvent e 28,quietEvent e 29,quietEvent e 30]

theorem group1 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 15) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (31) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk1.foldl (update m a) acc ∧
      Fragment e s t (events1 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 15) he ha p0 mem0 ptr0 a0
    48 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := fieldWord (i := 17) he ha p1 mem1 ptr1 a1
    56 1 (by decide) 1 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 21) he ha p2 mem2 ptr2 a2
    64 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 23) he ha p3 mem3 ptr3 a3
    72 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 25) he ha p4 mem4 ptr4 a4
    80 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := fieldWord (i := 27) he ha p5 mem5 ptr5 a5
    88 16385 (by decide) 16385 (by decide) (by decide) rfl rfl rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk2 : List (Nat × Nat) := [(96,0),(104,0),(112,0),(120,32769),(128,0),(136,0)]

def events2 (e : Env) (a : Args) :=
  [readEvent e 31 (a.view+96),quietEvent e 32,
   readEvent e 33 (a.view+104),quietEvent e 34,
   readEvent e 35 (a.view+112),quietEvent e 36,
   readEvent e 37 (a.view+120),quietEvent e 38,quietEvent e 39,quietEvent e 40,
   readEvent e 41 (a.view+128),quietEvent e 42,
   readEvent e 43 (a.view+136),quietEvent e 44]

theorem group2 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 31) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (45) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk2.foldl (update m a) acc ∧
      Fragment e s t (events2 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 31) he ha p0 mem0 ptr0 a0
    96 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 33) he ha p1 mem1 ptr1 a1
    104 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 35) he ha p2 mem2 ptr2 a2
    112 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := fieldWord (i := 37) he ha p3 mem3 ptr3 a3
    120 32769 (by decide) 32769 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 41) he ha p4 mem4 ptr4 a4
    128 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 43) he ha p5 mem5 ptr5 a5
    136 (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk3 : List (Nat × Nat) := [(144,0),(152,2),(160,0),(168,0),(176,0),(184,12288)]

def events3 (e : Env) (a : Args) :=
  [readEvent e 45 (a.view+144),quietEvent e 46,
   readEvent e 47 (a.view+152),quietEvent e 48,quietEvent e 49,quietEvent e 50,
   readEvent e 51 (a.view+160),quietEvent e 52,
   readEvent e 53 (a.view+168),quietEvent e 54,
   readEvent e 55 (a.view+176),quietEvent e 56,
   readEvent e 57 (a.view+184),quietEvent e 58,quietEvent e 59,quietEvent e 60]

theorem group3 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 45) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (61) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk3.foldl (update m a) acc ∧
      Fragment e s t (events3 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 45) he ha p0 mem0 ptr0 a0
    144 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := fieldWord (i := 47) he ha p1 mem1 ptr1 a1
    152 2 (by decide) 2 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 51) he ha p2 mem2 ptr2 a2
    160 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 53) he ha p3 mem3 ptr3 a3
    168 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 55) he ha p4 mem4 ptr4 a4
    176 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := fieldWord (i := 57) he ha p5 mem5 ptr5 a5
    184 12288 (by decide) 12288 (by decide) (by decide) rfl rfl rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk4 : List (Nat × Nat) := [(240,0),(248,0),(256,0),(264,0),(272,0),(280,8192)]

def events4 (e : Env) (a : Args) :=
  [readEvent e 61 (a.view+240),quietEvent e 62,
   readEvent e 63 (a.view+248),quietEvent e 64,
   readEvent e 65 (a.view+256),quietEvent e 66,
   readEvent e 67 (a.view+264),quietEvent e 68,
   readEvent e 69 (a.view+272),quietEvent e 70,
   readEvent e 71 (a.view+280),quietEvent e 72,quietEvent e 73,quietEvent e 74]

theorem group4 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 61) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (75) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk4.foldl (update m a) acc ∧
      Fragment e s t (events4 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 61) he ha p0 mem0 ptr0 a0
    240 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 63) he ha p1 mem1 ptr1 a1
    248 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 65) he ha p2 mem2 ptr2 a2
    256 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 67) he ha p3 mem3 ptr3 a3
    264 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 69) he ha p4 mem4 ptr4 a4
    272 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := fieldWord (i := 71) he ha p5 mem5 ptr5 a5
    280 8192 (by decide) 8192 (by decide) (by decide) rfl rfl rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk5 : List (Nat × Nat) := [(320,0),(328,0),(336,0),(344,2048),(360,0),(368,0)]

def events5 (e : Env) (a : Args) :=
  [readEvent e 75 (a.view+320),quietEvent e 76,
   readEvent e 77 (a.view+328),quietEvent e 78,
   readEvent e 79 (a.view+336),quietEvent e 80,
   readEvent e 81 (a.view+344),quietEvent e 82,quietEvent e 83,quietEvent e 84,
   readEvent e 85 (a.view+360),quietEvent e 86,
   readEvent e 87 (a.view+368),quietEvent e 88]

theorem group5 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 75) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (89) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk5.foldl (update m a) acc ∧
      Fragment e s t (events5 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 75) he ha p0 mem0 ptr0 a0
    320 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 77) he ha p1 mem1 ptr1 a1
    328 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 79) he ha p2 mem2 ptr2 a2
    336 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := fieldWord (i := 81) he ha p3 mem3 ptr3 a3
    344 2048 (by decide) 2048 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 85) he ha p4 mem4 ptr4 a4
    360 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 87) he ha p5 mem5 ptr5 a5
    368 (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk6 : List (Nat × Nat) := [(376,0),(384,0),(392,0),(400,0),(408,24576),(512,0)]

def events6 (e : Env) (a : Args) :=
  [readEvent e 89 (a.view+376),quietEvent e 90,
   readEvent e 91 (a.view+384),quietEvent e 92,
   readEvent e 93 (a.view+392),quietEvent e 94,
   readEvent e 95 (a.view+400),quietEvent e 96,
   readEvent e 97 (a.view+408),quietEvent e 98,quietEvent e 99,quietEvent e 100,
   readEvent e 101 (a.view+512),quietEvent e 102]

theorem group6 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 89) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (103) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk6.foldl (update m a) acc ∧
      Fragment e s t (events6 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 89) he ha p0 mem0 ptr0 a0
    376 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 91) he ha p1 mem1 ptr1 a1
    384 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := zeroWord (i := 93) he ha p2 mem2 ptr2 a2
    392 (by decide) (by decide) rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 95) he ha p3 mem3 ptr3 a3
    400 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := fieldWord (i := 97) he ha p4 mem4 ptr4 a4
    408 24576 (by decide) 24576 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 101) he ha p5 mem5 ptr5 a5
    512 (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

def chunk7 : List (Nat × Nat) := [(520,0),(528,0),(536,2048),(552,0),(560,0),(568,0)]

def events7 (e : Env) (a : Args) :=
  [readEvent e 103 (a.view+520),quietEvent e 104,
   readEvent e 105 (a.view+528),quietEvent e 106,
   readEvent e 107 (a.view+536),quietEvent e 108,quietEvent e 109,quietEvent e 110,
   readEvent e 111 (a.view+552),quietEvent e 112,
   readEvent e 113 (a.view+560),quietEvent e 114,
   readEvent e 115 (a.view+568),quietEvent e 116]

theorem group7 (he : Entry m a) (ha : admitted e m a) {acc : Lantern.Reference.Address}
    (p0 : At e s 103) (mem0 : s.mem = e.state.mem)
    (ptr0 : get s 0 = addr a.view) (a0 : get s 11 = acc) :
    ∃ t, At e t (117) ∧ t.mem = e.state.mem ∧ get t 0 = addr a.view ∧ get t 11 = chunk7.foldl (update m a) acc ∧
      Fragment e s t (events7 e a) := by
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := zeroWord (i := 103) he ha p0 mem0 ptr0 a0
    520 (by decide) (by decide) rfl rfl
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := zeroWord (i := 105) he ha p1 mem1 ptr1 a1
    528 (by decide) (by decide) rfl rfl
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := fieldWord (i := 107) he ha p2 mem2 ptr2 a2
    536 2048 (by decide) 2048 (by decide) (by decide) rfl rfl rfl rfl
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := zeroWord (i := 111) he ha p3 mem3 ptr3 a3
    552 (by decide) (by decide) rfl rfl
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := zeroWord (i := 113) he ha p4 mem4 ptr4 a4
    560 (by decide) (by decide) rfl rfl
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := zeroWord (i := 115) he ha p5 mem5 ptr5 a5
    568 (by decide) (by decide) rfl rfl
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w1 w2) w3) w4) w5) w6)
  exact ⟨t6,p6,mem6,ptr6,a6,all⟩

end Lantern.Proofs.ARM64.lantern_e1_abi_check
