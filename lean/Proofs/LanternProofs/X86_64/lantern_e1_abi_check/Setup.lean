import LanternProofs.E1AbiCheckStores
import LanternProofs.X86_64.lantern_e1_abi_check.Groups

namespace Lantern.Proofs.X86_64.lantern_e1_abi_check

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def scanRows : List Nat := [0] ++ rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7
def stemAccess (a : Args) := reads0 a ++ reads1 a ++ reads2 a ++ reads3 a ++ reads4 a ++ reads5 a ++ reads6 a ++ reads7 a

theorem scan (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 563 ∧ t.mem = e.cpu.mem ∧ get t .rcx = total m a ∧
      Fragment e e.cpu t scanRows (stemAccess a) := by
  have start : At e e.cpu 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let t0 := xorZero e.cpu .rcx
  have p0 : At e t0 2 := start.zero (d := .rcx) (by simp [kept,sysvCalleeSaved])
  have w0 := single (acs := []) (i := zero .rcx) ha start rfl (by decide)
    (zeroStep _ _ start.frame.live) rfl ⟨rfl,rfl⟩
  have mem0 : t0.mem = e.cpu.mem := rfl
  have a0 : get t0 .rcx = 0 := rfl
  obtain ⟨t1,p1,mem1,a1,w1⟩ := group0 he ha p0 mem0 a0
  obtain ⟨t2,p2,mem2,a2,w2⟩ := group1 he ha p1 mem1 a1
  obtain ⟨t3,p3,mem3,a3,w3⟩ := group2 he ha p2 mem2 a2
  obtain ⟨t4,p4,mem4,a4,w4⟩ := group3 he ha p3 mem3 a3
  obtain ⟨t5,p5,mem5,a5,w5⟩ := group4 he ha p4 mem4 a4
  obtain ⟨t6,p6,mem6,a6,w6⟩ := group5 he ha p5 mem5 a5
  obtain ⟨t7,p7,mem7,a7,w7⟩ := group6 he ha p6 mem6 a6
  obtain ⟨t8,p8,mem8,a8,w8⟩ := group7 he ha p7 mem7 a7
  have all := ((((((((w0.append w1).append w2).append w3).append w4).append w5).append w6).append w7).append w8)
  refine ⟨t8,p8,mem8,?_,all⟩
  rw [total, show schedule = chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 from rfl]
  simp only [List.foldl_append]
  exact a8

end Lantern.Proofs.X86_64.lantern_e1_abi_check
