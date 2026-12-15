import LanternProofs.E1AbiCheckStores
import LanternProofs.ARM64.lantern_e1_abi_check.Groups

namespace Lantern.Proofs.ARM64.lantern_e1_abi_check

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.E1AbiCheck Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1AbiCheck
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}


def scanEvents (e : Env) (a : Args) :=
  [quietEvent e 0] ++ events0 e a ++
    events1 e a ++
    events2 e a ++
    events3 e a ++
    events4 e a ++
    events5 e a ++
    events6 e a ++
    events7 e a

theorem scan (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 117 ∧ t.mem = e.state.mem ∧ get t 11 = total m a ∧
      Fragment e e.state t (scanEvents e a) := by
  have start : At e e.state 0 := ⟨⟨ha.2.loaded,fun _ => id,rfl,rfl,rfl,fun _ _ => rfl⟩, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  let t0 := (put e.state 11 0).advancePC
  have p0 : At e t0 1 := (start.write (d := 11) (by decide) _).next
  have w0 := quietStep (i := ⟨0,by decide⟩) ha start.frame start.pc rfl rfl
    (show eval e.prog 0 e.state = t0 from movZStep _ _ 11 0) ⟨rfl,rfl⟩
  have mem0 : t0.mem = e.state.mem := rfl
  have ptr0 : get t0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  have a0 : get t0 11 = 0 := rfl
  obtain ⟨t1,p1,mem1,ptr1,a1,w1⟩ := group0 he ha p0 mem0 ptr0 a0
  obtain ⟨t2,p2,mem2,ptr2,a2,w2⟩ := group1 he ha p1 mem1 ptr1 a1
  obtain ⟨t3,p3,mem3,ptr3,a3,w3⟩ := group2 he ha p2 mem2 ptr2 a2
  obtain ⟨t4,p4,mem4,ptr4,a4,w4⟩ := group3 he ha p3 mem3 ptr3 a3
  obtain ⟨t5,p5,mem5,ptr5,a5,w5⟩ := group4 he ha p4 mem4 ptr4 a4
  obtain ⟨t6,p6,mem6,ptr6,a6,w6⟩ := group5 he ha p5 mem5 ptr5 a5
  obtain ⟨t7,p7,mem7,ptr7,a7,w7⟩ := group6 he ha p6 mem6 ptr6 a6
  obtain ⟨t8,p8,mem8,ptr8,a8,w8⟩ := group7 he ha p7 mem7 ptr7 a7
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8)
  refine ⟨t8,p8,mem8,?_,all⟩
  rw [total, show schedule = chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 from rfl]
  simp only [List.foldl_append]
  exact a8

end Lantern.Proofs.ARM64.lantern_e1_abi_check
