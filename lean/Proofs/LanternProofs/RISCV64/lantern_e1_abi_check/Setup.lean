import LanternProofs.E1AbiCheckStores
import LanternProofs.RISCV64.lantern_e1_abi_check.Groups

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


def scanEvents (e : Env) (a : Args) :=
  [quietEvent e 0] ++ events0 e a ++
    events1 e a ++
    events2 e a ++
    events3 e a ++
    events4 e a ++
    events5 e a ++
    events6 e a ++
    events7 e a

theorem scan (he : Entry ref a) (ha : admitted e ref a) :
    ∃ bt t, At e bt t 147 ∧ t.mem = e.cpu.mem ∧ get t 7 = total ref a ∧
      Fragment e e.sail e.cpu bt t (scanEvents e a) := by
  have start : At e e.sail e.cpu 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  let t0 := aluCpu e.cpu 7 0
  obtain ⟨bt0,p0,w0⟩ := addImm (i := ⟨0,by decide⟩) start 7 0 0 rfl (by decide) 0 rfl
  have mem0 : t0.mem = e.cpu.mem := rfl
  have ptr0 : get t0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  have a0 : get t0 7 = 0 := rfl
  obtain ⟨bt1,t1,p1,mem1,ptr1,a1,w1⟩ := group0 he ha p0 mem0 ptr0 a0
  obtain ⟨bt2,t2,p2,mem2,ptr2,a2,w2⟩ := group1 he ha p1 mem1 ptr1 a1
  obtain ⟨bt3,t3,p3,mem3,ptr3,a3,w3⟩ := group2 he ha p2 mem2 ptr2 a2
  obtain ⟨bt4,t4,p4,mem4,ptr4,a4,w4⟩ := group3 he ha p3 mem3 ptr3 a3
  obtain ⟨bt5,t5,p5,mem5,ptr5,a5,w5⟩ := group4 he ha p4 mem4 ptr4 a4
  obtain ⟨bt6,t6,p6,mem6,ptr6,a6,w6⟩ := group5 he ha p5 mem5 ptr5 a5
  obtain ⟨bt7,t7,p7,mem7,ptr7,a7,w7⟩ := group6 he ha p6 mem6 ptr6 a6
  obtain ⟨bt8,t8,p8,mem8,ptr8,a8,w8⟩ := group7 he ha p7 mem7 ptr7 a7
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8)
  refine ⟨bt8,t8,p8,mem8,?_,all⟩
  rw [total, show schedule = chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 from rfl]
  simp only [List.foldl_append]
  exact a8

end Lantern.Proofs.RISCV64.lantern_e1_abi_check
