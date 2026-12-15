import LanternProofs.RISCV64.lantern_payload_vote.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def read0Trace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+64),
   readEvent e 1 (a.view+32),
   quietEvent e 2,
   readEvent e 3 (a.view+56),
   quietEvent e 4]

theorem doRead0 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a)  :
    ∃ b t, At a.preset e b t 5 ∧
      get t 28 = matching ref a 0 ∧
      Fragment e e.sail e.cpu b t (read0Trace e a) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail e.cpu 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  let s1 := aluCpu s0 28 (addr (u64At ref (a.view+64)))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 28 64 64 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 64) (by decide) hj) (by decide)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b2,p2,w1⟩ := loadWord he ha (i := ⟨1,by decide⟩) p1 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 28 (get s2 28 ^^^ get s2 29)
  obtain ⟨b3,p3,w2⟩ := liftALU (i := ⟨2,by decide⟩) p2
    (retireXor _ _ p2.core.agrees p2.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s2 (atIns a.preset 2) = s3 from rfl)
  have p3 : At a.preset e b3 s3 3 := p3
  let s4 := aluCpu s3 29 (addr (u64At ref (a.view+56)))
  obtain ⟨b4,p4,w3⟩ := loadWord he ha (i := ⟨3,by decide⟩) p3 29 56 56 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 56) (by decide) hj) (by decide)
  have p4 : At a.preset e b4 s4 4 := p4
  let s5 := aluCpu s4 28 (get s4 28 &&& get s4 29)
  obtain ⟨b5,p5,w4⟩ := liftALU (i := ⟨4,by decide⟩) p4
    (retireAnd _ _ p4.core.agrees p4.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s4 (atIns a.preset 4) = s5 from rfl)
  have p5 : At a.preset e b5 s5 5 := p5
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4)
  refine ⟨b5,s5,p5,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
