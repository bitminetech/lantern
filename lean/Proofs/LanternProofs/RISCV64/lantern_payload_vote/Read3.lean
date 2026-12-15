import LanternProofs.RISCV64.lantern_payload_vote.Count2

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

def read3Trace (e : Env) (a : Args) :=
  [readEvent e 90 (a.view+112),
   readEvent e 91 (a.view+32),
   quietEvent e 92,
   readEvent e 93 (a.view+104),
   quietEvent e 94]

theorem doRead3 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b90 : SailMachine} {s90 : CPU}
    (p90 : At a.preset e b90 s90 90)
    (hi : get s90 6 = accumulate ref a 3) :
    ∃ b t, At a.preset e b t 95 ∧
      get t 28 = matching ref a 3 ∧
      get t 6 = accumulate ref a 3 ∧
      Fragment e b90 s90 b t (read3Trace e a) := by
  let s91 := aluCpu s90 28 (addr (u64At ref (a.view+112)))
  obtain ⟨b91,p91,w90⟩ := loadWord he ha (i := ⟨90,by decide⟩) p90 28 112 112 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 112) (by decide) hj) (by decide)
  have p91 : At a.preset e b91 s91 91 := p91
  let s92 := aluCpu s91 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b92,p92,w91⟩ := loadWord he ha (i := ⟨91,by decide⟩) p91 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p92 : At a.preset e b92 s92 92 := p92
  let s93 := aluCpu s92 28 (get s92 28 ^^^ get s92 29)
  obtain ⟨b93,p93,w92⟩ := liftALU (i := ⟨92,by decide⟩) p92
    (retireXor _ _ p92.core.agrees p92.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s92 (atIns a.preset 92) = s93 from rfl)
  have p93 : At a.preset e b93 s93 93 := p93
  let s94 := aluCpu s93 29 (addr (u64At ref (a.view+104)))
  obtain ⟨b94,p94,w93⟩ := loadWord he ha (i := ⟨93,by decide⟩) p93 29 104 104 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 104) (by decide) hj) (by decide)
  have p94 : At a.preset e b94 s94 94 := p94
  let s95 := aluCpu s94 28 (get s94 28 &&& get s94 29)
  obtain ⟨b95,p95,w94⟩ := liftALU (i := ⟨94,by decide⟩) p94
    (retireAnd _ _ p94.core.agrees p94.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s94 (atIns a.preset 94) = s95 from rfl)
  have p95 : At a.preset e b95 s95 95 := p95
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w90 w91) w92) w93) w94)
  refine ⟨b95,s95,p95,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s91,s92,s93,s94,s95,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s91,s92,s93,s94,s95,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
