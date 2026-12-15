import LanternProofs.RISCV64.lantern_payload_vote.Count6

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

def read7Trace (e : Env) (a : Args) :=
  [readEvent e 210 (a.view+176),
   readEvent e 211 (a.view+32),
   quietEvent e 212,
   readEvent e 213 (a.view+168),
   quietEvent e 214]

theorem doRead7 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b210 : SailMachine} {s210 : CPU}
    (p210 : At a.preset e b210 s210 210)
    (hi : get s210 6 = accumulate ref a 7) :
    ∃ b t, At a.preset e b t 215 ∧
      get t 28 = matching ref a 7 ∧
      get t 6 = accumulate ref a 7 ∧
      Fragment e b210 s210 b t (read7Trace e a) := by
  let s211 := aluCpu s210 28 (addr (u64At ref (a.view+176)))
  obtain ⟨b211,p211,w210⟩ := loadWord he ha (i := ⟨210,by decide⟩) p210 28 176 176 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 176) (by decide) hj) (by decide)
  have p211 : At a.preset e b211 s211 211 := p211
  let s212 := aluCpu s211 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b212,p212,w211⟩ := loadWord he ha (i := ⟨211,by decide⟩) p211 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p212 : At a.preset e b212 s212 212 := p212
  let s213 := aluCpu s212 28 (get s212 28 ^^^ get s212 29)
  obtain ⟨b213,p213,w212⟩ := liftALU (i := ⟨212,by decide⟩) p212
    (retireXor _ _ p212.core.agrees p212.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s212 (atIns a.preset 212) = s213 from rfl)
  have p213 : At a.preset e b213 s213 213 := p213
  let s214 := aluCpu s213 29 (addr (u64At ref (a.view+168)))
  obtain ⟨b214,p214,w213⟩ := loadWord he ha (i := ⟨213,by decide⟩) p213 29 168 168 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 168) (by decide) hj) (by decide)
  have p214 : At a.preset e b214 s214 214 := p214
  let s215 := aluCpu s214 28 (get s214 28 &&& get s214 29)
  obtain ⟨b215,p215,w214⟩ := liftALU (i := ⟨214,by decide⟩) p214
    (retireAnd _ _ p214.core.agrees p214.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s214 (atIns a.preset 214) = s215 from rfl)
  have p215 : At a.preset e b215 s215 215 := p215
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w210 w211) w212) w213) w214)
  refine ⟨b215,s215,p215,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s211,s212,s213,s214,s215,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s211,s212,s213,s214,s215,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
