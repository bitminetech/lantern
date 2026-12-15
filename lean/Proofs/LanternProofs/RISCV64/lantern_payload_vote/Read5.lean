import LanternProofs.RISCV64.lantern_payload_vote.Count4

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

def read5Trace (e : Env) (a : Args) :=
  [readEvent e 150 (a.view+144),
   readEvent e 151 (a.view+32),
   quietEvent e 152,
   readEvent e 153 (a.view+136),
   quietEvent e 154]

theorem doRead5 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b150 : SailMachine} {s150 : CPU}
    (p150 : At a.preset e b150 s150 150)
    (hi : get s150 6 = accumulate ref a 5) :
    ∃ b t, At a.preset e b t 155 ∧
      get t 28 = matching ref a 5 ∧
      get t 6 = accumulate ref a 5 ∧
      Fragment e b150 s150 b t (read5Trace e a) := by
  let s151 := aluCpu s150 28 (addr (u64At ref (a.view+144)))
  obtain ⟨b151,p151,w150⟩ := loadWord he ha (i := ⟨150,by decide⟩) p150 28 144 144 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 144) (by decide) hj) (by decide)
  have p151 : At a.preset e b151 s151 151 := p151
  let s152 := aluCpu s151 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b152,p152,w151⟩ := loadWord he ha (i := ⟨151,by decide⟩) p151 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p152 : At a.preset e b152 s152 152 := p152
  let s153 := aluCpu s152 28 (get s152 28 ^^^ get s152 29)
  obtain ⟨b153,p153,w152⟩ := liftALU (i := ⟨152,by decide⟩) p152
    (retireXor _ _ p152.core.agrees p152.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s152 (atIns a.preset 152) = s153 from rfl)
  have p153 : At a.preset e b153 s153 153 := p153
  let s154 := aluCpu s153 29 (addr (u64At ref (a.view+136)))
  obtain ⟨b154,p154,w153⟩ := loadWord he ha (i := ⟨153,by decide⟩) p153 29 136 136 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 136) (by decide) hj) (by decide)
  have p154 : At a.preset e b154 s154 154 := p154
  let s155 := aluCpu s154 28 (get s154 28 &&& get s154 29)
  obtain ⟨b155,p155,w154⟩ := liftALU (i := ⟨154,by decide⟩) p154
    (retireAnd _ _ p154.core.agrees p154.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s154 (atIns a.preset 154) = s155 from rfl)
  have p155 : At a.preset e b155 s155 155 := p155
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w150 w151) w152) w153) w154)
  refine ⟨b155,s155,p155,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s151,s152,s153,s154,s155,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s151,s152,s153,s154,s155,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
