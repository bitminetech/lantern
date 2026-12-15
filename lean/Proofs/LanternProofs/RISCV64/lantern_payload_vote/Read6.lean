import LanternProofs.RISCV64.lantern_payload_vote.Count5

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

def read6Trace (e : Env) (a : Args) :=
  [readEvent e 180 (a.view+160),
   readEvent e 181 (a.view+32),
   quietEvent e 182,
   readEvent e 183 (a.view+152),
   quietEvent e 184]

theorem doRead6 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b180 : SailMachine} {s180 : CPU}
    (p180 : At a.preset e b180 s180 180)
    (hi : get s180 6 = accumulate ref a 6) :
    ∃ b t, At a.preset e b t 185 ∧
      get t 28 = matching ref a 6 ∧
      get t 6 = accumulate ref a 6 ∧
      Fragment e b180 s180 b t (read6Trace e a) := by
  let s181 := aluCpu s180 28 (addr (u64At ref (a.view+160)))
  obtain ⟨b181,p181,w180⟩ := loadWord he ha (i := ⟨180,by decide⟩) p180 28 160 160 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 160) (by decide) hj) (by decide)
  have p181 : At a.preset e b181 s181 181 := p181
  let s182 := aluCpu s181 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b182,p182,w181⟩ := loadWord he ha (i := ⟨181,by decide⟩) p181 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p182 : At a.preset e b182 s182 182 := p182
  let s183 := aluCpu s182 28 (get s182 28 ^^^ get s182 29)
  obtain ⟨b183,p183,w182⟩ := liftALU (i := ⟨182,by decide⟩) p182
    (retireXor _ _ p182.core.agrees p182.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s182 (atIns a.preset 182) = s183 from rfl)
  have p183 : At a.preset e b183 s183 183 := p183
  let s184 := aluCpu s183 29 (addr (u64At ref (a.view+152)))
  obtain ⟨b184,p184,w183⟩ := loadWord he ha (i := ⟨183,by decide⟩) p183 29 152 152 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 152) (by decide) hj) (by decide)
  have p184 : At a.preset e b184 s184 184 := p184
  let s185 := aluCpu s184 28 (get s184 28 &&& get s184 29)
  obtain ⟨b185,p185,w184⟩ := liftALU (i := ⟨184,by decide⟩) p184
    (retireAnd _ _ p184.core.agrees p184.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s184 (atIns a.preset 184) = s185 from rfl)
  have p185 : At a.preset e b185 s185 185 := p185
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w180 w181) w182) w183) w184)
  refine ⟨b185,s185,p185,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s181,s182,s183,s184,s185,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s181,s182,s183,s184,s185,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
