import LanternProofs.RISCV64.lantern_payload_vote.Count1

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

def read2Trace (e : Env) (a : Args) :=
  [readEvent e 60 (a.view+96),
   readEvent e 61 (a.view+32),
   quietEvent e 62,
   readEvent e 63 (a.view+88),
   quietEvent e 64]

theorem doRead2 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b60 : SailMachine} {s60 : CPU}
    (p60 : At a.preset e b60 s60 60)
    (hi : get s60 6 = accumulate ref a 2) :
    ∃ b t, At a.preset e b t 65 ∧
      get t 28 = matching ref a 2 ∧
      get t 6 = accumulate ref a 2 ∧
      Fragment e b60 s60 b t (read2Trace e a) := by
  let s61 := aluCpu s60 28 (addr (u64At ref (a.view+96)))
  obtain ⟨b61,p61,w60⟩ := loadWord he ha (i := ⟨60,by decide⟩) p60 28 96 96 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 96) (by decide) hj) (by decide)
  have p61 : At a.preset e b61 s61 61 := p61
  let s62 := aluCpu s61 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b62,p62,w61⟩ := loadWord he ha (i := ⟨61,by decide⟩) p61 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p62 : At a.preset e b62 s62 62 := p62
  let s63 := aluCpu s62 28 (get s62 28 ^^^ get s62 29)
  obtain ⟨b63,p63,w62⟩ := liftALU (i := ⟨62,by decide⟩) p62
    (retireXor _ _ p62.core.agrees p62.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s62 (atIns a.preset 62) = s63 from rfl)
  have p63 : At a.preset e b63 s63 63 := p63
  let s64 := aluCpu s63 29 (addr (u64At ref (a.view+88)))
  obtain ⟨b64,p64,w63⟩ := loadWord he ha (i := ⟨63,by decide⟩) p63 29 88 88 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 88) (by decide) hj) (by decide)
  have p64 : At a.preset e b64 s64 64 := p64
  let s65 := aluCpu s64 28 (get s64 28 &&& get s64 29)
  obtain ⟨b65,p65,w64⟩ := liftALU (i := ⟨64,by decide⟩) p64
    (retireAnd _ _ p64.core.agrees p64.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s64 (atIns a.preset 64) = s65 from rfl)
  have p65 : At a.preset e b65 s65 65 := p65
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w60 w61) w62) w63) w64)
  refine ⟨b65,s65,p65,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s61,s62,s63,s64,s65,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s61,s62,s63,s64,s65,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
