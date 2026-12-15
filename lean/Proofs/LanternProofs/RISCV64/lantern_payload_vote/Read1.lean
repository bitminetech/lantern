import LanternProofs.RISCV64.lantern_payload_vote.Count0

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

def read1Trace (e : Env) (a : Args) :=
  [readEvent e 30 (a.view+80),
   readEvent e 31 (a.view+32),
   quietEvent e 32,
   readEvent e 33 (a.view+72),
   quietEvent e 34]

theorem doRead1 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b30 : SailMachine} {s30 : CPU}
    (p30 : At a.preset e b30 s30 30)
    (hi : get s30 6 = accumulate ref a 1) :
    ∃ b t, At a.preset e b t 35 ∧
      get t 28 = matching ref a 1 ∧
      get t 6 = accumulate ref a 1 ∧
      Fragment e b30 s30 b t (read1Trace e a) := by
  let s31 := aluCpu s30 28 (addr (u64At ref (a.view+80)))
  obtain ⟨b31,p31,w30⟩ := loadWord he ha (i := ⟨30,by decide⟩) p30 28 80 80 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 80) (by decide) hj) (by decide)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b32,p32,w31⟩ := loadWord he ha (i := ⟨31,by decide⟩) p31 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 28 (get s32 28 ^^^ get s32 29)
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireXor _ _ p32.core.agrees p32.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 29 (addr (u64At ref (a.view+72)))
  obtain ⟨b34,p34,w33⟩ := loadWord he ha (i := ⟨33,by decide⟩) p33 29 72 72 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 72) (by decide) hj) (by decide)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 28 (get s34 28 &&& get s34 29)
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireAnd _ _ p34.core.agrees p34.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from rfl)
  have p35 : At a.preset e b35 s35 35 := p35
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w30 w31) w32) w33) w34)
  refine ⟨b35,s35,p35,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s31,s32,s33,s34,s35,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s31,s32,s33,s34,s35,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
