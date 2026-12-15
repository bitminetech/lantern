import LanternProofs.RISCV64.lantern_payload_vote.Count3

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

def read4Trace (e : Env) (a : Args) :=
  [readEvent e 120 (a.view+128),
   readEvent e 121 (a.view+32),
   quietEvent e 122,
   readEvent e 123 (a.view+120),
   quietEvent e 124]

theorem doRead4 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b120 : SailMachine} {s120 : CPU}
    (p120 : At a.preset e b120 s120 120)
    (hi : get s120 6 = accumulate ref a 4) :
    ∃ b t, At a.preset e b t 125 ∧
      get t 28 = matching ref a 4 ∧
      get t 6 = accumulate ref a 4 ∧
      Fragment e b120 s120 b t (read4Trace e a) := by
  let s121 := aluCpu s120 28 (addr (u64At ref (a.view+128)))
  obtain ⟨b121,p121,w120⟩ := loadWord he ha (i := ⟨120,by decide⟩) p120 28 128 128 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 128) (by decide) hj) (by decide)
  have p121 : At a.preset e b121 s121 121 := p121
  let s122 := aluCpu s121 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b122,p122,w121⟩ := loadWord he ha (i := ⟨121,by decide⟩) p121 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p122 : At a.preset e b122 s122 122 := p122
  let s123 := aluCpu s122 28 (get s122 28 ^^^ get s122 29)
  obtain ⟨b123,p123,w122⟩ := liftALU (i := ⟨122,by decide⟩) p122
    (retireXor _ _ p122.core.agrees p122.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s122 (atIns a.preset 122) = s123 from rfl)
  have p123 : At a.preset e b123 s123 123 := p123
  let s124 := aluCpu s123 29 (addr (u64At ref (a.view+120)))
  obtain ⟨b124,p124,w123⟩ := loadWord he ha (i := ⟨123,by decide⟩) p123 29 120 120 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 120) (by decide) hj) (by decide)
  have p124 : At a.preset e b124 s124 124 := p124
  let s125 := aluCpu s124 28 (get s124 28 &&& get s124 29)
  obtain ⟨b125,p125,w124⟩ := liftALU (i := ⟨124,by decide⟩) p124
    (retireAnd _ _ p124.core.agrees p124.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s124 (atIns a.preset 124) = s125 from rfl)
  have p125 : At a.preset e b125 s125 125 := p125
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w120 w121) w122) w123) w124)
  refine ⟨b125,s125,p125,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s121,s122,s123,s124,s125,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s121,s122,s123,s124,s125,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,matching,present,values] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
