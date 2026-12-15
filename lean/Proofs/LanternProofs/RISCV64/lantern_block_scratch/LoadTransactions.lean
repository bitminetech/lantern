import LanternProofs.RISCV64.lantern_block_scratch.Payload

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_block_scratch

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def loadtransactionsTrace (e : Env) (a : Args) :=
  [readEvent e 54 (a.view+40),
   readEvent e 55 (a.view+48),
   quietEvent e 56]

theorem doLoadTransactions {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b54 : SailMachine} {s54 : CPU}
    (p54 : At a.preset e b54 s54 54)
    (hi : get s54 6 = test3 ref a) :
    ∃ b t, At a.preset e b t 57 ∧
      get t 6 = test3 ref a ∧
      get t 28 = addr (field ref a 40) + addr (field ref a 48) ∧
      Fragment e b54 s54 b t (loadtransactionsTrace e a) := by
  let s55 := aluCpu s54 28 (addr (u64At ref (a.view+40)))
  obtain ⟨b55,p55,w54⟩ := loadWord he ha (i := ⟨54,by decide⟩) p54 28 40 40 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 40) (by decide) hj) (by decide)
  have p55 : At a.preset e b55 s55 55 := p55
  let s56 := aluCpu s55 29 (addr (u64At ref (a.view+48)))
  obtain ⟨b56,p56,w55⟩ := loadWord he ha (i := ⟨55,by decide⟩) p55 29 48 48 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 48) (by decide) hj) (by decide)
  have p56 : At a.preset e b56 s56 56 := p56
  let s57 := aluCpu s56 28 (get s56 28 + get s56 29)
  obtain ⟨b57,p57,w56⟩ := liftALU (i := ⟨56,by decide⟩) p56
    (retireAdd _ _ p56.core.agrees p56.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s56 (atIns a.preset 56) = s57 from rfl)
  have p57 : At a.preset e b57 s57 57 := p57
  have all := (fragmentAppend (fragmentAppend w54 w55) w56)
  refine ⟨b57,s57,p57,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s55,s56,s57,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s55,s56,s57,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
