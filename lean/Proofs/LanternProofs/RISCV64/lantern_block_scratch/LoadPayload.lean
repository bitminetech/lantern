import LanternProofs.RISCV64.lantern_block_scratch.Withdrawals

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

def loadpayloadTrace (e : Env) (a : Args) :=
  [readEvent e 39 (a.view+32)]

theorem doLoadPayload {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b39 : SailMachine} {s39 : CPU}
    (p39 : At a.preset e b39 s39 39)
    (hi : get s39 6 = test2 ref a) :
    ∃ b t, At a.preset e b t 40 ∧
      get t 6 = test2 ref a ∧
      get t 28 = addr (field ref a 32) ∧
      Fragment e b39 s39 b t (loadpayloadTrace e a) := by
  let s40 := aluCpu s39 28 (addr (u64At ref (a.view+32)))
  obtain ⟨b40,p40,w39⟩ := loadWord he ha (i := ⟨39,by decide⟩) p39 28 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p40 : At a.preset e b40 s40 40 := p40
  have all := w39
  refine ⟨b40,s40,p40,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s40,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s40,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
