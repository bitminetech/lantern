import LanternProofs.RISCV64.lantern_block_scratch.Attest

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

def loadwithdrawalsTrace (e : Env) (a : Args) :=
  [readEvent e 24 (a.view+24)]

theorem doLoadWithdrawals {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b24 : SailMachine} {s24 : CPU}
    (p24 : At a.preset e b24 s24 24)
    (hi : get s24 6 = test1 ref a) :
    ∃ b t, At a.preset e b t 25 ∧
      get t 6 = test1 ref a ∧
      get t 28 = addr (field ref a 24) ∧
      Fragment e b24 s24 b t (loadwithdrawalsTrace e a) := by
  let s25 := aluCpu s24 28 (addr (u64At ref (a.view+24)))
  obtain ⟨b25,p25,w24⟩ := loadWord he ha (i := ⟨24,by decide⟩) p24 28 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p25 : At a.preset e b25 s25 25 := p25
  have all := w24
  refine ⟨b25,s25,p25,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,hi,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,hi,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
