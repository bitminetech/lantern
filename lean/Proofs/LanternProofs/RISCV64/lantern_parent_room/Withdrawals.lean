import LanternProofs.RISCV64.lantern_parent_room.Deposits

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_parent_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ParentRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ParentRoom

set_option maxHeartbeats 4000000

def withdrawalsTrace (e : Env) (a : Args) :=
  [readEvent e 16 (a.view+16),
   readEvent e 17 (a.view+32),
   quietEvent e 18,
   quietEvent e 19,
   readEvent e 20 (a.view+24),
   readEvent e 21 (a.view+96),
   quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27]

theorem doWithdrawals {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b16 : SailMachine} {s16 : CPU}
    (p16 : At a.preset e b16 s16 16)
    (hi : get s16 6 = test1 ref a) :
    ∃ b t, At a.preset e b t 28 ∧
      get t 6 = test2 ref a ∧
      Fragment e b16 s16 b t (withdrawalsTrace e a) := by
  let s17 := aluCpu s16 29 (addr (u64At ref (a.view+16)))
  obtain ⟨b17,p17,w16⟩ := loadWord he ha (i := ⟨16,by decide⟩) p16 29 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 28 (addr (u64At ref (a.view+32)))
  obtain ⟨b18,p18,w17⟩ := loadWord he ha (i := ⟨17,by decide⟩) p17 28 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 28 (get s18 28 - get s18 29)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireSub _ _ p18.core.agrees p18.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 28 (get s19 28 >>> 3)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireSrl _ _ p19.core.agrees p19.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 30 (addr (u64At ref (a.view+24)))
  obtain ⟨b21,p21,w20⟩ := loadWord he ha (i := ⟨20,by decide⟩) p20 30 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 29 (addr (u64At ref (a.view+96)))
  obtain ⟨b22,p22,w21⟩ := loadWord he ha (i := ⟨21,by decide⟩) p21 29 96 96 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 96) (by decide) hj) (by decide)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 30 (get s22 30 + get s22 29)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireAdd _ _ p22.core.agrees p22.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 29 (get s23 30)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAddi _ _ p23.core.agrees p23.core.board 29 30 0) rfl rfl 29 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from by change aluCpu s23 29 (get s23 30+0#64) = s24;rw [BitVec.add_zero])
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 30 (get s24 30 <<< 1)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSll _ _ p24.core.agrees p24.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 30 (get s25 30 + get s25 29)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireAdd _ _ p25.core.agrees p25.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from rfl)
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 28 (get s26 28 - get s26 30)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireSub _ _ p26.core.agrees p26.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 6 (get s27 6 ||| get s27 28)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireOr _ _ p27.core.agrees p27.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w16 w17) w18) w19) w20) w21) w22) w23) w24) w25) w26) w27)
  refine ⟨b28,s28,p28,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,hi,test2,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_parent_room
