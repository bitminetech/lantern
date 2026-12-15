import LanternProofs.RISCV64.lantern_validator_room.Balances

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_validator_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ValidatorRoom

set_option maxHeartbeats 4000000

def previousTrace (e : Env) (a : Args) :=
  [readEvent e 20 (a.view+48),
   readEvent e 21 (a.view+64),
   quietEvent e 22,
   readEvent e 23 (a.view+56),
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31]

theorem doPrevious {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b20 : SailMachine} {s20 : CPU}
    (p20 : At a.preset e b20 s20 20)
    (hi : get s20 6 = test2 ref a) :
    ∃ b t, At a.preset e b t 32 ∧
      get t 6 = test3 ref a ∧
      Fragment e b20 s20 b t (previousTrace e a) := by
  let s21 := aluCpu s20 29 (addr (u64At ref (a.view+48)))
  obtain ⟨b21,p21,w20⟩ := loadWord he ha (i := ⟨20,by decide⟩) p20 29 48 48 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 48) (by decide) hj) (by decide)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 28 (addr (u64At ref (a.view+64)))
  obtain ⟨b22,p22,w21⟩ := loadWord he ha (i := ⟨21,by decide⟩) p21 28 64 64 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 64) (by decide) hj) (by decide)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 28 (get s22 28 - get s22 29)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireSub _ _ p22.core.agrees p22.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 29 (addr (u64At ref (a.view+56)))
  obtain ⟨b24,p24,w23⟩ := loadWord he ha (i := ⟨23,by decide⟩) p23 29 56 56 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 56) (by decide) hj) (by decide)
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 28 (get s24 28 - get s24 29)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSub _ _ p24.core.agrees p24.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 29 (get s25 6)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireAddi _ _ p25.core.agrees p25.core.board 29 6 0) rfl rfl 29 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from by change aluCpu s25 29 (get s25 6+0#64) = s26;rw [BitVec.add_zero])
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 29 (get s26 29 - get s26 28)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireSub _ _ p26.core.agrees p26.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 28 (get s27 28 ||| get s27 29)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireOr _ _ p27.core.agrees p27.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 28 (get s28 28 >>> 63)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireSrl _ _ p28.core.agrees p28.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 28 (get s29 28 - 1)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireAddi _ _ p29.core.agrees p29.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from by change aluCpu s29 28 (get s29 28+(-1#64)) = s30;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 29 (get s30 29 &&& get s30 28)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireAnd _ _ p30.core.agrees p30.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from rfl)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 6 (get s31 6 - get s31 29)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireSub _ _ p31.core.agrees p31.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from rfl)
  have p32 : At a.preset e b32 s32 32 := p32
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w20 w21) w22) w23) w24) w25) w26) w27) w28) w29) w30) w31)
  refine ⟨b32,s32,p32,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,hi,test3,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.RISCV64.lantern_validator_room
