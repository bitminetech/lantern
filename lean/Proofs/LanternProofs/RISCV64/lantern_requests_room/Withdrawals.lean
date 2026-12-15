import LanternProofs.RISCV64.lantern_requests_room.Deposits

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_requests_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom

set_option maxHeartbeats 4000000

def withdrawalsTrace (e : Env) (a : Args) :=
  [readEvent e 18 (a.view+16),
   readEvent e 19 (a.view+32),
   quietEvent e 20,
   quietEvent e 21,
   readEvent e 22 (a.view+24),
   readEvent e 23 (a.view+88),
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29]

theorem doWithdrawals {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b18 : SailMachine} {s18 : CPU}
    (p18 : At a.preset e b18 s18 18)
    (hi : get s18 6 = test1 ref a) :
    ∃ b t, At a.preset e b t 30 ∧
      get t 6 = test2 ref a ∧
      Fragment e b18 s18 b t (withdrawalsTrace e a) := by
  let s19 := aluCpu s18 29 (addr (u64At ref (a.view+16)))
  obtain ⟨b19,p19,w18⟩ := loadWord he ha (i := ⟨18,by decide⟩) p18 29 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 28 (addr (u64At ref (a.view+32)))
  obtain ⟨b20,p20,w19⟩ := loadWord he ha (i := ⟨19,by decide⟩) p19 28 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 28 (get s20 28 - get s20 29)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireSub _ _ p20.core.agrees p20.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 28 (get s21 28 >>> 3)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireSrl _ _ p21.core.agrees p21.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 30 (addr (u64At ref (a.view+24)))
  obtain ⟨b23,p23,w22⟩ := loadWord he ha (i := ⟨22,by decide⟩) p22 30 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 29 (addr (u64At ref (a.view+88)))
  obtain ⟨b24,p24,w23⟩ := loadWord he ha (i := ⟨23,by decide⟩) p23 29 88 88 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 88) (by decide) hj) (by decide)
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 30 (get s24 30 + get s24 29)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireAdd _ _ p24.core.agrees p24.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 29 (get s25 30)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireAddi _ _ p25.core.agrees p25.core.board 29 30 0) rfl rfl 29 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from by change aluCpu s25 29 (get s25 30+0#64) = s26;rw [BitVec.add_zero])
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 30 (get s26 30 <<< 1)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireSll _ _ p26.core.agrees p26.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 30 (get s27 30 + get s27 29)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireAdd _ _ p27.core.agrees p27.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 28 (get s28 28 - get s28 30)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireSub _ _ p28.core.agrees p28.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 6 (get s29 6 ||| get s29 28)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireOr _ _ p29.core.agrees p29.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w18 w19) w20) w21) w22) w23) w24) w25) w26) w27) w28) w29)
  refine ⟨b30,s30,p30,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,hi,test2,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_requests_room
