import LanternProofs.RISCV64.lantern_parent_room.Withdrawals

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

def consolidationsTrace (e : Env) (a : Args) :=
  [readEvent e 28 (a.view+32),
   readEvent e 29 (a.view+48),
   quietEvent e 30,
   quietEvent e 31,
   readEvent e 32 (a.view+40),
   readEvent e 33 (a.view+104),
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36,
   quietEvent e 37]

theorem doConsolidations {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b28 : SailMachine} {s28 : CPU}
    (p28 : At a.preset e b28 s28 28)
    (hi : get s28 6 = test2 ref a) :
    ∃ b t, At a.preset e b t 38 ∧
      get t 6 = test3 ref a ∧
      Fragment e b28 s28 b t (consolidationsTrace e a) := by
  let s29 := aluCpu s28 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b29,p29,w28⟩ := loadWord he ha (i := ⟨28,by decide⟩) p28 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 28 (addr (u64At ref (a.view+48)))
  obtain ⟨b30,p30,w29⟩ := loadWord he ha (i := ⟨29,by decide⟩) p29 28 48 48 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 48) (by decide) hj) (by decide)
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 28 (get s30 28 - get s30 29)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireSub _ _ p30.core.agrees p30.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from rfl)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 28 (get s31 28 >>> 3)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireSrl _ _ p31.core.agrees p31.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from rfl)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 30 (addr (u64At ref (a.view+40)))
  obtain ⟨b33,p33,w32⟩ := loadWord he ha (i := ⟨32,by decide⟩) p32 30 40 40 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 40) (by decide) hj) (by decide)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 29 (addr (u64At ref (a.view+104)))
  obtain ⟨b34,p34,w33⟩ := loadWord he ha (i := ⟨33,by decide⟩) p33 29 104 104 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 104) (by decide) hj) (by decide)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 30 (get s34 30 + get s34 29)
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireAdd _ _ p34.core.agrees p34.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from rfl)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 30 (get s35 30 <<< 1)
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireSll _ _ p35.core.agrees p35.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from rfl)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 28 (get s36 28 - get s36 30)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireSub _ _ p36.core.agrees p36.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 6 (get s37 6 ||| get s37 28)
  obtain ⟨b38,p38,w37⟩ := liftALU (i := ⟨37,by decide⟩) p37
    (retireOr _ _ p37.core.agrees p37.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s37 (atIns a.preset 37) = s38 from rfl)
  have p38 : At a.preset e b38 s38 38 := p38
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w28 w29) w30) w31) w32) w33) w34) w35) w36) w37)
  refine ⟨b38,s38,p38,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,hi,test3,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_parent_room
