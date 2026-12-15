import LanternProofs.RISCV64.lantern_parent_room.Consolidations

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

def buildersTrace (e : Env) (a : Args) :=
  [readEvent e 38 (a.view+48),
   readEvent e 39 (a.view+64),
   quietEvent e 40,
   quietEvent e 41,
   readEvent e 42 (a.view+56),
   readEvent e 43 (a.view+112),
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49,
   quietEvent e 50]

theorem doBuilders {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b38 : SailMachine} {s38 : CPU}
    (p38 : At a.preset e b38 s38 38)
    (hi : get s38 6 = test3 ref a) :
    ∃ b t, At a.preset e b t 51 ∧
      get t 6 = test4 ref a ∧
      Fragment e b38 s38 b t (buildersTrace e a) := by
  let s39 := aluCpu s38 29 (addr (u64At ref (a.view+48)))
  obtain ⟨b39,p39,w38⟩ := loadWord he ha (i := ⟨38,by decide⟩) p38 29 48 48 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 48) (by decide) hj) (by decide)
  have p39 : At a.preset e b39 s39 39 := p39
  let s40 := aluCpu s39 28 (addr (u64At ref (a.view+64)))
  obtain ⟨b40,p40,w39⟩ := loadWord he ha (i := ⟨39,by decide⟩) p39 28 64 64 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 64) (by decide) hj) (by decide)
  have p40 : At a.preset e b40 s40 40 := p40
  let s41 := aluCpu s40 28 (get s40 28 - get s40 29)
  obtain ⟨b41,p41,w40⟩ := liftALU (i := ⟨40,by decide⟩) p40
    (retireSub _ _ p40.core.agrees p40.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s40 (atIns a.preset 40) = s41 from rfl)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 28 (get s41 28 >>> 3)
  obtain ⟨b42,p42,w41⟩ := liftALU (i := ⟨41,by decide⟩) p41
    (retireSrl _ _ p41.core.agrees p41.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s41 (atIns a.preset 41) = s42 from rfl)
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 30 (addr (u64At ref (a.view+56)))
  obtain ⟨b43,p43,w42⟩ := loadWord he ha (i := ⟨42,by decide⟩) p42 30 56 56 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 56) (by decide) hj) (by decide)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 29 (addr (u64At ref (a.view+112)))
  obtain ⟨b44,p44,w43⟩ := loadWord he ha (i := ⟨43,by decide⟩) p43 29 112 112 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 112) (by decide) hj) (by decide)
  have p44 : At a.preset e b44 s44 44 := p44
  let s45 := aluCpu s44 30 (get s44 30 + get s44 29)
  obtain ⟨b45,p45,w44⟩ := liftALU (i := ⟨44,by decide⟩) p44
    (retireAdd _ _ p44.core.agrees p44.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s44 (atIns a.preset 44) = s45 from rfl)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 29 (get s45 30)
  obtain ⟨b46,p46,w45⟩ := liftALU (i := ⟨45,by decide⟩) p45
    (retireAddi _ _ p45.core.agrees p45.core.board 29 30 0) rfl rfl 29 _ (by decide)
    (show cpuStep s45 (atIns a.preset 45) = s46 from by change aluCpu s45 29 (get s45 30+0#64) = s46;rw [BitVec.add_zero])
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 30 (get s46 30 <<< 1)
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireSll _ _ p46.core.agrees p46.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from rfl)
  have p47 : At a.preset e b47 s47 47 := p47
  let s48 := aluCpu s47 30 (get s47 30 + get s47 29)
  obtain ⟨b48,p48,w47⟩ := liftALU (i := ⟨47,by decide⟩) p47
    (retireAdd _ _ p47.core.agrees p47.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s47 (atIns a.preset 47) = s48 from rfl)
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 30 (get s48 30 <<< 2)
  obtain ⟨b49,p49,w48⟩ := liftALU (i := ⟨48,by decide⟩) p48
    (retireSll _ _ p48.core.agrees p48.core.board 30 30 2) rfl rfl 30 _ (by decide)
    (show cpuStep s48 (atIns a.preset 48) = s49 from rfl)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 28 (get s49 28 - get s49 30)
  obtain ⟨b50,p50,w49⟩ := liftALU (i := ⟨49,by decide⟩) p49
    (retireSub _ _ p49.core.agrees p49.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s49 (atIns a.preset 49) = s50 from rfl)
  have p50 : At a.preset e b50 s50 50 := p50
  let s51 := aluCpu s50 6 (get s50 6 ||| get s50 28)
  obtain ⟨b51,p51,w50⟩ := liftALU (i := ⟨50,by decide⟩) p50
    (retireOr _ _ p50.core.agrees p50.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s50 (atIns a.preset 50) = s51 from rfl)
  have p51 : At a.preset e b51 s51 51 := p51
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w38 w39) w40) w41) w42) w43) w44) w45) w46) w47) w48) w49) w50)
  refine ⟨b51,s51,p51,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,hi,test4,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_parent_room
