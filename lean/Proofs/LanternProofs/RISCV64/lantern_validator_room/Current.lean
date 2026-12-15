import LanternProofs.RISCV64.lantern_validator_room.Previous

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

def currentTrace (e : Env) (a : Args) :=
  [readEvent e 32 (a.view+72),
   readEvent e 33 (a.view+88),
   quietEvent e 34,
   readEvent e 35 (a.view+80),
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38,
   quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43]

theorem doCurrent {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b32 : SailMachine} {s32 : CPU}
    (p32 : At a.preset e b32 s32 32)
    (hi : get s32 6 = test3 ref a) :
    ∃ b t, At a.preset e b t 44 ∧
      get t 6 = test4 ref a ∧
      Fragment e b32 s32 b t (currentTrace e a) := by
  let s33 := aluCpu s32 29 (addr (u64At ref (a.view+72)))
  obtain ⟨b33,p33,w32⟩ := loadWord he ha (i := ⟨32,by decide⟩) p32 29 72 72 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 72) (by decide) hj) (by decide)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 28 (addr (u64At ref (a.view+88)))
  obtain ⟨b34,p34,w33⟩ := loadWord he ha (i := ⟨33,by decide⟩) p33 28 88 88 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 88) (by decide) hj) (by decide)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 28 (get s34 28 - get s34 29)
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireSub _ _ p34.core.agrees p34.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from rfl)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 29 (addr (u64At ref (a.view+80)))
  obtain ⟨b36,p36,w35⟩ := loadWord he ha (i := ⟨35,by decide⟩) p35 29 80 80 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 80) (by decide) hj) (by decide)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 28 (get s36 28 - get s36 29)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireSub _ _ p36.core.agrees p36.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 29 (get s37 6)
  obtain ⟨b38,p38,w37⟩ := liftALU (i := ⟨37,by decide⟩) p37
    (retireAddi _ _ p37.core.agrees p37.core.board 29 6 0) rfl rfl 29 _ (by decide)
    (show cpuStep s37 (atIns a.preset 37) = s38 from by change aluCpu s37 29 (get s37 6+0#64) = s38;rw [BitVec.add_zero])
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 29 (get s38 29 - get s38 28)
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireSub _ _ p38.core.agrees p38.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  let s40 := aluCpu s39 28 (get s39 28 ||| get s39 29)
  obtain ⟨b40,p40,w39⟩ := liftALU (i := ⟨39,by decide⟩) p39
    (retireOr _ _ p39.core.agrees p39.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s39 (atIns a.preset 39) = s40 from rfl)
  have p40 : At a.preset e b40 s40 40 := p40
  let s41 := aluCpu s40 28 (get s40 28 >>> 63)
  obtain ⟨b41,p41,w40⟩ := liftALU (i := ⟨40,by decide⟩) p40
    (retireSrl _ _ p40.core.agrees p40.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s40 (atIns a.preset 40) = s41 from rfl)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 28 (get s41 28 - 1)
  obtain ⟨b42,p42,w41⟩ := liftALU (i := ⟨41,by decide⟩) p41
    (retireAddi _ _ p41.core.agrees p41.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s41 (atIns a.preset 41) = s42 from by change aluCpu s41 28 (get s41 28+(-1#64)) = s42;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 29 (get s42 29 &&& get s42 28)
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireAnd _ _ p42.core.agrees p42.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 6 (get s43 6 - get s43 29)
  obtain ⟨b44,p44,w43⟩ := liftALU (i := ⟨43,by decide⟩) p43
    (retireSub _ _ p43.core.agrees p43.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s43 (atIns a.preset 43) = s44 from rfl)
  have p44 : At a.preset e b44 s44 44 := p44
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w32 w33) w34) w35) w36) w37) w38) w39) w40) w41) w42) w43)
  refine ⟨b44,s44,p44,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,hi,test4,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.RISCV64.lantern_validator_room
