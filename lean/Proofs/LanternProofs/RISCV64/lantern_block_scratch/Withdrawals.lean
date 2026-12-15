import LanternProofs.RISCV64.lantern_block_scratch.LoadWithdrawals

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

def withdrawalsTrace (e : Env) (_a : Args) :=
  [quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31,
   quietEvent e 32,
   quietEvent e 33,
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38]

theorem doWithdrawals {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (_he : Entry ref a) (_ha : admitted e ref a) {b25 : SailMachine} {s25 : CPU}
    (p25 : At a.preset e b25 s25 25)
    (hi : get s25 6 = test1 ref a)
    (hb : get s25 28 = addr (field ref a 24)) :
    ∃ b t, At a.preset e b t 39 ∧
      get t 6 = test2 ref a ∧
      Fragment e b25 s25 b t (withdrawalsTrace e a) := by
  let s26 := aluCpu s25 29 (get s25 28)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireAddi _ _ p25.core.agrees p25.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from by change aluCpu s25 29 (get s25 28+0#64) = s26;rw [BitVec.add_zero])
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 29 (get s26 29 - get s26 6)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireSub _ _ p26.core.agrees p26.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 31 (0)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireAddi _ _ p27.core.agrees p27.core.board 31 0 0) rfl rfl 31 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 31 (get s28 31 - 1)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireAddi _ _ p28.core.agrees p28.core.board 31 31 (-1)) rfl rfl 31 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from by change aluCpu s28 31 (get s28 31+(-1#64)) = s29;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 31 (get s29 31 - get s29 28)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireSub _ _ p29.core.agrees p29.core.board 31 31 28) rfl rfl 31 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 28 (get s30 6)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireAddi _ _ p30.core.agrees p30.core.board 28 6 0) rfl rfl 28 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from by change aluCpu s30 28 (get s30 6+0#64) = s31;rw [BitVec.add_zero])
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 28 (get s31 28 ||| get s31 31)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireOr _ _ p31.core.agrees p31.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from rfl)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 28 (get s32 28 &&& get s32 29)
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireAnd _ _ p32.core.agrees p32.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 31 (get s33 31 &&& get s33 6)
  obtain ⟨b34,p34,w33⟩ := liftALU (i := ⟨33,by decide⟩) p33
    (retireAnd _ _ p33.core.agrees p33.core.board 31 31 6) rfl rfl 31 _ (by decide)
    (show cpuStep s33 (atIns a.preset 33) = s34 from rfl)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 28 (get s34 28 ||| get s34 31)
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireOr _ _ p34.core.agrees p34.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from rfl)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 28 (get s35 28 >>> 63)
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireSrl _ _ p35.core.agrees p35.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from rfl)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 28 (get s36 28 - 1)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireAddi _ _ p36.core.agrees p36.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from by change aluCpu s36 28 (get s36 28+(-1#64)) = s37;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 29 (get s37 29 &&& get s37 28)
  obtain ⟨b38,p38,w37⟩ := liftALU (i := ⟨37,by decide⟩) p37
    (retireAnd _ _ p37.core.agrees p37.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s37 (atIns a.preset 37) = s38 from rfl)
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 6 (get s38 6 + get s38 29)
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireAdd _ _ p38.core.agrees p38.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w25 w26) w27) w28) w29) w30) w31) w32) w33) w34) w35) w36) w37) w38)
  refine ⟨b39,s39,p39,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,test2,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
