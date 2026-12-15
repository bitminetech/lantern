import LanternProofs.RISCV64.lantern_block_scratch.LoadPayload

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

def payloadTrace (e : Env) (_a : Args) :=
  [quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43,
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49,
   quietEvent e 50,
   quietEvent e 51,
   quietEvent e 52,
   quietEvent e 53]

theorem doPayload {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (_he : Entry ref a) (_ha : admitted e ref a) {b40 : SailMachine} {s40 : CPU}
    (p40 : At a.preset e b40 s40 40)
    (hi : get s40 6 = test2 ref a)
    (hb : get s40 28 = addr (field ref a 32)) :
    ∃ b t, At a.preset e b t 54 ∧
      get t 6 = test3 ref a ∧
      Fragment e b40 s40 b t (payloadTrace e a) := by
  let s41 := aluCpu s40 29 (get s40 28)
  obtain ⟨b41,p41,w40⟩ := liftALU (i := ⟨40,by decide⟩) p40
    (retireAddi _ _ p40.core.agrees p40.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s40 (atIns a.preset 40) = s41 from by change aluCpu s40 29 (get s40 28+0#64) = s41;rw [BitVec.add_zero])
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 29 (get s41 29 - get s41 6)
  obtain ⟨b42,p42,w41⟩ := liftALU (i := ⟨41,by decide⟩) p41
    (retireSub _ _ p41.core.agrees p41.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s41 (atIns a.preset 41) = s42 from rfl)
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 31 (0)
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireAddi _ _ p42.core.agrees p42.core.board 31 0 0) rfl rfl 31 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 31 (get s43 31 - 1)
  obtain ⟨b44,p44,w43⟩ := liftALU (i := ⟨43,by decide⟩) p43
    (retireAddi _ _ p43.core.agrees p43.core.board 31 31 (-1)) rfl rfl 31 _ (by decide)
    (show cpuStep s43 (atIns a.preset 43) = s44 from by change aluCpu s43 31 (get s43 31+(-1#64)) = s44;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p44 : At a.preset e b44 s44 44 := p44
  let s45 := aluCpu s44 31 (get s44 31 - get s44 28)
  obtain ⟨b45,p45,w44⟩ := liftALU (i := ⟨44,by decide⟩) p44
    (retireSub _ _ p44.core.agrees p44.core.board 31 31 28) rfl rfl 31 _ (by decide)
    (show cpuStep s44 (atIns a.preset 44) = s45 from rfl)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 28 (get s45 6)
  obtain ⟨b46,p46,w45⟩ := liftALU (i := ⟨45,by decide⟩) p45
    (retireAddi _ _ p45.core.agrees p45.core.board 28 6 0) rfl rfl 28 _ (by decide)
    (show cpuStep s45 (atIns a.preset 45) = s46 from by change aluCpu s45 28 (get s45 6+0#64) = s46;rw [BitVec.add_zero])
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 28 (get s46 28 ||| get s46 31)
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireOr _ _ p46.core.agrees p46.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from rfl)
  have p47 : At a.preset e b47 s47 47 := p47
  let s48 := aluCpu s47 28 (get s47 28 &&& get s47 29)
  obtain ⟨b48,p48,w47⟩ := liftALU (i := ⟨47,by decide⟩) p47
    (retireAnd _ _ p47.core.agrees p47.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s47 (atIns a.preset 47) = s48 from rfl)
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 31 (get s48 31 &&& get s48 6)
  obtain ⟨b49,p49,w48⟩ := liftALU (i := ⟨48,by decide⟩) p48
    (retireAnd _ _ p48.core.agrees p48.core.board 31 31 6) rfl rfl 31 _ (by decide)
    (show cpuStep s48 (atIns a.preset 48) = s49 from rfl)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 28 (get s49 28 ||| get s49 31)
  obtain ⟨b50,p50,w49⟩ := liftALU (i := ⟨49,by decide⟩) p49
    (retireOr _ _ p49.core.agrees p49.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s49 (atIns a.preset 49) = s50 from rfl)
  have p50 : At a.preset e b50 s50 50 := p50
  let s51 := aluCpu s50 28 (get s50 28 >>> 63)
  obtain ⟨b51,p51,w50⟩ := liftALU (i := ⟨50,by decide⟩) p50
    (retireSrl _ _ p50.core.agrees p50.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s50 (atIns a.preset 50) = s51 from rfl)
  have p51 : At a.preset e b51 s51 51 := p51
  let s52 := aluCpu s51 28 (get s51 28 - 1)
  obtain ⟨b52,p52,w51⟩ := liftALU (i := ⟨51,by decide⟩) p51
    (retireAddi _ _ p51.core.agrees p51.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s51 (atIns a.preset 51) = s52 from by change aluCpu s51 28 (get s51 28+(-1#64)) = s52;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p52 : At a.preset e b52 s52 52 := p52
  let s53 := aluCpu s52 29 (get s52 29 &&& get s52 28)
  obtain ⟨b53,p53,w52⟩ := liftALU (i := ⟨52,by decide⟩) p52
    (retireAnd _ _ p52.core.agrees p52.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s52 (atIns a.preset 52) = s53 from rfl)
  have p53 : At a.preset e b53 s53 53 := p53
  let s54 := aluCpu s53 6 (get s53 6 + get s53 29)
  obtain ⟨b54,p54,w53⟩ := liftALU (i := ⟨53,by decide⟩) p53
    (retireAdd _ _ p53.core.agrees p53.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s53 (atIns a.preset 53) = s54 from rfl)
  have p54 : At a.preset e b54 s54 54 := p54
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w40 w41) w42) w43) w44) w45) w46) w47) w48) w49) w50) w51) w52) w53)
  refine ⟨b54,s54,p54,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,hi,hb,test3,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
