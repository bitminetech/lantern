import LanternProofs.RISCV64.lantern_parent_room.Builders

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

def pendingTrace (e : Env) (a : Args) :=
  [readEvent e 51 (a.view+64),
   readEvent e 52 (a.view+80),
   quietEvent e 53,
   quietEvent e 54,
   readEvent e 55 (a.view+72),
   quietEvent e 56,
   quietEvent e 57,
   quietEvent e 58,
   quietEvent e 59,
   quietEvent e 60,
   quietEvent e 61,
   quietEvent e 62]

theorem doPending {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b51 : SailMachine} {s51 : CPU}
    (p51 : At a.preset e b51 s51 51)
    (hi : get s51 6 = test4 ref a) :
    ∃ b t, At a.preset e b t 63 ∧
      get t 6 = addr (Lantern.Reference.ParentRoom.ref ref a) ∧
      Fragment e b51 s51 b t (pendingTrace e a) := by
  let s52 := aluCpu s51 29 (addr (u64At ref (a.view+64)))
  obtain ⟨b52,p52,w51⟩ := loadWord he ha (i := ⟨51,by decide⟩) p51 29 64 64 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 64) (by decide) hj) (by decide)
  have p52 : At a.preset e b52 s52 52 := p52
  let s53 := aluCpu s52 28 (addr (u64At ref (a.view+80)))
  obtain ⟨b53,p53,w52⟩ := loadWord he ha (i := ⟨52,by decide⟩) p52 28 80 80 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 80) (by decide) hj) (by decide)
  have p53 : At a.preset e b53 s53 53 := p53
  let s54 := aluCpu s53 28 (get s53 28 - get s53 29)
  obtain ⟨b54,p54,w53⟩ := liftALU (i := ⟨53,by decide⟩) p53
    (retireSub _ _ p53.core.agrees p53.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s53 (atIns a.preset 53) = s54 from rfl)
  have p54 : At a.preset e b54 s54 54 := p54
  let s55 := aluCpu s54 28 (get s54 28 >>> 3)
  obtain ⟨b55,p55,w54⟩ := liftALU (i := ⟨54,by decide⟩) p54
    (retireSrl _ _ p54.core.agrees p54.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s54 (atIns a.preset 54) = s55 from rfl)
  have p55 : At a.preset e b55 s55 55 := p55
  let s56 := aluCpu s55 30 (addr (u64At ref (a.view+72)))
  obtain ⟨b56,p56,w55⟩ := loadWord he ha (i := ⟨55,by decide⟩) p55 30 72 72 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 72) (by decide) hj) (by decide)
  have p56 : At a.preset e b56 s56 56 := p56
  let s57 := aluCpu s56 30 (get s56 30 + 1)
  obtain ⟨b57,p57,w56⟩ := liftALU (i := ⟨56,by decide⟩) p56
    (retireAddi _ _ p56.core.agrees p56.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s56 (atIns a.preset 56) = s57 from rfl)
  have p57 : At a.preset e b57 s57 57 := p57
  let s58 := aluCpu s57 29 (get s57 30)
  obtain ⟨b58,p58,w57⟩ := liftALU (i := ⟨57,by decide⟩) p57
    (retireAddi _ _ p57.core.agrees p57.core.board 29 30 0) rfl rfl 29 _ (by decide)
    (show cpuStep s57 (atIns a.preset 57) = s58 from by change aluCpu s57 29 (get s57 30+0#64) = s58;rw [BitVec.add_zero])
  have p58 : At a.preset e b58 s58 58 := p58
  let s59 := aluCpu s58 30 (get s58 30 <<< 2)
  obtain ⟨b59,p59,w58⟩ := liftALU (i := ⟨58,by decide⟩) p58
    (retireSll _ _ p58.core.agrees p58.core.board 30 30 2) rfl rfl 30 _ (by decide)
    (show cpuStep s58 (atIns a.preset 58) = s59 from rfl)
  have p59 : At a.preset e b59 s59 59 := p59
  let s60 := aluCpu s59 30 (get s59 30 + get s59 29)
  obtain ⟨b60,p60,w59⟩ := liftALU (i := ⟨59,by decide⟩) p59
    (retireAdd _ _ p59.core.agrees p59.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s59 (atIns a.preset 59) = s60 from rfl)
  have p60 : At a.preset e b60 s60 60 := p60
  let s61 := aluCpu s60 28 (get s60 28 - get s60 30)
  obtain ⟨b61,p61,w60⟩ := liftALU (i := ⟨60,by decide⟩) p60
    (retireSub _ _ p60.core.agrees p60.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s60 (atIns a.preset 60) = s61 from rfl)
  have p61 : At a.preset e b61 s61 61 := p61
  let s62 := aluCpu s61 6 (get s61 6 ||| get s61 28)
  obtain ⟨b62,p62,w61⟩ := liftALU (i := ⟨61,by decide⟩) p61
    (retireOr _ _ p61.core.agrees p61.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s61 (atIns a.preset 61) = s62 from rfl)
  have p62 : At a.preset e b62 s62 62 := p62
  let s63 := aluCpu s62 6 (get s62 6 >>> 63)
  obtain ⟨b63,p63,w62⟩ := liftALU (i := ⟨62,by decide⟩) p62
    (retireSrl _ _ p62.core.agrees p62.core.board 6 6 63) rfl rfl 6 _ (by decide)
    (show cpuStep s62 (atIns a.preset 62) = s63 from rfl)
  have p63 : At a.preset e b63 s63 63 := p63
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w51 w52) w53) w54) w55) w56) w57) w58) w59) w60) w61) w62)
  refine ⟨b63,s63,p63,?_,all⟩
  · rw [← status he]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,hi,test5,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_parent_room
