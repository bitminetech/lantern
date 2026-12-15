import LanternProofs.RISCV64.lantern_block_scratch.LoadTransactions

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

def transactionsTrace (e : Env) (_a : Args) :=
  [quietEvent e 57,
   quietEvent e 58,
   quietEvent e 59,
   quietEvent e 60,
   quietEvent e 61,
   quietEvent e 62,
   quietEvent e 63,
   quietEvent e 64,
   quietEvent e 65,
   quietEvent e 66,
   quietEvent e 67,
   quietEvent e 68,
   quietEvent e 69,
   quietEvent e 70]

theorem doTransactions {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (_ha : admitted e ref a) {b57 : SailMachine} {s57 : CPU}
    (p57 : At a.preset e b57 s57 57)
    (hi : get s57 6 = test3 ref a)
    (hb : get s57 28 = addr (field ref a 40) + addr (field ref a 48)) :
    ∃ b t, At a.preset e b t 71 ∧
      get t 6 = addr (Lantern.Reference.BlockScratch.ref ref a) ∧
      Fragment e b57 s57 b t (transactionsTrace e a) := by
  let s58 := aluCpu s57 29 (get s57 28)
  obtain ⟨b58,p58,w57⟩ := liftALU (i := ⟨57,by decide⟩) p57
    (retireAddi _ _ p57.core.agrees p57.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s57 (atIns a.preset 57) = s58 from by change aluCpu s57 29 (get s57 28+0#64) = s58;rw [BitVec.add_zero])
  have p58 : At a.preset e b58 s58 58 := p58
  let s59 := aluCpu s58 29 (get s58 29 - get s58 6)
  obtain ⟨b59,p59,w58⟩ := liftALU (i := ⟨58,by decide⟩) p58
    (retireSub _ _ p58.core.agrees p58.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s58 (atIns a.preset 58) = s59 from rfl)
  have p59 : At a.preset e b59 s59 59 := p59
  let s60 := aluCpu s59 31 (0)
  obtain ⟨b60,p60,w59⟩ := liftALU (i := ⟨59,by decide⟩) p59
    (retireAddi _ _ p59.core.agrees p59.core.board 31 0 0) rfl rfl 31 _ (by decide)
    (show cpuStep s59 (atIns a.preset 59) = s60 from rfl)
  have p60 : At a.preset e b60 s60 60 := p60
  let s61 := aluCpu s60 31 (get s60 31 - 1)
  obtain ⟨b61,p61,w60⟩ := liftALU (i := ⟨60,by decide⟩) p60
    (retireAddi _ _ p60.core.agrees p60.core.board 31 31 (-1)) rfl rfl 31 _ (by decide)
    (show cpuStep s60 (atIns a.preset 60) = s61 from by change aluCpu s60 31 (get s60 31+(-1#64)) = s61;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p61 : At a.preset e b61 s61 61 := p61
  let s62 := aluCpu s61 31 (get s61 31 - get s61 28)
  obtain ⟨b62,p62,w61⟩ := liftALU (i := ⟨61,by decide⟩) p61
    (retireSub _ _ p61.core.agrees p61.core.board 31 31 28) rfl rfl 31 _ (by decide)
    (show cpuStep s61 (atIns a.preset 61) = s62 from rfl)
  have p62 : At a.preset e b62 s62 62 := p62
  let s63 := aluCpu s62 28 (get s62 6)
  obtain ⟨b63,p63,w62⟩ := liftALU (i := ⟨62,by decide⟩) p62
    (retireAddi _ _ p62.core.agrees p62.core.board 28 6 0) rfl rfl 28 _ (by decide)
    (show cpuStep s62 (atIns a.preset 62) = s63 from by change aluCpu s62 28 (get s62 6+0#64) = s63;rw [BitVec.add_zero])
  have p63 : At a.preset e b63 s63 63 := p63
  let s64 := aluCpu s63 28 (get s63 28 ||| get s63 31)
  obtain ⟨b64,p64,w63⟩ := liftALU (i := ⟨63,by decide⟩) p63
    (retireOr _ _ p63.core.agrees p63.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s63 (atIns a.preset 63) = s64 from rfl)
  have p64 : At a.preset e b64 s64 64 := p64
  let s65 := aluCpu s64 28 (get s64 28 &&& get s64 29)
  obtain ⟨b65,p65,w64⟩ := liftALU (i := ⟨64,by decide⟩) p64
    (retireAnd _ _ p64.core.agrees p64.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s64 (atIns a.preset 64) = s65 from rfl)
  have p65 : At a.preset e b65 s65 65 := p65
  let s66 := aluCpu s65 31 (get s65 31 &&& get s65 6)
  obtain ⟨b66,p66,w65⟩ := liftALU (i := ⟨65,by decide⟩) p65
    (retireAnd _ _ p65.core.agrees p65.core.board 31 31 6) rfl rfl 31 _ (by decide)
    (show cpuStep s65 (atIns a.preset 65) = s66 from rfl)
  have p66 : At a.preset e b66 s66 66 := p66
  let s67 := aluCpu s66 28 (get s66 28 ||| get s66 31)
  obtain ⟨b67,p67,w66⟩ := liftALU (i := ⟨66,by decide⟩) p66
    (retireOr _ _ p66.core.agrees p66.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s66 (atIns a.preset 66) = s67 from rfl)
  have p67 : At a.preset e b67 s67 67 := p67
  let s68 := aluCpu s67 28 (get s67 28 >>> 63)
  obtain ⟨b68,p68,w67⟩ := liftALU (i := ⟨67,by decide⟩) p67
    (retireSrl _ _ p67.core.agrees p67.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s67 (atIns a.preset 67) = s68 from rfl)
  have p68 : At a.preset e b68 s68 68 := p68
  let s69 := aluCpu s68 28 (get s68 28 - 1)
  obtain ⟨b69,p69,w68⟩ := liftALU (i := ⟨68,by decide⟩) p68
    (retireAddi _ _ p68.core.agrees p68.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s68 (atIns a.preset 68) = s69 from by change aluCpu s68 28 (get s68 28+(-1#64)) = s69;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p69 : At a.preset e b69 s69 69 := p69
  let s70 := aluCpu s69 29 (get s69 29 &&& get s69 28)
  obtain ⟨b70,p70,w69⟩ := liftALU (i := ⟨69,by decide⟩) p69
    (retireAnd _ _ p69.core.agrees p69.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s69 (atIns a.preset 69) = s70 from rfl)
  have p70 : At a.preset e b70 s70 70 := p70
  let s71 := aluCpu s70 6 (get s70 6 + get s70 29)
  obtain ⟨b71,p71,w70⟩ := liftALU (i := ⟨70,by decide⟩) p70
    (retireAdd _ _ p70.core.agrees p70.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s70 (atIns a.preset 70) = s71 from rfl)
  have p71 : At a.preset e b71 s71 71 := p71
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w57 w58) w59) w60) w61) w62) w63) w64) w65) w66) w67) w68) w69) w70)
  refine ⟨b71,s71,p71,?_,all⟩
  · rw [← answer he,show ∀ v : Lantern.Reference.Address, addr v.toNat = v from fun _ => BitVec.ofNat_toNat ..]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,hi,hb,test4,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
