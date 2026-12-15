import LanternProofs.RISCV64.lantern_payload_vote.Read2

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def group2Trace (e : Env) (a : Args) :=
  [quietEvent e 65,
   quietEvent e 66,
   readEvent e 67 (a.view+0),
   quietEvent e 68,
   quietEvent e 69,
   quietEvent e 70,
   quietEvent e 71,
   quietEvent e 72,
   readEvent e 73 (a.view+8),
   quietEvent e 74,
   quietEvent e 75,
   quietEvent e 76]

theorem doGroup2 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b65 : SailMachine} {s65 : CPU}
    (p65 : At a.preset e b65 s65 65)
    (hb : get s65 28 = matching ref a 2)
    (hi : get s65 6 = accumulate ref a 2) :
    ∃ b t, At a.preset e b t 77 ∧
      get t 28 = nibbles (matching ref a 2) ∧
      get t 6 = accumulate ref a 2 ∧
      Fragment e b65 s65 b t (group2Trace e a) := by
  let s66 := aluCpu s65 29 (get s65 28)
  obtain ⟨b66,p66,w65⟩ := liftALU (i := ⟨65,by decide⟩) p65
    (retireAddi _ _ p65.core.agrees p65.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s65 (atIns a.preset 65) = s66 from by change aluCpu s65 29 (get s65 28+0#64) = s66;rw [BitVec.add_zero])
  have p66 : At a.preset e b66 s66 66 := p66
  let s67 := aluCpu s66 29 (get s66 29 >>> 1)
  obtain ⟨b67,p67,w66⟩ := liftALU (i := ⟨66,by decide⟩) p66
    (retireSrl _ _ p66.core.agrees p66.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s66 (atIns a.preset 66) = s67 from rfl)
  have p67 : At a.preset e b67 s67 67 := p67
  let s68 := aluCpu s67 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b68,p68,w67⟩ := loadWord he ha (i := ⟨67,by decide⟩) p67 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p68 : At a.preset e b68 s68 68 := p68
  let s69 := aluCpu s68 29 (get s68 29 &&& get s68 31)
  obtain ⟨b69,p69,w68⟩ := liftALU (i := ⟨68,by decide⟩) p68
    (retireAnd _ _ p68.core.agrees p68.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s68 (atIns a.preset 68) = s69 from rfl)
  have p69 : At a.preset e b69 s69 69 := p69
  let s70 := aluCpu s69 28 (get s69 28 &&& get s69 31)
  obtain ⟨b70,p70,w69⟩ := liftALU (i := ⟨69,by decide⟩) p69
    (retireAnd _ _ p69.core.agrees p69.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s69 (atIns a.preset 69) = s70 from rfl)
  have p70 : At a.preset e b70 s70 70 := p70
  let s71 := aluCpu s70 28 (get s70 28 + get s70 29)
  obtain ⟨b71,p71,w70⟩ := liftALU (i := ⟨70,by decide⟩) p70
    (retireAdd _ _ p70.core.agrees p70.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s70 (atIns a.preset 70) = s71 from rfl)
  have p71 : At a.preset e b71 s71 71 := p71
  let s72 := aluCpu s71 29 (get s71 28)
  obtain ⟨b72,p72,w71⟩ := liftALU (i := ⟨71,by decide⟩) p71
    (retireAddi _ _ p71.core.agrees p71.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s71 (atIns a.preset 71) = s72 from by change aluCpu s71 29 (get s71 28+0#64) = s72;rw [BitVec.add_zero])
  have p72 : At a.preset e b72 s72 72 := p72
  let s73 := aluCpu s72 29 (get s72 29 >>> 2)
  obtain ⟨b73,p73,w72⟩ := liftALU (i := ⟨72,by decide⟩) p72
    (retireSrl _ _ p72.core.agrees p72.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s72 (atIns a.preset 72) = s73 from rfl)
  have p73 : At a.preset e b73 s73 73 := p73
  let s74 := aluCpu s73 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b74,p74,w73⟩ := loadWord he ha (i := ⟨73,by decide⟩) p73 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p74 : At a.preset e b74 s74 74 := p74
  let s75 := aluCpu s74 29 (get s74 29 &&& get s74 31)
  obtain ⟨b75,p75,w74⟩ := liftALU (i := ⟨74,by decide⟩) p74
    (retireAnd _ _ p74.core.agrees p74.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s74 (atIns a.preset 74) = s75 from rfl)
  have p75 : At a.preset e b75 s75 75 := p75
  let s76 := aluCpu s75 28 (get s75 28 &&& get s75 31)
  obtain ⟨b76,p76,w75⟩ := liftALU (i := ⟨75,by decide⟩) p75
    (retireAnd _ _ p75.core.agrees p75.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s75 (atIns a.preset 75) = s76 from rfl)
  have p76 : At a.preset e b76 s76 76 := p76
  let s77 := aluCpu s76 28 (get s76 28 + get s76 29)
  obtain ⟨b77,p77,w76⟩ := liftALU (i := ⟨76,by decide⟩) p76
    (retireAdd _ _ p76.core.agrees p76.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s76 (atIns a.preset 76) = s77 from rfl)
  have p77 : At a.preset e b77 s77 77 := p77
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w65 w66) w67) w68) w69) w70) w71) w72) w73) w74) w75) w76)
  refine ⟨b77,s77,p77,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
