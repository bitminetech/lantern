import LanternProofs.RISCV64.lantern_payload_vote.Group1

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

def count1Trace (e : Env) (a : Args) :=
  [quietEvent e 47,
   quietEvent e 48,
   readEvent e 49 (a.view+16),
   quietEvent e 50,
   quietEvent e 51,
   quietEvent e 52,
   quietEvent e 53,
   quietEvent e 54,
   readEvent e 55 (a.view+24),
   quietEvent e 56,
   quietEvent e 57,
   quietEvent e 58,
   quietEvent e 59]

theorem doCount1 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b47 : SailMachine} {s47 : CPU}
    (p47 : At a.preset e b47 s47 47)
    (hb : get s47 28 = nibbles (matching ref a 1))
    (hi : get s47 6 = accumulate ref a 1) :
    ∃ b t, At a.preset e b t 60 ∧
      get t 6 = accumulate ref a 2 ∧
      Fragment e b47 s47 b t (count1Trace e a) := by
  let s48 := aluCpu s47 29 (get s47 28)
  obtain ⟨b48,p48,w47⟩ := liftALU (i := ⟨47,by decide⟩) p47
    (retireAddi _ _ p47.core.agrees p47.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s47 (atIns a.preset 47) = s48 from by change aluCpu s47 29 (get s47 28+0#64) = s48;rw [BitVec.add_zero])
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 29 (get s48 29 >>> 4)
  obtain ⟨b49,p49,w48⟩ := liftALU (i := ⟨48,by decide⟩) p48
    (retireSrl _ _ p48.core.agrees p48.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s48 (atIns a.preset 48) = s49 from rfl)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b50,p50,w49⟩ := loadWord he ha (i := ⟨49,by decide⟩) p49 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p50 : At a.preset e b50 s50 50 := p50
  let s51 := aluCpu s50 29 (get s50 29 &&& get s50 31)
  obtain ⟨b51,p51,w50⟩ := liftALU (i := ⟨50,by decide⟩) p50
    (retireAnd _ _ p50.core.agrees p50.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s50 (atIns a.preset 50) = s51 from rfl)
  have p51 : At a.preset e b51 s51 51 := p51
  let s52 := aluCpu s51 28 (get s51 28 &&& get s51 31)
  obtain ⟨b52,p52,w51⟩ := liftALU (i := ⟨51,by decide⟩) p51
    (retireAnd _ _ p51.core.agrees p51.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s51 (atIns a.preset 51) = s52 from rfl)
  have p52 : At a.preset e b52 s52 52 := p52
  let s53 := aluCpu s52 28 (get s52 28 + get s52 29)
  obtain ⟨b53,p53,w52⟩ := liftALU (i := ⟨52,by decide⟩) p52
    (retireAdd _ _ p52.core.agrees p52.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s52 (atIns a.preset 52) = s53 from rfl)
  have p53 : At a.preset e b53 s53 53 := p53
  let s54 := aluCpu s53 29 (get s53 28)
  obtain ⟨b54,p54,w53⟩ := liftALU (i := ⟨53,by decide⟩) p53
    (retireAddi _ _ p53.core.agrees p53.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s53 (atIns a.preset 53) = s54 from by change aluCpu s53 29 (get s53 28+0#64) = s54;rw [BitVec.add_zero])
  have p54 : At a.preset e b54 s54 54 := p54
  let s55 := aluCpu s54 29 (get s54 29 >>> 8)
  obtain ⟨b55,p55,w54⟩ := liftALU (i := ⟨54,by decide⟩) p54
    (retireSrl _ _ p54.core.agrees p54.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s54 (atIns a.preset 54) = s55 from rfl)
  have p55 : At a.preset e b55 s55 55 := p55
  let s56 := aluCpu s55 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b56,p56,w55⟩ := loadWord he ha (i := ⟨55,by decide⟩) p55 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p56 : At a.preset e b56 s56 56 := p56
  let s57 := aluCpu s56 29 (get s56 29 &&& get s56 31)
  obtain ⟨b57,p57,w56⟩ := liftALU (i := ⟨56,by decide⟩) p56
    (retireAnd _ _ p56.core.agrees p56.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s56 (atIns a.preset 56) = s57 from rfl)
  have p57 : At a.preset e b57 s57 57 := p57
  let s58 := aluCpu s57 28 (get s57 28 &&& get s57 31)
  obtain ⟨b58,p58,w57⟩ := liftALU (i := ⟨57,by decide⟩) p57
    (retireAnd _ _ p57.core.agrees p57.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s57 (atIns a.preset 57) = s58 from rfl)
  have p58 : At a.preset e b58 s58 58 := p58
  let s59 := aluCpu s58 28 (get s58 28 + get s58 29)
  obtain ⟨b59,p59,w58⟩ := liftALU (i := ⟨58,by decide⟩) p58
    (retireAdd _ _ p58.core.agrees p58.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s58 (atIns a.preset 58) = s59 from rfl)
  have p59 : At a.preset e b59 s59 59 := p59
  let s60 := aluCpu s59 6 (get s59 6 + get s59 28)
  obtain ⟨b60,p60,w59⟩ := liftALU (i := ⟨59,by decide⟩) p59
    (retireAdd _ _ p59.core.agrees p59.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s59 (atIns a.preset 59) = s60 from rfl)
  have p60 : At a.preset e b60 s60 60 := p60
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w47 w48) w49) w50) w51) w52) w53) w54) w55) w56) w57) w58) w59)
  refine ⟨b60,s60,p60,?_,all⟩
  · skip
    rw [accumulate]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
