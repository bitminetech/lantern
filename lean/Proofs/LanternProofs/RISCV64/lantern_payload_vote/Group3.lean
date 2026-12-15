import LanternProofs.RISCV64.lantern_payload_vote.Read3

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

def group3Trace (e : Env) (a : Args) :=
  [quietEvent e 95,
   quietEvent e 96,
   readEvent e 97 (a.view+0),
   quietEvent e 98,
   quietEvent e 99,
   quietEvent e 100,
   quietEvent e 101,
   quietEvent e 102,
   readEvent e 103 (a.view+8),
   quietEvent e 104,
   quietEvent e 105,
   quietEvent e 106]

theorem doGroup3 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b95 : SailMachine} {s95 : CPU}
    (p95 : At a.preset e b95 s95 95)
    (hb : get s95 28 = matching ref a 3)
    (hi : get s95 6 = accumulate ref a 3) :
    ∃ b t, At a.preset e b t 107 ∧
      get t 28 = nibbles (matching ref a 3) ∧
      get t 6 = accumulate ref a 3 ∧
      Fragment e b95 s95 b t (group3Trace e a) := by
  let s96 := aluCpu s95 29 (get s95 28)
  obtain ⟨b96,p96,w95⟩ := liftALU (i := ⟨95,by decide⟩) p95
    (retireAddi _ _ p95.core.agrees p95.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s95 (atIns a.preset 95) = s96 from by change aluCpu s95 29 (get s95 28+0#64) = s96;rw [BitVec.add_zero])
  have p96 : At a.preset e b96 s96 96 := p96
  let s97 := aluCpu s96 29 (get s96 29 >>> 1)
  obtain ⟨b97,p97,w96⟩ := liftALU (i := ⟨96,by decide⟩) p96
    (retireSrl _ _ p96.core.agrees p96.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s96 (atIns a.preset 96) = s97 from rfl)
  have p97 : At a.preset e b97 s97 97 := p97
  let s98 := aluCpu s97 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b98,p98,w97⟩ := loadWord he ha (i := ⟨97,by decide⟩) p97 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p98 : At a.preset e b98 s98 98 := p98
  let s99 := aluCpu s98 29 (get s98 29 &&& get s98 31)
  obtain ⟨b99,p99,w98⟩ := liftALU (i := ⟨98,by decide⟩) p98
    (retireAnd _ _ p98.core.agrees p98.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s98 (atIns a.preset 98) = s99 from rfl)
  have p99 : At a.preset e b99 s99 99 := p99
  let s100 := aluCpu s99 28 (get s99 28 &&& get s99 31)
  obtain ⟨b100,p100,w99⟩ := liftALU (i := ⟨99,by decide⟩) p99
    (retireAnd _ _ p99.core.agrees p99.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s99 (atIns a.preset 99) = s100 from rfl)
  have p100 : At a.preset e b100 s100 100 := p100
  let s101 := aluCpu s100 28 (get s100 28 + get s100 29)
  obtain ⟨b101,p101,w100⟩ := liftALU (i := ⟨100,by decide⟩) p100
    (retireAdd _ _ p100.core.agrees p100.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s100 (atIns a.preset 100) = s101 from rfl)
  have p101 : At a.preset e b101 s101 101 := p101
  let s102 := aluCpu s101 29 (get s101 28)
  obtain ⟨b102,p102,w101⟩ := liftALU (i := ⟨101,by decide⟩) p101
    (retireAddi _ _ p101.core.agrees p101.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s101 (atIns a.preset 101) = s102 from by change aluCpu s101 29 (get s101 28+0#64) = s102;rw [BitVec.add_zero])
  have p102 : At a.preset e b102 s102 102 := p102
  let s103 := aluCpu s102 29 (get s102 29 >>> 2)
  obtain ⟨b103,p103,w102⟩ := liftALU (i := ⟨102,by decide⟩) p102
    (retireSrl _ _ p102.core.agrees p102.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s102 (atIns a.preset 102) = s103 from rfl)
  have p103 : At a.preset e b103 s103 103 := p103
  let s104 := aluCpu s103 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b104,p104,w103⟩ := loadWord he ha (i := ⟨103,by decide⟩) p103 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p104 : At a.preset e b104 s104 104 := p104
  let s105 := aluCpu s104 29 (get s104 29 &&& get s104 31)
  obtain ⟨b105,p105,w104⟩ := liftALU (i := ⟨104,by decide⟩) p104
    (retireAnd _ _ p104.core.agrees p104.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s104 (atIns a.preset 104) = s105 from rfl)
  have p105 : At a.preset e b105 s105 105 := p105
  let s106 := aluCpu s105 28 (get s105 28 &&& get s105 31)
  obtain ⟨b106,p106,w105⟩ := liftALU (i := ⟨105,by decide⟩) p105
    (retireAnd _ _ p105.core.agrees p105.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s105 (atIns a.preset 105) = s106 from rfl)
  have p106 : At a.preset e b106 s106 106 := p106
  let s107 := aluCpu s106 28 (get s106 28 + get s106 29)
  obtain ⟨b107,p107,w106⟩ := liftALU (i := ⟨106,by decide⟩) p106
    (retireAdd _ _ p106.core.agrees p106.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s106 (atIns a.preset 106) = s107 from rfl)
  have p107 : At a.preset e b107 s107 107 := p107
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w95 w96) w97) w98) w99) w100) w101) w102) w103) w104) w105) w106)
  refine ⟨b107,s107,p107,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
