import LanternProofs.RISCV64.lantern_payload_vote.Read4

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

def group4Trace (e : Env) (a : Args) :=
  [quietEvent e 125,
   quietEvent e 126,
   readEvent e 127 (a.view+0),
   quietEvent e 128,
   quietEvent e 129,
   quietEvent e 130,
   quietEvent e 131,
   quietEvent e 132,
   readEvent e 133 (a.view+8),
   quietEvent e 134,
   quietEvent e 135,
   quietEvent e 136]

theorem doGroup4 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b125 : SailMachine} {s125 : CPU}
    (p125 : At a.preset e b125 s125 125)
    (hb : get s125 28 = matching ref a 4)
    (hi : get s125 6 = accumulate ref a 4) :
    ∃ b t, At a.preset e b t 137 ∧
      get t 28 = nibbles (matching ref a 4) ∧
      get t 6 = accumulate ref a 4 ∧
      Fragment e b125 s125 b t (group4Trace e a) := by
  let s126 := aluCpu s125 29 (get s125 28)
  obtain ⟨b126,p126,w125⟩ := liftALU (i := ⟨125,by decide⟩) p125
    (retireAddi _ _ p125.core.agrees p125.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s125 (atIns a.preset 125) = s126 from by change aluCpu s125 29 (get s125 28+0#64) = s126;rw [BitVec.add_zero])
  have p126 : At a.preset e b126 s126 126 := p126
  let s127 := aluCpu s126 29 (get s126 29 >>> 1)
  obtain ⟨b127,p127,w126⟩ := liftALU (i := ⟨126,by decide⟩) p126
    (retireSrl _ _ p126.core.agrees p126.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s126 (atIns a.preset 126) = s127 from rfl)
  have p127 : At a.preset e b127 s127 127 := p127
  let s128 := aluCpu s127 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b128,p128,w127⟩ := loadWord he ha (i := ⟨127,by decide⟩) p127 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p128 : At a.preset e b128 s128 128 := p128
  let s129 := aluCpu s128 29 (get s128 29 &&& get s128 31)
  obtain ⟨b129,p129,w128⟩ := liftALU (i := ⟨128,by decide⟩) p128
    (retireAnd _ _ p128.core.agrees p128.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s128 (atIns a.preset 128) = s129 from rfl)
  have p129 : At a.preset e b129 s129 129 := p129
  let s130 := aluCpu s129 28 (get s129 28 &&& get s129 31)
  obtain ⟨b130,p130,w129⟩ := liftALU (i := ⟨129,by decide⟩) p129
    (retireAnd _ _ p129.core.agrees p129.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s129 (atIns a.preset 129) = s130 from rfl)
  have p130 : At a.preset e b130 s130 130 := p130
  let s131 := aluCpu s130 28 (get s130 28 + get s130 29)
  obtain ⟨b131,p131,w130⟩ := liftALU (i := ⟨130,by decide⟩) p130
    (retireAdd _ _ p130.core.agrees p130.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s130 (atIns a.preset 130) = s131 from rfl)
  have p131 : At a.preset e b131 s131 131 := p131
  let s132 := aluCpu s131 29 (get s131 28)
  obtain ⟨b132,p132,w131⟩ := liftALU (i := ⟨131,by decide⟩) p131
    (retireAddi _ _ p131.core.agrees p131.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s131 (atIns a.preset 131) = s132 from by change aluCpu s131 29 (get s131 28+0#64) = s132;rw [BitVec.add_zero])
  have p132 : At a.preset e b132 s132 132 := p132
  let s133 := aluCpu s132 29 (get s132 29 >>> 2)
  obtain ⟨b133,p133,w132⟩ := liftALU (i := ⟨132,by decide⟩) p132
    (retireSrl _ _ p132.core.agrees p132.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s132 (atIns a.preset 132) = s133 from rfl)
  have p133 : At a.preset e b133 s133 133 := p133
  let s134 := aluCpu s133 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b134,p134,w133⟩ := loadWord he ha (i := ⟨133,by decide⟩) p133 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p134 : At a.preset e b134 s134 134 := p134
  let s135 := aluCpu s134 29 (get s134 29 &&& get s134 31)
  obtain ⟨b135,p135,w134⟩ := liftALU (i := ⟨134,by decide⟩) p134
    (retireAnd _ _ p134.core.agrees p134.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s134 (atIns a.preset 134) = s135 from rfl)
  have p135 : At a.preset e b135 s135 135 := p135
  let s136 := aluCpu s135 28 (get s135 28 &&& get s135 31)
  obtain ⟨b136,p136,w135⟩ := liftALU (i := ⟨135,by decide⟩) p135
    (retireAnd _ _ p135.core.agrees p135.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s135 (atIns a.preset 135) = s136 from rfl)
  have p136 : At a.preset e b136 s136 136 := p136
  let s137 := aluCpu s136 28 (get s136 28 + get s136 29)
  obtain ⟨b137,p137,w136⟩ := liftALU (i := ⟨136,by decide⟩) p136
    (retireAdd _ _ p136.core.agrees p136.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s136 (atIns a.preset 136) = s137 from rfl)
  have p137 : At a.preset e b137 s137 137 := p137
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w125 w126) w127) w128) w129) w130) w131) w132) w133) w134) w135) w136)
  refine ⟨b137,s137,p137,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s126,s127,s128,s129,s130,s131,s132,s133,s134,s135,s136,s137,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s126,s127,s128,s129,s130,s131,s132,s133,s134,s135,s136,s137,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
