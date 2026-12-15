import LanternProofs.RISCV64.lantern_payload_vote.Read5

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

def group5Trace (e : Env) (a : Args) :=
  [quietEvent e 155,
   quietEvent e 156,
   readEvent e 157 (a.view+0),
   quietEvent e 158,
   quietEvent e 159,
   quietEvent e 160,
   quietEvent e 161,
   quietEvent e 162,
   readEvent e 163 (a.view+8),
   quietEvent e 164,
   quietEvent e 165,
   quietEvent e 166]

theorem doGroup5 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b155 : SailMachine} {s155 : CPU}
    (p155 : At a.preset e b155 s155 155)
    (hb : get s155 28 = matching ref a 5)
    (hi : get s155 6 = accumulate ref a 5) :
    ∃ b t, At a.preset e b t 167 ∧
      get t 28 = nibbles (matching ref a 5) ∧
      get t 6 = accumulate ref a 5 ∧
      Fragment e b155 s155 b t (group5Trace e a) := by
  let s156 := aluCpu s155 29 (get s155 28)
  obtain ⟨b156,p156,w155⟩ := liftALU (i := ⟨155,by decide⟩) p155
    (retireAddi _ _ p155.core.agrees p155.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s155 (atIns a.preset 155) = s156 from by change aluCpu s155 29 (get s155 28+0#64) = s156;rw [BitVec.add_zero])
  have p156 : At a.preset e b156 s156 156 := p156
  let s157 := aluCpu s156 29 (get s156 29 >>> 1)
  obtain ⟨b157,p157,w156⟩ := liftALU (i := ⟨156,by decide⟩) p156
    (retireSrl _ _ p156.core.agrees p156.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s156 (atIns a.preset 156) = s157 from rfl)
  have p157 : At a.preset e b157 s157 157 := p157
  let s158 := aluCpu s157 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b158,p158,w157⟩ := loadWord he ha (i := ⟨157,by decide⟩) p157 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p158 : At a.preset e b158 s158 158 := p158
  let s159 := aluCpu s158 29 (get s158 29 &&& get s158 31)
  obtain ⟨b159,p159,w158⟩ := liftALU (i := ⟨158,by decide⟩) p158
    (retireAnd _ _ p158.core.agrees p158.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s158 (atIns a.preset 158) = s159 from rfl)
  have p159 : At a.preset e b159 s159 159 := p159
  let s160 := aluCpu s159 28 (get s159 28 &&& get s159 31)
  obtain ⟨b160,p160,w159⟩ := liftALU (i := ⟨159,by decide⟩) p159
    (retireAnd _ _ p159.core.agrees p159.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s159 (atIns a.preset 159) = s160 from rfl)
  have p160 : At a.preset e b160 s160 160 := p160
  let s161 := aluCpu s160 28 (get s160 28 + get s160 29)
  obtain ⟨b161,p161,w160⟩ := liftALU (i := ⟨160,by decide⟩) p160
    (retireAdd _ _ p160.core.agrees p160.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s160 (atIns a.preset 160) = s161 from rfl)
  have p161 : At a.preset e b161 s161 161 := p161
  let s162 := aluCpu s161 29 (get s161 28)
  obtain ⟨b162,p162,w161⟩ := liftALU (i := ⟨161,by decide⟩) p161
    (retireAddi _ _ p161.core.agrees p161.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s161 (atIns a.preset 161) = s162 from by change aluCpu s161 29 (get s161 28+0#64) = s162;rw [BitVec.add_zero])
  have p162 : At a.preset e b162 s162 162 := p162
  let s163 := aluCpu s162 29 (get s162 29 >>> 2)
  obtain ⟨b163,p163,w162⟩ := liftALU (i := ⟨162,by decide⟩) p162
    (retireSrl _ _ p162.core.agrees p162.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s162 (atIns a.preset 162) = s163 from rfl)
  have p163 : At a.preset e b163 s163 163 := p163
  let s164 := aluCpu s163 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b164,p164,w163⟩ := loadWord he ha (i := ⟨163,by decide⟩) p163 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p164 : At a.preset e b164 s164 164 := p164
  let s165 := aluCpu s164 29 (get s164 29 &&& get s164 31)
  obtain ⟨b165,p165,w164⟩ := liftALU (i := ⟨164,by decide⟩) p164
    (retireAnd _ _ p164.core.agrees p164.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s164 (atIns a.preset 164) = s165 from rfl)
  have p165 : At a.preset e b165 s165 165 := p165
  let s166 := aluCpu s165 28 (get s165 28 &&& get s165 31)
  obtain ⟨b166,p166,w165⟩ := liftALU (i := ⟨165,by decide⟩) p165
    (retireAnd _ _ p165.core.agrees p165.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s165 (atIns a.preset 165) = s166 from rfl)
  have p166 : At a.preset e b166 s166 166 := p166
  let s167 := aluCpu s166 28 (get s166 28 + get s166 29)
  obtain ⟨b167,p167,w166⟩ := liftALU (i := ⟨166,by decide⟩) p166
    (retireAdd _ _ p166.core.agrees p166.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s166 (atIns a.preset 166) = s167 from rfl)
  have p167 : At a.preset e b167 s167 167 := p167
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w155 w156) w157) w158) w159) w160) w161) w162) w163) w164) w165) w166)
  refine ⟨b167,s167,p167,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s156,s157,s158,s159,s160,s161,s162,s163,s164,s165,s166,s167,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s156,s157,s158,s159,s160,s161,s162,s163,s164,s165,s166,s167,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
