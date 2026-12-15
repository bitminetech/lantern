import LanternProofs.RISCV64.lantern_payload_vote.Read6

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

def group6Trace (e : Env) (a : Args) :=
  [quietEvent e 185,
   quietEvent e 186,
   readEvent e 187 (a.view+0),
   quietEvent e 188,
   quietEvent e 189,
   quietEvent e 190,
   quietEvent e 191,
   quietEvent e 192,
   readEvent e 193 (a.view+8),
   quietEvent e 194,
   quietEvent e 195,
   quietEvent e 196]

theorem doGroup6 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b185 : SailMachine} {s185 : CPU}
    (p185 : At a.preset e b185 s185 185)
    (hb : get s185 28 = matching ref a 6)
    (hi : get s185 6 = accumulate ref a 6) :
    ∃ b t, At a.preset e b t 197 ∧
      get t 28 = nibbles (matching ref a 6) ∧
      get t 6 = accumulate ref a 6 ∧
      Fragment e b185 s185 b t (group6Trace e a) := by
  let s186 := aluCpu s185 29 (get s185 28)
  obtain ⟨b186,p186,w185⟩ := liftALU (i := ⟨185,by decide⟩) p185
    (retireAddi _ _ p185.core.agrees p185.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s185 (atIns a.preset 185) = s186 from by change aluCpu s185 29 (get s185 28+0#64) = s186;rw [BitVec.add_zero])
  have p186 : At a.preset e b186 s186 186 := p186
  let s187 := aluCpu s186 29 (get s186 29 >>> 1)
  obtain ⟨b187,p187,w186⟩ := liftALU (i := ⟨186,by decide⟩) p186
    (retireSrl _ _ p186.core.agrees p186.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s186 (atIns a.preset 186) = s187 from rfl)
  have p187 : At a.preset e b187 s187 187 := p187
  let s188 := aluCpu s187 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b188,p188,w187⟩ := loadWord he ha (i := ⟨187,by decide⟩) p187 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p188 : At a.preset e b188 s188 188 := p188
  let s189 := aluCpu s188 29 (get s188 29 &&& get s188 31)
  obtain ⟨b189,p189,w188⟩ := liftALU (i := ⟨188,by decide⟩) p188
    (retireAnd _ _ p188.core.agrees p188.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s188 (atIns a.preset 188) = s189 from rfl)
  have p189 : At a.preset e b189 s189 189 := p189
  let s190 := aluCpu s189 28 (get s189 28 &&& get s189 31)
  obtain ⟨b190,p190,w189⟩ := liftALU (i := ⟨189,by decide⟩) p189
    (retireAnd _ _ p189.core.agrees p189.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s189 (atIns a.preset 189) = s190 from rfl)
  have p190 : At a.preset e b190 s190 190 := p190
  let s191 := aluCpu s190 28 (get s190 28 + get s190 29)
  obtain ⟨b191,p191,w190⟩ := liftALU (i := ⟨190,by decide⟩) p190
    (retireAdd _ _ p190.core.agrees p190.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s190 (atIns a.preset 190) = s191 from rfl)
  have p191 : At a.preset e b191 s191 191 := p191
  let s192 := aluCpu s191 29 (get s191 28)
  obtain ⟨b192,p192,w191⟩ := liftALU (i := ⟨191,by decide⟩) p191
    (retireAddi _ _ p191.core.agrees p191.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s191 (atIns a.preset 191) = s192 from by change aluCpu s191 29 (get s191 28+0#64) = s192;rw [BitVec.add_zero])
  have p192 : At a.preset e b192 s192 192 := p192
  let s193 := aluCpu s192 29 (get s192 29 >>> 2)
  obtain ⟨b193,p193,w192⟩ := liftALU (i := ⟨192,by decide⟩) p192
    (retireSrl _ _ p192.core.agrees p192.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s192 (atIns a.preset 192) = s193 from rfl)
  have p193 : At a.preset e b193 s193 193 := p193
  let s194 := aluCpu s193 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b194,p194,w193⟩ := loadWord he ha (i := ⟨193,by decide⟩) p193 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p194 : At a.preset e b194 s194 194 := p194
  let s195 := aluCpu s194 29 (get s194 29 &&& get s194 31)
  obtain ⟨b195,p195,w194⟩ := liftALU (i := ⟨194,by decide⟩) p194
    (retireAnd _ _ p194.core.agrees p194.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s194 (atIns a.preset 194) = s195 from rfl)
  have p195 : At a.preset e b195 s195 195 := p195
  let s196 := aluCpu s195 28 (get s195 28 &&& get s195 31)
  obtain ⟨b196,p196,w195⟩ := liftALU (i := ⟨195,by decide⟩) p195
    (retireAnd _ _ p195.core.agrees p195.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s195 (atIns a.preset 195) = s196 from rfl)
  have p196 : At a.preset e b196 s196 196 := p196
  let s197 := aluCpu s196 28 (get s196 28 + get s196 29)
  obtain ⟨b197,p197,w196⟩ := liftALU (i := ⟨196,by decide⟩) p196
    (retireAdd _ _ p196.core.agrees p196.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s196 (atIns a.preset 196) = s197 from rfl)
  have p197 : At a.preset e b197 s197 197 := p197
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w185 w186) w187) w188) w189) w190) w191) w192) w193) w194) w195) w196)
  refine ⟨b197,s197,p197,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s186,s187,s188,s189,s190,s191,s192,s193,s194,s195,s196,s197,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s186,s187,s188,s189,s190,s191,s192,s193,s194,s195,s196,s197,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
