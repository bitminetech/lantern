import LanternProofs.RISCV64.lantern_payload_vote.Read1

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

def group1Trace (e : Env) (a : Args) :=
  [quietEvent e 35,
   quietEvent e 36,
   readEvent e 37 (a.view+0),
   quietEvent e 38,
   quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   readEvent e 43 (a.view+8),
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46]

theorem doGroup1 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b35 : SailMachine} {s35 : CPU}
    (p35 : At a.preset e b35 s35 35)
    (hb : get s35 28 = matching ref a 1)
    (hi : get s35 6 = accumulate ref a 1) :
    ∃ b t, At a.preset e b t 47 ∧
      get t 28 = nibbles (matching ref a 1) ∧
      get t 6 = accumulate ref a 1 ∧
      Fragment e b35 s35 b t (group1Trace e a) := by
  let s36 := aluCpu s35 29 (get s35 28)
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireAddi _ _ p35.core.agrees p35.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from by change aluCpu s35 29 (get s35 28+0#64) = s36;rw [BitVec.add_zero])
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 29 (get s36 29 >>> 1)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireSrl _ _ p36.core.agrees p36.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b38,p38,w37⟩ := loadWord he ha (i := ⟨37,by decide⟩) p37 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 29 (get s38 29 &&& get s38 31)
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireAnd _ _ p38.core.agrees p38.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  let s40 := aluCpu s39 28 (get s39 28 &&& get s39 31)
  obtain ⟨b40,p40,w39⟩ := liftALU (i := ⟨39,by decide⟩) p39
    (retireAnd _ _ p39.core.agrees p39.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s39 (atIns a.preset 39) = s40 from rfl)
  have p40 : At a.preset e b40 s40 40 := p40
  let s41 := aluCpu s40 28 (get s40 28 + get s40 29)
  obtain ⟨b41,p41,w40⟩ := liftALU (i := ⟨40,by decide⟩) p40
    (retireAdd _ _ p40.core.agrees p40.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s40 (atIns a.preset 40) = s41 from rfl)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 29 (get s41 28)
  obtain ⟨b42,p42,w41⟩ := liftALU (i := ⟨41,by decide⟩) p41
    (retireAddi _ _ p41.core.agrees p41.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s41 (atIns a.preset 41) = s42 from by change aluCpu s41 29 (get s41 28+0#64) = s42;rw [BitVec.add_zero])
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 29 (get s42 29 >>> 2)
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireSrl _ _ p42.core.agrees p42.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b44,p44,w43⟩ := loadWord he ha (i := ⟨43,by decide⟩) p43 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p44 : At a.preset e b44 s44 44 := p44
  let s45 := aluCpu s44 29 (get s44 29 &&& get s44 31)
  obtain ⟨b45,p45,w44⟩ := liftALU (i := ⟨44,by decide⟩) p44
    (retireAnd _ _ p44.core.agrees p44.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s44 (atIns a.preset 44) = s45 from rfl)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 28 (get s45 28 &&& get s45 31)
  obtain ⟨b46,p46,w45⟩ := liftALU (i := ⟨45,by decide⟩) p45
    (retireAnd _ _ p45.core.agrees p45.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s45 (atIns a.preset 45) = s46 from rfl)
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 28 (get s46 28 + get s46 29)
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireAdd _ _ p46.core.agrees p46.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from rfl)
  have p47 : At a.preset e b47 s47 47 := p47
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w35 w36) w37) w38) w39) w40) w41) w42) w43) w44) w45) w46)
  refine ⟨b47,s47,p47,?_,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,hb,hi,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
