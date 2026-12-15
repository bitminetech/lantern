import LanternProofs.RISCV64.lantern_trie_hp.Tag

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_trie_hp

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.TrieHp Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieHp

def headerTrace (e : Env) :=
  [quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30]

theorem doHeader {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b20 : SailMachine} {s20 : CPU}
    (p20 : At a.preset e b20 s20 20)
    (hb : get s20 28 = addr (value ref a))
    (hu : get s20 29 = pairs (addr (TrieHp.size ref a)))
    (ht : get s20 7 = tag (addr (flag ref a)) (addr (TrieHp.size ref a))) :
    ∃ b t, At a.preset e b t 31 ∧
      get t 28 = addr (value ref a) ∧
      get t 29 = pairs (addr (TrieHp.size ref a)) ∧
      get t 7 = tag (addr (flag ref a)) (addr (TrieHp.size ref a)) ∧
      get t 6 = encodedLength (pairs (addr (TrieHp.size ref a))) ∧
      get t 30 = lead (pairs (addr (TrieHp.size ref a))) ∧
      Fragment e b20 s20 b t (headerTrace e) := by
  let s21 := aluCpu s20 6 (0)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireAddi _ _ p20.core.agrees p20.core.board 6 0 0) rfl rfl 6 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 6 (get s21 6 - get s21 29)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireSub _ _ p21.core.agrees p21.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 6 (get s22 6 >>> 63)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireSrl _ _ p22.core.agrees p22.core.board 6 6 63) rfl rfl 6 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 31 (0)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAddi _ _ p23.core.agrees p23.core.board 31 0 0) rfl rfl 31 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 31 (get s24 31 - get s24 6)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSub _ _ p24.core.agrees p24.core.board 31 31 6) rfl rfl 31 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 30 (get s25 29)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireAddi _ _ p25.core.agrees p25.core.board 30 29 0) rfl rfl 30 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from by change aluCpu s25 30 (get s25 29+0#64) = s26;rw [BitVec.add_zero])
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 30 (get s26 30 + 1)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireAddi _ _ p26.core.agrees p26.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 6 (get s27 6 + get s27 30)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireAdd _ _ p27.core.agrees p27.core.board 6 6 30) rfl rfl 6 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 30 (get s28 30 + 127)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireAddi _ _ p28.core.agrees p28.core.board 30 30 127) rfl rfl 30 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 30 (get s29 30 + 1)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireAddi _ _ p29.core.agrees p29.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 30 (get s30 30 &&& get s30 31)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireAnd _ _ p30.core.agrees p30.core.board 30 30 31) rfl rfl 30 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from rfl)
  have p31 : At a.preset e b31 s31 31 := p31
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w20 w21) w22) w23) w24) w25) w26) w27) w28) w29) w30)
  refine ⟨b31,s31,p31,?_,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,hb,hu,ht] <;> rfl

end Lantern.Proofs.RISCV64.lantern_trie_hp
