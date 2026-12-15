import LanternProofs.RISCV64.lantern_trie_key.Prefix

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_trie_key

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.TrieKey Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.TrieKey

def widthTrace (e : Env) :=
  [quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31,
   quietEvent e 32,
   quietEvent e 33,
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36,
   quietEvent e 37,
   quietEvent e 38]

theorem doWidth {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b24 : SailMachine} {s24 : CPU}
    (p24 : At a.preset e b24 s24 24)
    (hi : get s24 6 = addr (index ref a))
    (hb : get s24 28 = start (addr (index ref a)))
    (ht : get s24 7 = high (addr (index ref a)) + 3) :
    ∃ b t, At a.preset e b t 39 ∧
      get t 6 = addr (index ref a) ∧
      get t 28 = start (addr (index ref a)) ∧
      get t 7 = count (addr (index ref a)) ∧
      Fragment e b24 s24 b t (widthTrace e) := by
  let s25 := aluCpu s24 30 (get s24 6)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireAddi _ _ p24.core.agrees p24.core.board 30 6 0) rfl rfl 30 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from by change aluCpu s24 30 (get s24 6+0#64) = s25;rw [BitVec.add_zero])
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 30 (get s25 30 >>> 8)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireSrl _ _ p25.core.agrees p25.core.board 30 30 8) rfl rfl 30 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from rfl)
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 30 (get s26 30 - 1)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireAddi _ _ p26.core.agrees p26.core.board 30 30 (-1)) rfl rfl 30 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from by change aluCpu s26 30 (get s26 30+(-1#64)) = s27;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 30 (get s27 30 >>> 63)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireSrl _ _ p27.core.agrees p27.core.board 30 30 63) rfl rfl 30 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 7 (get s28 7 - get s28 30)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireSub _ _ p28.core.agrees p28.core.board 7 7 30) rfl rfl 7 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 30 (get s29 6)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireAddi _ _ p29.core.agrees p29.core.board 30 6 0) rfl rfl 30 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from by change aluCpu s29 30 (get s29 6+0#64) = s30;rw [BitVec.add_zero])
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 30 (get s30 30 >>> 16)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireSrl _ _ p30.core.agrees p30.core.board 30 30 16) rfl rfl 30 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from rfl)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 30 (get s31 30 - 1)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireAddi _ _ p31.core.agrees p31.core.board 30 30 (-1)) rfl rfl 30 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from by change aluCpu s31 30 (get s31 30+(-1#64)) = s32;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 30 (get s32 30 >>> 63)
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireSrl _ _ p32.core.agrees p32.core.board 30 30 63) rfl rfl 30 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 7 (get s33 7 - get s33 30)
  obtain ⟨b34,p34,w33⟩ := liftALU (i := ⟨33,by decide⟩) p33
    (retireSub _ _ p33.core.agrees p33.core.board 7 7 30) rfl rfl 7 _ (by decide)
    (show cpuStep s33 (atIns a.preset 33) = s34 from rfl)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 30 (get s34 6)
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireAddi _ _ p34.core.agrees p34.core.board 30 6 0) rfl rfl 30 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from by change aluCpu s34 30 (get s34 6+0#64) = s35;rw [BitVec.add_zero])
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 30 (get s35 30 >>> 24)
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireSrl _ _ p35.core.agrees p35.core.board 30 30 24) rfl rfl 30 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from rfl)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 30 (get s36 30 - 1)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireAddi _ _ p36.core.agrees p36.core.board 30 30 (-1)) rfl rfl 30 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from by change aluCpu s36 30 (get s36 30+(-1#64)) = s37;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p37 : At a.preset e b37 s37 37 := p37
  let s38 := aluCpu s37 30 (get s37 30 >>> 63)
  obtain ⟨b38,p38,w37⟩ := liftALU (i := ⟨37,by decide⟩) p37
    (retireSrl _ _ p37.core.agrees p37.core.board 30 30 63) rfl rfl 30 _ (by decide)
    (show cpuStep s37 (atIns a.preset 37) = s38 from rfl)
  have p38 : At a.preset e b38 s38 38 := p38
  let s39 := aluCpu s38 7 (get s38 7 - get s38 30)
  obtain ⟨b39,p39,w38⟩ := liftALU (i := ⟨38,by decide⟩) p38
    (retireSub _ _ p38.core.agrees p38.core.board 7 7 30) rfl rfl 7 _ (by decide)
    (show cpuStep s38 (atIns a.preset 38) = s39 from rfl)
  have p39 : At a.preset e b39 s39 39 := p39
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w24 w25) w26) w27) w28) w29) w30) w31) w32) w33) w34) w35) w36) w37) w38)
  refine ⟨b39,s39,p39,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,hi,hb,ht] <;> rfl

end Lantern.Proofs.RISCV64.lantern_trie_key
