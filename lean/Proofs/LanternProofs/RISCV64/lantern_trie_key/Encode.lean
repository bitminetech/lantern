import LanternProofs.RISCV64.lantern_trie_key.Width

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

def encodeTrace (e : Env) :=
  [quietEvent e 39,
   quietEvent e 40,
   quietEvent e 41,
   quietEvent e 42,
   quietEvent e 43,
   quietEvent e 44,
   quietEvent e 45,
   quietEvent e 46,
   quietEvent e 47,
   quietEvent e 48,
   quietEvent e 49]

theorem doEncode {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) {b39 : SailMachine} {s39 : CPU}
    (p39 : At a.preset e b39 s39 39)
    (hi : get s39 6 = addr (index ref a))
    (hb : get s39 28 = start (addr (index ref a)))
    (ht : get s39 7 = count (addr (index ref a))) :
    ∃ b t, At a.preset e b t 50 ∧
      get t 28 = addr (key ref a) ∧
      get t 7 = addr (nibbles ref a) ∧
      get t 6 = addr (index ref a) ∧
      Fragment e b39 s39 b t (encodeTrace e) := by
  let s40 := aluCpu s39 28 (get s39 28 + get s39 7)
  obtain ⟨b40,p40,w39⟩ := liftALU (i := ⟨39,by decide⟩) p39
    (retireAdd _ _ p39.core.agrees p39.core.board 28 28 7) rfl rfl 28 _ (by decide)
    (show cpuStep s39 (atIns a.preset 39) = s40 from rfl)
  have p40 : At a.preset e b40 s40 40 := p40
  let s41 := aluCpu s40 28 (get s40 28 <<< 56)
  obtain ⟨b41,p41,w40⟩ := liftALU (i := ⟨40,by decide⟩) p40
    (retireSll _ _ p40.core.agrees p40.core.board 28 28 56) rfl rfl 28 _ (by decide)
    (show cpuStep s40 (atIns a.preset 40) = s41 from rfl)
  have p41 : At a.preset e b41 s41 41 := p41
  let s42 := aluCpu s41 30 (get s41 7)
  obtain ⟨b42,p42,w41⟩ := liftALU (i := ⟨41,by decide⟩) p41
    (retireAddi _ _ p41.core.agrees p41.core.board 30 7 0) rfl rfl 30 _ (by decide)
    (show cpuStep s41 (atIns a.preset 41) = s42 from by change aluCpu s41 30 (get s41 7+0#64) = s42;rw [BitVec.add_zero])
  have p42 : At a.preset e b42 s42 42 := p42
  let s43 := aluCpu s42 30 (get s42 30 <<< 3)
  obtain ⟨b43,p43,w42⟩ := liftALU (i := ⟨42,by decide⟩) p42
    (retireSll _ _ p42.core.agrees p42.core.board 30 30 3) rfl rfl 30 _ (by decide)
    (show cpuStep s42 (atIns a.preset 42) = s43 from rfl)
  have p43 : At a.preset e b43 s43 43 := p43
  let s44 := aluCpu s43 29 (56)
  obtain ⟨b44,p44,w43⟩ := liftALU (i := ⟨43,by decide⟩) p43
    (retireAddi _ _ p43.core.agrees p43.core.board 29 0 56) rfl rfl 29 _ (by decide)
    (show cpuStep s43 (atIns a.preset 43) = s44 from rfl)
  have p44 : At a.preset e b44 s44 44 := p44
  let s45 := aluCpu s44 29 (get s44 29 - get s44 30)
  obtain ⟨b45,p45,w44⟩ := liftALU (i := ⟨44,by decide⟩) p44
    (retireSub _ _ p44.core.agrees p44.core.board 29 29 30) rfl rfl 29 _ (by decide)
    (show cpuStep s44 (atIns a.preset 44) = s45 from rfl)
  have p45 : At a.preset e b45 s45 45 := p45
  let s46 := aluCpu s45 30 (get s45 6)
  obtain ⟨b46,p46,w45⟩ := liftALU (i := ⟨45,by decide⟩) p45
    (retireAddi _ _ p45.core.agrees p45.core.board 30 6 0) rfl rfl 30 _ (by decide)
    (show cpuStep s45 (atIns a.preset 45) = s46 from by change aluCpu s45 30 (get s45 6+0#64) = s46;rw [BitVec.add_zero])
  have p46 : At a.preset e b46 s46 46 := p46
  let s47 := aluCpu s46 30 (get s46 30 <<< ((get s46 29).toNat % 64))
  obtain ⟨b47,p47,w46⟩ := liftALU (i := ⟨46,by decide⟩) p46
    (retireLeft _ _ p46.core.agrees p46.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s46 (atIns a.preset 46) = s47 from rfl)
  have p47 : At a.preset e b47 s47 47 := p47
  let s48 := aluCpu s47 28 (get s47 28 ||| get s47 30)
  obtain ⟨b48,p48,w47⟩ := liftALU (i := ⟨47,by decide⟩) p47
    (retireOr _ _ p47.core.agrees p47.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s47 (atIns a.preset 47) = s48 from rfl)
  have p48 : At a.preset e b48 s48 48 := p48
  let s49 := aluCpu s48 7 (get s48 7 + 1)
  obtain ⟨b49,p49,w48⟩ := liftALU (i := ⟨48,by decide⟩) p48
    (retireAddi _ _ p48.core.agrees p48.core.board 7 7 1) rfl rfl 7 _ (by decide)
    (show cpuStep s48 (atIns a.preset 48) = s49 from rfl)
  have p49 : At a.preset e b49 s49 49 := p49
  let s50 := aluCpu s49 7 (get s49 7 + get s49 7)
  obtain ⟨b50,p50,w49⟩ := liftALU (i := ⟨49,by decide⟩) p49
    (retireAdd _ _ p49.core.agrees p49.core.board 7 7 7) rfl rfl 7 _ (by decide)
    (show cpuStep s49 (atIns a.preset 49) = s50 from rfl)
  have p50 : At a.preset e b50 s50 50 := p50
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w39 w40) w41) w42) w43) w44) w45) w46) w47) w48) w49)
  refine ⟨b50,s50,p50,?_,?_,?_,all⟩
  · unfold key
    rw [← keyEq (indexBound he)]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,hi,hb,ht] <;> rfl
  · rw [← nibbleEq he]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,hi,hb,ht] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,hi,hb,ht] <;> rfl

end Lantern.Proofs.RISCV64.lantern_trie_key
