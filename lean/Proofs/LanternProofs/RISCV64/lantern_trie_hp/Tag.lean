import LanternProofs.RISCV64.lantern_trie_hp.Slice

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

def tagTrace (e : Env) :=
  [quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19]

theorem doTag {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b14 : SailMachine} {s14 : CPU}
    (p14 : At a.preset e b14 s14 14)
    (hi : get s14 6 = addr (TrieHp.size ref a))
    (ht : get s14 7 = addr (flag ref a))
    (hb : get s14 28 = addr (value ref a)) :
    ∃ b t, At a.preset e b t 20 ∧
      get t 28 = addr (value ref a) ∧
      get t 29 = pairs (addr (TrieHp.size ref a)) ∧
      get t 7 = tag (addr (flag ref a)) (addr (TrieHp.size ref a)) ∧
      Fragment e b14 s14 b t (tagTrace e) := by
  let s15 := aluCpu s14 29 (get s14 6)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireAddi _ _ p14.core.agrees p14.core.board 29 6 0) rfl rfl 29 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from by change aluCpu s14 29 (get s14 6+0#64) = s15;rw [BitVec.add_zero])
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 29 (get s15 29 >>> 1)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireSrl _ _ p15.core.agrees p15.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 6 (get s16 6 - get s16 29)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireSub _ _ p16.core.agrees p16.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 6 (get s17 6 - get s17 29)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireSub _ _ p17.core.agrees p17.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 7 (get s18 7 + get s18 6)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireAdd _ _ p18.core.agrees p18.core.board 7 7 6) rfl rfl 7 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 7 (get s19 7 <<< 4)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireSll _ _ p19.core.agrees p19.core.board 7 7 4) rfl rfl 7 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have p20 : At a.preset e b20 s20 20 := p20
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w14 w15) w16) w17) w18) w19)
  refine ⟨b20,s20,p20,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s15,s16,s17,s18,s19,s20,hi,ht,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s15,s16,s17,s18,s19,s20,hi,ht,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s15,s16,s17,s18,s19,s20,hi,ht,hb] <;> rfl

end Lantern.Proofs.RISCV64.lantern_trie_hp
