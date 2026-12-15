import LanternProofs.RISCV64.lantern_trie_key.Rotate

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

def prefixTrace (e : Env) :=
  [quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19,
   quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23]

theorem doPrefix {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b14 : SailMachine} {s14 : CPU}
    (p14 : At a.preset e b14 s14 14)
    (hi : get s14 6 = addr (index ref a)) :
    ∃ b t, At a.preset e b t 24 ∧
      get t 6 = addr (index ref a) ∧
      get t 28 = start (addr (index ref a)) ∧
      get t 7 = high (addr (index ref a)) + 3 ∧
      Fragment e b14 s14 b t (prefixTrace e) := by
  let s15 := aluCpu s14 28 (127)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireAddi _ _ p14.core.agrees p14.core.board 28 0 127) rfl rfl 28 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 28 (get s15 28 - get s15 6)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireSub _ _ p15.core.agrees p15.core.board 28 28 6) rfl rfl 28 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 28 (get s16 28 >>> 63)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireSrl _ _ p16.core.agrees p16.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 7 (get s17 28)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireAddi _ _ p17.core.agrees p17.core.board 7 28 0) rfl rfl 7 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from by change aluCpu s17 7 (get s17 28+0#64) = s18;rw [BitVec.add_zero])
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 7 (get s18 7 + 3)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireAddi _ _ p18.core.agrees p18.core.board 7 7 3) rfl rfl 7 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 30 (get s19 6)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireAddi _ _ p19.core.agrees p19.core.board 30 6 0) rfl rfl 30 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from by change aluCpu s19 30 (get s19 6+0#64) = s20;rw [BitVec.add_zero])
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 30 (get s20 30 - 1)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireAddi _ _ p20.core.agrees p20.core.board 30 30 (-1)) rfl rfl 30 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from by change aluCpu s20 30 (get s20 30+(-1#64)) = s21;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 30 (get s21 30 >>> 63)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireSrl _ _ p21.core.agrees p21.core.board 30 30 63) rfl rfl 30 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 28 (get s22 28 + get s22 30)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireAdd _ _ p22.core.agrees p22.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 28 (get s23 28 <<< 7)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireSll _ _ p23.core.agrees p23.core.board 28 28 7) rfl rfl 28 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w14 w15) w16) w17) w18) w19) w20) w21) w22) w23)
  refine ⟨b24,s24,p24,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi] <;> rfl

end Lantern.Proofs.RISCV64.lantern_trie_key
