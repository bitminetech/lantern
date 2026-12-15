import LanternProofs.RISCV64.lantern_trie_hp.Header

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

def encodeTrace (e : Env) :=
  [quietEvent e 31,
   quietEvent e 32,
   quietEvent e 33,
   quietEvent e 34,
   quietEvent e 35,
   quietEvent e 36]

theorem doEncode {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) {b31 : SailMachine} {s31 : CPU}
    (p31 : At a.preset e b31 s31 31)
    (hb : get s31 28 = addr (value ref a))
    (hu : get s31 29 = pairs (addr (TrieHp.size ref a)))
    (ht : get s31 7 = tag (addr (flag ref a)) (addr (TrieHp.size ref a)))
    (hi : get s31 6 = encodedLength (pairs (addr (TrieHp.size ref a))))
    (hv : get s31 30 = lead (pairs (addr (TrieHp.size ref a)))) :
    ∃ b t, At a.preset e b t 37 ∧
      get t 28 = addr (resultWord ref a) ∧
      get t 7 = addr (resultSize ref a) ∧
      Fragment e b31 s31 b t (encodeTrace e) := by
  let s32 := aluCpu s31 30 (get s31 30 <<< 8)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireSll _ _ p31.core.agrees p31.core.board 30 30 8) rfl rfl 30 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from rfl)
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 30 (get s32 30 + get s32 7)
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireAdd _ _ p32.core.agrees p32.core.board 30 30 7) rfl rfl 30 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  let s34 := aluCpu s33 29 (get s33 29 <<< 3)
  obtain ⟨b34,p34,w33⟩ := liftALU (i := ⟨33,by decide⟩) p33
    (retireSll _ _ p33.core.agrees p33.core.board 29 29 3) rfl rfl 29 _ (by decide)
    (show cpuStep s33 (atIns a.preset 33) = s34 from rfl)
  have p34 : At a.preset e b34 s34 34 := p34
  let s35 := aluCpu s34 30 (get s34 30 <<< ((get s34 29).toNat % 64))
  obtain ⟨b35,p35,w34⟩ := liftALU (i := ⟨34,by decide⟩) p34
    (retireLeft _ _ p34.core.agrees p34.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s34 (atIns a.preset 34) = s35 from rfl)
  have p35 : At a.preset e b35 s35 35 := p35
  let s36 := aluCpu s35 28 (get s35 28 + get s35 30)
  obtain ⟨b36,p36,w35⟩ := liftALU (i := ⟨35,by decide⟩) p35
    (retireAdd _ _ p35.core.agrees p35.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s35 (atIns a.preset 35) = s36 from rfl)
  have p36 : At a.preset e b36 s36 36 := p36
  let s37 := aluCpu s36 7 (get s36 6)
  obtain ⟨b37,p37,w36⟩ := liftALU (i := ⟨36,by decide⟩) p36
    (retireAddi _ _ p36.core.agrees p36.core.board 7 6 0) rfl rfl 7 _ (by decide)
    (show cpuStep s36 (atIns a.preset 36) = s37 from by change aluCpu s36 7 (get s36 6+0#64) = s37;rw [BitVec.add_zero])
  have p37 : At a.preset e b37 s37 37 := p37
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w31 w32) w33) w34) w35) w36)
  refine ⟨b37,s37,p37,?_,?_,all⟩
  · rw [← wordEq he]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s32,s33,s34,s35,s36,s37,hb,hu,ht,hi,hv] <;> rfl
  · rw [← lengthEq he]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s32,s33,s34,s35,s36,s37,hb,hu,ht,hi,hv] <;> rfl

end Lantern.Proofs.RISCV64.lantern_trie_hp
