import LanternProofs.RISCV64.lantern_ptc_at.Header

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_ptc_at

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PtcAt Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PtcAt

def encodeTrace (e : Env) :=
  [quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31]

theorem doEncode {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) {b24 : SailMachine} {s24 : CPU}
    (p24 : At a.preset e b24 s24 24)
    (hb : get s24 28 = raw (addr (currentSlot ref a)) (addr (requested ref a)) (addr (Lantern.Reference.PtcAt.shift ref a)))
    (ht : get s24 7 = invalid (addr (currentSlot ref a)) (addr (requested ref a)) (addr (forkEpoch ref a)) (addr (Lantern.Reference.PtcAt.shift ref a))) :
    ∃ b t, At a.preset e b t 32 ∧
      get t 28 = addr (resultWord ref a) ∧
      get t 7 = addr (resultSize ref a) ∧
      Fragment e b24 s24 b t (encodeTrace e) := by
  let s25 := aluCpu s24 6 (0)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireAddi _ _ p24.core.agrees p24.core.board 6 0 0) rfl rfl 6 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 6 (get s25 6 - get s25 7)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireSub _ _ p25.core.agrees p25.core.board 6 6 7) rfl rfl 6 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from rfl)
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 31 (1)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireAddi _ _ p26.core.agrees p26.core.board 31 0 1) rfl rfl 31 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 7 (get s27 7 - get s27 31)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireSub _ _ p27.core.agrees p27.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 28 (get s28 28 &&& get s28 7)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireAnd _ _ p28.core.agrees p28.core.board 28 28 7) rfl rfl 28 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 29 (71)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireAddi _ _ p29.core.agrees p29.core.board 29 0 71) rfl rfl 29 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 6 (get s30 6 &&& get s30 29)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireAnd _ _ p30.core.agrees p30.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from rfl)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 7 (get s31 6)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireAddi _ _ p31.core.agrees p31.core.board 7 6 0) rfl rfl 7 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from by change aluCpu s31 7 (get s31 6+0#64) = s32;rw [BitVec.add_zero])
  have p32 : At a.preset e b32 s32 32 := p32
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w24 w25) w26) w27) w28) w29) w30) w31)
  refine ⟨b32,s32,p32,?_,?_,all⟩
  · rw [← (computed he).1]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,s26,s27,s28,s29,s30,s31,s32,hb,ht] <;> rfl
  · rw [← (computed he).2.1]
    simp (config := {decide := true}) only [getAluSame,getAluOther,s25,s26,s27,s28,s29,s30,s31,s32,hb,ht] <;> rfl

end Lantern.Proofs.RISCV64.lantern_ptc_at
