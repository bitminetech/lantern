import LanternProofs.RISCV64.lantern_node_protocol.Early

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_protocol

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def methodTrace (e : Env) :=
  [quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   quietEvent e 25,
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29,
   quietEvent e 30,
   quietEvent e 31,
   quietEvent e 32]

theorem doMethod {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b22 : SailMachine} {s22 : CPU}
    (p22 : At a.preset e b22 s22 22)
    (hi : get s22 6 = selected (addr (key ref a)))
    (hw : get s22 31 = validMask (addr (key ref a)))
    (hb : get s22 28 = early (selected (addr (key ref a)))) :
    ∃ b t, At a.preset e b t 33 ∧
      get t 31 = validMask (addr (key ref a)) ∧
      get t 29 = selected (addr (key ref a)) <<< 1 ∧
      get t 28 = methodWord (addr (key ref a)) ∧
      Fragment e b22 s22 b t (methodTrace e) := by
  let s23 := aluCpu s22 29 (8)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireAddi _ _ p22.core.agrees p22.core.board 29 0 8) rfl rfl 29 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 29 (get s23 29 - get s23 6)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireSub _ _ p23.core.agrees p23.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 29 (get s24 29 >>> 63)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSrl _ _ p24.core.agrees p24.core.board 29 29 63) rfl rfl 29 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 28 (get s25 28 - get s25 29)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireSub _ _ p25.core.agrees p25.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from rfl)
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 29 (9)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireAddi _ _ p26.core.agrees p26.core.board 29 0 9) rfl rfl 29 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 29 (get s27 29 - get s27 6)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireSub _ _ p27.core.agrees p27.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 29 (get s28 29 >>> 63)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireSrl _ _ p28.core.agrees p28.core.board 29 29 63) rfl rfl 29 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 28 (get s29 28 - get s29 29)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireSub _ _ p29.core.agrees p29.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  let s31 := aluCpu s30 28 (get s30 28 &&& get s30 31)
  obtain ⟨b31,p31,w30⟩ := liftALU (i := ⟨30,by decide⟩) p30
    (retireAnd _ _ p30.core.agrees p30.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s30 (atIns a.preset 30) = s31 from rfl)
  have p31 : At a.preset e b31 s31 31 := p31
  let s32 := aluCpu s31 29 (get s31 6)
  obtain ⟨b32,p32,w31⟩ := liftALU (i := ⟨31,by decide⟩) p31
    (retireAddi _ _ p31.core.agrees p31.core.board 29 6 0) rfl rfl 29 _ (by decide)
    (show cpuStep s31 (atIns a.preset 31) = s32 from by change aluCpu s31 29 (get s31 6+0#64) = s32;rw [BitVec.add_zero])
  have p32 : At a.preset e b32 s32 32 := p32
  let s33 := aluCpu s32 29 (get s32 29 <<< 1)
  obtain ⟨b33,p33,w32⟩ := liftALU (i := ⟨32,by decide⟩) p32
    (retireSll _ _ p32.core.agrees p32.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s32 (atIns a.preset 32) = s33 from rfl)
  have p33 : At a.preset e b33 s33 33 := p33
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w22 w23) w24) w25) w26) w27) w28) w29) w30) w31) w32)
  refine ⟨b33,s33,p33,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,hi,hw,hb] <;> rfl

end Lantern.Proofs.RISCV64.lantern_node_protocol
