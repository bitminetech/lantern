import LanternProofs.RISCV64.lantern_ptc_at.Slice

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

def tagTrace (e : Env) :=
  [quietEvent e 8,
   quietEvent e 9,
   quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12,
   quietEvent e 13]

theorem doTag {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b8 : SailMachine} {s8 : CPU}
    (p8 : At a.preset e b8 s8 8)
    (hv : get s8 30 = ((addr (currentSlot ref a)) >>> amount (addr (Lantern.Reference.PtcAt.shift ref a))) <<< amount (addr (Lantern.Reference.PtcAt.shift ref a)))
    (hw : get s8 31 = (addr (currentSlot ref a)) >>> amount (addr (Lantern.Reference.PtcAt.shift ref a)))
    (hi : get s8 6 = addr (forkEpoch ref a))
    (hb : get s8 28 = addr (requested ref a))
    (ht : get s8 7 = addr (requested ref a))
    (hu : get s8 29 = addr (Lantern.Reference.PtcAt.shift ref a)) :
    ∃ b t, At a.preset e b t 14 ∧
      get t 28 = raw (addr (currentSlot ref a)) (addr (requested ref a)) (addr (Lantern.Reference.PtcAt.shift ref a)) ∧
      get t 6 = addr (forkEpoch ref a) ∧
      get t 31 = (addr (currentSlot ref a)) >>> amount (addr (Lantern.Reference.PtcAt.shift ref a)) ∧
      get t 30 = (addr (requested ref a)) >>> amount (addr (Lantern.Reference.PtcAt.shift ref a)) ∧
      Fragment e b8 s8 b t (tagTrace e) := by
  let s9 := aluCpu s8 28 (get s8 28 - get s8 30)
  obtain ⟨b9,p9,w8⟩ := liftALU (i := ⟨8,by decide⟩) p8
    (retireSub _ _ p8.core.agrees p8.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s8 (atIns a.preset 8) = s9 from rfl)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 30 (1)
  obtain ⟨b10,p10,w9⟩ := liftALU (i := ⟨9,by decide⟩) p9
    (retireAddi _ _ p9.core.agrees p9.core.board 30 0 1) rfl rfl 30 _ (by decide)
    (show cpuStep s9 (atIns a.preset 9) = s10 from rfl)
  have p10 : At a.preset e b10 s10 10 := p10
  let s11 := aluCpu s10 30 (get s10 30 <<< ((get s10 29).toNat % 64))
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireLeft _ _ p10.core.agrees p10.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 28 (get s11 28 + get s11 30)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireAdd _ _ p11.core.agrees p11.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 30 (get s12 7)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireAddi _ _ p12.core.agrees p12.core.board 30 7 0) rfl rfl 30 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from by change aluCpu s12 30 (get s12 7+0#64) = s13;rw [BitVec.add_zero])
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 30 (get s13 30 >>> ((get s13 29).toNat % 64))
  obtain ⟨b14,p14,w13⟩ := liftALU (i := ⟨13,by decide⟩) p13
    (retireRight _ _ p13.core.agrees p13.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s13 (atIns a.preset 13) = s14 from rfl)
  have p14 : At a.preset e b14 s14 14 := p14
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w8 w9) w10) w11) w12) w13)
  refine ⟨b14,s14,p14,?_,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s9,s10,s11,s12,s13,s14,hv,hw,hi,hb,ht,hu] <;> rfl

end Lantern.Proofs.RISCV64.lantern_ptc_at
