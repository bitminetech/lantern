import LanternProofs.RISCV64.lantern_node_protocol.Select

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

def earlyTrace (e : Env) :=
  [quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12,
   quietEvent e 13,
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19,
   quietEvent e 20,
   quietEvent e 21]

theorem doEarly {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    {b10 : SailMachine} {s10 : CPU}
    (p10 : At a.preset e b10 s10 10)
    (hi : get s10 6 = selected (addr (key ref a)))
    (hw : get s10 31 = validMask (addr (key ref a)))
    (hb : get s10 28 = selected (addr (key ref a)) + 1) :
    ∃ b t, At a.preset e b t 22 ∧
      get t 6 = selected (addr (key ref a)) ∧
      get t 31 = validMask (addr (key ref a)) ∧
      get t 28 = early (selected (addr (key ref a))) ∧
      Fragment e b10 s10 b t (earlyTrace e) := by
  let s11 := aluCpu s10 29 (0)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireAddi _ _ p10.core.agrees p10.core.board 29 0 0) rfl rfl 29 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 29 (get s11 29 - get s11 6)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireSub _ _ p11.core.agrees p11.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 29 (get s12 29 >>> 63)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireSrl _ _ p12.core.agrees p12.core.board 29 29 63) rfl rfl 29 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from rfl)
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 28 (get s13 28 - get s13 29)
  obtain ⟨b14,p14,w13⟩ := liftALU (i := ⟨13,by decide⟩) p13
    (retireSub _ _ p13.core.agrees p13.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s13 (atIns a.preset 13) = s14 from rfl)
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 29 (3)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireAddi _ _ p14.core.agrees p14.core.board 29 0 3) rfl rfl 29 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 29 (get s15 29 - get s15 6)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireSub _ _ p15.core.agrees p15.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 29 (get s16 29 >>> 63)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireSrl _ _ p16.core.agrees p16.core.board 29 29 63) rfl rfl 29 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 28 (get s17 28 - get s17 29)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireSub _ _ p17.core.agrees p17.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 29 (5)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireAddi _ _ p18.core.agrees p18.core.board 29 0 5) rfl rfl 29 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 29 (get s19 29 - get s19 6)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireSub _ _ p19.core.agrees p19.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 29 (get s20 29 >>> 63)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireSrl _ _ p20.core.agrees p20.core.board 29 29 63) rfl rfl 29 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 28 (get s21 28 - get s21 29)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireSub _ _ p21.core.agrees p21.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w10 w11) w12) w13) w14) w15) w16) w17) w18) w19) w20) w21)
  refine ⟨b22,s22,p22,?_,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,hi,hw,hb] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,hi,hw,hb] <;> rfl

end Lantern.Proofs.RISCV64.lantern_node_protocol
