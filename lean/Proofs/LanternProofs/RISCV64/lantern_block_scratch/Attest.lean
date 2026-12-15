import LanternProofs.RISCV64.lantern_block_scratch.Sizes

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_block_scratch

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockScratch Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.BlockScratch

set_option maxHeartbeats 4000000

def attestTrace (e : Env) (_a : Args) :=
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
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23]

theorem doAttest {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (_he : Entry ref a) (_ha : admitted e ref a) {b10 : SailMachine} {s10 : CPU}
    (p10 : At a.preset e b10 s10 10)
    (hi : get s10 6 = ((((addr (field ref a 0) <<< 3) <<< 2) + (addr (field ref a 0) <<< 3)) <<< 1) + addr (field ref a 8))
    (hb : get s10 28 = (addr (field ref a 0) <<< 3) + addr (field ref a 16)) :
    ∃ b t, At a.preset e b t 24 ∧
      get t 6 = test1 ref a ∧
      Fragment e b10 s10 b t (attestTrace e a) := by
  let s11 := aluCpu s10 29 (get s10 28)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireAddi _ _ p10.core.agrees p10.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from by change aluCpu s10 29 (get s10 28+0#64) = s11;rw [BitVec.add_zero])
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 29 (get s11 29 - get s11 6)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireSub _ _ p11.core.agrees p11.core.board 29 29 6) rfl rfl 29 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 31 (0)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireAddi _ _ p12.core.agrees p12.core.board 31 0 0) rfl rfl 31 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from rfl)
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 31 (get s13 31 - 1)
  obtain ⟨b14,p14,w13⟩ := liftALU (i := ⟨13,by decide⟩) p13
    (retireAddi _ _ p13.core.agrees p13.core.board 31 31 (-1)) rfl rfl 31 _ (by decide)
    (show cpuStep s13 (atIns a.preset 13) = s14 from by change aluCpu s13 31 (get s13 31+(-1#64)) = s14;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 31 (get s14 31 - get s14 28)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireSub _ _ p14.core.agrees p14.core.board 31 31 28) rfl rfl 31 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 28 (get s15 6)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireAddi _ _ p15.core.agrees p15.core.board 28 6 0) rfl rfl 28 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from by change aluCpu s15 28 (get s15 6+0#64) = s16;rw [BitVec.add_zero])
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 28 (get s16 28 ||| get s16 31)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireOr _ _ p16.core.agrees p16.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 28 (get s17 28 &&& get s17 29)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireAnd _ _ p17.core.agrees p17.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 31 (get s18 31 &&& get s18 6)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireAnd _ _ p18.core.agrees p18.core.board 31 31 6) rfl rfl 31 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 28 (get s19 28 ||| get s19 31)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireOr _ _ p19.core.agrees p19.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 28 (get s20 28 >>> 63)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireSrl _ _ p20.core.agrees p20.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 28 (get s21 28 - 1)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireAddi _ _ p21.core.agrees p21.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from by change aluCpu s21 28 (get s21 28+(-1#64)) = s22;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 29 (get s22 29 &&& get s22 28)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireAnd _ _ p22.core.agrees p22.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 6 (get s23 6 + get s23 29)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAdd _ _ p23.core.agrees p23.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w10 w11) w12) w13) w14) w15) w16) w17) w18) w19) w20) w21) w22) w23)
  refine ⟨b24,s24,p24,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,hi,hb,test1,choose,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
