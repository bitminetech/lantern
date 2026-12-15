import LanternProofs.RISCV64.lantern_validator_room.Validators

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_validator_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ValidatorRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ValidatorRoom

set_option maxHeartbeats 4000000

def balancesTrace (e : Env) (a : Args) :=
  [readEvent e 7 (a.view+24),
   readEvent e 8 (a.view+40),
   quietEvent e 9,
   quietEvent e 10,
   readEvent e 11 (a.view+32),
   quietEvent e 12,
   quietEvent e 13,
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17,
   quietEvent e 18,
   quietEvent e 19]

theorem doBalances {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b7 : SailMachine} {s7 : CPU}
    (p7 : At a.preset e b7 s7 7)
    (hi : get s7 6 = test1 ref a) :
    ∃ b t, At a.preset e b t 20 ∧
      get t 6 = test2 ref a ∧
      Fragment e b7 s7 b t (balancesTrace e a) := by
  let s8 := aluCpu s7 29 (addr (u64At ref (a.view+24)))
  obtain ⟨b8,p8,w7⟩ := loadWord he ha (i := ⟨7,by decide⟩) p7 29 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 28 (addr (u64At ref (a.view+40)))
  obtain ⟨b9,p9,w8⟩ := loadWord he ha (i := ⟨8,by decide⟩) p8 28 40 40 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 40) (by decide) hj) (by decide)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 28 (get s9 28 - get s9 29)
  obtain ⟨b10,p10,w9⟩ := liftALU (i := ⟨9,by decide⟩) p9
    (retireSub _ _ p9.core.agrees p9.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s9 (atIns a.preset 9) = s10 from rfl)
  have p10 : At a.preset e b10 s10 10 := p10
  let s11 := aluCpu s10 28 (get s10 28 >>> 3)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireSrl _ _ p10.core.agrees p10.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 29 (addr (u64At ref (a.view+32)))
  obtain ⟨b12,p12,w11⟩ := loadWord he ha (i := ⟨11,by decide⟩) p11 29 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 28 (get s12 28 - get s12 29)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireSub _ _ p12.core.agrees p12.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from rfl)
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 29 (get s13 6)
  obtain ⟨b14,p14,w13⟩ := liftALU (i := ⟨13,by decide⟩) p13
    (retireAddi _ _ p13.core.agrees p13.core.board 29 6 0) rfl rfl 29 _ (by decide)
    (show cpuStep s13 (atIns a.preset 13) = s14 from by change aluCpu s13 29 (get s13 6+0#64) = s14;rw [BitVec.add_zero])
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 29 (get s14 29 - get s14 28)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireSub _ _ p14.core.agrees p14.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 28 (get s15 28 ||| get s15 29)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireOr _ _ p15.core.agrees p15.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 28 (get s16 28 >>> 63)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireSrl _ _ p16.core.agrees p16.core.board 28 28 63) rfl rfl 28 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 28 (get s17 28 - 1)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireAddi _ _ p17.core.agrees p17.core.board 28 28 (-1)) rfl rfl 28 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from by change aluCpu s17 28 (get s17 28+(-1#64)) = s18;rw [← BitVec.sub_eq_add_neg]; rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 29 (get s18 29 &&& get s18 28)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireAnd _ _ p18.core.agrees p18.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 6 (get s19 6 - get s19 29)
  obtain ⟨b20,p20,w19⟩ := liftALU (i := ⟨19,by decide⟩) p19
    (retireSub _ _ p19.core.agrees p19.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s19 (atIns a.preset 19) = s20 from rfl)
  have p20 : At a.preset e b20 s20 20 := p20
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w7 w8) w9) w10) w11) w12) w13) w14) w15) w16) w17) w18) w19)
  refine ⟨b20,s20,p20,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,hi,test2,choose,space,field,SeenSize.ethRead_eq,BitVec.ushiftRight_zero] <;> rfl

end Lantern.Proofs.RISCV64.lantern_validator_room
