import LanternProofs.RISCV64.lantern_payload_vote.Group0

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_payload_vote

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PayloadVote Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.PayloadVote

set_option maxHeartbeats 5000000

def count0Trace (e : Env) (a : Args) :=
  [quietEvent e 17,
   quietEvent e 18,
   readEvent e 19 (a.view+16),
   quietEvent e 20,
   quietEvent e 21,
   quietEvent e 22,
   quietEvent e 23,
   quietEvent e 24,
   readEvent e 25 (a.view+24),
   quietEvent e 26,
   quietEvent e 27,
   quietEvent e 28,
   quietEvent e 29]

theorem doCount0 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b17 : SailMachine} {s17 : CPU}
    (p17 : At a.preset e b17 s17 17)
    (hb : get s17 28 = nibbles (matching ref a 0)) :
    ∃ b t, At a.preset e b t 30 ∧
      get t 6 = accumulate ref a 1 ∧
      Fragment e b17 s17 b t (count0Trace e a) := by
  let s18 := aluCpu s17 29 (get s17 28)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireAddi _ _ p17.core.agrees p17.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from by change aluCpu s17 29 (get s17 28+0#64) = s18;rw [BitVec.add_zero])
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 29 (get s18 29 >>> 4)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireSrl _ _ p18.core.agrees p18.core.board 29 29 4) rfl rfl 29 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 31 (addr (u64At ref (a.view+16)))
  obtain ⟨b20,p20,w19⟩ := loadWord he ha (i := ⟨19,by decide⟩) p19 31 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 29 (get s20 29 &&& get s20 31)
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireAnd _ _ p20.core.agrees p20.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 28 (get s21 28 &&& get s21 31)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireAnd _ _ p21.core.agrees p21.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  let s23 := aluCpu s22 28 (get s22 28 + get s22 29)
  obtain ⟨b23,p23,w22⟩ := liftALU (i := ⟨22,by decide⟩) p22
    (retireAdd _ _ p22.core.agrees p22.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s22 (atIns a.preset 22) = s23 from rfl)
  have p23 : At a.preset e b23 s23 23 := p23
  let s24 := aluCpu s23 29 (get s23 28)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAddi _ _ p23.core.agrees p23.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from by change aluCpu s23 29 (get s23 28+0#64) = s24;rw [BitVec.add_zero])
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 29 (get s24 29 >>> 8)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSrl _ _ p24.core.agrees p24.core.board 29 29 8) rfl rfl 29 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 31 (addr (u64At ref (a.view+24)))
  obtain ⟨b26,p26,w25⟩ := loadWord he ha (i := ⟨25,by decide⟩) p25 31 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p26 : At a.preset e b26 s26 26 := p26
  let s27 := aluCpu s26 29 (get s26 29 &&& get s26 31)
  obtain ⟨b27,p27,w26⟩ := liftALU (i := ⟨26,by decide⟩) p26
    (retireAnd _ _ p26.core.agrees p26.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s26 (atIns a.preset 26) = s27 from rfl)
  have p27 : At a.preset e b27 s27 27 := p27
  let s28 := aluCpu s27 28 (get s27 28 &&& get s27 31)
  obtain ⟨b28,p28,w27⟩ := liftALU (i := ⟨27,by decide⟩) p27
    (retireAnd _ _ p27.core.agrees p27.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s27 (atIns a.preset 27) = s28 from rfl)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 28 (get s28 28 + get s28 29)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireAdd _ _ p28.core.agrees p28.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 6 (get s29 28)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireAddi _ _ p29.core.agrees p29.core.board 6 28 0) rfl rfl 6 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from by change aluCpu s29 6 (get s29 28+0#64) = s30;rw [BitVec.add_zero])
  have p30 : At a.preset e b30 s30 30 := p30
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w17 w18) w19) w20) w21) w22) w23) w24) w25) w26) w27) w28) w29)
  refine ⟨b30,s30,p30,?_,all⟩
  · skip
    rw [accumulate,accumulate,show (0 : Lantern.Reference.Address) = 0#64 from rfl,BitVec.zero_add]
    have m4 := he.mask4
    rw [field,SeenSize.ethRead_eq] at m4
    have m8 := he.mask8
    rw [field,SeenSize.ethRead_eq] at m8
    simp (config := {decide := true}) only [getAluSame,getAluOther,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,hb,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,packed,octets,merge,mask4,mask8,m4,m8] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
