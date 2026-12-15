import LanternProofs.RISCV64.lantern_payload_vote.Read0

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

def group0Trace (e : Env) (a : Args) :=
  [quietEvent e 5,
   quietEvent e 6,
   readEvent e 7 (a.view+0),
   quietEvent e 8,
   quietEvent e 9,
   quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12,
   readEvent e 13 (a.view+8),
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16]

theorem doGroup0 {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {b5 : SailMachine} {s5 : CPU}
    (p5 : At a.preset e b5 s5 5)
    (hb : get s5 28 = matching ref a 0) :
    ∃ b t, At a.preset e b t 17 ∧
      get t 28 = nibbles (matching ref a 0) ∧
      Fragment e b5 s5 b t (group0Trace e a) := by
  let s6 := aluCpu s5 29 (get s5 28)
  obtain ⟨b6,p6,w5⟩ := liftALU (i := ⟨5,by decide⟩) p5
    (retireAddi _ _ p5.core.agrees p5.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s5 (atIns a.preset 5) = s6 from by change aluCpu s5 29 (get s5 28+0#64) = s6;rw [BitVec.add_zero])
  have p6 : At a.preset e b6 s6 6 := p6
  let s7 := aluCpu s6 29 (get s6 29 >>> 1)
  obtain ⟨b7,p7,w6⟩ := liftALU (i := ⟨6,by decide⟩) p6
    (retireSrl _ _ p6.core.agrees p6.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s6 (atIns a.preset 6) = s7 from rfl)
  have p7 : At a.preset e b7 s7 7 := p7
  let s8 := aluCpu s7 31 (addr (u64At ref (a.view+0)))
  obtain ⟨b8,p8,w7⟩ := loadWord he ha (i := ⟨7,by decide⟩) p7 31 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 29 (get s8 29 &&& get s8 31)
  obtain ⟨b9,p9,w8⟩ := liftALU (i := ⟨8,by decide⟩) p8
    (retireAnd _ _ p8.core.agrees p8.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s8 (atIns a.preset 8) = s9 from rfl)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 28 (get s9 28 &&& get s9 31)
  obtain ⟨b10,p10,w9⟩ := liftALU (i := ⟨9,by decide⟩) p9
    (retireAnd _ _ p9.core.agrees p9.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s9 (atIns a.preset 9) = s10 from rfl)
  have p10 : At a.preset e b10 s10 10 := p10
  let s11 := aluCpu s10 28 (get s10 28 + get s10 29)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireAdd _ _ p10.core.agrees p10.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 29 (get s11 28)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireAddi _ _ p11.core.agrees p11.core.board 29 28 0) rfl rfl 29 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from by change aluCpu s11 29 (get s11 28+0#64) = s12;rw [BitVec.add_zero])
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 29 (get s12 29 >>> 2)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireSrl _ _ p12.core.agrees p12.core.board 29 29 2) rfl rfl 29 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from rfl)
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 31 (addr (u64At ref (a.view+8)))
  obtain ⟨b14,p14,w13⟩ := loadWord he ha (i := ⟨13,by decide⟩) p13 31 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 29 (get s14 29 &&& get s14 31)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireAnd _ _ p14.core.agrees p14.core.board 29 29 31) rfl rfl 29 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 28 (get s15 28 &&& get s15 31)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireAnd _ _ p15.core.agrees p15.core.board 28 28 31) rfl rfl 28 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 28 (get s16 28 + get s16 29)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireAdd _ _ p16.core.agrees p16.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w5 w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16)
  refine ⟨b17,s17,p17,?_,all⟩
  · skip
    have m1 := he.mask1
    rw [field,SeenSize.ethRead_eq] at m1
    have m2 := he.mask2
    rw [field,SeenSize.ethRead_eq] at m2
    simp (config := {decide := true}) only [getAluSame,getAluOther,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,hb,Lantern.Reference.PayloadVote.word,field,SeenSize.ethRead_eq,u64At,nibbles,pairs,merge,mask1,mask2,m1,m2] <;> rfl

end Lantern.Proofs.RISCV64.lantern_payload_vote
