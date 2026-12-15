import LanternProofs.RISCV64.lantern_requests_room.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_requests_room

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RequestsRoom Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RequestsRoom

set_option maxHeartbeats 4000000

def depositsTrace (e : Env) (a : Args) :=
  [quietEvent e 0,
   readEvent e 1 (a.view+0),
   readEvent e 2 (a.view+16),
   quietEvent e 3,
   quietEvent e 4,
   readEvent e 5 (a.view+8),
   readEvent e 6 (a.view+80),
   quietEvent e 7,
   readEvent e 8 (a.view+96),
   quietEvent e 9,
   readEvent e 10 (a.view+104),
   quietEvent e 11,
   quietEvent e 12,
   quietEvent e 13,
   quietEvent e 14,
   quietEvent e 15,
   quietEvent e 16,
   quietEvent e 17]

theorem doDeposits {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a)  :
    ∃ b t, At a.preset e b t 18 ∧
      get t 6 = test1 ref a ∧
      Fragment e e.sail e.cpu b t (depositsTrace e a) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail e.cpu 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  let s1 := aluCpu s0 6 (0)
  obtain ⟨b1,p1,w0⟩ := liftALU (i := ⟨0,by decide⟩) p0
    (retireAddi _ _ p0.core.agrees p0.core.board 6 0 0) rfl rfl 6 _ (by decide)
    (show cpuStep s0 (atIns a.preset 0) = s1 from rfl)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 29 (addr (u64At ref (a.view+0)))
  obtain ⟨b2,p2,w1⟩ := loadWord he ha (i := ⟨1,by decide⟩) p1 29 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 28 (addr (u64At ref (a.view+16)))
  obtain ⟨b3,p3,w2⟩ := loadWord he ha (i := ⟨2,by decide⟩) p2 28 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p3 : At a.preset e b3 s3 3 := p3
  let s4 := aluCpu s3 28 (get s3 28 - get s3 29)
  obtain ⟨b4,p4,w3⟩ := liftALU (i := ⟨3,by decide⟩) p3
    (retireSub _ _ p3.core.agrees p3.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s3 (atIns a.preset 3) = s4 from rfl)
  have p4 : At a.preset e b4 s4 4 := p4
  let s5 := aluCpu s4 28 (get s4 28 >>> 3)
  obtain ⟨b5,p5,w4⟩ := liftALU (i := ⟨4,by decide⟩) p4
    (retireSrl _ _ p4.core.agrees p4.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s4 (atIns a.preset 4) = s5 from rfl)
  have p5 : At a.preset e b5 s5 5 := p5
  let s6 := aluCpu s5 30 (addr (u64At ref (a.view+8)))
  obtain ⟨b6,p6,w5⟩ := loadWord he ha (i := ⟨5,by decide⟩) p5 30 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p6 : At a.preset e b6 s6 6 := p6
  let s7 := aluCpu s6 29 (addr (u64At ref (a.view+80)))
  obtain ⟨b7,p7,w6⟩ := loadWord he ha (i := ⟨6,by decide⟩) p6 29 80 80 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 80) (by decide) hj) (by decide)
  have p7 : At a.preset e b7 s7 7 := p7
  let s8 := aluCpu s7 30 (get s7 30 + get s7 29)
  obtain ⟨b8,p8,w7⟩ := liftALU (i := ⟨7,by decide⟩) p7
    (retireAdd _ _ p7.core.agrees p7.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s7 (atIns a.preset 7) = s8 from rfl)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 29 (addr (u64At ref (a.view+96)))
  obtain ⟨b9,p9,w8⟩ := loadWord he ha (i := ⟨8,by decide⟩) p8 29 96 96 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 96) (by decide) hj) (by decide)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 30 (get s9 30 + get s9 29)
  obtain ⟨b10,p10,w9⟩ := liftALU (i := ⟨9,by decide⟩) p9
    (retireAdd _ _ p9.core.agrees p9.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s9 (atIns a.preset 9) = s10 from rfl)
  have p10 : At a.preset e b10 s10 10 := p10
  let s11 := aluCpu s10 29 (addr (u64At ref (a.view+104)))
  obtain ⟨b11,p11,w10⟩ := loadWord he ha (i := ⟨10,by decide⟩) p10 29 104 104 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 104) (by decide) hj) (by decide)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 30 (get s11 30 + get s11 29)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireAdd _ _ p11.core.agrees p11.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 29 (get s12 30)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireAddi _ _ p12.core.agrees p12.core.board 29 30 0) rfl rfl 29 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from by change aluCpu s12 29 (get s12 30+0#64) = s13;rw [BitVec.add_zero])
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 30 (get s13 30 <<< 1)
  obtain ⟨b14,p14,w13⟩ := liftALU (i := ⟨13,by decide⟩) p13
    (retireSll _ _ p13.core.agrees p13.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s13 (atIns a.preset 13) = s14 from rfl)
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 30 (get s14 30 + get s14 29)
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireAdd _ _ p14.core.agrees p14.core.board 30 30 29) rfl rfl 30 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 30 (get s15 30 <<< 3)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireSll _ _ p15.core.agrees p15.core.board 30 30 3) rfl rfl 30 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 28 (get s16 28 - get s16 30)
  obtain ⟨b17,p17,w16⟩ := liftALU (i := ⟨16,by decide⟩) p16
    (retireSub _ _ p16.core.agrees p16.core.board 28 28 30) rfl rfl 28 _ (by decide)
    (show cpuStep s16 (atIns a.preset 16) = s17 from rfl)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 6 (get s17 6 ||| get s17 28)
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireOr _ _ p17.core.agrees p17.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12) w13) w14) w15) w16) w17)
  refine ⟨b18,s18,p18,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,test1,difference,field,SeenSize.ethRead_eq,scale,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

end Lantern.Proofs.RISCV64.lantern_requests_room
