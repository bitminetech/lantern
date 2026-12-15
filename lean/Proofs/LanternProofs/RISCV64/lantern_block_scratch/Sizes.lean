import LanternProofs.RISCV64.lantern_block_scratch.Steps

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

def sizesTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   quietEvent e 1,
   quietEvent e 2,
   quietEvent e 3,
   quietEvent e 4,
   quietEvent e 5,
   readEvent e 6 (a.view+8),
   quietEvent e 7,
   readEvent e 8 (a.view+16),
   quietEvent e 9]

theorem doSizes {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a)  :
    ∃ b t, At a.preset e b t 10 ∧
      get t 6 = ((((addr (field ref a 0) <<< 3) <<< 2) + (addr (field ref a 0) <<< 3)) <<< 1) + addr (field ref a 8) ∧
      get t 28 = (addr (field ref a 0) <<< 3) + addr (field ref a 16) ∧
      Fragment e e.sail e.cpu b t (sizesTrace e a) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail e.cpu 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  let s1 := aluCpu s0 28 (addr (u64At ref (a.view+0)))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 28 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 28 (get s1 28 <<< 3)
  obtain ⟨b2,p2,w1⟩ := liftALU (i := ⟨1,by decide⟩) p1
    (retireSll _ _ p1.core.agrees p1.core.board 28 28 3) rfl rfl 28 _ (by decide)
    (show cpuStep s1 (atIns a.preset 1) = s2 from rfl)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 6 (get s2 28)
  obtain ⟨b3,p3,w2⟩ := liftALU (i := ⟨2,by decide⟩) p2
    (retireAddi _ _ p2.core.agrees p2.core.board 6 28 0) rfl rfl 6 _ (by decide)
    (show cpuStep s2 (atIns a.preset 2) = s3 from by change aluCpu s2 6 (get s2 28+0#64) = s3;rw [BitVec.add_zero])
  have p3 : At a.preset e b3 s3 3 := p3
  let s4 := aluCpu s3 6 (get s3 6 <<< 2)
  obtain ⟨b4,p4,w3⟩ := liftALU (i := ⟨3,by decide⟩) p3
    (retireSll _ _ p3.core.agrees p3.core.board 6 6 2) rfl rfl 6 _ (by decide)
    (show cpuStep s3 (atIns a.preset 3) = s4 from rfl)
  have p4 : At a.preset e b4 s4 4 := p4
  let s5 := aluCpu s4 6 (get s4 6 + get s4 28)
  obtain ⟨b5,p5,w4⟩ := liftALU (i := ⟨4,by decide⟩) p4
    (retireAdd _ _ p4.core.agrees p4.core.board 6 6 28) rfl rfl 6 _ (by decide)
    (show cpuStep s4 (atIns a.preset 4) = s5 from rfl)
  have p5 : At a.preset e b5 s5 5 := p5
  let s6 := aluCpu s5 6 (get s5 6 <<< 1)
  obtain ⟨b6,p6,w5⟩ := liftALU (i := ⟨5,by decide⟩) p5
    (retireSll _ _ p5.core.agrees p5.core.board 6 6 1) rfl rfl 6 _ (by decide)
    (show cpuStep s5 (atIns a.preset 5) = s6 from rfl)
  have p6 : At a.preset e b6 s6 6 := p6
  let s7 := aluCpu s6 29 (addr (u64At ref (a.view+8)))
  obtain ⟨b7,p7,w6⟩ := loadWord he ha (i := ⟨6,by decide⟩) p6 29 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p7 : At a.preset e b7 s7 7 := p7
  let s8 := aluCpu s7 6 (get s7 6 + get s7 29)
  obtain ⟨b8,p8,w7⟩ := liftALU (i := ⟨7,by decide⟩) p7
    (retireAdd _ _ p7.core.agrees p7.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s7 (atIns a.preset 7) = s8 from rfl)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 29 (addr (u64At ref (a.view+16)))
  obtain ⟨b9,p9,w8⟩ := loadWord he ha (i := ⟨8,by decide⟩) p8 29 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 28 (get s9 28 + get s9 29)
  obtain ⟨b10,p10,w9⟩ := liftALU (i := ⟨9,by decide⟩) p9
    (retireAdd _ _ p9.core.agrees p9.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s9 (atIns a.preset 9) = s10 from rfl)
  have p10 : At a.preset e b10 s10 10 := p10
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9)
  refine ⟨b10,s10,p10,?_,?_,all⟩
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,field,SeenSize.ethRead_eq] <;> rfl
  · skip
    simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,field,SeenSize.ethRead_eq] <;> rfl

end Lantern.Proofs.RISCV64.lantern_block_scratch
