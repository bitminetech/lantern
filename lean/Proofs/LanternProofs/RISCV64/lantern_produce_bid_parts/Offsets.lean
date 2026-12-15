import LanternProofs.RISCV64.lantern_produce_bid_parts.Steps

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_produce_bid_parts

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceBidParts Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision (Word)
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.ProduceBidParts

set_option maxHeartbeats 4000000

def offsetsTrace (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),
   readEvent e 1 (a.view+8),
   readEvent e 2 (a.view+16),
   readEvent e 3 (a.view+24),
   readEvent e 4 (a.view+32),
   quietEvent e 5,
   quietEvent e 6,
   quietEvent e 7,
   quietEvent e 8,
   quietEvent e 9,
   quietEvent e 10,
   quietEvent e 11,
   quietEvent e 12]

theorem doOffsets {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a)  :
    ∃ b t, At a.preset e b t 13 ∧
      get t 28 = addr (word0 ref a) ∧
      get t 7 = addr (word1 ref a) ∧
      get t 31 = addr (word2 ref a) ∧
      get t 30 = addr (word3 ref a) ∧
      get t 5 = addr (word4 ref a) ∧
      get t 29 = addr (word5 ref a) ∧
      get t 6 = addr (word6 ref a) ∧
      Fragment e e.sail e.cpu b t (offsetsTrace e a) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail e.cpu 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  let s1 := aluCpu s0 28 (addr (u64At ref (a.view+0)))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 28 0 0 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 7 (addr (u64At ref (a.view+8)))
  obtain ⟨b2,p2,w1⟩ := loadWord he ha (i := ⟨1,by decide⟩) p1 7 8 8 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 30 (addr (u64At ref (a.view+16)))
  obtain ⟨b3,p3,w2⟩ := loadWord he ha (i := ⟨2,by decide⟩) p2 30 16 16 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p3 : At a.preset e b3 s3 3 := p3
  let s4 := aluCpu s3 29 (addr (u64At ref (a.view+24)))
  obtain ⟨b4,p4,w3⟩ := loadWord he ha (i := ⟨3,by decide⟩) p3 29 24 24 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 24) (by decide) hj) (by decide)
  have p4 : At a.preset e b4 s4 4 := p4
  let s5 := aluCpu s4 6 (addr (u64At ref (a.view+32)))
  obtain ⟨b5,p5,w4⟩ := loadWord he ha (i := ⟨4,by decide⟩) p4 6 32 32 rfl rfl
    (by decide) (by decide) (fun _ hj => readHeader he (d := 32) (by decide) hj) (by decide)
  have p5 : At a.preset e b5 s5 5 := p5
  let s6 := aluCpu s5 31 (get s5 30)
  obtain ⟨b6,p6,w5⟩ := liftALU (i := ⟨5,by decide⟩) p5
    (retireAddi _ _ p5.core.agrees p5.core.board 31 30 0) rfl rfl 31 _ (by decide)
    (show cpuStep s5 (atIns a.preset 5) = s6 from by change aluCpu s5 31 (get s5 30+0#64) = s6;rw [BitVec.add_zero])
  have p6 : At a.preset e b6 s6 6 := p6
  let s7 := aluCpu s6 31 (get s6 31 - get s6 7)
  obtain ⟨b7,p7,w6⟩ := liftALU (i := ⟨6,by decide⟩) p6
    (retireSub _ _ p6.core.agrees p6.core.board 31 31 7) rfl rfl 31 _ (by decide)
    (show cpuStep s6 (atIns a.preset 6) = s7 from rfl)
  have p7 : At a.preset e b7 s7 7 := p7
  let s8 := aluCpu s7 5 (get s7 29)
  obtain ⟨b8,p8,w7⟩ := liftALU (i := ⟨7,by decide⟩) p7
    (retireAddi _ _ p7.core.agrees p7.core.board 5 29 0) rfl rfl 5 _ (by decide)
    (show cpuStep s7 (atIns a.preset 7) = s8 from by change aluCpu s7 5 (get s7 29+0#64) = s8;rw [BitVec.add_zero])
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 5 (get s8 5 - get s8 30)
  obtain ⟨b9,p9,w8⟩ := liftALU (i := ⟨8,by decide⟩) p8
    (retireSub _ _ p8.core.agrees p8.core.board 5 5 30) rfl rfl 5 _ (by decide)
    (show cpuStep s8 (atIns a.preset 8) = s9 from rfl)
  have p9 : At a.preset e b9 s9 9 := p9
  let s10 := aluCpu s9 7 (get s9 7 + get s9 28)
  obtain ⟨b10,p10,w9⟩ := liftALU (i := ⟨9,by decide⟩) p9
    (retireAdd _ _ p9.core.agrees p9.core.board 7 7 28) rfl rfl 7 _ (by decide)
    (show cpuStep s9 (atIns a.preset 9) = s10 from rfl)
  have p10 : At a.preset e b10 s10 10 := p10
  let s11 := aluCpu s10 30 (get s10 30 + get s10 28)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireAdd _ _ p10.core.agrees p10.core.board 30 30 28) rfl rfl 30 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 29 (get s11 29 + get s11 28)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireAdd _ _ p11.core.agrees p11.core.board 29 29 28) rfl rfl 29 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  let s13 := aluCpu s12 6 (get s12 6 - get s12 29)
  obtain ⟨b13,p13,w12⟩ := liftALU (i := ⟨12,by decide⟩) p12
    (retireSub _ _ p12.core.agrees p12.core.board 6 6 29) rfl rfl 6 _ (by decide)
    (show cpuStep s12 (atIns a.preset 12) = s13 from rfl)
  have p13 : At a.preset e b13 s13 13 := p13
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) w10) w11) w12)
  obtain ⟨h2,h4,h6⟩ := differences he
  simp only [msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq] at h2 h4 h6
  refine ⟨b13,s13,p13,?_,?_,?_,?_,?_,?_,?_,all⟩
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word0,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word1,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    exact h2
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word3,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    exact h4
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    simp only [word5,msg,hdr,blobs,reqs,total,field,SeenSize.ethRead_eq]
    exact (BitVec.ofNat_add ..).symm
  · simp (config := {decide := true}) only [getAluSame,getAluOther,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,u64At]
    exact h6

end Lantern.Proofs.RISCV64.lantern_produce_bid_parts
